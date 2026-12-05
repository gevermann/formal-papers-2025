module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On pairs
   of triangular numbers whose product is a perfect square and pairs of intervals of successive
   integers with equal sums of squares", arXiv:2508.06598v4, https://arxiv.org/abs/2508.06598.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06598.ExtensionsDiscriminant

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exhaustive Verification of Table 5 (`1 ≤ j ≤ 18`, `1 ≤ m, k ≤ 100`)

This module formalizes and verifies all 275 rows (139 `(j, m, k)` pairs with square discriminant)
and all 138 integer-root solutions `(j, m, k, n)` in Section 8.7, Table 5 of Vladimir Gurvich and
Mariya Naumova, *On pairs of triangular numbers whose product is a perfect square and pairs of
intervals of successive integers with equal sums of squares* (`arXiv:2508.06598v4`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.table5Part1`, `Papers.arxiv_2508_06598.table5Part2`,
  `Papers.arxiv_2508_06598.table5Entries`: all 139 `(j, m, k, s, r₁, r₂)` entries covering
  `j = 1..9` (83 entries) and `j = 10..18` (56 entries).
- `Papers.arxiv_2508_06598.table5IntPart1`, `Papers.arxiv_2508_06598.table5IntPart2`,
  `Papers.arxiv_2508_06598.table5IntSolutions`: all 138 integer-root tuples `(j, m, k, n)`
  covering `j = 1..9` (81 tuples) and `j = 10..18` (57 tuples).
- `Papers.arxiv_2508_06598.checkTable5QuadRow`, `Papers.arxiv_2508_06598.checkTable5IntSol`,
  `Papers.arxiv_2508_06598.table5_quad_row_sound`,
  `Papers.arxiv_2508_06598.table5_int_sol_sound`: computable checkers and bridge soundness
  theorems connecting to `discriminant`, `quadCoeffA/B/C`, and `EqualIntervalSumSq`.
- `Papers.arxiv_2508_06598.table5_counts`, `Papers.arxiv_2508_06598.table5_entries_bounds`,
  `Papers.arxiv_2508_06598.table5_nodup`,
  `Papers.arxiv_2508_06598.table5_entries_verified`,
  `Papers.arxiv_2508_06598.table5_int_solutions_verified`,
  `Papers.arxiv_2508_06598.table5_int_solutions_complete_in_entries`,
  `Papers.arxiv_2508_06598.table5_box_discriminant_isSquare_iff`,
  `Papers.arxiv_2508_06598.table5_box_complete`: exhaustive verification of row counts
  (`139` triples, `275` table rows, `138` integer solutions), deduplication and domain bounds,
  discriminant squares, complete rational root pairs, `EqualIntervalSumSq` validity, mutual
  consistency, and full box-exhaustiveness over `1 ≤ j ≤ 18`, `1 ≤ m, k ≤ 100`.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 8.7, Table 5
  `\label{t5}` (lines 2464–2986).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_06598

/-! ### Table 5 dataset (`j = 1..9` and `j = 10..18`) -/

/-- Table 5 quadratic entries `(j, m, k, s, r₁, r₂)` for `j = 1..9` (83 entries). -/
def table5Part1 : List (ℤ × ℤ × ℤ × ℤ × ℚ × ℚ) := [
  (1, 7, 2, 36, 2, mkRat 13 2),
  (1, 16, 4, 96, mkRat 108 17, 12),
  (1, 22, 22, 2024, -11, 77),
  (1, 31, 7, 16, 17, mkRat 35 2),
  (1, 31, 13, 1076, mkRat 35 8, 38),
  (1, 31, 24, 2704, -8, mkRat 153 2),
  (1, 54, 32, 5412, -3, mkRat 477 5),
  (1, 62, 15, 816, mkRat 85 3, mkRat 289 7),
  (1, 79, 35, 7320, mkRat 19 2, 101),
  (2, 5, 5, 140, mkRat (-10) 3, 20),
  (2, 9, 5, 180, -1, 17),
  (2, 21, 9, 572, 2, 28),
  (2, 22, 8, 484, mkRat 91 23, 25),
  (2, 31, 38, 5504, -23, 149),
  (2, 40, 15, 1540, mkRat 305 41, 45),
  (2, 48, 49, 9800, -25, 175),
  (2, 62, 14, 448, 31, mkRat 343 9),
  (2, 62, 15, 1056, mkRat 80 3, mkRat 304 7),
  (2, 63, 14, 0, 35, 35),
  (3, 16, 11, 712, mkRat (-66) 17, 38),
  (3, 24, 25, 2700, -14, 94),
  (3, 30, 27, 3340, mkRat (-395) 31, 95),
  (3, 31, 10, 796, mkRat 57 8, 32),
  (3, 32, 10, 796, mkRat 260 33, 32),
  (3, 47, 83, 22348, mkRat (-727) 12, 405),
  (3, 55, 14, 1260, mkRat 41 2, 43),
  (3, 62, 14, 784, mkRat 257 9, 41),
  (3, 62, 25, 4144, mkRat 83 9, 75),
  (3, 62, 71, 19508, mkRat (-283) 7, mkRat 2423 9),
  (3, 70, 35, 7280, mkRat 175 71, 105),
  (3, 71, 71, 20732, mkRat (-71) 2, mkRat 2272 9),
  (3, 79, 36, 7992, mkRat 71 10, 107),
  (4, 7, 7, 294, mkRat (-21) 4, mkRat 63 2),
  (4, 9, 1, 0, 5, 5),
  (4, 17, 3, 96, 7, mkRat 37 3),
  (4, 31, 6, 184, mkRat 29 2, mkRat 81 4),
  (4, 31, 10, 856, mkRat 13 2, mkRat 133 4),
  (4, 31, 19, 2134, mkRat (-67) 16, mkRat 125 2),
  (4, 45, 69, 16560, -48, 312),
  (4, 54, 11, 0, 30, 30),
  (5, 7, 2, 84, 0, mkRat 21 2),
  (5, 8, 3, 132, mkRat (-2) 3, 14),
  (5, 23, 14, 1276, -4, mkRat 295 6),
  (5, 30, 58, 11044, mkRat (-1403) 31, 311),
  (5, 40, 42, 7532, mkRat (-972) 41, 160),
  (5, 48, 14, 1624, mkRat 90 7, 46),
  (5, 79, 41, 10068, mkRat 3 20, 126),
  (6, 9, 1, 44, 3, mkRat 37 5),
  (6, 21, 3, 76, 10, mkRat 148 11),
  (6, 24, 4, 180, 10, mkRat 86 5),
  (6, 32, 32, 4696, mkRat (-604) 33, 124),
  (6, 48, 35, 6440, mkRat (-87) 7, 119),
  (6, 54, 16, 2156, mkRat 69 5, 53),
  (6, 57, 11, 316, 29, mkRat 999 29),
  (6, 79, 84, 28800, -46, 314),
  (7, 22, 23, 2576, -15, 97),
  (7, 31, 17, 2032, mkRat (-7) 2, 60),
  (7, 32, 25, 3416, mkRat (-380) 33, 92),
  (7, 48, 77, 20776, -56, 368),
  (7, 70, 94, 32700, mkRat (-4371) 71, 399),
  (7, 71, 15, 1356, mkRat 92 3, mkRat 99 2),
  (7, 71, 22, 3908, mkRat 155 9, mkRat 143 2),
  (8, 7, 3, 162, mkRat (-5) 2, mkRat 71 4),
  (8, 21, 3, 176, 8, 16),
  (8, 31, 6, 488, mkRat 21 2, mkRat 103 4),
  (8, 32, 5, 244, mkRat 157 11, mkRat 65 3),
  (8, 32, 11, 1232, mkRat 11 3, 41),
  (8, 41, 17, 2384, mkRat 47 21, 59),
  (8, 49, 27, 4760, mkRat (-21) 5, 91),
  (8, 56, 38, 8056, -12, mkRat 388 3),
  (8, 62, 20, 3416, mkRat 115 9, 67),
  (8, 85, 43, 11696, 0, 136),
  (8, 94, 49, 14744, mkRat (-6) 5, 154),
  (9, 7, 2, 124, mkRat (-3) 2, 14),
  (9, 16, 5, 404, mkRat 4 17, 24),
  (9, 16, 53, 8524, mkRat (-840) 17, 452),
  (9, 23, 26, 3260, mkRat (-37) 2, mkRat 352 3),
  (9, 24, 10, 1020, mkRat (-4) 5, 40),
  (9, 31, 24, 3344, -12, mkRat 185 2),
  (9, 31, 40, 6736, mkRat (-57) 2, 182),
  (9, 54, 24, 4356, mkRat 9 5, 81),
  (9, 79, 30, 6900, 11, mkRat 389 4),
  (9, 79, 51, 14520, -13, mkRat 337 2)
]

/-- Table 5 quadratic entries `(j, m, k, s, r₁, r₂)` for `j = 10..18` (56 entries). -/
def table5Part2 : List (ℤ × ℤ × ℤ × ℤ × ℚ × ℚ) := [
  (10, 25, 3, 156, 11, 17),
  (10, 31, 8, 896, 6, 34),
  (10, 47, 76, 20800, -57, mkRat 1129 3),
  (10, 48, 11, 1400, mkRat 101 7, 43),
  (10, 48, 18, 2912, mkRat 32 7, 64),
  (10, 48, 49, 10976, -29, 195),
  (10, 80, 27, 6048, 15, mkRat 269 3),
  (10, 94, 47, 14288, 0, mkRat 752 5),
  (11, 23, 14, 1580, mkRat (-41) 6, 59),
  (11, 31, 7, 796, 7, mkRat 255 8),
  (11, 31, 8, 944, mkRat 11 2, 35),
  (11, 62, 11, 916, mkRat 193 7, mkRat 379 9),
  (11, 62, 56, 15064, -29, mkRat 1891 9),
  (11, 79, 22, 4452, mkRat 83 4, mkRat 382 5),
  (11, 80, 43, 11880, mkRat (-14) 3, 142),
  (12, 14, 2, 196, mkRat 7 3, mkRat 77 5),
  (12, 16, 5, 476, -1, 27),
  (12, 23, 2, 16, mkRat 37 3, 13),
  (12, 25, 13, 1560, -5, 55),
  (12, 31, 7, 842, mkRat 13 2, mkRat 525 16),
  (12, 55, 41, 9414, mkRat (-71) 4, mkRat 2105 14),
  (12, 57, 17, 3016, 11, 63),
  (12, 62, 13, 1856, mkRat 150 7, mkRat 458 9),
  (12, 78, 67, 21804, -32, 244),
  (12, 80, 30, 7380, 10, mkRat 910 9),
  (12, 95, 19, 2470, mkRat 1957 48, mkRat 133 2),
  (13, 16, 4, 408, 0, 24),
  (13, 54, 9, 924, mkRat 111 5, 39),
  (13, 70, 13, 1596, mkRat 2025 71, 51),
  (13, 80, 14, 1080, 38, mkRat 154 3),
  (14, 7, 3, 234, mkRat (-19) 4, mkRat 49 2),
  (14, 21, 11, 1276, -6, 52),
  (14, 31, 3, 26, mkRat 267 16, mkRat 35 2),
  (14, 38, 77, 20540, mkRat (-194) 3, 462),
  (14, 48, 21, 3920, -1, 79),
  (14, 62, 16, 2976, 15, mkRat 1307 21),
  (14, 89, 37, 10644, mkRat 19 3, mkRat 623 5),
  (15, 22, 31, 4600, -27, 173),
  (15, 32, 17, 2584, mkRat (-20) 3, mkRat 788 11),
  (15, 48, 6, 140, mkRat 176 7, 28),
  (15, 48, 83, 25088, -66, 446),
  (15, 95, 61, 21736, mkRat (-209) 12, 209),
  (16, 7, 7, 546, mkRat (-21) 2, mkRat 231 4),
  (16, 31, 20, 3136, -11, 87),
  (16, 62, 14, 2604, 17, mkRat 175 3),
  (16, 62, 26, 5964, 1, mkRat 287 3),
  (16, 79, 69, 23730, mkRat (-71) 2, mkRat 2089 8),
  (17, 23, 2, 244, 8, mkRat 109 6),
  (17, 31, 3, 296, mkRat 51 4, 22),
  (17, 47, 83, 25336, mkRat (-135) 2, mkRat 1381 3),
  (17, 54, 15, 2940, 9, mkRat 687 11),
  (18, 14, 2, 280, mkRat 1 3, 19),
  (18, 57, 11, 1972, 17, 51),
  (18, 62, 8, 88, mkRat 2117 63, 35),
  (18, 79, 12, 960, 38, 50),
  (18, 80, 12, 720, 40, mkRat 440 9)
]

/-- Complete list of all 139 `(j, m, k, s, r₁, r₂)` entries in Table 5 (`1 ≤ j ≤ 18`,
`1 ≤ m, k ≤ 100`). -/
def table5Entries : List (ℤ × ℤ × ℤ × ℤ × ℚ × ℚ) :=
  table5Part1 ++ table5Part2

lemma table5Entries_def : table5Entries = table5Part1 ++ table5Part2 := by
  rfl

/-- Table 5 integer-root solutions `(j, m, k, n)` for `j = 1..9` (81 tuples). -/
def table5IntPart1 : List (ℤ × ℤ × ℤ × ℤ) := [
  (1, 7, 2, 2), (1, 16, 4, 12),
  (1, 22, 22, 77), (1, 22, 22, -11),
  (1, 31, 7, 17), (1, 31, 13, 38),
  (1, 31, 24, -8), (1, 54, 32, -3),
  (1, 79, 35, 101), (2, 5, 5, 20),
  (2, 9, 5, 17), (2, 9, 5, -1),
  (2, 21, 9, 2), (2, 21, 9, 28),
  (2, 22, 8, 25), (2, 31, 38, -23),
  (2, 31, 38, 149), (2, 40, 15, 45),
  (2, 48, 49, 175), (2, 48, 49, -25),
  (2, 62, 14, 31), (2, 63, 14, 35),
  (3, 16, 11, 38), (3, 24, 25, -14),
  (3, 24, 25, 94), (3, 30, 27, 95),
  (3, 31, 10, 32), (3, 32, 10, 32),
  (3, 47, 83, 405), (3, 55, 14, 43),
  (3, 62, 14, 41), (3, 62, 25, 75),
  (3, 70, 35, 105), (3, 79, 36, 107),
  (4, 9, 1, 5), (4, 17, 3, 7),
  (4, 45, 69, -48), (4, 45, 69, 312),
  (4, 54, 11, 30), (5, 7, 2, 0),
  (5, 8, 3, 14), (5, 23, 14, -4),
  (5, 30, 58, 311), (5, 40, 42, 160),
  (5, 48, 14, 46), (5, 79, 41, 126),
  (6, 9, 1, 3), (6, 21, 3, 10),
  (6, 24, 4, 10), (6, 32, 32, 124),
  (6, 48, 35, 119), (6, 54, 16, 53),
  (6, 57, 11, 29), (6, 79, 84, -46),
  (6, 79, 84, 314), (7, 22, 23, -15),
  (7, 22, 23, 97), (7, 31, 17, 60),
  (7, 32, 25, 92), (7, 48, 77, -56),
  (7, 48, 77, 368), (7, 70, 94, 399),
  (8, 21, 3, 8), (8, 21, 3, 16),
  (8, 32, 11, 41), (8, 41, 17, 59),
  (8, 49, 27, 91), (8, 56, 38, -12),
  (8, 62, 20, 67), (8, 85, 43, 0),
  (8, 85, 43, 136), (8, 94, 49, 154),
  (9, 7, 2, 14), (9, 16, 5, 24),
  (9, 16, 53, 452), (9, 24, 10, 40),
  (9, 31, 24, -12), (9, 31, 40, 182),
  (9, 54, 24, 81), (9, 79, 30, 11),
  (9, 79, 51, -13)
]

/-- Table 5 integer-root solutions `(j, m, k, n)` for `j = 10..18` (57 tuples). -/
def table5IntPart2 : List (ℤ × ℤ × ℤ × ℤ) := [
  (10, 25, 3, 17), (10, 25, 3, 11),
  (10, 31, 8, 34), (10, 31, 8, 6),
  (10, 47, 76, -57), (10, 48, 11, 43),
  (10, 48, 18, 64), (10, 48, 49, -29),
  (10, 48, 49, 195), (10, 80, 27, 15),
  (10, 94, 47, 0), (11, 23, 14, 59),
  (11, 31, 7, 7), (11, 31, 8, 35),
  (11, 62, 56, -29), (11, 80, 43, 142),
  (12, 16, 5, 27), (12, 16, 5, -1),
  (12, 23, 2, 13), (12, 25, 13, -5),
  (12, 25, 13, 55), (12, 57, 17, 11),
  (12, 57, 17, 63), (12, 78, 67, -32),
  (12, 78, 67, 244), (12, 80, 30, 10),
  (13, 16, 4, 0), (13, 16, 4, 24),
  (13, 54, 9, 39), (13, 70, 13, 51),
  (13, 80, 14, 38), (14, 21, 11, -6),
  (14, 21, 11, 52), (14, 38, 77, 462),
  (14, 48, 21, -1), (14, 48, 21, 79),
  (14, 62, 16, 15), (15, 22, 31, -27),
  (15, 22, 31, 173), (15, 48, 6, 28),
  (15, 48, 83, 446), (15, 48, 83, -66),
  (15, 95, 61, 209), (16, 31, 20, -11),
  (16, 31, 20, 87), (16, 62, 14, 17),
  (16, 62, 26, 1), (17, 23, 2, 8),
  (17, 31, 3, 22), (17, 54, 15, 9),
  (18, 14, 2, 19), (18, 57, 11, 17),
  (18, 57, 11, 51), (18, 62, 8, 35),
  (18, 79, 12, 50), (18, 79, 12, 38),
  (18, 80, 12, 40)
]

/-- Complete list of all 138 integer-root solutions `(j, m, k, n)` in Table 5 (`1 ≤ j ≤ 18`,
`1 ≤ m, k ≤ 100`). -/
def table5IntSolutions : List (ℤ × ℤ × ℤ × ℤ) :=
  table5IntPart1 ++ table5IntPart2

lemma table5IntSolutions_def : table5IntSolutions = table5IntPart1 ++ table5IntPart2 := by
  rfl

/-! ### Computable Boolean checkers and bridge soundness -/

private def discFormula (j m k : ℤ) : ℤ :=
  4 * k * (j * (k + m + 1) * (j + 2 * k + m + 1) + k * (k + m + 1) ^ 2) -
    m * (m + 1) ^ 2 * (m + 2) / 3

private lemma discFormula_eq (j m k : ℤ) : discFormula j m k = discriminant j m k := by
  rw [discFormula, discriminant_def]

private def quadBFormula (j m k : ℤ) : ℤ :=
  -(2 * k * (j + k) + m * (m + 1))

private lemma quadBFormula_eq (j m k : ℤ) : quadBFormula j m k = quadCoeffB j m k := by
  rw [quadBFormula, quadCoeffB_apply]

private def quadSixValFormula (j m k n : ℤ) : ℤ :=
  6 * (m + 1) * n ^ 2 - 6 * (2 * k * (j + k) + m * (m + 1)) * n -
    (6 * k * (j + k) * (j + 2 * k + 1) - m * (2 * m ^ 2 + 3 * m + 1))

private lemma quadSixValFormula_eq (j m k n : ℤ) :
    (quadSixValFormula j m k n : ℚ) =
      6 * ((quadCoeffA m : ℚ) * (n : ℚ) ^ 2 +
        (quadCoeffB j m k : ℚ) * (n : ℚ) + quadCoeffC j m k) := by
  rw [quadSixValFormula, quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]
  push_cast
  ring

private lemma div_eq_rat_iff_cross_mul {num m : ℤ} {r : ℚ} (hm : 0 ≤ m) :
    (num : ℚ) / (2 * ((m : ℚ) + 1)) = r ↔ num * (r.den : ℤ) = r.num * (2 * (m + 1)) := by
  have hm_ne : (2 : ℚ) * ((m : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < (m : ℚ) + 1 := by exact_mod_cast (by omega : 0 < m + 1)
    positivity
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  constructor
  · intro h
    rw [← Rat.num_div_den r, div_eq_div_iff hm_ne hden_ne] at h
    exact_mod_cast h
  · intro h
    have hQ : (num : ℚ) * (r.den : ℚ) = (r.num : ℚ) * (2 * ((m : ℚ) + 1)) := by
      exact_mod_cast h
    rw [← Rat.num_div_den r, div_eq_div_iff hm_ne hden_ne]
    exact hQ

/-- Computable Boolean checker for a quadratic Table 5 row `(j, m, k, s, r₁, r₂)`. -/
def checkTable5QuadRow (j m k s : ℤ) (r₁ r₂ : ℚ) : Bool :=
  decide (0 ≤ m) && decide (0 ≤ k) &&
    decide (discFormula j m k = s ^ 2) &&
    decide ((-quadBFormula j m k - s) * (r₁.den : ℤ) = r₁.num * (2 * (m + 1))) &&
    decide ((-quadBFormula j m k + s) * (r₂.den : ℤ) = r₂.num * (2 * (m + 1)))

/-- Equivalence between `checkTable5QuadRow` returning `true` and the exact discriminant and
rational-root specifications over `ℚ`. -/
theorem checkTable5QuadRow_eq_true_iff (j m k s : ℤ) (r₁ r₂ : ℚ) :
    checkTable5QuadRow j m k s r₁ r₂ = true ↔
      0 ≤ m ∧ 0 ≤ k ∧ discriminant j m k = s ^ 2 ∧
        (-(quadCoeffB j m k : ℚ) - s) / (2 * (m + 1)) = r₁ ∧
        (-(quadCoeffB j m k : ℚ) + s) / (2 * (m + 1)) = r₂ := by
  rw [checkTable5QuadRow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, discFormula_eq, quadBFormula_eq]
  constructor
  · rintro ⟨⟨⟨⟨hm, hk⟩, hD⟩, hr₁⟩, hr₂⟩
    refine ⟨hm, hk, hD, ?_, ?_⟩
    · have h := (div_eq_rat_iff_cross_mul hm).mpr hr₁
      push_cast at h
      exact h
    · have h := (div_eq_rat_iff_cross_mul hm).mpr hr₂
      push_cast at h
      exact h
  · rintro ⟨hm, hk, hD, hr₁, hr₂⟩
    refine ⟨⟨⟨⟨hm, hk⟩, hD⟩, ?_⟩, ?_⟩
    · refine (div_eq_rat_iff_cross_mul hm).mp ?_
      push_cast
      exact hr₁
    · refine (div_eq_rat_iff_cross_mul hm).mp ?_
      push_cast
      exact hr₂

/-- Computable Boolean checker for an integer-root Table 5 solution `(j, m, k, n)`. -/
def checkTable5IntSol (j m k n : ℤ) : Bool :=
  decide (0 ≤ m) && decide (0 ≤ k) && decide (quadSixValFormula j m k n = 0)

/-- Equivalence between `checkTable5IntSol` returning `true` and nonnegativity of `m, k` together
with the rational quadratic equation at `n`. -/
theorem checkTable5IntSol_eq_true_iff (j m k n : ℤ) :
    checkTable5IntSol j m k n = true ↔
      0 ≤ m ∧ 0 ≤ k ∧
        (quadCoeffA m : ℚ) * (n : ℚ) ^ 2 + (quadCoeffB j m k : ℚ) * (n : ℚ) +
          quadCoeffC j m k = 0 := by
  rw [checkTable5IntSol]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hm, hk⟩, hq⟩
    refine ⟨hm, hk, ?_⟩
    have hqQ : (quadSixValFormula j m k n : ℚ) = 0 := by exact_mod_cast hq
    rw [quadSixValFormula_eq] at hqQ
    linarith
  · rintro ⟨hm, hk, hq⟩
    refine ⟨⟨hm, hk⟩, ?_⟩
    have hqQ : (quadSixValFormula j m k n : ℚ) = 0 := by
      rw [quadSixValFormula_eq, hq, mul_zero]
    exact_mod_cast hqQ

/-- Bridge soundness for quadratic Table 5 rows: `checkTable5QuadRow j m k s r₁ r₂ = true` implies
`discriminant j m k = s^2` and characterizes all rational roots `r` as `r = r₁ ∨ r = r₂`. -/
theorem table5_quad_row_sound {j m k s : ℤ} {r₁ r₂ : ℚ}
    (h : checkTable5QuadRow j m k s r₁ r₂ = true) :
    discriminant j m k = s ^ 2 ∧
      ∀ r : ℚ,
        (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
          r = r₁ ∨ r = r₂ := by
  obtain ⟨hm, _, hD, hr₁, hr₂⟩ := (checkTable5QuadRow_eq_true_iff j m k s r₁ r₂).mp h
  exact ⟨hD, fun r ↦ by rw [quad_rat_eq_zero_iff_of_sq hm hD r, hr₁, hr₂]⟩

/-- Bridge soundness for integer-root Table 5 tuples: `checkTable5IntSol j m k n = true` implies
`EqualIntervalSumSq j m k n`. -/
theorem table5_int_sol_sound {j m k n : ℤ} (h : checkTable5IntSol j m k n = true) :
    EqualIntervalSumSq j m k n := by
  obtain ⟨hm, hk, hq⟩ := (checkTable5IntSol_eq_true_iff j m k n).mp h
  exact (equalIntervalSumSq_iff_quadratic_rat j hm hk n).mpr hq

/-! ### Exhaustive verification of Table 5 -/

/-- Exact counts of Table 5 entries (`139` triples `(j, m, k)`), printed table rows (`275`,
counting `1` row for each of the `3` degenerate `s = 0` entries and `2` rows for each of the
`136` nondegenerate entries), and integer-root tuples (`138`). -/
theorem table5_counts :
    table5Entries.length = 139 ∧
      (table5Entries.map fun e ↦ if e.2.2.2.1 = 0 then 1 else 2).sum = 275 ∧
      table5IntSolutions.length = 138 := by
  have hlen1 : table5Part1.length = 83 := by decide
  have hlen2 : table5Part2.length = 56 := by decide
  have hsum1 : (table5Part1.map fun e ↦ if e.2.2.2.1 = 0 then 1 else 2).sum = 163 := by decide
  have hsum2 : (table5Part2.map fun e ↦ if e.2.2.2.1 = 0 then 1 else 2).sum = 112 := by decide
  have hilen1 : table5IntPart1.length = 81 := by decide
  have hilen2 : table5IntPart2.length = 57 := by decide
  rw [table5Entries_def, table5IntSolutions_def, List.length_append, List.map_append,
    List.sum_append, List.length_append]
  omega

/-- Every entry `(j, m, k, s, r₁, r₂)` in `table5Entries` lies in the Table 5 search domain
`1 ≤ j ≤ 18`, `1 ≤ m ≤ 100`, `1 ≤ k ≤ 100`, with `0 ≤ s`. -/
theorem table5_entries_bounds :
    ∀ e ∈ table5Entries,
      1 ≤ e.1 ∧ e.1 ≤ 18 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 100 ∧
        1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 100 ∧ 0 ≤ e.2.2.2.1 := by
  have hb1 :
      table5Part1.all
          (fun e ↦
            decide (1 ≤ e.1 ∧ e.1 ≤ 18 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 100 ∧
              1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 100 ∧ 0 ≤ e.2.2.2.1)) = true := by
    decide
  have hb2 :
      table5Part2.all
          (fun e ↦
            decide (1 ≤ e.1 ∧ e.1 ≤ 18 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 100 ∧
              1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 100 ∧ 0 ≤ e.2.2.2.1)) = true := by
    decide
  intro e he
  rw [table5Entries_def, List.mem_append] at he
  rcases he with he1 | he2
  · exact of_decide_eq_true (List.all_eq_true.mp hb1 e he1)
  · exact of_decide_eq_true (List.all_eq_true.mp hb2 e he2)

/-- Exhaustive verification of all 139 entries in Table 5: every entry has exact square
discriminant `discriminant j m k = s^2` and exact rational root set `{r₁, r₂}`. -/
theorem table5_entries_verified :
    ∀ e ∈ table5Entries,
      discriminant e.1 e.2.1 e.2.2.1 = e.2.2.2.1 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA e.2.1 : ℚ) * r ^ 2 +
              (quadCoeffB e.1 e.2.1 e.2.2.1 : ℚ) * r +
              quadCoeffC e.1 e.2.1 e.2.2.1 = 0 ↔
            r = e.2.2.2.2.1 ∨ r = e.2.2.2.2.2 := by
  have h1 :
      table5Part1.all
          (fun e ↦
            checkTable5QuadRow e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
    decide
  have h2 :
      table5Part2.all
          (fun e ↦
            checkTable5QuadRow e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2) = true := by
    decide
  intro e he
  rw [table5Entries_def, List.mem_append] at he
  rcases he with he1 | he2
  · exact table5_quad_row_sound (List.all_eq_true.mp h1 e he1)
  · exact table5_quad_row_sound (List.all_eq_true.mp h2 e he2)

/-- Exhaustive verification of all 138 integer-root solutions `(j, m, k, n)` in Table 5: each
tuple satisfies `EqualIntervalSumSq j m k n`. -/
theorem table5_int_solutions_verified :
    ∀ p ∈ table5IntSolutions, EqualIntervalSumSq p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 :
      table5IntPart1.all (fun p ↦ checkTable5IntSol p.1 p.2.1 p.2.2.1 p.2.2.2) = true := by
    decide
  have h2 :
      table5IntPart2.all (fun p ↦ checkTable5IntSol p.1 p.2.1 p.2.2.1 p.2.2.2) = true := by
    decide
  intro p hp
  rw [table5IntSolutions_def, List.mem_append] at hp
  rcases hp with hp1 | hp2
  · exact table5_int_sol_sound (List.all_eq_true.mp h1 p hp1)
  · exact table5_int_sol_sound (List.all_eq_true.mp h2 p hp2)

private lemma rat_eq_intCast_of_den_eq_one {r : ℚ} {n : ℤ} (hden : r.den = 1) (hnum : r.num = n) :
    (n : ℚ) = r := by
  have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hr, hden, hnum]
  simp

/-- Mutual consistency between `table5Entries` and `table5IntSolutions`: every integer root
(`r.den = 1`) among `(r₁, r₂)` in `table5Entries` belongs to `table5IntSolutions`, and every tuple
`(j, m, k, n) ∈ table5IntSolutions` arises as one of the roots `(r₁, r₂)` of a `(j, m, k)` entry
in `table5Entries`. -/
theorem table5_int_solutions_complete_in_entries :
    (∀ e ∈ table5Entries,
      (e.2.2.2.2.1.den = 1 → (e.1, e.2.1, e.2.2.1, e.2.2.2.2.1.num) ∈ table5IntSolutions) ∧
      (e.2.2.2.2.2.den = 1 → (e.1, e.2.1, e.2.2.1, e.2.2.2.2.2.num) ∈ table5IntSolutions)) ∧
    (∀ p ∈ table5IntSolutions,
      ∃ e ∈ table5Entries,
        e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2.1 ∧
          ((p.2.2.2 : ℚ) = e.2.2.2.2.1 ∨ (p.2.2.2 : ℚ) = e.2.2.2.2.2)) := by
  have hc1 :
      table5Part1.all
          (fun e ↦
            (decide (e.2.2.2.2.1.den ≠ 1) ||
              table5IntPart1.any (fun p ↦ decide ((e.1, e.2.1, e.2.2.1, e.2.2.2.2.1.num) = p))) &&
            (decide (e.2.2.2.2.2.den ≠ 1) ||
              table5IntPart1.any (fun p ↦ decide ((e.1, e.2.1, e.2.2.1, e.2.2.2.2.2.num) = p)))) =
        true := by
    decide
  have hc2 :
      table5Part2.all
          (fun e ↦
            (decide (e.2.2.2.2.1.den ≠ 1) ||
              table5IntPart2.any (fun p ↦ decide ((e.1, e.2.1, e.2.2.1, e.2.2.2.2.1.num) = p))) &&
            (decide (e.2.2.2.2.2.den ≠ 1) ||
              table5IntPart2.any (fun p ↦ decide ((e.1, e.2.1, e.2.2.1, e.2.2.2.2.2.num) = p)))) =
        true := by
    decide
  have hd1 :
      table5IntPart1.all
          (fun p ↦
            table5Part1.any
              (fun e ↦
                decide (e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2.1 ∧
                  ((e.2.2.2.2.1.den = 1 ∧ e.2.2.2.2.1.num = p.2.2.2) ∨
                    (e.2.2.2.2.2.den = 1 ∧ e.2.2.2.2.2.num = p.2.2.2))))) = true := by
    decide
  have hd2 :
      table5IntPart2.all
          (fun p ↦
            table5Part2.any
              (fun e ↦
                decide (e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2.1 ∧
                  ((e.2.2.2.2.1.den = 1 ∧ e.2.2.2.2.1.num = p.2.2.2) ∨
                    (e.2.2.2.2.2.den = 1 ∧ e.2.2.2.2.2.num = p.2.2.2))))) = true := by
    decide
  constructor
  · intro e he
    rw [table5Entries_def, List.mem_append] at he
    rw [table5IntSolutions_def]
    rcases he with he1 | he2
    · have hrow := List.all_eq_true.mp hc1 e he1
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq,
        List.any_eq_true] at hrow
      constructor
      · intro hden
        rcases hrow.1 with hne | ⟨p, hp, rfl⟩
        · exact absurd hden hne
        · exact List.mem_append_left _ hp
      · intro hden
        rcases hrow.2 with hne | ⟨p, hp, rfl⟩
        · exact absurd hden hne
        · exact List.mem_append_left _ hp
    · have hrow := List.all_eq_true.mp hc2 e he2
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq,
        List.any_eq_true] at hrow
      constructor
      · intro hden
        rcases hrow.1 with hne | ⟨p, hp, rfl⟩
        · exact absurd hden hne
        · exact List.mem_append_right _ hp
      · intro hden
        rcases hrow.2 with hne | ⟨p, hp, rfl⟩
        · exact absurd hden hne
        · exact List.mem_append_right _ hp
  · intro p hp
    rw [table5IntSolutions_def, List.mem_append] at hp
    rw [table5Entries_def]
    rcases hp with hp1 | hp2
    · have hrow := List.all_eq_true.mp hd1 p hp1
      rw [List.any_eq_true] at hrow
      rcases hrow with ⟨e, he, hcond⟩
      obtain ⟨h1, h2, h3, ⟨hd, hn⟩ | ⟨hd, hn⟩⟩ := of_decide_eq_true hcond
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3,
          Or.inl (rat_eq_intCast_of_den_eq_one hd hn)⟩
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3,
          Or.inr (rat_eq_intCast_of_den_eq_one hd hn)⟩
    · have hrow := List.all_eq_true.mp hd2 p hp2
      rw [List.any_eq_true] at hrow
      rcases hrow with ⟨e, he, hcond⟩
      obtain ⟨h1, h2, h3, ⟨hd, hn⟩ | ⟨hd, hn⟩⟩ := of_decide_eq_true hcond
      · exact ⟨e, List.mem_append_right _ he, h1, h2, h3,
          Or.inl (rat_eq_intCast_of_den_eq_one hd hn)⟩
      · exact ⟨e, List.mem_append_right _ he, h1, h2, h3,
          Or.inr (rat_eq_intCast_of_den_eq_one hd hn)⟩

/-- Pairwise distinctness of the `139` `(j, m, k)` triples in `table5Entries` and the `138`
integer-root tuples `(j, m, k, n)` in `table5IntSolutions`. -/
theorem table5_nodup :
    (table5Entries.map fun e ↦ (e.1, e.2.1, e.2.2.1)).Nodup ∧ table5IntSolutions.Nodup := by
  have hnd1 : (table5Part1.map fun e ↦ (e.1, e.2.1, e.2.2.1)).Nodup := by decide
  have hnd2 : (table5Part2.map fun e ↦ (e.1, e.2.1, e.2.2.1)).Nodup := by decide
  have hj1 : table5Part1.all (fun e ↦ decide (e.1 ≤ 9)) = true := by decide
  have hj2 : table5Part2.all (fun e ↦ decide (10 ≤ e.1)) = true := by decide
  have hind1 : table5IntPart1.Nodup := by decide
  have hind2 : table5IntPart2.Nodup := by decide
  have hij1 : table5IntPart1.all (fun p ↦ decide (p.1 ≤ 9)) = true := by decide
  have hij2 : table5IntPart2.all (fun p ↦ decide (10 ≤ p.1)) = true := by decide
  constructor
  · rw [table5Entries_def, List.map_append, List.nodup_append]
    refine ⟨hnd1, hnd2, ?_⟩
    intro x hx y hy heq
    rw [List.mem_map] at hx hy
    rcases hx with ⟨ex, hex, rfl⟩
    rcases hy with ⟨ey, hey, rfl⟩
    have hx9 : ex.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp hj1 ex hex)
    have hy10 : 10 ≤ ey.1 := of_decide_eq_true (List.all_eq_true.mp hj2 ey hey)
    have h1 := congrArg Prod.fst heq
    omega
  · rw [table5IntSolutions_def, List.nodup_append]
    refine ⟨hind1, hind2, ?_⟩
    intro x hx y hy heq
    have hx9 : x.1 ≤ 9 := of_decide_eq_true (List.all_eq_true.mp hij1 x hx)
    have hy10 : 10 ≤ y.1 := of_decide_eq_true (List.all_eq_true.mp hij2 y hy)
    subst heq
    omega

/-! ### Box-exhaustiveness over `1 ≤ j ≤ 18`, `1 ≤ m, k ≤ 100` -/

private def table5PairsFor (j : ℕ) : List (ℕ × ℕ) :=
  (table5Entries.filter (fun e ↦ e.1 == (j : ℤ))).map fun e ↦ (e.2.1.toNat, e.2.2.1.toNat)

private lemma table5_box_j1 : checkDiscBox (table5PairsFor 1) 1 = true := by decide
private lemma table5_box_j2 : checkDiscBox (table5PairsFor 2) 2 = true := by decide
private lemma table5_box_j3 : checkDiscBox (table5PairsFor 3) 3 = true := by decide
private lemma table5_box_j4 : checkDiscBox (table5PairsFor 4) 4 = true := by decide
private lemma table5_box_j5 : checkDiscBox (table5PairsFor 5) 5 = true := by decide
private lemma table5_box_j6 : checkDiscBox (table5PairsFor 6) 6 = true := by decide
private lemma table5_box_j7 : checkDiscBox (table5PairsFor 7) 7 = true := by decide
private lemma table5_box_j8 : checkDiscBox (table5PairsFor 8) 8 = true := by decide
private lemma table5_box_j9 : checkDiscBox (table5PairsFor 9) 9 = true := by decide
private lemma table5_box_j10 : checkDiscBox (table5PairsFor 10) 10 = true := by decide
private lemma table5_box_j11 : checkDiscBox (table5PairsFor 11) 11 = true := by decide
private lemma table5_box_j12 : checkDiscBox (table5PairsFor 12) 12 = true := by decide
private lemma table5_box_j13 : checkDiscBox (table5PairsFor 13) 13 = true := by decide
private lemma table5_box_j14 : checkDiscBox (table5PairsFor 14) 14 = true := by decide
private lemma table5_box_j15 : checkDiscBox (table5PairsFor 15) 15 = true := by decide
private lemma table5_box_j16 : checkDiscBox (table5PairsFor 16) 16 = true := by decide
private lemma table5_box_j17 : checkDiscBox (table5PairsFor 17) 17 = true := by decide
private lemma table5_box_j18 : checkDiscBox (table5PairsFor 18) 18 = true := by decide

private lemma table5_box_check_all (j : ℕ) (hj1 : 1 ≤ j) (hj18 : j ≤ 18) :
    checkDiscBox (table5PairsFor j) j = true := by
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 by
      omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table5_box_j1
  · exact table5_box_j2
  · exact table5_box_j3
  · exact table5_box_j4
  · exact table5_box_j5
  · exact table5_box_j6
  · exact table5_box_j7
  · exact table5_box_j8
  · exact table5_box_j9
  · exact table5_box_j10
  · exact table5_box_j11
  · exact table5_box_j12
  · exact table5_box_j13
  · exact table5_box_j14
  · exact table5_box_j15
  · exact table5_box_j16
  · exact table5_box_j17
  · exact table5_box_j18

/-- Exhaustive box classification for Table 5: for all `1 ≤ j ≤ 18` and `1 ≤ m, k ≤ 100`,
`discriminant j m k` is a perfect square if and only if `(j, m, k)` is one of the `139`
entries in `table5Entries`. -/
theorem table5_box_discriminant_isSquare_iff {j m k : ℤ}
    (hj1 : 1 ≤ j) (hj18 : j ≤ 18) (hm1 : 1 ≤ m) (hm100 : m ≤ 100)
    (hk1 : 1 ≤ k) (hk100 : k ≤ 100) :
    IsSquare (discriminant j m k) ↔
      ∃ e ∈ table5Entries, e.1 = j ∧ e.2.1 = m ∧ e.2.2.1 = k := by
  constructor
  · intro hsq
    obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have hcheck := table5_box_check_all j' (by omega) (by omega)
    have hmem := checkDiscBox_sound (by omega : j' ≤ 18) hcheck m' k'
      (by omega) (by omega) (by omega) (by omega) hsq
    rw [table5PairsFor, List.mem_map] at hmem
    rcases hmem with ⟨e, he_filt, hpair⟩
    rw [List.mem_filter] at he_filt
    rcases he_filt with ⟨he, he1⟩
    have hj_eq : e.1 = (j' : ℤ) := by simpa using he1
    obtain ⟨_, _, hm_ge, _, hk_ge, _, _⟩ := table5_entries_bounds e he
    have hm_to : (e.2.1.toNat : ℤ) = e.2.1 := Int.toNat_of_nonneg (by omega)
    have hk_to : (e.2.2.1.toNat : ℤ) = e.2.2.1 := Int.toNat_of_nonneg (by omega)
    have hm_eq : e.2.1 = (m' : ℤ) := by
      have := congrArg Prod.fst hpair
      omega
    have hk_eq : e.2.2.1 = (k' : ℤ) := by
      have := congrArg Prod.snd hpair
      omega
    exact ⟨e, he, hj_eq, hm_eq, hk_eq⟩
  · rintro ⟨e, he, rfl, rfl, rfl⟩
    obtain ⟨hD, _⟩ := table5_entries_verified e he
    exact ⟨e.2.2.2.1, by rw [hD, sq]⟩

/-- Exhaustive characterization of all rational quadratic solutions and all integer
equal-sum-of-squares solutions in the Table 5 search box `1 ≤ j ≤ 18`, `1 ≤ m, k ≤ 100`:
(1) `(j, m, k)` admits a rational root `r` if and only if `(j, m, k)` belongs to
    `table5Entries` with `r = r₁ ∨ r = r₂`;
(2) `EqualIntervalSumSq j m k n` holds if and only if `(j, m, k, n) ∈ table5IntSolutions`. -/
theorem table5_box_complete :
    (∀ (j m k : ℤ) (r : ℚ), 1 ≤ j → j ≤ 18 → 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
        ∃ e ∈ table5Entries, e.1 = j ∧ e.2.1 = m ∧ e.2.2.1 = k ∧
          (r = e.2.2.2.2.1 ∨ r = e.2.2.2.2.2))) ∧
    (∀ j m k n : ℤ, 1 ≤ j → j ≤ 18 → 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      (EqualIntervalSumSq j m k n ↔ (j, m, k, n) ∈ table5IntSolutions)) := by
  have hrat : ∀ (j m k : ℤ) (r : ℚ), 1 ≤ j → j ≤ 18 → 1 ≤ m → m ≤ 100 →
      1 ≤ k → k ≤ 100 →
      ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
        ∃ e ∈ table5Entries, e.1 = j ∧ e.2.1 = m ∧ e.2.2.1 = k ∧
          (r = e.2.2.2.2.1 ∨ r = e.2.2.2.2.2)) := by
    intro j m k r hj1 hj18 hm1 hm100 hk1 hk100
    constructor
    · intro hr
      have hsq : IsSquare (discriminant j m k) :=
        (exists_rat_root_iff_isSquare_discriminant (by omega : 0 ≤ m)).mp ⟨r, hr⟩
      obtain ⟨e, he, h1, h2, h3⟩ :=
        (table5_box_discriminant_isSquare_iff hj1 hj18 hm1 hm100 hk1 hk100).mp hsq
      have hroots := (table5_entries_verified e he).2 r
      rw [h1, h2, h3] at hroots
      exact ⟨e, he, h1, h2, h3, hroots.mp hr⟩
    · rintro ⟨e, he, rfl, rfl, rfl, hroot⟩
      exact ((table5_entries_verified e he).2 r).mpr hroot
  refine ⟨hrat, fun j m k n hj1 hj18 hm1 hm100 hk1 hk100 ↦ ?_⟩
  constructor
  · intro heis
    rw [equalIntervalSumSq_iff_quadratic_rat j (by omega) (by omega) n] at heis
    obtain ⟨e, he, h1, h2, h3, hr⟩ :=
      (hrat j m k (n : ℚ) hj1 hj18 hm1 hm100 hk1 hk100).mp heis
    obtain ⟨hc1, hc2⟩ := table5_int_solutions_complete_in_entries.1 e he
    rcases hr with hr1 | hr2
    · have hden : e.2.2.2.2.1.den = 1 := by rw [← hr1, Rat.den_intCast]
      have hnum : e.2.2.2.2.1.num = n := by rw [← hr1, Rat.num_intCast]
      have hmem := hc1 hden
      rwa [h1, h2, h3, hnum] at hmem
    · have hden : e.2.2.2.2.2.den = 1 := by rw [← hr2, Rat.den_intCast]
      have hnum : e.2.2.2.2.2.num = n := by rw [← hr2, Rat.num_intCast]
      have hmem := hc2 hden
      rwa [h1, h2, h3, hnum] at hmem
  · intro hmem
    exact table5_int_solutions_verified (j, m, k, n) hmem

end Papers.arxiv_2508_06598
