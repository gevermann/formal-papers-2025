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

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2508_06598.OddIdentities
public import Papers.arxiv_2508_06598.PellPythagorean

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table 2, Row-Index Laws, and Row-Subset Structure

This module formalizes the `8 × 9` table of square quadratic pairs (`Table 2`, `main.tex` lines
358–381) and the surrounding row-index and row-subset structure from Vladimir Gurvich and Mariya
Naumova, *On pairs of triangular numbers whose product is a perfect square and pairs of intervals
of successive integers with equal sums of squares* (`arXiv:2508.06598v4`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_06598.table2Entry`, `table2Entry_def`, `table2_add_polyJNat_eq`,
  `table2_isSquarePair`: exact `8 × 9` Table 2 values `k_i = k + j_i(k)` for `1 ≤ k ≤ 8` and
  `0 ≤ i ≤ 8` (starting at `k_0 = k`), and verification that every entry yields a square pair
  `(k, k_i - k)` with `k(k + 1)k_i(k_i + 1)` a perfect square.
- `Papers.arxiv_2508_06598.table2_col_zero`: column `i = 0` (`j_0(k) = 0`, `Π(k, 0) =
  (k(k + 1))^2`).
- `Papers.arxiv_2508_06598.two_mul_polyCNat_sub_one`, `chebyshev_eval_three_sqTriangularIndex`,
  `add_polyJNat_sqTriangularIndex`, `polyJNat_one_eq_nearIsoscelesGap`,
  `table2_row_one_nearIsosceles_examples`, `even_sqTriangularIndex_iff`: Chebyshev evaluation at
  `3`, the row-index composition law `t_r + j_i(t_r) = t_{r(i+1)}`, and near-isosceles
  specializations for row `k = 1`.
- `Papers.arxiv_2508_06598.polyBNat_strictMono_index`, `polyJNat_strictMono_index`,
  `sixteen_mul_cube_le_add_polyJNat`, `two_pow_le_add_polyJNat`, `le_add_polyJNat`: strict
  monotonicity and growth bounds for `polyJNat`.
- `Papers.arxiv_2508_06598.row_eight_mem_iff_even`, `row_eight_opposite_parity_exceptions`,
  `row_eight_proper_subset_row_one`, `isSquarePair_row_diff`: exact characterization of row
  `k = 8`, opposite-parity bi-Pythagorean exceptions, proper-subset inclusion of row `k = 8` in
  row `k = 1`, and intra-row square pairs.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 1 (lines 358–389):
  Table 2 (`\label{t2}`, lines 358–381), row `k = 1` square-triangular numbers and proper-subset
  remark for row `k = 8` (lines 383–389), together with the caption's intra-row square-pair
  property `Π(k_i, k_j)` (line 379), Dostor's `i = 0` specialization, and
  near-isosceles / bi-Pythagorean connections.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators

/-! ### Table 2 verification -/

/-- Explicit entry `k_i = k + j_i(k)` of the `8 × 9` table of square quadratic pairs for
`1 ≤ k ≤ 8` and `0 ≤ i ≤ 8`, starting at `k_0 = k` (and `0` outside this range). -/
def table2Entry (k i : ℕ) : ℕ :=
  let row : List ℕ :=
    match k with
    | 1 => [1, 8, 49, 288, 1681, 9800, 57121, 332928, 1940449]
    | 2 => [2, 24, 242, 2400, 23762, 235224, 2328482, 23049600, 228167522]
    | 3 => [3, 48, 675, 9408, 131043, 1825200, 25421763, 354079488, 4931691075]
    | 4 => [4, 80, 1444, 25920, 465124, 8346320, 149768644, 2687489280, 48225038404]
    | 5 => [5, 120, 2645, 58080, 1275125, 27994680, 614607845, 13493377920, 296239706405]
    | 6 => [6, 168, 4374, 113568, 2948406, 76545000, 1987221606, 51591216768, 1339384414374]
    | 7 => [7, 224, 6727, 201600, 6041287, 181037024, 5425069447, 162571046400, 4871706322567]
    | 8 => [8, 288, 9800, 332928, 11309768, 384199200, 13051463048, 443365544448,
        15061377048200]
    | _ => []
  row.getD i 0

lemma table2Entry_def (k i : ℕ) :
    table2Entry k i =
      (match k with
        | 1 => [1, 8, 49, 288, 1681, 9800, 57121, 332928, 1940449]
        | 2 => [2, 24, 242, 2400, 23762, 235224, 2328482, 23049600, 228167522]
        | 3 => [3, 48, 675, 9408, 131043, 1825200, 25421763, 354079488, 4931691075]
        | 4 => [4, 80, 1444, 25920, 465124, 8346320, 149768644, 2687489280, 48225038404]
        | 5 => [5, 120, 2645, 58080, 1275125, 27994680, 614607845, 13493377920, 296239706405]
        | 6 => [6, 168, 4374, 113568, 2948406, 76545000, 1987221606, 51591216768,
            1339384414374]
        | 7 => [7, 224, 6727, 201600, 6041287, 181037024, 5425069447, 162571046400,
            4871706322567]
        | 8 => [8, 288, 9800, 332928, 11309768, 384199200, 13051463048, 443365544448,
            15061377048200]
        | _ => []).getD i 0 := by
  rfl

private def polyBNatLocal (i k : ℕ) : ℕ :=
  let ℓ := i / 2
  if i % 2 = 0 then
    ∑ t ∈ Finset.range (ℓ + 1), 2 ^ (2 * t) * (ℓ + t).choose (2 * t) * k ^ t
  else
    1 + ∑ t ∈ Finset.range (ℓ + 1),
      2 ^ (2 * t + 1) * ((ℓ + t + 1).choose (2 * t + 2) + (ℓ + t + 2).choose (2 * t + 2)) *
        k ^ (t + 1)

private def polyCNatLocal (i k : ℕ) : ℕ :=
  if i % 2 = 0 then (k + 1) * (polyBNatLocal i k) ^ 2 else (polyBNatLocal i k) ^ 2

private def polyJNatLocal (i k : ℕ) : ℕ :=
  polyCNatLocal i k - (k + 1)

private lemma polyBNat_eq_local (i k : ℕ) : polyBNat i k = polyBNatLocal i k := by
  rw [polyBNat_def]; rfl

private lemma polyCNat_eq_local (i k : ℕ) : polyCNat i k = polyCNatLocal i k := by
  rw [polyCNat_def]; simp only [polyBNat_eq_local]; rfl

private lemma polyJNat_eq_local (i k : ℕ) : polyJNat i k = polyJNatLocal i k := by
  rw [polyJNat_def, polyCNat_eq_local]; rfl

/-- Every entry `(k, i)` with `1 ≤ k ≤ 8` and `0 ≤ i ≤ 8` of `k + j_i(k)` matches
`table2Entry k i`. -/
theorem table2_add_polyJNat_eq :
    ∀ k ∈ Finset.Icc 1 8, ∀ i ∈ Finset.range 9, k + polyJNat i k = table2Entry k i := by
  intro k hk i hi
  rw [polyJNat_eq_local]
  revert k hk i hi
  decide

/-- Every entry `k_i = table2Entry k i` (`1 ≤ k ≤ 8`, `0 ≤ i ≤ 8`) yields a square quadratic pair
`(k, k_i - k)` and a perfect square `k(k + 1)k_i(k_i + 1)`. -/
theorem table2_isSquarePair :
    ∀ k ∈ Finset.Icc 1 8, ∀ i ∈ Finset.range 9,
      IsSquarePair k (table2Entry k i - k) ∧
        IsSquare (k * (k + 1) * table2Entry k i * (table2Entry k i + 1)) := by
  intro k hk i hi
  have heq : k + polyJNat i k = table2Entry k i := table2_add_polyJNat_eq k hk i hi
  have hsq : IsSquarePair k (polyJNat i k) := isSquarePair_polyJNat i k
  refine ⟨?_, ?_⟩
  · rwa [← heq, Nat.add_sub_cancel_left]
  · rw [isSquarePair_iff, quadraticNumber_def] at hsq
    rwa [← heq]

/-! ### Dostor `i = 0`, near-isosceles `k = 1`, and Chebyshev row-index law -/

/-- The column `i = 0` gives Dostor's identity `j_0(k) = 0` with `Π(k, 0) = (k(k + 1))^2`. -/
theorem table2_col_zero (k : ℕ) :
    polyJNat 0 k = 0 ∧ quadraticNumber k (polyJNat 0 k) = (k * (k + 1)) ^ 2 := by
  refine ⟨polyJNat_zero k, ?_⟩
  rw [polyJNat_zero, quadraticNumber_zero_right]

/-- Rational Chebyshev evaluation `2 C_i(k) - 1 = T_{i+1}(2k + 1)` on natural numbers `i, k`. -/
theorem two_mul_polyCNat_sub_one (i k : ℕ) :
    2 * (polyCNat i k : ℚ) - 1 =
      (Polynomial.Chebyshev.T ℚ (i + 1 : ℤ)).eval (2 * (k : ℚ) + 1) := by
  have hev := congr_arg (Polynomial.eval (k : ℚ)) (two_mul_polyC_sub_one i)
  simpa [cast_polyCNat, Polynomial.eval_comp] using hev

/-- Chebyshev evaluation at `3`: `T_r(3) = 2 t_r + 1` for every square-triangular index `t_r`. -/
theorem chebyshev_eval_three_sqTriangularIndex (r : ℕ) :
    (Polynomial.Chebyshev.T ℚ (r : ℤ)).eval 3 = 2 * (sqTriangularIndex r : ℚ) + 1 := by
  simp only [← pellT_eq_sqTriangularIndex]
  induction r using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.T_zero]
  | one => simp [Polynomial.Chebyshev.T_one]; norm_num
  | more n ih0 ih1 =>
    have hnat : pellT (n + 2) + pellT n = 6 * pellT (n + 1) + 2 := by
      rw [show n + 2 = (n + 1) + 1 by rfl, pellT_succ (n + 1), pellD_succ, pellT_succ]
      ring
    have hrecQ : (pellT (n + 2) : ℚ) = 6 * (pellT (n + 1) : ℚ) - (pellT n : ℚ) + 2 := by
      have hq : (pellT (n + 2) : ℚ) + (pellT n : ℚ) = 6 * (pellT (n + 1) : ℚ) + 2 := by
        exact_mod_cast hnat
      linarith
    have hT : Polynomial.Chebyshev.T ℚ ((n + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℚ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℚ (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.T_add_two ℚ (n : ℤ)
    rw [hT]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [ih1, ih0, hrecQ]
    ring

/-- Chebyshev row-index composition law: evaluating row `k = t_r` at column `i` produces
`t_r + j_i(t_r) = t_{r(i + 1)}`. -/
theorem add_polyJNat_sqTriangularIndex (r i : ℕ) :
    sqTriangularIndex r + polyJNat i (sqTriangularIndex r) = sqTriangularIndex (r * (i + 1)) := by
  have hle : sqTriangularIndex r + 1 ≤ polyCNat i (sqTriangularIndex r) :=
    add_one_le_polyCNat i (sqTriangularIndex r)
  have hsum : sqTriangularIndex r + polyJNat i (sqTriangularIndex r) + 1 =
      polyCNat i (sqTriangularIndex r) := by
    rw [polyJNat_def]; omega
  apply Nat.cast_injective (R := ℚ)
  have hq : 2 * ((sqTriangularIndex r + polyJNat i (sqTriangularIndex r) : ℕ) : ℚ) + 1 =
      2 * (sqTriangularIndex (r * (i + 1)) : ℚ) + 1 := by
    have hsumQ : ((sqTriangularIndex r + polyJNat i (sqTriangularIndex r) : ℕ) : ℚ) =
        (polyCNat i (sqTriangularIndex r) : ℚ) - 1 := by
      have h := congr_arg (Nat.cast (R := ℚ)) hsum
      push_cast at h ⊢
      linarith
    rw [hsumQ]
    have h2c : 2 * ((polyCNat i (sqTriangularIndex r) : ℚ) - 1) + 1 =
        2 * (polyCNat i (sqTriangularIndex r) : ℚ) - 1 := by ring
    rw [h2c, two_mul_polyCNat_sub_one, ← chebyshev_eval_three_sqTriangularIndex r]
    rw [← Polynomial.eval_comp, ← Polynomial.Chebyshev.T_mul]
    have hmul : ((i : ℤ) + 1) * (r : ℤ) = ((r * (i + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul, chebyshev_eval_three_sqTriangularIndex (r * (i + 1))]
  linarith

/-- Row `k = 1` recovers the near-isosceles Pythagorean gap sequence:
`j_i(1) = nearIsoscelesGap (i + 1)`. -/
theorem polyJNat_one_eq_nearIsoscelesGap (i : ℕ) :
    (polyJNat i 1 : ℤ) = nearIsoscelesGap (i + 1) := by
  have h := add_polyJNat_sqTriangularIndex 1 i
  rw [sqTriangularIndex_one, one_mul] at h
  have hZ : (1 : ℤ) + (polyJNat i 1 : ℤ) = (sqTriangularIndex (i + 1) : ℤ) := by
    exact_mod_cast h
  linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex (i + 1)]

/-- Explicit near-isosceles Pythagorean triple verification for `i = 1, 2, 3` in row `k = 1`. -/
theorem table2_row_one_nearIsosceles_examples :
    ((polyJNat 1 1 : ℤ) = 7 ∧ nearIsoscelesLeg 2 = 20 ∧
      nearIsoscelesLeg 2 + nearIsoscelesGap 2 + 2 = 29 ∧
      (polyJNat 1 1 : ℤ) = (29 : ℤ) - 20 - 2) ∧
    ((polyJNat 2 1 : ℤ) = 48 ∧ nearIsoscelesLeg 3 = 119 ∧
      nearIsoscelesLeg 3 + nearIsoscelesGap 3 + 2 = 169 ∧
      (polyJNat 2 1 : ℤ) = (169 : ℤ) - 119 - 2) ∧
    ((polyJNat 3 1 : ℤ) = 287 ∧ nearIsoscelesLeg 4 = 696 ∧
      nearIsoscelesLeg 4 + nearIsoscelesGap 4 + 2 = 985 ∧
      (polyJNat 3 1 : ℤ) = (985 : ℤ) - 696 - 2) := by
  have hj1 : polyJNat 1 1 = 7 := by
    have h := table2_add_polyJNat_eq 1 (by decide) 1 (by decide)
    have ht : table2Entry 1 1 = 8 := by decide
    omega
  have hj2 : polyJNat 2 1 = 48 := by
    have h := table2_add_polyJNat_eq 1 (by decide) 2 (by decide)
    have ht : table2Entry 1 2 = 49 := by decide
    omega
  have hj3 : polyJNat 3 1 = 287 := by
    have h := table2_add_polyJNat_eq 1 (by decide) 3 (by decide)
    have ht : table2Entry 1 3 = 288 := by decide
    omega
  rcases first_nearIsosceles_examples with ⟨_, ⟨hn2, hg2⟩, ⟨hn3, hg3⟩, ⟨hn4, hg4⟩, _⟩
  refine ⟨⟨by omega, hn2, by linarith, by omega⟩, ⟨by omega, hn3, by linarith, by omega⟩,
    ⟨by omega, hn4, by linarith, by omega⟩⟩

private lemma pellX_mod_two (s : ℕ) : pellX s % 2 = s % 2 := by
  induction s using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 _ => rw [pellX_add_two]; omega

/-- The square-triangular index `t_s` is even if and only if `s` is even. -/
theorem even_sqTriangularIndex_iff (s : ℕ) : Even (sqTriangularIndex s) ↔ Even s := by
  rcases Nat.even_or_odd s with hs | hs
  · rw [sqTriangularIndex_of_even hs]
    exact ⟨fun _ ↦ hs, fun _ ↦ ⟨pellX s ^ 2, by ring⟩⟩
  · rw [sqTriangularIndex_of_odd hs]
    have hns : ¬ Even s := Nat.not_even_iff_odd.mpr hs
    refine ⟨fun he ↦ False.elim ?_, fun h ↦ absurd h hns⟩
    have hm1 : pellX (s - 1) % 2 = (s - 1) % 2 := pellX_mod_two (s - 1)
    have hm2 : pellX s % 2 = s % 2 := pellX_mod_two s
    have hs1 : 1 ≤ s := by rcases hs with ⟨m, rfl⟩; omega
    have hmod : s % 2 = 1 := Nat.odd_iff.mp hs
    rcases (Nat.even_pow.mp he).1 with ⟨m, hm⟩
    omega

/-! ### Monotonicity and growth bounds for `polyJNat` -/

private lemma polyBNat_odd_step (ℓ k : ℕ) :
    polyBNat (2 * ℓ + 1) k = (k + 1) * polyBNat (2 * ℓ) k + k * polyANat (2 * ℓ) k := by
  apply Nat.cast_injective (R := ℚ)
  have hev := congr_arg (Polynomial.eval (k : ℚ)) (oddPolyB_eq_evenPolyB_evenPolyA ℓ)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    ← polyB_two_mul_add_one, ← polyB_two_mul, ← polyA_two_mul, ← cast_polyBNat,
    ← cast_polyANat] at hev
  push_cast
  exact hev

private lemma polyBNat_even_succ_step (ℓ k : ℕ) :
    polyBNat (2 * (ℓ + 1)) k = polyBNat (2 * ℓ + 1) k + k * polyANat (2 * ℓ + 1) k := by
  apply Nat.cast_injective (R := ℚ)
  have hev := congr_arg (Polynomial.eval (k : ℚ)) (evenPolyB_succ_eq_oddPolyB_oddPolyA ℓ)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    ← polyB_two_mul, ← polyB_two_mul_add_one, ← polyA_two_mul_add_one, ← cast_polyBNat,
    ← cast_polyANat] at hev
  push_cast
  exact hev

/-- For every `k ≥ 1`, `i ↦ polyBNat i k` is strictly increasing. -/
theorem polyBNat_strictMono_index {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun i ↦ polyBNat i k) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    rw [h2, polyBNat_odd_step]
    have hA : 1 ≤ polyANat (2 * ℓ) k := one_le_polyANat (2 * ℓ) k
    have hB : 1 ≤ polyBNat (2 * ℓ) k := one_le_polyBNat (2 * ℓ) k
    nlinarith
  · rw [show 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) by omega, polyBNat_even_succ_step]
    have hA : 1 ≤ polyANat (2 * ℓ + 1) k := one_le_polyANat (2 * ℓ + 1) k
    nlinarith

private lemma polyCNat_strictMono_index {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun i ↦ polyCNat i k) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    rw [h2, polyCNat_def, polyCNat_def]
    have hm0 : (2 * ℓ) % 2 = 0 := by omega
    have hm1 : (2 * ℓ + 1) % 2 = 1 := by omega
    simp only [hm0, ↓reduceIte, hm1, one_ne_zero]
    have hstep := polyBNat_odd_step ℓ k
    have hB : 1 ≤ polyBNat (2 * ℓ) k := one_le_polyBNat (2 * ℓ) k
    have hA : 1 ≤ polyANat (2 * ℓ) k := one_le_polyANat (2 * ℓ) k
    have hlt : (k + 1) * polyBNat (2 * ℓ) k < polyBNat (2 * ℓ + 1) k := by nlinarith
    have hsq : ((k + 1) * polyBNat (2 * ℓ) k) ^ 2 < polyBNat (2 * ℓ + 1) k ^ 2 :=
      Nat.pow_lt_pow_left hlt (by norm_num)
    have hlin : (k + 1) * polyBNat (2 * ℓ) k ^ 2 < ((k + 1) * polyBNat (2 * ℓ) k) ^ 2 := by
      have hmul : ((k + 1) * polyBNat (2 * ℓ) k) ^ 2 =
          (k + 1) * ((k + 1) * polyBNat (2 * ℓ) k ^ 2) := by
        ring
      have hpos : 0 < (k + 1) * polyBNat (2 * ℓ) k ^ 2 := by positivity
      nlinarith
    exact hlin.trans hsq
  · rw [polyCNat_def, polyCNat_def]
    have hm1 : (2 * ℓ + 1) % 2 = 1 := by omega
    have hm2 : (2 * ℓ + 1 + 1) % 2 = 0 := by omega
    simp only [hm1, one_ne_zero, ↓reduceIte, hm2]
    have hlt : polyBNat (2 * ℓ + 1) k < polyBNat (2 * ℓ + 1 + 1) k :=
      polyBNat_strictMono_index hk (Nat.lt_succ_self _)
    have hB : 1 ≤ polyBNat (2 * ℓ + 1) k := one_le_polyBNat (2 * ℓ + 1) k
    nlinarith

/-- For every `k ≥ 1`, `i ↦ polyJNat i k` is strictly increasing. -/
theorem polyJNat_strictMono_index {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun i ↦ polyJNat i k) := by
  intro i₁ i₂ hi
  have hc : polyCNat i₁ k < polyCNat i₂ k := polyCNat_strictMono_index hk hi
  have hle : k + 1 ≤ polyCNat i₁ k := add_one_le_polyCNat i₁ k
  change polyJNat i₁ k < polyJNat i₂ k
  rw [polyJNat_def, polyJNat_def]
  omega

private lemma add_polyJNat_eq_polyCNat_sub_one (i k : ℕ) :
    k + polyJNat i k = polyCNat i k - 1 := by
  have hle : k + 1 ≤ polyCNat i k := add_one_le_polyCNat i k
  rw [polyJNat_def]
  omega

private lemma polyBNat_two (k : ℕ) : polyBNat 2 k = 4 * k + 1 := by
  rw [polyBNat_def]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

private lemma polyJNat_two (k : ℕ) :
    polyJNat 2 k = 16 * k ^ 3 + 24 * k ^ 2 + 8 * k := by
  rw [polyJNat_def, polyCNat_def]
  simp only [Nat.reduceMod, ↓reduceIte, polyBNat_two]
  have h : (k + 1) * (4 * k + 1) ^ 2 = (16 * k ^ 3 + 24 * k ^ 2 + 8 * k) + (k + 1) := by ring
  omega

/-- Cubic lower bound `16 k^3 ≤ k + j_i(k)` for `i ≥ 2` and `k ≥ 1`. -/
theorem sixteen_mul_cube_le_add_polyJNat {i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k) :
    16 * k ^ 3 ≤ k + polyJNat i k := by
  have hmono : polyJNat 2 k ≤ polyJNat i k := (polyJNat_strictMono_index hk).monotone hi
  have h2 : 16 * k ^ 3 ≤ k + polyJNat 2 k := by
    rw [polyJNat_two]
    omega
  omega

private lemma polyBNat_mono_arg {i k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polyBNat i k₁ ≤ polyBNat i k₂ := by
  rw [polyBNat_def, polyBNat_def]
  split_ifs
  · refine Finset.sum_le_sum fun t _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk t)
  · refine Nat.add_le_add_left (Finset.sum_le_sum fun t _ ↦ ?_) 1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk (t + 1))

private lemma polyCNat_mono_arg {i k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polyCNat i k₁ ≤ polyCNat i k₂ := by
  rw [polyCNat_def, polyCNat_def]
  have hB : polyBNat i k₁ ≤ polyBNat i k₂ := polyBNat_mono_arg hk
  split_ifs
  · exact Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.pow_le_pow_left hB 2)
  · exact Nat.pow_le_pow_left hB 2

private lemma two_pow_le_sqTriangularIndex_succ :
    ∀ i : ℕ, 1 ≤ i → 2 ^ i ≤ sqTriangularIndex (i + 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    have h2 : sqTriangularIndex (1 + 1) = 8 := by
      rw [show (1 : ℕ) + 1 = 2 by rfl, ← pellT_eq_sqTriangularIndex, pellT_succ, pellT_succ,
        pellD_succ, pellT_zero, pellD_zero]
    omega
  | n + 2, _ => by
    have ih := two_pow_le_sqTriangularIndex_succ (n + 1) (by omega)
    have hstep : 2 * sqTriangularIndex (n + 1 + 1) ≤ sqTriangularIndex (n + 2 + 1) := by
      rw [show n + 2 + 1 = (n + 1 + 1) + 1 by rfl,
        ← pellT_eq_sqTriangularIndex (n + 1 + 1),
        ← pellT_eq_sqTriangularIndex ((n + 1 + 1) + 1), pellT_succ (n + 1 + 1)]
      omega
    calc
      2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      _ ≤ 2 * sqTriangularIndex (n + 1 + 1) := Nat.mul_le_mul_left 2 ih
      _ ≤ sqTriangularIndex (n + 2 + 1) := hstep

/-- Exponential lower bound `2^i ≤ k + j_i(k)` for `i ≥ 1` and `k ≥ 1`. -/
theorem two_pow_le_add_polyJNat {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    2 ^ i ≤ k + polyJNat i k := by
  have h1 : 1 + polyJNat i 1 = sqTriangularIndex (i + 1) := by
    have h := add_polyJNat_sqTriangularIndex 1 i
    rwa [sqTriangularIndex_one, one_mul] at h
  have hle : 1 + polyJNat i 1 ≤ k + polyJNat i k := by
    rw [add_polyJNat_eq_polyCNat_sub_one, add_polyJNat_eq_polyCNat_sub_one]
    exact Nat.sub_le_sub_right (polyCNat_mono_arg hk) 1
  exact (two_pow_le_sqTriangularIndex_succ i hi).trans (h1 ▸ hle)

/-- Linear lower bound `i ≤ k + j_i(k)` for all `i : ℕ` and `k ≥ 1`. -/
theorem le_add_polyJNat {i k : ℕ} (hk : 1 ≤ k) : i ≤ k + polyJNat i k := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · omega
  · exact Nat.lt_two_pow_self.le.trans (two_pow_le_add_polyJNat hi hk)

/-! ### Row `k = 8`, row-subset structure, and intra-row square pairs -/

private lemma sqTriangularIndex_two : sqTriangularIndex 2 = 8 := by
  rw [← pellT_eq_sqTriangularIndex, pellT_succ, pellT_succ, pellD_succ, pellT_zero, pellD_zero]

/-- For `s ≥ 2`, `t_s` appears in row `k = 8` (`8 + j_i(8) = t_s`) if and only if `s` is even. -/
theorem row_eight_mem_iff_even {s : ℕ} (hs : 2 ≤ s) :
    (∃ i : ℕ, 8 + polyJNat i 8 = sqTriangularIndex s) ↔ Even s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    have heq : sqTriangularIndex (2 * (i + 1)) = sqTriangularIndex s := by
      have h := add_polyJNat_sqTriangularIndex 2 i
      rw [sqTriangularIndex_two] at h
      omega
    have hs_eq : 2 * (i + 1) = s := sqTriangularIndex_strictMono.injective heq
    exact ⟨i + 1, by omega⟩
  · rintro ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    refine ⟨m - 1, ?_⟩
    have h := add_polyJNat_sqTriangularIndex 2 (m - 1)
    rw [sqTriangularIndex_two, show m - 1 + 1 = m by omega, two_mul] at h
    simpa [two_mul] using h

/-- The set of numbers `{8 + j_i(8) | i : ℕ}` in row `k = 8` is a proper subset of row `k = 1`
(`{1 + j_m(1) | m : ℕ}`): every entry `8 + j_i(8)` equals `1 + j_{2i+1}(1)`, whereas `1` does
not occur in row `k = 8`. -/
theorem row_eight_proper_subset_row_one :
    (∀ i : ℕ, ∃ m : ℕ, 8 + polyJNat i 8 = 1 + polyJNat m 1) ∧ ¬ ∃ i : ℕ, 8 + polyJNat i 8 = 1 := by
  refine ⟨fun i ↦ ⟨2 * i + 1, ?_⟩, ?_⟩
  · have h8 := add_polyJNat_sqTriangularIndex 2 i
    have h1 := add_polyJNat_sqTriangularIndex 1 (2 * i + 1)
    rw [sqTriangularIndex_two] at h8
    rw [sqTriangularIndex_one, one_mul] at h1
    rw [h8, h1, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
  · rintro ⟨i, hi⟩
    omega

/-- Opposite-parity bi-Pythagorean exceptions `(8, 41)`, `(8, 1673)`, and `(8, 57113)` do not
appear in row `k = 8` of the polynomial family. -/
theorem row_eight_opposite_parity_exceptions :
    (IsBiPythagoreanPair 8 41 ∧ ¬ ∃ i : ℕ, 41 = polyJNat i 8) ∧
    (IsBiPythagoreanPair 8 1673 ∧ ¬ ∃ i : ℕ, 1673 = polyJNat i 8) ∧
    (IsBiPythagoreanPair 8 57113 ∧ ¬ ∃ i : ℕ, 57113 = polyJNat i 8) := by
  have ht2 : sqTriangularIndex 2 = 8 := sqTriangularIndex_two
  have ht3 : sqTriangularIndex 3 = 49 := by
    rw [← pellT_eq_sqTriangularIndex]
    simp only [pellT_succ, pellD_succ, pellT_zero, pellD_zero]
  have ht5 : sqTriangularIndex 5 = 1681 := by
    rw [← pellT_eq_sqTriangularIndex]
    simp only [pellT_succ, pellD_succ, pellT_zero, pellD_zero]
  have ht7 : sqTriangularIndex 7 = 57121 := by
    rw [← pellT_eq_sqTriangularIndex]
    simp only [pellT_succ, pellD_succ, pellT_zero, pellD_zero]
  have hbi : ∀ (s j : ℕ), 8 + j = sqTriangularIndex s → 2 ≤ s → ¬ Even s →
      IsBiPythagoreanPair 8 j ∧ ¬ ∃ i : ℕ, j = polyJNat i 8 := by
    intro s j hsum hs hodd
    refine ⟨?_, ?_⟩
    · rw [isBiPythagoreanPair_iff, hsum]
      exact ⟨ht2 ▸ isSquareTriangular_sqTriangularIndex 2,
        isSquareTriangular_sqTriangularIndex s⟩
    · rintro ⟨i, rfl⟩
      exact hodd ((row_eight_mem_iff_even hs).mp ⟨i, hsum⟩)
  exact ⟨hbi 3 41 (by omega) (by omega) (by decide),
    hbi 5 1673 (by omega) (by omega) (by decide),
    hbi 7 57113 (by omega) (by omega) (by decide)⟩

private lemma add_polyJNat_mul_succ (i k : ℕ) :
    (k + polyJNat i k) * (k + polyJNat i k + 1) =
      k * (k + 1) * (polyANat i k * polyBNat i k) ^ 2 := by
  have hle : k + 1 ≤ polyCNat i k := add_one_le_polyCNat i k
  have h1 : k + polyJNat i k + 1 = polyCNat i k := by rw [polyJNat_def]; omega
  apply Nat.cast_injective (R := ℚ)
  have h1Q : ((k + polyJNat i k + 1 : ℕ) : ℚ) = (polyCNat i k : ℚ) := by exact_mod_cast h1
  have h0Q : ((k + polyJNat i k : ℕ) : ℚ) = (polyCNat i k : ℚ) - 1 := by
    push_cast at h1Q ⊢; linarith
  rcases Nat.even_or_odd i with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · have h2 : ℓ + ℓ = 2 * ℓ := by omega
    rw [h2] at h0Q h1Q ⊢
    have hevA := congr_arg (Polynomial.eval (k : ℚ)) (evenPolyA_sq_identity ℓ)
    have hevB := congr_arg (Polynomial.eval (k : ℚ)) (evenPolyB_sq_eq_evenPolyC ℓ)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← polyA_two_mul, ← polyB_two_mul, ← polyC_two_mul, ← cast_polyANat,
      ← cast_polyBNat, ← cast_polyCNat] at hevA hevB
    push_cast at h0Q h1Q ⊢
    have hL : (k : ℚ) + (polyJNat (2 * ℓ) k : ℚ) = (k : ℚ) * (polyANat (2 * ℓ) k : ℚ) ^ 2 := by
      linarith
    have hR : (k : ℚ) + (polyJNat (2 * ℓ) k : ℚ) + 1 =
        ((k : ℚ) + 1) * (polyBNat (2 * ℓ) k : ℚ) ^ 2 := by
      linarith
    rw [congr_arg₂ (· * ·) hL hR]
    ring
  · have hevA := congr_arg (Polynomial.eval (k : ℚ)) (oddPolyA_sq_identity ℓ)
    have hevB := congr_arg (Polynomial.eval (k : ℚ)) (oddPolyB_sq_eq_oddPolyC ℓ)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, ← polyA_two_mul_add_one, ← polyB_two_mul_add_one,
      ← polyC_two_mul_add_one, ← cast_polyANat, ← cast_polyBNat, ← cast_polyCNat] at hevA hevB
    push_cast at h0Q h1Q ⊢
    have hL : (k : ℚ) + (polyJNat (2 * ℓ + 1) k : ℚ) =
        (k : ℚ) * ((k : ℚ) + 1) * (polyANat (2 * ℓ + 1) k : ℚ) ^ 2 := by
      linarith
    have hR : (k : ℚ) + (polyJNat (2 * ℓ + 1) k : ℚ) + 1 =
        (polyBNat (2 * ℓ + 1) k : ℚ) ^ 2 := by
      linarith
    rw [congr_arg₂ (· * ·) hL hR]
    ring

private lemma polyJNat_mono_zero_or_pos {k i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    polyJNat i₁ k ≤ polyJNat i₂ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ i, polyJNat i 0 = 0 := fun i ↦ by
      rw [polyJNat_def, polyCNat_def]
      have hB : polyBNat i 0 = 1 := by
        rw [polyBNat_def]
        split_ifs
        · rw [Finset.sum_range_succ']
          simp [Finset.sum_eq_zero]
        · simp [Finset.sum_eq_zero]
      split_ifs <;> simp [hB]
    rw [h0 i₁, h0 i₂]
  · exact (polyJNat_strictMono_index hk).monotone hi

/-- Intra-row square-pair theorem: any two entries in the same row `k` (`i₁ ≤ i₂`) form a square
pair `(k + j_{i₁}(k), j_{i₂}(k) - j_{i₁}(k))`. -/
theorem isSquarePair_row_diff {k i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    IsSquarePair (k + polyJNat i₁ k) (polyJNat i₂ k - polyJNat i₁ k) := by
  have hle : polyJNat i₁ k ≤ polyJNat i₂ k := polyJNat_mono_zero_or_pos hi
  have hadd : k + polyJNat i₁ k + (polyJNat i₂ k - polyJNat i₁ k) = k + polyJNat i₂ k := by omega
  have hgrp :
      (k + polyJNat i₁ k) * (k + polyJNat i₁ k + 1) * (k + polyJNat i₂ k) *
          (k + polyJNat i₂ k + 1) =
        ((k + polyJNat i₁ k) * (k + polyJNat i₁ k + 1)) *
          ((k + polyJNat i₂ k) * (k + polyJNat i₂ k + 1)) := by
    ring
  rw [isSquarePair_iff, quadraticNumber_def, hadd, hgrp,
    add_polyJNat_mul_succ i₁ k, add_polyJNat_mul_succ i₂ k]
  refine ⟨k * (k + 1) * polyANat i₁ k * polyBNat i₁ k * polyANat i₂ k * polyBNat i₂ k, ?_⟩
  ring

end Papers.arxiv_2508_06598
