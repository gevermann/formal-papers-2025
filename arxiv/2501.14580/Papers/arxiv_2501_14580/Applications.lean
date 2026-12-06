module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences", arXiv:2501.14580 (v1),
https://arxiv.org/abs/2501.14580. Original paper copyright (c) 2025 Mark Shiliaev, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_14580.MainTheorem
import Papers.arxiv_2501_14580.Preliminaries
import Papers.arxiv_2501_14580.Thresholds

/-!
# Applications to the Fibonacci and Lucas Sequences

Closed-form optimality characterizations, concrete rational counterexamples, and positive and
negative intended-domain witnesses for two-term greedy underapproximations using reciprocals from
the shifted Fibonacci sequence `fibShiftSeq` (`n ↦ F_{n + 1}`) and the shifted Lucas sequence
`lucasShiftSeq` (`n ↦ L_{n + 2}`) in Mark Shiliaev, *The Best Two-Term Underapproximation Using
Numbers From Fibonacci-Type Sequences* (`arXiv:2501.14580v1`).

## Main declarations

- **Shifted Fibonacci sequence (`fibShiftSeq`, `n ↦ F_{n + 1}`)**:
- `Papers.arxiv_2501_14580.strictSuboptimalSet_fibShiftSeq`,
  `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff`,
  `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_mem_strictSet_fibShiftSeq_iff`: sharp
  distinct-denominator optimality characterization via
  `⋃ n, (1 / F_{2n + 4} + 1 / F_{2n + 5}, 1 / F_{2n + 3} + 1 / F_{6n + 8}]`.
- `Papers.arxiv_2501_14580.greedyFirstIdx_fibShiftSeq_seven_div_ten`,
  `Papers.arxiv_2501_14580.greedyTwoTerm_fibShiftSeq_seven_div_ten`,
  `Papers.arxiv_2501_14580.seven_div_ten_notMem_fibShiftSeq_iUnion`,
  `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_fibShiftSeq_seven_div_ten`: concrete
  rational counterexample at `θ = 7 / 10` (even `greedyFirstIdx = 2`, beaten by
  `2 / F_4 = 2 / 3`).
- `Papers.arxiv_2501_14580.greedyFirstIdx_fibShiftSeq_fortyOne_div_hundred`,
  `Papers.arxiv_2501_14580.greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred`,
  `Papers.arxiv_2501_14580.fortyOne_div_hundred_notMem_fibShiftSeq_iUnion`,
  `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred`:
  concrete rational counterexample at `θ = 41 / 100` (odd `greedyFirstIdx = 3`, beaten by
  `2 / F_5 = 2 / 5`).
- `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_fibShiftSeq`: refutation of the
  unamended `1 ≤ m ≤ n` biconditional on `fibShiftSeq`.
- `Papers.arxiv_2501_14580.repeatSuboptimalSet_fibShiftSeq`,
  `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_fibShiftSeq_iff`: sharp
  repeated-denominator (`1 ≤ m ≤ n`) closed-form optimality characterization on `fibShiftSeq`.
- `Papers.arxiv_2501_14580.isGreatest_strict_and_compiled_fibShiftSeq_one`,
  `Papers.arxiv_2501_14580.not_isGreatest_strict_and_compiled_fibShiftSeq_twentySeven_div_fifty`:
  positive (`θ = 1`) and negative (`θ = 27 / 50`) intended-domain witnesses in `(0, 1]`.

- **Shifted Lucas sequence (`lucasShiftSeq`, `n ↦ L_{n + 2}`)**:
- `Papers.arxiv_2501_14580.strictSuboptimalSet_lucasShiftSeq`,
  `Papers.arxiv_2501_14580.isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff`: sharp
  distinct-denominator optimality characterization via
  `⋃ n, (1 / L_{2n + 5} + 1 / L_{2n + 6}, 1 / L_{2n + 4} + 1 / L_{6n + 11}]`.
- `Papers.arxiv_2501_14580.greedyFirstIdx_lucasShiftSeq_nineteen_div_hundred`,
  `Papers.arxiv_2501_14580.greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred`,
  `Papers.arxiv_2501_14580.nineteen_div_hundred_notMem_lucasShiftSeq_iUnion`,
  `Papers.arxiv_2501_14580.not_isGreatest_greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred`,
  `Papers.arxiv_2501_14580.not_iff_isGreatest_greedyTwoTerm_lucasShiftSeq`: concrete rational
  counterexample at `θ = 19 / 100` (`greedyFirstIdx = 2`, beaten by `2 / L_5 = 2 / 11`) and
  refutation of the unamended `1 ≤ m ≤ n` biconditional on `lucasShiftSeq`.
- `Papers.arxiv_2501_14580.repeatSuboptimalSet_lucasShiftSeq`,
  `Papers.arxiv_2501_14580.isGreatest_greedyTwoTerm_lucasShiftSeq_iff`: sharp
  repeated-denominator (`1 ≤ m ≤ n`) closed-form optimality characterization on `lucasShiftSeq`.
- `Papers.arxiv_2501_14580.isGreatest_strict_and_compiled_lucasShiftSeq_one_div_four`,
  `Papers.arxiv_2501_14580.not_isGreatest_strict_and_compiled_lucasShiftSeq_five_div_thirtyFour`,
  `Papers.arxiv_2501_14580.isGreatest_strict_and_not_compiled_lucasShiftSeq_three_div_ten`:
  positive (`θ = 1 / 4`), distinct-denominator negative (`θ = 5 / 34`), and `g_1(θ) = 1`
  model-separating (`θ = 3 / 10`) intended-domain witnesses in `(0, 1]`.

## Source correspondence

In `main.tex`:
- Section 4, Proposition 4.1 (lines 407–435): `strictSuboptimalSet_fibShiftSeq`,
  `isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff`,
  `isGreatest_greedyTwoTerm_mem_strictSet_fibShiftSeq_iff`, together with the `1 ≤ m ≤ n`
  counterexamples (`7 / 10`, `41 / 100`, `not_iff_isGreatest_greedyTwoTerm_fibShiftSeq`) and sharp
  repeated-denominator characterization (`repeatSuboptimalSet_fibShiftSeq`,
  `isGreatest_greedyTwoTerm_fibShiftSeq_iff`).
- Section 4, Proposition 4.2 (lines 437–467): `strictSuboptimalSet_lucasShiftSeq`,
  `isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff`, together with the `1 ≤ m ≤ n` counterexamples
  (`19 / 100`, `3 / 10`, `not_iff_isGreatest_greedyTwoTerm_lucasShiftSeq`) and sharp
  repeated-denominator characterization (`repeatSuboptimalSet_lucasShiftSeq`,
  `isGreatest_greedyTwoTerm_lucasShiftSeq_iff`).
  See `README.md` (`## Formalization Notes`) for details on the distinct- vs. repeated-denominator
  statements.
-/

public section

namespace Papers.arxiv_2501_14580

/-! ### Private evaluation and counterexample helpers -/

private theorem greedySecondIdx_eq_of_le_of_lt {a : ℕ → ℤ} (ha : IsFibTypeSeq a) {θ : ℝ}
    (hθ : 0 < θ) {k s : ℕ} (hg1 : greedyFirstIdx a θ = k) (hks : k < s)
    (hle : θ - (1 : ℝ) / a k ≤ (1 : ℝ) / a (s - 1))
    (hlt : (1 : ℝ) / a s < θ - (1 : ℝ) / a k) :
    greedySecondIdx a θ = s := by
  rw [greedySecondIdx_eq_iff ha hθ, hg1]
  refine ⟨hks.le, hlt, fun m hkm hms ↦ ?_⟩
  have hmono : a m ≤ a (s - 1) := ha.le_of_le (by omega)
  have hmpos : (0 : ℝ) < a m := Int.cast_pos.mpr (ha.pos m)
  exact le_trans hle (one_div_le_one_div_of_le hmpos (by exact_mod_cast hmono))

private theorem notMem_strictSuboptimalSet_of_one_div_a3_le {a : ℕ → ℤ} (ha : IsFibTypeSeq a)
    {θ : ℝ} (h3 : (1 : ℝ) / a 3 ≤ θ)
    (h0 : θ ∉ Set.Ioc ((1 : ℝ) / a 3 + (1 : ℝ) / a 4)
      ((1 : ℝ) / a 2 + (1 : ℝ) / a (3 + xiThreshold a 0))) :
    θ ∉ strictSuboptimalSet a := by
  rw [mem_strictSuboptimalSet_iff]
  rintro ⟨n, hlo, hhi⟩
  cases n with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at hlo hhi
    exact h0 ⟨hlo, hhi⟩
  | succ m =>
    have hxi_le : (1 : ℝ) / a (2 * (m + 1) + 3 + xiThreshold a (m + 1)) ≤
        (1 : ℝ) / a (2 * (m + 1) + 3) :=
      one_div_le_one_div_of_le (Int.cast_pos.mpr (ha.pos _))
        (by exact_mod_cast ha.le_of_le (by omega))
    have hodd_lt := one_div_even_add_one_div_odd_lt ha (m + 1)
    have ha3_le : (1 : ℝ) / a (2 * (m + 1) + 1) ≤ (1 : ℝ) / a 3 :=
      one_div_le_one_div_of_le (Int.cast_pos.mpr (ha.pos 3))
        (by exact_mod_cast ha.le_of_le (by omega))
    linarith

private theorem not_isGreatest_of_lt_two_div {a : ℕ → ℤ} {θ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hg : greedyTwoTerm a θ < (2 : ℝ) / a m) (hθ : (2 : ℝ) / a m < θ) :
    ¬ IsGreatest (twoTermUnderapproxSet a θ) (greedyTwoTerm a θ) := by
  intro hGreat
  have hmem : (2 : ℝ) / a m ∈ twoTermUnderapproxSet a θ :=
    mem_twoTermUnderapproxSet_iff.mpr ⟨m, m, hm, le_rfl, by ring, hθ⟩
  linarith [hGreat.2 hmem]

private theorem lucas_three : Nat.lucas 3 = 4 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

private theorem lucas_four : Nat.lucas 4 = 7 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

private theorem lucas_five : Nat.lucas 5 = 11 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

private theorem lucas_six : Nat.lucas 6 = 18 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

private theorem lucas_seven : Nat.lucas 7 = 29 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

private theorem lucas_eleven : Nat.lucas 11 = 199 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two]; decide

/-! ### Shifted Fibonacci sequence (`n ↦ F_{n + 1}`) -/

/-- Closed-form expression for the distinct-denominator suboptimal set of `fibShiftSeq`. -/
theorem strictSuboptimalSet_fibShiftSeq :
    strictSuboptimalSet fibShiftSeq =
      ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
        ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
  rw [strictSuboptimalSet_def]
  refine Set.iUnion_congr fun n ↦ ?_
  simp only [fibShiftSeq_apply, xiThreshold_fibShiftSeq, Int.cast_natCast]
  rw [show 2 * n + 3 + 1 = 2 * n + 4 by omega,
    show 2 * n + 4 + 1 = 2 * n + 5 by omega,
    show 2 * n + 2 + 1 = 2 * n + 3 by omega,
    show 2 * n + 3 + (4 * n + 4) + 1 = 6 * n + 8 by omega]

/-- For `θ ∈ (0, 1]`, the distinct-denominator greedy two-term underapproximation
`strictGreedyTwoTerm fibShiftSeq θ` is the greatest element of
`strictTwoTermUnderapproxSet fibShiftSeq θ` if and only if `θ` lies outside
`⋃ n, (1 / F_{2n + 4} + 1 / F_{2n + 5}, 1 / F_{2n + 3} + 1 / F_{6n + 8}]`. -/
theorem isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (strictTwoTermUnderapproxSet fibShiftSeq θ)
        (strictGreedyTwoTerm fibShiftSeq θ) ↔
      θ ∉ ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
        ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
  rw [isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet isFibTypeSeq_fibShiftSeq hθ,
    strictSuboptimalSet_fibShiftSeq]

/-- Because `greedyTwoTerm fibShiftSeq θ = strictGreedyTwoTerm fibShiftSeq θ` for all
`θ ∈ (0, 1]`, `greedyTwoTerm fibShiftSeq θ` is the greatest element of
`strictTwoTermUnderapproxSet fibShiftSeq θ` if and only if `θ` lies outside
`⋃ n, (1 / F_{2n + 4} + 1 / F_{2n + 5}, 1 / F_{2n + 3} + 1 / F_{6n + 8}]`. -/
theorem isGreatest_greedyTwoTerm_mem_strictSet_fibShiftSeq_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (strictTwoTermUnderapproxSet fibShiftSeq θ)
        (greedyTwoTerm fibShiftSeq θ) ↔
      θ ∉ ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
        ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
  rw [greedyTwoTerm_fibShiftSeq_eq_strictGreedyTwoTerm hθ,
    isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff hθ]

/-- At `θ = 7 / 10`, the first greedy index for `fibShiftSeq` is `2` (`F_3 = 2`). -/
theorem greedyFirstIdx_fibShiftSeq_seven_div_ten :
    greedyFirstIdx fibShiftSeq ((7 : ℝ) / 10) = 2 := by
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  refine greedyFirstIdx_eq_of_le_of_lt isFibTypeSeq_fibShiftSeq (by norm_num) (by decide) ?_ ?_
  · simp only [show 2 - 1 = 1 from rfl, fibShiftSeq_apply, show 1 + 1 = 2 from rfl, hf2]
    norm_num
  · simp only [fibShiftSeq_apply, show 2 + 1 = 3 from rfl, hf3]
    norm_num

/-- At `θ = 7 / 10`, the greedy two-term underapproximation for `fibShiftSeq` equals
`1 / F_3 + 1 / F_6 = 5 / 8`. -/
theorem greedyTwoTerm_fibShiftSeq_seven_div_ten :
    greedyTwoTerm fibShiftSeq ((7 : ℝ) / 10) = (5 : ℝ) / 8 := by
  have hg1 := greedyFirstIdx_fibShiftSeq_seven_div_ten
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf6 : Nat.fib 6 = 8 := by decide
  have hg2 : greedySecondIdx fibShiftSeq ((7 : ℝ) / 10) = 5 := by
    refine greedySecondIdx_eq_of_le_of_lt isFibTypeSeq_fibShiftSeq (by norm_num) hg1 (by decide)
      ?_ ?_
    · simp only [show 5 - 1 = 4 from rfl, fibShiftSeq_apply, show 2 + 1 = 3 from rfl,
        show 4 + 1 = 5 from rfl, hf3, hf5]
      norm_num
    · simp only [fibShiftSeq_apply, show 5 + 1 = 6 from rfl, show 2 + 1 = 3 from rfl, hf6, hf3]
      norm_num
  rw [greedyTwoTerm_def, hg1, hg2]
  simp only [fibShiftSeq_apply, show 2 + 1 = 3 from rfl, show 5 + 1 = 6 from rfl, hf3, hf6]
  norm_num

/-- The target `θ = 7 / 10` lies outside the distinct-denominator suboptimal union for
`fibShiftSeq`. -/
theorem seven_div_ten_notMem_fibShiftSeq_iUnion :
    (7 : ℝ) / 10 ∉ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
      ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
  rw [← strictSuboptimalSet_fibShiftSeq]
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  refine notMem_strictSuboptimalSet_of_one_div_a3_le isFibTypeSeq_fibShiftSeq ?_ ?_
  · simp only [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, hf4]
    norm_num
  · rw [Set.mem_Ioc, xiThreshold_fibShiftSeq]
    simp only [fibShiftSeq_apply, show 2 + 1 = 3 from rfl,
      show 3 + (4 * 0 + 4) + 1 = 8 from rfl, hf3, hf8]
    rintro ⟨-, hhi⟩
    norm_num at hhi

/-- At `θ = 7 / 10`, `greedyTwoTerm fibShiftSeq (7 / 10) = 5 / 8` is not the greatest element of
`twoTermUnderapproxSet fibShiftSeq (7 / 10)` because `1 / F_4 + 1 / F_4 = 2 / 3` strictly exceeds
`5 / 8` while remaining below `7 / 10`. -/
theorem not_isGreatest_greedyTwoTerm_fibShiftSeq_seven_div_ten :
    ¬ IsGreatest (twoTermUnderapproxSet fibShiftSeq ((7 : ℝ) / 10))
      (greedyTwoTerm fibShiftSeq ((7 : ℝ) / 10)) := by
  have hf4 : Nat.fib 4 = 3 := by decide
  refine not_isGreatest_of_lt_two_div (m := 3) (by decide) ?_ ?_
  · rw [greedyTwoTerm_fibShiftSeq_seven_div_ten, fibShiftSeq_apply, show 3 + 1 = 4 from rfl, hf4]
    norm_num
  · rw [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, hf4]
    norm_num

/-- At `θ = 41 / 100`, the first greedy index for `fibShiftSeq` is the odd index `3` (`F_4 = 3`). -/
theorem greedyFirstIdx_fibShiftSeq_fortyOne_div_hundred :
    greedyFirstIdx fibShiftSeq ((41 : ℝ) / 100) = 3 := by
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  refine greedyFirstIdx_eq_of_le_of_lt isFibTypeSeq_fibShiftSeq (by norm_num) (by decide) ?_ ?_
  · simp only [show 3 - 1 = 2 from rfl, fibShiftSeq_apply, show 2 + 1 = 3 from rfl, hf3]
    norm_num
  · simp only [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, hf4]
    norm_num

/-- At `θ = 41 / 100`, the greedy two-term underapproximation for `fibShiftSeq` equals
`1 / F_4 + 1 / F_8 = 8 / 21`. -/
theorem greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred :
    greedyTwoTerm fibShiftSeq ((41 : ℝ) / 100) = (8 : ℝ) / 21 := by
  have hg1 := greedyFirstIdx_fibShiftSeq_fortyOne_div_hundred
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf7 : Nat.fib 7 = 13 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  have hg2 : greedySecondIdx fibShiftSeq ((41 : ℝ) / 100) = 7 := by
    refine greedySecondIdx_eq_of_le_of_lt isFibTypeSeq_fibShiftSeq (by norm_num) hg1 (by decide)
      ?_ ?_
    · simp only [show 7 - 1 = 6 from rfl, fibShiftSeq_apply, show 3 + 1 = 4 from rfl,
        show 6 + 1 = 7 from rfl, hf4, hf7]
      norm_num
    · simp only [fibShiftSeq_apply, show 7 + 1 = 8 from rfl, show 3 + 1 = 4 from rfl, hf8, hf4]
      norm_num
  rw [greedyTwoTerm_def, hg1, hg2]
  simp only [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, show 7 + 1 = 8 from rfl, hf4, hf8]
  norm_num

/-- The target `θ = 41 / 100` lies outside the distinct-denominator suboptimal union for
`fibShiftSeq`. -/
theorem fortyOne_div_hundred_notMem_fibShiftSeq_iUnion :
    (41 : ℝ) / 100 ∉ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
      ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
  rw [← strictSuboptimalSet_fibShiftSeq]
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  refine notMem_strictSuboptimalSet_of_one_div_a3_le isFibTypeSeq_fibShiftSeq ?_ ?_
  · simp only [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, hf4]
    norm_num
  · rw [Set.mem_Ioc]
    simp only [fibShiftSeq_apply, show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl, hf4, hf5]
    rintro ⟨hlo, -⟩
    norm_num at hlo

/-- At `θ = 41 / 100`, `greedyTwoTerm fibShiftSeq (41 / 100) = 8 / 21` is not the greatest element
of `twoTermUnderapproxSet fibShiftSeq (41 / 100)` because `1 / F_5 + 1 / F_5 = 2 / 5` strictly
exceeds `8 / 21` while remaining below `41 / 100`. -/
theorem not_isGreatest_greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred :
    ¬ IsGreatest (twoTermUnderapproxSet fibShiftSeq ((41 : ℝ) / 100))
      (greedyTwoTerm fibShiftSeq ((41 : ℝ) / 100)) := by
  have hf5 : Nat.fib 5 = 5 := by decide
  refine not_isGreatest_of_lt_two_div (m := 4) (by decide) ?_ ?_
  · rw [greedyTwoTerm_fibShiftSeq_fortyOne_div_hundred, fibShiftSeq_apply,
      show 4 + 1 = 5 from rfl, hf5]
    norm_num
  · rw [fibShiftSeq_apply, show 4 + 1 = 5 from rfl, hf5]
    norm_num

/-- The distinct-denominator suboptimal union `⋃ n, (1 / F_{2n + 4} + 1 / F_{2n + 5},
1 / F_{2n + 3} + 1 / F_{6n + 8}]` does not characterize optimality of `greedyTwoTerm fibShiftSeq θ`
within `twoTermUnderapproxSet fibShiftSeq θ` (`1 ≤ m ≤ n`) over `θ ∈ (0, 1]`. -/
theorem not_iff_isGreatest_greedyTwoTerm_fibShiftSeq :
    ¬ ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      (IsGreatest (twoTermUnderapproxSet fibShiftSeq θ)
          (greedyTwoTerm fibShiftSeq θ) ↔
        θ ∉ ⋃ n : ℕ, Set.Ioc
          ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
          ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8))) := by
  intro hall
  have hmem : (7 : ℝ) / 10 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact not_isGreatest_greedyTwoTerm_fibShiftSeq_seven_div_ten
    ((hall _ hmem).mpr seven_div_ten_notMem_fibShiftSeq_iUnion)

/-- Closed-form expression for the repeated-denominator suboptimal set of `fibShiftSeq`. -/
theorem repeatSuboptimalSet_fibShiftSeq :
    repeatSuboptimalSet fibShiftSeq =
      (⋃ n : ℕ, Set.Ioc
        ((2 : ℝ) / Nat.fib (2 * n + 4))
        ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (2 * n + 5))) ∪
      (⋃ n : ℕ, Set.Ioc
        ((2 : ℝ) / Nat.fib (2 * n + 5))
        ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 7))) := by
  have hnotlt : ¬ fibShiftSeq 0 < fibShiftSeq 1 := by
    simp only [fibShiftSeq_apply]
    decide
  rw [repeatSuboptimalSet_def]
  simp only [hnotlt, ↓reduceIte, Set.union_empty]
  simp only [fibShiftSeq_apply, Int.cast_natCast]

/-- For `θ ∈ (0, 1]`, the greedy two-term underapproximation `greedyTwoTerm fibShiftSeq θ` is the
greatest element of `twoTermUnderapproxSet fibShiftSeq θ` (`1 ≤ m ≤ n`) if and only if `θ` avoids
both the distinct-denominator suboptimal union and the even- and odd-stratum repeated-denominator
interval unions for `fibShiftSeq`. -/
theorem isGreatest_greedyTwoTerm_fibShiftSeq_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (twoTermUnderapproxSet fibShiftSeq θ)
        (greedyTwoTerm fibShiftSeq θ) ↔
      θ ∉ (⋃ n : ℕ, Set.Ioc
            ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
            ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8))) ∪
          (⋃ n : ℕ, Set.Ioc
            ((2 : ℝ) / Nat.fib (2 * n + 4))
            ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (2 * n + 5))) ∪
          (⋃ n : ℕ, Set.Ioc
            ((2 : ℝ) / Nat.fib (2 * n + 5))
            ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 7))) := by
  rw [isGreatest_greedyTwoTerm_iff isFibTypeSeq_fibShiftSeq hθ, strictSuboptimalSet_fibShiftSeq,
    repeatSuboptimalSet_fibShiftSeq, ← Set.union_assoc]

/-- Positive intended-domain witness for `fibShiftSeq`: at `θ = 1 ∈ (0, 1]`, both the
distinct-denominator and repeated-denominator greedy two-term underapproximations attain the
greatest element of their respective candidate sets. -/
theorem isGreatest_strict_and_compiled_fibShiftSeq_one :
    IsGreatest (strictTwoTermUnderapproxSet fibShiftSeq 1)
        (strictGreedyTwoTerm fibShiftSeq 1) ∧
      IsGreatest (twoTermUnderapproxSet fibShiftSeq 1)
        (greedyTwoTerm fibShiftSeq 1) := by
  have h1 : (1 : ℝ) / fibShiftSeq 1 = 1 := by
    rw [fibShiftSeq_apply]
    norm_num
  simpa only [h1] using isGreatest_strict_and_compiled_one_div_a1 isFibTypeSeq_fibShiftSeq

/-- Negative intended-domain witness for `fibShiftSeq`: `θ = 27 / 50 ∈ (0, 1]` lies inside the
`n = 0` suboptimal interval `(8 / 15, 23 / 42]`, so neither the distinct-denominator nor the
repeated-denominator greedy two-term underapproximation is optimal at `θ = 27 / 50`. -/
theorem not_isGreatest_strict_and_compiled_fibShiftSeq_twentySeven_div_fifty :
    ¬ IsGreatest (strictTwoTermUnderapproxSet fibShiftSeq ((27 : ℝ) / 50))
        (strictGreedyTwoTerm fibShiftSeq ((27 : ℝ) / 50)) ∧
      ¬ IsGreatest (twoTermUnderapproxSet fibShiftSeq ((27 : ℝ) / 50))
        (greedyTwoTerm fibShiftSeq ((27 : ℝ) / 50)) := by
  have hθ : (27 : ℝ) / 50 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  have hmem0 : (27 : ℝ) / 50 ∈ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / Nat.fib (2 * n + 4) + (1 : ℝ) / Nat.fib (2 * n + 5))
      ((1 : ℝ) / Nat.fib (2 * n + 3) + (1 : ℝ) / Nat.fib (6 * n + 8)) := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [Set.mem_Ioc]
    simp only [Nat.mul_zero, Nat.zero_add, hf4, hf5, hf3, hf8]
    norm_num
  refine ⟨?_, ?_⟩
  · intro hGreat
    exact (isGreatest_strictGreedyTwoTerm_fibShiftSeq_iff hθ).mp hGreat hmem0
  · intro hGreat
    exact (isGreatest_greedyTwoTerm_fibShiftSeq_iff hθ).mp hGreat (Or.inl (Or.inl hmem0))

/-! ### Shifted Lucas sequence (`n ↦ L_{n + 2}`) -/

/-- Closed-form expression for the distinct-denominator suboptimal set of `lucasShiftSeq`. -/
theorem strictSuboptimalSet_lucasShiftSeq :
    strictSuboptimalSet lucasShiftSeq =
      ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
        ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11)) := by
  rw [strictSuboptimalSet_def]
  refine Set.iUnion_congr fun n ↦ ?_
  simp only [lucasShiftSeq_apply, xiThreshold_lucasShiftSeq, Int.cast_natCast]
  rw [show 2 * n + 3 + 2 = 2 * n + 5 by omega,
    show 2 * n + 4 + 2 = 2 * n + 6 by omega,
    show 2 * n + 2 + 2 = 2 * n + 4 by omega,
    show 2 * n + 3 + (4 * n + 6) + 2 = 6 * n + 11 by omega]

/-- For `θ ∈ (0, 1]`, the distinct-denominator greedy two-term underapproximation
`strictGreedyTwoTerm lucasShiftSeq θ` is the greatest element of
`strictTwoTermUnderapproxSet lucasShiftSeq θ` if and only if `θ` lies outside
`⋃ n, (1 / L_{2n + 5} + 1 / L_{2n + 6}, 1 / L_{2n + 4} + 1 / L_{6n + 11}]`. -/
theorem isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (strictTwoTermUnderapproxSet lucasShiftSeq θ)
        (strictGreedyTwoTerm lucasShiftSeq θ) ↔
      θ ∉ ⋃ n : ℕ, Set.Ioc
        ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
        ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11)) := by
  rw [isGreatest_strictGreedyTwoTerm_iff_notMem_strictSuboptimalSet isFibTypeSeq_lucasShiftSeq hθ,
    strictSuboptimalSet_lucasShiftSeq]

/-- At `θ = 19 / 100`, the first greedy index for `lucasShiftSeq` is `2` (`L_4 = 7`). -/
theorem greedyFirstIdx_lucasShiftSeq_nineteen_div_hundred :
    greedyFirstIdx lucasShiftSeq ((19 : ℝ) / 100) = 2 := by
  refine greedyFirstIdx_eq_of_le_of_lt isFibTypeSeq_lucasShiftSeq (by norm_num) (by decide) ?_ ?_
  · simp only [show 2 - 1 = 1 from rfl, lucasShiftSeq_apply, show 1 + 2 = 3 from rfl, lucas_three]
    norm_num
  · simp only [lucasShiftSeq_apply, show 2 + 2 = 4 from rfl, lucas_four]
    norm_num

/-- At `θ = 19 / 100`, the greedy two-term underapproximation for `lucasShiftSeq` equals
`1 / L_4 + 1 / L_7 = 36 / 203`. -/
theorem greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred :
    greedyTwoTerm lucasShiftSeq ((19 : ℝ) / 100) = (36 : ℝ) / 203 := by
  have hg1 := greedyFirstIdx_lucasShiftSeq_nineteen_div_hundred
  have hg2 : greedySecondIdx lucasShiftSeq ((19 : ℝ) / 100) = 5 := by
    refine greedySecondIdx_eq_of_le_of_lt isFibTypeSeq_lucasShiftSeq (by norm_num) hg1 (by decide)
      ?_ ?_
    · simp only [show 5 - 1 = 4 from rfl, lucasShiftSeq_apply, show 2 + 2 = 4 from rfl,
        show 4 + 2 = 6 from rfl, lucas_four, lucas_six]
      norm_num
    · simp only [lucasShiftSeq_apply, show 5 + 2 = 7 from rfl, show 2 + 2 = 4 from rfl,
        lucas_seven, lucas_four]
      norm_num
  rw [greedyTwoTerm_def, hg1, hg2]
  simp only [lucasShiftSeq_apply, show 2 + 2 = 4 from rfl, show 5 + 2 = 7 from rfl,
    lucas_four, lucas_seven]
  norm_num

/-- The target `θ = 19 / 100` lies outside the distinct-denominator suboptimal union for
`lucasShiftSeq`. -/
theorem nineteen_div_hundred_notMem_lucasShiftSeq_iUnion :
    (19 : ℝ) / 100 ∉ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
      ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11)) := by
  rw [← strictSuboptimalSet_lucasShiftSeq]
  refine notMem_strictSuboptimalSet_of_one_div_a3_le isFibTypeSeq_lucasShiftSeq ?_ ?_
  · simp only [lucasShiftSeq_apply, show 3 + 2 = 5 from rfl, lucas_five]
    norm_num
  · rw [Set.mem_Ioc, xiThreshold_lucasShiftSeq]
    simp only [lucasShiftSeq_apply, show 2 + 2 = 4 from rfl,
      show 3 + (4 * 0 + 6) + 2 = 11 from rfl, lucas_four, lucas_eleven]
    rintro ⟨-, hhi⟩
    norm_num at hhi

/-- At `θ = 19 / 100`, `greedyTwoTerm lucasShiftSeq (19 / 100) = 36 / 203` is not the greatest
element of `twoTermUnderapproxSet lucasShiftSeq (19 / 100)` because `1 / L_5 + 1 / L_5 = 2 / 11`
strictly exceeds `36 / 203` while remaining below `19 / 100`. -/
theorem not_isGreatest_greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred :
    ¬ IsGreatest (twoTermUnderapproxSet lucasShiftSeq ((19 : ℝ) / 100))
      (greedyTwoTerm lucasShiftSeq ((19 : ℝ) / 100)) := by
  refine not_isGreatest_of_lt_two_div (m := 3) (by decide) ?_ ?_
  · rw [greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred, lucasShiftSeq_apply,
      show 3 + 2 = 5 from rfl, lucas_five]
    norm_num
  · rw [lucasShiftSeq_apply, show 3 + 2 = 5 from rfl, lucas_five]
    norm_num

/-- The distinct-denominator suboptimal union `⋃ n, (1 / L_{2n + 5} + 1 / L_{2n + 6},
1 / L_{2n + 4} + 1 / L_{6n + 11}]` does not characterize optimality of
`greedyTwoTerm lucasShiftSeq θ` within `twoTermUnderapproxSet lucasShiftSeq θ` (`1 ≤ m ≤ n`) over
`θ ∈ (0, 1]`. -/
theorem not_iff_isGreatest_greedyTwoTerm_lucasShiftSeq :
    ¬ ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      (IsGreatest (twoTermUnderapproxSet lucasShiftSeq θ)
          (greedyTwoTerm lucasShiftSeq θ) ↔
        θ ∉ ⋃ n : ℕ, Set.Ioc
          ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
          ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11))) := by
  intro hall
  have hmem : (19 : ℝ) / 100 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact not_isGreatest_greedyTwoTerm_lucasShiftSeq_nineteen_div_hundred
    ((hall _ hmem).mpr nineteen_div_hundred_notMem_lucasShiftSeq_iUnion)

/-- Closed-form expression for the repeated-denominator suboptimal set of `lucasShiftSeq`. -/
theorem repeatSuboptimalSet_lucasShiftSeq :
    repeatSuboptimalSet lucasShiftSeq =
      (⋃ n : ℕ, Set.Ioc
        ((2 : ℝ) / Nat.lucas (2 * n + 5))
        ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (2 * n + 6))) ∪
      (⋃ n : ℕ, Set.Ioc
        ((2 : ℝ) / Nat.lucas (2 * n + 6))
        ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 8))) ∪
      Set.Ioc ((2 : ℝ) / Nat.lucas 4) ((1 : ℝ) / Nat.lucas 3 + (1 : ℝ) / Nat.lucas 6) := by
  have hlt : lucasShiftSeq 0 < lucasShiftSeq 1 := by
    simp only [lucasShiftSeq_apply, show 0 + 2 = 2 from rfl, show 1 + 2 = 3 from rfl,
      Nat.lucas_two, lucas_three]
    decide
  rw [repeatSuboptimalSet_def, firstRepeatThreshold_lucasShiftSeq]
  simp only [hlt, ↓reduceIte]
  simp only [lucasShiftSeq_apply, Int.cast_natCast]

/-- For `θ ∈ (0, 1]`, the greedy two-term underapproximation `greedyTwoTerm lucasShiftSeq θ` is the
greatest element of `twoTermUnderapproxSet lucasShiftSeq θ` (`1 ≤ m ≤ n`) if and only if `θ` avoids
the distinct-denominator suboptimal union, the even- and odd-stratum repeated-denominator unions,
and the `g_1(θ) = 1` repeated-denominator interval `(2 / L_4, 1 / L_3 + 1 / L_6]`. -/
theorem isGreatest_greedyTwoTerm_lucasShiftSeq_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    IsGreatest (twoTermUnderapproxSet lucasShiftSeq θ)
        (greedyTwoTerm lucasShiftSeq θ) ↔
      θ ∉ (⋃ n : ℕ, Set.Ioc
            ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
            ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11))) ∪
          (⋃ n : ℕ, Set.Ioc
            ((2 : ℝ) / Nat.lucas (2 * n + 5))
            ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (2 * n + 6))) ∪
          (⋃ n : ℕ, Set.Ioc
            ((2 : ℝ) / Nat.lucas (2 * n + 6))
            ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 8))) ∪
          Set.Ioc ((2 : ℝ) / Nat.lucas 4) ((1 : ℝ) / Nat.lucas 3 + (1 : ℝ) / Nat.lucas 6) := by
  rw [isGreatest_greedyTwoTerm_iff isFibTypeSeq_lucasShiftSeq hθ, strictSuboptimalSet_lucasShiftSeq,
    repeatSuboptimalSet_lucasShiftSeq]
  simp only [Set.union_assoc]

/-- Positive intended-domain witness for `lucasShiftSeq`: at `θ = 1 / 4 = 1 / L_3 ∈ (0, 1]`, both
the distinct-denominator and repeated-denominator greedy two-term underapproximations attain the
greatest element of their respective candidate sets. -/
theorem isGreatest_strict_and_compiled_lucasShiftSeq_one_div_four :
    IsGreatest (strictTwoTermUnderapproxSet lucasShiftSeq ((1 : ℝ) / 4))
        (strictGreedyTwoTerm lucasShiftSeq ((1 : ℝ) / 4)) ∧
      IsGreatest (twoTermUnderapproxSet lucasShiftSeq ((1 : ℝ) / 4))
        (greedyTwoTerm lucasShiftSeq ((1 : ℝ) / 4)) := by
  have h4 : (1 : ℝ) / lucasShiftSeq 1 = (1 : ℝ) / 4 := by
    rw [lucasShiftSeq_apply, show 1 + 2 = 3 from rfl, lucas_three]
    norm_num
  simpa only [h4] using isGreatest_strict_and_compiled_one_div_a1 isFibTypeSeq_lucasShiftSeq

/-- Negative intended-domain witness for `lucasShiftSeq`: `θ = 5 / 34 ∈ (0, 1]` lies inside the
`n = 0` suboptimal interval `(29 / 198, 206 / 1393]`, so neither the distinct-denominator nor the
repeated-denominator greedy two-term underapproximation is optimal at `θ = 5 / 34`. -/
theorem not_isGreatest_strict_and_compiled_lucasShiftSeq_five_div_thirtyFour :
    ¬ IsGreatest (strictTwoTermUnderapproxSet lucasShiftSeq ((5 : ℝ) / 34))
        (strictGreedyTwoTerm lucasShiftSeq ((5 : ℝ) / 34)) ∧
      ¬ IsGreatest (twoTermUnderapproxSet lucasShiftSeq ((5 : ℝ) / 34))
        (greedyTwoTerm lucasShiftSeq ((5 : ℝ) / 34)) := by
  have hθ : (5 : ℝ) / 34 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem0 : (5 : ℝ) / 34 ∈ ⋃ n : ℕ, Set.Ioc
      ((1 : ℝ) / Nat.lucas (2 * n + 5) + (1 : ℝ) / Nat.lucas (2 * n + 6))
      ((1 : ℝ) / Nat.lucas (2 * n + 4) + (1 : ℝ) / Nat.lucas (6 * n + 11)) := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [Set.mem_Ioc]
    simp only [Nat.mul_zero, Nat.zero_add, lucas_five, lucas_six, lucas_four, lucas_eleven]
    norm_num
  refine ⟨?_, ?_⟩
  · intro hGreat
    exact (isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff hθ).mp hGreat hmem0
  · intro hGreat
    exact (isGreatest_greedyTwoTerm_lucasShiftSeq_iff hθ).mp hGreat
      (Or.inl (Or.inl (Or.inl hmem0)))

/-- Model-separating witness at `greedyFirstIdx lucasShiftSeq (3 / 10) = 1`: `θ = 3 / 10 ∈ (0, 1]`
lies in the `g_1(θ) = 1` repeated-denominator interval `(2 / L_4, 1 / L_3 + 1 / L_6] =
(2 / 7, 11 / 36]`, so `strictGreedyTwoTerm lucasShiftSeq (3 / 10)` is greatest in
`strictTwoTermUnderapproxSet lucasShiftSeq (3 / 10)` while `greedyTwoTerm lucasShiftSeq (3 / 10)`
is not greatest in `twoTermUnderapproxSet lucasShiftSeq (3 / 10)`. -/
theorem isGreatest_strict_and_not_compiled_lucasShiftSeq_three_div_ten :
    IsGreatest (strictTwoTermUnderapproxSet lucasShiftSeq ((3 : ℝ) / 10))
        (strictGreedyTwoTerm lucasShiftSeq ((3 : ℝ) / 10)) ∧
      ¬ IsGreatest (twoTermUnderapproxSet lucasShiftSeq ((3 : ℝ) / 10))
        (greedyTwoTerm lucasShiftSeq ((3 : ℝ) / 10)) := by
  have hθ : (3 : ℝ) / 10 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [isGreatest_strictGreedyTwoTerm_lucasShiftSeq_iff hθ, ← strictSuboptimalSet_lucasShiftSeq]
    refine notMem_strictSuboptimalSet_of_one_div_a3_le isFibTypeSeq_lucasShiftSeq ?_ ?_
    · simp only [lucasShiftSeq_apply, show 3 + 2 = 5 from rfl, lucas_five]
      norm_num
    · rw [Set.mem_Ioc, xiThreshold_lucasShiftSeq]
      simp only [lucasShiftSeq_apply, show 2 + 2 = 4 from rfl,
        show 3 + (4 * 0 + 6) + 2 = 11 from rfl, lucas_four, lucas_eleven]
      rintro ⟨-, hhi⟩
      norm_num at hhi
  · intro hGreat
    have hmem : (3 : ℝ) / 10 ∈ Set.Ioc ((2 : ℝ) / Nat.lucas 4)
        ((1 : ℝ) / Nat.lucas 3 + (1 : ℝ) / Nat.lucas 6) := by
      rw [Set.mem_Ioc, lucas_four, lucas_three, lucas_six]
      norm_num
    exact (isGreatest_greedyTwoTerm_lucasShiftSeq_iff hθ).mp hGreat (Or.inr hmem)

end Papers.arxiv_2501_14580
