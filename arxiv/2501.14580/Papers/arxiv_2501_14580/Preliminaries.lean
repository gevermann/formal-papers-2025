module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences", arXiv:2501.14580 (v1),
https://arxiv.org/abs/2501.14580. Original paper copyright (c) 2025 Mark Shiliaev, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Int.Fib.Basic
public import Papers.arxiv_2501_14580.Defs

/-!
# Preliminary Identities and Reciprocal Inequalities

Section 2 algebraic identities, discriminant determinant formulas, threshold characterizations,
and reciprocal inequalities for Fibonacci-type sequences in Mark Shiliaev, *The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences* (`arXiv:2501.14580v1`), together
with repeated-denominator reciprocal comparison lemmas used in the full two-term optimality
analysis.

## Main declarations

- **Linear Fibonacci representations and determinant identities (`Section 2`)**:
  - `Papers.arxiv_2501_14580.IsFibTypeSeq.apply_eq_intFib_linear`: representation
    `a n = a 0 * F_{n - 1} + a 1 * F_n` in terms of `Int.fib`.
  - `Papers.arxiv_2501_14580.IsFibTypeSeq.add_apply_eq_intFib_linear`: shift identity
    `a (n + m) = F_{n - 1} * a m + F_n * a (m + 1)`, with natural-index specializations
    `IsFibTypeSeq.add_succ_apply_eq_natFib_linear` and `IsFibTypeSeq.two_mul_add_three_add_eq`.
  - `Papers.arxiv_2501_14580.IsFibTypeSeq.mul_add_three_sub_mul_add_one_add_two`: three-step
    determinant identity `a n * a (n + 3) - a (n + 1) * a (n + 2) = (-1)^n * χ`.
- **Threshold characterizations and reciprocal inequalities (`Section 2`)**:
  - `Papers.arxiv_2501_14580.one_div_odd_add_one_div_even_sub_one_div_even`: exact identity
    `1 / a (2n + 3) + 1 / a (2n + 4) - 1 / a (2n + 2) = χ / (a (2n + 2) a (2n + 3) a (2n + 4))`.
  - `Papers.arxiv_2501_14580.xiThreshold_mem_int_iff`,
    `Papers.arxiv_2501_14580.isGreatest_xiThreshold_inv`,
    `Papers.arxiv_2501_14580.isGreatest_xiThreshold_twoTerm`,
    `Papers.arxiv_2501_14580.twoTerm_le_at_xiThreshold`,
    `Papers.arxiv_2501_14580.twoTerm_lt_of_xiThreshold_lt`,
    `Papers.arxiv_2501_14580.xiThreshold_eq_of_int_bounds`: reciprocal and integer-bound
    characterizations of `xiThreshold a n`.
  - `Papers.arxiv_2501_14580.one_div_odd_sub_even_sub_odd_eq`,
    `Papers.arxiv_2501_14580.one_div_odd_sub_even_sub_odd_pos`,
    `Papers.arxiv_2501_14580.one_div_even_add_one_div_odd_lt`: odd-index reciprocal gap
    identity and strict inequality `1 / a (2n + 2) + 1 / a (2n + 3) < 1 / a (2n + 1)`.
  - `Papers.arxiv_2501_14580.one_div_odd_add_even_sub_even_pos`,
    `Papers.arxiv_2501_14580.one_div_even_lt_one_div_odd_add_even`: even-index strict inequality
    `1 / a (2n + 2) < 1 / a (2n + 3) + 1 / a (2n + 4)`.
  - `Papers.arxiv_2501_14580.one_div_even_sub_odd_sub_odd_add_two_pos`,
    `Papers.arxiv_2501_14580.one_div_odd_add_odd_add_two_lt_even`: non-consecutive reciprocal
    bound `1 / a (2n + 3) + 1 / a (2n + 5) < 1 / a (2n + 2)`.
- **Repeated-denominator comparisons**:
  - `Papers.arxiv_2501_14580.two_div_add_two_lt_one_div`,
    `Papers.arxiv_2501_14580.one_div_lt_two_div_succ`,
    `Papers.arxiv_2501_14580.two_div_succ_lt_one_div_pred`,
    `Papers.arxiv_2501_14580.two_div_succ_lt_one_div_add_one_div_add_two`: general comparisons for
    repeated reciprocals `2 / a m`.
  - `Papers.arxiv_2501_14580.IsFibTypeSeq.mul_add_five_sub_mul_add_two_add_three`: five-step
    determinant identity `a n * a (n + 5) - a (n + 2) * a (n + 3) = 2 * ((-1)^n * χ)`, with
    parity consequences `even_repeat_gt_add_five`, `odd_repeat_lt_add_six`, and
    `odd_repeat_gt_add_seven`.

## Source correspondence

In `main.tex`:
- Section 2, Equation `\eqref{e1}` (line 271) and Appendix proof (lines 475–498): `Int.fib_add`
  from `Mathlib.Data.Int.Fib.Basic`.
- Section 2, Equation `\eqref{e2}` (line 273): `IsFibTypeSeq.apply_eq_intFib_linear`.
- Section 2, Lemma 2.1 (`\label{l1}`, lines 264–281): `IsFibTypeSeq.add_apply_eq_intFib_linear`,
  `IsFibTypeSeq.add_succ_apply_eq_natFib_linear`, `IsFibTypeSeq.two_mul_add_three_add_eq`.
- Section 2, Lemma 2.2 (`\eqref{e3}`, lines 289–304):
  `IsFibTypeSeq.mul_add_three_sub_mul_add_one_add_two`.
- Section 2, Corollary 2.3 (`\label{c3}`, `\eqref{e10}`, `\eqref{e11}`, lines 306–320):
  `one_div_odd_add_one_div_even_sub_one_div_even`, `xiThreshold_mem_int_iff`,
  `isGreatest_xiThreshold_inv`, `isGreatest_xiThreshold_twoTerm`,
  `twoTerm_le_at_xiThreshold`, `twoTerm_lt_of_xiThreshold_lt`, `xiThreshold_eq_of_int_bounds`.
- Section 2, Corollary 2.4 (`\label{c1}`, lines 323–337): `one_div_odd_sub_even_sub_odd_eq`,
  `one_div_odd_sub_even_sub_odd_pos`, `one_div_even_add_one_div_odd_lt`.
- Section 2, Corollary 2.5 (`\label{c2}`, lines 340–348): `one_div_odd_add_even_sub_even_pos`,
  `one_div_even_lt_one_div_odd_add_even`.
- Section 2, Lemma 2.6 (`\label{l2}`, lines 351–370):
  `one_div_even_sub_odd_sub_odd_add_two_pos`, `one_div_odd_add_odd_add_two_lt_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14580

section Preliminaries

variable {a : ℕ → ℤ} (ha : IsFibTypeSeq a)

include ha

/-! ### Linear Fibonacci representations and determinant identities -/

/-- Every term `a n` of a Fibonacci-type sequence is the integer-Fibonacci linear combination
`a 0 * F_{n - 1} + a 1 * F_n`. -/
theorem IsFibTypeSeq.apply_eq_intFib_linear (n : ℕ) :
    a n = a 0 * Int.fib ((n : ℤ) - 1) + a 1 * Int.fib (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [ha.add_two n, ih1, ih0]
    have hf1 : Int.fib (((n + 2 : ℕ) : ℤ) - 1) =
        Int.fib ((n : ℤ) - 1) + Int.fib (((n + 1 : ℕ) : ℤ) - 1) := by
      rw [show ((n + 2 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 2 by push_cast; ring,
        Int.fib_add_two]
      congr 2
      push_cast
      ring
    have hf2 : Int.fib ((n + 2 : ℕ) : ℤ) =
        Int.fib (n : ℤ) + Int.fib ((n + 1 : ℕ) : ℤ) := by
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Int.fib_add_two]
      congr 2
    rw [hf1, hf2]
    ring

/-- For a Fibonacci-type sequence `a`, addition formula expressing `a (n + m)` as a linear
combination of `a m` and `a (m + 1)` with integer Fibonacci coefficients `F_{n - 1}` and `F_n`. -/
theorem IsFibTypeSeq.add_apply_eq_intFib_linear (m n : ℕ) :
    a (n + m) = Int.fib ((n : ℤ) - 1) * a m + Int.fib (n : ℤ) * a (m + 1) := by
  rw [ha.apply_eq_intFib_linear (n + m), ha.apply_eq_intFib_linear m,
    ha.apply_eq_intFib_linear (m + 1)]
  have hf1 : Int.fib (((n + m : ℕ) : ℤ) - 1) =
      Int.fib ((n : ℤ) - 1) * Int.fib ((m : ℤ) - 1) + Int.fib (n : ℤ) * Int.fib (m : ℤ) := by
    rw [show ((n + m : ℕ) : ℤ) - 1 = (n : ℤ) + ((m : ℤ) - 1) by push_cast; ring,
      Int.fib_add, sub_add_cancel]
  have hf2 : Int.fib ((n + m : ℕ) : ℤ) =
      Int.fib ((n : ℤ) - 1) * Int.fib (m : ℤ) + Int.fib (n : ℤ) * Int.fib ((m : ℤ) + 1) := by
    rw [Nat.cast_add, Int.fib_add]
  have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  rw [hf1, hf2, hm1, Nat.cast_add, Nat.cast_one]
  ring

/-- For a Fibonacci-type sequence `a`, natural-index shift formula expressing `a (m + 1 + k)` as a
linear combination of `a m` and `a (m + 1)` with natural Fibonacci coefficients `F_k` and
`F_{k + 1}`. -/
theorem IsFibTypeSeq.add_succ_apply_eq_natFib_linear (m k : ℕ) :
    a (m + 1 + k) = a m * Nat.fib k + a (m + 1) * Nat.fib (k + 1) := by
  rw [show m + 1 + k = (k + 1) + m by omega, ha.add_apply_eq_intFib_linear m (k + 1)]
  have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  rw [hk1, Int.fib_natCast, Int.fib_natCast]
  ring

/-- For a Fibonacci-type sequence `a`, shifted linear representation of `a (2 * n + 3 + k)` in
terms of `a (2 * n + 2)` and `a (2 * n + 3)`. -/
theorem IsFibTypeSeq.two_mul_add_three_add_eq (n k : ℕ) :
    a (2 * n + 3 + k) = a (2 * n + 2) * Nat.fib k + a (2 * n + 3) * Nat.fib (k + 1) := by
  simpa [show 2 * n + 2 + 1 = 2 * n + 3 by omega] using
    ha.add_succ_apply_eq_natFib_linear (2 * n + 2) k

/-- For a Fibonacci-type sequence `a`, three-step Cassini-type determinant identity
`a n * a (n + 3) - a (n + 1) * a (n + 2) = (-1)^n * fibTypeDiscr a`. -/
theorem IsFibTypeSeq.mul_add_three_sub_mul_add_one_add_two (n : ℕ) :
    a n * a (n + 3) - a (n + 1) * a (n + 2) = (-1 : ℤ) ^ n * fibTypeDiscr a := by
  induction n with
  | zero =>
    have h2 : a 2 = a 1 + a 0 := ha.add_two 0
    have h3 : a 3 = a 2 + a 1 := ha.add_two 1
    simp only [Nat.zero_add, pow_zero, one_mul]
    rw [fibTypeDiscr_def, h3, h2]
    ring
  | succ k ih =>
    have h2 : a (k + 2) = a (k + 1) + a k := ha.add_two k
    have h4 : a (k + 4) = a (k + 3) + a (k + 2) := by
      simpa [show (k + 2) + 2 = k + 4 by omega] using ha.add_two (k + 2)
    rw [show k + 1 + 3 = k + 4 by omega, show k + 1 + 1 = k + 2 by omega,
      show k + 1 + 2 = k + 3 by omega]
    calc
      a (k + 1) * a (k + 4) - a (k + 2) * a (k + 3)
        = -(a k * a (k + 3) - a (k + 1) * a (k + 2)) := by
          rw [h4, h2]
          ring
      _ = -((-1 : ℤ) ^ k * fibTypeDiscr a) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1) * fibTypeDiscr a := by rw [pow_succ]; ring

/-! ### Threshold characterizations and reciprocal inequalities -/

/-- For a Fibonacci-type sequence `a`, exact identity expressing
`(1 : ℝ) / a (2n + 3) + 1 / a (2n + 4) - 1 / a (2n + 2)` as
`fibTypeDiscr a / (a (2n + 2) * a (2n + 3) * a (2n + 4))`. -/
theorem one_div_odd_add_one_div_even_sub_one_div_even (n : ℕ) :
    (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) - (1 : ℝ) / a (2 * n + 2) =
      (fibTypeDiscr a : ℝ) / ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 4)) := by
  have ha2 : (0 : ℝ) < a (2 * n + 2) := Int.cast_pos.mpr (ha.pos (2 * n + 2))
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have ha4 : (0 : ℝ) < a (2 * n + 4) := Int.cast_pos.mpr (ha.pos (2 * n + 4))
  have hrec : a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) := by
    simpa [show (2 * n + 1) + 2 = 2 * n + 3 by omega] using ha.add_two (2 * n + 1)
  have hdet := ha.mul_add_three_sub_mul_add_one_add_two (2 * n + 1)
  rw [show 2 * n + 1 + 3 = 2 * n + 4 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega,
    show 2 * n + 1 + 2 = 2 * n + 3 by omega,
    Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul] at hdet
  have hnum : a (2 * n + 2) * a (2 * n + 4) + a (2 * n + 2) * a (2 * n + 3) -
      a (2 * n + 3) * a (2 * n + 4) = fibTypeDiscr a := by
    have hsub : (a (2 * n + 2) - a (2 * n + 3)) * a (2 * n + 4) =
        -a (2 * n + 1) * a (2 * n + 4) := by
      rw [hrec]
      ring
    linarith
  have hnum_real : (a (2 * n + 2) : ℝ) * a (2 * n + 4) + (a (2 * n + 2) : ℝ) * a (2 * n + 3) -
      (a (2 * n + 3) : ℝ) * a (2 * n + 4) = fibTypeDiscr a := by
    exact_mod_cast hnum
  field_simp [ha2.ne', ha3.ne', ha4.ne']
  linarith

/-- For a Fibonacci-type sequence `a`, integer cleared-denominator equivalence between
`a (2 * n + 3 + k) * fibTypeDiscr a ≤ a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4)` and the
defining inequality of `xiThreshold a n`. -/
theorem xiThreshold_mem_int_iff (n k : ℕ) :
    (a (2 * n + 3 + k) * fibTypeDiscr a ≤ a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4)) ↔
      ((a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a) := by
  rw [xiThreshold_mem_iff ha n k, ← ha.two_mul_add_three_add_eq n k]

/-- For a Fibonacci-type sequence `a`, `xiThreshold a n` is the greatest nonnegative integer `k`
satisfying
`fibTypeDiscr a / (a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4)) ≤ 1 / a (2 * n + 3 + k)`. -/
theorem isGreatest_xiThreshold_inv (n : ℕ) :
    IsGreatest {k : ℕ |
      (fibTypeDiscr a : ℝ) / ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 4)) ≤
        (1 : ℝ) / a (2 * n + 3 + k)} (xiThreshold a n) := by
  have hset : {k : ℕ |
      (fibTypeDiscr a : ℝ) / ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 4)) ≤
        (1 : ℝ) / a (2 * n + 3 + k)} =
      {k : ℕ | (a (2 * n + 2) : ℝ) * Nat.fib k + (a (2 * n + 3) : ℝ) * Nat.fib (k + 1) ≤
        ((a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) / fibTypeDiscr a} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← xiThreshold_mem_int_iff ha n k]
    have hprod_pos : (0 : ℝ) < (a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 4) :=
      mul_pos (mul_pos (Int.cast_pos.mpr (ha.pos _)) (Int.cast_pos.mpr (ha.pos _)))
        (Int.cast_pos.mpr (ha.pos _))
    have hak_pos : (0 : ℝ) < a (2 * n + 3 + k) := Int.cast_pos.mpr (ha.pos _)
    rw [div_le_div_iff₀ hprod_pos hak_pos, one_mul, mul_comm (fibTypeDiscr a : ℝ)]
    norm_cast
  rw [hset]
  exact isGreatest_xiThreshold ha n

/-- For a Fibonacci-type sequence `a`, `xiThreshold a n` is the greatest nonnegative integer `k`
satisfying `1 / a (2 * n + 3) + 1 / a (2 * n + 4) ≤ 1 / a (2 * n + 2) + 1 / a (2 * n + 3 + k)`. -/
theorem isGreatest_xiThreshold_twoTerm (n : ℕ) :
    IsGreatest {k : ℕ |
      (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) ≤
        (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + k)} (xiThreshold a n) := by
  have hset : {k : ℕ |
      (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) ≤
        (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + k)} =
      {k : ℕ |
        (fibTypeDiscr a : ℝ) / ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 4)) ≤
          (1 : ℝ) / a (2 * n + 3 + k)} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← one_div_odd_add_one_div_even_sub_one_div_even ha n]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact isGreatest_xiThreshold_inv ha n

/-- For a Fibonacci-type sequence `a`, at `k = xiThreshold a n` the two-term sum
`1 / a (2n + 2) + 1 / a (2n + 3 + ξ(n))` is at least `1 / a (2n + 3) + 1 / a (2n + 4)`. -/
theorem twoTerm_le_at_xiThreshold (n : ℕ) :
    (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) ≤
      (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + xiThreshold a n) :=
  (isGreatest_xiThreshold_twoTerm ha n).1

/-- For a Fibonacci-type sequence `a` and `k > xiThreshold a n`,
`1 / a (2n + 2) + 1 / a (2n + 3 + k)` is strictly smaller than `1 / a (2n + 3) + 1 / a (2n + 4)`. -/
theorem twoTerm_lt_of_xiThreshold_lt (n : ℕ) {k : ℕ} (hk : xiThreshold a n < k) :
    (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3 + k) <
      (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) := by
  by_contra hle
  push Not at hle
  have hmem := (isGreatest_xiThreshold_twoTerm ha n).2 hle
  omega

/-- For a Fibonacci-type sequence `a`, integer bracket criterion proving `xiThreshold a n = k` from
the lower inequality at `k` and strict upper inequality at `k + 1`. -/
theorem xiThreshold_eq_of_int_bounds (n k : ℕ)
    (hle : a (2 * n + 3 + k) * fibTypeDiscr a ≤ a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4))
    (hlt : a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) <
      a (2 * n + 4 + k) * fibTypeDiscr a) :
    xiThreshold a n = k := by
  rw [xiThreshold_eq_iff ha]
  refine ⟨(xiThreshold_mem_int_iff ha n k).mp hle, ?_⟩
  by_contra hle_succ
  push Not at hle_succ
  have hsucc : a (2 * n + 3 + (k + 1)) * fibTypeDiscr a ≤
      a (2 * n + 2) * a (2 * n + 3) * a (2 * n + 4) :=
    (xiThreshold_mem_int_iff ha n (k + 1)).mpr hle_succ
  rw [show 2 * n + 3 + (k + 1) = 2 * n + 4 + k by omega] at hsucc
  omega

/-- For a Fibonacci-type sequence `a`, exact identity expressing
`(1 : ℝ) / a (2n + 1) - 1 / a (2n + 2) - 1 / a (2n + 3)` as
`fibTypeDiscr a / (a (2n + 1) * a (2n + 2) * a (2n + 3))`. -/
theorem one_div_odd_sub_even_sub_odd_eq (n : ℕ) :
    (1 : ℝ) / a (2 * n + 1) - (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 3) =
      (fibTypeDiscr a : ℝ) / ((a (2 * n + 1) : ℝ) * a (2 * n + 2) * a (2 * n + 3)) := by
  have ha1 : (0 : ℝ) < a (2 * n + 1) := Int.cast_pos.mpr (ha.pos (2 * n + 1))
  have ha2 : (0 : ℝ) < a (2 * n + 2) := Int.cast_pos.mpr (ha.pos (2 * n + 2))
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have hrec : a (2 * n + 2) = a (2 * n + 1) + a (2 * n) := ha.add_two (2 * n)
  have hdet := ha.mul_add_three_sub_mul_add_one_add_two (2 * n)
  rw [Even.neg_one_pow ⟨n, by omega⟩, one_mul] at hdet
  have hnum : a (2 * n + 2) * a (2 * n + 3) - a (2 * n + 1) * a (2 * n + 3) -
      a (2 * n + 1) * a (2 * n + 2) = fibTypeDiscr a := by
    have hsub : (a (2 * n + 2) - a (2 * n + 1)) * a (2 * n + 3) =
        a (2 * n) * a (2 * n + 3) := by
      rw [hrec]
      ring
    linarith
  have hnum_real : (a (2 * n + 2) : ℝ) * a (2 * n + 3) - (a (2 * n + 1) : ℝ) * a (2 * n + 3) -
      (a (2 * n + 1) : ℝ) * a (2 * n + 2) = fibTypeDiscr a := by
    exact_mod_cast hnum
  field_simp [ha1.ne', ha2.ne', ha3.ne']
  linarith

/-- For a Fibonacci-type sequence `a`,
`0 < (1 : ℝ) / a (2n + 1) - 1 / a (2n + 2) - 1 / a (2n + 3)`. -/
theorem one_div_odd_sub_even_sub_odd_pos (n : ℕ) :
    0 < (1 : ℝ) / a (2 * n + 1) - (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 3) := by
  rw [one_div_odd_sub_even_sub_odd_eq ha n]
  exact div_pos (Int.cast_pos.mpr ha.discr_pos)
    (mul_pos (mul_pos (Int.cast_pos.mpr (ha.pos _)) (Int.cast_pos.mpr (ha.pos _)))
      (Int.cast_pos.mpr (ha.pos _)))

/-- For a Fibonacci-type sequence `a`,
`(1 : ℝ) / a (2n + 2) + 1 / a (2n + 3) < 1 / a (2n + 1)`. -/
theorem one_div_even_add_one_div_odd_lt (n : ℕ) :
    (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 3) < (1 : ℝ) / a (2 * n + 1) := by
  linarith [one_div_odd_sub_even_sub_odd_pos ha n]

/-- For a Fibonacci-type sequence `a`,
`0 < (1 : ℝ) / a (2n + 3) + 1 / a (2n + 4) - 1 / a (2n + 2)`. -/
theorem one_div_odd_add_even_sub_even_pos (n : ℕ) :
    0 < (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) - (1 : ℝ) / a (2 * n + 2) := by
  rw [one_div_odd_add_one_div_even_sub_one_div_even ha n]
  exact div_pos (Int.cast_pos.mpr ha.discr_pos)
    (mul_pos (mul_pos (Int.cast_pos.mpr (ha.pos _)) (Int.cast_pos.mpr (ha.pos _)))
      (Int.cast_pos.mpr (ha.pos _)))

/-- For a Fibonacci-type sequence `a`,
`(1 : ℝ) / a (2n + 2) < 1 / a (2n + 3) + 1 / a (2n + 4)`. -/
theorem one_div_even_lt_one_div_odd_add_even (n : ℕ) :
    (1 : ℝ) / a (2 * n + 2) < (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 4) := by
  linarith [one_div_odd_add_even_sub_even_pos ha n]

/-- For a Fibonacci-type sequence `a`,
`0 < (1 : ℝ) / a (2n + 2) - 1 / a (2n + 3) - 1 / a (2n + 5)`. -/
theorem one_div_even_sub_odd_sub_odd_add_two_pos (n : ℕ) :
    0 < (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 5) := by
  have ha2 : (0 : ℝ) < a (2 * n + 2) := Int.cast_pos.mpr (ha.pos (2 * n + 2))
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have ha5 : (0 : ℝ) < a (2 * n + 5) := Int.cast_pos.mpr (ha.pos (2 * n + 5))
  have h2 : a (2 * n + 2) = a (2 * n + 1) + a (2 * n) := ha.add_two (2 * n)
  have h3 : a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) := by
    simpa [show (2 * n + 1) + 2 = 2 * n + 3 by omega] using ha.add_two (2 * n + 1)
  have h4 : a (2 * n + 4) = a (2 * n + 3) + a (2 * n + 2) := by
    simpa [show (2 * n + 2) + 2 = 2 * n + 4 by omega] using ha.add_two (2 * n + 2)
  have h5 : a (2 * n + 5) = a (2 * n + 4) + a (2 * n + 3) := by
    simpa [show (2 * n + 3) + 2 = 2 * n + 5 by omega] using ha.add_two (2 * n + 3)
  have hnum_pos : 0 < a (2 * n + 3) * a (2 * n + 5) - a (2 * n + 2) * a (2 * n + 5) -
      a (2 * n + 2) * a (2 * n + 3) := by
    have hid : a (2 * n + 3) * a (2 * n + 5) - a (2 * n + 2) * a (2 * n + 5) -
        a (2 * n + 2) * a (2 * n + 3) =
        a (2 * n + 1) * a (2 * n + 2) + a (2 * n + 3) * (a (2 * n + 1) - a (2 * n)) := by
      rw [h5, h4, h3, h2]
      ring
    rw [hid]
    have hle : a (2 * n) ≤ a (2 * n + 1) := ha.le_succ (2 * n)
    have hp1 : 0 < a (2 * n + 1) := ha.pos (2 * n + 1)
    have hp2 : 0 < a (2 * n + 2) := ha.pos (2 * n + 2)
    have hp3 : 0 < a (2 * n + 3) := ha.pos (2 * n + 3)
    nlinarith
  have heq : (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 5) =
      ((a (2 * n + 3) * a (2 * n + 5) - a (2 * n + 2) * a (2 * n + 5) -
        a (2 * n + 2) * a (2 * n + 3) : ℤ) : ℝ) /
        ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 5)) := by
    push_cast
    field_simp [ha2.ne', ha3.ne', ha5.ne']
  rw [heq]
  exact div_pos (Int.cast_pos.mpr hnum_pos) (mul_pos (mul_pos ha2 ha3) ha5)

/-- For a Fibonacci-type sequence `a`,
`(1 : ℝ) / a (2n + 3) + 1 / a (2n + 5) < 1 / a (2n + 2)`. -/
theorem one_div_odd_add_odd_add_two_lt_even (n : ℕ) :
    (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 5) < (1 : ℝ) / a (2 * n + 2) := by
  linarith [one_div_even_sub_odd_sub_odd_add_two_pos ha n]

/-! ### Repeated-denominator algebraic and reciprocal comparison lemmas -/

/-- For a Fibonacci-type sequence `a` and `1 ≤ k`, `(2 : ℝ) / a (k + 2) < (1 : ℝ) / a k`. -/
theorem two_div_add_two_lt_one_div {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) / a (k + 2) < (1 : ℝ) / a k := by
  have hak : (0 : ℝ) < a k := Int.cast_pos.mpr (ha.pos k)
  have hak2 : (0 : ℝ) < a (k + 2) := Int.cast_pos.mpr (ha.pos (k + 2))
  rw [div_lt_div_iff₀ hak2 hak, one_mul]
  have hrec : a (k + 2) = a (k + 1) + a k := ha.add_two k
  have hlt : a k < a (k + 1) := ha.lt_succ hk
  exact_mod_cast (show 2 * a k < a (k + 2) by omega)

/-- For a Fibonacci-type sequence `a` and `2 ≤ k`, `(1 : ℝ) / a k < (2 : ℝ) / a (k + 1)`. -/
theorem one_div_lt_two_div_succ {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / a k < (2 : ℝ) / a (k + 1) := by
  have hak : (0 : ℝ) < a k := Int.cast_pos.mpr (ha.pos k)
  have hak1 : (0 : ℝ) < a (k + 1) := Int.cast_pos.mpr (ha.pos (k + 1))
  rw [div_lt_div_iff₀ hak hak1, one_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrec : a (m + 2 + 1) = a (m + 2) + a (m + 1) := ha.add_two (m + 1)
  have hlt : a (m + 1) < a (m + 2) := ha.lt_succ (by omega)
  exact_mod_cast (show a (m + 2 + 1) < 2 * a (m + 2) by omega)

/-- For a Fibonacci-type sequence `a` and `2 ≤ k`, `(2 : ℝ) / a (k + 1) < (1 : ℝ) / a (k - 1)`. -/
theorem two_div_succ_lt_one_div_pred {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) / a (k + 1) < (1 : ℝ) / a (k - 1) := by
  simpa [show k - 1 + 2 = k + 1 by omega] using
    two_div_add_two_lt_one_div ha (k := k - 1) (by omega)

/-- For a Fibonacci-type sequence `a` and `2 ≤ k`,
`(2 : ℝ) / a (k + 1) < (1 : ℝ) / a k + (1 : ℝ) / a (k + 2)`. -/
theorem two_div_succ_lt_one_div_add_one_div_add_two {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) / a (k + 1) < (1 : ℝ) / a k + (1 : ℝ) / a (k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ha2 : (0 : ℝ) < a (m + 2) := Int.cast_pos.mpr (ha.pos (m + 2))
  have ha3 : (0 : ℝ) < a (m + 2 + 1) := Int.cast_pos.mpr (ha.pos (m + 2 + 1))
  have ha4 : (0 : ℝ) < a (m + 2 + 2) := Int.cast_pos.mpr (ha.pos (m + 2 + 2))
  have h2 : a (m + 2) = a (m + 1) + a m := ha.add_two m
  have h3 : a (m + 2 + 1) = a (m + 2) + a (m + 1) := ha.add_two (m + 1)
  have h4 : a (m + 2 + 2) = a (m + 2 + 1) + a (m + 2) := ha.add_two (m + 2)
  have hnum_pos : 0 < a (m + 2 + 1) * a (m + 2 + 2) + a (m + 2) * a (m + 2 + 1) -
      2 * a (m + 2) * a (m + 2 + 2) := by
    have hid : a (m + 2 + 1) * a (m + 2 + 2) + a (m + 2) * a (m + 2 + 1) -
        2 * a (m + 2) * a (m + 2 + 2) = 2 * a (m + 1) ^ 2 - a m ^ 2 := by
      rw [h4, h3, h2]
      ring
    rw [hid]
    have hm_pos : 0 < a m := ha.pos m
    have hm_le : a m ≤ a (m + 1) := ha.le_succ m
    nlinarith
  have hdiff : (1 : ℝ) / a (m + 2) + (1 : ℝ) / a (m + 2 + 2) - (2 : ℝ) / a (m + 2 + 1) =
      ((a (m + 2 + 1) * a (m + 2 + 2) + a (m + 2) * a (m + 2 + 1) -
        2 * a (m + 2) * a (m + 2 + 2) : ℤ) : ℝ) /
        ((a (m + 2) : ℝ) * a (m + 2 + 1) * a (m + 2 + 2)) := by
    push_cast
    field_simp [ha2.ne', ha3.ne', ha4.ne']
  have hpos : 0 < (1 : ℝ) / a (m + 2) + (1 : ℝ) / a (m + 2 + 2) - (2 : ℝ) / a (m + 2 + 1) := by
    rw [hdiff]
    exact div_pos (Int.cast_pos.mpr hnum_pos) (mul_pos (mul_pos ha2 ha3) ha4)
  linarith

/-- For a Fibonacci-type sequence `a`, five-step determinant identity
`a n * a (n + 5) - a (n + 2) * a (n + 3) = 2 * ((-1)^n * fibTypeDiscr a)`. -/
theorem IsFibTypeSeq.mul_add_five_sub_mul_add_two_add_three (n : ℕ) :
    a n * a (n + 5) - a (n + 2) * a (n + 3) = 2 * ((-1 : ℤ) ^ n * fibTypeDiscr a) := by
  have h2 : a (n + 2) = a (n + 1) + a n := ha.add_two n
  have h3 : a (n + 3) = a (n + 2) + a (n + 1) := by
    simpa [show (n + 1) + 2 = n + 3 by omega] using ha.add_two (n + 1)
  have h4 : a (n + 4) = a (n + 3) + a (n + 2) := by
    simpa [show (n + 2) + 2 = n + 4 by omega] using ha.add_two (n + 2)
  have h5 : a (n + 5) = a (n + 4) + a (n + 3) := by
    simpa [show (n + 3) + 2 = n + 5 by omega] using ha.add_two (n + 3)
  have hid : a n * a (n + 5) - a (n + 2) * a (n + 3) =
      2 * (a n * a (n + 3) - a (n + 1) * a (n + 2)) := by
    rw [h5, h4, h3, h2]
    ring
  rw [hid, ha.mul_add_three_sub_mul_add_one_add_two n]

/-- For a Fibonacci-type sequence `a`,
`(1 : ℝ) / a (2n + 2) + 1 / a (2n + 5) < 2 / a (2n + 3)`. -/
theorem even_repeat_gt_add_five (n : ℕ) :
    (1 : ℝ) / a (2 * n + 2) + (1 : ℝ) / a (2 * n + 5) < (2 : ℝ) / a (2 * n + 3) := by
  have ha2 : (0 : ℝ) < a (2 * n + 2) := Int.cast_pos.mpr (ha.pos (2 * n + 2))
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have ha5 : (0 : ℝ) < a (2 * n + 5) := Int.cast_pos.mpr (ha.pos (2 * n + 5))
  have h2 : a (2 * n + 2) = a (2 * n + 1) + a (2 * n) := ha.add_two (2 * n)
  have h3 : a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) := by
    simpa [show (2 * n + 1) + 2 = 2 * n + 3 by omega] using ha.add_two (2 * n + 1)
  have hdet := ha.mul_add_five_sub_mul_add_two_add_three (2 * n)
  rw [Even.neg_one_pow ⟨n, by omega⟩, one_mul] at hdet
  have hnum : 2 * a (2 * n + 2) * a (2 * n + 5) - a (2 * n + 3) * a (2 * n + 5) -
      a (2 * n + 2) * a (2 * n + 3) = 2 * fibTypeDiscr a := by
    have hsub : (2 * a (2 * n + 2) - a (2 * n + 3)) * a (2 * n + 5) =
        a (2 * n) * a (2 * n + 5) := by
      rw [h3, h2]
      ring
    linarith
  have hdiff : (2 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 5) =
      (2 * (fibTypeDiscr a : ℝ)) / ((a (2 * n + 2) : ℝ) * a (2 * n + 3) * a (2 * n + 5)) := by
    have hnum_real : 2 * (a (2 * n + 2) : ℝ) * a (2 * n + 5) - (a (2 * n + 3) : ℝ) * a (2 * n + 5) -
        (a (2 * n + 2) : ℝ) * a (2 * n + 3) = 2 * fibTypeDiscr a := by
      exact_mod_cast hnum
    field_simp [ha2.ne', ha3.ne', ha5.ne']
    linarith
  have hpos : 0 < (2 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 2) - (1 : ℝ) / a (2 * n + 5) := by
    rw [hdiff]
    exact div_pos (mul_pos zero_lt_two (Int.cast_pos.mpr ha.discr_pos))
      (mul_pos (mul_pos ha2 ha3) ha5)
  linarith

/-- For a Fibonacci-type sequence `a`,
`(2 : ℝ) / a (2n + 4) < 1 / a (2n + 3) + 1 / a (2n + 6)`. -/
theorem odd_repeat_lt_add_six (n : ℕ) :
    (2 : ℝ) / a (2 * n + 4) < (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6) := by
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have ha4 : (0 : ℝ) < a (2 * n + 4) := Int.cast_pos.mpr (ha.pos (2 * n + 4))
  have ha6 : (0 : ℝ) < a (2 * n + 6) := Int.cast_pos.mpr (ha.pos (2 * n + 6))
  have h3 : a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) := by
    simpa [show (2 * n + 1) + 2 = 2 * n + 3 by omega] using ha.add_two (2 * n + 1)
  have h4 : a (2 * n + 4) = a (2 * n + 3) + a (2 * n + 2) := by
    simpa [show (2 * n + 2) + 2 = 2 * n + 4 by omega] using ha.add_two (2 * n + 2)
  have hdet := ha.mul_add_five_sub_mul_add_two_add_three (2 * n + 1)
  rw [show 2 * n + 1 + 5 = 2 * n + 6 by omega, show 2 * n + 1 + 2 = 2 * n + 3 by omega,
    show 2 * n + 1 + 3 = 2 * n + 4 by omega,
    Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul] at hdet
  have hnum : a (2 * n + 4) * a (2 * n + 6) + a (2 * n + 3) * a (2 * n + 4) -
      2 * a (2 * n + 3) * a (2 * n + 6) = 2 * fibTypeDiscr a := by
    have hsub : (a (2 * n + 4) - 2 * a (2 * n + 3)) * a (2 * n + 6) =
        -a (2 * n + 1) * a (2 * n + 6) := by
      rw [h4, h3]
      ring
    linarith
  have hdiff : (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6) - (2 : ℝ) / a (2 * n + 4) =
      (2 * (fibTypeDiscr a : ℝ)) / ((a (2 * n + 3) : ℝ) * a (2 * n + 4) * a (2 * n + 6)) := by
    have hnum_real : (a (2 * n + 4) : ℝ) * a (2 * n + 6) + (a (2 * n + 3) : ℝ) * a (2 * n + 4) -
        2 * (a (2 * n + 3) : ℝ) * a (2 * n + 6) = 2 * fibTypeDiscr a := by
      exact_mod_cast hnum
    field_simp [ha3.ne', ha4.ne', ha6.ne']
    linarith
  have hpos : 0 < (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 6) - (2 : ℝ) / a (2 * n + 4) := by
    rw [hdiff]
    exact div_pos (mul_pos zero_lt_two (Int.cast_pos.mpr ha.discr_pos))
      (mul_pos (mul_pos ha3 ha4) ha6)
  linarith

/-- For a Fibonacci-type sequence `a`,
`(1 : ℝ) / a (2n + 3) + 1 / a (2n + 7) < 2 / a (2n + 4)`. -/
theorem odd_repeat_gt_add_seven (n : ℕ) :
    (1 : ℝ) / a (2 * n + 3) + (1 : ℝ) / a (2 * n + 7) < (2 : ℝ) / a (2 * n + 4) := by
  have ha3 : (0 : ℝ) < a (2 * n + 3) := Int.cast_pos.mpr (ha.pos (2 * n + 3))
  have ha4 : (0 : ℝ) < a (2 * n + 4) := Int.cast_pos.mpr (ha.pos (2 * n + 4))
  have ha7 : (0 : ℝ) < a (2 * n + 7) := Int.cast_pos.mpr (ha.pos (2 * n + 7))
  have h3 : a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) := by
    simpa [show (2 * n + 1) + 2 = 2 * n + 3 by omega] using ha.add_two (2 * n + 1)
  have h4 : a (2 * n + 4) = a (2 * n + 3) + a (2 * n + 2) := by
    simpa [show (2 * n + 2) + 2 = 2 * n + 4 by omega] using ha.add_two (2 * n + 2)
  have h7 : a (2 * n + 7) = a (2 * n + 6) + a (2 * n + 5) := by
    simpa [show (2 * n + 5) + 2 = 2 * n + 7 by omega] using ha.add_two (2 * n + 5)
  have hdet := ha.mul_add_five_sub_mul_add_two_add_three (2 * n + 1)
  rw [show 2 * n + 1 + 5 = 2 * n + 6 by omega, show 2 * n + 1 + 2 = 2 * n + 3 by omega,
    show 2 * n + 1 + 3 = 2 * n + 4 by omega,
    Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul] at hdet
  have hnum_eq : 2 * a (2 * n + 3) * a (2 * n + 7) - a (2 * n + 4) * a (2 * n + 7) -
      a (2 * n + 3) * a (2 * n + 4) = a (2 * n + 1) * a (2 * n + 5) - 2 * fibTypeDiscr a := by
    have hsub : (2 * a (2 * n + 3) - a (2 * n + 4)) * a (2 * n + 7) =
        a (2 * n + 1) * a (2 * n + 6) + a (2 * n + 1) * a (2 * n + 5) := by
      rw [h7, h4, h3]
      ring
    linarith
  have ha0 : 0 < a 0 := ha.a0_pos
  have ha01 : a 0 ≤ a 1 := ha.a0_le_a1
  have ha5_ge : 8 * a 0 ≤ a (2 * n + 5) := by
    have hc2 : a 2 = a 1 + a 0 := ha.add_two 0
    have hc3 : a 3 = a 2 + a 1 := ha.add_two 1
    have hc4 : a 4 = a 3 + a 2 := ha.add_two 2
    have hc5 : a 5 = a 4 + a 3 := ha.add_two 3
    have hm : a 5 ≤ a (2 * n + 5) := ha.le_of_le (by omega)
    omega
  have ha2n1_ge : a 0 ≤ a (2 * n + 1) := ha.le_of_le (by omega)
  have hdisc_le : fibTypeDiscr a ≤ a 0 ^ 2 := by
    rw [fibTypeDiscr_def]
    nlinarith
  have hnum_pos : 0 < 2 * a (2 * n + 3) * a (2 * n + 7) - a (2 * n + 4) * a (2 * n + 7) -
      a (2 * n + 3) * a (2 * n + 4) := by
    rw [hnum_eq]
    nlinarith
  have hdiff : (2 : ℝ) / a (2 * n + 4) - (1 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 7) =
      ((2 * a (2 * n + 3) * a (2 * n + 7) - a (2 * n + 4) * a (2 * n + 7) -
        a (2 * n + 3) * a (2 * n + 4) : ℤ) : ℝ) /
        ((a (2 * n + 3) : ℝ) * a (2 * n + 4) * a (2 * n + 7)) := by
    push_cast
    field_simp [ha3.ne', ha4.ne', ha7.ne']
  have hpos : 0 < (2 : ℝ) / a (2 * n + 4) - (1 : ℝ) / a (2 * n + 3) - (1 : ℝ) / a (2 * n + 7) := by
    rw [hdiff]
    exact div_pos (Int.cast_pos.mpr hnum_pos) (mul_pos (mul_pos ha3 ha4) ha7)
  linarith

end Preliminaries

end Papers.arxiv_2501_14580
