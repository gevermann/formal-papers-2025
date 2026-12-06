module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences", arXiv:2501.14580 (v1),
https://arxiv.org/abs/2501.14580. Original paper copyright (c) 2025 Mark Shiliaev, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_14580.Defs
import Papers.arxiv_2501_14580.Preliminaries

/-!
# Explicit Threshold Evaluations for Fibonacci and Lucas Sequences

Explicit cubic product identities, integer bracketing inequalities, and closed-form threshold
evaluations for the shifted Fibonacci sequence `fibShiftSeq` (`n ↦ F_{n + 1}`) and the shifted
Lucas sequence `lucasShiftSeq` (`n ↦ L_{n + 2}`) in Mark Shiliaev, *The Best Two-Term
Underapproximation Using Numbers From Fibonacci-Type Sequences* (`arXiv:2501.14580v1`).

## Main declarations

- **Shifted Fibonacci cubic identity and threshold evaluation**:
  - `Papers.arxiv_2501_14580.five_mul_fib_cubic`: exact identity
    `5 * F_{2n + 3} * F_{2n + 4} * F_{2n + 5} = F_{6n + 12} + 2 * F_{2n + 4}`.
  - `Papers.arxiv_2501_14580.fib_six_mul_add_eight_le_cubic`,
    `Papers.arxiv_2501_14580.fib_cubic_lt_fib_six_mul_add_nine`: sharp Fibonacci bracketing
    bounds `F_{6n + 8} ≤ F_{2n + 3} * F_{2n + 4} * F_{2n + 5} < F_{6n + 9}`.
  - `Papers.arxiv_2501_14580.xiThreshold_fibShiftSeq`: closed-form evaluation
    `xiThreshold fibShiftSeq n = 4 * n + 4`.
- **Shifted Lucas cubic identity and threshold evaluations**:
  - `Papers.arxiv_2501_14580.five_mul_lucas_three_mul_add_three`: general Lucas tripling identity
    `5 * L_{3k + 3} = L_{k + 1} * (3 * L_k^2 + 3 * L_k * L_{k + 1} + 2 * L_{k + 1}^2)`.
  - `Papers.arxiv_2501_14580.lucas_even_mul_add_two_sub_sq`: even-index Lucas determinant
    identity `L_{2n + 4} * L_{2n + 6} - L_{2n + 5}^2 = 5` in `ℤ`.
  - `Papers.arxiv_2501_14580.lucas_cubic_eq`: exact consecutive Lucas triple-product identity
    `L_{2n + 4} * L_{2n + 5} * L_{2n + 6} = L_{6n + 15} + 2 * L_{2n + 5}`.
  - `Papers.arxiv_2501_14580.five_mul_lucas_six_mul_add_eleven_le_cubic`,
    `Papers.arxiv_2501_14580.lucas_cubic_lt_five_mul_lucas_six_mul_add_twelve`: sharp Lucas
    bracketing bounds `5 * L_{6n + 11} ≤ L_{2n + 4} * L_{2n + 5} * L_{2n + 6} < 5 * L_{6n + 12}`.
  - `Papers.arxiv_2501_14580.xiThreshold_lucasShiftSeq`: closed-form evaluation
    `xiThreshold lucasShiftSeq n = 4 * n + 6`.
  - `Papers.arxiv_2501_14580.firstRepeatThreshold_lucasShiftSeq`: repeated-denominator cutoff
    evaluation `firstRepeatThreshold lucasShiftSeq = 4`.
- **Section 4 proof-step discrepancy witnesses**:
  - `Papers.arxiv_2501_14580.not_five_mul_fib_cubic_sub_zero`,
    `Papers.arxiv_2501_14580.not_five_mul_fib_cubic_sub`: refutations of the sign-omitted
    Fibonacci triple-product expansion at `n = 0` and for all `n : ℕ`.
  - `Papers.arxiv_2501_14580.not_lucas_cubic_add_zero`,
    `Papers.arxiv_2501_14580.not_lucas_cubic_add`: refutations of the sign-omitted Lucas
    triple-product expansion at `n = 0` and for all `n : ℕ`.
  - `Papers.arxiv_2501_14580.not_lucas_add_fib_eq_lucas_zero`,
    `Papers.arxiv_2501_14580.lucas_two_mul_add_four_mul_fib_add_eq`: refutation of the off-by-one
    Lucas index identity `L_{2n+4} F_k + L_{2n+5} F_{k+1} = L_{2n+4+k}` at `n = 0, k = 0` and its
    exact shifted form `L_{2n+5+k}`.

## Source correspondence

In `main.tex`:
- Section 4, Proposition 4.1 proof (lines 414–434): `five_mul_fib_cubic`,
  `fib_six_mul_add_eight_le_cubic`, `fib_cubic_lt_fib_six_mul_add_nine`,
  `xiThreshold_fibShiftSeq`, `not_five_mul_fib_cubic_sub_zero`, `not_five_mul_fib_cubic_sub`.
- Section 4, Proposition 4.2 proof (lines 437–466): `five_mul_lucas_three_mul_add_three`,
  `lucas_even_mul_add_two_sub_sq`, `lucas_cubic_eq`,
  `five_mul_lucas_six_mul_add_eleven_le_cubic`, `lucas_cubic_lt_five_mul_lucas_six_mul_add_twelve`,
  `xiThreshold_lucasShiftSeq`, `firstRepeatThreshold_lucasShiftSeq`, `not_lucas_cubic_add_zero`,
  `not_lucas_cubic_add`, `not_lucas_add_fib_eq_lucas_zero`,
  `lucas_two_mul_add_four_mul_fib_add_eq`.

## Formalization Notes

In Section 4 of `main.tex` (`arXiv:2501.14580v1`):
- Lines 420–429 (Proposition 4.1 proof) write Binet's formula without the `(-1)^k` sign
  alternation on the conjugate term for odd `k = 2n + 3, 2n + 5`, yielding a false triple-product
  expansion (`not_five_mul_fib_cubic_sub_zero`, `not_five_mul_fib_cubic_sub`); the true identity is
  `five_mul_fib_cubic`.
- Lines 452–455 and 459–462 (Proposition 4.2 proof) similarly omit the odd-index sign alternation
  for `L_{2n + 5}`, yielding a false triple-product expansion (`not_lucas_cubic_add_zero`,
  `not_lucas_cubic_add`); the true identity is `lucas_cubic_eq`.
- Line 457 (Proposition 4.2 proof) writes `L_{2n+4} F_{\xi(n)} + L_{2n+5} F_{\xi(n)+1} =
  L_{2n+4+\xi(n)}`, which is off by one in the target index (`not_lucas_add_fib_eq_lucas_zero`);
  the exact identity is `L_{2n+5+\xi(n)}` (`lucas_two_mul_add_four_mul_fib_add_eq`, from
  `IsFibTypeSeq.two_mul_add_three_add_eq` in `Preliminaries.lean`).
See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2501_14580

/-! ### Fibonacci cubic identity and `xiThreshold` evaluation -/

/-- Five times the product of the three consecutive Fibonacci numbers `F_{2n + 3}`, `F_{2n + 4}`,
and `F_{2n + 5}` equals `F_{6n + 12} + 2 * F_{2n + 4}`. -/
theorem five_mul_fib_cubic (n : ℕ) :
    5 * Nat.fib (2 * n + 3) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) =
      Nat.fib (6 * n + 12) + 2 * Nat.fib (2 * n + 4) := by
  set k := 2 * n + 3
  have hk1 : 2 * n + 4 = k + 1 := by omega
  have hk2 : 2 * n + 5 = k + 2 := by omega
  have hk3 : 6 * n + 12 = (2 * k + 1) + (k + 1) + 1 := by omega
  have htrip : (Nat.fib ((2 * k + 1) + (k + 1) + 1) : ℤ) =
      (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (k + 1) +
        (Nat.fib (2 * k + 2) : ℤ) * Nat.fib (k + 2) := by
    exact_mod_cast Nat.fib_add (2 * k + 1) (k + 1)
  have hf2k1 : (Nat.fib (2 * k + 1) : ℤ) =
      (Nat.fib (k + 1) : ℤ) ^ 2 + (Nat.fib k : ℤ) ^ 2 := by
    exact_mod_cast Nat.fib_two_mul_add_one k
  have hf2k2 : (Nat.fib (2 * k + 2) : ℤ) =
      (Nat.fib (k + 1) : ℤ) * (2 * Nat.fib k + Nat.fib (k + 1)) := by
    exact_mod_cast Nat.fib_two_mul_add_two k
  have hfk2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two (n := k)
  have hcass : (Nat.fib (k + 2) : ℤ) * Nat.fib k - (Nat.fib (k + 1) : ℤ) ^ 2 = 1 := by
    rw [Nat.fib_add_two_mul_fib_sub_sq k, Even.neg_one_pow ⟨n + 2, by omega⟩]
  have hid : 5 * (Nat.fib k : ℤ) * Nat.fib (k + 1) * Nat.fib (k + 2) -
      Nat.fib ((2 * k + 1) + (k + 1) + 1) =
      2 * (Nat.fib (k + 1) : ℤ) *
        ((Nat.fib (k + 2) : ℤ) * Nat.fib k - (Nat.fib (k + 1) : ℤ) ^ 2) := by
    rw [htrip, hf2k1, hf2k2, hfk2]
    ring
  rw [hcass, mul_one] at hid
  rw [hk1, hk2, hk3]
  exact_mod_cast (show 5 * (Nat.fib k : ℤ) * Nat.fib (k + 1) * Nat.fib (k + 2) =
      Nat.fib ((2 * k + 1) + (k + 1) + 1) + 2 * Nat.fib (k + 1) by linarith)

/-- Lower Fibonacci bracketing bound `F_{6n + 8} ≤ F_{2n + 3} * F_{2n + 4} * F_{2n + 5}`. -/
theorem fib_six_mul_add_eight_le_cubic (n : ℕ) :
    Nat.fib (6 * n + 8) ≤ Nat.fib (2 * n + 3) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) := by
  have hcub : 5 * (Nat.fib (2 * n + 3) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5)) =
      Nat.fib (6 * n + 12) + 2 * Nat.fib (2 * n + 4) := by
    linarith [five_mul_fib_cubic n]
  have h10 : Nat.fib (6 * n + 10) = Nat.fib (6 * n + 8) + Nat.fib (6 * n + 9) :=
    Nat.fib_add_two (n := 6 * n + 8)
  have h11 : Nat.fib (6 * n + 11) = Nat.fib (6 * n + 9) + Nat.fib (6 * n + 10) :=
    Nat.fib_add_two (n := 6 * n + 9)
  have h12 : Nat.fib (6 * n + 12) = Nat.fib (6 * n + 10) + Nat.fib (6 * n + 11) :=
    Nat.fib_add_two (n := 6 * n + 10)
  have hmono : Nat.fib (6 * n + 8) ≤ Nat.fib (6 * n + 9) := Nat.fib_mono (by omega)
  omega

/-- Strict upper Fibonacci bracketing bound
`F_{2n + 3} * F_{2n + 4} * F_{2n + 5} < F_{6n + 9}`. -/
theorem fib_cubic_lt_fib_six_mul_add_nine (n : ℕ) :
    Nat.fib (2 * n + 3) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) < Nat.fib (6 * n + 9) := by
  have hcub : 5 * (Nat.fib (2 * n + 3) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5)) =
      Nat.fib (6 * n + 12) + 2 * Nat.fib (2 * n + 4) := by
    linarith [five_mul_fib_cubic n]
  have h9 : Nat.fib (6 * n + 9) = Nat.fib (6 * n + 7) + Nat.fib (6 * n + 8) :=
    Nat.fib_add_two (n := 6 * n + 7)
  have h10 : Nat.fib (6 * n + 10) = Nat.fib (6 * n + 8) + Nat.fib (6 * n + 9) :=
    Nat.fib_add_two (n := 6 * n + 8)
  have h11 : Nat.fib (6 * n + 11) = Nat.fib (6 * n + 9) + Nat.fib (6 * n + 10) :=
    Nat.fib_add_two (n := 6 * n + 9)
  have h12 : Nat.fib (6 * n + 12) = Nat.fib (6 * n + 10) + Nat.fib (6 * n + 11) :=
    Nat.fib_add_two (n := 6 * n + 10)
  have hlt : Nat.fib (2 * n + 4) < Nat.fib (6 * n + 7) :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  omega

/-- Closed-form evaluation `xiThreshold fibShiftSeq n = 4 * n + 4` for the shifted Fibonacci
sequence `n ↦ F_{n + 1}`. -/
@[simp, grind =]
theorem xiThreshold_fibShiftSeq (n : ℕ) : xiThreshold fibShiftSeq n = 4 * n + 4 := by
  refine xiThreshold_eq_of_int_bounds isFibTypeSeq_fibShiftSeq n (4 * n + 4) ?_ ?_
  · rw [fibTypeDiscr_fibShiftSeq, mul_one]
    simp only [fibShiftSeq_apply]
    rw [show 2 * n + 3 + (4 * n + 4) + 1 = 6 * n + 8 by omega]
    exact_mod_cast fib_six_mul_add_eight_le_cubic n
  · rw [fibTypeDiscr_fibShiftSeq, mul_one]
    simp only [fibShiftSeq_apply]
    rw [show 2 * n + 4 + (4 * n + 4) + 1 = 6 * n + 9 by omega]
    exact_mod_cast fib_cubic_lt_fib_six_mul_add_nine n

/-! ### Lucas cubic identity and threshold evaluations -/

private theorem intCast_lucas_eq_two_mul_fib_succ_sub (m : ℕ) :
    (Nat.lucas m : ℤ) = 2 * Nat.fib (m + 1) - Nat.fib m := by
  have h : 2 * (Nat.fib (m + 1) : ℤ) = Nat.fib m + Nat.lucas m := by
    exact_mod_cast Nat.two_mul_fib_succ m
  omega

/-- Shifted Lucas tripling identity: for all `k : ℕ`,
`5 * L_{3k + 3} = L_{k + 1} * (3 * L_k^2 + 3 * L_k * L_{k + 1} + 2 * L_{k + 1}^2)`. -/
theorem five_mul_lucas_three_mul_add_three (k : ℕ) :
    5 * Nat.lucas (3 * k + 3) =
      Nat.lucas (k + 1) *
        (3 * Nat.lucas k ^ 2 + 3 * Nat.lucas k * Nat.lucas (k + 1) +
          2 * Nat.lucas (k + 1) ^ 2) := by
  have hLk : (Nat.lucas k : ℤ) = 2 * Nat.fib (k + 1) - Nat.fib k :=
    intCast_lucas_eq_two_mul_fib_succ_sub k
  have hLk1 : (Nat.lucas (k + 1) : ℤ) = 2 * Nat.fib (k + 2) - Nat.fib (k + 1) :=
    intCast_lucas_eq_two_mul_fib_succ_sub (k + 1)
  have hL3 : (Nat.lucas (3 * k + 3) : ℤ) = 2 * Nat.fib (3 * k + 4) - Nat.fib (3 * k + 3) :=
    intCast_lucas_eq_two_mul_fib_succ_sub (3 * k + 3)
  have hf3 : (Nat.fib (3 * k + 3) : ℤ) =
      (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (k + 1) +
        (Nat.fib (2 * k + 2) : ℤ) * Nat.fib (k + 2) := by
    rw [show 3 * k + 3 = (2 * k + 1) + (k + 1) + 1 by omega]
    exact_mod_cast Nat.fib_add (2 * k + 1) (k + 1)
  have hf4 : (Nat.fib (3 * k + 4) : ℤ) =
      (Nat.fib (2 * k + 2) : ℤ) * Nat.fib (k + 1) +
        (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (k + 2) := by
    rw [show 3 * k + 4 = (2 * k + 2) + (k + 1) + 1 by omega]
    exact_mod_cast Nat.fib_add (2 * k + 2) (k + 1)
  have hf2k1 : (Nat.fib (2 * k + 1) : ℤ) =
      (Nat.fib (k + 1) : ℤ) ^ 2 + (Nat.fib k : ℤ) ^ 2 := by
    exact_mod_cast Nat.fib_two_mul_add_one k
  have hf2k2 : (Nat.fib (2 * k + 2) : ℤ) =
      (Nat.fib (k + 1) : ℤ) * (2 * Nat.fib k + Nat.fib (k + 1)) := by
    exact_mod_cast Nat.fib_two_mul_add_two k
  have hf2k3 : (Nat.fib (2 * k + 3) : ℤ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * k + 1)
  have hfk2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    exact_mod_cast Nat.fib_add_two (n := k)
  have hid : 5 * (Nat.lucas (3 * k + 3) : ℤ) =
      (Nat.lucas (k + 1) : ℤ) *
        (3 * (Nat.lucas k : ℤ) ^ 2 + 3 * Nat.lucas k * Nat.lucas (k + 1) +
          2 * (Nat.lucas (k + 1) : ℤ) ^ 2) := by
    rw [hL3, hLk, hLk1, hf4, hf3, hf2k3, hf2k1, hf2k2, hfk2]
    ring
  exact_mod_cast hid

/-- Even-index Cassini-type determinant identity for Lucas numbers in `ℤ`:
`L_{2n + 4} * L_{2n + 6} - L_{2n + 5}^2 = 5`. -/
theorem lucas_even_mul_add_two_sub_sq (n : ℕ) :
    (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 6) - (Nat.lucas (2 * n + 5) : ℤ) ^ 2 = 5 := by
  have hdet := isFibTypeSeq_lucasShiftSeq.mul_add_three_sub_mul_add_one_add_two (2 * n + 1)
  rw [fibTypeDiscr_lucasShiftSeq, Odd.neg_one_pow ⟨n, rfl⟩,
    show 2 * n + 1 + 3 = 2 * n + 4 by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega,
    show 2 * n + 1 + 2 = 2 * n + 3 by omega] at hdet
  simp only [lucasShiftSeq_apply] at hdet
  have h5 : (Nat.lucas (2 * n + 5) : ℤ) = Nat.lucas (2 * n + 3) + Nat.lucas (2 * n + 4) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 3)
  have h6 : (Nat.lucas (2 * n + 6) : ℤ) = Nat.lucas (2 * n + 4) + Nat.lucas (2 * n + 5) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 4)
  have hsum : ((Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 6) -
        (Nat.lucas (2 * n + 5) : ℤ) ^ 2) +
      ((Nat.lucas (2 * n + 3) : ℤ) * Nat.lucas (2 * n + 6) -
        (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5)) = 0 := by
    rw [h6, h5]
    ring
  linarith

/-- Product identity for three consecutive Lucas numbers starting at an even index:
`L_{2n + 4} * L_{2n + 5} * L_{2n + 6} = L_{6n + 15} + 2 * L_{2n + 5}`. -/
theorem lucas_cubic_eq (n : ℕ) :
    Nat.lucas (2 * n + 4) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) =
      Nat.lucas (6 * n + 15) + 2 * Nat.lucas (2 * n + 5) := by
  have htrip : 5 * (Nat.lucas (6 * n + 15) : ℤ) =
      (Nat.lucas (2 * n + 5) : ℤ) *
        (3 * (Nat.lucas (2 * n + 4) : ℤ) ^ 2 +
          3 * Nat.lucas (2 * n + 4) * Nat.lucas (2 * n + 5) +
          2 * (Nat.lucas (2 * n + 5) : ℤ) ^ 2) := by
    have h := five_mul_lucas_three_mul_add_three (2 * n + 4)
    rw [show 3 * (2 * n + 4) + 3 = 6 * n + 15 by omega,
      show 2 * n + 4 + 1 = 2 * n + 5 by omega] at h
    exact_mod_cast h
  have hcass := lucas_even_mul_add_two_sub_sq n
  have h6 : (Nat.lucas (2 * n + 6) : ℤ) = Nat.lucas (2 * n + 4) + Nat.lucas (2 * n + 5) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 4)
  have hid : 5 * ((Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6)) -
      5 * (Nat.lucas (6 * n + 15) : ℤ) =
      2 * (Nat.lucas (2 * n + 5) : ℤ) *
        ((Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 6) -
          (Nat.lucas (2 * n + 5) : ℤ) ^ 2) := by
    rw [htrip, h6]
    ring
  rw [hcass] at hid
  exact_mod_cast (show (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5) *
      Nat.lucas (2 * n + 6) = Nat.lucas (6 * n + 15) + 2 * Nat.lucas (2 * n + 5) by omega)

/-- Lower Lucas bracketing bound
`5 * L_{6n + 11} ≤ L_{2n + 4} * L_{2n + 5} * L_{2n + 6}`. -/
theorem five_mul_lucas_six_mul_add_eleven_le_cubic (n : ℕ) :
    5 * Nat.lucas (6 * n + 11) ≤
      Nat.lucas (2 * n + 4) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) := by
  have hcub := lucas_cubic_eq n
  have h13 : Nat.lucas (6 * n + 13) = Nat.lucas (6 * n + 11) + Nat.lucas (6 * n + 12) :=
    Nat.lucas_add_two (6 * n + 11)
  have h14 : Nat.lucas (6 * n + 14) = Nat.lucas (6 * n + 12) + Nat.lucas (6 * n + 13) :=
    Nat.lucas_add_two (6 * n + 12)
  have h15 : Nat.lucas (6 * n + 15) = Nat.lucas (6 * n + 13) + Nat.lucas (6 * n + 14) :=
    Nat.lucas_add_two (6 * n + 13)
  have hlt : Nat.lucas (6 * n + 11) < Nat.lucas (6 * n + 12) :=
    Nat.lucas_lt_lucas_succ (by omega)
  omega

/-- Strict upper Lucas bracketing bound
`L_{2n + 4} * L_{2n + 5} * L_{2n + 6} < 5 * L_{6n + 12}`. -/
theorem lucas_cubic_lt_five_mul_lucas_six_mul_add_twelve (n : ℕ) :
    Nat.lucas (2 * n + 4) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) <
      5 * Nat.lucas (6 * n + 12) := by
  have hcub := lucas_cubic_eq n
  have h12 : Nat.lucas (6 * n + 12) = Nat.lucas (6 * n + 10) + Nat.lucas (6 * n + 11) :=
    Nat.lucas_add_two (6 * n + 10)
  have h13 : Nat.lucas (6 * n + 13) = Nat.lucas (6 * n + 11) + Nat.lucas (6 * n + 12) :=
    Nat.lucas_add_two (6 * n + 11)
  have h14 : Nat.lucas (6 * n + 14) = Nat.lucas (6 * n + 12) + Nat.lucas (6 * n + 13) :=
    Nat.lucas_add_two (6 * n + 12)
  have h15 : Nat.lucas (6 * n + 15) = Nat.lucas (6 * n + 13) + Nat.lucas (6 * n + 14) :=
    Nat.lucas_add_two (6 * n + 13)
  have hlt : Nat.lucas (2 * n + 5) < Nat.lucas (6 * n + 10) :=
    Nat.lucas_add_one_strictMono (show 2 * n + 4 < 6 * n + 9 by omega)
  omega

/-- Closed-form evaluation `xiThreshold lucasShiftSeq n = 4 * n + 6` for the shifted Lucas
sequence `n ↦ L_{n + 2}`. -/
@[simp, grind =]
theorem xiThreshold_lucasShiftSeq (n : ℕ) : xiThreshold lucasShiftSeq n = 4 * n + 6 := by
  refine xiThreshold_eq_of_int_bounds isFibTypeSeq_lucasShiftSeq n (4 * n + 6) ?_ ?_
  · rw [fibTypeDiscr_lucasShiftSeq, mul_comm _ (5 : ℤ)]
    simp only [lucasShiftSeq_apply]
    rw [show 2 * n + 3 + (4 * n + 6) + 2 = 6 * n + 11 by omega]
    exact_mod_cast five_mul_lucas_six_mul_add_eleven_le_cubic n
  · rw [fibTypeDiscr_lucasShiftSeq, mul_comm _ (5 : ℤ)]
    simp only [lucasShiftSeq_apply]
    rw [show 2 * n + 4 + (4 * n + 6) + 2 = 6 * n + 12 by omega]
    exact_mod_cast lucas_cubic_lt_five_mul_lucas_six_mul_add_twelve n

/-- Closed-form evaluation `firstRepeatThreshold lucasShiftSeq = 4` for the shifted Lucas sequence
`n ↦ L_{n + 2}`. -/
@[simp, grind =]
theorem firstRepeatThreshold_lucasShiftSeq : firstRepeatThreshold lucasShiftSeq = 4 := by
  have hL2 : Nat.lucas 2 = 3 := Nat.lucas_two
  have hL3 : Nat.lucas 3 = 4 := by norm_num [Nat.lucas_add_two, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by norm_num [Nat.lucas_add_two, hL2, hL3]
  have hL5 : Nat.lucas 5 = 11 := by norm_num [Nat.lucas_add_two, hL3, hL4]
  have hL6 : Nat.lucas 6 = 18 := by norm_num [Nat.lucas_add_two, hL4, hL5]
  have hL7 : Nat.lucas 7 = 29 := by norm_num [Nat.lucas_add_two, hL5, hL6]
  have h01 : lucasShiftSeq 0 < lucasShiftSeq 1 := by
    rw [lucasShiftSeq_apply, lucasShiftSeq_apply, hL2, hL3]
    decide
  rw [firstRepeatThreshold_eq_iff isFibTypeSeq_lucasShiftSeq h01]
  refine ⟨by decide, ?_, ?_⟩
  · simp only [lucasShiftSeq_apply]
    rw [show (2 : ℕ) + 2 = 4 from rfl, show (1 : ℕ) + 2 = 3 from rfl,
      show (4 : ℕ) + 2 = 6 from rfl, hL4, hL3, hL6]
    norm_num
  · simp only [lucasShiftSeq_apply]
    rw [show (1 : ℕ) + 2 = 3 from rfl, show (4 : ℕ) + 1 + 2 = 7 from rfl,
      show (2 : ℕ) + 2 = 4 from rfl, hL3, hL7, hL4]
    norm_num

/-! ### Section 4 proof-step discrepancy witnesses -/

/-- Counterexample at `n = 0` refuting the sign-omitted Fibonacci triple-product expansions
(`5 * F_3 * F_4 * F_5 = 150 ≠ 132`). -/
theorem not_five_mul_fib_cubic_sub_zero :
    5 * (Nat.fib 3 : ℤ) * Nat.fib 4 * Nat.fib 5 ≠
        (Nat.fib 12 : ℤ) - Nat.fib 6 - Nat.fib 4 - Nat.fib 2 ∧
      5 * (Nat.fib 3 : ℤ) * Nat.fib 4 * Nat.fib 5 ≠
        3 * (Nat.fib 9 : ℤ) + 2 * Nat.fib 8 - Nat.fib 7 + Nat.fib 1 := by
  decide

/-- For every `n : ℕ`, the sign-omitted Fibonacci triple-product expansions fail: the true value
`5 * F_{2n+3} * F_{2n+4} * F_{2n+5} = F_{6n+12} + 2 * F_{2n+4}` strictly exceeds
`F_{6n+12} - F_{2n+6} - F_{2n+4} - F_{2n+2} = 3 * F_{6n+9} + 2 * F_{6n+8} - F_{2n+7} + F_{2n+1}`. -/
theorem not_five_mul_fib_cubic_sub (n : ℕ) :
    5 * (Nat.fib (2 * n + 3) : ℤ) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) ≠
        (Nat.fib (6 * n + 12) : ℤ) - Nat.fib (2 * n + 6) - Nat.fib (2 * n + 4) -
          Nat.fib (2 * n + 2) ∧
      5 * (Nat.fib (2 * n + 3) : ℤ) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) ≠
        3 * (Nat.fib (6 * n + 9) : ℤ) + 2 * Nat.fib (6 * n + 8) - Nat.fib (2 * n + 7) +
          Nat.fib (2 * n + 1) := by
  have hcub : 5 * (Nat.fib (2 * n + 3) : ℤ) * Nat.fib (2 * n + 4) * Nat.fib (2 * n + 5) =
      (Nat.fib (6 * n + 12) : ℤ) + 2 * Nat.fib (2 * n + 4) := by
    exact_mod_cast five_mul_fib_cubic n
  have h10 : (Nat.fib (6 * n + 10) : ℤ) = Nat.fib (6 * n + 8) + Nat.fib (6 * n + 9) := by
    exact_mod_cast Nat.fib_add_two (n := 6 * n + 8)
  have h11 : (Nat.fib (6 * n + 11) : ℤ) = Nat.fib (6 * n + 9) + Nat.fib (6 * n + 10) := by
    exact_mod_cast Nat.fib_add_two (n := 6 * n + 9)
  have h12 : (Nat.fib (6 * n + 12) : ℤ) = Nat.fib (6 * n + 10) + Nat.fib (6 * n + 11) := by
    exact_mod_cast Nat.fib_add_two (n := 6 * n + 10)
  have h3 : (Nat.fib (2 * n + 3) : ℤ) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 1)
  have h4 : (Nat.fib (2 * n + 4) : ℤ) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 2)
  have h5 : (Nat.fib (2 * n + 5) : ℤ) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 3)
  have h6 : (Nat.fib (2 * n + 6) : ℤ) = Nat.fib (2 * n + 4) + Nat.fib (2 * n + 5) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 4)
  have h7 : (Nat.fib (2 * n + 7) : ℤ) = Nat.fib (2 * n + 5) + Nat.fib (2 * n + 6) := by
    exact_mod_cast Nat.fib_add_two (n := 2 * n + 5)
  have hpos : (0 : ℤ) < Nat.fib (2 * n + 4) := Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
  omega

/-- Counterexample at `n = 0` refuting the sign-omitted Lucas triple-product expansions
(`L_4 * L_5 * L_6 = 1386 ≠ 1408`). -/
theorem not_lucas_cubic_add_zero :
    (Nat.lucas 4 : ℤ) * Nat.lucas 5 * Nat.lucas 6 ≠
        (Nat.lucas 15 : ℤ) + Nat.lucas 7 + Nat.lucas 5 + Nat.lucas 3 ∧
      (Nat.lucas 4 : ℤ) * Nat.lucas 5 * Nat.lucas 6 ≠
        3 * (Nat.lucas 12 : ℤ) + 2 * Nat.lucas 11 + Nat.lucas 8 - Nat.lucas 2 := by
  have hL2 : Nat.lucas 2 = 3 := Nat.lucas_two
  have hL3 : Nat.lucas 3 = 4 := by norm_num [Nat.lucas_add_two, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by norm_num [Nat.lucas_add_two, hL2, hL3]
  have hL5 : Nat.lucas 5 = 11 := by norm_num [Nat.lucas_add_two, hL3, hL4]
  have hL6 : Nat.lucas 6 = 18 := by norm_num [Nat.lucas_add_two, hL4, hL5]
  have hL7 : Nat.lucas 7 = 29 := by norm_num [Nat.lucas_add_two, hL5, hL6]
  have hL8 : Nat.lucas 8 = 47 := by norm_num [Nat.lucas_add_two, hL6, hL7]
  have hL9 : Nat.lucas 9 = 76 := by norm_num [Nat.lucas_add_two, hL7, hL8]
  have hL10 : Nat.lucas 10 = 123 := by norm_num [Nat.lucas_add_two, hL8, hL9]
  have hL11 : Nat.lucas 11 = 199 := by norm_num [Nat.lucas_add_two, hL9, hL10]
  have hL12 : Nat.lucas 12 = 322 := by norm_num [Nat.lucas_add_two, hL10, hL11]
  have hL13 : Nat.lucas 13 = 521 := by norm_num [Nat.lucas_add_two, hL11, hL12]
  have hL14 : Nat.lucas 14 = 843 := by norm_num [Nat.lucas_add_two, hL12, hL13]
  have hL15 : Nat.lucas 15 = 1364 := by norm_num [Nat.lucas_add_two, hL13, hL14]
  norm_num [hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL11, hL12, hL15]

/-- For every `n : ℕ`, the sign-omitted Lucas triple-product expansions fail: the true value
`L_{2n+4} * L_{2n+5} * L_{2n+6} = L_{6n+15} + 2 * L_{2n+5}` is strictly smaller than
`L_{6n+15} + L_{2n+7} + L_{2n+5} + L_{2n+3} =
3 * L_{6n+12} + 2 * L_{6n+11} + L_{2n+8} - L_{2n+2}`. -/
theorem not_lucas_cubic_add (n : ℕ) :
    (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) ≠
        (Nat.lucas (6 * n + 15) : ℤ) + Nat.lucas (2 * n + 7) + Nat.lucas (2 * n + 5) +
          Nat.lucas (2 * n + 3) ∧
      (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) ≠
        3 * (Nat.lucas (6 * n + 12) : ℤ) + 2 * Nat.lucas (6 * n + 11) + Nat.lucas (2 * n + 8) -
          Nat.lucas (2 * n + 2) := by
  have hcub : (Nat.lucas (2 * n + 4) : ℤ) * Nat.lucas (2 * n + 5) * Nat.lucas (2 * n + 6) =
      (Nat.lucas (6 * n + 15) : ℤ) + 2 * Nat.lucas (2 * n + 5) := by
    exact_mod_cast lucas_cubic_eq n
  have h13 : (Nat.lucas (6 * n + 13) : ℤ) = Nat.lucas (6 * n + 11) + Nat.lucas (6 * n + 12) := by
    exact_mod_cast Nat.lucas_add_two (6 * n + 11)
  have h14 : (Nat.lucas (6 * n + 14) : ℤ) = Nat.lucas (6 * n + 12) + Nat.lucas (6 * n + 13) := by
    exact_mod_cast Nat.lucas_add_two (6 * n + 12)
  have h15 : (Nat.lucas (6 * n + 15) : ℤ) = Nat.lucas (6 * n + 13) + Nat.lucas (6 * n + 14) := by
    exact_mod_cast Nat.lucas_add_two (6 * n + 13)
  have h4 : (Nat.lucas (2 * n + 4) : ℤ) = Nat.lucas (2 * n + 2) + Nat.lucas (2 * n + 3) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 2)
  have h5 : (Nat.lucas (2 * n + 5) : ℤ) = Nat.lucas (2 * n + 3) + Nat.lucas (2 * n + 4) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 3)
  have h6 : (Nat.lucas (2 * n + 6) : ℤ) = Nat.lucas (2 * n + 4) + Nat.lucas (2 * n + 5) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 4)
  have h7 : (Nat.lucas (2 * n + 7) : ℤ) = Nat.lucas (2 * n + 5) + Nat.lucas (2 * n + 6) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 5)
  have h8 : (Nat.lucas (2 * n + 8) : ℤ) = Nat.lucas (2 * n + 6) + Nat.lucas (2 * n + 7) := by
    exact_mod_cast Nat.lucas_add_two (2 * n + 6)
  have hpos : (0 : ℤ) < Nat.lucas (2 * n + 2) := Int.natCast_pos.mpr (Nat.lucas_pos _)
  omega

/-- Counterexample at `n = 0, k = 0` refuting the off-by-one Lucas shift formula
`L_{2n+4} * F_k + L_{2n+5} * F_{k+1} = L_{2n+4+k}` (`L_4 * F_0 + L_5 * F_1 = 11 ≠ 7 = L_4`). -/
theorem not_lucas_add_fib_eq_lucas_zero :
    Nat.lucas 4 * Nat.fib 0 + Nat.lucas 5 * Nat.fib 1 ≠ Nat.lucas 4 := by
  have hL2 : Nat.lucas 2 = 3 := Nat.lucas_two
  have hL3 : Nat.lucas 3 = 4 := by norm_num [Nat.lucas_add_two, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by norm_num [Nat.lucas_add_two, hL2, hL3]
  have hL5 : Nat.lucas 5 = 11 := by norm_num [Nat.lucas_add_two, hL3, hL4]
  norm_num [hL4, hL5]

/-- Exact shifted Lucas identity corresponding to `IsFibTypeSeq.two_mul_add_three_add_eq`:
for all `n k : ℕ`, `L_{2n + 4} * F_k + L_{2n + 5} * F_{k + 1} = L_{2n + 5 + k}`. -/
theorem lucas_two_mul_add_four_mul_fib_add_eq (n k : ℕ) :
    Nat.lucas (2 * n + 4) * Nat.fib k + Nat.lucas (2 * n + 5) * Nat.fib (k + 1) =
      Nat.lucas (2 * n + 5 + k) := by
  have h := isFibTypeSeq_lucasShiftSeq.two_mul_add_three_add_eq n k
  simp only [lucasShiftSeq_apply] at h
  rw [show 2 * n + 3 + k + 2 = 2 * n + 5 + k by omega,
    show 2 * n + 2 + 2 = 2 * n + 4 by omega,
    show 2 * n + 3 + 2 = 2 * n + 5 by omega] at h
  exact_mod_cast h.symm

end Papers.arxiv_2501_14580
