module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovan Mikić, "On a New Congruence in the
   Catalan Triangle", arXiv:2503.05013, https://arxiv.org/abs/2503.05013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05013.Auxiliary
public import Papers.arxiv_2503_05013.MSums

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Main Alternating Catalan Triangle Formula and Divisibility by $C_n^{(3)}$

This module formalizes the $M$-sum evaluation for the alternating Catalan triangle convolution,
the closed-form identity for $S(2n, 1)$, and divisibility of $S(2n, m)$ by the order-$3$
Fuss–Catalan number $C_n^{(3)}$ from Jovan Mikić's *"On a New Congruence in the Catalan
Triangle"* (`arXiv:2503.05013`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05013.lemma1_mSum_eq_tCoeff`,
  `Papers.arxiv_2503_05013.lemma1_mSum_eq_rat`: closed-form evaluation of
  `mSum catalanKernel (2 * n) j 0 0` in terms of $C_n^{(3)}$ and $T(n, j)$ over $\mathbb{Z}$
  and $\mathbb{Q}$ for $j \le n$.
- `Papers.arxiv_2503_05013.theorem1_int`, `Papers.arxiv_2503_05013.theorem1_rat`:
  the alternating Catalan triangle convolution formula
  $S(2n, 1) = (-1)^n C_n^{(3)} C_n (2n^2 + n + 1)$ over $\mathbb{Z}$ and $\mathbb{Q}$.
- `Papers.arxiv_2503_05013.raneyCatalan_three_dvd_mSum`,
  `Papers.arxiv_2503_05013.theorem2_dvd`: divisibility of `mSum catalanKernel (2 * n) j t 0`
  and `catalanAltSum n m` by $C_n^{(3)}$ for all $n \ge 0$ and $m \ge 1$.
- `Papers.arxiv_2503_05013.catalanAltSum_zero_one`,
  `Papers.arxiv_2503_05013.catalanAltSum_one_one`,
  `Papers.arxiv_2503_05013.catalanAltSum_two_one`,
  `Papers.arxiv_2503_05013.catalanAltSum_two_two`: concrete evaluation witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.05013`):
  - Section `\label{s:4}` (`\label{l:1}`, Eq. (10)): `lemma1_mSum_eq_tCoeff`,
    `lemma1_mSum_eq_rat`.
  - Section `\label{s:5.1}` (`\label{t:1}`, Eq. (4)): `theorem1_int`, `theorem1_rat`.
  - Section `\label{s:5.3}`: `raneyCatalan_three_dvd_mSum`, `theorem2_dvd`.
  - Concrete evaluation witnesses: `catalanAltSum_zero_one`, `catalanAltSum_one_one`,
    `catalanAltSum_two_one`, `catalanAltSum_two_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05013

open PaperLib

/-! ### Section 4 Bridge Identity and Closed-Form $M$-Sum Evaluation -/

private lemma two_mul_add_one_sq_mul_catalanKernel (n : ℕ) {k : ℕ} (hk : k ≤ 2 * n) :
    (2 * (n : ℤ) + 1) ^ 2 * catalanKernel (2 * n) k 0 =
      binomProdWeight (qKernel (2 * n)) 1 (2 * n) k ((2 * n : ℕ) : ℤ) := by
  have hk' : 2 * n - k ≤ 2 * n := Nat.sub_le (2 * n) k
  have h1 : (2 * n + 1) * Nat.catalanTriangle (2 * n) k =
      (2 * n - k + 1) * (2 * n + k).choose (2 * n) := Nat.succ_mul_catalanTriangle hk
  have h2 : (2 * n + 1) * Nat.catalanTriangle (2 * n) (2 * n - k) =
      (k + 1) * (2 * n + (2 * n - k)).choose (2 * n) := by
    have h := Nat.succ_mul_catalanTriangle hk'
    rwa [show 2 * n - (2 * n - k) + 1 = k + 1 by omega] at h
  have h1z : (2 * (n : ℤ) + 1) * (Nat.catalanTriangle (2 * n) k : ℤ) =
      ((2 * n - k + 1 : ℕ) : ℤ) * ((2 * n + k).choose (2 * n) : ℤ) := by
    exact_mod_cast h1
  have h2z : (2 * (n : ℤ) + 1) * (Nat.catalanTriangle (2 * n) (2 * n - k) : ℤ) =
      ((k + 1 : ℕ) : ℤ) * ((2 * n + (2 * n - k)).choose (2 * n) : ℤ) := by
    exact_mod_cast h2
  have hc1 : ((1 + k).choose 1 : ℤ) = ((k + 1 : ℕ) : ℤ) := by
    rw [add_comm 1 k, Nat.choose_one_right]
  have hc2 : ((1 + (2 * n - k)).choose 1 : ℤ) = ((2 * n - k + 1 : ℕ) : ℤ) := by
    rw [add_comm 1 (2 * n - k), Nat.choose_one_right]
  rw [catalanKernel_def, binomProdWeight_def, qKernel_def, hc1, hc2]
  calc
    (2 * (n : ℤ) + 1) ^ 2 *
        ((-1 : ℤ) ^ k * (Nat.catalanTriangle (2 * n) k : ℤ) *
          (Nat.catalanTriangle (2 * n) (2 * n - k) : ℤ))
      = (-1 : ℤ) ^ k * ((2 * (n : ℤ) + 1) * (Nat.catalanTriangle (2 * n) k : ℤ)) *
          ((2 * (n : ℤ) + 1) * (Nat.catalanTriangle (2 * n) (2 * n - k) : ℤ)) := by ring
    _ = (-1 : ℤ) ^ k * (((2 * n - k + 1 : ℕ) : ℤ) * ((2 * n + k).choose (2 * n) : ℤ)) *
          (((k + 1 : ℕ) : ℤ) * ((2 * n + (2 * n - k)).choose (2 * n) : ℤ)) := by
          rw [h1z, h2z]
    _ = ((k + 1 : ℕ) : ℤ) * ((2 * n - k + 1 : ℕ) : ℤ) *
          ((-1 : ℤ) ^ k * ((2 * n + k).choose (2 * n) : ℤ) *
            ((2 * n + (2 * n - k)).choose (2 * n) : ℤ)) := by ring

private lemma two_mul_add_one_sq_mul_mSum_catalanKernel (n j : ℕ) :
    (2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) j 0 0 =
      mSum (binomProdWeight (qKernel (2 * n)) 1) (2 * n) j 0 ((2 * n : ℕ) : ℤ) := by
  by_cases hj : j ≤ n
  · rw [mSum_def, mSum_def, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    have hkv : j + v ≤ 2 * n := by omega
    have hbridge := two_mul_add_one_sq_mul_catalanKernel n hkv
    calc
      (2 * (n : ℤ) + 1) ^ 2 *
          (((2 * n - 2 * j).choose v : ℤ) * ((2 * n).choose (j + v) : ℤ) ^ 0 *
            catalanKernel (2 * n) (j + v) 0)
        = ((2 * n - 2 * j).choose v : ℤ) * ((2 * n).choose (j + v) : ℤ) ^ 0 *
            ((2 * (n : ℤ) + 1) ^ 2 * catalanKernel (2 * n) (j + v) 0) := by ring
      _ = ((2 * n - 2 * j).choose v : ℤ) * ((2 * n).choose (j + v) : ℤ) ^ 0 *
            binomProdWeight (qKernel (2 * n)) 1 (2 * n) (j + v) ((2 * n : ℕ) : ℤ) := by
            rw [hbridge]
  · have hlt : 2 * n < 2 * j := by omega
    rw [mSum_eq_zero_of_lt hlt, mSum_eq_zero_of_lt hlt, mul_zero]

private lemma mul_tCoeffNat_eq_choose_mul (n j : ℕ) (hj : j ≤ n) :
    (n + j + 1) * ((2 * n + 1) * tCoeffNat n j) =
      (2 * n + 1) * ((2 * n + j).choose j * (2 * n).choose (n - j)) := by
  have hnat : (2 * n + 1) * tCoeffNat n j =
      (2 * n + j).choose j * (2 * n + 1).choose (n + j + 1) := by
    rw [tCoeffNat_def]
    exact Nat.mul_div_cancel' (two_mul_add_one_dvd_tCoeff_num n j hj)
  have hc : (2 * n + 1).choose (n + j + 1) * (n + j + 1) =
      (2 * n + 1) * (2 * n).choose (n + j) :=
    (Nat.add_one_mul_choose_eq (2 * n) (n + j)).symm
  have hsym : (2 * n).choose (n + j) = (2 * n).choose (n - j) :=
    Nat.choose_symm_of_eq_add (by omega)
  calc
    (n + j + 1) * ((2 * n + 1) * tCoeffNat n j)
      = (2 * n + j).choose j * ((2 * n + 1).choose (n + j + 1) * (n + j + 1)) := by
          rw [hnat]
          ring
    _ = (2 * n + j).choose j * ((2 * n + 1) * (2 * n).choose (n + j)) := by rw [hc]
    _ = (2 * n + 1) * ((2 * n + j).choose j * (2 * n).choose (n - j)) := by
          rw [hsym]
          ring

private lemma lemma1_mSum_eq_tCoeff_diag (n : ℕ) :
    mSum catalanKernel (2 * n) n 0 0 =
      (-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n n : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (n : ℤ) * ((n : ℤ) - 1)) := by
  have hbridge := two_mul_add_one_sq_mul_mSum_catalanKernel n n
  rw [mSum_binomProdWeight, Finset.sum_range_succ, Finset.sum_range_one] at hbridge
  simp only [add_zero, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, one_mul, mul_one] at hbridge
  have hzero : mSum (qKernel (2 * n)) (2 * n) (n + 1) 0 ((2 * n : ℕ) : ℤ) = 0 :=
    mSum_eq_zero_of_lt (by omega : 2 * n < 2 * (n + 1))
  have hq : mSum (qKernel (2 * n)) (2 * n) n 0 ((2 * n : ℕ) : ℤ) =
      (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) := by
    rw [mSum_qSum_zero le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h3n : 2 * n + n = 3 * n := by omega
    have hsym : (3 * n).choose (2 * n) = (3 * n).choose n :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [h3n, hsym]
  have h1n : ((1 + n : ℕ) : ℤ) = (n : ℤ) + 1 := by
    push_cast
    ring
  have h2n1 : ((2 * n - n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
    rw [show 2 * n - n + 1 = n + 1 by omega]
    push_cast
    ring
  rw [hzero, mul_zero, zero_add, hq, h1n, h2n1] at hbridge
  have hlhs : (2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) n 0 0 =
      (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) * ((n : ℤ) + 1) ^ 2 := by
    calc
      (2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) n 0 0
        = ((n : ℤ) + 1) * (((n : ℤ) + 1) *
            ((-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ))) := hbridge
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) *
            ((n : ℤ) + 1) ^ 2 := by ring
  have hfc : (2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ) = ((3 * n).choose n : ℤ) := by
    exact_mod_cast Nat.two_mul_add_one_mul_raneyCatalan_three n
  have ht_nat : (2 * n + 1) * tCoeffNat n n = (3 * n).choose n := by
    rw [tCoeffNat_def, Nat.mul_div_cancel' (two_mul_add_one_dvd_tCoeff_num n n le_rfl),
      show 2 * n + n = 3 * n by omega, show n + n + 1 = 2 * n + 1 by omega, Nat.choose_self,
      mul_one]
  have ht : (2 * (n : ℤ) + 1) * (tCoeffNat n n : ℤ) = ((3 * n).choose n : ℤ) := by
    exact_mod_cast ht_nat
  have hrhs : (2 * (n : ℤ) + 1) ^ 2 *
      ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n n : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (n : ℤ) * ((n : ℤ) - 1))) =
      (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) * ((n : ℤ) + 1) ^ 2 := by
    calc
      (2 * (n : ℤ) + 1) ^ 2 *
          ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n n : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (n : ℤ) * ((n : ℤ) - 1)))
        = (-1 : ℤ) ^ n * ((2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ)) *
            ((2 * (n : ℤ) + 1) * (tCoeffNat n n : ℤ)) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (n : ℤ) * ((n : ℤ) - 1)) := by ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (n : ℤ) * ((n : ℤ) - 1)) := by rw [hfc, ht]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((3 * n).choose n : ℤ) *
            ((n : ℤ) + 1) ^ 2 := by ring
  have hne : (2 * (n : ℤ) + 1) ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hne (hlhs.trans hrhs.symm)

private lemma lemma1_mSum_eq_tCoeff_lt {n j : ℕ} (hj : j < n) :
    mSum catalanKernel (2 * n) j 0 0 =
      (-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n j : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)) := by
  have hjle : j ≤ n := Nat.le_of_lt hj
  have hj1 : j + 1 ≤ n := hj
  have hbridge := two_mul_add_one_sq_mul_mSum_catalanKernel n j
  rw [mSum_binomProdWeight, Finset.sum_range_succ, Finset.sum_range_one] at hbridge
  simp only [add_zero, Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, one_mul, mul_one] at hbridge
  rw [mSum_qSum_zero hj1, mSum_qSum_zero hjle] at hbridge
  have hsym3n : (2 * n + n).choose (2 * n) = (3 * n).choose n := by
    rw [show 2 * n + n = 3 * n by omega, Nat.choose_symm_of_eq_add (by omega : 3 * n = n + 2 * n)]
  have hb1 : (j + 1) * (2 * n + (j + 1)).choose (j + 1) =
      (2 * n + j + 1) * (2 * n + j).choose j := by
    have h := Nat.add_one_mul_choose_eq (2 * n + j) j
    rw [show 2 * n + (j + 1) = 2 * n + j + 1 by omega, mul_comm (j + 1)]
    exact h.symm
  have hb2 : (n + j + 1) * (2 * n).choose (n - (j + 1)) =
      (n - j) * (2 * n).choose (n - j) := by
    have h := Nat.choose_succ_right_eq (2 * n) (n - j - 1)
    have hsub1 : n - j - 1 + 1 = n - j := by omega
    have hsub2 : 2 * n - (n - j - 1) = n + j + 1 := by omega
    have hsub3 : n - (j + 1) = n - j - 1 := by omega
    rw [hsub1, hsub2] at h
    rw [hsub3, mul_comm (n + j + 1), ← h, mul_comm]
  have hb1z : ((1 + j : ℕ) : ℤ) * ((2 * n + (j + 1)).choose (j + 1) : ℤ) =
      (2 * (n : ℤ) + (j : ℤ) + 1) * ((2 * n + j).choose j : ℤ) := by
    rw [add_comm 1 j]
    exact_mod_cast hb1
  have hb2z : ((n + j + 1 : ℕ) : ℤ) * ((2 * n).choose (n - (j + 1)) : ℤ) =
      ((n : ℤ) - (j : ℤ)) * ((2 * n).choose (n - j) : ℤ) := by
    have h : (((n + j + 1) * (2 * n).choose (n - (j + 1)) : ℕ) : ℤ) =
        (((n - j) * (2 * n).choose (n - j) : ℕ) : ℤ) := congrArg Nat.cast hb2
    push_cast [hjle] at h
    exact h
  have h1j : ((1 + j : ℕ) : ℤ) = (j : ℤ) + 1 := by
    push_cast
    ring
  have h2nj : ((2 * n - j : ℕ) : ℤ) = 2 * (n : ℤ) - (j : ℤ) := by
    rw [Nat.cast_sub (by omega : j ≤ 2 * n)]
    push_cast
    ring
  have h2nj1 : ((2 * n - j + 1 : ℕ) : ℤ) = 2 * (n : ℤ) - (j : ℤ) + 1 := by
    rw [Nat.cast_add, h2nj, Nat.cast_one]
  have hnj1 : ((n + j + 1 : ℕ) : ℤ) = (n : ℤ) + (j : ℤ) + 1 := by
    push_cast
    ring
  have hstep : ((n + j + 1 : ℕ) : ℤ) * ((2 * (n : ℤ) + 1) ^ 2 *
      mSum catalanKernel (2 * n) j 0 0) =
      (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n + j).choose j : ℤ) *
        ((2 * n).choose (n - j) : ℤ) *
        ((2 * (n : ℤ) - (j : ℤ)) * (2 * (n : ℤ) + (j : ℤ) + 1) * ((n : ℤ) - (j : ℤ)) +
          ((j : ℤ) + 1) * (2 * (n : ℤ) - (j : ℤ) + 1) * ((n : ℤ) + (j : ℤ) + 1)) := by
    rw [hbridge, hsym3n]
    calc
      ((n + j + 1 : ℕ) : ℤ) *
          (((1 + j : ℕ) : ℤ) *
            (((2 * n - j : ℕ) : ℤ) *
              ((-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n + (j + 1)).choose (j + 1) : ℤ) *
                ((2 * n).choose (n - (j + 1)) : ℤ)) +
              ((2 * n - j + 1 : ℕ) : ℤ) *
                ((-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n + j).choose j : ℤ) *
                  ((2 * n).choose (n - j) : ℤ))))
        = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) *
            (((2 * n - j : ℕ) : ℤ) *
              (((1 + j : ℕ) : ℤ) * ((2 * n + (j + 1)).choose (j + 1) : ℤ)) *
              (((n + j + 1 : ℕ) : ℤ) * ((2 * n).choose (n - (j + 1)) : ℤ)) +
            ((1 + j : ℕ) : ℤ) * ((2 * n - j + 1 : ℕ) : ℤ) * ((n + j + 1 : ℕ) : ℤ) *
              ((2 * n + j).choose j : ℤ) * ((2 * n).choose (n - j) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) *
            (((2 * (n : ℤ) - (j : ℤ)) *
              ((2 * (n : ℤ) + (j : ℤ) + 1) * ((2 * n + j).choose j : ℤ)) *
              (((n : ℤ) - (j : ℤ)) * ((2 * n).choose (n - j) : ℤ))) +
            ((j : ℤ) + 1) * (2 * (n : ℤ) - (j : ℤ) + 1) * ((n : ℤ) + (j : ℤ) + 1) *
              ((2 * n + j).choose j : ℤ) * ((2 * n).choose (n - j) : ℤ)) := by
            rw [hb1z, hb2z, h1j, h2nj, h2nj1, hnj1]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n + j).choose j : ℤ) *
            ((2 * n).choose (n - j) : ℤ) *
            ((2 * (n : ℤ) - (j : ℤ)) * (2 * (n : ℤ) + (j : ℤ) + 1) * ((n : ℤ) - (j : ℤ)) +
              ((j : ℤ) + 1) * (2 * (n : ℤ) - (j : ℤ) + 1) * ((n : ℤ) + (j : ℤ) + 1)) := by ring
  have hfc : (2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ) = ((3 * n).choose n : ℤ) := by
    exact_mod_cast Nat.two_mul_add_one_mul_raneyCatalan_three n
  have htz : ((n + j + 1 : ℕ) : ℤ) * ((2 * (n : ℤ) + 1) * (tCoeffNat n j : ℤ)) =
      (2 * (n : ℤ) + 1) * (((2 * n + j).choose j : ℤ) * ((2 * n).choose (n - j) : ℤ)) := by
    exact_mod_cast mul_tCoeffNat_eq_choose_mul n j hjle
  have hpoly :
      (2 * (n : ℤ) - (j : ℤ)) * (2 * (n : ℤ) + (j : ℤ) + 1) * ((n : ℤ) - (j : ℤ)) +
        ((j : ℤ) + 1) * (2 * (n : ℤ) - (j : ℤ) + 1) * ((n : ℤ) + (j : ℤ) + 1) =
      (2 * (n : ℤ) + 1) * (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)) := by ring
  have hcommon :
      ((n + j + 1 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) j 0 0 =
        ((n + j + 1 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) ^ 2 *
          ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n j : ℤ) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1))) := by
    calc
      ((n + j + 1 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) j 0 0
        = ((n + j + 1 : ℕ) : ℤ) * ((2 * (n : ℤ) + 1) ^ 2 * mSum catalanKernel (2 * n) j 0 0) := by
            ring
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) * ((2 * n + j).choose j : ℤ) *
            ((2 * n).choose (n - j) : ℤ) *
            ((2 * (n : ℤ) + 1) * (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1))) := by
            rw [hstep, hpoly]
      _ = (-1 : ℤ) ^ n * ((3 * n).choose n : ℤ) *
            ((2 * (n : ℤ) + 1) * (((2 * n + j).choose j : ℤ) * ((2 * n).choose (n - j) : ℤ))) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)) := by ring
      _ = (-1 : ℤ) ^ n * ((2 * (n : ℤ) + 1) * (Nat.raneyCatalan 3 n : ℤ)) *
            (((n + j + 1 : ℕ) : ℤ) * ((2 * (n : ℤ) + 1) * (tCoeffNat n j : ℤ))) *
            (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)) := by rw [← hfc, ← htz]
      _ = ((n + j + 1 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) ^ 2 *
            ((-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n j : ℤ) *
              (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1))) := by ring
  have hne : ((n + j + 1 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hne hcommon

/-- Closed-form integer formula for `mSum catalanKernel (2 * n) j 0 0` when $j \le n$:
$M_S(2n, j, 0) = (-1)^n C_n^{(3)} T(n, j) (2n^2 + n + 1 - j(n - 1))$. -/
theorem lemma1_mSum_eq_tCoeff {n j : ℕ} (hj : j ≤ n) :
    mSum catalanKernel (2 * n) j 0 0 =
      (-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (tCoeffNat n j : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact lemma1_mSum_eq_tCoeff_diag j
  · exact lemma1_mSum_eq_tCoeff_lt hlt

/-- Closed-form rational formula for `mSum catalanKernel (2 * n) j 0 0` when $j \le n$. -/
theorem lemma1_mSum_eq_rat {n j : ℕ} (hj : j ≤ n) :
    (mSum catalanKernel (2 * n) j 0 0 : ℚ) =
      (-1 : ℚ) ^ n * (Nat.raneyCatalan 3 n : ℚ) *
        (((2 * n + j).choose j : ℚ) * ((2 * n + 1).choose (n + j + 1) : ℚ) / (2 * n + 1 : ℚ)) *
        (2 * (n : ℚ) ^ 2 + (n : ℚ) + 1 - (j : ℚ) * ((n : ℚ) - 1)) := by
  have h := congrArg (Int.cast (R := ℚ)) (lemma1_mSum_eq_tCoeff hj)
  push_cast at h
  rwa [cast_tCoeffNat_eq_tCoeff hj, tCoeff_def] at h

/-! ### Alternating Convolution Formula at $m = 1$ and Divisibility by $C_n^{(3)}$ -/

/-- Exact integer formula for the alternating Catalan triangle convolution at $m = 1$:
$S(2n, 1) = (-1)^n C_n^{(3)} C_n (2n^2 + n + 1)$. -/
theorem theorem1_int (n : ℕ) :
    catalanAltSum n 1 =
      (-1 : ℤ) ^ n * (Nat.raneyCatalan 3 n : ℤ) * (catalan n : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1) := by
  rw [catalanAltSum_eq_mSum_zero n le_rfl, Nat.sub_self, lemma1_mSum_eq_tCoeff (Nat.zero_le n),
    tCoeffNat_zero_right]
  simp

/-- Rational form of the alternating Catalan triangle convolution formula at $m = 1$:
$S(2n, 1) = (-1)^n C_n^{(3)} C_n (2n^2 + n + 1)$. -/
theorem theorem1_rat (n : ℕ) :
    (catalanAltSum n 1 : ℚ) =
      (-1 : ℚ) ^ n * (Nat.raneyCatalan 3 n : ℚ) * (catalan n : ℚ) *
        (2 * (n : ℚ) ^ 2 + (n : ℚ) + 1) := by
  have h := congrArg (Int.cast (R := ℚ)) (theorem1_int n)
  push_cast at h
  exact h

/-- Divisibility of `mSum catalanKernel (2 * n) j t 0` by the order-$3$ Fuss–Catalan number
$C_n^{(3)}$ for all $n, j, t \in \mathbb{N}$. -/
theorem raneyCatalan_three_dvd_mSum (n j t : ℕ) :
    (Nat.raneyCatalan 3 n : ℤ) ∣ mSum catalanKernel (2 * n) j t 0 := by
  induction t generalizing j with
  | zero =>
    by_cases hj : j ≤ n
    · rw [lemma1_mSum_eq_tCoeff hj]
      refine ⟨(-1 : ℤ) ^ n * (tCoeffNat n j : ℤ) *
        (2 * (n : ℤ) ^ 2 + (n : ℤ) + 1 - (j : ℤ) * ((n : ℤ) - 1)), by ring⟩
    · rw [mSum_eq_zero_of_lt (by omega : 2 * n < 2 * j)]
      exact dvd_zero _
  | succ t ih =>
    rw [mSum_succ]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ ↦ ?_) _
    exact dvd_mul_of_dvd_right (ih (j + u)) _

/-- Divisibility of `catalanAltSum n m` by the order-$3$ Fuss–Catalan number $C_n^{(3)}$ for
all $n \in \mathbb{N}$ and $m \ge 1$. -/
theorem theorem2_dvd (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.raneyCatalan 3 n : ℤ) ∣ catalanAltSum n m := by
  rw [catalanAltSum_eq_mSum_zero n hm]
  exact raneyCatalan_three_dvd_mSum n 0 (m - 1)

/-! ### Concrete Evaluation Witnesses -/

/-- Concrete evaluation witness: $S(0, 1) = 1$. -/
theorem catalanAltSum_zero_one : catalanAltSum 0 1 = 1 := by
  rw [theorem1_int, Nat.raneyCatalan_three_eq_choose_div]
  simp

/-- Concrete evaluation witness: $S(2, 1) = -4$. -/
theorem catalanAltSum_one_one : catalanAltSum 1 1 = -4 := by
  rw [theorem1_int, Nat.raneyCatalan_three_eq_choose_div]
  have h1 : (3 * 1).choose 1 / (2 * 1 + 1) = 1 := by decide
  have hc : catalan 1 = 1 := by simp
  rw [h1, hc]
  norm_num

/-- Concrete evaluation witness: $S(4, 1) = 66$. -/
theorem catalanAltSum_two_one : catalanAltSum 2 1 = 66 := by
  rw [theorem1_int, Nat.raneyCatalan_three_eq_choose_div]
  have h1 : (3 * 2).choose 2 / (2 * 2 + 1) = 3 := by decide
  have hc : catalan 2 = 2 := by
    have h := succ_mul_catalan_eq_centralBinom 2
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have hch : (2 * 2).choose 2 = 6 := by decide
    omega
  rw [h1, hc]
  norm_num

/-- Concrete evaluation witness: $S(4, 2) = 1152$. -/
theorem catalanAltSum_two_two : catalanAltSum 2 2 = 1152 := by
  rw [catalanAltSum_eq_sum]
  simp only [Nat.catalanTriangle_def]
  decide

end Papers.arxiv_2503_05013
