module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Three
   combinatorial sums involving central binomial coefficients", arXiv:2505.09636,
   https://arxiv.org/abs/2505.09636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09636.Preliminaries

import Mathlib.Data.Nat.Choose.Sum

/-!
# Harmonic and Odd-Harmonic Central Binomial Sums

This module formalizes the recursive evaluations and low-order closed forms for the weighted
central binomial harmonic sums $S_r^O(n)$, $S_r^H(n)$, and $S_r^{2H}(n)$ from Sections 2 and 3
of *Three combinatorial sums involving central binomial coefficients* (`arXiv:2505.09636`).

## Main declarations

* `Papers.arxiv_2505_09636.sumSO_rec`, `Papers.arxiv_2505_09636.sumSO_one`,
  `Papers.arxiv_2505_09636.sumSO_two`, `Papers.arxiv_2505_09636.sumSO_three`,
  `Papers.arxiv_2505_09636.sumSO_one_mod`, `Papers.arxiv_2505_09636.sumSO_two_mod`,
  `Papers.arxiv_2505_09636.sumSO_three_mod`: recursion and $r = 1, 2, 3$ closed forms for
  $S_r^O(n)$ (complementing `sumSO_zero` from `Preliminaries`).
* `Papers.arxiv_2505_09636.sumSO_two_paper_erratum_counterexample`: counterexample at $n = 2$
  to the printed sign in the linear factor of the $r = 2$ odd-harmonic formula.
* `Papers.arxiv_2505_09636.sumSH_zero`, `Papers.arxiv_2505_09636.sumSH_rec`,
  `Papers.arxiv_2505_09636.sumSH_one`, `Papers.arxiv_2505_09636.sumSH_two`,
  `Papers.arxiv_2505_09636.sumSH_three`: base case, recursion, and $r = 1, 2, 3$ closed forms
  for $S_r^H(n)$.
* `Papers.arxiv_2505_09636.sumS2H_zero`, `Papers.arxiv_2505_09636.sumS2H_rec`,
  `Papers.arxiv_2505_09636.sumS2H_one`: base case, recursion, and $r = 1$ closed form for
  $S_r^{2H}(n)$.

## Source correspondence

* `main.tex`, Section 2:
  Theorem 1 (`sumSO_rec`, with `sumSO_zero` in `Preliminaries`), Corollary 2 (`sumSO_one`,
  repaired `sumSO_two`, `sumSO_three`), Remark 1 (`sumSO_one_mod`, `sumSO_two_mod`,
  `sumSO_three_mod`), Theorem 3 (`sumSH_zero`, `sumSH_rec`), Corollary 4 (`sumSH_one`,
  `sumSH_two`, `sumSH_three`).
* `main.tex`, Section 3:
  Theorem 5 (`sumS2H_zero`, `sumS2H_rec`, `sumS2H_one`).

## Formalization Notes

* In `main.tex`, Section 2, Corollary 2 (`\eqref{cb_ohn_sum2}`),
  the linear factor `(9n - 7)` is a sign typo for `(9n + 7)`. At `n = 2`, the true sum is
  `S_2^O(2) = 5 / 2` while the printed right-hand side evaluates to `389 / 150`
  (`sumSO_two_paper_erratum_counterexample`); Remark 1 (`\eqref{cb_ohn_sum2_mod}`) uses the
  correct sign, and `sumSO_two` proves the repaired formula for all `n : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09636

open Finset

/-! ### Summation-by-Parts Helpers -/

private lemma diff_mul_sub_one_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ((k : ℚ) + 1) * (k : ℚ) ^ r - (k : ℚ) * ((k : ℚ) - 1) ^ r =
      ((r : ℚ) + 1) * (k : ℚ) ^ r -
        ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j + 1) := by
  have hpow : ((k : ℚ) - 1) ^ r =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) := by
    rw [sub_eq_neg_add, add_pow]
  have hsplit :
      ∑ j ∈ Finset.range (r + 1), (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) =
        (k : ℚ) ^ r - (r : ℚ) * (k : ℚ) ^ (r - 1) +
          ∑ j ∈ Finset.Icc 2 r, (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1), Finset.Ico_add_one_right_eq_Icc]
    simp [Nat.choose_one_right]; ring
  rw [hpow, hsplit, mul_add, mul_sub, Finset.mul_sum]
  have hk_pow : (k : ℚ) * ((r : ℚ) * (k : ℚ) ^ (r - 1)) = (r : ℚ) * (k : ℚ) ^ r := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr]
  have hcongr :
      ∑ j ∈ Finset.Icc 2 r, (k : ℚ) * ((-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ)) =
        ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (k : ℚ) * ((-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ)) =
        (r.choose j : ℚ) * (-1 : ℚ) ^ j * ((k : ℚ) ^ (r - j) * (k : ℚ)) by ring,
      ← pow_succ (k : ℚ) (r - j)]
  rw [hk_pow, hcongr]; ring

private lemma sum_pow_mul_succ_mul_sub (z : ℕ → ℚ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * ((k : ℚ) + 1) * (z k - z (k + 1)) =
      2 * ((r : ℚ) + 1) * (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * z k) -
        2 * ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
            (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j) * z k) -
        2 * ((n : ℚ) + 1) * (n : ℚ) ^ r * z (n + 1) := by
  let a : ℕ → ℚ := fun k ↦ (k : ℚ) * ((k : ℚ) - 1) ^ r
  have ha0 : a 0 = 0 := by simp [a]
  have ha_succ (k : ℕ) : a (k + 1) = ((k : ℚ) + 1) * (k : ℚ) ^ r := by simp [a]
  have hrewrite :
      ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * ((k : ℚ) + 1) * (z k - z (k + 1)) =
        ∑ k ∈ Finset.range (n + 1), a (k + 1) * (z k - z (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha_succ]; ring
  rw [hrewrite, sum_range_succ_mul_sub a z n, ha0, zero_mul, add_zero, ha_succ]
  have hsum_diff :
      ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * z k =
        ((r : ℚ) + 1) * (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * z k) -
          ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j *
            (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j + 1) * z k) := by
    have hterm :
        ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * z k =
          ∑ k ∈ Finset.range (n + 1),
            (((r : ℚ) + 1) * ((k : ℚ) ^ r * z k) -
              ∑ j ∈ Finset.Icc 2 r,
                (r.choose j : ℚ) * (-1 : ℚ) ^ j * ((k : ℚ) ^ (r - j + 1) * z k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha_succ]
      change (((k : ℚ) + 1) * (k : ℚ) ^ r - (k : ℚ) * ((k : ℚ) - 1) ^ r) * z k = _
      rw [diff_mul_sub_one_pow hr k, sub_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
  have hshift :
      ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j *
          (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j + 1) * z k) =
        ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
            (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j) * z k) := by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hIco : Finset.Ico 2 (r + 1) = Finset.Ico (1 + 1) (r + 1) := rfl
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc, hr1, hIco,
      ← Finset.sum_Ico_add' _ 1 r 1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j + 1 ≤ r := (Finset.mem_Ico.mp hj).2
    rw [show r - (j + 1) + 1 = r - j by omega]
  rw [hsum_diff, hshift]; ring

/-! ### Odd-Harmonic Sums `sumSO` -/

private lemma centralBinomWeight_mul_oddHarmonic_step (k : ℕ) :
    2 * ((k : ℚ) + 1) *
        (centralBinomWeight k * (oddHarmonic k + 1) -
          centralBinomWeight (k + 1) * (oddHarmonic (k + 1) + 1)) =
      centralBinomWeight k * oddHarmonic k := by
  have hrec := two_mul_succ_mul_centralBinomWeight_succ k
  have h2k : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hstep : 2 * ((k : ℚ) + 1) * centralBinomWeight (k + 1) * (2 * (k : ℚ) + 1)⁻¹ =
      centralBinomWeight k := by
    rw [hrec]; field_simp [h2k]
  rw [oddHarmonic_succ]
  linear_combination -(oddHarmonic k + 1) * hrec - hstep

/-- Recursion for `sumSO r n` when `r ≥ 1`:
`(2r + 1) S_r^O(n) = n^r w_n ((2n + 1) O_n + 1) - S_r(n) + 2 ∑_{j=1}^{r-1} C(r, j+1) (-1)^{j+1}`
times `S_{r-j}^O(n)`. -/
theorem sumSO_rec {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (2 * (r : ℚ) + 1) * sumSO r n =
      (n : ℚ) ^ r * centralBinomWeight n * ((2 * (n : ℚ) + 1) * oddHarmonic n + 1) -
        sumS r n +
        2 * ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSO (r - j) n := by
  let z : ℕ → ℚ := fun k ↦ centralBinomWeight k * (oddHarmonic k + 1)
  have hz_sum (m : ℕ) :
      ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ m * z k = sumSO m n + sumS m n := by
    rw [sumSO_def, sumS_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [z]; ring
  have hs_eq :
      sumSO r n =
        2 * ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * ((k : ℚ) + 1) * (z k - z (k + 1)) := by
    rw [sumSO_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := centralBinomWeight_mul_oddHarmonic_step k
    dsimp [z]
    linear_combination (k : ℚ) ^ r * hk.symm
  rw [sum_pow_mul_succ_mul_sub z hr n, hz_sum r] at hs_eq
  have hsub :
      ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
            (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j) * z k) =
        (∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSO (r - j) n) +
          ∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS (r - j) n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz_sum (r - j), mul_add]
  have hrec_n := two_mul_succ_mul_centralBinomWeight_succ n
  have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have hstep_n : 2 * ((n : ℚ) + 1) * centralBinomWeight (n + 1) * (2 * (n : ℚ) + 1)⁻¹ =
      centralBinomWeight n := by
    rw [hrec_n]; field_simp [h2n]
  have htail :
      2 * ((n : ℚ) + 1) * (n : ℚ) ^ r * z (n + 1) =
        (n : ℚ) ^ r * centralBinomWeight n *
          ((2 * (n : ℚ) + 1) * oddHarmonic n + 2 * (n : ℚ) + 2) := by
    dsimp [z]
    rw [oddHarmonic_succ]
    linear_combination (n : ℚ) ^ r * (oddHarmonic n + 1) * hrec_n + (n : ℚ) ^ r * hstep_n
  have hs_rec := sumS_rec r n
  rw [hsub, htail] at hs_eq
  linarith [hs_eq, hs_rec]

/-- Closed form for `sumSO 1 n`. -/
theorem sumSO_one (n : ℕ) :
    sumSO 1 n =
      (n : ℚ) / 3 * centralBinomWeight n *
        ((2 * (n : ℚ) + 1) * oddHarmonic n - (2 / 3 : ℚ) * ((n : ℚ) - 1)) := by
  have h := sumSO_rec (r := 1) le_rfl n
  simp only [Nat.cast_one, pow_one, tsub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, mul_zero, add_zero] at h
  rw [sumS_one] at h
  linarith

/-- Repaired closed form for `sumSO 2 n`. -/
theorem sumSO_two (n : ℕ) :
    sumSO 2 n =
      (n : ℚ) / 15 * centralBinomWeight n *
        ((3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * oddHarmonic n -
          (2 / 15 : ℚ) * (9 * (n : ℚ) + 7) * ((n : ℚ) - 1)) := by
  have h := sumSO_rec (r := 2) (by decide) n
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  norm_num [Nat.choose] at h
  rw [sumSO_one, sumS_two] at h
  linarith

/-- At `n = 2`, the true value `sumSO 2 2 = 5 / 2` disagrees with the printed formula with
`(9 * n - 7)` (which evaluates to `389 / 150`). -/
theorem sumSO_two_paper_erratum_counterexample :
    sumSO 2 2 ≠
      (2 : ℚ) / 15 * centralBinomWeight 2 *
        ((3 * 2 + 2) * (2 * 2 + 1) * oddHarmonic 2 -
          (2 / 15 : ℚ) * (9 * 2 - 7) * (2 - 1)) := by
  have hcb1 : centralBinomWeight 1 = 1 / 2 := by
    rw [centralBinomWeight_def, show Nat.centralBinom 1 = 2 by decide]; norm_num
  have hcb2 : centralBinomWeight 2 = 3 / 8 := by
    rw [centralBinomWeight_def, show Nat.centralBinom 2 = 6 by decide]; norm_num
  have ho1 : oddHarmonic 1 = 1 := oddHarmonic_one
  have ho2 : oddHarmonic 2 = 4 / 3 := by
    rw [oddHarmonic_succ, oddHarmonic_one]; norm_num
  have hlhs : sumSO 2 2 = 5 / 2 := by
    rw [sumSO_succ_right, sumSO_succ_right, sumSO_zero_right, hcb1, hcb2, ho1, ho2]
    norm_num
  have hrhs :
      (2 : ℚ) / 15 * centralBinomWeight 2 *
          ((3 * 2 + 2) * (2 * 2 + 1) * oddHarmonic 2 -
            (2 / 15 : ℚ) * (9 * 2 - 7) * (2 - 1)) = 389 / 150 := by
    rw [hcb2, ho2]; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Closed form for `sumSO 3 n`. -/
theorem sumSO_three (n : ℕ) :
    sumSO 3 n =
      (n : ℚ) / 105 * centralBinomWeight n *
        ((15 * (n : ℚ) ^ 2 + 18 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * oddHarmonic n -
          (2 / 105 : ℚ) * (225 * (n : ℚ) ^ 2 + 198 * (n : ℚ) - 71) * ((n : ℚ) - 1)) := by
  have h := sumSO_rec (r := 3) (by decide) n
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  norm_num [Nat.choose] at h
  rw [sumSO_one, sumSO_two, sumS_three] at h
  linarith

/-- Shifted odd-harmonic form of `sumSO 1 n` in terms of `oddHarmonic (n + 1)`. -/
theorem sumSO_one_mod (n : ℕ) :
    sumSO 1 n =
      (n : ℚ) / 3 * (2 * (n : ℚ) + 1) * centralBinomWeight n * (oddHarmonic (n + 1) - 1 / 3) := by
  rw [sumSO_one, oddHarmonic_succ]
  have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2n]; ring

/-- Shifted odd-harmonic form of `sumSO 2 n` in terms of `oddHarmonic (n + 1)`. -/
theorem sumSO_two_mod (n : ℕ) :
    sumSO 2 n =
      (n : ℚ) / 15 * (2 * (n : ℚ) + 1) * centralBinomWeight n *
        ((3 * (n : ℚ) + 2) * oddHarmonic (n + 1) - (1 / 15 : ℚ) * (9 * (n : ℚ) + 16)) := by
  rw [sumSO_two, oddHarmonic_succ]
  have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2n]; ring

/-- Shifted odd-harmonic form of `sumSO 3 n` in terms of `oddHarmonic (n + 1)`. -/
theorem sumSO_three_mod (n : ℕ) :
    sumSO 3 n =
      (n : ℚ) / 105 * (2 * (n : ℚ) + 1) * centralBinomWeight n *
        ((15 * (n : ℚ) ^ 2 + 18 * (n : ℚ) + 2) * oddHarmonic (n + 1) -
          (1 / 105 : ℚ) * (225 * (n : ℚ) ^ 2 + 648 * (n : ℚ) + 352)) := by
  rw [sumSO_three, oddHarmonic_succ]
  have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h2n]; ring

/-! ### Ordinary Harmonic Sums `sumSH` -/

private lemma centralBinomWeight_mul_harmonic_step (k : ℕ) :
    2 * ((k : ℚ) + 1) *
        (centralBinomWeight k * (harmonic k + 1) -
          centralBinomWeight (k + 1) * (harmonic (k + 1) + 1)) +
      2 * (k : ℚ) * (centralBinomWeight k - centralBinomWeight (k + 1)) =
      centralBinomWeight k * harmonic k := by
  have hrec := two_mul_succ_mul_centralBinomWeight_succ k
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hstep : 2 * ((k : ℚ) + 1) * centralBinomWeight (k + 1) * ((k : ℚ) + 1)⁻¹ =
      2 * centralBinomWeight (k + 1) := by
    field_simp [hk]
  rw [harmonic_succ]; push_cast
  linear_combination -(harmonic k + 2) * hrec - hstep

/-- Closed form `S_0^H(n) = (2n + 1) w_n (H_n - 2) + 2`. -/
theorem sumSH_zero (n : ℕ) :
    sumSH 0 n = (2 * (n : ℚ) + 1) * centralBinomWeight n * (harmonic n - 2) + 2 := by
  let Z : ℕ → ℚ := fun k ↦ centralBinomWeight k * (harmonic k + 1)
  have hZ_sum : ∑ k ∈ Finset.range (n + 1), Z k = sumSH 0 n + sumS 0 n := by
    rw [sumSH_zero_left, sumS_zero_left, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Z]; ring
  have hs_eq :
      sumSH 0 n =
        2 * (∑ k ∈ Finset.range (n + 1), ((k : ℚ) + 1) * (Z k - Z (k + 1))) +
          2 * ∑ k ∈ Finset.range (n + 1),
            (k : ℚ) * (centralBinomWeight k - centralBinomWeight (k + 1)) := by
    rw [sumSH_zero_left, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := centralBinomWeight_mul_harmonic_step k
    dsimp [Z]
    linear_combination hk.symm
  have hpart1 :
      ∑ k ∈ Finset.range (n + 1), ((k : ℚ) + 1) * (Z k - Z (k + 1)) =
        sumSH 0 n + sumS 0 n - ((n : ℚ) + 1) * Z (n + 1) := by
    have h := sum_range_succ_mul_sub (fun k ↦ (k : ℚ)) Z n
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at h
    have hdiff : ∑ k ∈ Finset.range (n + 1), (((k : ℚ) + 1) - (k : ℚ)) * Z k =
        ∑ k ∈ Finset.range (n + 1), Z k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff, hZ_sum] at h
    exact h
  have hpart2 :
      ∑ k ∈ Finset.range (n + 1),
          (k : ℚ) * (centralBinomWeight k - centralBinomWeight (k + 1)) =
        sumS 0 n - 1 - (n : ℚ) * centralBinomWeight (n + 1) := by
    let b : ℕ → ℚ := fun k ↦ (k : ℚ) - 1
    have h := sum_range_succ_mul_sub b centralBinomWeight n
    have hb0 : b 0 = -1 := by simp [b]
    have hbs (k : ℕ) : b (k + 1) = (k : ℚ) := by simp [b]
    simp only [hbs, hb0, centralBinomWeight_zero, mul_one] at h
    have hdiff : ∑ k ∈ Finset.range (n + 1), ((k : ℚ) - ((k : ℚ) - 1)) * centralBinomWeight k =
        sumS 0 n := by
      rw [sumS_zero_left]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff] at h
    linarith
  have hrec_n := two_mul_succ_mul_centralBinomWeight_succ n
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hstep_n : 2 * ((n : ℚ) + 1) * centralBinomWeight (n + 1) * ((n : ℚ) + 1)⁻¹ =
      2 * centralBinomWeight (n + 1) := by
    field_simp [hn1]
  have htail :
      2 * ((n : ℚ) + 1) * Z (n + 1) + 2 * (n : ℚ) * centralBinomWeight (n + 1) =
        (2 * (n : ℚ) + 1) * centralBinomWeight n * (harmonic n + 2) := by
    dsimp [Z]
    rw [harmonic_succ]; push_cast
    linear_combination (harmonic n + 2) * hrec_n + hstep_n
  have hs0 := sumS_zero n
  rw [hpart1, hpart2] at hs_eq
  linarith [hs_eq, htail, hs0]

private lemma sum_pow_succ_mul_centralBinomWeight_sub (r n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1),
        (k : ℚ) ^ (r + 1) * (centralBinomWeight k - centralBinomWeight (k + 1)) =
      2 * ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) * sumS j n -
        2 * (-1 : ℚ) ^ r -
        2 * (n : ℚ) ^ (r + 1) * centralBinomWeight (n + 1) := by
  let b : ℕ → ℚ := fun k ↦ ((k : ℚ) - 1) ^ (r + 1)
  have hb0 : b 0 = -(-1 : ℚ) ^ r := by
    simp only [b, Nat.cast_zero, zero_sub, pow_succ']; ring
  have hbs (k : ℕ) : b (k + 1) = (k : ℚ) ^ (r + 1) := by simp [b]
  have h := sum_range_succ_mul_sub b centralBinomWeight n
  simp only [hbs, hb0, centralBinomWeight_zero, mul_one] at h
  have hdiff :
      ∑ k ∈ Finset.range (n + 1), ((k : ℚ) ^ (r + 1) - b k) * centralBinomWeight k =
        ∑ j ∈ Finset.range (r + 1), ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) * sumS j n := by
    have hpt (k : ℕ) :
        (k : ℚ) ^ (r + 1) - b k =
          ∑ j ∈ Finset.range (r + 1),
            ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) * (k : ℚ) ^ j := by
      have hpow : b k =
          ∑ j ∈ Finset.range (r + 2),
            (k : ℚ) ^ j * (-1 : ℚ) ^ (r + 1 - j) * ((r + 1).choose j : ℚ) := by
        dsimp [b]; rw [sub_eq_add_neg, add_pow]
      rw [hpow, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 1 - j = r - j + 1 by omega, pow_succ']; ring
    have hterm :
        ∑ k ∈ Finset.range (n + 1), ((k : ℚ) ^ (r + 1) - b k) * centralBinomWeight k =
          ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (r + 1),
            ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) *
              ((k : ℚ) ^ j * centralBinomWeight k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← sumS_def]
  rw [hdiff] at h
  linarith [h]

/-- Recursion for `sumSH r n` when `r ≥ 1`. -/
theorem sumSH_rec {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (2 * (r : ℚ) + 1) * sumSH r n =
      (n : ℚ) ^ r * (2 * (n : ℚ) + 1) * centralBinomWeight n * (harmonic n + 1) +
        2 * (-1 : ℚ) ^ r - sumS r n +
        2 * ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSH (r - j) n -
        2 * ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) * sumS j n := by
  let Z : ℕ → ℚ := fun k ↦ centralBinomWeight k * (harmonic k + 1)
  have hZ_sum (m : ℕ) :
      ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ m * Z k = sumSH m n + sumS m n := by
    rw [sumSH_def, sumS_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Z]; ring
  have hs_eq :
      sumSH r n =
        2 * ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * ((k : ℚ) + 1) * (Z k - Z (k + 1)) +
          2 * ∑ k ∈ Finset.range (n + 1),
            (k : ℚ) ^ (r + 1) * (centralBinomWeight k - centralBinomWeight (k + 1)) := by
    rw [sumSH_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := centralBinomWeight_mul_harmonic_step k
    dsimp [Z]
    rw [pow_succ (k : ℚ) r]
    linear_combination (k : ℚ) ^ r * hk.symm
  rw [sum_pow_mul_succ_mul_sub Z hr n, hZ_sum r,
    sum_pow_succ_mul_centralBinomWeight_sub r n] at hs_eq
  have hsub :
      ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
            (∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ (r - j) * Z k) =
        (∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSH (r - j) n) +
          ∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS (r - j) n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hZ_sum (r - j), mul_add]
  have hrec_n := two_mul_succ_mul_centralBinomWeight_succ n
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hstep_n : 2 * ((n : ℚ) + 1) * centralBinomWeight (n + 1) * ((n : ℚ) + 1)⁻¹ =
      2 * centralBinomWeight (n + 1) := by
    field_simp [hn1]
  have htail :
      2 * ((n : ℚ) + 1) * (n : ℚ) ^ r * Z (n + 1) +
          2 * (n : ℚ) ^ (r + 1) * centralBinomWeight (n + 1) =
        (n : ℚ) ^ r * (2 * (n : ℚ) + 1) * centralBinomWeight n * (harmonic n + 2) := by
    dsimp [Z]
    rw [harmonic_succ, pow_succ (n : ℚ) r]; push_cast
    linear_combination (n : ℚ) ^ r * (harmonic n + 2) * hrec_n + (n : ℚ) ^ r * hstep_n
  have hs_rec := sumS_rec r n
  rw [hsub] at hs_eq
  linarith [hs_eq, htail, hs_rec]

/-- Closed form for `sumSH 1 n`. -/
theorem sumSH_one (n : ℕ) :
    sumSH 1 n =
      (1 / 3 : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
        ((n : ℚ) * harmonic n - (2 / 3 : ℚ) * (n : ℚ) + 2) - 2 / 3 := by
  have h := sumSH_rec (r := 1) le_rfl n
  simp only [Nat.cast_one, pow_one, tsub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, mul_zero, add_zero] at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [sumS_zero, sumS_one] at h
  linarith

/-- Closed form for `sumSH 2 n`. -/
theorem sumSH_two (n : ℕ) :
    sumSH 2 n =
      (1 / 5 : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
        ((n : ℚ) / 3 * (3 * (n : ℚ) + 2) * harmonic n -
          (2 / 45 : ℚ) * (9 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 15)) + 2 / 15 := by
  have h := sumSH_rec (r := 2) (by decide) n
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [sumSH_one, sumS_zero, sumS_one, sumS_two] at h
  linarith

/-- Closed form for `sumSH 3 n`. -/
theorem sumSH_three (n : ℕ) :
    sumSH 3 n =
      (1 / 7 : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
        ((n : ℚ) / 15 * (15 * (n : ℚ) ^ 2 + 18 * (n : ℚ) + 2) * harmonic n -
          (2 / 1575 : ℚ) *
            (225 * (n : ℚ) ^ 3 - 297 * (n : ℚ) ^ 2 + 37 * (n : ℚ) + 105)) + 2 / 105 := by
  have h := sumSH_rec (r := 3) (by decide) n
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.choose] at h
  rw [sumSH_one, sumSH_two, sumS_zero, sumS_one, sumS_two, sumS_three] at h
  linarith

/-! ### Even-Indexed Harmonic Sums `sumS2H` -/

/-- Closed form `S_0^{2H}(n) = w_n ((2n + 1) H_{2n} - (4n + 1)) + 1`. -/
theorem sumS2H_zero (n : ℕ) :
    sumS2H 0 n =
      centralBinomWeight n * ((2 * (n : ℚ) + 1) * harmonic (2 * n) - (4 * (n : ℚ) + 1)) + 1 := by
  rw [sumS2H_eq_sumSO_add_half_sumSH, sumSO_zero, sumSH_zero]
  have hpar := oddHarmonic_eq_harmonic_two_mul_sub_half n
  rw [show oddHarmonic n = harmonic (2 * n) - (1 / 2 : ℚ) * harmonic n from hpar]
  ring

/-- Recursion for `sumS2H r n` when `r ≥ 1`. -/
theorem sumS2H_rec {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (2 * (r : ℚ) + 1) * sumS2H r n =
      (n : ℚ) ^ r * centralBinomWeight n *
        ((2 * (n : ℚ) + 1) * harmonic (2 * n) + (n : ℚ) + 3 / 2) +
        (-1 : ℚ) ^ r - (3 / 2 : ℚ) * sumS r n +
        2 * ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS2H (r - j) n -
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose j : ℚ) * (-1 : ℚ) ^ (r - j) * sumS j n := by
  have hlhs :
      (2 * (r : ℚ) + 1) * sumS2H r n =
        (2 * (r : ℚ) + 1) * sumSO r n + (1 / 2 : ℚ) * ((2 * (r : ℚ) + 1) * sumSH r n) := by
    rw [sumS2H_eq_sumSO_add_half_sumSH]; ring
  have hsum :
      ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS2H (r - j) n =
        (∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSO (r - j) n) +
          (1 / 2 : ℚ) * ∑ j ∈ Finset.Icc 1 (r - 1),
            (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumSH (r - j) n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sumS2H_eq_sumSO_add_half_sumSH]; ring
  rw [hlhs, hsum, sumSO_rec hr n, sumSH_rec hr n]
  have hpar := oddHarmonic_eq_harmonic_two_mul_sub_half n
  rw [show oddHarmonic n = harmonic (2 * n) - (1 / 2 : ℚ) * harmonic n from hpar]
  ring

/-- Closed form for `sumS2H 1 n`. -/
theorem sumS2H_one (n : ℕ) :
    sumS2H 1 n =
      (1 / 9 : ℚ) * centralBinomWeight n *
        (3 * (n : ℚ) * (2 * (n : ℚ) + 1) * harmonic (2 * n) -
          4 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 3) - 1 / 3 := by
  rw [sumS2H_eq_sumSO_add_half_sumSH, sumSO_one, sumSH_one]
  have hpar := oddHarmonic_eq_harmonic_two_mul_sub_half n
  rw [show oddHarmonic n = harmonic (2 * n) - (1 / 2 : ℚ) * harmonic n from hpar]
  ring

end Papers.arxiv_2505_09636
