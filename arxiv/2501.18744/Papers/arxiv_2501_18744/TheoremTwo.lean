module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18744.ReciprocalSeries
public import Papers.arxiv_2501_18744.Recurrences
public import Papers.arxiv_2501_18744.AnalyticConvergence

import TauCeti.RingTheory.PowerSeries.Log

/-!
# Explicit Partition Formula for $q$-Factorization Exponents (Theorem 1.2)

This module formalizes the logarithmic differentiation bridge and Theorem 1.2 of Schneider, Sills,
and Waldron giving an explicit partition-sum formula for the exponents $a_n$ in the
$q$-factorization
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
over any field $K$ of characteristic zero.

## Main declarations

- `Papers.arxiv_2501_18744.mul_coeff_logOf_qFactorSeries_eq_mul_logPartitionCoeff`,
  `Papers.arxiv_2501_18744.coeff_logOf_qFactorSeries_eq_logPartitionCoeff`,
  `Papers.arxiv_2501_18744.bressoudD_eq_mul_logPartitionCoeff`,
  `Papers.arxiv_2501_18744.qLogSeries_logPartitionCoeff_eq_logOf_qFactorSeries`,
  `Papers.arxiv_2501_18744.qLogSeries_logPartitionCoeff_eq_logOf_qProdSeries`: identification of
  $\log(1 + \sum_{n \ge 1} r(n) X^n)$ and Bressoud's $D_n$ via logarithmic differentiation.
- `Papers.arxiv_2501_18744.mul_exponent_eq_moebius_logPartitionCoeff`,
  `Papers.arxiv_2501_18744.exponent_eq_moebius_logPartitionCoeff`,
  `Papers.arxiv_2501_18744.theorem_two`, `Papers.arxiv_2501_18744.theorem_two_of_mk`,
  `Papers.arxiv_2501_18744.theorem_two_toFinset`: explicit partition-sum formula for $a_n$ via
  Möbius inversion.
- `Papers.arxiv_2501_18744.witness_half_exponent_theorem_two`: concrete consistency witness over
  $\mathbb{R}$ with $a_n = 1/2$ at $n = 1$ and $n = 2$.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Theorem `\ref{thm2}` and Eq. `\eqref{AfromR}` (1.5): `theorem_two`, `theorem_two_of_mk`,
  `theorem_two_toFinset`, `exponent_eq_moebius_logPartitionCoeff`,
  `mul_exponent_eq_moebius_logPartitionCoeff`.
- Section 4, `\eqref{seriesBproductA}` (4.1)–`\eqref{AfromB}` (4.3):
  `qLogSeries_logPartitionCoeff_eq_logOf_qFactorSeries`,
  `qLogSeries_logPartitionCoeff_eq_logOf_qProdSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators

section LogarithmicBridgeAndTheoremTwo

private lemma coeff_X_mul_derivative {K : Type*} [CommSemiring K] (g : K⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX g) = (n : K) * coeff n g := by
  rcases n with _ | m
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Cleared-denominator identification of the formal logarithm coefficients:
$n \cdot [X^n] \log(1 + \sum_{k=1}^\infty r(k) X^k) = n \cdot \mathrm{logPartitionCoeff}(r, n)$
for all $n \in \mathbb{N}$. -/
theorem mul_coeff_logOf_qFactorSeries_eq_mul_logPartitionCoeff
    {K : Type*} [Field K] [CharZero K] (r : ℕ → K) (n : ℕ) :
    (n : K) * coeff n (logOf (qFactorSeries r)) = (n : K) * logPartitionCoeff r n := by
  have hlog : d⁄dX (logOf (qFactorSeries r)) * qFactorSeries r = d⁄dX (qFactorSeries r) := by
    rw [← logDeriv_def]
    exact logDeriv_mul (qFactorSeries r) (constantCoeff_qFactorSeries r)
  have hderiv :
      d⁄dX (logOf (qFactorSeries r)) = d⁄dX (qFactorSeries r) * mk (recipPartitionCoeff r) := by
    calc d⁄dX (logOf (qFactorSeries r))
        = d⁄dX (logOf (qFactorSeries r)) * (qFactorSeries r * mk (recipPartitionCoeff r)) := by
          rw [qFactorSeries_mul_mk_recipPartitionCoeff, mul_one]
      _ = (d⁄dX (logOf (qFactorSeries r)) * qFactorSeries r) * mk (recipPartitionCoeff r) := by
          rw [mul_assoc]
      _ = d⁄dX (qFactorSeries r) * mk (recipPartitionCoeff r) := by rw [hlog]
  have hX :
      X * d⁄dX (logOf (qFactorSeries r)) =
        (X * d⁄dX (qFactorSeries r)) * mk (recipPartitionCoeff r) := by
    rw [hderiv, mul_assoc]
  have hc := congrArg (coeff n) hX
  rw [coeff_X_mul_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hconv :
      ∑ j ∈ Finset.range (n + 1),
        coeff j (X * d⁄dX (qFactorSeries r)) * coeff (n - j) (mk (recipPartitionCoeff r)) =
      ∑ j ∈ Finset.Icc 1 n, (j : K) * r j * recipPartitionCoeff r (n - j) := by
    rcases n with _ | m
    · simp [coeff_X_mul_derivative]
    · rw [Finset.sum_range_succ']
      simp only [coeff_X_mul_derivative, Nat.cast_zero, zero_mul, add_zero]
      have himg : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image Nat.succ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
      rw [himg, Finset.sum_image (by intro x _ y _ h; omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_qFactorSeries, ite_eq_right (Nat.succ_ne_zero j), coeff_mk]
  rw [hc, hconv, mul_logPartitionCoeff_eq_sum_recip]

/-- Coefficient formula for the formal logarithm of `qFactorSeries r` at degrees $n \ge 1$. -/
theorem coeff_logOf_qFactorSeries_eq_logPartitionCoeff
    {K : Type*} [Field K] [CharZero K] (r : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (logOf (qFactorSeries r)) = logPartitionCoeff r n := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact mul_left_cancel₀ hn0 (mul_coeff_logOf_qFactorSeries_eq_mul_logPartitionCoeff r n)

/-- Identification of Bressoud's intermediate sequence `bressoudD r n` with
`n * logPartitionCoeff r n` for every $n \in \mathbb{N}$. -/
theorem bressoudD_eq_mul_logPartitionCoeff {K : Type*} [Field K] [CharZero K]
    (r : ℕ → K) (n : ℕ) :
    bressoudD r n = (n : K) * logPartitionCoeff r n := by
  rw [bressoudD_eq_mul_coeff_logOf_qFactorSeries,
    mul_coeff_logOf_qFactorSeries_eq_mul_logPartitionCoeff]

/-- Formal logarithmic power-series identity:
$\sum_{n=1}^{\infty} \mathrm{logPartitionCoeff}(r, n)\, X^n = \log\left(1 + \sum_{n=1}^{\infty}
r(n)\, X^n\right)$. -/
theorem qLogSeries_logPartitionCoeff_eq_logOf_qFactorSeries
    {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    qLogSeries (logPartitionCoeff r) = logOf (qFactorSeries r) := by
  ext n
  rcases n with _ | m
  · simp [constantCoeff_logOf (constantCoeff_qFactorSeries r)]
  · rw [coeff_qLogSeries, ite_eq_right (Nat.succ_ne_zero m),
      coeff_logOf_qFactorSeries_eq_logPartitionCoeff r (Nat.succ_pos m)]

/-- Identification of the logarithmic generating series for a $q$-factorization
`qFactorSeries r = qProdSeries a`. -/
theorem qLogSeries_logPartitionCoeff_eq_logOf_qProdSeries
    {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : qFactorSeries r = qProdSeries a) :
    qLogSeries (logPartitionCoeff r) = logOf (qProdSeries a) := by
  rw [qLogSeries_logPartitionCoeff_eq_logOf_qFactorSeries, h]

/-- Cleared-denominator Möbius inversion formula expressing $n\, a_n$ via `logPartitionCoeff`. -/
theorem mul_exponent_eq_moebius_logPartitionCoeff
    {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * a n = ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (d : K) * logPartitionCoeff r d := by
  have hinv := moebius_inversion_eq_mul_exponent
    (qLogSeries_logPartitionCoeff_eq_logOf_qProdSeries h) n hn
  simpa only [mul_assoc] using hinv

/-- Compact formula for $a_n$ ($n \ge 1$) via `logPartitionCoeff` when
$1 + \sum_{k=1}^{\infty} r(k) X^k = \prod_{k=1}^{\infty} (1 - X^k)^{-a_k}$. -/
theorem exponent_eq_moebius_logPartitionCoeff
    {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (d : K) * logPartitionCoeff r d := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [← mul_exponent_eq_moebius_logPartitionCoeff h hn, one_div, inv_mul_cancel_left₀ hn0]

/-- Explicit formula for the $q$-product exponents $a_n$ ($n \ge 1$) in terms of the power-series
coefficients $r(1), \dots, r(n)$ when
$1 + \sum_{k=1}^{\infty} r(k) X^k = \prod_{k=1}^{\infty} (1 - X^k)^{-a_k}$:
$$a_n = \frac{1}{n} \sum_{d \mid n} \mu\left(\frac{n}{d}\right) d \sum_{\lambda \vdash d}
\frac{(-1)^{\ell(\lambda) - 1} (\ell(\lambda) - 1)!\,
\prod_{i=1}^d r(i)^{m_i(\lambda)}}{\prod_{i=1}^d m_i(\lambda)!}.$$ -/
theorem theorem_two {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (d : K) *
        ∑ p : d.Partition,
          ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
            ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
          ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) := by
  simpa only [logPartitionCoeff_def] using exponent_eq_moebius_logPartitionCoeff h hn

/-- Variant of the explicit exponent formula when the series hypothesis is written as
`mk r = qProdSeries a` (which forces `r 0 = 1`). -/
theorem theorem_two_of_mk {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : mk r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (d : K) *
        ∑ p : d.Partition,
          ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
            ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
          ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) := by
  have hr0 : r 0 = 1 := by
    have h0 := congrArg (coeff 0) h
    simpa [coeff_zero_eq_constantCoeff_apply] using h0
  have hmk : mk r = qFactorSeries r := by ext k; rcases k with _ | k <;> simp [hr0]
  exact theorem_two (hmk ▸ h) hn

/-- Support-restricted `toFinset` form of the explicit exponent formula. -/
theorem theorem_two_toFinset {K : Type*} [Field K] [CharZero K] {r a : ℕ → K}
    (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (d : K) *
        ∑ p : d.Partition,
          ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
            ∏ i ∈ p.parts.toFinset, r i ^ p.parts.count i) /
          ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : K) := by
  simpa only [logPartitionCoeff_toFinset] using exponent_eq_moebius_logPartitionCoeff h hn

end LogarithmicBridgeAndTheoremTwo

/-! ### Non-vacuity witness -/

section Witness

/-- Non-vacuity and numerical consistency witness over $\mathbb{R}$ with fractional exponents
$a_n = 1/2$: verifies `lemma_four_one` and `theorem_two` explicitly at $n = 1$ and $n = 2$. -/
theorem witness_half_exponent_theorem_two :
    let a : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let r : ℕ → ℝ := fun n ↦ coeff n (qProdSeries a)
    qFactorSeries r = qProdSeries a ∧
      r 1 = 1 / 2 ∧ r 2 = 7 / 8 ∧
      recipPartitionCoeff r 1 = -1 / 2 ∧ recipPartitionCoeff r 2 = -5 / 8 ∧
      logPartitionCoeff r 1 = 1 / 2 ∧ logPartitionCoeff r 2 = 3 / 4 ∧
      ((1 : ℝ) * ∑ p : (1 : ℕ).Partition,
          ((-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
            ∏ i ∈ Finset.Icc (1 : ℕ) 1, r i ^ p.parts.count i) /
          ∏ i ∈ Finset.Icc (1 : ℕ) 1, ((p.parts.count i).factorial : ℝ) =
        ∑ j ∈ Finset.Icc (1 : ℕ) 1, (j : ℝ) * r j *
          ∑ q : (1 - j).Partition,
            ((-1 : ℝ) ^ q.parts.card * (q.parts.card.factorial : ℝ) *
              ∏ i ∈ Finset.Icc (1 : ℕ) (1 - j), r i ^ q.parts.count i) /
            ∏ i ∈ Finset.Icc (1 : ℕ) (1 - j), ((q.parts.count i).factorial : ℝ) ∧
       (1 : ℝ) * logPartitionCoeff r 1 = 1 / 2) ∧
      ((2 : ℝ) * ∑ p : (2 : ℕ).Partition,
          ((-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
            ∏ i ∈ Finset.Icc (1 : ℕ) 2, r i ^ p.parts.count i) /
          ∏ i ∈ Finset.Icc (1 : ℕ) 2, ((p.parts.count i).factorial : ℝ) =
        ∑ j ∈ Finset.Icc (1 : ℕ) 2, (j : ℝ) * r j *
          ∑ q : (2 - j).Partition,
            ((-1 : ℝ) ^ q.parts.card * (q.parts.card.factorial : ℝ) *
              ∏ i ∈ Finset.Icc (1 : ℕ) (2 - j), r i ^ q.parts.count i) /
            ∏ i ∈ Finset.Icc (1 : ℕ) (2 - j), ((q.parts.count i).factorial : ℝ) ∧
       (2 : ℝ) * logPartitionCoeff r 2 = 3 / 2) ∧
      (a 1 = (1 / (1 : ℝ)) * ∑ d ∈ (1 : ℕ).divisors,
          (ArithmeticFunction.moebius (1 / d) : ℝ) * (d : ℝ) *
            ∑ p : d.Partition,
              ((-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
                ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
              ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : ℝ) ∧
       (1 / (1 : ℝ)) * ∑ d ∈ (1 : ℕ).divisors,
          (ArithmeticFunction.moebius (1 / d) : ℝ) * (d : ℝ) * logPartitionCoeff r d = 1 / 2) ∧
      (a 2 = (1 / (2 : ℝ)) * ∑ d ∈ (2 : ℕ).divisors,
          (ArithmeticFunction.moebius (2 / d) : ℝ) * (d : ℝ) *
            ∑ p : d.Partition,
              ((-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
                ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
              ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : ℝ) ∧
       (1 / (2 : ℝ)) * ∑ d ∈ (2 : ℕ).divisors,
          (ArithmeticFunction.moebius (2 / d) : ℝ) * (d : ℝ) * logPartitionCoeff r d = 1 / 2) := by
  dsimp only
  obtain ⟨hEq, hr1, hr2, _⟩ := witness_half_exponent_real
  dsimp only at hr1 hr2
  have hrec1 : recipPartitionCoeff (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 1 =
      -1 / 2 := by
    rw [recipPartitionCoeff_one, hr1]; norm_num
  have hrec2 : recipPartitionCoeff (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 2 =
      -5 / 8 := by
    rw [recipPartitionCoeff_two, hr1, hr2]; norm_num
  have hlog1 : logPartitionCoeff (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 1 =
      1 / 2 := by
    rw [logPartitionCoeff_one, hr1]
  have hlog2 : logPartitionCoeff (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 2 =
      3 / 4 := by
    rw [logPartitionCoeff_two, hr1, hr2]; norm_num
  have hlem1 := lemma_four_one (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 1
  have hlem2 := lemma_four_one (fun n ↦ coeff n (qProdSeries fun _ ↦ (1 / 2 : ℝ))) 2
  have hthm1 := theorem_two hEq (n := 1) le_rfl
  have hthm2 := theorem_two hEq (n := 2) (by norm_num)
  have hdiv1 : (1 : ℕ).divisors = {1} := by decide
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hm1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hm2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  refine ⟨hEq, hr1, hr2, hrec1, hrec2, hlog1, hlog2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [Nat.cast_one] using hlem1
  · rw [hlog1]; norm_num
  · simpa only [Nat.cast_ofNat] using hlem2
  · rw [hlog2]; norm_num
  · simpa only [Nat.cast_one] using hthm1
  · rw [hdiv1, Finset.sum_singleton, Nat.div_self zero_lt_one, hm1, hlog1]; norm_num
  · simpa only [Nat.cast_ofNat] using hthm2
  · rw [hdiv2, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [hm1, hm2, hlog1, hlog2]

end Witness

end Papers.arxiv_2501_18744
