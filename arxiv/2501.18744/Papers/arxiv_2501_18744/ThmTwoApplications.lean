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

public import Papers.arxiv_2501_18744.TheoremTwo
public import Mathlib.Combinatorics.Enumerative.Composition
public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Data.Nat.Fib.Basic
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Applications of Theorem 1.2: Compositions and Fibonacci--Lucas Factorizations

This module formalizes Section 5 (Examples 5.1 and 5.2) of Schneider, Sills, and Waldron, deriving
unconditional formal $q$-factorizations
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
for the integer-composition counts $c(n)$ (OEIS A059966 exponents) and the shifted Fibonacci
numbers $F_{n+1}$ (OEIS A006206 exponents expressed via Lucas numbers $L_d$) over any field $K$
of characteristic zero.

## Main declarations

- `Papers.arxiv_2501_18744.card_composition_natCast`,
  `Papers.arxiv_2501_18744.compositionSeries_mul_one_sub_two_X`,
  `Papers.arxiv_2501_18744.inv_qFactorSeries_composition`,
  `Papers.arxiv_2501_18744.recipPartitionCoeff_composition`,
  `Papers.arxiv_2501_18744.example_five_one_recipr_denominator_counterexample`: generating-series
  and reciprocal formulas for integer compositions `Composition n`, plus the degree-$1$ discrepancy
  for the shifted denominator printed in `\eqref{recipr}`.
- `Papers.arxiv_2501_18744.sum_logPartitionCoeff_compositions`,
  `Papers.arxiv_2501_18744.compExponent`,
  `Papers.arxiv_2501_18744.composition_exponents_from_thm2`,
  `Papers.arxiv_2501_18744.composition_qFactorSeries_eq_qProdSeries`,
  `Papers.arxiv_2501_18744.oeis_A059966_values`: closed-form logarithmic partition sum
  $2^d - 1$ for all $d \in \mathbb{N}$, derivation of the composition exponents from Theorem 1.2,
  unconditional $q$-factorization, and initial OEIS A059966 values $(1, 1, 2, 3)$.
- `Papers.arxiv_2501_18744.fibSuccSeries_mul_one_sub_X_sub_X_sq`,
  `Papers.arxiv_2501_18744.inv_qFactorSeries_fibSucc`,
  `Papers.arxiv_2501_18744.recipPartitionCoeff_fibSucc`: generating-series and reciprocal
  formulas for $1 + \sum_{n \ge 1} F_{n+1} q^n = (1 - q - q^2)^{-1}$.
- `Papers.arxiv_2501_18744.sum_logPartitionCoeff_fib`,
  `Papers.arxiv_2501_18744.sum_logPartitionCoeff_fib_zero_ne`,
  `Papers.arxiv_2501_18744.fibExponent`,
  `Papers.arxiv_2501_18744.fib_exponents_from_thm2`,
  `Papers.arxiv_2501_18744.fib_qFactorSeries_eq_qProdSeries`,
  `Papers.arxiv_2501_18744.oeis_A006206_values`: closed-form logarithmic partition sum $L_d$ for
  all $d \ge 1$, derivation of the Fibonacci exponents from Theorem 1.2, unconditional
  $q$-factorization, and initial OEIS A006206 values $(1, 1, 1, 1, 2, 2)$.
- `Papers.arxiv_2501_18744.witness_section_five_rat`: concrete rational verification over
  $\mathbb{Q}$ checking initial coefficients and non-degeneracy of both factorizations.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`, Section 5 (lines
321–418):
- Example 5.1 (lines 322–367), `\eqref{ancomps}`, `\eqref{simp2d}`, `\eqref{recipr}`:
  `compositionSeries_mul_one_sub_two_X`, `inv_qFactorSeries_composition`,
  `recipPartitionCoeff_composition`, `example_five_one_recipr_denominator_counterexample`,
  `sum_logPartitionCoeff_compositions`, `compExponent`, `composition_exponents_from_thm2`,
  `composition_qFactorSeries_eq_qProdSeries`, `oeis_A059966_values`.
- Example 5.2 (lines 369–418), `\eqref{fibexponents}`, `\eqref{Leq}`, `\eqref{recipr2}`:
  `fibSuccSeries_mul_one_sub_X_sub_X_sq`, `inv_qFactorSeries_fibSucc`,
  `recipPartitionCoeff_fibSucc`, `sum_logPartitionCoeff_fib`,
  `sum_logPartitionCoeff_fib_zero_ne`, `fibExponent`, `fib_exponents_from_thm2`,
  `fib_qFactorSeries_eq_qProdSeries`, `oeis_A006206_values`.

## Formalization Notes

In Example 5.1, `\eqref{recipr}` (line 355 of `PowerSeriesFactorizations-Revision-2.tex`),
the proof prints the shifted denominator $1 + 2q + 4q^2 + 8q^3 + \cdots$ instead of the
composition generating series $1 + q + 2q^2 + 4q^3 + \cdots = (1 - q)/(1 - 2q)$, whereas the
next line (line 357) writes the true reciprocal $(1 - 2q)/(1 - q) = 1 - q - q^2 - q^3 - \cdots$.
As witnessed in `example_five_one_recipr_denominator_counterexample`, the printed shifted
denominator has reciprocal $1 - 2X$, whose degree-$1$ coefficient is $-2 \ne -1$.-/

public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators

section Helpers

private lemma qFactorSeries_eq_qProdSeries_of_mul_logPartitionCoeff
    {K : Type*} [Field K] [CharZero K] {r f a : ℕ → K}
    (hlog : ∀ d : ℕ, 1 ≤ d → (d : K) * logPartitionCoeff r d = f d)
    (ha : ∀ n : ℕ, 1 ≤ n →
      a n = (1 / (n : K)) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * f d) :
    qFactorSeries r = qProdSeries a := by
  refine (logOf_inj (constantCoeff_qFactorSeries r) (constantCoeff_qProdSeries a)).mp ?_
  rw [← qLogSeries_logPartitionCoeff_eq_logOf_qFactorSeries r]
  refine (qLogSeries_eq_logOf_qProdSeries_iff_moebius a (logPartitionCoeff r)).mpr ?_
  intro n hn
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [ha n hn, one_div, mul_inv_cancel_left₀ hn0]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← hlog d (Nat.pos_of_mem_divisors hd)]

private lemma sum_Icc_mul_two_pow {K : Type*} [CommRing K] (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : K) * (2 : K) ^ (j - 1) =
      ((m : K) - 1) * (2 : K) ^ m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    ring

private lemma moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
  simp

private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have hcop : Nat.Coprime 2 3 := by decide
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

end Helpers

/-! ### Example 5.1: Integer compositions and OEIS A059966 -/

section CompositionApplication

/-- Cast of the number of integer compositions of `n` into any semiring `K`:
`Fintype.card (Composition n) = 2 ^ (n - 1)` for all `n : ℕ` (including `n = 0`). -/
theorem card_composition_natCast (K : Type*) [Semiring K] (n : ℕ) :
    (Fintype.card (Composition n) : K) = (2 : K) ^ (n - 1) := by
  rw [composition_card n, Nat.cast_pow, Nat.cast_ofNat]

/-- Piecewise form of the composition count `c(0) = 1` and `c(n) = 2 ^ (n - 1)` for `n > 0`. -/
theorem card_composition_natCast_ite (K : Type*) [Semiring K] (n : ℕ) :
    (Fintype.card (Composition n) : K) = if n = 0 then (1 : K) else (2 : K) ^ (n - 1) := by
  rw [card_composition_natCast]
  rcases n with _ | m <;> simp

/-- `qFactorSeries` of the composition counts equals `mk` of the composition counts because
`Fintype.card (Composition 0) = 1`. -/
theorem qFactorSeries_composition_eq_mk (K : Type*) [Semiring K] :
    qFactorSeries (fun n ↦ (Fintype.card (Composition n) : K)) =
      mk fun n ↦ (Fintype.card (Composition n) : K) := by
  ext n
  rcases n with _ | m <;> simp [composition_card]

/-- Identifying `qFactorSeries` of `Fintype.card (Composition n)` with `qFactorSeries` of
`2 ^ (n - 1)`. -/
theorem qFactorSeries_composition_eq_pow (K : Type*) [Semiring K] :
    qFactorSeries (fun n ↦ (Fintype.card (Composition n) : K)) =
      qFactorSeries (fun n ↦ (2 : K) ^ (n - 1)) := by
  ext n
  rcases n with _ | m <;> simp [card_composition_natCast]

/-- Polynomial-relation form of the composition generating series:
`(\sum_{n=0}^{\infty} c(n) X^n) (1 - 2 X) = 1 - X`. -/
theorem compositionSeries_mul_one_sub_two_X (K : Type*) [CommRing K] :
    mk (fun n ↦ (Fintype.card (Composition n) : K)) * (1 - 2 • X) = 1 - X := by
  ext n
  rw [mul_sub, mul_one, mul_smul_comm, mul_comm _ X, map_sub, map_nsmul]
  rcases n with _ | _ | m
  · simp [composition_card]
  · simp [composition_card, coeff_succ_X_mul]
    norm_num
  · simp only [coeff_mk, coeff_succ_X_mul, card_composition_natCast, map_sub, coeff_one, coeff_X,
      ite_eq_right (by omega : m + 1 + 1 ≠ 0), ite_eq_right (by omega : m + 1 + 1 ≠ 1),
      sub_zero, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
    ring

/-- Rational generating-series identity $\sum_{n=0}^{\infty} c(n) X^n = (1 - X)(1 - 2X)^{-1}$ over
any field `K`. -/
theorem compositionSeries_eq_one_sub_X_mul_inv (K : Type*) [Field K] :
    mk (fun n ↦ (Fintype.card (Composition n) : K)) = (1 - X) * (1 - 2 • X)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr ?_
  exact compositionSeries_mul_one_sub_two_X K

/-- `qFactorSeries` variant of $\sum_{n=0}^{\infty} c(n) X^n = (1 - X)(1 - 2X)^{-1}$. -/
theorem qFactorSeries_composition_eq_one_sub_X_mul_inv (K : Type*) [Field K] :
    qFactorSeries (fun n ↦ (2 : K) ^ (n - 1)) = (1 - X) * (1 - 2 • X)⁻¹ := by
  rw [← qFactorSeries_composition_eq_pow, qFactorSeries_composition_eq_mk,
    compositionSeries_eq_one_sub_X_mul_inv]

private lemma inv_composition_candidate_mul_one_sub_X (K : Type*) [CommRing K] :
    (mk fun k ↦ if k = 0 then (1 : K) else -1) * (1 - X) = 1 - 2 • X := by
  ext n
  rw [mul_sub, mul_one, mul_comm _ X, map_sub]
  rcases n with _ | _ | m
  · simp
  · simp [coeff_succ_X_mul]
    norm_num
  · simp [coeff_succ_X_mul, coeff_X]

/-- Reciprocal series identity for compositions:
$\left(1 + \sum_{n=1}^{\infty} 2^{n-1} X^n\right)^{-1} = 1 - X - X^2 - X^3 - \cdots$. -/
theorem inv_qFactorSeries_composition (K : Type*) [Field K] :
    (qFactorSeries (fun n ↦ (2 : K) ^ (n - 1)))⁻¹ =
      mk fun k ↦ if k = 0 then (1 : K) else -1 := by
  symm
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  have hunit : IsUnit (1 - 2 • X : K⟦X⟧) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_right_cancel
  rw [one_mul, mul_assoc, ← qFactorSeries_composition_eq_pow, qFactorSeries_composition_eq_mk,
    compositionSeries_mul_one_sub_two_X, inv_composition_candidate_mul_one_sub_X]

/-- Reciprocal series identity for `mk (fun n ↦ (Fintype.card (Composition n) : K))`. -/
theorem inv_compositionSeries_eq_mk (K : Type*) [Field K] :
    (mk fun n ↦ (Fintype.card (Composition n) : K))⁻¹ =
      mk fun k ↦ if k = 0 then (1 : K) else -1 := by
  rw [← qFactorSeries_composition_eq_mk, qFactorSeries_composition_eq_pow,
    inv_qFactorSeries_composition]

/-- Factored reciprocal form $\left(1 + \sum_{n=1}^{\infty} 2^{n-1} X^n\right)^{-1} =
(1 - 2X)(1 - X)^{-1}$. -/
theorem inv_qFactorSeries_composition_eq_frac (K : Type*) [Field K] :
    (qFactorSeries (fun n ↦ (2 : K) ^ (n - 1)))⁻¹ = (1 - 2 • X) * (1 - X)⁻¹ := by
  rw [inv_qFactorSeries_composition]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
    (inv_composition_candidate_mul_one_sub_X K)

/-- Exact evaluation of `recipPartitionCoeff (fun n ↦ (2 : K) ^ (n - 1)) k`:
equals `1` for `k = 0` and `-1` for `k ≥ 1`. -/
theorem recipPartitionCoeff_composition {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    recipPartitionCoeff (fun n ↦ (2 : K) ^ (n - 1)) k = if k = 0 then (1 : K) else -1 := by
  rw [← coeff_inv_qFactorSeries, inv_qFactorSeries_composition, coeff_mk]

/-- Composition-cardinality form of `recipPartitionCoeff` for `Fintype.card (Composition n)`. -/
theorem recipPartitionCoeff_composition_card {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    recipPartitionCoeff (fun n ↦ (Fintype.card (Composition n) : K)) k =
      if k = 0 then (1 : K) else -1 := by
  rw [recipPartitionCoeff_congr fun i _ _ ↦ card_composition_natCast K i,
    recipPartitionCoeff_composition]

/-- Counterexample for the shifted denominator $1 + 2X + 4X^2 + 8X^3 + \cdots$ printed on the
intermediate proof line: its formal reciprocal is $1 - 2X$, whose degree-$1$ coefficient is $-2$,
whereas the reciprocal of the composition generating series $1 + \sum_{n=1}^{\infty} 2^{n-1} X^n$
has degree-$1$ coefficient $-1$. -/
theorem example_five_one_recipr_denominator_counterexample (K : Type*) [Field K] [CharZero K] :
    (mk fun n : ℕ ↦ (2 : K) ^ n)⁻¹ = 1 - 2 • X ∧
      coeff 1 (mk fun n : ℕ ↦ (2 : K) ^ n)⁻¹ = -2 ∧
      coeff 1 (qFactorSeries fun n : ℕ ↦ (2 : K) ^ (n - 1))⁻¹ = -1 ∧
      coeff 1 (mk fun n : ℕ ↦ (2 : K) ^ n)⁻¹ ≠
        coeff 1 (qFactorSeries fun n : ℕ ↦ (2 : K) ^ (n - 1))⁻¹ := by
  have hgeom : (1 - 2 • X : K⟦X⟧) * mk (fun n : ℕ ↦ (2 : K) ^ n) = 1 := by
    ext n
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_nsmul]
    rcases n with _ | m
    · simp
    · simp only [coeff_mk, coeff_succ_X_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        nsmul_eq_mul, Nat.cast_ofNat, pow_succ']
      ring
  have hinv : (mk fun n : ℕ ↦ (2 : K) ^ n)⁻¹ = 1 - 2 • X :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr hgeom).symm
  have hc1 : coeff 1 (mk fun n : ℕ ↦ (2 : K) ^ n)⁻¹ = -2 := by
    rw [hinv, map_sub, coeff_one, ite_eq_right one_ne_zero, zero_sub, map_nsmul, coeff_X,
      ite_eq_left rfl, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hc2 : coeff 1 (qFactorSeries fun n : ℕ ↦ (2 : K) ^ (n - 1))⁻¹ = -1 := by
    rw [inv_qFactorSeries_composition, coeff_mk, ite_eq_right one_ne_zero]
  refine ⟨hinv, hc1, hc2, ?_⟩
  rw [hc1, hc2]
  norm_num

/-- Closed-form logarithmic partition identity for compositions, valid for all `d : ℕ`
(including `d = 0`, where both sides equal `0`):
$$d \sum_{\lambda \vdash d} \frac{(-1)^{\ell(\lambda) - 1} (\ell(\lambda) - 1)!\,
\prod_{i=1}^d (2^{i-1})^{m_i(\lambda)}}{\prod_{i=1}^d m_i(\lambda)!} = 2^d - 1.$$ -/
theorem sum_logPartitionCoeff_compositions {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d : K) * ∑ p : d.Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 d, ((2 : K) ^ (i - 1)) ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) = (2 : K) ^ d - 1 := by
  rcases d with _ | m
  · simp
  · rw [lemma_four_one (fun n ↦ (2 : K) ^ (n - 1)) (m + 1)]
    simp_rw [← recipPartitionCoeff_def, recipPartitionCoeff_composition]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, ite_eq_left rfl,
      Nat.add_sub_cancel, mul_one]
    have hlow : ∑ j ∈ Finset.Icc 1 m, (j : K) * (2 : K) ^ (j - 1) *
        (if m + 1 - j = 0 then (1 : K) else -1) =
        -∑ j ∈ Finset.Icc 1 m, (j : K) * (2 : K) ^ (j - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [ite_eq_right (by omega), mul_neg_one]
    rw [hlow, sum_Icc_mul_two_pow]
    push_cast
    rw [pow_succ']
    ring

private lemma sum_logPartitionCoeff_compositions_card {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d : K) * ∑ p : d.Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 d, (Fintype.card (Composition i) : K) ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) = (2 : K) ^ d - 1 := by
  simpa only [card_composition_natCast] using sum_logPartitionCoeff_compositions (K := K) d

/-- Compact `logPartitionCoeff` form of the composition identity for all `d : ℕ`. -/
theorem mul_logPartitionCoeff_compositions {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d : K) * logPartitionCoeff (fun n ↦ (Fintype.card (Composition n) : K)) d =
      (2 : K) ^ d - 1 := by
  rw [logPartitionCoeff_def]
  exact sum_logPartitionCoeff_compositions_card d

/-- Exponent sequence $a_n$ (OEIS A059966) in the $q$-factorization of the composition generating
series:
$$a_n = \frac{1}{n} \sum_{d \mid n} \mu\left(\frac{n}{d}\right) (2^d - 1).$$ -/
@[expose] def compExponent {K : Type*} [Field K] (n : ℕ) : K :=
  (1 / (n : K)) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * ((2 : K) ^ d - 1)

/-- Unapplied functional definition lemma for `compExponent`. -/
theorem compExponent_def {K : Type*} [Field K] :
    (compExponent : ℕ → K) = fun (n : ℕ) ↦
      (1 / (n : K)) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : K) * ((2 : K) ^ d - 1) := rfl

/-- Applied evaluation lemma for `compExponent`. -/
theorem compExponent_apply {K : Type*} [Field K] (n : ℕ) :
    (compExponent n : K) =
      (1 / (n : K)) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : K) * ((2 : K) ^ d - 1) := rfl

/-- Value `compExponent 0 = 0` by totalized division by `0`. -/
@[simp, grind =]
theorem compExponent_zero {K : Type*} [Field K] : (compExponent 0 : K) = 0 := by
  rw [compExponent_apply]
  simp

/-- Value `compExponent 1 = 1`. -/
@[simp, grind =]
theorem compExponent_one {K : Type*} [Field K] : (compExponent 1 : K) = 1 := by
  rw [compExponent_apply, show (1 : ℕ).divisors = {1} by decide]
  norm_num [ArithmeticFunction.moebius_apply_one]

/-- Base change along a field homomorphism commutes with `compExponent`. -/
@[simp]
theorem map_compExponent {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ) :
    φ (compExponent n) = compExponent n := by
  rw [compExponent_apply, compExponent_apply, map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_mul, map_intCast, map_sub, map_pow, map_ofNat, map_one]

/-- Cleared-denominator divisor-sum formula for `compExponent` at $n \ge 1$. -/
theorem mul_compExponent {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * compExponent n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * ((2 : K) ^ d - 1) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [compExponent_apply, one_div, mul_inv_cancel_left₀ hn0]

/-- Derivation of the composition $q$-factorization exponents from the explicit Möbius--partition
exponent formula: if $1 + \sum_{n=1}^{\infty} c(n) X^n = \prod_{n=1}^{\infty} (1 - X^n)^{-a_n}$,
then for all $n \ge 1$,
$$a_n = \frac{1}{n} \sum_{d \mid n} \mu\left(\frac{n}{d}\right) (2^d - 1).$$ -/
theorem composition_exponents_from_thm2 {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (h : qFactorSeries (fun n ↦ (Fintype.card (Composition n) : K)) = qProdSeries a)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * ((2 : K) ^ d - 1) := by
  rw [theorem_two h hn]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_assoc, sum_logPartitionCoeff_compositions_card]

/-- `mk` generating-series variant of `composition_exponents_from_thm2`, returning
`a n = compExponent n` for $n \ge 1$. -/
theorem composition_exponents_from_thm2_of_mk {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (h : mk (fun n ↦ (Fintype.card (Composition n) : K)) = qProdSeries a)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = compExponent n := by
  rw [← qFactorSeries_composition_eq_mk] at h
  rw [compExponent_apply]
  exact composition_exponents_from_thm2 h hn

/-- Unconditional $q$-factorization for integer compositions:
$$1 + \sum_{n=1}^{\infty} c(n) X^n = \prod_{n=1}^{\infty} \frac{1}{(1 - X^n)^{a_n}}$$
with $a_n = \mathrm{compExponent}(n)$. -/
theorem composition_qFactorSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    qFactorSeries (fun n ↦ (Fintype.card (Composition n) : K)) = qProdSeries compExponent :=
  qFactorSeries_eq_qProdSeries_of_mul_logPartitionCoeff
    (fun d _ ↦ mul_logPartitionCoeff_compositions d)
    (fun n _ ↦ compExponent_apply n)

/-- Unconditional $q$-factorization in `mk` form for integer compositions. -/
theorem compositionSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    mk (fun n ↦ (Fintype.card (Composition n) : K)) = qProdSeries compExponent := by
  rw [← qFactorSeries_composition_eq_mk]
  exact composition_qFactorSeries_eq_qProdSeries K

/-- Value `compExponent 2 = 1` (OEIS A059966). -/
theorem compExponent_two {K : Type*} [Field K] [CharZero K] : (compExponent 2 : K) = 1 := by
  rw [compExponent_apply, show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one]

/-- Value `compExponent 3 = 2` (OEIS A059966). -/
theorem compExponent_three {K : Type*} [Field K] [CharZero K] : (compExponent 3 : K) = 2 := by
  rw [compExponent_apply, show (3 : ℕ).divisors = {1, 3} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_one]

/-- Value `compExponent 4 = 3` (OEIS A059966). -/
theorem compExponent_four {K : Type*} [Field K] [CharZero K] : (compExponent 4 : K) = 3 := by
  rw [compExponent_apply, show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4)]
  norm_num [moebius_four, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one]

/-- Initial terms $(1, 1, 2, 3)$ of the composition exponent sequence (OEIS A059966) for
$n = 1, 2, 3, 4$. -/
theorem oeis_A059966_values (K : Type*) [Field K] [CharZero K] :
    (compExponent 1 : K) = 1 ∧ (compExponent 2 : K) = 1 ∧
      (compExponent 3 : K) = 2 ∧ (compExponent 4 : K) = 3 :=
  ⟨compExponent_one, compExponent_two, compExponent_three, compExponent_four⟩

end CompositionApplication

/-! ### Example 5.2: Fibonacci and Lucas numbers and OEIS A006206 -/

section FibonacciApplication

/-- `qFactorSeries` of the shifted Fibonacci sequence `n ↦ Nat.fib (n + 1)` equals `mk` of the
same sequence because `Nat.fib 1 = 1`. -/
theorem qFactorSeries_fibSucc_eq_mk (K : Type*) [Semiring K] :
    qFactorSeries (fun n ↦ (Nat.fib (n + 1) : K)) = mk fun n ↦ (Nat.fib (n + 1) : K) := by
  ext n
  rcases n with _ | m <;> simp

/-- Polynomial-relation form of the shifted Fibonacci generating series:
`(\sum_{n=0}^{\infty} F_{n+1} X^n)(1 - X - X^2) = 1`. -/
theorem fibSuccSeries_mul_one_sub_X_sub_X_sq (K : Type*) [Ring K] :
    mk (fun n ↦ (Nat.fib (n + 1) : K)) * (1 - X - X ^ 2) = 1 := by
  ext n
  have hX1 : (mk fun n ↦ (Nat.fib (n + 1) : K)) * X = X * mk fun n ↦ (Nat.fib (n + 1) : K) :=
    (PowerSeries.commute_X _).eq
  have hX2 : (mk fun n ↦ (Nat.fib (n + 1) : K)) * X ^ 2 =
      X * (X * mk fun n ↦ (Nat.fib (n + 1) : K)) := by
    rw [pow_two, ← mul_assoc, hX1, mul_assoc, hX1]
  rw [mul_sub, mul_sub, mul_one, hX1, hX2, map_sub, map_sub]
  rcases n with _ | _ | m
  · simp
  · simp [coeff_succ_X_mul]
  · simp only [coeff_mk, coeff_succ_X_mul, coeff_one,
      ite_eq_right (by omega : m + 1 + 1 ≠ 0)]
    have hfib : (Nat.fib (m + 1 + 1 + 1) : K) =
        Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := by
      have hnat : Nat.fib (m + 1 + 1 + 1) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) :=
        Nat.fib_add_two (n := m + 1)
      simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → K) hnat
    rw [hfib]
    abel

/-- Rational generating-series identity $\sum_{n=0}^{\infty} F_{n+1} X^n = (1 - X - X^2)^{-1}$
over any field `K`. -/
theorem fibSuccSeries_eq_inv_one_sub_X_sub_X_sq (K : Type*) [Field K] :
    mk (fun n ↦ (Nat.fib (n + 1) : K)) = (1 - X - X ^ 2)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (fibSuccSeries_mul_one_sub_X_sub_X_sq K)

/-- Exact reciprocal series identity for the shifted Fibonacci generating series:
$\left(1 + \sum_{n=1}^{\infty} F_{n+1} X^n\right)^{-1} = 1 - X - X^2$. -/
theorem inv_qFactorSeries_fibSucc (K : Type*) [Field K] :
    (qFactorSeries (fun n ↦ (Nat.fib (n + 1) : K)))⁻¹ = 1 - X - X ^ 2 := by
  symm
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [qFactorSeries_fibSucc_eq_mk, mul_comm]
  exact fibSuccSeries_mul_one_sub_X_sub_X_sq K

private lemma inv_fibSuccSeries_eq (K : Type*) [Field K] :
    (mk fun n ↦ (Nat.fib (n + 1) : K))⁻¹ = 1 - X - X ^ 2 := by
  rw [← qFactorSeries_fibSucc_eq_mk, inv_qFactorSeries_fibSucc]

/-- Exact evaluation of `recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) k`:
equals `1` at `k = 0`, `-1` at `k = 1, 2`, and `0` for `k ≥ 3`. -/
theorem recipPartitionCoeff_fibSucc {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) k =
      if k = 0 then (1 : K) else if k = 1 ∨ k = 2 then -1 else 0 := by
  rw [← coeff_inv_qFactorSeries, inv_qFactorSeries_fibSucc]
  rcases k with _ | _ | _ | m
  · simp
  · simp
  · simp [coeff_X]
  · simp [coeff_X, coeff_X_pow]

/-- Degree-zero value `recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 0 = 1`. -/
theorem recipPartitionCoeff_fibSucc_zero {K : Type*} [Field K] :
    recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 0 = 1 := by
  simp

/-- Degree-one value `recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 1 = -1`. -/
theorem recipPartitionCoeff_fibSucc_one {K : Type*} [Field K] :
    recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 1 = -1 := by
  simp

/-- Degree-two value `recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 2 = -1`. -/
theorem recipPartitionCoeff_fibSucc_two {K : Type*} [Field K] [CharZero K] :
    recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) 2 = -1 := by
  rw [recipPartitionCoeff_two]
  norm_num [show Nat.fib 3 = 2 by decide]

/-- Vanishing of `recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) k` for all `k ≥ 3`. -/
theorem recipPartitionCoeff_fibSucc_of_three_le {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 3 ≤ k) :
    recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) k = 0 := by
  rw [recipPartitionCoeff_fibSucc, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Closed-form logarithmic partition identity for shifted Fibonacci numbers, valid for all
$d \ge 1$:
$$d \sum_{\lambda \vdash d} \frac{(-1)^{\ell(\lambda) - 1} (\ell(\lambda) - 1)!\,
\prod_{i=1}^d F_{i+1}^{m_i(\lambda)}}{\prod_{i=1}^d m_i(\lambda)!} = L_d.$$ -/
theorem sum_logPartitionCoeff_fib {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) :
    (d : K) * ∑ p : d.Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 d, (Nat.fib (i + 1) : K) ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) = (Nat.lucas d : K) := by
  rcases d with _ | _ | _ | m
  · omega
  · rw [← logPartitionCoeff_def, logPartitionCoeff_one]
    simp
  · rw [← logPartitionCoeff_def, logPartitionCoeff_two, Nat.lucas_two]
    norm_num [show Nat.fib 3 = 2 by decide]
  · rw [lemma_four_one (fun n ↦ (Nat.fib (n + 1) : K)) (m + 3)]
    simp_rw [← recipPartitionCoeff_def]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hlow : ∑ j ∈ Finset.Icc 1 m, (j : K) * (Nat.fib (j + 1) : K) *
        recipPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) (m + 3 - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [recipPartitionCoeff_fibSucc_of_three_le (by omega), mul_zero]
    rw [hlow, zero_add, Nat.sub_self, show m + 3 - (m + 2) = 1 by omega,
      show m + 3 - (m + 1) = 2 by omega, recipPartitionCoeff_fibSucc_zero,
      recipPartitionCoeff_fibSucc_one, recipPartitionCoeff_fibSucc_two]
    have hfib4 : (Nat.fib (m + 4) : K) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
      exact_mod_cast Nat.fib_add_two (n := m + 2)
    have hluc : (Nat.lucas (m + 3) : K) = Nat.fib (m + 2) + Nat.fib (m + 4) := by
      exact_mod_cast Nat.lucas_succ_eq_fib_add_fib_add_two (m + 2)
    push_cast
    rw [show m + 3 + 1 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, hluc, hfib4]
    ring

/-- Compact `logPartitionCoeff` form of the Fibonacci--Lucas identity for all $d \ge 1$. -/
theorem mul_logPartitionCoeff_fib {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) :
    (d : K) * logPartitionCoeff (fun n ↦ (Nat.fib (n + 1) : K)) d = (Nat.lucas d : K) := by
  rw [logPartitionCoeff_def]
  exact sum_logPartitionCoeff_fib hd

/-- Boundary failure at $d = 0$: the left-hand side of the Fibonacci logarithmic partition sum
vanishes at $d = 0$, whereas `Nat.lucas 0 = 2`. -/
theorem sum_logPartitionCoeff_fib_zero_ne (K : Type*) [Field K] [CharZero K] :
    ((0 : ℕ) : K) * ∑ p : (0 : ℕ).Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 0, (Nat.fib (i + 1) : K) ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 0, ((p.parts.count i).factorial : K) ≠ (Nat.lucas 0 : K) := by
  simp

/-- Exponent sequence $a_n$ (OEIS A006206) in the $q$-factorization of the shifted Fibonacci
generating series:
$$a_n = \frac{1}{n} \sum_{d \mid n} \mu\left(\frac{n}{d}\right) L_d.$$ -/
@[expose] def fibExponent {K : Type*} [Field K] (n : ℕ) : K :=
  (1 / (n : K)) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * (Nat.lucas d : K)

/-- Unapplied functional definition lemma for `fibExponent`. -/
theorem fibExponent_def {K : Type*} [Field K] :
    (fibExponent : ℕ → K) = fun (n : ℕ) ↦
      (1 / (n : K)) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : K) * (Nat.lucas d : K) := rfl

/-- Applied evaluation lemma for `fibExponent`. -/
theorem fibExponent_apply {K : Type*} [Field K] (n : ℕ) :
    (fibExponent n : K) =
      (1 / (n : K)) * ∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : K) * (Nat.lucas d : K) := rfl

/-- Value `fibExponent 0 = 0` by totalized division by `0`. -/
@[simp, grind =]
theorem fibExponent_zero {K : Type*} [Field K] : (fibExponent 0 : K) = 0 := by
  rw [fibExponent_apply]
  simp

/-- Value `fibExponent 1 = 1`. -/
@[simp, grind =]
theorem fibExponent_one {K : Type*} [Field K] : (fibExponent 1 : K) = 1 := by
  rw [fibExponent_apply, show (1 : ℕ).divisors = {1} by decide]
  norm_num [ArithmeticFunction.moebius_apply_one]

/-- Base change along a field homomorphism commutes with `fibExponent`. -/
@[simp]
theorem map_fibExponent {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ) :
    φ (fibExponent n) = fibExponent n := by
  rw [fibExponent_apply, fibExponent_apply, map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- Cleared-denominator divisor-sum formula for `fibExponent` at $n \ge 1$. -/
theorem mul_fibExponent {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (n : K) * fibExponent n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * (Nat.lucas d : K) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [fibExponent_apply, one_div, mul_inv_cancel_left₀ hn0]

/-- Derivation of the shifted Fibonacci $q$-factorization exponents from the explicit
Möbius--partition exponent formula: if
$1 + \sum_{n=1}^{\infty} F_{n+1} X^n = \prod_{n=1}^{\infty} (1 - X^n)^{-a_n}$, then for all
$n \ge 1$,
$$a_n = \frac{1}{n} \sum_{d \mid n} \mu\left(\frac{n}{d}\right) L_d.$$ -/
theorem fib_exponents_from_thm2 {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (h : qFactorSeries (fun n ↦ (Nat.fib (n + 1) : K)) = qProdSeries a)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = (1 / (n : K)) * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n / d) : K) * (Nat.lucas d : K) := by
  rw [theorem_two h hn]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [mul_assoc, sum_logPartitionCoeff_fib (Nat.pos_of_mem_divisors hd)]

/-- `mk` generating-series variant of `fib_exponents_from_thm2`, returning `a n = fibExponent n`
for $n \ge 1$. -/
theorem fib_exponents_from_thm2_of_mk {K : Type*} [Field K] [CharZero K] {a : ℕ → K}
    (h : mk (fun n ↦ (Nat.fib (n + 1) : K)) = qProdSeries a)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = fibExponent n := by
  rw [← qFactorSeries_fibSucc_eq_mk] at h
  rw [fibExponent_apply]
  exact fib_exponents_from_thm2 h hn

/-- Unconditional $q$-factorization for shifted Fibonacci numbers:
$$1 + \sum_{n=1}^{\infty} F_{n+1} X^n = \prod_{n=1}^{\infty} \frac{1}{(1 - X^n)^{a_n}}$$
with $a_n = \mathrm{fibExponent}(n)$. -/
theorem fib_qFactorSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    qFactorSeries (fun n ↦ (Nat.fib (n + 1) : K)) = qProdSeries fibExponent :=
  qFactorSeries_eq_qProdSeries_of_mul_logPartitionCoeff
    (fun _ hd ↦ mul_logPartitionCoeff_fib hd)
    (fun n _ ↦ fibExponent_apply n)

/-- Unconditional $q$-factorization in `mk` form for shifted Fibonacci numbers. -/
theorem fibSuccSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    mk (fun n ↦ (Nat.fib (n + 1) : K)) = qProdSeries fibExponent := by
  rw [← qFactorSeries_fibSucc_eq_mk]
  exact fib_qFactorSeries_eq_qProdSeries K

/-- Value `fibExponent 2 = 1` (OEIS A006206). -/
theorem fibExponent_two {K : Type*} [Field K] [CharZero K] : (fibExponent 2 : K) = 1 := by
  rw [fibExponent_apply, show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, Nat.lucas_two]

/-- Value `fibExponent 3 = 1` (OEIS A006206). -/
theorem fibExponent_three {K : Type*} [Field K] [CharZero K] : (fibExponent 3 : K) = 1 := by
  have hL3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
  rw [fibExponent_apply, show (3 : ℕ).divisors = {1, 3} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_one, hL3]

/-- Value `fibExponent 4 = 1` (OEIS A006206). -/
theorem fibExponent_four {K : Type*} [Field K] [CharZero K] : (fibExponent 4 : K) = 1 := by
  have hL4 : Nat.lucas 4 = 7 := by
    have hL3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
    rw [show (4 : ℕ) = 2 + 2 by norm_num, Nat.lucas_add_two, Nat.lucas_two, hL3]
  rw [fibExponent_apply, show (4 : ℕ).divisors = {1, 2, 4} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
    Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 4)]
  norm_num [moebius_four, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, Nat.lucas_two, hL4]

/-- Value `fibExponent 5 = 2` (OEIS A006206). -/
theorem fibExponent_five {K : Type*} [Field K] [CharZero K] : (fibExponent 5 : K) = 2 := by
  have hL5 : Nat.lucas 5 = 11 := by
    have hL3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
    have hL4 : Nat.lucas 4 = 7 := by
      rw [show (4 : ℕ) = 2 + 2 by norm_num, Nat.lucas_add_two, Nat.lucas_two, hL3]
    rw [show (5 : ℕ) = 3 + 2 by norm_num, Nat.lucas_add_two, hL3, hL4]
  rw [fibExponent_apply, show (5 : ℕ).divisors = {1, 5} by decide,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 5)]
  norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_five,
    ArithmeticFunction.moebius_apply_one, hL5]

/-- Value `fibExponent 6 = 2` (OEIS A006206). -/
theorem fibExponent_six {K : Type*} [Field K] [CharZero K] : (fibExponent 6 : K) = 2 := by
  have hL6 : Nat.lucas 6 = 18 := by
    have hL3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
    have hL4 : Nat.lucas 4 = 7 := by
      rw [show (4 : ℕ) = 2 + 2 by norm_num, Nat.lucas_add_two, Nat.lucas_two, hL3]
    have hL5 : Nat.lucas 5 = 11 := by
      rw [show (5 : ℕ) = 3 + 2 by norm_num, Nat.lucas_add_two, hL3, hL4]
    rw [show (6 : ℕ) = 4 + 2 by norm_num, Nat.lucas_add_two, hL4, hL5]
  have hL3 : Nat.lucas 3 = 4 := by simp [Nat.lucas_add_two]
  rw [fibExponent_apply, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 6)]
  norm_num [moebius_six, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one, Nat.lucas_two, hL3, hL6]

/-- Initial terms $(1, 1, 1, 1, 2, 2)$ of the Fibonacci exponent sequence (OEIS A006206) for
$n = 1, \dots, 6$. -/
theorem oeis_A006206_values (K : Type*) [Field K] [CharZero K] :
    (fibExponent 1 : K) = 1 ∧ (fibExponent 2 : K) = 1 ∧ (fibExponent 3 : K) = 1 ∧
      (fibExponent 4 : K) = 1 ∧ (fibExponent 5 : K) = 2 ∧ (fibExponent 6 : K) = 2 :=
  ⟨fibExponent_one, fibExponent_two, fibExponent_three, fibExponent_four, fibExponent_five,
    fibExponent_six⟩

end FibonacciApplication

/-! ### Non-vacuity and concrete rational witness -/

section Witness

/-- Concrete verification over $\mathbb{Q}$ checking initial series coefficients and non-triviality
of both Section 5 $q$-factorizations. -/
theorem witness_section_five_rat :
    (coeff 0 (qProdSeries (compExponent (K := ℚ))) = 1 ∧
      coeff 1 (qProdSeries (compExponent (K := ℚ))) = 1 ∧
      coeff 2 (qProdSeries (compExponent (K := ℚ))) = 2 ∧
      coeff 3 (qProdSeries (compExponent (K := ℚ))) = 4 ∧
      coeff 4 (qProdSeries (compExponent (K := ℚ))) = 8) ∧
    (coeff 0 (qProdSeries (fibExponent (K := ℚ))) = 1 ∧
      coeff 1 (qProdSeries (fibExponent (K := ℚ))) = 1 ∧
      coeff 2 (qProdSeries (fibExponent (K := ℚ))) = 2 ∧
      coeff 3 (qProdSeries (fibExponent (K := ℚ))) = 3 ∧
      coeff 4 (qProdSeries (fibExponent (K := ℚ))) = 5 ∧
      coeff 5 (qProdSeries (fibExponent (K := ℚ))) = 8) ∧
    (qProdSeries (compExponent (K := ℚ)) ≠ 1 ∧
      qProdSeries (fibExponent (K := ℚ)) ≠ 1) := by
  have hcomp (n : ℕ) := congrArg (coeff n) (compositionSeries_eq_qProdSeries ℚ)
  have hfib (n : ℕ) := congrArg (coeff n) (fibSuccSeries_eq_qProdSeries ℚ)
  have hc : ∀ n, coeff n (qProdSeries (compExponent (K := ℚ))) = (2 : ℚ) ^ (n - 1) := fun n ↦ by
    rw [← hcomp n, coeff_mk, card_composition_natCast]
  have hf : ∀ n, coeff n (qProdSeries (fibExponent (K := ℚ))) = (Nat.fib (n + 1) : ℚ) :=
    fun n ↦ by rw [← hfib n, coeff_mk]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [hc 0]
  · simp [hc 1]
  · norm_num [hc 2]
  · norm_num [hc 3]
  · norm_num [hc 4]
  · simp [hf 0]
  · simp [hf 1]
  · norm_num [hf 2, show Nat.fib 3 = 2 by decide]
  · norm_num [hf 3, show Nat.fib 4 = 3 by decide]
  · norm_num [hf 4, show Nat.fib 5 = 5 by decide]
  · norm_num [hf 5, show Nat.fib 6 = 8 by decide]
  · intro h1
    have h1' := congrArg (coeff 1) h1
    rw [hc 1, coeff_one] at h1'
    norm_num at h1'
  · intro h1
    have h1' := congrArg (coeff 1) h1
    rw [hf 1, coeff_one] at h1'
    norm_num at h1'

end Witness

end Papers.arxiv_2501_18744
