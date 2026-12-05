module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Levent Kargın, Mümün Can,
   "Partial Deranged Bell Numbers and Their Combinatorial Properties", arXiv:2507.21643 (v1),
   https://arxiv.org/abs/2507.21643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_21643.PolynomialRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Deranged Bell Polynomials via Exponential Polynomials

This module formalizes the adjacent difference identities expressing the $r$-partial deranged Bell
polynomials in terms of Touchard and $r$-Touchard exponential polynomials, together with the
resulting Stirling and $r$-Stirling coefficient identities, following Section 3.1 of
`arXiv:2507.21643v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.21643».partialDerangedBellPolySeries_sub_succ_mul`,
  `Papers.«arxiv-2507.21643».partialDerangedBellPoly_sub_succ_mul`,
  `Papers.«arxiv-2507.21643».eval_partialDerangedBellPoly_sub_succ_mul`: adjacent difference
  identity in terms of Touchard polynomials evaluated at `-y`.
- `Papers.«arxiv-2507.21643».factorial_mul_partialDerangedBellPoly_sub_succ_mul`,
  `Papers.«arxiv-2507.21643».factorial_mul_eval_partialDerangedBellPoly_sub_succ_mul`,
  `Papers.«arxiv-2507.21643».eval_partialDerangedBellPoly_sub_succ_mul_eq_rTouchard`: alternating
  $r$-Touchard expansion.
- `Papers.«arxiv-2507.21643».cor5_first`,
  `Papers.«arxiv-2507.21643».cor5_second`,
  `Papers.«arxiv-2507.21643».counterexample_cor5_second_printed`: extracted Stirling and Broder
  $r$-Stirling coefficient identities and the `(r - 1)!` scaling counterexample.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 3.1, Theorem 7 (`\label{eq:D}`, `DKC-.tex` L743–776):
  `partialDerangedBellPolySeries_sub_succ_mul`, `partialDerangedBellPoly_sub_succ_mul`,
  `eval_partialDerangedBellPoly_sub_succ_mul`.
- Section 3.1, Corollary 2 (`\label{eq:E}`, `DKC-.tex` L782–789):
  `factorial_mul_partialDerangedBellPoly_sub_succ_mul`,
  `factorial_mul_eval_partialDerangedBellPoly_sub_succ_mul`,
  `eval_partialDerangedBellPoly_sub_succ_mul_eq_rTouchard`.
- Section 3.1, Corollary 3 (`\label{cor5}`, `DKC-.tex` L795–807): `cor5_first`, `cor5_second`,
  `counterexample_cor5_second_printed`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset
open Polynomial

private lemma eval_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (y : R) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]


/-! ### Touchard and $r$-Touchard adjacent difference identities -/

/-- Formal generating-series identity for the adjacent difference
`partialDerangedBellPolySeries R r y - (r + 1) • partialDerangedBellPolySeries R (r + 1) y`. -/
theorem partialDerangedBellPolySeries_sub_succ_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (y : R) :
    partialDerangedBellPolySeries R r y -
        ((r + 1 : ℕ) : R) • partialDerangedBellPolySeries R (r + 1) y =
      PowerSeries.C (y ^ r) * PowerSeries.stirlingSecondPow R r *
        PowerSeries.touchardSeries R (-y) := by
  let u : PowerSeries R := PowerSeries.C y * (PowerSeries.exp R - 1)
  have hu_unit : IsUnit (1 - u) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [u]
  have h1 := one_sub_mul_partialDerangedBellPolySeries R r y
  have h2 := one_sub_mul_partialDerangedBellPolySeries R (r + 1) y
  have hscale :
      ((r + 1 : ℕ) : R) • (algebraMap ℚ R (1 / ((r + 1).factorial : ℚ)) •
          u ^ (r + 1) * PowerSeries.touchardSeries R (-y)) =
        algebraMap ℚ R (1 / (r.factorial : ℚ)) •
          u ^ (r + 1) * PowerSeries.touchardSeries R (-y) := by
    rw [smul_mul_assoc, smul_smul, ← map_natCast (algebraMap ℚ R) (r + 1), ← map_mul]
    have hfac : ((r + 1 : ℕ) : ℚ) * (1 / ((r + 1).factorial : ℚ)) = 1 / (r.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp [hr1, hrf]
    rw [hfac, smul_mul_assoc]
  have hdiff :
      (1 - u) * (partialDerangedBellPolySeries R r y -
          ((r + 1 : ℕ) : R) • partialDerangedBellPolySeries R (r + 1) y) =
        (1 - u) * (PowerSeries.C (y ^ r) * PowerSeries.stirlingSecondPow R r *
          PowerSeries.touchardSeries R (-y)) := by
    have hmul2 : (1 - u) * (((r + 1 : ℕ) : R) • partialDerangedBellPolySeries R (r + 1) y) =
        algebraMap ℚ R (1 / (r.factorial : ℚ)) •
          u ^ (r + 1) * PowerSeries.touchardSeries R (-y) := by
      rw [mul_smul_comm, h2, hscale]
    rw [mul_sub, h1, hmul2]
    have hur : algebraMap ℚ R (1 / (r.factorial : ℚ)) • u ^ r =
        PowerSeries.C (y ^ r) * PowerSeries.stirlingSecondPow R r := by
      simp only [u, mul_pow, ← map_pow,
        PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
        PowerSeries.smul_eq_C_mul]
      ring
    have hur1 : algebraMap ℚ R (1 / (r.factorial : ℚ)) • u ^ (r + 1) =
        u * (PowerSeries.C (y ^ r) * PowerSeries.stirlingSecondPow R r) := by
      rw [pow_succ', ← mul_smul_comm, hur]
    rw [hur, hur1]
    ring
  exact hu_unit.mul_left_cancel hdiff

private lemma eval_partialDerangedBellPoly_sub_succ_mul_rat (n r : ℕ) (y : ℚ) :
    (partialDerangedBellPoly ℚ n r).eval y -
        ((r + 1 : ℕ) : ℚ) * (partialDerangedBellPoly ℚ n (r + 1)).eval y =
      y ^ r * ∑ k ∈ Finset.Icc r n,
        (n.choose k : ℚ) * (k.stirlingSecond r : ℚ) *
          (Polynomial.touchardPoly ℚ (n - k)).eval (-y) := by
  have hser := congr_arg (PowerSeries.coeff n)
    (partialDerangedBellPolySeries_sub_succ_mul ℚ r y)
  rw [map_sub, coeff_partialDerangedBellPolySeries, PowerSeries.coeff_smul,
    coeff_partialDerangedBellPolySeries, smul_eq_mul, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul] at hser
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hser
  have hsum :
      (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.stirlingSecondPow ℚ r) *
            PowerSeries.coeff p.2 (PowerSeries.touchardSeries ℚ (-y))) =
        ((n.factorial : ℚ)⁻¹) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * (k.stirlingSecond r : ℚ) *
            (Polynomial.touchardPoly ℚ (n - k)).eval (-y) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.stirlingSecondPow ℚ r) *
        PowerSeries.coeff b (PowerSeries.touchardSeries ℚ (-y))) n]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_touchardSeries]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hchoose_fac : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hk0, hnk0, hn0]
    rw [← hchoose_fac]
    ring
  have htrim :
      (∑ k ∈ Finset.Icc r n,
          (n.choose k : ℚ) * (k.stirlingSecond r : ℚ) *
            (Polynomial.touchardPoly ℚ (n - k)).eval (-y)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * (k.stirlingSecond r : ℚ) *
            (Polynomial.touchardPoly ℚ (n - k)).eval (-y) := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : k < r := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  rw [hsum, ← htrim] at hser
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congr_arg (fun z : ℚ ↦ (n.factorial : ℚ) * z) hser
  linear_combination (norm := ring) hmul -
    ((partialDerangedBellPoly ℚ n r).eval y -
      ((r + 1 : ℕ) : ℚ) * (partialDerangedBellPoly ℚ n (r + 1)).eval y) *
      (mul_inv_cancel₀ hn0) +
    y ^ r * (∑ k ∈ Finset.Icc r n,
      (n.choose k : ℚ) * (k.stirlingSecond r : ℚ) *
        (Polynomial.touchardPoly ℚ (n - k)).eval (-y)) * (mul_inv_cancel₀ hn0)

/-- Polynomial adjacent difference formula expressing
`partialDerangedBellPoly R n r - (r + 1) * partialDerangedBellPoly R n (r + 1)` in terms of
Touchard polynomials composed with `-X` over any commutative ring `R`. -/
theorem partialDerangedBellPoly_sub_succ_mul (R : Type*) [CommRing R] (n r : ℕ) :
    partialDerangedBellPoly R n r -
        Polynomial.C ((r + 1 : ℕ) : R) * partialDerangedBellPoly R n (r + 1) =
      Polynomial.X ^ r *
        ∑ k ∈ Finset.Icc r n,
          Polynomial.C ((n.choose k * k.stirlingSecond r : ℕ) : R) *
            (Polynomial.touchardPoly R (n - k)).comp (-Polynomial.X) := by
  have hrat :
      partialDerangedBellPoly ℚ n r -
          Polynomial.C ((r + 1 : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (r + 1) =
        Polynomial.X ^ r *
          ∑ k ∈ Finset.Icc r n,
            Polynomial.C ((n.choose k * k.stirlingSecond r : ℕ) : ℚ) *
              (Polynomial.touchardPoly ℚ (n - k)).comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro y
    rw [eval_sub, eval_mul, eval_C, eval_mul, eval_X_pow, eval_sum_poly,
      eval_partialDerangedBellPoly_sub_succ_mul_rat]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X, Nat.cast_mul, mul_assoc]
  have hint :
      partialDerangedBellPoly ℤ n r -
          Polynomial.C ((r + 1 : ℕ) : ℤ) * partialDerangedBellPoly ℤ n (r + 1) =
        Polynomial.X ^ r *
          ∑ k ∈ Finset.Icc r n,
            Polynomial.C ((n.choose k * k.stirlingSecond r : ℕ) : ℤ) *
              (Polynomial.touchardPoly ℤ (n - k)).comp (-Polynomial.X) := by
    ext j
    apply Int.cast_injective (α := ℚ)
    have hj := congr_arg (fun p : Polynomial ℚ ↦ p.coeff j) hrat
    have hmapL :
        (partialDerangedBellPoly ℤ n r -
            Polynomial.C ((r + 1 : ℕ) : ℤ) * partialDerangedBellPoly ℤ n (r + 1)).map
          (Int.castRingHom ℚ) =
          partialDerangedBellPoly ℚ n r -
            Polynomial.C ((r + 1 : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (r + 1) := by
      simp [Polynomial.map_sub, Polynomial.map_mul]
    have hmapR :
        (Polynomial.X ^ r *
            ∑ k ∈ Finset.Icc r n,
              Polynomial.C ((n.choose k * k.stirlingSecond r : ℕ) : ℤ) *
                (Polynomial.touchardPoly ℤ (n - k)).comp (-Polynomial.X)).map
          (Int.castRingHom ℚ) =
          Polynomial.X ^ r *
            ∑ k ∈ Finset.Icc r n,
              Polynomial.C ((n.choose k * k.stirlingSecond r : ℕ) : ℚ) *
                (Polynomial.touchardPoly ℚ (n - k)).comp (-Polynomial.X) := by
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_comp,
        Polynomial.map_neg]
    rw [← hmapL, ← hmapR, coeff_map, coeff_map] at hj
    exact hj
  have hR := congr_arg (Polynomial.map (Int.castRingHom R)) hint
  simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_comp, Polynomial.map_neg] using hR

/-- Pointwise adjacent difference formula expressing
`\tilde{w}_{n, r}(y) - (r + 1) \tilde{w}_{n, r + 1}(y)` in terms of Touchard polynomials over any
commutative ring `R`. -/
theorem eval_partialDerangedBellPoly_sub_succ_mul {R : Type*} [CommRing R]
    (n r : ℕ) (y : R) :
    (partialDerangedBellPoly R n r).eval y -
        ((r + 1 : ℕ) : R) * (partialDerangedBellPoly R n (r + 1)).eval y =
      y ^ r * ∑ k ∈ Finset.Icc r n,
        (n.choose k : R) * (k.stirlingSecond r : R) *
          (Polynomial.touchardPoly R (n - k)).eval (-y) := by
  have hpoly := congr_arg (Polynomial.eval y) (partialDerangedBellPoly_sub_succ_mul R n r)
  rw [eval_sub, eval_mul, eval_C, eval_mul, eval_X_pow, eval_sum_poly] at hpoly
  rw [hpoly]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X, Nat.cast_mul, mul_assoc]

/-- Division-free evaluation identity expressing
`r! (\tilde{w}_{n, r}(y) - (r + 1) \tilde{w}_{n, r + 1}(y))` as an alternating binomial sum of
$r$-Touchard polynomials over any commutative ring `R`. -/
theorem factorial_mul_eval_partialDerangedBellPoly_sub_succ_mul {R : Type*} [CommRing R]
    (n r : ℕ) (y : R) :
    (r.factorial : R) * ((partialDerangedBellPoly R n r).eval y -
        ((r + 1 : ℕ) : R) * (partialDerangedBellPoly R n (r + 1)).eval y) =
      y ^ r * ∑ i ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - i) * (r.choose i : R) * (Polynomial.rTouchardPoly R i n).eval (-y) := by
  rw [eval_partialDerangedBellPoly_sub_succ_mul]
  have htrim :
      (∑ k ∈ Finset.Icc r n,
          (n.choose k : R) * (k.stirlingSecond r : R) *
            (Polynomial.touchardPoly R (n - k)).eval (-y)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (k.stirlingSecond r : R) *
            (Polynomial.touchardPoly R (n - k)).eval (-y) := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : k < r := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  rw [htrim, ← mul_left_comm (y ^ r), Finset.mul_sum]
  have hstirling : ∀ k : ℕ,
      (r.factorial : R) * (k.stirlingSecond r : R) =
        ∑ i ∈ Finset.range (r + 1), (-1 : R) ^ (r - i) * (r.choose i : R) * (i : R) ^ k := by
    intro k
    have hz := congr_arg (Int.cast (R := R))
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum k r)
    push_cast at hz
    exact hz
  have hinner :
      (∑ k ∈ Finset.range (n + 1),
          (r.factorial : R) * ((n.choose k : R) * (k.stirlingSecond r : R) *
            (Polynomial.touchardPoly R (n - k)).eval (-y))) =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (r + 1),
          (-1 : R) ^ (r - i) * (r.choose i : R) *
            ((i : R) ^ k * (n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (r.factorial : R) * ((n.choose k : R) * (k.stirlingSecond r : R) *
        (Polynomial.touchardPoly R (n - k)).eval (-y)) =
        ((r.factorial : R) * (k.stirlingSecond r : R)) *
          ((n.choose k : R) * (Polynomial.touchardPoly R (n - k)).eval (-y)) := by ring
    rw [h1, hstirling k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hinner, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← Polynomial.eval_rTouchardPoly_eq_sum_eval_touchardPoly]

/-- Polynomial identity expressing
`r! (partialDerangedBellPoly R n r - (r + 1) * partialDerangedBellPoly R n (r + 1))` in terms of
$r$-Touchard polynomials composed with `-X` over any commutative ring `R`. -/
theorem factorial_mul_partialDerangedBellPoly_sub_succ_mul (R : Type*) [CommRing R] (n r : ℕ) :
    Polynomial.C (r.factorial : R) *
        (partialDerangedBellPoly R n r -
          Polynomial.C ((r + 1 : ℕ) : R) * partialDerangedBellPoly R n (r + 1)) =
      Polynomial.X ^ r *
        ∑ i ∈ Finset.range (r + 1),
          Polynomial.C ((-1 : R) ^ (r - i) * (r.choose i : R)) *
            (Polynomial.rTouchardPoly R i n).comp (-Polynomial.X) := by
  have hrat :
      Polynomial.C (r.factorial : ℚ) *
          (partialDerangedBellPoly ℚ n r -
            Polynomial.C ((r + 1 : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (r + 1)) =
        Polynomial.X ^ r *
          ∑ i ∈ Finset.range (r + 1),
            Polynomial.C ((-1 : ℚ) ^ (r - i) * (r.choose i : ℚ)) *
              (Polynomial.rTouchardPoly ℚ i n).comp (-Polynomial.X) := by
    apply Polynomial.funext
    intro y
    rw [eval_mul, eval_C, eval_sub, eval_mul, eval_C, eval_mul, eval_X_pow, eval_sum_poly,
      factorial_mul_eval_partialDerangedBellPoly_sub_succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X]
  have hint :
      Polynomial.C (r.factorial : ℤ) *
          (partialDerangedBellPoly ℤ n r -
            Polynomial.C ((r + 1 : ℕ) : ℤ) * partialDerangedBellPoly ℤ n (r + 1)) =
        Polynomial.X ^ r *
          ∑ i ∈ Finset.range (r + 1),
            Polynomial.C ((-1 : ℤ) ^ (r - i) * (r.choose i : ℤ)) *
              (Polynomial.rTouchardPoly ℤ i n).comp (-Polynomial.X) := by
    ext j
    apply Int.cast_injective (α := ℚ)
    have hj := congr_arg (fun p : Polynomial ℚ ↦ p.coeff j) hrat
    have hmapL :
        (Polynomial.C (r.factorial : ℤ) *
            (partialDerangedBellPoly ℤ n r -
              Polynomial.C ((r + 1 : ℕ) : ℤ) * partialDerangedBellPoly ℤ n (r + 1))).map
          (Int.castRingHom ℚ) =
          Polynomial.C (r.factorial : ℚ) *
            (partialDerangedBellPoly ℚ n r -
              Polynomial.C ((r + 1 : ℕ) : ℚ) * partialDerangedBellPoly ℚ n (r + 1)) := by
      simp [Polynomial.map_mul, Polynomial.map_sub]
    have hmapR :
        (Polynomial.X ^ r *
            ∑ i ∈ Finset.range (r + 1),
              Polynomial.C ((-1 : ℤ) ^ (r - i) * (r.choose i : ℤ)) *
                (Polynomial.rTouchardPoly ℤ i n).comp (-Polynomial.X)).map
          (Int.castRingHom ℚ) =
          Polynomial.X ^ r *
            ∑ i ∈ Finset.range (r + 1),
              Polynomial.C ((-1 : ℚ) ^ (r - i) * (r.choose i : ℚ)) *
                (Polynomial.rTouchardPoly ℚ i n).comp (-Polynomial.X) := by
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_comp,
        Polynomial.map_neg]
    rw [← hmapL, ← hmapR, coeff_map, coeff_map] at hj
    exact hj
  have hR := congr_arg (Polynomial.map (Int.castRingHom R)) hint
  simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum,
    Polynomial.map_comp, Polynomial.map_neg] using hR

/-- Pointwise alternating $r$-Touchard expansion of
`\tilde{w}_{n, r}(y) - (r + 1) \tilde{w}_{n, r + 1}(y)` over a characteristic-zero field `K`. -/
theorem eval_partialDerangedBellPoly_sub_succ_mul_eq_rTouchard {K : Type*} [Field K] [CharZero K]
    (n r : ℕ) (y : K) :
    (partialDerangedBellPoly K n r).eval y -
        ((r + 1 : ℕ) : K) * (partialDerangedBellPoly K n (r + 1)).eval y =
      y ^ r / (r.factorial : K) *
        ∑ i ∈ Finset.range (r + 1),
          (-1 : K) ^ (r - i) * (r.choose i : K) * (Polynomial.rTouchardPoly K i n).eval (-y) := by
  have hfac := factorial_mul_eval_partialDerangedBellPoly_sub_succ_mul (R := K) n r y
  have hr0 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hr0]
  linear_combination hfac

/-! ### Coefficient identities from the Touchard and $r$-Touchard expansions -/

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (d : ℕ) :
    (p.comp (-Polynomial.X)).coeff d = (-1 : R) ^ d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [add_comp, coeff_add, coeff_add, ihf, ihg, mul_add]
  | monomial m a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, coeff_C_mul, coeff_C_mul,
      show (-Polynomial.X : Polynomial R) = Polynomial.C (-1 : R) * Polynomial.X by simp,
      mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    split_ifs with hdm
    · subst hdm
      ring
    · ring

/-- First Stirling–rencontre coefficient identity extracted from the Touchard difference formula
for `1 ≤ r` and `r - 1 ≤ j`. -/
theorem cor5_first {n r j : ℕ} (hr : 1 ≤ r) (hj : r - 1 ≤ j) :
    (∑ k ∈ Finset.Icc (j - (r - 1)) n,
        (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
          (k.stirlingSecond (j - (r - 1)) : ℤ)) =
      (-1 : ℤ) ^ (j - (r - 1)) * (n.stirlingSecond j : ℤ) *
        ((Nat.rencontreNumber j (r - 1) : ℤ) - (r : ℤ) * (Nat.rencontreNumber j r : ℤ)) := by
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j)
    (partialDerangedBellPoly_sub_succ_mul ℤ n (r - 1))
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hj1 : (j - (r - 1)) + (r - 1) = j := Nat.sub_add_cancel hj
  rw [hr1, coeff_sub, coeff_C_mul, coeff_partialDerangedBellPoly,
    coeff_partialDerangedBellPoly] at hcoeff
  rw [← hj1, Polynomial.coeff_X_pow_mul, hj1, finsetSum_coeff] at hcoeff
  have hrhs_trim :
      (∑ m ∈ Finset.Icc (r - 1) n,
          (Polynomial.C ((n.choose m * m.stirlingSecond (r - 1) : ℕ) : ℤ) *
            (Polynomial.touchardPoly ℤ (n - m)).comp (-Polynomial.X)).coeff (j - (r - 1))) =
        (-1 : ℤ) ^ (j - (r - 1)) * ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℤ) * (m.stirlingSecond (r - 1) : ℤ) *
            ((n - m).stirlingSecond (j - (r - 1)) : ℤ) := by
    have hexpand : ∀ m : ℕ,
        (Polynomial.C ((n.choose m * m.stirlingSecond (r - 1) : ℕ) : ℤ) *
            (Polynomial.touchardPoly ℤ (n - m)).comp (-Polynomial.X)).coeff (j - (r - 1)) =
          (-1 : ℤ) ^ (j - (r - 1)) *
            ((n.choose m : ℤ) * (m.stirlingSecond (r - 1) : ℤ) *
              ((n - m).stirlingSecond (j - (r - 1)) : ℤ)) := by
      intro m
      rw [coeff_C_mul, coeff_comp_neg_X, Polynomial.coeff_touchardPoly, Nat.cast_mul]
      ring
    simp_rw [hexpand]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun m hm hnot ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hlt : m < r - 1 := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  have hreflect :
      (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
            (k.stirlingSecond (j - (r - 1)) : ℤ)) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℤ) * (m.stirlingSecond (r - 1) : ℤ) *
            ((n - m).stirlingSecond (j - (r - 1)) : ℤ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  have hlhs_trim :
      (∑ k ∈ Finset.Icc (j - (r - 1)) n,
          (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
            (k.stirlingSecond (j - (r - 1)) : ℤ)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
            (k.stirlingSecond (j - (r - 1)) : ℤ) := by
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : k < j - (r - 1) := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  rw [hrhs_trim, ← hreflect, ← hlhs_trim] at hcoeff
  have hsq : (-1 : ℤ) ^ (j - (r - 1)) * (-1 : ℤ) ^ (j - (r - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (∑ k ∈ Finset.Icc (j - (r - 1)) n,
        (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
          (k.stirlingSecond (j - (r - 1)) : ℤ))
        = (-1 : ℤ) ^ (j - (r - 1)) * ((-1 : ℤ) ^ (j - (r - 1)) *
            ∑ k ∈ Finset.Icc (j - (r - 1)) n,
              (n.choose k : ℤ) * ((n - k).stirlingSecond (r - 1) : ℤ) *
                (k.stirlingSecond (j - (r - 1)) : ℤ)) := by
            rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ (j - (r - 1)) *
          ((n.stirlingSecond j : ℤ) * (Nat.rencontreNumber j (r - 1) : ℤ) -
            (r : ℤ) * ((n.stirlingSecond j : ℤ) * (Nat.rencontreNumber j r : ℤ))) := by
          rw [← hcoeff]
    _ = (-1 : ℤ) ^ (j - (r - 1)) * (n.stirlingSecond j : ℤ) *
          ((Nat.rencontreNumber j (r - 1) : ℤ) - (r : ℤ) * (Nat.rencontreNumber j r : ℤ)) := by
          ring

/-- Repaired second coefficient identity from the $r$-Touchard difference formula (including the
factor `(r - 1)!` on the right-hand side) for `1 ≤ r` and `r - 1 ≤ j`. -/
theorem cor5_second {n r j : ℕ} (hr : 1 ≤ r) (hj : r - 1 ≤ j) :
    (∑ i ∈ Finset.range r,
        (-1 : ℤ) ^ i * ((r - 1).choose i : ℤ) *
          (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ)) =
      (-1 : ℤ) ^ j * ((r - 1).factorial : ℤ) * (n.stirlingSecond j : ℤ) *
        ((Nat.rencontreNumber j (r - 1) : ℤ) - (r : ℤ) * (Nat.rencontreNumber j r : ℤ)) := by
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff j)
    (factorial_mul_partialDerangedBellPoly_sub_succ_mul ℤ n (r - 1))
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hj1 : (j - (r - 1)) + (r - 1) = j := Nat.sub_add_cancel hj
  rw [hr1, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_partialDerangedBellPoly,
    coeff_partialDerangedBellPoly] at hcoeff
  rw [← hj1, Polynomial.coeff_X_pow_mul, hj1, finsetSum_coeff] at hcoeff
  have hrhs :
      (∑ i ∈ Finset.range r,
          (Polynomial.C ((-1 : ℤ) ^ (r - 1 - i) * ((r - 1).choose i : ℤ)) *
            (Polynomial.rTouchardPoly ℤ i n).comp (-Polynomial.X)).coeff (j - (r - 1))) =
        (-1 : ℤ) ^ j * ∑ i ∈ Finset.range r,
          (-1 : ℤ) ^ i * ((r - 1).choose i : ℤ) *
            (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r - 1 := by
      have hlt : i < r := Finset.mem_range.mp hi
      omega
    have hidx : j - (r - 1) + i = j - (r - 1 - i) := by omega
    rw [coeff_C_mul, coeff_comp_neg_X, Polynomial.coeff_rTouchardPoly, hidx]
    have hsign : (-1 : ℤ) ^ (r - 1 - i) * (-1 : ℤ) ^ (j - (r - 1)) =
        (-1 : ℤ) ^ j * (-1 : ℤ) ^ i := by
      have hexp : (r - 1 - i) + (j - (r - 1)) + i = j := by omega
      have hsq_i : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℤ) ^ (r - 1 - i) * (-1 : ℤ) ^ (j - (r - 1))
            = (-1 : ℤ) ^ ((r - 1 - i) + (j - (r - 1))) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by
                rw [← pow_add, hsq_i, mul_one]
        _ = (-1 : ℤ) ^ ((r - 1 - i) + (j - (r - 1)) + i) * (-1 : ℤ) ^ i := by
                rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℤ) ^ j * (-1 : ℤ) ^ i := by rw [hexp]
    calc
      (-1 : ℤ) ^ (r - 1 - i) * ((r - 1).choose i : ℤ) *
          ((-1 : ℤ) ^ (j - (r - 1)) * (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ))
          = ((-1 : ℤ) ^ (r - 1 - i) * (-1 : ℤ) ^ (j - (r - 1))) *
              (((r - 1).choose i : ℤ) *
                (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ i * ((r - 1).choose i : ℤ) *
            (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ)) := by
            rw [hsign]
            ring
  rw [hrhs] at hcoeff
  have hsq_j : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (∑ i ∈ Finset.range r,
        (-1 : ℤ) ^ i * ((r - 1).choose i : ℤ) *
          (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ))
        = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ j *
            ∑ i ∈ Finset.range r,
              (-1 : ℤ) ^ i * ((r - 1).choose i : ℤ) *
                (Nat.rStirlingSecond i (n + i) (j - (r - 1 - i)) : ℤ)) := by
            rw [← mul_assoc, hsq_j, one_mul]
    _ = (-1 : ℤ) ^ j * (((r - 1).factorial : ℤ) *
          ((n.stirlingSecond j : ℤ) * (Nat.rencontreNumber j (r - 1) : ℤ) -
            (r : ℤ) * ((n.stirlingSecond j : ℤ) * (Nat.rencontreNumber j r : ℤ)))) := by
          rw [← hcoeff]
    _ = (-1 : ℤ) ^ j * ((r - 1).factorial : ℤ) * (n.stirlingSecond j : ℤ) *
          ((Nat.rencontreNumber j (r - 1) : ℤ) - (r : ℤ) * (Nat.rencontreNumber j r : ℤ)) := by
          ring

/-- Concrete counterexample `(n, r, j) = (2, 3, 2)` showing that omitting `(r - 1)!` on the
right-hand side of the second identity gives `2 ≠ 1`. -/
theorem counterexample_cor5_second_printed :
    1 ≤ 3 ∧ 3 - 1 ≤ 2 ∧
      (∑ i ∈ Finset.range 3,
          (-1 : ℤ) ^ i * ((3 - 1).choose i : ℤ) *
            (Nat.rStirlingSecond i (2 + i) (2 - (3 - 1 - i)) : ℤ)) ≠
        (-1 : ℤ) ^ 2 * (Nat.stirlingSecond 2 2 : ℤ) *
          ((Nat.rencontreNumber 2 (3 - 1) : ℤ) - (3 : ℤ) * (Nat.rencontreNumber 2 3 : ℤ)) := by
  have hr0 : Nat.rStirlingSecond 0 2 0 = 0 := by
    rw [Nat.rStirlingSecond_zero_left]
    decide
  have hr1 : Nat.rStirlingSecond 1 3 1 = 1 := by decide
  have hr2 : Nat.rStirlingSecond 2 4 2 = 4 := by decide
  have hd22 : Nat.rencontreNumber 2 2 = 1 := Nat.rencontreNumber_two_two
  have hd23 : Nat.rencontreNumber 2 3 = 0 := Nat.rencontreNumber_eq_zero_of_lt (by decide)
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  refine ⟨by decide, by decide, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change ((-1 : ℤ) ^ 0 * (Nat.choose 2 0 : ℤ) * (Nat.rStirlingSecond 0 2 0 : ℤ) +
      (-1 : ℤ) ^ 1 * (Nat.choose 2 1 : ℤ) * (Nat.rStirlingSecond 1 3 1 : ℤ) +
      (-1 : ℤ) ^ 2 * (Nat.choose 2 2 : ℤ) * (Nat.rStirlingSecond 2 4 2 : ℤ)) ≠
    (-1 : ℤ) ^ 2 * (Nat.stirlingSecond 2 2 : ℤ) *
      ((Nat.rencontreNumber 2 2 : ℤ) - 3 * (Nat.rencontreNumber 2 3 : ℤ))
  rw [hr0, hr1, hr2, hs22, hd22, hd23]
  norm_num

end Papers.arxiv_2507_21643
