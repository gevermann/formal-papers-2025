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


public import PaperLib.Combinatorics.Enumerative.FubiniConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_21643.PolynomialRecurrence

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Generating Functions and Geometric Polynomial Convolutions

This module formalizes the formal and convergent real bivariate exponential generating functions and
the Touchard–Fubini and Touchard–deranged Bell convolutions for the $r$-partial deranged Bell
polynomials in Section 3.2 of `arXiv:2507.21643v1` under standard Lean axioms:

1. **Formal and real-analytic bivariate exponential generating functions**: We define the formal
   bivariate generating series `bivariatePartialDerangedBellSeries R y` in `(Polynomial R)⟦X⟧`
   over any commutative $\mathbb{Q}$-algebra `R`, establish both the Touchard–deranged Bell and
   Touchard–Fubini factorizations, prove the convergent real bivariate exponential generating
   functions on `|y| * (Real.exp |t| - 1) < 1`, and verify a concrete counterexample to the
   variable typo `e^z - 1` in the second printed real bivariate generating formula.
2. **Touchard–Fubini and Touchard–deranged Bell convolutions**: From the formal bivariate
   factorizations we deduce the polynomial-parameter convolution identities over any commutative
   ring `R`, their specializations at `z = 1` and `z = 0`, the ordered Bell block-sum identity at
   `y = 1`, and the alternating binomial Bell sum at `y = -1`.

## Main declarations

- `Papers.«arxiv-2507.21643».bivariatePartialDerangedBellSeries`,
  `Papers.«arxiv-2507.21643».bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged`,
  `Papers.«arxiv-2507.21643».bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_fubiniSeries`,
  `Papers.«arxiv-2507.21643».hasSum_bivariate_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».hasSum_bivariate_partialDerangedBellPoly_factored`,
  `Papers.«arxiv-2507.21643».counterexample_dgf1_printed`: formal and convergent real bivariate
  exponential generating functions and repaired factorization counterexample.
- `Papers.«arxiv-2507.21643».sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini`,
  `Papers.«arxiv-2507.21643».sum_partialDerangedBellPoly_mul_pow_eq_touchard_derangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_eval_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_choose_touchard_mul_derangedBellPoly`,
  `Papers.«arxiv-2507.21643».sum_partialDerangedBell_eq_orderedBell`,
  `Papers.«arxiv-2507.21643».sum_choose_touchard_neg_mul_fubini`,
  `Papers.«arxiv-2507.21643».sum_alternating_choose_mul_bell_eq_eval_neg_one_derangedBellPoly`:
  bivariate polynomial convolutions and specializations.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 3.2, eqs. `(\ref{dgf})` & `(\ref{dgf1})` (`DKC-.tex` L816–835):
  `bivariatePartialDerangedBellSeries`, `one_sub_mul_bivariatePartialDerangedBellSeries`,
  `bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged`,
  `bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_fubiniSeries`,
  `tsum_partialDerangedBellPoly_mul_pow`, `hasSum_bivariate_partialDerangedBellPoly`,
  `hasSum_bivariate_partialDerangedBellPoly_factored`, `tsum_tsum_partialDerangedBellPoly`,
  `counterexample_dgf1_printed`.
- Section 3.2, Proposition 2 (`\label{5}`, `DKC-.tex` L837–849):
  `sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini`,
  `sum_partialDerangedBellPoly_mul_pow_eq_touchard_derangedBellPoly`.
- Section 3.2, Corollary 4 (`\label{fw}`, `DKC-.tex` L853–865): `sum_eval_partialDerangedBellPoly`,
  `sum_partialDerangedBellPoly`, `sum_choose_touchard_mul_derangedBellPoly`.
- Section 3.2, Remark 2 (`DKC-.tex` L867–887): `sum_partialDerangedBell_eq_orderedBell`,
  `sum_choose_touchard_neg_mul_fubini`,
  `sum_alternating_choose_mul_bell_eq_eval_neg_one_derangedBellPoly`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset
open Polynomial

/-! ### Formal and convergent real bivariate exponential generating functions -/

/-- Formal bivariate exponential generating series
$\sum_{n=0}^{\infty} \left(\sum_{r=0}^{n} \tilde{w}_{n, r}(y) Z^r\right) \frac{X^n}{n!}
\in (R[Z])\llbracket X \rrbracket$ of the $r$-partial deranged Bell polynomials over a commutative
$\mathbb{Q}$-algebra `R`, where the inner polynomial indeterminate `Polynomial.X` represents $Z$. -/
noncomputable def bivariatePartialDerangedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (y : R) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦
    ((n.factorial : ℚ)⁻¹) •
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.C ((partialDerangedBellPoly R n r).eval y) * Polynomial.X ^ r

theorem bivariatePartialDerangedBellSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (y : R) :
    bivariatePartialDerangedBellSeries R y =
      PowerSeries.mk fun n ↦
        ((n.factorial : ℚ)⁻¹) •
          ∑ r ∈ Finset.range (n + 1),
            Polynomial.C ((partialDerangedBellPoly R n r).eval y) * Polynomial.X ^ r := by
  rfl

@[simp, grind =]
theorem coeff_bivariatePartialDerangedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (y : R) (n : ℕ) :
    PowerSeries.coeff n (bivariatePartialDerangedBellSeries R y) =
      ((n.factorial : ℚ)⁻¹) •
        ∑ r ∈ Finset.range (n + 1),
          Polynomial.C ((partialDerangedBellPoly R n r).eval y) * Polynomial.X ^ r := by
  rw [bivariatePartialDerangedBellSeries_def, PowerSeries.coeff_mk]

private lemma inv_factorial_mul_inv_factorial {n k : ℕ} (hkn : k ≤ n) :
    ((k.factorial : ℚ)⁻¹) * (((n - k).factorial : ℚ)⁻¹) =
      ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) := by
  have hnat : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfk, hfnk, hfn]
  linarith

private lemma coeff_egf_mul {S : Type*} [CommRing S] [Algebra ℚ S] (F G : PowerSeries S)
    (f g : ℕ → S)
    (hF : ∀ k, PowerSeries.coeff k F = algebraMap ℚ S ((k.factorial : ℚ)⁻¹) * f k)
    (hG : ∀ k, PowerSeries.coeff k G = algebraMap ℚ S ((k.factorial : ℚ)⁻¹) * g k) (n : ℕ) :
    PowerSeries.coeff n (F * G) =
      algebraMap ℚ S ((n.factorial : ℚ)⁻¹) *
        ∑ r ∈ Finset.range (n + 1), (n.choose r : S) * f r * g (n - r) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun r l ↦
      PowerSeries.coeff r F * PowerSeries.coeff l G,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hch :
      algebraMap ℚ S ((r.factorial : ℚ)⁻¹) * algebraMap ℚ S (((n - r).factorial : ℚ)⁻¹) =
        algebraMap ℚ S ((n.factorial : ℚ)⁻¹) * (n.choose r : S) := by
    simpa [map_mul, map_natCast] using
      congr_arg (algebraMap ℚ S) (inv_factorial_mul_inv_factorial hrn)
  rw [hF, hG]
  calc
    algebraMap ℚ S (r.factorial : ℚ)⁻¹ * f r *
        (algebraMap ℚ S ((n - r).factorial : ℚ)⁻¹ * g (n - r)) =
        (algebraMap ℚ S (r.factorial : ℚ)⁻¹ * algebraMap ℚ S ((n - r).factorial : ℚ)⁻¹) *
          (f r * g (n - r)) := by ring
    _ = algebraMap ℚ S (n.factorial : ℚ)⁻¹ * ((n.choose r : S) * f r * g (n - r)) := by
        rw [hch]
        ring

private lemma coeff_coeff_bivariatePartialDerangedBellSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) (n r : ℕ) :
    (PowerSeries.coeff n (bivariatePartialDerangedBellSeries R y)).coeff r =
      PowerSeries.coeff n (partialDerangedBellPolySeries R r y) := by
  have halg : algebraMap ℚ (Polynomial R) ((n.factorial : ℚ)⁻¹) =
      Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) := rfl
  rw [coeff_bivariatePartialDerangedBellSeries, Algebra.smul_def, halg, coeff_C_mul,
    finsetSum_coeff, coeff_partialDerangedBellPolySeries]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hrn
  · rfl
  · rw [partialDerangedBellPoly_eq_zero_of_lt (not_le.mp hrn), eval_zero, mul_zero]

private lemma touchardSeries_mul {S : Type*} [CommRing S] [Algebra ℚ S] (a b : S) :
    PowerSeries.touchardSeries S a * PowerSeries.touchardSeries S b =
      PowerSeries.touchardSeries S (a + b) := by
  ext n
  rw [coeff_egf_mul _ _ _ _ (PowerSeries.coeff_touchardSeries a)
      (PowerSeries.coeff_touchardSeries b),
    PowerSeries.coeff_touchardSeries, Polynomial.sum_choose_eval_touchardPoly_mul]

private lemma map_C_touchardSeries {R : Type*} [CommRing R] [Algebra ℚ R] (y : R) :
    PowerSeries.map Polynomial.C (PowerSeries.touchardSeries R y) =
      PowerSeries.touchardSeries (Polynomial R) (Polynomial.C y) := by
  let φ : R →+* Polynomial R := Polynomial.C
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_touchardSeries, PowerSeries.coeff_touchardSeries,
    map_mul]
  have halg : Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) =
      algebraMap ℚ (Polynomial R) ((n.factorial : ℚ)⁻¹) := rfl
  rw [halg]
  refine congr_arg (fun p ↦ algebraMap ℚ (Polynomial R) ((n.factorial : ℚ)⁻¹) * p) ?_
  change φ ((Polynomial.touchardPoly R n).eval y) =
    (Polynomial.touchardPoly (Polynomial R) n).eval (φ y)
  rw [Polynomial.eval_touchardPoly, Polynomial.eval_touchardPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [φ]

/-- Formal bivariate factorization expressing `bivariatePartialDerangedBellSeries R y` as the
product of the Touchard generating series at `Z y` and the deranged Bell generating series at `y`
in `(Polynomial R)⟦X⟧`. -/
theorem bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged
    (R : Type*) [CommRing R] [Algebra ℚ R] (y : R) :
    bivariatePartialDerangedBellSeries R y =
      PowerSeries.touchardSeries (Polynomial R) (Polynomial.X * Polynomial.C y) *
        PowerSeries.map Polynomial.C (partialDerangedBellPolySeries R 0 y) := by
  ext n r
  rw [coeff_coeff_bivariatePartialDerangedBellSeries, PowerSeries.coeff_mul, finsetSum_coeff]
  have hshift := congr_arg (PowerSeries.coeff n)
    (choose_smul_partialDerangedBellPolySeries R 0 r y)
  simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul,
    PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul] at hshift
  rw [hshift, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_map, coeff_mul_C, PowerSeries.coeff_touchardSeries]
  have halg : algebraMap ℚ (Polynomial R) ((p.1.factorial : ℚ)⁻¹) =
      Polynomial.C (algebraMap ℚ R ((p.1.factorial : ℚ)⁻¹)) := rfl
  have htouch :
      ((Polynomial.touchardPoly (Polynomial R) p.1).eval (Polynomial.X * Polynomial.C y)).coeff r =
        (p.1.stirlingSecond r : R) * y ^ r := by
    have hpoly :
        (Polynomial.touchardPoly (Polynomial R) p.1).eval (Polynomial.X * Polynomial.C y) =
          ∑ k ∈ Finset.range (p.1 + 1),
            Polynomial.C ((p.1.stirlingSecond k : R) * y ^ k) * Polynomial.X ^ k := by
      rw [Polynomial.eval_touchardPoly]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
      ring
    rw [hpoly, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hrp
    · rfl
    · rw [Nat.stirlingSecond_eq_zero_of_lt (not_le.mp hrp), Nat.cast_zero, zero_mul]
  have hst : PowerSeries.coeff p.1 (PowerSeries.stirlingSecondPow R r) =
      algebraMap ℚ R ((p.1.factorial : ℚ)⁻¹) * (p.1.stirlingSecond r : R) := by
    rw [PowerSeries.coeff_stirlingSecondPow, div_eq_inv_mul, map_mul, map_natCast]
  rw [halg, coeff_C_mul, htouch, hst]
  ring

/-- Cleared-denominator formal bivariate generating-series identity
$\bigl(1 - y(e^X - 1)\bigr) \mathcal{W}(y, Z; X) = \mathcal{T}_{(Z - 1) y}(X)$ in
`(Polynomial R)⟦X⟧`. -/
theorem one_sub_mul_bivariatePartialDerangedBellSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (y : R) :
    (1 - PowerSeries.C (Polynomial.C y) * (PowerSeries.exp (Polynomial R) - 1)) *
        bivariatePartialDerangedBellSeries R y =
      PowerSeries.touchardSeries (Polynomial R) ((Polynomial.X - 1) * Polynomial.C y) := by
  have hexp :
      PowerSeries.exp (Polynomial R) = PowerSeries.map Polynomial.C (PowerSeries.exp R) := by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    rfl
  have hu :
      1 - PowerSeries.C (Polynomial.C y) * (PowerSeries.exp (Polynomial R) - 1) =
        PowerSeries.map Polynomial.C (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) := by
    rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_sub, map_one, hexp]
  have h0 := one_sub_mul_partialDerangedBellPolySeries R 0 y
  simp only [Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, map_one, one_smul, pow_zero,
    one_mul] at h0
  rw [bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged, hu]
  calc
    PowerSeries.map Polynomial.C (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) *
        (PowerSeries.touchardSeries (Polynomial R) (Polynomial.X * Polynomial.C y) *
          PowerSeries.map Polynomial.C (partialDerangedBellPolySeries R 0 y)) =
        PowerSeries.touchardSeries (Polynomial R) (Polynomial.X * Polynomial.C y) *
          (PowerSeries.map Polynomial.C (1 - PowerSeries.C y * (PowerSeries.exp R - 1)) *
            PowerSeries.map Polynomial.C (partialDerangedBellPolySeries R 0 y)) := by ring
    _ = PowerSeries.touchardSeries (Polynomial R) (Polynomial.X * Polynomial.C y) *
          PowerSeries.touchardSeries (Polynomial R) (Polynomial.C (-y)) := by
        rw [← map_mul, h0, map_C_touchardSeries]
    _ = PowerSeries.touchardSeries (Polynomial R) ((Polynomial.X - 1) * Polynomial.C y) := by
        rw [touchardSeries_mul]
        congr 1
        rw [Polynomial.C_neg]
        ring

/-- Formal bivariate Touchard–Fubini factorization
$\mathcal{W}(y, Z; X) = \mathcal{T}_{(Z - 1) y}(X) \cdot \mathcal{F}_y(X)$ in
`(Polynomial R)⟦X⟧`. -/
theorem bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_fubiniSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (y : R) :
    bivariatePartialDerangedBellSeries R y =
      PowerSeries.touchardSeries (Polynomial R) ((Polynomial.X - 1) * Polynomial.C y) *
        PowerSeries.fubiniSeries (Polynomial R) (Polynomial.C y) := by
  have hinv := PowerSeries.one_sub_mul_fubiniSeries (R := Polynomial R) (Polynomial.C y)
  calc
    bivariatePartialDerangedBellSeries R y =
        bivariatePartialDerangedBellSeries R y *
          ((1 - PowerSeries.C (Polynomial.C y) * (PowerSeries.exp (Polynomial R) - 1)) *
            PowerSeries.fubiniSeries (Polynomial R) (Polynomial.C y)) := by
        rw [hinv, mul_one]
    _ = ((1 - PowerSeries.C (Polynomial.C y) * (PowerSeries.exp (Polynomial R) - 1)) *
          bivariatePartialDerangedBellSeries R y) *
          PowerSeries.fubiniSeries (Polynomial R) (Polynomial.C y) := by ring
    _ = PowerSeries.touchardSeries (Polynomial R) ((Polynomial.X - 1) * Polynomial.C y) *
          PowerSeries.fubiniSeries (Polynomial R) (Polynomial.C y) := by
        rw [one_sub_mul_bivariatePartialDerangedBellSeries]

/-- Since `\tilde{w}_{n, r}(y) = 0` for `n < r`, the inner infinite series over `r` equals the
finite sum over `Finset.range (n + 1)`. -/
theorem tsum_partialDerangedBellPoly_mul_pow {R : Type*} [Semiring R] [TopologicalSpace R]
    (n : ℕ) (y z : R) :
    (∑' r : ℕ, (partialDerangedBellPoly R n r).eval y * z ^ r) =
      ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y * z ^ r := by
  refine tsum_eq_sum fun r hr ↦ ?_
  have hlt : n < r := by
    simp only [Finset.mem_range, not_lt] at hr
    exact hr
  rw [partialDerangedBellPoly_eq_zero_of_lt hlt, eval_zero, zero_mul]

/-- Convergent real bivariate exponential generating function in factored form on the
absolute-convergence neighborhood `|y| * (Real.exp |t| - 1) < 1`, repairing the `e^z - 1` variable
typo to `e^t - 1`. -/
theorem hasSum_bivariate_partialDerangedBellPoly_factored {y z t : ℝ}
    (h : |y| * (Real.exp |t| - 1) < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
          t ^ n / (n.factorial : ℝ))
      (Real.exp (z * y * (Real.exp t - 1)) *
        (Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)))) := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    (partialDerangedBellPoly ℝ p.1 p.2).eval y * z ^ p.2 * t ^ p.1 / (p.1.factorial : ℝ)
  let M : ℕ × ℕ → ℝ := fun p ↦
    (partialDerangedBellPoly ℝ p.1 p.2).eval |y| * |z| ^ p.2 * |t| ^ p.1 / (p.1.factorial : ℝ)
  have hM_nonneg : ∀ p : ℕ × ℕ, 0 ≤ M p := by
    intro ⟨n, r⟩
    dsimp only [M]
    have heval : 0 ≤ (partialDerangedBellPoly ℝ n r).eval |y| := by
      rw [eval_partialDerangedBellPoly]
      exact Finset.sum_nonneg fun k _ ↦ by positivity
    positivity
  have hGM : ∀ p : ℕ × ℕ, ‖G p‖ ≤ M p := by
    intro ⟨n, r⟩
    dsimp only [G, M]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _)]
    gcongr
    rw [eval_partialDerangedBellPoly, eval_partialDerangedBellPoly]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (a := (n.stirlingSecond k : ℝ))
      (Nat.cast_nonneg _), abs_of_nonneg (a := (Nat.rencontreNumber k r : ℝ)) (Nat.cast_nonneg _)]
  have habs : |(|y|)| * (Real.exp |(|t|)| - 1) < 1 := by simpa only [abs_abs] using h
  have hM_col : ∀ r : ℕ,
      HasSum (fun n : ℕ ↦ M (n, r))
        (((|z| * |y| * (Real.exp |t| - 1)) ^ r / (r.factorial : ℝ)) *
          (Real.exp (-(|y| * (Real.exp |t| - 1))) / (1 - |y| * (Real.exp |t| - 1)))) := by
    intro r
    have hr := (hasSum_partialDerangedBellPoly_div_factorial r habs).mul_right (|z| ^ r)
    refine (hr.congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp only [M]
      ring
    · rw [mul_pow, mul_pow, mul_pow]
      ring
  have hexp_hasSum : ∀ w : ℝ, HasSum (fun r : ℕ ↦ w ^ r / (r.factorial : ℝ)) (Real.exp w) := by
    intro w
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp w).congr_fun fun r ↦ ?_
    ring
  have hM_swap_sum : Summable (M ∘ Equiv.prodComm ℕ ℕ) := by
    change Summable fun q : ℕ × ℕ ↦ M (q.2, q.1)
    rw [summable_prod_of_nonneg fun q ↦ hM_nonneg (q.2, q.1)]
    refine ⟨fun r ↦ (hM_col r).summable, ?_⟩
    refine ((hexp_hasSum (|z| * |y| * (Real.exp |t| - 1))).mul_right
      (Real.exp (-(|y| * (Real.exp |t| - 1))) / (1 - |y| * (Real.exp |t| - 1)))).summable.congr
      fun r ↦ ?_
    exact ((hM_col r).tsum_eq).symm
  have hG_sum : Summable G :=
    Summable.of_norm_bounded ((Equiv.prodComm ℕ ℕ).summable_iff.mp hM_swap_sum) hGM
  have hG_row : ∀ n : ℕ,
      HasSum (fun r : ℕ ↦ G (n, r))
        ((∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
          t ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfin : HasSum (fun r : ℕ ↦ G (n, r)) (∑ r ∈ Finset.range (n + 1), G (n, r)) :=
      hasSum_sum_of_ne_finset_zero fun r hr ↦ by
        have hlt : n < r := by
          simp only [Finset.mem_range, not_lt] at hr
          exact hr
        simp only [G, partialDerangedBellPoly_eq_zero_of_lt hlt, eval_zero, zero_mul, zero_div]
    have hsum_eq :
        (∑ r ∈ Finset.range (n + 1), G (n, r)) =
          (∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
            t ^ n / (n.factorial : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_div]
    rwa [hsum_eq] at hfin
  have hG_col : ∀ r : ℕ,
      HasSum (fun n : ℕ ↦ G (n, r))
        (((z * y * (Real.exp t - 1)) ^ r / (r.factorial : ℝ)) *
          (Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)))) := by
    intro r
    have hr := (hasSum_partialDerangedBellPoly_div_factorial r h).mul_right (z ^ r)
    refine (hr.congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp only [G]
      ring
    · rw [mul_pow, mul_pow, mul_pow]
      ring
  have htot_r := (hexp_hasSum (z * y * (Real.exp t - 1))).mul_right
    (Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1)))
  have hG_swap : HasSum (fun q : ℕ × ℕ ↦ G (q.2, q.1)) (∑' p, G p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hG_sum.hasSum
  have htsum_G :
      ∑' p, G p =
        Real.exp (z * y * (Real.exp t - 1)) *
          (Real.exp (-(y * (Real.exp t - 1))) / (1 - y * (Real.exp t - 1))) :=
    (hG_swap.prod_fiberwise hG_col).unique htot_r
  exact (htsum_G ▸ hG_sum.hasSum).prod_fiberwise hG_row

/-- Convergent real bivariate exponential generating function of `\tilde{w}_{n, r}(y)` on the
absolute-convergence neighborhood `|y| * (Real.exp |t| - 1) < 1`. -/
theorem hasSum_bivariate_partialDerangedBellPoly {y z t : ℝ}
    (h : |y| * (Real.exp |t| - 1) < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
          t ^ n / (n.factorial : ℝ))
      (Real.exp ((z - 1) * y * (Real.exp t - 1)) / (1 - y * (Real.exp t - 1))) := by
  refine (hasSum_bivariate_partialDerangedBellPoly_factored h).trans_eq ?_
  have hexp : z * y * (Real.exp t - 1) + -(y * (Real.exp t - 1)) =
      (z - 1) * y * (Real.exp t - 1) := by ring
  rw [mul_div_assoc', ← Real.exp_add, hexp]

/-- Iterated double-`tsum` bivariate exponential generating function matching
$\sum_{n=0}^{\infty} \sum_{r=0}^{\infty} \tilde{w}_{n, r}(y) z^r \frac{t^n}{n!}$ on
`|y| * (Real.exp |t| - 1) < 1`. -/
theorem tsum_tsum_partialDerangedBellPoly {y z t : ℝ}
    (h : |y| * (Real.exp |t| - 1) < 1) :
    (∑' n : ℕ, (∑' r : ℕ, (partialDerangedBellPoly ℝ n r).eval y * z ^ r *
        (t ^ n / (n.factorial : ℝ)))) =
      Real.exp ((z - 1) * y * (Real.exp t - 1)) / (1 - y * (Real.exp t - 1)) := by
  have hcongr :
      (fun n : ℕ ↦
          ∑' r : ℕ, (partialDerangedBellPoly ℝ n r).eval y * z ^ r *
            (t ^ n / (n.factorial : ℝ))) =
        fun n : ℕ ↦
          (∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
            t ^ n / (n.factorial : ℝ) := by
    ext n
    rw [tsum_mul_right, tsum_partialDerangedBellPoly_mul_pow, mul_div_assoc]
  rw [hcongr]
  exact (hasSum_bivariate_partialDerangedBellPoly h).tsum_eq

/-- Concrete real counterexample at `(t, y, z) = (0, 1, Real.log (3 / 2))` demonstrating that
replacing `e^t - 1` by `e^z - 1` in the second factor of the printed bivariate generating function
gives `2 * Real.exp (-1 / 2)` instead of `1`. -/
theorem counterexample_dgf1_printed :
    let t : ℝ := 0
    let y : ℝ := 1
    let z : ℝ := Real.log (3 / 2)
    |y| * (Real.exp |t| - 1) < 1 ∧
      |y * (Real.exp z - 1)| < 1 ∧
      (∑' n : ℕ, (∑' r : ℕ, (partialDerangedBellPoly ℝ n r).eval y * z ^ r) *
          t ^ n / (n.factorial : ℝ)) = 1 ∧
      Real.exp (z * y * (Real.exp t - 1)) *
          (Real.exp (-(y * (Real.exp z - 1))) / (1 - y * (Real.exp z - 1))) =
        2 * Real.exp (-1 / 2) ∧
      (1 : ℝ) ≠ 2 * Real.exp (-1 / 2) := by
  dsimp only
  have hexp_z : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  have hconv1 : |(1 : ℝ)| * (Real.exp |(0 : ℝ)| - 1) < 1 := by norm_num
  have hconv2 : |(1 : ℝ) * (Real.exp (Real.log (3 / 2)) - 1)| < 1 := by
    rw [hexp_z]
    norm_num
  have hlhs :
      (∑' n : ℕ, (∑' r : ℕ, (partialDerangedBellPoly ℝ n r).eval 1 * (Real.log (3 / 2)) ^ r) *
          (0 : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    have hcongr :
        (fun n : ℕ ↦
            (∑' r : ℕ, (partialDerangedBellPoly ℝ n r).eval 1 * (Real.log (3 / 2)) ^ r) *
              (0 : ℝ) ^ n / (n.factorial : ℝ)) =
          fun n : ℕ ↦
            (∑ r ∈ Finset.range (n + 1),
                (partialDerangedBellPoly ℝ n r).eval 1 * (Real.log (3 / 2)) ^ r) *
              (0 : ℝ) ^ n / (n.factorial : ℝ) := by
      ext n
      rw [tsum_partialDerangedBellPoly_mul_pow]
    rw [hcongr, (hasSum_bivariate_partialDerangedBellPoly hconv1).tsum_eq]
    norm_num
  have hrhs :
      Real.exp (Real.log (3 / 2) * 1 * (Real.exp 0 - 1)) *
          (Real.exp (-(1 * (Real.exp (Real.log (3 / 2)) - 1))) /
            (1 - 1 * (Real.exp (Real.log (3 / 2)) - 1))) =
        2 * Real.exp (-1 / 2) := by
    rw [hexp_z, Real.exp_zero]
    have hneg : -(1 * ((3 : ℝ) / 2 - 1)) = -1 / 2 := by norm_num
    rw [hneg]
    norm_num
    ring
  have hne : (1 : ℝ) ≠ 2 * Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  exact ⟨hconv1, hconv2, hlhs, hrhs, hne⟩

/-! ### Touchard–Fubini and Touchard–deranged Bell convolutions -/

private lemma eval_sum_poly_local {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (y : R) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma poly_poly_int_eq_of_eval_rat (P Q : Polynomial (Polynomial ℤ))
    (h : ∀ y z : ℚ,
      Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) y) z P =
        Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) y) z Q) :
    P = Q := by
  have hmap : ∀ y : ℚ,
      P.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) y) =
        Q.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) y) := by
    intro y
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_map, Polynomial.eval_map]
    exact h y z
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hi_q : (P.coeff i).map (Int.castRingHom ℚ) = (Q.coeff i).map (Int.castRingHom ℚ) := by
    apply Polynomial.funext
    intro y
    have hy := congr_arg (fun p : Polynomial ℚ ↦ p.coeff i) (hmap y)
    rwa [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map] at hy
  simpa [Polynomial.coeff_map] using congr_arg (fun p : Polynomial ℚ ↦ p.coeff j) hi_q

private lemma eval₂_touchard_poly_int {S : Type*} [CommRing S] (y z : S) (r : ℕ)
    (Q : Polynomial (Polynomial ℤ)) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) y) z
        ((Polynomial.touchardPoly (Polynomial (Polynomial ℤ)) r).eval Q) =
      (Polynomial.touchardPoly S r).eval
        (Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom S) y) z Q) := by
  let φ : Polynomial (Polynomial ℤ) →+* S :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom S) y) z
  change φ ((Polynomial.touchardPoly (Polynomial (Polynomial ℤ)) r).eval Q) =
    (Polynomial.touchardPoly S r).eval (φ Q)
  rw [Polynomial.eval_touchardPoly, Polynomial.eval_touchardPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma eval₂_bivariate_lhs {T : Type*} [CommRing T] (n : ℕ) (y₀ z₀ : T) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom T) y₀) z₀
        (∑ r ∈ Finset.range (n + 1),
          Polynomial.C (partialDerangedBellPoly ℤ n r) * Polynomial.X ^ r) =
      ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly T n r).eval y₀ * z₀ ^ r := by
  let φ : Polynomial (Polynomial ℤ) →+* T :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom T) y₀) z₀
  change φ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [φ, Polynomial.eval₂_eq_eval_map]

private lemma eval₂_bivariate_rhs {T : Type*} [CommRing T] (n : ℕ)
    (A : Polynomial (Polynomial ℤ)) (g : ℕ → Polynomial ℤ) (y₀ z₀ : T) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom T) y₀) z₀
        (∑ r ∈ Finset.range (n + 1),
          (n.choose r : Polynomial (Polynomial ℤ)) *
            (Polynomial.touchardPoly (Polynomial (Polynomial ℤ)) r).eval A *
            Polynomial.C (g (n - r))) =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : T) *
          (Polynomial.touchardPoly T r).eval
            (Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom T) y₀) z₀ A) *
          ((g (n - r)).map (Int.castRingHom T)).eval y₀ := by
  let fy : Polynomial ℤ →+* T := Polynomial.eval₂RingHom (Int.castRingHom T) y₀
  let φ : Polynomial (Polynomial ℤ) →+* T := Polynomial.eval₂RingHom fy z₀
  change φ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_natCast]
  change (n.choose r : T) *
      Polynomial.eval₂ fy z₀ ((Polynomial.touchardPoly (Polynomial (Polynomial ℤ)) r).eval A) *
      Polynomial.eval₂ fy z₀ (Polynomial.C (g (n - r))) = _
  rw [eval₂_touchard_poly_int, Polynomial.eval₂_C]
  simp [fy, Polynomial.eval₂_eq_eval_map]

private lemma lift_bivariate_touchard_conv (n : ℕ) (A : Polynomial (Polynomial ℤ))
    (g : ℕ → Polynomial ℤ)
    (hQ : ∀ y z : ℚ,
      ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly ℚ n r).eval y * z ^ r =
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : ℚ) *
            (Polynomial.touchardPoly ℚ r).eval
              (Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) y) z A) *
            ((g (n - r)).map (Int.castRingHom ℚ)).eval y)
    {R : Type*} [CommRing R] (y z : R) :
    ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y * z ^ r =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) *
          (Polynomial.touchardPoly R r).eval
            (Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) y) z A) *
          ((g (n - r)).map (Int.castRingHom R)).eval y := by
  have hPQ :
      (∑ r ∈ Finset.range (n + 1),
          Polynomial.C (partialDerangedBellPoly ℤ n r) * Polynomial.X ^ r) =
        ∑ r ∈ Finset.range (n + 1),
          (n.choose r : Polynomial (Polynomial ℤ)) *
            (Polynomial.touchardPoly (Polynomial (Polynomial ℤ)) r).eval A *
            Polynomial.C (g (n - r)) := by
    apply poly_poly_int_eq_of_eval_rat
    intro y₀ z₀
    rw [eval₂_bivariate_lhs, eval₂_bivariate_rhs]
    exact hQ y₀ z₀
  have hR := congr_arg (Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) y) z) hPQ
  rwa [eval₂_bivariate_lhs, eval₂_bivariate_rhs] at hR

/-- Touchard–Fubini binomial convolution for the bivariate polynomial sum
$\sum_{r=0}^n \tilde{w}_{n, r}(y) z^r$ over any commutative ring `R`. -/
theorem sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini {R : Type*} [CommRing R]
    (n : ℕ) (y z : R) :
    ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y * z ^ r =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (Polynomial.touchardPoly R r).eval ((z - 1) * y) *
          (Polynomial.fubini R (n - r)).eval y := by
  have h := lift_bivariate_touchard_conv n ((Polynomial.X - 1) * Polynomial.C Polynomial.X)
    (Polynomial.fubini ℤ) ?_ y z
  · simpa only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
      Polynomial.map_fubini] using h
  · intro y₀ z₀
    have hser := congr_arg (fun F : PowerSeries (Polynomial ℚ) ↦ (PowerSeries.coeff n F).eval z₀)
      (bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_fubiniSeries ℚ y₀)
    rw [coeff_bivariatePartialDerangedBellSeries,
      coeff_egf_mul _ _ _ _
        (PowerSeries.coeff_touchardSeries ((Polynomial.X - 1) * Polynomial.C y₀))
        (PowerSeries.coeff_fubiniSeries (Polynomial.C y₀))] at hser
    have halg : algebraMap ℚ (Polynomial ℚ) ((n.factorial : ℚ)⁻¹) =
        Polynomial.C ((n.factorial : ℚ)⁻¹) := rfl
    rw [halg, eval_smul, smul_eq_mul, eval_mul, eval_C, eval_sum_poly_local,
      eval_sum_poly_local] at hser
    have hcancel := mul_left_cancel₀
      (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) hser
    refine (Finset.sum_congr rfl fun r _ ↦ by
      rw [eval_mul, eval_C, eval_X_pow]).symm.trans (hcancel.trans ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [eval_mul, eval_natCast, Polynomial.map_fubini, Polynomial.eval₂_mul,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom]
    congr 1
    · congr 1
      rw [Polynomial.eval_touchardPoly, Polynomial.eval_touchardPoly, eval_sum_poly_local]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [eval_mul, eval_natCast, eval_pow, eval_sub, eval_X, eval_one, eval_C]
    · rw [Polynomial.eval_fubini, fubiniPoly_def, Polynomial.eval_fubini, fubiniPoly_def,
        eval_sum_poly_local]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [eval_mul, eval_natCast, eval_pow, eval_C]

/-- Touchard–deranged Bell binomial convolution for the bivariate polynomial sum
$\sum_{r=0}^n \tilde{w}_{n, r}(y) z^r$ over any commutative ring `R`. -/
theorem sum_partialDerangedBellPoly_mul_pow_eq_touchard_derangedBellPoly {R : Type*} [CommRing R]
    (n : ℕ) (y z : R) :
    ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y * z ^ r =
      ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (Polynomial.touchardPoly R r).eval (z * y) *
          (derangedBellPoly R (n - r)).eval y := by
  have h := lift_bivariate_touchard_conv n (Polynomial.X * Polynomial.C Polynomial.X)
    (derangedBellPoly ℤ) ?_ y z
  · simpa only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.coe_eval₂RingHom, map_derangedBellPoly] using h
  · intro y₀ z₀
    have hser := congr_arg (fun F : PowerSeries (Polynomial ℚ) ↦ (PowerSeries.coeff n F).eval z₀)
      (bivariatePartialDerangedBellSeries_eq_touchardSeries_mul_deranged ℚ y₀)
    have hg : ∀ k,
        PowerSeries.coeff k (PowerSeries.map Polynomial.C (partialDerangedBellPolySeries ℚ 0 y₀)) =
          algebraMap ℚ (Polynomial ℚ) ((k.factorial : ℚ)⁻¹) *
            Polynomial.C ((derangedBellPoly ℚ k).eval y₀) := by
      intro k
      rw [PowerSeries.coeff_map, coeff_partialDerangedBellPolySeries,
        partialDerangedBellPoly_zero_right, map_mul]
      rfl
    rw [coeff_bivariatePartialDerangedBellSeries,
      coeff_egf_mul _ _ _ _
        (PowerSeries.coeff_touchardSeries (Polynomial.X * Polynomial.C y₀)) hg] at hser
    have halg : algebraMap ℚ (Polynomial ℚ) ((n.factorial : ℚ)⁻¹) =
        Polynomial.C ((n.factorial : ℚ)⁻¹) := rfl
    rw [halg, eval_smul, smul_eq_mul, eval_mul, eval_C, eval_sum_poly_local,
      eval_sum_poly_local] at hser
    have hcancel := mul_left_cancel₀
      (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)) hser
    refine (Finset.sum_congr rfl fun r _ ↦ by
      rw [eval_mul, eval_C, eval_X_pow]).symm.trans (hcancel.trans ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [eval_mul, eval_natCast, eval_C, map_derangedBellPoly, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
    congr 2
    rw [Polynomial.eval_touchardPoly, Polynomial.eval_touchardPoly, eval_sum_poly_local]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_C]

/-! ### Specializations at `z = 1`, `z = 0`, `y = 1`, and `y = -1` -/

private lemma eval_zero_touchard {R : Type*} [Semiring R] (r : ℕ) :
    (Polynomial.touchardPoly R r).eval 0 = if r = 0 then 1 else 0 := by
  rw [Polynomial.eval_touchardPoly]
  rcases r with _ | r
  · simp
  · rw [Finset.sum_range_succ']
    simp [Nat.stirlingSecond_succ_zero]

private lemma eval_X_map_C {R : Type*} [Semiring R] (p : Polynomial R) :
    (p.map Polynomial.C).eval Polynomial.X = p := by
  rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_C_X]

/-- Summing `\tilde{w}_{n, r}(y)` over `0 ≤ r ≤ n` recovers the Fubini geometric polynomial
`w_n(y)` evaluated at `y` over any commutative ring `R`. -/
theorem sum_eval_partialDerangedBellPoly {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y =
      (Polynomial.fubini R n).eval y := by
  have hz1 := sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini n y 1
  simp only [one_pow, mul_one, sub_self, zero_mul, eval_zero_touchard] at hz1
  rw [hz1, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    simp [hr0]
  · simp

/-- Polynomial identity $\sum_{r=0}^n \tilde{w}_{n, r}(X) = w_n(X)$ in `R[X]` over any commutative
ring `R`. -/
theorem sum_partialDerangedBellPoly (R : Type*) [CommRing R] (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), partialDerangedBellPoly R n r = Polynomial.fubini R n := by
  have hX := sum_eval_partialDerangedBellPoly (R := Polynomial R) n Polynomial.X
  have hpdb : ∀ r : ℕ, (partialDerangedBellPoly (Polynomial R) n r).eval Polynomial.X =
      partialDerangedBellPoly R n r := fun r ↦ by
    rw [← map_partialDerangedBellPoly Polynomial.C n r, eval_X_map_C]
  have hfub : (Polynomial.fubini (Polynomial R) n).eval Polynomial.X = Polynomial.fubini R n := by
    rw [← Polynomial.map_fubini Polynomial.C n, eval_X_map_C]
  simpa only [hpdb, hfub] using hX

/-- Binomial convolution of Touchard and deranged Bell polynomials recovering the Fubini geometric
polynomial `w_n(y)` over any commutative ring `R`. -/
theorem sum_choose_touchard_mul_derangedBellPoly {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (Polynomial.touchardPoly R r).eval y *
          (derangedBellPoly R (n - r)).eval y =
      (Polynomial.fubini R n).eval y := by
  have hz1 := sum_partialDerangedBellPoly_mul_pow_eq_touchard_derangedBellPoly n y 1
  simp only [one_pow, mul_one, one_mul] at hz1
  rw [← hz1, sum_eval_partialDerangedBellPoly]

/-- Specialization of the Fubini sum at `y = 1`: summing the $r$-partial deranged Bell numbers over
`0 ≤ r ≤ n` yields the ordered Bell number `n.orderedBell`. -/
theorem sum_partialDerangedBell_eq_orderedBell (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), partialDerangedBell n r = n.orderedBell := by
  exact_mod_cast (by
    simpa [fubiniPoly_one_right] using sum_eval_partialDerangedBellPoly (R := ℤ) n 1 :
      (∑ r ∈ Finset.range (n + 1), (partialDerangedBell n r : ℤ)) = (n.orderedBell : ℤ))

/-- Specialization of the Touchard–Fubini convolution at `z = 0`: binomial convolution of
`\phi_r(-y)` and `w_{n - r}(y)` equals the deranged Bell polynomial `\tilde{w}_n(y)`. -/
theorem sum_choose_touchard_neg_mul_fubini {R : Type*} [CommRing R] (n : ℕ) (y : R) :
    ∑ r ∈ Finset.range (n + 1),
        (n.choose r : R) * (Polynomial.touchardPoly R r).eval (-y) *
          (Polynomial.fubini R (n - r)).eval y =
      (derangedBellPoly R n).eval y := by
  have hz0 := sum_partialDerangedBellPoly_mul_pow_eq_touchard_fubini n y 0
  have hlhs :
      ∑ r ∈ Finset.range (n + 1), (partialDerangedBellPoly R n r).eval y * (0 : R) ^ r =
        (derangedBellPoly R n).eval y := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      rw [zero_pow hr0, mul_zero]
    · simp
  rw [hlhs] at hz0
  simpa only [zero_sub, neg_one_mul] using hz0.symm

/-- Alternating binomial sum of Bell numbers expressing `\tilde{w}_n(-1)` via `w_{n - r}(-1) =
(-1)^{n - r}` and `\phi_r(1) = \phi_r`. -/
theorem sum_alternating_choose_mul_bell_eq_eval_neg_one_derangedBellPoly (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) * (r.bell : ℤ) =
      (derangedBellPoly ℤ n).eval (-1) := by
  rw [← sum_choose_touchard_neg_mul_fubini n (-1 : ℤ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [neg_neg, Polynomial.eval_one_touchardPoly, Polynomial.eval_neg_one_fubini]
  ring


end Papers.arxiv_2507_21643
