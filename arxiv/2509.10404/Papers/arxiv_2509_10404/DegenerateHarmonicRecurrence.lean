module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Jongkyum Kwon,
   Kyo-Shin Hwang, "Recurrence relations for harmonic and derangement numbers",
   arXiv:2509.10404, https://arxiv.org/abs/2509.10404. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10404.DegenerateHyperharmonic
public import Papers.arxiv_2509_10404.HarmonicRecurrence

/-!
# Degenerate Harmonic Number Recurrence (Theorem 2.3) and Degenerate Hyperharmonic Formula

This module derives Equations `(16)` and `(17)` via the bivariate Taylor-shift generating series
$\mathcal{T}\left(\frac{1}{1 - X} \log_{-\lambda}\left(\frac{1}{1 - X}\right)\right)$, proves
Theorem 2.3 for the degenerate harmonic numbers `degenerateHarmonic`, deduces the unnumbered
degenerate hyperharmonic formula for `degenerateHyperharmonic`, and verifies joint intended-domain
non-vacuity and sharpness witnesses for Kim, Kim, Kwon, and Hwang (`arXiv:2509.10404`).

## Main declarations

- `Papers.arxiv_2509_10404.degLogNegInv_bivSeries`,
  `Papers.arxiv_2509_10404.taylorShift_degLogNegInvSeries`,
  `Papers.arxiv_2509_10404.taylorShift_degenerateHarmonicSeries`: Equations `(16)` and `(17)`
  bivariate generating-series identities for $\log_{-\lambda}((1 - X - Y)^{-1})$ and
  $(1 - X - Y)^{-1} \log_{-\lambda}((1 - X - Y)^{-1})$.
- `Papers.arxiv_2509_10404.choose_mul_degenerateHarmonic_add`,
  `Papers.arxiv_2509_10404.choose_mul_degenerateHarmonic_add_real`: Theorem 2.3 recurrence
  relation for `degenerateHarmonic`.
- `Papers.arxiv_2509_10404.degenerateHyperharmonic_succ_eq_div_choose_mul_sum`: unnumbered
  degenerate hyperharmonic formula following Theorem 2.3.
- `Papers.arxiv_2509_10404.exists_main_theorems_intended_witness`,
  `Papers.arxiv_2509_10404.exists_degenerateHyperharmonic_denominator_sharpness`: joint
  intended-domain non-vacuity and denominator-guard sharpness witnesses.

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 2):
  - Equation `(16)`: `coeff_coeff_taylorShift_degenerateHarmonicSeries`.
  - Equation `(17)`: `taylorShift_degenerateHarmonicSeries`.
  - Theorem 2.3: `choose_mul_degenerateHarmonic_add`,
    `choose_mul_degenerateHarmonic_add_real`.
  - Unnumbered display after Theorem 2.3: `degenerateHyperharmonic_succ_eq_div_choose_mul_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### Private binomial helpers -/

private lemma succ_mul_choose_eq_mul_choose_dhr
    {R : Type*} [CommRing R] [BinomialRing R] (lam : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose lam (k + 1) = lam * Ring.choose (lam - 1) k := by
  have h := Ring.choose_add_smul_choose (r := lam - 1) (n := k) (k := 1)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  have h1 : lam - 1 + (1 : ℕ) = lam := by push_cast; ring
  rwa [h1] at h

private lemma succ_mul_choose_sub_one_dhr
    {R : Type*} [CommRing R] [BinomialRing R] (r : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose r (k + 1) = (r - (k : R)) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, mul_comm (Ring.choose r k)] at h
  exact h

private lemma derivative_C_mul {A : Type*} [CommRing A] (c : A) (F : PowerSeries A) :
    PowerSeries.derivative (R := A) (PowerSeries.C c * F) =
      PowerSeries.C c * PowerSeries.derivative (R := A) F := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative, mul_assoc]

/-! ### 1. Bivariate degenerate logarithm series and Equations (16)–(17) -/

section DegenerateHarmonicRecurrence

/-- Bivariate formal power series
$\log_{-\lambda}\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)
= \sum_{m=1}^{\infty} \binom{\lambda - 1}{m - 1} \frac{(-1)^{m-1}}{m}
  \left(\frac{1}{1 - X}\right)^m Y^m
\in (R\llbracket X \rrbracket)\llbracket Y \rrbracket$. -/
noncomputable def degLogNegInv_bivSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0
    else (Ring.choose (lam - 1) (m - 1) * (-1 : R) ^ (m - 1) * algebraMap ℚ R (m : ℚ)⁻¹) •
      ((PowerSeries.invOneSubPow R 1).val ^ m)

/-- Definitional unfolding of `degLogNegInv_bivSeries`. -/
theorem degLogNegInv_bivSeries_def
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    degLogNegInv_bivSeries lam = PowerSeries.mk fun m ↦
      if m = 0 then 0
      else (Ring.choose (lam - 1) (m - 1) * (-1 : R) ^ (m - 1) * algebraMap ℚ R (m : ℚ)⁻¹) •
        ((PowerSeries.invOneSubPow R 1).val ^ m) :=
  rfl

/-- Coefficient of $Y^m$ in `degLogNegInv_bivSeries lam`. -/
@[simp, grind =]
theorem coeff_degLogNegInv_bivSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (m : ℕ) :
    PowerSeries.coeff m (degLogNegInv_bivSeries lam) =
      if m = 0 then 0
      else (Ring.choose (lam - 1) (m - 1) * (-1 : R) ^ (m - 1) * algebraMap ℚ R (m : ℚ)⁻¹) •
        ((PowerSeries.invOneSubPow R 1).val ^ m) :=
  PowerSeries.coeff_mk _ _

/-- Coefficient of $X^n$ in $(1 - X)^{-(m + 1 - \lambda)}$ equals $\binom{m + n - \lambda}{n}$
over any commutative binomial ring $R$. -/
theorem coeff_invOneSub_pow_mul_oneSubPow
    {R : Type*} [CommRing R] [BinomialRing R] (lam : R) (m n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.invOneSubPow R 1).val ^ (m + 1) *
          PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam)) =
      Ring.choose ((m : R) + (n : R) - lam) n := by
  have hinv_bin : (PowerSeries.invOneSubPow R 1).val ^ (m + 1) =
      PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R (-((m + 1 : ℕ) : R))) := by
    have h1 : (PowerSeries.invOneSubPow R 1).val ^ (m + 1) =
        (PowerSeries.invOneSubPow R (m + 1)).val := by
      have hp : PowerSeries.invOneSubPow R 1 ^ (m + 1) =
          PowerSeries.invOneSubPow R (m + 1) := by
        rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
          PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one]
      exact congrArg Units.val hp
    rw [h1]
    ext k
    rw [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
      PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_neg,
      Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
      show ((m + 1 : ℕ) : R) + (k : R) - 1 = ((m + k : ℕ) : R) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_symm_add, ← mul_assoc, ← pow_add,
      show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hinv_bin, ← map_mul, ← PowerSeries.binomialSeries_add, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  have hneg : -((m + 1 : ℕ) : R) + lam = -(((m : R) + 1) - lam) := by push_cast; ring
  rw [hneg, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    ← mul_assoc, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1
  ring

/-- Linear first-order differential identity for `degLogNegInvSeries lam`:
$(1 - X) \frac{d}{dX} L_{-\lambda}(X) + \lambda L_{-\lambda}(X) = 1$. -/
theorem one_sub_X_mul_deriv_degLogNegInvSeries_add
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    (1 - PowerSeries.X) * PowerSeries.derivative (R := R) (degLogNegInvSeries lam) +
      PowerSeries.C lam * degLogNegInvSeries lam = 1 := by
  ext n
  rw [map_add, sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_derivative]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, coeff_degLogNegInvSeries, coeff_degLogNegInvSeries]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hinv1 : ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk1, map_one]
    have hinv2 : ((k + 2 : ℕ) : R) * algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk2, map_one]
    have hch_succ := succ_mul_choose_sub_one_dhr (lam - 1) k
    have h1 : (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) *
        algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹) * ((k + 2 : ℕ) : R) =
        Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) := by
      calc
        (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) *
            algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹) * ((k + 2 : ℕ) : R)
            = (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1)) *
                (((k + 2 : ℕ) : R) * algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹) := by ring
        _ = Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) := by rw [hinv2, mul_one]
    have h2 : (Ring.choose (lam - 1) k * (-1 : R) ^ k * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
        ((k + 1 : ℕ) : R) = Ring.choose (lam - 1) k * (-1 : R) ^ k := by
      calc
        (Ring.choose (lam - 1) k * (-1 : R) ^ k * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
            ((k + 1 : ℕ) : R)
            = (Ring.choose (lam - 1) k * (-1 : R) ^ k) *
                (((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) := by ring
        _ = Ring.choose (lam - 1) k * (-1 : R) ^ k := by rw [hinv1, mul_one]
    simp only [← Nat.cast_add_one]
    rw [h1, h2]
    suffices hsuff : ((k + 1 : ℕ) : R) *
        (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) -
          Ring.choose (lam - 1) k * (-1 : R) ^ k +
          lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
            algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) = 0 by
      have hmul := congrArg (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ·) hsuff
      have hinvL : algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : R) = 1 := by
        rw [mul_comm, hinv1]
      rw [← mul_assoc, hinvL, one_mul, mul_zero] at hmul
      exact hmul
    have hlam_term : ((k + 1 : ℕ) : R) *
        (lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
          algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) =
        lam * Ring.choose (lam - 1) k * (-1 : R) ^ k := by
      calc
        ((k + 1 : ℕ) : R) *
            (lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
              algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹))
            = (((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
                (lam * Ring.choose (lam - 1) k * (-1 : R) ^ k) := by ring
        _ = lam * Ring.choose (lam - 1) k * (-1 : R) ^ k := by rw [hinv1, one_mul]
    rw [mul_add, mul_sub, hlam_term, pow_succ', neg_one_mul, mul_neg]
    calc
      ((k + 1 : ℕ) : R) * -(Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ k) -
          ((k + 1 : ℕ) : R) * (Ring.choose (lam - 1) k * (-1 : R) ^ k) +
          lam * Ring.choose (lam - 1) k * (-1 : R) ^ k
          = -(((k + 1 : ℕ) : R) * Ring.choose (lam - 1) (k + 1)) * (-1 : R) ^ k -
              ((k + 1 : ℕ) : R) * (Ring.choose (lam - 1) k * (-1 : R) ^ k) +
              lam * Ring.choose (lam - 1) k * (-1 : R) ^ k := by ring
      _ = -((lam - 1 - (k : R)) * Ring.choose (lam - 1) k) * (-1 : R) ^ k -
            ((k + 1 : ℕ) : R) * (Ring.choose (lam - 1) k * (-1 : R) ^ k) +
            lam * Ring.choose (lam - 1) k * (-1 : R) ^ k := by rw [hch_succ]
      _ = 0 := by push_cast; ring

/-- Bivariate Taylor shift of $\log_{-\lambda}((1 - X)^{-1})$:
$\mathcal{T}\left(\log_{-\lambda}\left(\frac{1}{1 - X}\right)\right)
= \log_{-\lambda}\left(\frac{1}{1 - X}\right) +
  (1 - X)^{\lambda} \log_{-\lambda}\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)$. -/
theorem taylorShift_degLogNegInvSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    taylorShift (degLogNegInvSeries lam) =
      PowerSeries.C (degLogNegInvSeries lam) +
        PowerSeries.C (PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam)) *
          degLogNegInv_bivSeries lam := by
  set L : R⟦X⟧ := degLogNegInvSeries lam
  set B : R⟦X⟧ := PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam)
  set U : R⟦X⟧ := (PowerSeries.invOneSubPow R 1).val
  have hU : U * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h1U : (1 - PowerSeries.X) * U = 1 := by rw [mul_comm, hU]
  have hB_eq : PowerSeries.C lam * L + B = 1 := by
    ext n
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp [L, B, PowerSeries.coeff_rescale]
    | succ k =>
      rw [coeff_degLogNegInvSeries]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        B, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hinv1 : ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk1, map_one]
      have hch_succ := succ_mul_choose_eq_mul_choose_dhr lam k
      calc
        lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
              algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) +
            (-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)
            = (lam * Ring.choose (lam - 1) k) * (-1 : R) ^ k *
                algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ +
              (-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) := by ring
        _ = (((k + 1 : ℕ) : R) * Ring.choose lam (k + 1)) * (-1 : R) ^ k *
              algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ +
            (-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) := by rw [hch_succ]
        _ = (((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
              (Ring.choose lam (k + 1) * (-1 : R) ^ k) -
              Ring.choose lam (k + 1) * (-1 : R) ^ k := by
              rw [pow_succ', neg_one_mul]; ring
        _ = 0 := by rw [hinv1, one_mul, sub_self]
  have hode_lhs : (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
      PowerSeries.derivative (R := R⟦X⟧) (taylorShift L) +
      PowerSeries.C (PowerSeries.C lam) * taylorShift L = 1 := by
    rw [derivative_taylorShift, ← taylorShift_one_sub_X, ← taylorShift_mul,
      ← taylorShift_smul, ← taylorShift_add]
    have hsmul : lam • L = PowerSeries.C lam * L := by ext n; simp [smul_eq_mul]
    rw [hsmul, one_sub_X_mul_deriv_degLogNegInvSeries_add lam, taylorShift_one]
  have hbiv_ode : (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
      PowerSeries.derivative (R := R⟦X⟧) (degLogNegInv_bivSeries lam) +
      PowerSeries.C (PowerSeries.C lam) * degLogNegInv_bivSeries lam = 1 := by
    have hfac : (1 - PowerSeries.C PowerSeries.X - (PowerSeries.X : PowerSeries (R⟦X⟧))) =
        PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C U * PowerSeries.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, h1U, map_one, one_mul, map_sub, map_one,
        sub_sub]
    rw [hfac, mul_assoc]
    have hstep1 : (1 - PowerSeries.C U * PowerSeries.X) *
        PowerSeries.derivative (R := R⟦X⟧) (degLogNegInv_bivSeries lam) =
        PowerSeries.mk fun m ↦ ((-1 : R) ^ m * Ring.choose lam m) • (U ^ (m + 1)) := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [sub_mul, one_mul, map_sub, mul_assoc (PowerSeries.C U), PowerSeries.coeff_mk]
      cases m with
      | zero =>
        simp [U, PowerSeries.coeff_derivative]
      | succ k =>
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative, coeff_degLogNegInv_bivSeries, coeff_degLogNegInv_bivSeries]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Algebra.smul_def]
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
        have hinv1 : ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk1, map_one]
        have hinv2 : ((k + 2 : ℕ) : R) * algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹ = 1 := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk2, map_one]
        have hinv1C : PowerSeries.C (((k + 1 : ℕ) : R)) *
            PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) = 1 := by
          rw [← map_mul, hinv1, map_one]
        have hinv2C : PowerSeries.C (((k + 2 : ℕ) : R)) *
            PowerSeries.C (algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹) = 1 := by
          rw [← map_mul, hinv2, map_one]
        have hch_pas : Ring.choose lam (k + 1) =
            Ring.choose (lam - 1) k + Ring.choose (lam - 1) (k + 1) := by
          simpa using Ring.choose_succ_succ (lam - 1) k
        have hcast1 : ((k : R⟦X⟧) + 1) = PowerSeries.C ((k + 1 : ℕ) : R) := by
          rw [← Nat.cast_add_one, map_natCast]
        have hcast2 : ((↑(k + 1) : R⟦X⟧) + 1) = PowerSeries.C ((k + 2 : ℕ) : R) := by
          rw [← Nat.cast_add_one, map_natCast]
        rw [← PowerSeries.C_eq_algebraMap, hcast1, hcast2]
        calc
          (PowerSeries.C (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) *
              algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹) * U ^ (k + 2)) *
                PowerSeries.C ((k + 2 : ℕ) : R) -
              U * ((PowerSeries.C (Ring.choose (lam - 1) k * (-1 : R) ^ k *
                algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) * U ^ (k + 1)) *
                PowerSeries.C ((k + 1 : ℕ) : R))
              = (PowerSeries.C (((k + 2 : ℕ) : R)) *
                  PowerSeries.C (algebraMap ℚ R ((k + 2 : ℕ) : ℚ)⁻¹)) *
                  (PowerSeries.C (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1)) *
                    U ^ (k + 2)) -
                (PowerSeries.C (((k + 1 : ℕ) : R)) *
                  PowerSeries.C (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) *
                  (PowerSeries.C (Ring.choose (lam - 1) k * (-1 : R) ^ k) *
                    (U * U ^ (k + 1))) := by
                rw [map_mul, map_mul, map_mul, map_mul]
                ring
          _ = PowerSeries.C (Ring.choose (lam - 1) (k + 1) * (-1 : R) ^ (k + 1) -
                Ring.choose (lam - 1) k * (-1 : R) ^ k) * U ^ (k + 2) := by
                rw [hinv2C, hinv1C, one_mul, one_mul, ← pow_succ', map_sub]
                ring
          _ = PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 2) := by
                congr 2
                rw [hch_pas, pow_succ', neg_one_mul]
                ring
    rw [hstep1]
    refine PowerSeries.ext fun m ↦ ?_
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, coeff_degLogNegInv_bivSeries, PowerSeries.coeff_one]
    cases m with
    | zero =>
      simp only [↓reduceIte, pow_zero, pow_one, Ring.choose_zero_right, mul_one, one_smul,
        zero_add, mul_zero, add_zero]
      exact h1U
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Algebra.smul_def, ← PowerSeries.C_eq_algebraMap]
      have hinv_term : (1 - PowerSeries.X) *
          (PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 2)) =
          PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 1) := by
        calc
          (1 - PowerSeries.X) *
              (PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 2))
              = PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) *
                  ((1 - PowerSeries.X) * U * U ^ (k + 1)) := by
                rw [pow_succ']
                ring
          _ = PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 1) := by
                rw [h1U, one_mul]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hinv1 : ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hk1, map_one]
      have hch_succ := succ_mul_choose_eq_mul_choose_dhr lam k
      have hscalar : (-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) +
          lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
            algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) = 0 := by
        suffices hs : ((k + 1 : ℕ) : R) * ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) +
            lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
              algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) = 0 by
          have hm := congrArg (algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ·) hs
          have hinvL : algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : R) = 1 := by
            rw [mul_comm, hinv1]
          rwa [← mul_assoc, hinvL, one_mul, mul_zero] at hm
        calc
          ((k + 1 : ℕ) : R) * ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) +
              lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
                algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹))
              = (-1 : R) ^ (k + 1) * (((k + 1 : ℕ) : R) * Ring.choose lam (k + 1)) +
                  (((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) *
                    (lam * Ring.choose (lam - 1) k * (-1 : R) ^ k) := by ring
          _ = (-1 : R) ^ (k + 1) * (lam * Ring.choose (lam - 1) k) +
                1 * (lam * Ring.choose (lam - 1) k * (-1 : R) ^ k) := by
                rw [hch_succ, hinv1]
          _ = 0 := by rw [pow_succ', neg_one_mul]; ring
      rw [hinv_term]
      calc
        PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) * U ^ (k + 1) +
            PowerSeries.C lam *
              (PowerSeries.C (Ring.choose (lam - 1) k * (-1 : R) ^ k *
                algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹) * U ^ (k + 1))
            = (PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1)) +
                PowerSeries.C lam *
                  PowerSeries.C (Ring.choose (lam - 1) k * (-1 : R) ^ k *
                    algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) * U ^ (k + 1) := by ring
        _ = PowerSeries.C ((-1 : R) ^ (k + 1) * Ring.choose lam (k + 1) +
                lam * (Ring.choose (lam - 1) k * (-1 : R) ^ k *
                  algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹)) * U ^ (k + 1) := by
              rw [← map_mul, ← map_add]
        _ = 0 := by rw [hscalar, map_zero, zero_mul]
  have hode_rhs : (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
      PowerSeries.derivative (R := R⟦X⟧)
        (PowerSeries.C L + PowerSeries.C B * degLogNegInv_bivSeries lam) +
      PowerSeries.C (PowerSeries.C lam) *
        (PowerSeries.C L + PowerSeries.C B * degLogNegInv_bivSeries lam) = 1 := by
    rw [map_add, PowerSeries.derivative_C, zero_add,
      derivative_C_mul B (degLogNegInv_bivSeries lam), mul_add]
    calc
      (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
          (PowerSeries.C B * PowerSeries.derivative (R := R⟦X⟧) (degLogNegInv_bivSeries lam)) +
          (PowerSeries.C (PowerSeries.C lam) * PowerSeries.C L +
            PowerSeries.C (PowerSeries.C lam) * (PowerSeries.C B * degLogNegInv_bivSeries lam))
          = PowerSeries.C B *
              ((1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
                PowerSeries.derivative (R := R⟦X⟧) (degLogNegInv_bivSeries lam) +
              PowerSeries.C (PowerSeries.C lam) * degLogNegInv_bivSeries lam) +
              PowerSeries.C (PowerSeries.C lam * L) := by
            rw [map_mul]; ring
      _ = PowerSeries.C (PowerSeries.C lam * L + B) := by
            rw [hbiv_ode, mul_one, map_add, add_comm]
      _ = 1 := by rw [hB_eq, map_one]
  set D : PowerSeries (R⟦X⟧) :=
    taylorShift L - (PowerSeries.C L + PowerSeries.C B * degLogNegInv_bivSeries lam)
  have hode_diff : (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
      PowerSeries.derivative (R := R⟦X⟧) D + PowerSeries.C (PowerSeries.C lam) * D = 0 := by
    calc
      (1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
            PowerSeries.derivative (R := R⟦X⟧) D + PowerSeries.C (PowerSeries.C lam) * D
          = ((1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
              PowerSeries.derivative (R := R⟦X⟧) (taylorShift L) +
              PowerSeries.C (PowerSeries.C lam) * taylorShift L) -
            ((1 - PowerSeries.C PowerSeries.X - PowerSeries.X) *
              PowerSeries.derivative (R := R⟦X⟧)
                (PowerSeries.C L + PowerSeries.C B * degLogNegInv_bivSeries lam) +
              PowerSeries.C (PowerSeries.C lam) *
                (PowerSeries.C L + PowerSeries.C B * degLogNegInv_bivSeries lam)) := by
            rw [map_sub]; ring
      _ = 0 := by rw [hode_lhs, hode_rhs, sub_self]
  have hD : ∀ m : ℕ, PowerSeries.coeff m D = 0 := by
    intro m
    induction m with
    | zero =>
      dsimp only [D]
      rw [map_sub, map_add, coeff_taylorShift, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
        coeff_degLogNegInv_bivSeries]
      simp [L]
    | succ m ihm =>
      have hm_eq := congrArg (PowerSeries.coeff m) hode_diff
      have h1sub : (1 - PowerSeries.C PowerSeries.X : PowerSeries (R⟦X⟧)) =
          PowerSeries.C (1 - PowerSeries.X) := by rw [map_sub, map_one]
      have hX_deriv : PowerSeries.coeff m
          (PowerSeries.X * PowerSeries.derivative (R := R⟦X⟧) D) = 0 := by
        cases m with
        | zero => simp
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ihm, zero_mul]
      rw [map_add, sub_mul, h1sub, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, hX_deriv, ihm, mul_zero,
        add_zero, sub_zero, map_zero, ← Nat.cast_add_one] at hm_eq
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hinvC : PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) *
          ((m + 1 : ℕ) : R⟦X⟧) = 1 := by
        rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), ← map_mul,
          ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul, inv_mul_cancel₀ hm1, map_one, map_one]
      have hmul := congrArg
        (U * PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) * ·) hm_eq
      rw [mul_zero] at hmul
      calc
        PowerSeries.coeff (m + 1) D
            = (U * (1 - PowerSeries.X)) *
                (PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) *
                  ((m + 1 : ℕ) : R⟦X⟧)) * PowerSeries.coeff (m + 1) D := by
              rw [hU, hinvC, one_mul, one_mul]
        _ = U * PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) *
              ((1 - PowerSeries.X) * (PowerSeries.coeff (m + 1) D * ((m + 1 : ℕ) : R⟦X⟧))) := by
              ring
        _ = 0 := hmul
  exact sub_eq_zero.mp (PowerSeries.ext hD)

/-- Generating-function identity in `PowerSeries (R⟦X⟧)`:
$\mathcal{T}\left(\sum_{n=0}^{\infty} H_{n,\lambda} X^n\right)
= \left(\frac{1}{1 - X} \log_{-\lambda}\left(\frac{1}{1 - X}\right)\right)
  \frac{1}{1 - \frac{Y}{1 - X}}
  + (1 - X)^{\lambda - 1} \frac{1}{1 - \frac{Y}{1 - X}}
    \log_{-\lambda}\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)$. -/
theorem taylorShift_degenerateHarmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    taylorShift (degenerateHarmonicSeries lam) =
      PowerSeries.C (degenerateHarmonicSeries lam) * invOneSub_bivSeries R +
        PowerSeries.C ((PowerSeries.invOneSubPow R 1).val *
          PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam)) *
          (invOneSub_bivSeries R * degLogNegInv_bivSeries lam) := by
  rw [← invOneSub_mul_degLogNegInvSeries_eq_degenerateHarmonicSeries lam, taylorShift_mul,
    taylorShift_invOneSub R, taylorShift_degLogNegInvSeries lam, map_mul, map_mul, mul_add]
  ring

/-- Coefficient comparison of the bivariate degenerate harmonic series at $X^n Y^m$. -/
theorem coeff_coeff_taylorShift_degenerateHarmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (m n : ℕ) :
    ((n + m).choose n : R) * degenerateHarmonic lam (n + m) =
      ∑ l ∈ Finset.range (n + 1),
        degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : R) +
      degenerateHarmonic lam m * Ring.choose ((m : R) + (n : R) - lam) n := by
  have h17 := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F))
    (taylorShift_degenerateHarmonicSeries lam)
  rw [coeff_coeff_taylorShift, coeff_degenerateHarmonicSeries, ← Nat.choose_symm_add] at h17
  rw [h17, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp only
    rw [coeff_degenerateHarmonicSeries, coeff_invOneSub_bivSeries, coeff_invOneSub_pow R m (n - l),
      show m + (n - l) - 1 = m + n - l - 1 by omega]
  · have hm_prod : PowerSeries.coeff m (invOneSub_bivSeries R * degLogNegInv_bivSeries lam) =
        degenerateHarmonic lam m • ((PowerSeries.invOneSubPow R 1).val ^ m) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_range_reflect]
      have hprod_term : ∀ j ∈ Finset.range (m + 1),
          PowerSeries.coeff (m + 1 - 1 - j) (invOneSub_bivSeries R) *
            PowerSeries.coeff (m - (m + 1 - 1 - j)) (degLogNegInv_bivSeries lam) =
          (if j = 0 then 0
            else Ring.choose (lam - 1) (j - 1) * (-1 : R) ^ (j - 1) * algebraMap ℚ R (j : ℚ)⁻¹) •
            ((PowerSeries.invOneSubPow R 1).val ^ m) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hm1j : m + 1 - 1 - j = m - j := by omega
        have hjj : m - (m - j) = j := Nat.sub_sub_self hjm
        rw [hm1j, hjj, coeff_invOneSub_bivSeries, coeff_degLogNegInv_bivSeries]
        cases j with
        | zero => simp
        | succ d =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
          rw [← mul_assoc, mul_comm ((PowerSeries.invOneSubPow R 1).val ^ (m - (d + 1))),
            mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
      rw [Finset.sum_congr rfl hprod_term, ← Finset.sum_smul]
      congr 1
      clear h17 hprod_term
      induction m with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero d)),
          Nat.add_sub_cancel, degenerateHarmonic_succ]
    rw [hm_prod, mul_smul_comm,
      mul_right_comm ((PowerSeries.invOneSubPow R 1).val)
        (PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam))
        ((PowerSeries.invOneSubPow R 1).val ^ m),
      ← pow_succ', PowerSeries.coeff_smul, smul_eq_mul,
      coeff_invOneSub_pow_mul_oneSubPow lam m n]

/-! ### 2. Theorem 2.3 and Degenerate Hyperharmonic Formula -/

/-- Recurrence relation for degenerate harmonic numbers: for any integers $m, n \ge 0$, over any
commutative binomial $\mathbb{Q}$-algebra $R$,
$$\binom{n+m}{n} H_{n+m,\lambda} = \sum_{l=0}^n H_{l,\lambda} \binom{m + n - l - 1}{n - l}
+ H_{m,\lambda} \binom{m + n - \lambda}{n}.$$ -/
theorem choose_mul_degenerateHarmonic_add
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (m n : ℕ) :
    ((n + m).choose n : R) * degenerateHarmonic lam (n + m) =
      ∑ l ∈ Finset.range (n + 1),
        degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : R) +
      degenerateHarmonic lam m * Ring.choose ((m : R) + (n : R) - lam) n :=
  coeff_coeff_taylorShift_degenerateHarmonicSeries lam m n

/-- Recurrence relation for degenerate harmonic numbers specialized to $\lambda \in \mathbb{R}$. -/
theorem choose_mul_degenerateHarmonic_add_real (lam : ℝ) (m n : ℕ) :
    ((n + m).choose n : ℝ) * degenerateHarmonic lam (n + m) =
      ∑ l ∈ Finset.range (n + 1),
        degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : ℝ) +
      degenerateHarmonic lam m * Ring.choose ((m : ℝ) + (n : ℝ) - lam) n :=
  choose_mul_degenerateHarmonic_add lam m n

/-- Degenerate hyperharmonic recurrence identity: over any field $K$ of characteristic zero,
whenever $\binom{\lambda - 1}{m} \neq 0$,
$$H_{n,\lambda}^{(m+1)} = \frac{(-1)^m}{\binom{\lambda - 1}{m}}
\left[\sum_{l=0}^n H_{l,\lambda} \binom{m + n - l - 1}{n - l}
+ \binom{m + n - \lambda}{n} H_{m,\lambda} - \binom{n + m}{n} H_{m,\lambda}\right].$$ -/
theorem degenerateHyperharmonic_succ_eq_div_choose_mul_sum
    {K : Type*} [Field K] [CharZero K] {lam : K} {m : ℕ}
    (hch : Ring.choose (lam - 1) m ≠ 0) (n : ℕ) :
    degenerateHyperharmonic lam (m + 1) n =
      ((-1 : K) ^ m / Ring.choose (lam - 1) m) *
        (∑ l ∈ Finset.range (n + 1),
            degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : K) +
          Ring.choose ((m : K) + (n : K) - lam) n * degenerateHarmonic lam m -
          ((n + m).choose n : K) * degenerateHarmonic lam m) := by
  have h13 := neg_one_pow_mul_choose_mul_degenerateHyperharmonic lam m n
  have h23 := choose_mul_degenerateHarmonic_add lam m n
  have hbin : ((n + m).choose m : K) = ((n + m).choose n : K) := by
    exact_mod_cast (Nat.choose_symm_add (a := n) (b := m)).symm
  rw [hbin, mul_sub] at h13
  have hdiff : ((n + m).choose n : K) * degenerateHarmonic lam (n + m) -
      ((n + m).choose n : K) * degenerateHarmonic lam m =
      ∑ l ∈ Finset.range (n + 1),
        degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : K) +
      Ring.choose ((m : K) + (n : K) - lam) n * degenerateHarmonic lam m -
      ((n + m).choose n : K) * degenerateHarmonic lam m := by
    rw [h23, mul_comm (degenerateHarmonic lam m)]
  rw [hdiff] at h13
  have hp1 : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hp2 : ((-1 : K) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hne : (-1 : K) ^ m * Ring.choose (lam - 1) m ≠ 0 := mul_ne_zero hp1 hch
  calc
    degenerateHyperharmonic lam (m + 1) n
        = (((-1 : K) ^ m * Ring.choose (lam - 1) m)⁻¹) *
            ((-1 : K) ^ m * Ring.choose (lam - 1) m *
              degenerateHyperharmonic lam (m + 1) n) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((-1 : K) ^ m / Ring.choose (lam - 1) m) *
          (∑ l ∈ Finset.range (n + 1),
              degenerateHarmonic lam l * (Nat.choose (m + n - l - 1) (n - l) : K) +
            Ring.choose ((m : K) + (n : K) - lam) n * degenerateHarmonic lam m -
            ((n + m).choose n : K) * degenerateHarmonic lam m) := by
          rw [h13]
          field_simp [hch, hp1]
          rw [hp2, one_mul]

/-! ### 3. Joint intended-domain non-vacuity and sharpness witnesses -/

private lemma ring_choose_succ_rat (a : ℚ) (k : ℕ) :
    Ring.choose a (k + 1) = (a - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) * Ring.choose a k := by
  have h := succ_mul_choose_sub_one_dhr a k
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk]
  rwa [mul_comm] at h

/-- Joint intended-domain non-vacuity witness: exhibits non-degenerate parameters
`(m, n, lam) = (2, 3, 1/2)` satisfying `lam ≠ 0` and `Ring.choose (lam - 1) m ≠ 0`
simultaneously, together with explicit nonzero evaluations of the derangement, harmonic, and
degenerate harmonic recurrences and the degenerate hyperharmonic formula. -/
theorem exists_main_theorems_intended_witness :
    ∃ (lam : ℚ) (m n : ℕ),
      lam ≠ 0 ∧ Ring.choose (lam - 1) m ≠ 0 ∧
        (n.factorial : ℚ)⁻¹ * (numDerangements (m + n) : ℚ) = (44 / 6 : ℚ) ∧
        ((m + n).choose m : ℚ) * harmonic (n + m) = (137 / 6 : ℚ) ∧
        ((n + m).choose n : ℚ) * degenerateHarmonic lam (n + m) = (965 / 64 : ℚ) ∧
        degenerateHyperharmonic lam (m + 1) n = (55 / 8 : ℚ) := by
  refine ⟨1 / 2, 2, 3, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ring_choose_succ_rat]
    norm_num
  · simp [numDerangements_add_two, numDerangements_zero, numDerangements_one, Nat.factorial]
    norm_num
  · simp [Nat.choose_succ_succ, harmonic_succ, harmonic_zero]
    norm_num
  · simp [Nat.choose_succ_succ, degenerateHarmonic_def, Finset.sum_Icc_succ_top,
      ring_choose_succ_rat]
    norm_num
  · simp [degenerateHyperharmonic_succ_left, degenerateHyperharmonic_zero_left,
      Finset.sum_Icc_succ_top, ring_choose_succ_rat]
    norm_num

/-- Sharpness witness for the denominator guard `Ring.choose (lam - 1) m ≠ 0` in
`degenerateHyperharmonic_succ_eq_div_choose_mul_sum`: when `lam = 1` and `m = 1`,
`Ring.choose (1 - 1) 1 = 0`, `degenerateHyperharmonic 1 2 1 = 1`, while the totalized
right-hand side evaluates to `0`. -/
theorem exists_degenerateHyperharmonic_denominator_sharpness :
    Ring.choose ((1 : ℚ) - 1) 1 = 0 ∧
      degenerateHyperharmonic (1 : ℚ) 2 1 = 1 ∧
      ((-1 : ℚ) ^ 1 / Ring.choose ((1 : ℚ) - 1) 1) *
        (∑ l ∈ Finset.range 2,
            degenerateHarmonic (1 : ℚ) l * (Nat.choose (1 + 1 - l - 1) (1 - l) : ℚ) +
          Ring.choose ((1 : ℚ) + (1 : ℚ) - 1) 1 * degenerateHarmonic (1 : ℚ) 1 -
          ((1 + 1).choose 1 : ℚ) * degenerateHarmonic (1 : ℚ) 1) = 0 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  simp [degenerateHyperharmonic_succ_left, degenerateHyperharmonic_zero_left]

end DegenerateHarmonicRecurrence

end Papers.arxiv_2509_10404
