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

public import Papers.arxiv_2509_10404.DerangementRecurrence

/-!
# Harmonic Number Recurrence (Theorem 2.2) and Hyperharmonic Representation

This module derives Equation `(15)` via the bivariate Taylor-shift generating series
$\mathcal{T}\left(\frac{1}{1 - X} \log\left(\frac{1}{1 - X}\right)\right)$, proves Theorem 2.2
for the classical harmonic numbers `harmonic`, and deduces the unnumbered hyperharmonic identity
for `Harmonic.hyperharmonic` of Kim, Kim, Kwon, and Hwang (`arXiv:2509.10404`).

## Main declarations

- `Papers.arxiv_2509_10404.derivative_taylorShift`: commutation of `PowerSeries.derivative`
  with `taylorShift`.
- `Papers.arxiv_2509_10404.negLogOneSub_bivSeries`,
  `Papers.arxiv_2509_10404.taylorShift_negLogOneSub`,
  `Papers.arxiv_2509_10404.taylorShift_harmonicSeries`: Equation `(15)` bivariate
  generating-series decomposition for $\log((1 - X - Y)^{-1})$ and
  $(1 - X - Y)^{-1} \log((1 - X - Y)^{-1})$.
- `Papers.arxiv_2509_10404.choose_mul_harmonic_add`,
  `Papers.arxiv_2509_10404.choose_mul_harmonic_add_rat`,
  `Papers.arxiv_2509_10404.choose_mul_harmonic_add_real`: Theorem 2.2 recurrence relation
  for `harmonic`.
- `Papers.arxiv_2509_10404.hyperharmonic_succ_eq_sum_harmonic_mul_choose`: unnumbered
  hyperharmonic identity $H_n^{(m+1)} = \binom{n+m}{m}(H_{n+m} - H_m) = \sum_{k=0}^n H_k
  \binom{m+n-k-1}{n-k}$.

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 2):
  - Equation `(15)`: `taylorShift_harmonicSeries`, `coeff_coeff_taylorShift_harmonicSeries`.
  - Theorem 2.2: `choose_mul_harmonic_add`, `choose_mul_harmonic_add_rat`,
    `choose_mul_harmonic_add_real`.
  - Unnumbered display after Theorem 2.2: `hyperharmonic_succ_eq_sum_harmonic_mul_choose`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PaperLib
open scoped PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### 1. Derivative commutation and Equation (15) -/

section HarmonicRecurrence

/-- Differentiation in $Y$ commutes with `taylorShift` via differentiation in $X$:
$\frac{\partial}{\partial Y} \mathcal{T}(A) = \mathcal{T}\left(\frac{d}{dX} A\right)$. -/
theorem derivative_taylorShift {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) :
    PowerSeries.derivative (R := R⟦X⟧) (taylorShift A) =
      taylorShift (PowerSeries.derivative (R := R) A) := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_taylorShift, coeff_taylorShift,
    ← Function.iterate_succ_apply (PowerSeries.derivative (R := R)) m A,
    Function.iterate_succ_apply' (PowerSeries.derivative (R := R)) m A,
    Algebra.smul_def, Algebra.smul_def, mul_right_comm]
  congr 1
  have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [← Nat.cast_add_one, ← map_natCast (algebraMap R (R⟦X⟧)) (m + 1), ← map_mul,
    ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul, hfac, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hm1, one_mul]

/-- Bivariate formal power series
$\log\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)
= \sum_{m=1}^{\infty} \frac{1}{m} \left(\frac{1}{1 - X}\right)^m Y^m$
in `PowerSeries (R⟦X⟧)`. -/
noncomputable def negLogOneSub_bivSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun m ↦
    if m = 0 then 0
    else algebraMap ℚ R (m : ℚ)⁻¹ • ((PowerSeries.invOneSubPow R 1).val ^ m)

/-- Definitional unfolding of `negLogOneSub_bivSeries`. -/
theorem negLogOneSub_bivSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    negLogOneSub_bivSeries R = PowerSeries.mk fun m ↦
      if m = 0 then 0
      else algebraMap ℚ R (m : ℚ)⁻¹ • ((PowerSeries.invOneSubPow R 1).val ^ m) :=
  rfl

/-- Coefficient of $Y^m$ in `negLogOneSub_bivSeries R`. -/
@[simp, grind =]
theorem coeff_negLogOneSub_bivSeries (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ) :
    PowerSeries.coeff m (negLogOneSub_bivSeries R) =
      if m = 0 then 0
      else algebraMap ℚ R (m : ℚ)⁻¹ • ((PowerSeries.invOneSubPow R 1).val ^ m) :=
  PowerSeries.coeff_mk _ _

/-- Bivariate Taylor shift of $\log((1 - X)^{-1})$:
$\mathcal{T}\left(\log\left(\frac{1}{1 - X}\right)\right)
= \log\left(\frac{1}{1 - X}\right) + \log\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)$. -/
theorem taylorShift_negLogOneSub (R : Type*) [CommRing R] [Algebra ℚ R] :
    taylorShift (-(PowerSeries.log R).subst (-PowerSeries.X)) =
      PowerSeries.C (-(PowerSeries.log R).subst (-PowerSeries.X)) + negLogOneSub_bivSeries R := by
  set L₀ : R⟦X⟧ := -(PowerSeries.log R).subst (-PowerSeries.X)
  set U : R⟦X⟧ := (PowerSeries.invOneSubPow R 1).val
  have hL₀_deriv : PowerSeries.derivative (R := R) L₀ = U := by
    rw [show L₀ = PowerSeries.hyperharmonicSeries R 0 from
      (PowerSeries.hyperharmonicSeries_zero_eq_neg_log_subst_neg_X (R := R)).symm]
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_hyperharmonicSeries,
      Harmonic.hyperharmonic_zero_left_of_one_le (Nat.succ_pos n)]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.succ_eq_add_one, ← Nat.cast_add_one, ← map_natCast (algebraMap ℚ R) (n + 1),
      ← map_mul, inv_mul_cancel₀ hn1, map_one]
    simp [U, PowerSeries.invOneSubPow]
  have hbiv_deriv : PowerSeries.derivative (R := R⟦X⟧) (negLogOneSub_bivSeries R) =
      PowerSeries.C U * invOneSub_bivSeries R := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_derivative, coeff_negLogOneSub_bivSeries, PowerSeries.coeff_C_mul,
      coeff_invOneSub_bivSeries, pow_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hinv : algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul, inv_mul_cancel₀ hm1, map_one]
    have hinvR : algebraMap R (R⟦X⟧) (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) *
        ((m + 1 : ℕ) : R⟦X⟧) = 1 := by
      rw [← map_natCast (algebraMap R (R⟦X⟧)) (m + 1), ← map_mul, hinv, map_one]
    rw [← Nat.cast_add_one, mul_assoc, mul_comm (U * U ^ m), ← mul_assoc]
    change (algebraMap R (R⟦X⟧) (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) *
        ((m + 1 : ℕ) : R⟦X⟧)) * (U * U ^ m) = U * U ^ m
    rw [hinvR, one_mul]
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero =>
    simp [coeff_taylorShift, negLogOneSub_bivSeries_def]
  | succ m =>
    have h1 := congrArg (PowerSeries.coeff m) (derivative_taylorShift L₀)
    rw [PowerSeries.coeff_derivative, hL₀_deriv, taylorShift_invOneSub R] at h1
    have h2 := congrArg (PowerSeries.coeff m) hbiv_deriv
    rw [PowerSeries.coeff_derivative] at h2
    simp only [map_add, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, zero_add]
    have heq : PowerSeries.coeff (m + 1) (taylorShift L₀) * ((m + 1 : ℕ) : R⟦X⟧) =
        PowerSeries.coeff (m + 1) (negLogOneSub_bivSeries R) * ((m + 1 : ℕ) : R⟦X⟧) := by
      simpa only [← Nat.cast_add_one] using h1.trans h2.symm
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hinv : ((m + 1 : ℕ) : R⟦X⟧) *
        PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) = 1 := by
      rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧), ← map_mul,
        ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul, mul_inv_cancel₀ hm1, map_one, map_one]
    have hmul := congrArg (· * PowerSeries.C (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹)) heq
    rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
    exact hmul

/-- Bivariate generating-function identity in `PowerSeries (R⟦X⟧)`:
$\mathcal{T}\left(\sum_{n=0}^{\infty} H_n X^n\right)
= \left(\frac{1}{1 - X}\log\left(\frac{1}{1 - X}\right)\right)\frac{1}{1 - \frac{Y}{1 - X}}
  + \frac{1}{1 - X} \frac{1}{1 - \frac{Y}{1 - X}}
    \log\left(\frac{1}{1 - \frac{Y}{1 - X}}\right)$. -/
theorem taylorShift_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    taylorShift (PowerSeries.hyperharmonicSeries R 1) =
      PowerSeries.C (PowerSeries.hyperharmonicSeries R 1) * invOneSub_bivSeries R +
        PowerSeries.C (PowerSeries.invOneSubPow R 1).val *
          (invOneSub_bivSeries R * negLogOneSub_bivSeries R) := by
  rw [← invOneSub_mul_negLogOneSub_eq_harmonicSeries R, taylorShift_mul,
    taylorShift_invOneSub R, taylorShift_negLogOneSub R, map_mul, mul_add]
  ring

/-- Coefficient comparison of the bivariate harmonic series at $X^n Y^m$. -/
theorem coeff_coeff_taylorShift_harmonicSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    ((m + n).choose m : R) * algebraMap ℚ R (harmonic (n + m)) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (harmonic k) * (Nat.choose (m + n - k - 1) (n - k) : R) +
      algebraMap ℚ R (harmonic m) * ((n + m).choose n : R) := by
  have h15 := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F))
    (taylorShift_harmonicSeries R)
  rw [coeff_coeff_taylorShift, PowerSeries.coeff_hyperharmonicSeries,
    Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub 0 (n + m),
    add_zero, Nat.choose_self, Nat.cast_one, one_mul, harmonic_zero, sub_zero,
    show (n + m).choose m = (m + n).choose m by rw [add_comm]] at h15
  rw [h15, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    rw [PowerSeries.coeff_hyperharmonicSeries,
      Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub 0 k,
      add_zero, Nat.choose_self, Nat.cast_one, one_mul, harmonic_zero, sub_zero,
      coeff_invOneSub_bivSeries, coeff_invOneSub_pow R m (n - k),
      show m + (n - k) - 1 = m + n - k - 1 by omega]
  · have hm_prod : PowerSeries.coeff m (invOneSub_bivSeries R * negLogOneSub_bivSeries R) =
        algebraMap ℚ R (harmonic m) • ((PowerSeries.invOneSubPow R 1).val ^ m) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_range_reflect]
      have hprod_term : ∀ j ∈ Finset.range (m + 1),
          PowerSeries.coeff (m + 1 - 1 - j) (invOneSub_bivSeries R) *
            PowerSeries.coeff (m - (m + 1 - 1 - j)) (negLogOneSub_bivSeries R) =
          (if j = 0 then 0 else algebraMap ℚ R (j : ℚ)⁻¹) •
            ((PowerSeries.invOneSubPow R 1).val ^ m) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hm1j : m + 1 - 1 - j = m - j := by omega
        have hjj : m - (m - j) = j := Nat.sub_sub_self hjm
        rw [hm1j, hjj, coeff_invOneSub_bivSeries, coeff_negLogOneSub_bivSeries]
        cases j with
        | zero => simp
        | succ d =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
          rw [← mul_assoc, mul_comm ((PowerSeries.invOneSubPow R 1).val ^ (m - (d + 1))),
            mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
      rw [Finset.sum_congr rfl hprod_term, ← Finset.sum_smul]
      congr 1
      clear h15 hprod_term
      induction m with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero d)),
          harmonic_succ, map_add]
    rw [hm_prod, mul_smul_comm, ← pow_succ', PowerSeries.coeff_smul, smul_eq_mul,
      coeff_invOneSub_pow R (m + 1) n, show m + 1 + n - 1 = n + m by omega]

/-! ### 2. Theorem 2.2 and Hyperharmonic Corollary -/

/-- Recurrence relation for harmonic numbers: for any integers $m, n \ge 0$, over any
commutative $\mathbb{Q}$-algebra $R$,
$$\binom{m+n}{m} H_{n+m} = \sum_{k=0}^n H_k \binom{m + n - k - 1}{n - k}
+ H_m \binom{n + m}{n}.$$ -/
theorem choose_mul_harmonic_add {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    ((m + n).choose m : R) * algebraMap ℚ R (harmonic (n + m)) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (harmonic k) * (Nat.choose (m + n - k - 1) (n - k) : R) +
      algebraMap ℚ R (harmonic m) * ((n + m).choose n : R) :=
  coeff_coeff_taylorShift_harmonicSeries R m n

/-- Recurrence relation for harmonic numbers specialized to $\mathbb{Q}$. -/
theorem choose_mul_harmonic_add_rat (m n : ℕ) :
    ((m + n).choose m : ℚ) * harmonic (n + m) =
      ∑ k ∈ Finset.range (n + 1), harmonic k * (Nat.choose (m + n - k - 1) (n - k) : ℚ) +
        harmonic m * ((n + m).choose n : ℚ) := by
  simpa using choose_mul_harmonic_add (R := ℚ) m n

/-- Recurrence relation for harmonic numbers specialized to $\mathbb{R}$. -/
theorem choose_mul_harmonic_add_real (m n : ℕ) :
    ((m + n).choose m : ℝ) * (harmonic (n + m) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (harmonic k : ℝ) * (Nat.choose (m + n - k - 1) (n - k) : ℝ) +
      (harmonic m : ℝ) * ((n + m).choose n : ℝ) := by
  simpa using choose_mul_harmonic_add (R := ℝ) m n

/-- Hyperharmonic representation identity:
$H_n^{(m+1)} = \binom{n+m}{m}(H_{n+m} - H_m) = \sum_{k=0}^n H_k \binom{m + n - k - 1}{n - k}$
for all $m, n \ge 0$. -/
theorem hyperharmonic_succ_eq_sum_harmonic_mul_choose (m n : ℕ) :
    Harmonic.hyperharmonic (m + 1) n =
      ((n + m).choose m : ℚ) * (harmonic (n + m) - harmonic m) ∧
    ((n + m).choose m : ℚ) * (harmonic (n + m) - harmonic m) =
      ∑ k ∈ Finset.range (n + 1), harmonic k * (Nat.choose (m + n - k - 1) (n - k) : ℚ) := by
  have hbin_sym : (n + m).choose n = (n + m).choose m := by
    simpa [add_comm m n] using (Nat.choose_symm_add (a := m) (b := n)).symm
  refine ⟨(Harmonic.hyperharmonic_succ_left_eq_choose_mul_sub m n).trans (by rw [hbin_sym]), ?_⟩
  have h22 := choose_mul_harmonic_add_rat m n
  have hbin : (m + n).choose m = (n + m).choose m := by rw [add_comm m n]
  rw [hbin, hbin_sym] at h22
  linarith

end HarmonicRecurrence

end Papers.arxiv_2509_10404
