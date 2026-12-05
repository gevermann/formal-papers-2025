module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2505_03157.Defs
public import Papers.arxiv_2505_03157.GM1Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# G/M/1 Queue Moment Bounds, Foster Drift, and Lyapunov Admissibility

Formalizes the Lyapunov drift, positive recurrence, exterior exit bounds, and Assumption 1
admissibility verification for the G/M/1 queueing model from Section 3 (`lines 527–542`) of
`main.tex` (`arXiv:2505.03157`):

1. **Kernel bridges**: `gm1Kernel_real_apply_singleton` and `transProb_gm1Kernel` identifying the
   kernel singleton probabilities with `gm1Matrix`.
2. **Arrival-count moment bounds**: `sum_nat_mul_gm1Beta_ge` and `sum_sq_mul_gm1Beta_le`.
3. **Foster–Lyapunov drift and positive recurrence**: `gm1_foster_drift_linear`,
   `gm1_drift_linear`, `gm1_drift_quad`, and `gm1_isPositiveRecurrent` via
   `ProbabilityTheory.Kernel.isPositiveRecurrent_of_foster_real`.
4. **Exterior boundary formulas and admissibility**: `gm1_exterior_boundary_pow`,
   `gm1_exterior_boundary_linear`, `gm1_exterior_boundary_quad`, `gm1_isLyapunovAdmissible` on
   `A = Set.Iic a` (`200 ≤ a`), together with the `Set.Iio a` counterexamples
   `gm1_setIio_ext₁_counterexample` and `gm1_setIio_not_isLyapunovAdmissible`.

## Main declarations

* `Papers.«arxiv-2505.03157».gm1Kernel_real_apply_singleton`,
  `Papers.«arxiv-2505.03157».transProb_gm1Kernel`.
* `Papers.«arxiv-2505.03157».sum_nat_mul_gm1Beta_ge`,
  `Papers.«arxiv-2505.03157».sum_sq_mul_gm1Beta_le`.
* `Papers.«arxiv-2505.03157».gm1_foster_drift_linear`,
  `Papers.«arxiv-2505.03157».gm1_drift_linear`, `Papers.«arxiv-2505.03157».gm1_drift_quad`,
  `Papers.«arxiv-2505.03157».gm1_isPositiveRecurrent`.
* `Papers.«arxiv-2505.03157».gm1_exterior_boundary_pow`,
  `Papers.«arxiv-2505.03157».gm1_exterior_boundary_linear`,
  `Papers.«arxiv-2505.03157».gm1_exterior_boundary_quad`,
  `Papers.«arxiv-2505.03157».gm1_isLyapunovAdmissible`.
* `Papers.«arxiv-2505.03157».gm1_setIio_ext₁_counterexample`,
  `Papers.«arxiv-2505.03157».gm1_setIio_not_isLyapunovAdmissible`.

## Source correspondence

* Section 3, `lines 527–542` of `main.tex` (`arXiv:2505.03157`).

## Formalization notes

* In `line 536` of `main.tex` (`arXiv:2505.03157`), `A` is written
  as `{0, 1, ..., a - 1}` (`Set.Iio a`), whereas `lines 538–540` evaluate `h_i(x)` as `0` on
  `0 ≤ x ≤ a - 1` and `300 \beta_0 (a + 1)^{3 - i}` at `x = a`. For every `a ≥ 1` (including
  `a = 1000`), `ext₁` fails at `x = a - 1 ∈ Set.Iio a` (`gm1_setIio_ext₁_counterexample`,
  `gm1_setIio_not_isLyapunovAdmissible`), whereas `A = {0, 1, ..., a} = Set.Iic a` satisfies all
  Assumption 1 bounds (`gm1_isLyapunovAdmissible`) for `200 ≤ a`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03157

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open scoped BigOperators ENNReal

/-! ### 1. Kernel transition bridges and moment bounds -/

/-- Real-valued singleton measure evaluation `(gm1Kernel x).real {y} = gm1Matrix x y`. -/
@[simp, grind =]
theorem gm1Kernel_real_apply_singleton (x y : ℕ) :
    (gm1Kernel x).real {y} = gm1Matrix x y := by
  rw [Measure.real_def, gm1Kernel_apply_singleton, ENNReal.toReal_ofReal (gm1Matrix_nonneg x y)]

/-- `transProb gm1Kernel x y` coincides with `gm1Matrix x y`. -/
@[simp, grind =]
theorem transProb_gm1Kernel (x y : ℕ) :
    transProb gm1Kernel x y = gm1Matrix x y := by
  rw [transProb_def, gm1Kernel_apply_singleton, ENNReal.toReal_ofReal (gm1Matrix_nonneg x y)]

private noncomputable abbrev gm1Integrand (i : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ)

private lemma continuous_gm1Integrand (i : ℕ) : Continuous (gm1Integrand i) := by
  fun_prop

private lemma intervalIntegrable_gm1Integrand (i : ℕ) (a b : ℝ) :
    IntervalIntegrable (gm1Integrand i) volume a b :=
  (continuous_gm1Integrand i).intervalIntegrable a b

private lemma sum_range_nat_mul_pow_div_factorial (n : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (t ^ i / (Nat.factorial i : ℝ)) =
      t * ∑ j ∈ Finset.range n, t ^ j / (Nat.factorial j : ℝ) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hfac : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast
  field_simp

private lemma sum_range_sq_mul_pow_div_factorial_le (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * (t ^ i / (Nat.factorial i : ℝ)) ≤
      (t ^ 2 + t) * Real.exp t := by
  have hsplit : ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * (t ^ i / (Nat.factorial i : ℝ)) =
      t * (∑ k ∈ Finset.range x, (k : ℝ) * (t ^ k / (Nat.factorial k : ℝ))) +
        t * (∑ k ∈ Finset.range x, t ^ k / (Nat.factorial k : ℝ)) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp
    ring
  rw [hsplit]
  have hlin : ∑ k ∈ Finset.range x, (k : ℝ) * (t ^ k / (Nat.factorial k : ℝ)) ≤
      t * Real.exp t := by
    cases x with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg ht (Real.exp_nonneg t)
    | succ m =>
      rw [sum_range_nat_mul_pow_div_factorial]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ht m) ht
  have hzer : ∑ k ∈ Finset.range x, t ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t :=
    Real.sum_le_exp_of_nonneg ht x
  calc t * (∑ k ∈ Finset.range x, (k : ℝ) * (t ^ k / (Nat.factorial k : ℝ))) +
        t * (∑ k ∈ Finset.range x, t ^ k / (Nat.factorial k : ℝ))
      ≤ t * (t * Real.exp t) + t * Real.exp t :=
        add_le_add (mul_le_mul_of_nonneg_left hlin ht) (mul_le_mul_of_nonneg_left hzer ht)
    _ = (t ^ 2 + t) * Real.exp t := by ring

private lemma sum_nat_mul_gm1Beta_ge_of_thirteen {x : ℕ} (hx : 13 ≤ x) :
    201 / 200 - 1 / (10 : ℝ) ^ 6 ≤ ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i := by
  let err : ℝ → ℝ := fun t ↦
    t - t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ)
  have herr_cont : Continuous err := by
    dsimp only [err]
    fun_prop
  have herr_le : ∀ t ∈ Icc (0 : ℝ) gm1Lam,
      err t ≤ 2 * t ^ 14 / (Nat.factorial 13 : ℝ) := by
    intro t ht
    have hnorm : ‖(t : ℂ)‖ / ((13 : ℕ).succ : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1, gm1Lam_def] at *
      linarith [ht.2]
    have hbound := Complex.exp_bound' (x := (t : ℂ)) (n := 13) hnorm
    have hcast : ‖(Complex.exp (t : ℂ) -
          ∑ m ∈ Finset.range 13, (t : ℂ) ^ m / (m.factorial : ℂ))‖ =
        |Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)| := by
      have hre : Complex.exp (t : ℂ) -
            ∑ m ∈ Finset.range 13, (t : ℂ) ^ m / (m.factorial : ℂ) =
          ((Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg ht.1] at hbound
    have hnonneg : 0 ≤ Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ) :=
      sub_nonneg.mpr (Real.sum_le_exp_of_nonneg ht.1 13)
    rw [abs_of_nonneg hnonneg] at hbound
    have herr_eq : err t =
        t * Real.exp (-t) *
          (Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)) := by
      dsimp only [err]
      rw [mul_sub, mul_assoc t (Real.exp (-t)) (Real.exp t),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_assoc]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    rw [herr_eq]
    have hstep1 : t * Real.exp (-t) *
          (Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)) ≤
        t * 1 * (Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le ht.1) hnonneg
    have hstep2 : t * 1 * (Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)) ≤
        t * 1 * (t ^ 13 / (Nat.factorial 13 : ℝ) * 2) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg ht.1 zero_le_one)
    calc t * Real.exp (-t) *
          (Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ))
        ≤ t * 1 * (t ^ 13 / (Nat.factorial 13 : ℝ) * 2) := hstep1.trans hstep2
      _ = 2 * t ^ 14 / (Nat.factorial 13 : ℝ) := by ring
  have hint_err : IntervalIntegrable err volume 0 gm1Lam :=
    herr_cont.intervalIntegrable 0 gm1Lam
  have hint_ub : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 14 / (Nat.factorial 13 : ℝ))
      volume 0 gm1Lam := by
    have hc : Continuous (fun t : ℝ ↦ 2 * t ^ 14 / (Nat.factorial 13 : ℝ)) := by fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have hint_mono := intervalIntegral.integral_mono_on gm1Lam_nonneg hint_err hint_ub herr_le
  have hint_ub_val : ∫ t in (0 : ℝ)..gm1Lam, 2 * t ^ 14 / (Nat.factorial 13 : ℝ) =
      2 * gm1Lam ^ 15 / (15 * (Nat.factorial 13 : ℝ)) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
        HasDerivAt (fun s : ℝ ↦ 2 * s ^ 15 / (15 * (Nat.factorial 13 : ℝ)))
          (2 * t ^ 14 / (Nat.factorial 13 : ℝ)) t := by
      intro t _
      have hpow := ((hasDerivAt_pow 15 t).const_mul 2).div_const (15 * (Nat.factorial 13 : ℝ))
      refine hpow.congr_deriv ?_
      have hfac : (Nat.factorial 13 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 13)
      push_cast
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ub]
    simp
  have hint_id : ∫ t in (0 : ℝ)..gm1Lam, t = gm1Lam ^ 2 / 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      intro t _
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    have hint_id0 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 gm1Lam :=
      continuous_id.intervalIntegrable 0 gm1Lam
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_id0]
    simp
  have hint_sum_eq :
      ∫ t in (0 : ℝ)..gm1Lam,
        t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ) =
      ∑ i ∈ Finset.range 14,
        (i : ℝ) * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := by
    have hfun : (fun t : ℝ ↦
          t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ)) =
        fun t ↦ ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Integrand i t := by
      ext t
      calc t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ)
          = Real.exp (-t) * (t * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ)) := by ring
        _ = Real.exp (-t) *
              ∑ i ∈ Finset.range 14, (i : ℝ) * (t ^ i / (Nat.factorial i : ℝ)) := by
            rw [sum_range_nat_mul_pow_div_factorial]
        _ = ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Integrand i t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro i _
      exact (intervalIntegrable_gm1Integrand i 0 gm1Lam).const_mul _
  have hint_id_part : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 gm1Lam :=
    continuous_id.intervalIntegrable 0 gm1Lam
  have hint_sum_part : IntervalIntegrable
      (fun t : ℝ ↦ t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ))
      volume 0 gm1Lam := by
    have hc : Continuous (fun t : ℝ ↦
        t * Real.exp (-t) * ∑ j ∈ Finset.range 13, t ^ j / (Nat.factorial j : ℝ)) := by fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have herr_int_eq : ∫ t in (0 : ℝ)..gm1Lam, err t =
      gm1Lam ^ 2 / 2 - ∑ i ∈ Finset.range 14,
        (i : ℝ) * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := by
    dsimp only [err]
    rw [intervalIntegral.integral_sub hint_id_part hint_sum_part, hint_id, hint_sum_eq]
  rw [herr_int_eq, hint_ub_val] at hint_mono
  have hscale : gm1Lam / 2 - ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Beta i ≤
      2 * gm1Lam ^ 14 / (15 * (Nat.factorial 13 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr gm1Lam_nonneg)
    have hne : gm1Lam ≠ 0 := gm1Lam_pos.ne'
    have hlhs : gm1Lam⁻¹ * (gm1Lam ^ 2 / 2 - ∑ i ∈ Finset.range 14,
        (i : ℝ) * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ)) =
        gm1Lam / 2 - ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Beta i := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · field_simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gm1Beta_def]
        ring
    have hrhs : gm1Lam⁻¹ * (2 * gm1Lam ^ 15 / (15 * (Nat.factorial 13 : ℝ))) =
        2 * gm1Lam ^ 14 / (15 * (Nat.factorial 13 : ℝ)) := by
      field_simp
    linarith [hmul]
  have herr_num : 2 * gm1Lam ^ 14 / (15 * (Nat.factorial 13 : ℝ)) ≤ 1 / (10 : ℝ) ^ 6 := by
    rw [gm1Lam_def]
    norm_num [Nat.factorial]
  have h14 : 201 / 200 - 1 / (10 : ℝ) ^ 6 ≤ ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Beta i := by
    have hlam2 : gm1Lam / 2 = 201 / 200 := by rw [gm1Lam_def]; norm_num
    linarith
  have hsub : ∑ i ∈ Finset.range 14, (i : ℝ) * gm1Beta i ≤
      ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg i) (gm1Beta_nonneg i)
  exact h14.trans hsub

/-- First-moment lower bound for the arrival weights `gm1Beta` when `201 ≤ x`. -/
theorem sum_nat_mul_gm1Beta_ge (x : ℕ) (hx : 201 ≤ x) :
    1 + (1 : ℝ) / 300 ≤ ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i := by
  have h := sum_nat_mul_gm1Beta_ge_of_thirteen (x := x) (by omega)
  linarith

private lemma sum_sq_mul_gm1Beta_le_exact (x : ℕ) :
    ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Beta i ≤ 23517 / 10000 := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) gm1Lam,
      ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Integrand i t ≤ t ^ 2 + t := by
    intro t ht
    have hle := sum_range_sq_mul_pow_div_factorial_le x ht.1
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-t))
    have hre : Real.exp (-t) * ((t ^ 2 + t) * Real.exp t) = t ^ 2 + t := by
      calc Real.exp (-t) * ((t ^ 2 + t) * Real.exp t)
          = (t ^ 2 + t) * (Real.exp (-t) * Real.exp t) := by ring
        _ = t ^ 2 + t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hre, Finset.mul_sum] at hmul
    refine (le_of_eq ?_).trans hmul
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Integrand i t)
      volume 0 gm1Lam := by
    have hc : Continuous
        (fun t : ℝ ↦ ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Integrand i t) := by
      fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 + t) volume 0 gm1Lam := by
    have hc : Continuous (fun t : ℝ ↦ t ^ 2 + t) := by fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have hint_mono := intervalIntegral.integral_mono_on gm1Lam_nonneg hint_lhs hint_rhs hpt
  have hint_lhs_val :
      ∫ t in (0 : ℝ)..gm1Lam, ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Integrand i t =
        ∑ i ∈ Finset.range (x + 1),
          (i : ℝ) ^ 2 * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro i _
      exact (intervalIntegrable_gm1Integrand i 0 gm1Lam).const_mul _
  have hint_rhs_val :
      ∫ t in (0 : ℝ)..gm1Lam, (t ^ 2 + t) = gm1Lam ^ 3 / 3 + gm1Lam ^ 2 / 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 + s ^ 2 / 2) (t ^ 2 + t) t := by
      intro t _
      have h1 := (hasDerivAt_pow 3 t).div_const 3
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h12 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 + s ^ 2 / 2)
          (3 * t ^ (3 - 1) / 3 + 2 * t ^ (2 - 1) / 2) t := h1.add h2
      refine h12.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
    simp
  rw [hint_lhs_val, hint_rhs_val] at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr gm1Lam_nonneg)
  have hlhs : gm1Lam⁻¹ * ∑ i ∈ Finset.range (x + 1),
      (i : ℝ) ^ 2 * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) =
      ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Beta i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gm1Beta_def]
    ring
  have hrhs : gm1Lam⁻¹ * (gm1Lam ^ 3 / 3 + gm1Lam ^ 2 / 2) = 23517 / 10000 := by
    have hne : gm1Lam ≠ 0 := gm1Lam_pos.ne'
    have hsimp : gm1Lam⁻¹ * (gm1Lam ^ 3 / 3 + gm1Lam ^ 2 / 2) = gm1Lam ^ 2 / 3 + gm1Lam / 2 := by
      field_simp
    rw [hsimp, gm1Lam_def]
    norm_num
  linarith [hmul]

/-- Second-moment upper bound for the arrival weights `gm1Beta`. -/
theorem sum_sq_mul_gm1Beta_le (x : ℕ) :
    ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Beta i ≤ 236 / 100 := by
  exact (sum_sq_mul_gm1Beta_le_exact x).trans (by norm_num)

private lemma gm1Beta_two_ge_one_hundredth : (1 : ℝ) / 100 ≤ gm1Beta 2 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hexp3 : Real.exp 3 < 27 := by
    calc Real.exp 3 = Real.exp ((3 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
      _ < 3 ^ 3 := by gcongr
      _ = 27 := by norm_num
  have hpt : ∀ t ∈ Icc (0 : ℝ) gm1Lam, t ^ 2 / 54 ≤ gm1Integrand 2 t := by
    intro t ht
    have ht3 : t ≤ 3 := ht.2.trans (by rw [gm1Lam_def]; norm_num)
    have hexp_le : Real.exp t < 27 := (Real.exp_le_exp.mpr ht3).trans_lt hexp3
    have hexp_neg : 1 / 27 < Real.exp (-t) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos t) hexp_le
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    change t ^ 2 / 54 ≤ Real.exp (-t) * t ^ 2 / (Nat.factorial 2 : ℝ)
    rw [hfac2]
    calc t ^ 2 / 54 = (1 / 27) * t ^ 2 / 2 := by ring
      _ ≤ Real.exp (-t) * t ^ 2 / 2 := by gcongr
  have hint_lb : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 / 54) volume 0 gm1Lam := by
    have hc : Continuous (fun t : ℝ ↦ t ^ 2 / 54) := by fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have hint_mono := intervalIntegral.integral_mono_on gm1Lam_nonneg hint_lb
    (intervalIntegrable_gm1Integrand 2 0 gm1Lam) hpt
  have hint_lb_val : ∫ t in (0 : ℝ)..gm1Lam, t ^ 2 / 54 = gm1Lam ^ 3 / 162 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 162) (t ^ 2 / 54) t := by
      intro t _
      have h := (hasDerivAt_pow 3 t).div_const 162
      refine h.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lb]
    simp
  rw [hint_lb_val] at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr gm1Lam_nonneg)
  have hne : gm1Lam ≠ 0 := gm1Lam_pos.ne'
  have hlhs : gm1Lam⁻¹ * (gm1Lam ^ 3 / 162) = gm1Lam ^ 2 / 162 := by field_simp
  have hrhs : gm1Lam⁻¹ * ∫ t in (0 : ℝ)..gm1Lam, gm1Integrand 2 t = gm1Beta 2 := by
    rw [gm1Beta_def]
  rw [hlhs, hrhs] at hmul
  have hnum : (1 : ℝ) / 100 ≤ gm1Lam ^ 2 / 162 := by
    rw [gm1Lam_def]
    norm_num
  exact hnum.trans hmul

/-! ### 3. Foster–Lyapunov drift bounds and positive recurrence -/

private lemma summable_gm1Matrix_mul (x : ℕ) (f : ℕ → ℝ) :
    Summable (fun y : ℕ ↦ gm1Matrix x y * f y) := by
  refine summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ ?_
  rw [Finset.mem_range, not_lt] at hy
  rw [gm1Matrix_of_gt (by omega), zero_mul]

private lemma summable_gm1Matrix_mul_ite (x : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℝ) : Summable (fun y : ℕ ↦ if p y then gm1Matrix x y * f y else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (x + 2)) fun y hy ↦ ?_
  rw [Finset.mem_range, not_lt] at hy
  by_cases hys : p y
  · rw [ite_eq_left hys, gm1Matrix_of_gt (by omega), zero_mul]
  · rw [ite_eq_right hys]

private lemma tsum_gm1Matrix_mul_eq_sum_range (x : ℕ) {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∑' y : ℕ, gm1Matrix x y * f y =
      ∑ i ∈ Finset.range (x + 1), gm1Beta i * f (x + 1 - i) := by
  have hzero : ∀ y ∉ Finset.range (x + 2), gm1Matrix x y * f y = 0 := fun y hy ↦ by
    rw [Finset.mem_range, not_lt] at hy
    rw [gm1Matrix_of_gt (by omega), zero_mul]
  rw [tsum_eq_sum hzero, show x + 2 = x + 1 + 1 from rfl, Finset.sum_range_succ',
    hf0, mul_zero, add_zero]
  have hcongr : ∑ k ∈ Finset.range (x + 1), gm1Matrix x (k + 1) * f (k + 1) =
      ∑ k ∈ Finset.range (x + 1), gm1Beta (x + 1 - 1 - k) * f (x + 1 - (x + 1 - 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [gm1Matrix_of_pos_le (Nat.succ_pos k) (by omega)]
    have heq1 : x + 1 - (k + 1) = x + 1 - 1 - k := by omega
    have heq2 : x + 1 - (x + 1 - 1 - k) = k + 1 := by omega
    rw [heq1, heq2]
  rw [hcongr, Finset.sum_range_reflect (fun i ↦ gm1Beta i * f (x + 1 - i)) (x + 1)]

private lemma gm1_linear_sum_range_le {x : ℕ} (hx : 201 ≤ x) :
    ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ)) ≤
      300 * (x : ℝ) - 1 := by
  have hexpand : ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ)) =
      300 * (((x : ℝ) + 1) * (∑ i ∈ Finset.range (x + 1), gm1Beta i) -
        ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i) := by
    have hterm : ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range (x + 1),
          (300 * ((x : ℝ) + 1) * gm1Beta i - 300 * ((i : ℝ) * gm1Beta i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hcast : ((x + 1 - i : ℕ) : ℝ) = (x : ℝ) + 1 - (i : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hsum1 : ∑ i ∈ Finset.range (x + 1), gm1Beta i ≤ 1 := (sum_gm1Beta_lt_one x).le
  have hsum2 : 1 + (1 : ℝ) / 300 ≤ ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i :=
    sum_nat_mul_gm1Beta_ge x hx
  have hx0 : 0 ≤ (x : ℝ) + 1 := by positivity
  calc ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ))
      = 300 * (((x : ℝ) + 1) * (∑ i ∈ Finset.range (x + 1), gm1Beta i) -
          ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i) := hexpand
    _ ≤ 300 * (((x : ℝ) + 1) * 1 - (1 + 1 / 300)) := by nlinarith
    _ = 300 * (x : ℝ) - 1 := by ring

private lemma tsum_compl_Iic_le_sum_range (x : ℕ) {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑' y : ℕ, (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * f y else 0) ≤
      ∑ i ∈ Finset.range (x + 1), gm1Beta i * f (x + 1 - i) := by
  classical
  have hzero : ∀ y ∉ Finset.range (x + 2),
      (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * f y else 0) = 0 := fun y hy ↦ by
    rw [Finset.mem_range, not_lt] at hy
    by_cases hyc : y ∈ (Set.Iic 200 : Set ℕ)ᶜ
    · rw [ite_eq_left hyc, gm1Matrix_of_gt (by omega), zero_mul]
    · rw [ite_eq_right hyc]
  rw [tsum_eq_sum hzero]
  have hle_pos : ∑ y ∈ Finset.range (x + 2),
        (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * f y else 0) ≤
      ∑ y ∈ Finset.range (x + 2), (if 0 < y then gm1Matrix x y * f y else 0) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ (Set.Iic 200 : Set ℕ)ᶜ
    · have hy0 : 0 < y := by simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy; omega
      rw [ite_eq_left hy, ite_eq_left hy0]
    · rw [ite_eq_right hy]
      by_cases hy0 : 0 < y
      · rw [ite_eq_left hy0]; exact mul_nonneg (gm1Matrix_nonneg x y) (hf y)
      · rw [ite_eq_right hy0]
  refine hle_pos.trans_eq ?_
  rw [show x + 2 = x + 1 + 1 from rfl, Finset.sum_range_succ', ite_eq_right (lt_irrefl 0),
    add_zero]
  have hcongr : ∑ k ∈ Finset.range (x + 1),
        (if 0 < k + 1 then gm1Matrix x (k + 1) * f (k + 1) else 0) =
      ∑ k ∈ Finset.range (x + 1), gm1Beta (x + 1 - 1 - k) * f (x + 1 - (x + 1 - 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [ite_eq_left (Nat.succ_pos k), gm1Matrix_of_pos_le (Nat.succ_pos k) (by omega)]
    have heq1 : x + 1 - (k + 1) = x + 1 - 1 - k := by omega
    have heq2 : x + 1 - (x + 1 - 1 - k) = k + 1 := by omega
    rw [heq1, heq2]
  rw [hcongr, Finset.sum_range_reflect (fun i ↦ gm1Beta i * f (x + 1 - i)) (x + 1)]

/-- Full Foster–Lyapunov linear drift for `V(x) = 300 * x` outside `K = Set.Iic 200` under
`gm1Kernel`. -/
theorem gm1_foster_drift_linear (x : ℕ) (hx : x ∉ Set.Iic 200) :
    Summable (fun y : ℕ ↦ (gm1Kernel x).real {y} * (300 * (y : ℝ))) ∧
      1 + ∑' y : ℕ, (gm1Kernel x).real {y} * (300 * (y : ℝ)) ≤ 300 * (x : ℝ) := by
  have hx201 : 201 ≤ x := by simp only [Set.mem_Iic, not_le] at hx; omega
  simp_rw [gm1Kernel_real_apply_singleton]
  refine ⟨summable_gm1Matrix_mul x _, ?_⟩
  have hsum : ∑' y : ℕ, gm1Matrix x y * (300 * (y : ℝ)) =
      ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ)) :=
    tsum_gm1Matrix_mul_eq_sum_range x (by simp)
  linarith [gm1_linear_sum_range_le hx201]

/-- Linear Lyapunov drift for `g₂(x) = 300 * x` outside `K = Set.Iic 200`. -/
theorem gm1_drift_linear (x : ℕ) (hx : x ∉ Set.Iic 200) :
    Summable (fun y : ℕ ↦
      if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ)) else 0) ∧
    ∑' y : ℕ, (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ)) else 0) ≤
      300 * (x : ℝ) - 1 := by
  refine ⟨summable_gm1Matrix_mul_ite x _ _, ?_⟩
  have hfoster := gm1_foster_drift_linear x hx
  simp_rw [gm1Kernel_real_apply_singleton] at hfoster
  have hle : ∑' y : ℕ,
        (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ)) else 0) ≤
      ∑' y : ℕ, gm1Matrix x y * (300 * (y : ℝ)) := by
    refine Summable.tsum_le_tsum (fun y ↦ ?_) (summable_gm1Matrix_mul_ite x _ _) hfoster.1
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (gm1Matrix_nonneg x y) (by positivity)
  linarith [hfoster.2]

private lemma gm1_quad_full_sum_bound {x : ℕ} (hx : 13 ≤ x) :
    ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ) ^ 2) ≤
      300 * (((x : ℝ) ^ 2 + 2 * (x : ℝ) + 1) -
        (2 * (x : ℝ) + 2) * (201 / 200 - 1 / (10 : ℝ) ^ 6) + 23517 / 10000) := by
  have hexpand : ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ) ^ 2) =
      300 * (((x : ℝ) ^ 2 + 2 * (x : ℝ) + 1) * (∑ i ∈ Finset.range (x + 1), gm1Beta i) -
        (2 * (x : ℝ) + 2) * (∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i) +
        ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Beta i) := by
    have hterm : ∑ i ∈ Finset.range (x + 1), gm1Beta i * (300 * ((x + 1 - i : ℕ) : ℝ) ^ 2) =
        ∑ i ∈ Finset.range (x + 1),
          (300 * ((x : ℝ) ^ 2 + 2 * (x : ℝ) + 1) * gm1Beta i -
            300 * (2 * (x : ℝ) + 2) * ((i : ℝ) * gm1Beta i) +
            300 * ((i : ℝ) ^ 2 * gm1Beta i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hcast : ((x + 1 - i : ℕ) : ℝ) = (x : ℝ) + 1 - (i : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hcast]
      ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hexpand]
  have hsum0 : ∑ i ∈ Finset.range (x + 1), gm1Beta i ≤ 1 := (sum_gm1Beta_lt_one x).le
  have hsum1 : 201 / 200 - 1 / (10 : ℝ) ^ 6 ≤
      ∑ i ∈ Finset.range (x + 1), (i : ℝ) * gm1Beta i :=
    sum_nat_mul_gm1Beta_ge_of_thirteen hx
  have hsum2 : ∑ i ∈ Finset.range (x + 1), (i : ℝ) ^ 2 * gm1Beta i ≤ 23517 / 10000 :=
    sum_sq_mul_gm1Beta_le_exact x
  have hc0 : 0 ≤ (x : ℝ) ^ 2 + 2 * (x : ℝ) + 1 := by positivity
  have hc1 : 0 ≤ 2 * (x : ℝ) + 2 := by positivity
  nlinarith

/-- Quadratic Lyapunov drift for `g₁(x) = 300 * x^2` with `r(x) = x` outside `K = Set.Iic 200`. -/
theorem gm1_drift_quad (x : ℕ) (hx : x ∉ Set.Iic 200) :
    Summable (fun y : ℕ ↦
      if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ 2) else 0) ∧
    ∑' y : ℕ, (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ 2) else 0) ≤
      300 * (x : ℝ) ^ 2 - (x : ℝ) := by
  have hx201 : 201 ≤ x := by simp only [Set.mem_Iic, not_le] at hx; omega
  refine ⟨summable_gm1Matrix_mul_ite x _ _, ?_⟩
  rcases eq_or_lt_of_le hx201 with rfl | hx202
  · have hzero : ∀ y ∉ Finset.range 203,
        (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix 201 y * (300 * (y : ℝ) ^ 2) else 0) = 0 :=
      fun y hy ↦ by
        rw [Finset.mem_range, not_lt] at hy
        by_cases hyc : y ∈ (Set.Iic 200 : Set ℕ)ᶜ
        · rw [ite_eq_left hyc, gm1Matrix_of_gt (by omega), zero_mul]
        · rw [ite_eq_right hyc]
    rw [tsum_eq_sum hzero]
    have hsplit : ∑ y ∈ Finset.range 203,
          (if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix 201 y * (300 * (y : ℝ) ^ 2) else 0) +
          gm1Matrix 201 200 * (300 * (200 : ℝ) ^ 2) ≤
        ∑ y ∈ Finset.range 203, (if 0 < y then gm1Matrix 201 y * (300 * (y : ℝ) ^ 2) else 0) := by
      have hsingle : gm1Matrix 201 200 * (300 * (200 : ℝ) ^ 2) =
          ∑ y ∈ Finset.range 203,
            (if y = 200 then gm1Matrix 201 200 * (300 * (200 : ℝ) ^ 2) else 0) := by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by decide))]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy200 : y = 200
      · subst hy200
        have hnot : (200 : ℕ) ∉ (Set.Iic 200 : Set ℕ)ᶜ := by simp
        rw [ite_eq_right hnot, ite_eq_left rfl, zero_add, ite_eq_left (by decide)]
        norm_num
      · by_cases hyc : y ∈ (Set.Iic 200 : Set ℕ)ᶜ
        · have hy0 : 0 < y := by
            simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hyc; omega
          rw [ite_eq_left hyc, ite_eq_right hy200, add_zero, ite_eq_left hy0]
        · rw [ite_eq_right hyc, ite_eq_right hy200, add_zero]
          by_cases hy0 : 0 < y
          · rw [ite_eq_left hy0]; exact mul_nonneg (gm1Matrix_nonneg 201 y) (by positivity)
          · rw [ite_eq_right hy0]
    have hfull_eq :
        ∑ y ∈ Finset.range 203, (if 0 < y then gm1Matrix 201 y * (300 * (y : ℝ) ^ 2) else 0) =
          ∑ i ∈ Finset.range 202, gm1Beta i * (300 * ((202 - i : ℕ) : ℝ) ^ 2) := by
      rw [show (203 : ℕ) = 202 + 1 from rfl, Finset.sum_range_succ',
        ite_eq_right (lt_irrefl 0), add_zero]
      have hcongr : ∑ k ∈ Finset.range 202,
            (if 0 < k + 1 then gm1Matrix 201 (k + 1) * (300 * ((k + 1 : ℕ) : ℝ) ^ 2) else 0) =
          ∑ k ∈ Finset.range 202,
            gm1Beta (202 - 1 - k) * (300 * ((202 - (202 - 1 - k) : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [ite_eq_left (Nat.succ_pos k), gm1Matrix_of_pos_le (Nat.succ_pos k) (by omega)]
        have heq1 : 201 + 1 - (k + 1) = 202 - 1 - k := by omega
        have heq2 : 202 - (202 - 1 - k) = k + 1 := by omega
        rw [heq1, heq2]
      rw [hcongr, Finset.sum_range_reflect (fun i ↦ gm1Beta i * (300 * ((202 - i : ℕ) : ℝ) ^ 2))
        202]
    have hfull_le := gm1_quad_full_sum_bound (x := 201) (by decide)
    have h200_val : gm1Matrix 201 200 = gm1Beta 2 := by
      rw [gm1Matrix_of_pos_le (by decide) (by decide)]
    have hdrop : (1 : ℝ) / 100 * (300 * (200 : ℝ) ^ 2) ≤
        gm1Matrix 201 200 * (300 * (200 : ℝ) ^ 2) := by
      rw [h200_val]
      exact mul_le_mul_of_nonneg_right gm1Beta_two_ge_one_hundredth (by positivity)
    rw [hfull_eq] at hsplit
    norm_num at hfull_le
    have h200_num : (120000 : ℝ) ≤ gm1Matrix 201 200 * (300 * (200 : ℝ) ^ 2) := by
      have hcalc : (120000 : ℝ) = (1 : ℝ) / 100 * (300 * (200 : ℝ) ^ 2) := by norm_num
      exact hcalc ▸ hdrop
    have hsum_le : (∑ y ∈ Finset.range 203,
          if y ∈ (Set.Iic 200 : Set ℕ)ᶜ then gm1Matrix 201 y * (300 * (y : ℝ) ^ 2) else 0) ≤
        15150124539 / 1250 - 120000 :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl h200_num).trans (hsplit.trans hfull_le))
    refine hsum_le.trans ?_
    norm_num
  · have hle := tsum_compl_Iic_le_sum_range x (f := fun y : ℕ ↦ 300 * (y : ℝ) ^ 2)
      fun y ↦ by positivity
    have hfull := gm1_quad_full_sum_bound (x := x) (by omega)
    have hxreal : (202 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx202
    linarith

/-- Every state `x : ℕ` of `gm1Kernel` is positive recurrent. -/
theorem gm1_isPositiveRecurrent : ∀ x : ℕ, gm1Kernel.IsPositiveRecurrent x := by
  intro x
  refine isPositiveRecurrent_of_foster_real gm1Kernel (Set.Iic 200) (Set.finite_Iic 200)
    ⟨0, Nat.zero_le 200⟩ 1 zero_lt_one (fun y ↦ 300 * (y : ℝ)) (fun y ↦ by positivity)
    gm1_foster_drift_linear (fun a _ ↦ ?_) x
  simp_rw [gm1Kernel_real_apply_singleton]
  exact summable_gm1Matrix_mul a _

/-! ### 4. Exterior boundaries, Lyapunov admissibility, and `Set.Iio` counterexample -/

/-- Exact exterior boundary on `A = Set.Iic a` for `y ↦ 300 * y^k`:
`∑_{y ∈ A^c} gm1Matrix x y * (300 * y^k) = 300 * gm1Beta 0 * (a + 1)^k` at `x = a` and `0` for
`x < a`. -/
theorem gm1_exterior_boundary_pow (a k x : ℕ) (hx : x ∈ Set.Iic a) :
    Summable (fun y : ℕ ↦
      if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ k) else 0) ∧
    ∑' y : ℕ, (if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ k) else 0) =
      if x = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ k) else 0 := by
  refine ⟨summable_gm1Matrix_mul_ite x _ _, ?_⟩
  have hxa : x ≤ a := hx
  split_ifs with heq
  · subst heq
    rw [tsum_eq_single (x + 1)]
    · have hnot : (x + 1 : ℕ) ∈ (Set.Iic x : Set ℕ)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
        omega
      rw [ite_eq_left hnot, gm1Matrix_succ_self]
      push_cast
      ring
    · intro y hy
      by_cases hyc : y ∈ (Set.Iic x : Set ℕ)ᶜ
      · have hgt : x + 1 < y := by
          simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hyc
          omega
        rw [ite_eq_left hyc, gm1Matrix_of_gt hgt, zero_mul]
      · rw [ite_eq_right hyc]
  · rw [tsum_congr fun y ↦ ?_, tsum_zero]
    by_cases hyc : y ∈ (Set.Iic a : Set ℕ)ᶜ
    · have hgt : x + 1 < y := by
        simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hyc
        omega
      rw [ite_eq_left hyc, gm1Matrix_of_gt hgt, zero_mul]
    · rw [ite_eq_right hyc]

/-- Exact exterior boundary `h₂` on `A = Set.Iic a` for `g₂(y) = 300 * y`. -/
theorem gm1_exterior_boundary_linear (a x : ℕ) (hx : x ∈ Set.Iic a) :
    Summable (fun y : ℕ ↦
      if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ)) else 0) ∧
    ∑' y : ℕ, (if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ)) else 0) =
      if x = a then 300 * gm1Beta 0 * (a + 1 : ℝ) else 0 := by
  simpa only [pow_one] using gm1_exterior_boundary_pow a 1 x hx

/-- Exact exterior boundary `h₁` on `A = Set.Iic a` for `g₁(y) = 300 * y^2`. -/
theorem gm1_exterior_boundary_quad (a x : ℕ) (hx : x ∈ Set.Iic a) :
    Summable (fun y : ℕ ↦
      if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ 2) else 0) ∧
    ∑' y : ℕ, (if y ∈ (Set.Iic a : Set ℕ)ᶜ then gm1Matrix x y * (300 * (y : ℝ) ^ 2) else 0) =
      if x = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ 2) else 0 :=
  gm1_exterior_boundary_pow a 2 x hx

private lemma indicator_transProb_gm1Kernel_eq_ite (s : Set ℕ) (x : ℕ) (f : ℕ → ℝ)
    [DecidablePred (· ∈ s)] :
    s.indicator (fun y ↦ transProb gm1Kernel x y * f y) =
      fun y ↦ if y ∈ s then gm1Matrix x y * f y else 0 := by
  ext y
  by_cases hy : y ∈ s
  · simp [Set.indicator_of_mem, hy]
  · simp [Set.indicator_of_notMem, hy]

/-- For every `a ≥ 200`, `A = Set.Iic a` and `K = Set.Iic 200` satisfy `IsLyapunovAdmissible`
for `gm1Kernel` with `z = 0`, `r(x) = x`, `g₁(x) = 300 * x^2`, `g₂(x) = 300 * x`, and the exact
exterior exit bounds `h₁, h₂`. -/
theorem gm1_isLyapunovAdmissible (a : ℕ) (ha : 200 ≤ a) :
    IsLyapunovAdmissible gm1Kernel 0 (Set.Iic a) (Set.Iic 200)
      (fun x ↦ (x : ℝ)) (fun x ↦ 300 * (x : ℝ) ^ 2) (fun x ↦ 300 * (x : ℝ))
      (fun x ↦ if x = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ 2) else 0)
      (fun x ↦ if x = a then 300 * gm1Beta 0 * (a + 1 : ℝ) else 0) :=
  { finite_trunc := Set.finite_Iic a
    finite_core := Set.finite_Iic 200
    mem_core := Nat.zero_le 200
    core_subset := Set.Iic_subset_Iic.mpr ha
    nonneg_cost := fun x ↦ Nat.cast_nonneg x
    nonneg_lyap₁ := fun _ ↦ by positivity
    nonneg_lyap₂ := fun _ ↦ by positivity
    nonneg_ext₁ := fun x ↦ by
      split_ifs
      · have hb := gm1Beta_nonneg 0; positivity
      · exact le_rfl
    nonneg_ext₂ := fun x ↦ by
      split_ifs
      · have hb := gm1Beta_nonneg 0; positivity
      · exact le_rfl
    summable_drift₁ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_drift_quad x hx).1
    drift₁ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_drift_quad x hx).2
    summable_drift₂ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_drift_linear x hx).1
    drift₂ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_drift_linear x hx).2
    summable_ext₁ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_exterior_boundary_quad a x hx).1
    ext₁ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_exterior_boundary_quad a x hx).2.le
    summable_ext₂ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_exterior_boundary_linear a x hx).1
    ext₂ := fun x hx ↦ by
      rw [indicator_transProb_gm1Kernel_eq_ite]
      exact (gm1_exterior_boundary_linear a x hx).2.le }

/-- At `x = a - 1 ∈ Set.Iio a` (for `1 ≤ a`), the exterior exit sum of `300 * y^2` out of
`Set.Iio a` is strictly positive (specifically `300 * gm1Beta 0 * a^2`). -/
theorem gm1_setIio_ext₁_counterexample (a : ℕ) (ha : 1 ≤ a) :
    (a - 1) ∈ Set.Iio a ∧
      0 < ∑' y : ℕ, (Set.Iio a)ᶜ.indicator
        (fun y ↦ transProb gm1Kernel (a - 1) y * (300 * (y : ℝ) ^ 2)) y := by
  refine ⟨by simp only [Set.mem_Iio]; omega, ?_⟩
  have hsum :
      ∑' y : ℕ, (Set.Iio a)ᶜ.indicator
        (fun y ↦ transProb gm1Kernel (a - 1) y * (300 * (y : ℝ) ^ 2)) y =
        300 * gm1Beta 0 * (a : ℝ) ^ 2 := by
    rw [tsum_eq_single a]
    · have ha_mem : a ∈ (Set.Iio a : Set ℕ)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, le_refl]
      rw [Set.indicator_of_mem ha_mem, transProb_gm1Kernel,
        gm1Matrix_of_pos_le ha (by omega), show a - 1 + 1 - a = 0 by omega]
      ring
    · intro y hy
      by_cases hyc : y ∈ (Set.Iio a : Set ℕ)ᶜ
      · have hgt : (a - 1) + 1 < y := by
          simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt] at hyc
          omega
        rw [Set.indicator_of_mem hyc, transProb_gm1Kernel, gm1Matrix_of_gt hgt, zero_mul]
      · rw [Set.indicator_of_notMem hyc]
  rw [hsum]
  have hbeta : 0 < gm1Beta 0 := gm1Beta_pos 0
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- For every `a ≥ 1`, the half-open interval `Set.Iio a` is not Lyapunov-admissible with the
exterior bounds `h₁, h₂`, because `ext₁` fails at `x = a - 1 ∈ Set.Iio a`. -/
theorem gm1_setIio_not_isLyapunovAdmissible (a : ℕ) (ha : 1 ≤ a) :
    ¬ IsLyapunovAdmissible gm1Kernel 0 (Set.Iio a) (Set.Iic 200)
      (fun x ↦ (x : ℝ)) (fun x ↦ 300 * (x : ℝ) ^ 2) (fun x ↦ 300 * (x : ℝ))
      (fun x ↦ if x = a then 300 * gm1Beta 0 * ((a + 1 : ℝ) ^ 2) else 0)
      (fun x ↦ if x = a then 300 * gm1Beta 0 * (a + 1 : ℝ) else 0) := by
  intro hadm
  obtain ⟨hmem, hpos⟩ := gm1_setIio_ext₁_counterexample a ha
  have hle := hadm.ext₁ (a - 1) hmem
  have hne : a - 1 ≠ a := by omega
  split_ifs at hle with heq
  · exact absurd heq hne
  · exact absurd (hpos.trans_le hle) (lt_irrefl 0)

end Papers.arxiv_2505_03157
