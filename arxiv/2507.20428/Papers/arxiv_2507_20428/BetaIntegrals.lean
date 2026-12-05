module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A BBP-type formula for the
   remainder of the Madhava-Gregory-Leibniz series", arXiv:2507.20428,
   https://arxiv.org/abs/2507.20428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_20428.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Beta Integrals, Rational Reductions, and Remainder Integrals for `arXiv:2507.20428`

This module establishes the beta-integral representation of the base-16 Pochhammer series
components `bbpSeriesComponent q n`, the polynomial and Sophie Germain rational identities used in
Sections 3 and 4, and the integral evaluations for the Madhava-Gregory-Leibniz remainder
`leibnizRemainder n` and the alternating harmonic remainder `log2Remainder n`.

## Main declarations

* `integral_beta_nat_eq_inv_ascFactorial`: evaluation of `∫ u in 0..1, u^(a-1) * (1-u)^(m-1)` as
  `(m - 1)! / (a)_m`.
* `intervalIntegrable_bbpComponent_integrand`, `bbpSeriesComponent_eq_integral`: integral
  representation of `bbpSeriesComponent q n`.
* `leibnizPoly`, `leibnizPoly_def`, `leibnizPoly_div_eq`, `sophieGermain_div_eq`,
  `leibnizPoly_div_eq_of_mem_Icc`: Section 3 weight polynomial and Sophie Germain simplification.
* `log2Poly`, `log2Poly_def`, `log2Poly_div_eq`, `log2Poly_div_eq_of_mem_Icc`: Section 4 weight
  polynomial and rational simplification.
* `integral_pow_div_one_add_sq_eq_leibnizRemainder`,
  `integral_one_sub_pow_div_sq_eq_leibnizRemainder`, `tendsto_sum_pow_div_one_add_sq`: Section 3
  remainder integral and series identities for `leibnizRemainder n`.
* `integral_two_mul_pow_div_one_add_sq_eq_log2Remainder`,
  `integral_one_sub_pow_mul_two_div_sq_eq_log2Remainder`, `tendsto_sum_two_div_two_mul`:
  Section 4 remainder integral and series identities for `log2Remainder n`.

## Source correspondence

Formalizes the integral and algebraic reductions from
`BBPP_V16.tex` (`arXiv:2507.20428`):
* Section 3, `\label{eq:sum-to-integral}`: `integral_beta_nat_eq_inv_ascFactorial`,
  `bbpSeriesComponent_eq_integral`.
* Section 3, rational and integral reductions: `leibnizPoly`, `leibnizPoly_div_eq`,
  `sophieGermain_div_eq`, `integral_one_sub_pow_div_sq_eq_leibnizRemainder`,
  `integral_pow_div_one_add_sq_eq_leibnizRemainder`, `tendsto_sum_pow_div_one_add_sq`.
* Section 4, `\label{eq:log-reduce}` and remainder integral: `log2Poly`, `log2Poly_div_eq`,
  `integral_one_sub_pow_mul_two_div_sq_eq_log2Remainder`,
  `integral_two_mul_pow_div_one_add_sq_eq_log2Remainder`, `tendsto_sum_two_div_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20428

open scoped Nat

/-! ### 1. Beta Integral Evaluation and Series-to-Integral Representation -/

private lemma prod_range_add_eq_ascFactorial (a m : ℕ) :
    ∏ j ∈ Finset.range m, ((a : ℂ) + (j : ℂ)) = ((a.ascFactorial m : ℕ) : ℂ) := by
  induction m with
  | zero => simp [Nat.ascFactorial_zero]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, mul_comm]

/-- Beta integral evaluation for positive integer parameters:
`∫ u in 0..1, u^(a - 1) * (1 - u)^(m - 1) = (m - 1)! / (a)_m`. -/
theorem integral_beta_nat_eq_inv_ascFactorial {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (m - 1) =
      ((m - 1)! : ℝ) / ((a.ascFactorial m : ℕ) : ℝ) := by
  have ha_re : 0 < ((a : ℂ)).re := by
    rw [Complex.natCast_re]
    exact Nat.cast_pos.mpr ha
  have hbeta := Complex.betaIntegral_eval_nat_add_one_right ha_re (m - 1)
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [hm_eq, prod_range_add_eq_ascFactorial] at hbeta
  have hcast_exp_a : (a : ℂ) - 1 = ((a - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub ha]
    push_cast
    ring
  have hcast_exp_m : (((m - 1 : ℕ) : ℂ) + 1) - 1 = ((m - 1 : ℕ) : ℂ) := by ring
  have hint_eq : Complex.betaIntegral (a : ℂ) ((m - 1 : ℕ) + 1) =
      ((∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (m - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral]
    have hfun :
        (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) * (1 - (u : ℂ)) ^ (((m - 1 : ℕ) : ℂ) + 1 - 1)) =
        fun u : ℝ ↦ (((u ^ (a - 1) * (1 - u) ^ (m - 1) : ℝ) : ℂ)) := by
      ext u
      rw [hcast_exp_a, hcast_exp_m, Complex.cpow_natCast, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hfun, intervalIntegral.integral_ofReal]
  rw [hint_eq] at hbeta
  have hrhs : ((((m - 1)! : ℕ) : ℂ) / ((a.ascFactorial m : ℕ) : ℂ)) =
      ((((m - 1)! : ℝ) / ((a.ascFactorial m : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hrhs] at hbeta
  exact Complex.ofReal_inj.mp hbeta

/-- Interval integrability of the BBP series-component integrand on `[0, 1]`. -/
theorem intervalIntegrable_bbpComponent_integrand (q n : ℕ) :
    IntervalIntegrable
      (fun u : ℝ ↦ u ^ (q - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16)))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
  intro u hu
  have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
  linarith

/-- Integral representation of the base-16 Pochhammer series component `bbpSeriesComponent q n`
for `1 ≤ q` and `1 ≤ n`. -/
theorem bbpSeriesComponent_eq_integral {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    bbpSeriesComponent q n =
      (1 / ((2 * n - 1)! : ℝ)) *
        ∫ u in (0 : ℝ)..1, u ^ (q - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16)) := by
  let G : ℕ → ℝ → ℝ := fun k u ↦
    (1 / (16 : ℝ) ^ k) * (u ^ (8 * k + q - 1) * (1 - u) ^ (2 * n - 1))
  have hmeas : ∀ k : ℕ,
      MeasureTheory.AEStronglyMeasurable (G k) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    fun k ↦ (by fun_prop : Continuous (G k)).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.uIoc (0 : ℝ) 1 → ‖G k u‖ ≤ (1 / (16 : ℝ)) ^ k := fun k ↦ by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    have hpow1 : u ^ (8 * k + q - 1) ≤ 1 := pow_le_one₀ hu0 hu1
    have hpow2 : (1 - u) ^ (2 * n - 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith)
    have hprod_nn : 0 ≤ u ^ (8 * k + q - 1) * (1 - u) ^ (2 * n - 1) :=
      mul_nonneg (pow_nonneg hu0 _) (pow_nonneg (sub_nonneg.mpr hu1) _)
    have hprod_le : u ^ (8 * k + q - 1) * (1 - u) ^ (2 * n - 1) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg hu0 _) hpow2).trans hpow1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hprod_nn), ← one_div_pow]
    exact mul_le_of_le_one_right (by positivity) hprod_le
  have hsum_bound : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.uIoc (0 : ℝ) 1 → Summable (fun k : ℕ ↦ (1 / (16 : ℝ)) ^ k) :=
    Filter.Eventually.of_forall fun _ _ ↦
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlim : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      HasSum (fun k : ℕ ↦ G k u)
        (u ^ (q - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))) := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu8_nn : 0 ≤ u ^ 8 / 16 := div_nonneg (pow_nonneg hu.1.le 8) (by norm_num)
    have hu8_lt : u ^ 8 / 16 < 1 := by
      have : u ^ 8 ≤ 1 := pow_le_one₀ hu.1.le hu.2
      linarith
    have hgeom := (hasSum_geometric_of_lt_one hu8_nn hu8_lt).mul_left
      (u ^ (q - 1) * (1 - u) ^ (2 * n - 1))
    rw [← one_div] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    dsimp [G]
    rw [div_pow, ← pow_mul, show 8 * k + q - 1 = (q - 1) + 8 * k by omega, pow_add]
    ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ (1 / (16 : ℝ)) ^ k) hmeas hbound hsum_bound intervalIntegrable_const hlim
  have hscaled := hdom.mul_left (1 / ((2 * n - 1)! : ℝ))
  have hfac_ne : (((2 * n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ k : ℕ,
      (1 / (16 : ℝ) ^ k) * (1 / (((8 * k + q).ascFactorial (2 * n) : ℕ) : ℝ)) =
        (1 / ((2 * n - 1)! : ℝ)) * (∫ u in (0 : ℝ)..1, G k u) := fun k ↦ by
    dsimp [G]
    rw [intervalIntegral.integral_const_mul,
      integral_beta_nat_eq_inv_ascFactorial (a := 8 * k + q) (m := 2 * n) (by omega) (by omega)]
    field_simp [hfac_ne]
  have hscaled' := hscaled.congr_fun hterm
  rw [bbpSeriesComponent_def]
  exact hscaled'.tsum_eq

/-! ### 2. Polynomial and Sophie Germain Rational Identities -/

/-- The weight polynomial `P(u) = 8 - 4u² - 4u³ - 2u⁴ + u⁶ + u⁷` appearing in the integral
reduction for `leibnizRemainder n`. -/
def leibnizPoly (u : ℝ) : ℝ :=
  8 - 4 * u ^ 2 - 4 * u ^ 3 - 2 * u ^ 4 + u ^ 6 + u ^ 7

/-- Definitional unfolding of `leibnizPoly`. -/
theorem leibnizPoly_def (u : ℝ) :
    leibnizPoly u = 8 - 4 * u ^ 2 - 4 * u ^ 3 - 2 * u ^ 4 + u ^ 6 + u ^ 7 :=
  rfl

/-- Algebraic reduction of `leibnizPoly u / (1 - u⁸ / 16)`. -/
theorem leibnizPoly_div_eq {u : ℝ} (hu1 : 1 - u ^ 8 / 16 ≠ 0) (hu2 : 1 + u ^ 4 / 4 ≠ 0) :
    leibnizPoly u / (1 - u ^ 8 / 16) =
      (-4) * (u - 1) * ((u ^ 2 + 2 * u + 2) / (1 + u ^ 4 / 4)) := by
  rw [leibnizPoly_def, mul_div_assoc', div_eq_div_iff hu1 hu2]
  ring

/-- Sophie Germain rational identity `(u² + 2u + 2) / (1 + u⁴ / 4) = 4 / (u² - 2u + 2)`. -/
theorem sophieGermain_div_eq {u : ℝ} (hu1 : 1 + u ^ 4 / 4 ≠ 0)
    (hu2 : u ^ 2 - 2 * u + 2 ≠ 0) :
    (u ^ 2 + 2 * u + 2) / (1 + u ^ 4 / 4) = 4 / (u ^ 2 - 2 * u + 2) := by
  rw [div_eq_div_iff hu1 hu2]
  ring

/-- Combined rational reduction on `u ∈ [0, 1]` for `leibnizPoly`. -/
theorem leibnizPoly_div_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    leibnizPoly u / (1 - u ^ 8 / 16) = 16 * (1 - u) / (u ^ 2 - 2 * u + 2) := by
  have hu1 : 1 - u ^ 8 / 16 ≠ 0 := by
    have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  have hu2 : 1 + u ^ 4 / 4 ≠ 0 := by
    have h4 : 0 ≤ u ^ 4 := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]
      positivity
    linarith
  have hu3 : u ^ 2 - 2 * u + 2 ≠ 0 := by
    have hsq : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    linarith
  rw [leibnizPoly_div_eq hu1 hu2, sophieGermain_div_eq hu2 hu3]
  ring

/-- The weight polynomial `P'(u) = 1 + u + u² / 2 - u⁴ / 4 - u⁵ / 4 - u⁶ / 8` appearing in the
integral reduction for `log2Remainder n`. -/
noncomputable def log2Poly (u : ℝ) : ℝ :=
  1 + u + (1 / 2) * u ^ 2 - (1 / 4) * u ^ 4 - (1 / 4) * u ^ 5 - (1 / 8) * u ^ 6

/-- Definitional unfolding of `log2Poly`. -/
theorem log2Poly_def (u : ℝ) :
    log2Poly u =
      1 + u + (1 / 2) * u ^ 2 - (1 / 4) * u ^ 4 - (1 / 4) * u ^ 5 - (1 / 8) * u ^ 6 :=
  rfl

/-- Algebraic reduction `log2Poly u / (1 - u⁸ / 16) = 2 / (u² - 2u + 2)`. -/
theorem log2Poly_div_eq {u : ℝ} (hu1 : 1 - u ^ 8 / 16 ≠ 0) (hu2 : u ^ 2 - 2 * u + 2 ≠ 0) :
    log2Poly u / (1 - u ^ 8 / 16) = 2 / (u ^ 2 - 2 * u + 2) := by
  rw [log2Poly_def, div_eq_div_iff hu1 hu2]
  ring

/-- Rational reduction on `u ∈ [0, 1]` for `log2Poly`. -/
theorem log2Poly_div_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    log2Poly u / (1 - u ^ 8 / 16) = 2 / (u ^ 2 - 2 * u + 2) := by
  have hu1 : 1 - u ^ 8 / 16 ≠ 0 := by
    have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  have hu2 : u ^ 2 - 2 * u + 2 ≠ 0 := by
    have hsq : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
    linarith
  exact log2Poly_div_eq hu1 hu2

/-! ### 3. Section 3 Remainder Integral for `leibnizRemainder n` -/

private lemma intervalIntegrable_pow_div_one_add_sq (k : ℕ) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ k / (1 + v ^ 2)) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v _ ↦ by positivity

/-- Evaluation `∫ v in 0..1, v^(2n) / (1 + v²) = (-1)^n * leibnizRemainder n`. -/
theorem integral_pow_div_one_add_sq_eq_leibnizRemainder (n : ℕ) :
    ∫ v in (0 : ℝ)..1, v ^ (2 * n) / (1 + v ^ 2) = (-1 : ℝ) ^ n * leibnizRemainder n := by
  induction n with
  | zero =>
    have hfun : (fun v : ℝ ↦ v ^ (2 * 0) / (1 + v ^ 2)) =
        fun v : ℝ ↦ ((1 : ℝ) + v ^ 2)⁻¹ := by
      ext v
      simp [one_div]
    rw [hfun, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero,
      pow_zero, one_mul, leibnizRemainder_zero]
  | succ n ih =>
    have hadd_fn : (fun v : ℝ ↦ v ^ (2 * (n + 1)) / (1 + v ^ 2) + v ^ (2 * n) / (1 + v ^ 2)) =
        fun v : ℝ ↦ v ^ (2 * n) := by
      ext v
      have hv : 1 + v ^ 2 ≠ 0 := by positivity
      rw [← add_div, div_eq_iff hv]
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      ring
    have hsum :
        (∫ v in (0 : ℝ)..1, v ^ (2 * (n + 1)) / (1 + v ^ 2)) +
          (∫ v in (0 : ℝ)..1, v ^ (2 * n) / (1 + v ^ 2)) =
        1 / (2 * (n : ℝ) + 1) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_pow_div_one_add_sq (2 * (n + 1)))
        (intervalIntegrable_pow_div_one_add_sq (2 * n)),
        hadd_fn, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      rfl
    have hp : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [ih] at hsum
    rw [leibnizRemainder_succ n, pow_succ]
    have hrhs :
        (-1 : ℝ) ^ n * (-1) * (leibnizRemainder n - (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) / (2 * (n : ℝ) + 1) -
            (-1 : ℝ) ^ n * leibnizRemainder n := by
      ring
    rw [hrhs, hp]
    linarith

/-- Substitution `v = 1 - u` version of the Section 3 remainder integral:
`∫ u in 0..1, (1 - u)^(2n) / (u² - 2u + 2) = (-1)^n * leibnizRemainder n`. -/
theorem integral_one_sub_pow_div_sq_eq_leibnizRemainder (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * n) / (u ^ 2 - 2 * u + 2) =
      (-1 : ℝ) ^ n * leibnizRemainder n := by
  have hcongr : (fun u : ℝ ↦ (1 - u) ^ (2 * n) / (u ^ 2 - 2 * u + 2)) =
      fun u : ℝ ↦ (1 - u) ^ (2 * n) / (1 + (1 - u) ^ 2) := by
    ext u
    ring_nf
  rw [hcongr,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (2 * n) / (1 + v ^ 2)) 1,
    sub_self, sub_zero, integral_pow_div_one_add_sq_eq_leibnizRemainder]

/-- Series expansion of the Section 3 remainder integral:
`∑_{j=0}^{M-1} (-1)^j / (2n + 2j + 1) → ∫ v in 0..1, v^(2n) / (1 + v²)`. -/
theorem tendsto_sum_pow_div_one_add_sq (n : ℕ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / (2 * (n : ℝ) + 2 * (j : ℝ) + 1))
      Filter.atTop (nhds (∫ v in (0 : ℝ)..1, v ^ (2 * n) / (1 + v ^ 2))) := by
  rw [integral_pow_div_one_add_sq_eq_leibnizRemainder]
  exact tendsto_sum_leibnizRemainder_shift n

/-! ### 4. Section 4 Remainder Integral for `log2Remainder n` -/

private lemma intervalIntegrable_pow_mul_two_div (k : ℕ) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ k * (2 / (v ^ 2 + 1))) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div continuousOn_const (by fun_prop)
    fun v _ ↦ by positivity)

/-- Evaluation `∫ v in 0..1, v^(2n - 1) * (2 / (v² + 1)) = (-1)^(n - 1) * log2Remainder n` for
`1 ≤ n`. -/
theorem integral_two_mul_pow_div_one_add_sq_eq_log2Remainder {n : ℕ} (hn : 1 ≤ n) :
    ∫ v in (0 : ℝ)..1, v ^ (2 * n - 1) * (2 / (v ^ 2 + 1)) =
      (-1 : ℝ) ^ (n - 1) * log2Remainder n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hfun : (fun v : ℝ ↦ v ^ (2 * 1 - 1) * (2 / (v ^ 2 + 1))) =
        fun v : ℝ ↦ 2 * (v / ((1 : ℝ) ^ 2 + v ^ 2)) := by
      ext v
      norm_num
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      integral_id_div_sq_add_sq (c := 1) one_ne_zero]
    norm_num [Real.log_one]
    ring
  | succ m hm ih =>
    have hadd_fn :
        (fun v : ℝ ↦
          v ^ (2 * (m + 1) - 1) * (2 / (v ^ 2 + 1)) + v ^ (2 * m - 1) * (2 / (v ^ 2 + 1))) =
        fun v : ℝ ↦ 2 * v ^ (2 * m - 1) := by
      ext v
      have hv : v ^ 2 + 1 ≠ 0 := by positivity
      rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]
      field_simp [hv]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_int :
        ∫ v in (0 : ℝ)..1, (2 : ℝ) * v ^ (2 * m - 1) = 1 / (m : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        ring
      rw [hcast]
      field_simp [hm_ne]
    have hsum :
        (∫ v in (0 : ℝ)..1, v ^ (2 * (m + 1) - 1) * (2 / (v ^ 2 + 1))) +
          (∫ v in (0 : ℝ)..1, v ^ (2 * m - 1) * (2 / (v ^ 2 + 1))) =
        1 / (m : ℝ) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_pow_mul_two_div (2 * (m + 1) - 1))
        (intervalIntegrable_pow_mul_two_div (2 * m - 1)),
        hadd_fn, hpow_int]
    have hp : (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [ih] at hsum
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, log2Remainder_succ hm]
    have hrhs :
        (-1 : ℝ) ^ (m - 1) * (-1) * (log2Remainder m - (-1 : ℝ) ^ (m - 1) / (m : ℝ)) =
          ((-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1)) / (m : ℝ) -
            (-1 : ℝ) ^ (m - 1) * log2Remainder m := by
      ring
    rw [hrhs, hp]
    linarith

/-- Substitution `v = 1 - u` version of the Section 4 remainder integral:
`∫ u in 0..1, (1 - u)^(2n - 1) * (2 / (u² - 2u + 2)) = (-1)^(n - 1) * log2Remainder n` for
`1 ≤ n`. -/
theorem integral_one_sub_pow_mul_two_div_sq_eq_log2Remainder {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * n - 1) * (2 / (u ^ 2 - 2 * u + 2)) =
      (-1 : ℝ) ^ (n - 1) * log2Remainder n := by
  have hcongr : (fun u : ℝ ↦ (1 - u) ^ (2 * n - 1) * (2 / (u ^ 2 - 2 * u + 2))) =
      fun u : ℝ ↦ (1 - u) ^ (2 * n - 1) * (2 / ((1 - u) ^ 2 + 1)) := by
    ext u
    ring_nf
  rw [hcongr,
    intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ v ^ (2 * n - 1) * (2 / (v ^ 2 + 1))) 1,
    sub_self, sub_zero, integral_two_mul_pow_div_one_add_sq_eq_log2Remainder hn]

/-- Series expansion of the Section 4 remainder integral for `1 ≤ n`:
`∑_{j=0}^{M-1} (-1)^j / (n + j) → ∫ v in 0..1, v^(2n - 1) * (2 / (v² + 1))`. -/
theorem tendsto_sum_two_div_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((n : ℝ) + (j : ℝ)))
      Filter.atTop (nhds (∫ v in (0 : ℝ)..1, v ^ (2 * n - 1) * (2 / (v ^ 2 + 1)))) := by
  rw [integral_two_mul_pow_div_one_add_sq_eq_log2Remainder hn]
  exact tendsto_sum_log2Remainder_shift hn

end Papers.arxiv_2507_20428
