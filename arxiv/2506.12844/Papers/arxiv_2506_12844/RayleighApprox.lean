module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2506_12844.Defs

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Euler–Maclaurin and Rayleigh Density Approximation for Parallel Pollard Rho

This module develops the analytic properties of the Rayleigh density $Q_q$, its moments and
summability, the uniform piecewise-linear Euler–Maclaurin sum-vs-integral bound
(`\label{lemma:sum-integral}`) used in Section 3 (`\label{sec:int-approx}`) of Finn Rudolph,
*Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`), and an
explicit counterexample to the second-derivative formula displayed in the proof of Lemma 1.

## Main declarations

* `Papers.«arxiv-2506.12844».rayleighDensity_nonneg`,
  `Papers.«arxiv-2506.12844».rayleighDensity_pos`,
  `Papers.«arxiv-2506.12844».rayleighDensity_le_three_div_sqrt`,
  `Papers.«arxiv-2506.12844».hasDerivAt_rayleighDensity`,
  `Papers.«arxiv-2506.12844».hasDerivAt_linear_mul_rayleighDensity`,
  `Papers.«arxiv-2506.12844».hasDerivAt_linear_mul_rayleighDensity_deriv`,
  `Papers.«arxiv-2506.12844».integrableOn_rayleighDensity_Ioi`,
  `Papers.«arxiv-2506.12844».integrableOn_mul_rayleighDensity_Ioi`,
  `Papers.«arxiv-2506.12844».integral_rayleighDensity_Ioi`,
  `Papers.«arxiv-2506.12844».integral_rayleighDensity_Ioi_eq_one`,
  `Papers.«arxiv-2506.12844».integral_mul_rayleighDensity_Ioi`,
  `Papers.«arxiv-2506.12844».summable_rayleighDensity`,
  `Papers.«arxiv-2506.12844».summable_mul_rayleighDensity`:
  calculus, normalization, first moment, tail integral, and discrete summability of $Q_q$.
* `Papers.«arxiv-2506.12844».piecewiseLinear_eventually_affine`,
  `Papers.«arxiv-2506.12844».piecewiseLinear_abs_le`,
  `Papers.«arxiv-2506.12844».integrableOn_piecewiseLinear_mul_rayleighDensity`,
  `Papers.«arxiv-2506.12844».summable_piecewiseLinear_mul_rayleighDensity`,
  `Papers.«arxiv-2506.12844».rayleighSumOn_sub_rayleighIntegralOn_bound`,
  `Papers.«arxiv-2506.12844».isBigO_rayleighSumOn_sub_rayleighIntegralOn`: structural decomposition
  and uniform $O(1)$ Euler–Maclaurin sum-vs-integral bound over all $a \le b$ and $q \ge 1$ for
  fixed piecewise linear functions on $[0, \infty)$.
* `Papers.«arxiv-2506.12844».iteratedDeriv_mul_rayleighDensity_two_ne_paper`: explicit discrepancy
  witness at $q = 2, g(s) = s, s = 1$ for the second-derivative display in Lemma 1's proof.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 3, `\label{lemma:sum-integral}` (`\label{eq:lemma-eumac}`):
    `rayleighSumOn_sub_rayleighIntegralOn_bound`,
    `isBigO_rayleighSumOn_sub_rayleighIntegralOn`.

## Formalization notes

* **Second derivative display in Lemma 1 proof (Section 3, line 489, `arXiv:2506.12844v1`)**:
  the coefficient of $s^2 g'(s)$ in $h''(s)$ is $-2 / q^2$ rather than $-1 / q^3$
  (`hasDerivAt_linear_mul_rayleighDensity_deriv`, `iteratedDeriv_mul_rayleighDensity_two_ne_paper`).
-/

@[expose] public section

namespace Papers.arxiv_2506_12844

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat Topology

/-! ### 1. Rayleigh Density Calculus, Moments, and Tail Bounds -/

/-- Nonnegativity of $Q_q(s) = \frac{s}{q} e^{-s^2/(2q)}$ for $q > 0$ and $s \ge 0$. -/
theorem rayleighDensity_nonneg {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    0 ≤ rayleighDensity q s := by
  rw [rayleighDensity_apply]
  exact mul_nonneg (div_nonneg hs hq.le) (Real.exp_pos _).le

/-- Strict positivity of $Q_q(s)$ for $q > 0$ and $s > 0$. -/
theorem rayleighDensity_pos {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    0 < rayleighDensity q s := by
  rw [rayleighDensity_apply]
  exact mul_pos (div_pos hs hq) (Real.exp_pos _)

private lemma scaled_pow_mul_exp_neg_le (k : ℕ) {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    (s / Real.sqrt q) ^ k * Real.exp (-s ^ 2 / (2 * q)) ≤ 1 + (2 : ℝ) ^ k * (k ! : ℝ) := by
  set u : ℝ := s / Real.sqrt q
  have hu : 0 ≤ u := div_nonneg hs (Real.sqrt_pos.mpr hq).le
  have hsq : u ^ 2 = s ^ 2 / q := by
    rw [div_pow, Real.sq_sqrt hq.le]
  have hy : 0 ≤ s ^ 2 / (2 * q) := by positivity
  have hfac := Real.pow_div_factorial_le_exp (s ^ 2 / (2 * q)) hy k
  have hpow2k : (s ^ 2 / q) ^ k * Real.exp (-(s ^ 2 / (2 * q))) ≤ (2 : ℝ) ^ k * (k ! : ℝ) := by
    have hmul : (s ^ 2 / (2 * q)) ^ k ≤ Real.exp (s ^ 2 / (2 * q)) * (k ! : ℝ) := by
      rwa [div_le_iff₀ (by positivity)] at hfac
    calc (s ^ 2 / q) ^ k * Real.exp (-(s ^ 2 / (2 * q)))
        = (2 : ℝ) ^ k * (s ^ 2 / (2 * q)) ^ k * Real.exp (-(s ^ 2 / (2 * q))) := by
          rw [show s ^ 2 / q = 2 * (s ^ 2 / (2 * q)) by ring, mul_pow]
      _ ≤ (2 : ℝ) ^ k * (Real.exp (s ^ 2 / (2 * q)) * (k ! : ℝ)) *
          Real.exp (-(s ^ 2 / (2 * q))) := by gcongr
      _ = (2 : ℝ) ^ k * (k ! : ℝ) *
          (Real.exp (s ^ 2 / (2 * q)) * Real.exp (-(s ^ 2 / (2 * q)))) := by ring
      _ = (2 : ℝ) ^ k * (k ! : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hupow : u ^ k ≤ 1 + u ^ (2 * k) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (pow_le_one₀ hu hu1).trans (le_add_of_nonneg_right (by positivity))
    · have hk : k ≤ 2 * k := by omega
      exact (pow_le_pow_right₀ hu1.le hk).trans (le_add_of_nonneg_left zero_le_one)
  have hexp_eq : -s ^ 2 / (2 * q) = -(s ^ 2 / (2 * q)) := by ring
  rw [hexp_eq]
  calc u ^ k * Real.exp (-(s ^ 2 / (2 * q)))
      ≤ (1 + u ^ (2 * k)) * Real.exp (-(s ^ 2 / (2 * q))) := by gcongr
    _ = Real.exp (-(s ^ 2 / (2 * q))) + (u ^ 2) ^ k * Real.exp (-(s ^ 2 / (2 * q))) := by
        rw [pow_mul]; ring
    _ ≤ 1 + (2 : ℝ) ^ k * (k ! : ℝ) := by
        refine add_le_add ?_ (by simpa [hsq] using hpow2k)
        rw [Real.exp_neg, inv_le_one_iff₀]
        exact Or.inr (Real.one_le_exp hy)

/-- Uniform scaled bound $s^k e^{-s^2 / (2q)} \le C_k q^{k/2}$ for $q > 0$ and $s \ge 0$. -/
lemma pow_mul_exp_neg_div_le (k : ℕ) {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    s ^ k * Real.exp (-s ^ 2 / (2 * q)) ≤ (1 + (2 : ℝ) ^ k * (k ! : ℝ)) * q ^ ((k : ℝ) / 2) := by
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hqpow : Real.sqrt q ^ k = q ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1; ring
  calc s ^ k * Real.exp (-s ^ 2 / (2 * q))
      = Real.sqrt q ^ k * ((s / Real.sqrt q) ^ k * Real.exp (-s ^ 2 / (2 * q))) := by
        rw [div_pow]; field_simp [hsqrt.ne']
    _ ≤ Real.sqrt q ^ k * (1 + (2 : ℝ) ^ k * (k ! : ℝ)) :=
        mul_le_mul_of_nonneg_left (scaled_pow_mul_exp_neg_le k hq hs) (pow_nonneg hsqrt.le k)
    _ = (1 + (2 : ℝ) ^ k * (k ! : ℝ)) * q ^ ((k : ℝ) / 2) := by rw [hqpow, mul_comm]

/-- Uniform pointwise bound $Q_q(s) \le 3 / \sqrt{q}$ for all $q > 0$ and $s \ge 0$. -/
theorem rayleighDensity_le_three_div_sqrt {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) :
    rayleighDensity q s ≤ 3 / Real.sqrt q := by
  rw [rayleighDensity_apply]
  have h1 := pow_mul_exp_neg_div_le 1 hq hs
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1
  have h1' : s * Real.exp (-s ^ 2 / (2 * q)) ≤ 3 * Real.sqrt q := by
    rw [← Real.sqrt_eq_rpow] at h1
    linarith
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hqsqrt : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  calc s / q * Real.exp (-s ^ 2 / (2 * q))
      = (s * Real.exp (-s ^ 2 / (2 * q))) / q := by ring
    _ ≤ (3 * Real.sqrt q) / q := by gcongr
    _ = (3 * Real.sqrt q) / (Real.sqrt q * Real.sqrt q) := by rw [hqsqrt]
    _ = 3 / Real.sqrt q := mul_div_mul_right 3 (Real.sqrt q) hsqrt_pos.ne'

/-- Uniform bound $s Q_q(s) \le 2$ for all $q, s \in \mathbb{R}$. -/
lemma mul_rayleighDensity_le_two (q s : ℝ) :
    s * rayleighDensity q s ≤ 2 := by
  rw [rayleighDensity_apply]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h1 := Real.add_one_le_exp (s ^ 2 / (2 * q))
    have hle : s ^ 2 / (2 * q) ≤ Real.exp (s ^ 2 / (2 * q)) := by linarith
    have hexp : s ^ 2 / (2 * q) * Real.exp (-s ^ 2 / (2 * q)) ≤ 1 := by
      rw [show -s ^ 2 / (2 * q) = -(s ^ 2 / (2 * q)) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      exact hle
    calc s * ((s / q) * Real.exp (-s ^ 2 / (2 * q)))
        = 2 * (s ^ 2 / (2 * q) * Real.exp (-s ^ 2 / (2 * q))) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by ring

/-- First derivative of $Q_q(s)$ at every $s \in \mathbb{R}$ when $q \ne 0$. -/
lemma hasDerivAt_rayleighDensity {q : ℝ} (hq : q ≠ 0) (s : ℝ) :
    HasDerivAt (rayleighDensity q)
      ((1 / q - s ^ 2 / q ^ 2) * Real.exp (-s ^ 2 / (2 * q))) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / q) (1 / q) s := by
    simpa only [one_div] using (hasDerivAt_id' s).div_const q
  have hexp_arg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * q)) (-s / q) s := by
    have hpow := ((hasDerivAt_pow 2 s).neg).div_const (2 * q)
    refine hpow.congr_deriv ?_
    field_simp [hq]; ring
  have hmul : HasDerivAt (fun x : ℝ ↦ (x / q) * Real.exp (-x ^ 2 / (2 * q)))
      (1 / q * Real.exp (-s ^ 2 / (2 * q)) + s / q * (Real.exp (-s ^ 2 / (2 * q)) * (-s / q))) s :=
    hlin.mul hexp_arg.exp
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (rayleighDensity_apply q x).symm)).congr_deriv ?_
  field_simp [hq]; ring

/-- First derivative of $h(s) = (m s + c) Q_q(s)$ for affine $s \mapsto m s + c$. -/
lemma hasDerivAt_linear_mul_rayleighDensity {q : ℝ} (hq : q ≠ 0) (m c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (m * x + c) * rayleighDensity q x)
      (((2 * m * s + c) / q - (m * s ^ 3 + c * s ^ 2) / q ^ 2) *
        Real.exp (-s ^ 2 / (2 * q))) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ m * x + c) m s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul m).add_const c
  have hmul := hlin.mul (hasDerivAt_rayleighDensity hq s)
  refine hmul.congr_deriv ?_
  rw [rayleighDensity_apply]
  field_simp [hq]; ring

/-- Exact second derivative of $h(s) = (m s + c) Q_q(s)$:
$h''(s) = \bigl(\frac{2 m}{q} - \frac{5 m s^2 + 3 c s}{q^2} +
\frac{m s^4 + c s^3}{q^3}\bigr) e^{-s^2 / (2 q)}$. -/
lemma hasDerivAt_linear_mul_rayleighDensity_deriv {q : ℝ} (hq : q ≠ 0) (m c s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ((2 * m * x + c) / q - (m * x ^ 3 + c * x ^ 2) / q ^ 2) *
        Real.exp (-x ^ 2 / (2 * q)))
      ((2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 + (m * s ^ 4 + c * s ^ 3) / q ^ 3) *
        Real.exp (-s ^ 2 / (2 * q))) s := by
  have hp1 : HasDerivAt (fun x : ℝ ↦ (2 * m * x + c) / q) ((2 * m) / q) s := by
    have h1 := ((hasDerivAt_id' s).const_mul (2 * m)).add_const c
    simpa only [mul_one] using h1.div_const q
  have hp2 : HasDerivAt (fun x : ℝ ↦ (m * x ^ 3 + c * x ^ 2) / q ^ 2)
      ((3 * m * s ^ 2 + 2 * c * s) / q ^ 2) s := by
    have hx3 := (hasDerivAt_pow 3 s).const_mul m
    have hx2 := (hasDerivAt_pow 2 s).const_mul c
    refine ((hx3.add hx2).div_const (q ^ 2)).congr_deriv ?_
    ring
  have hexp_arg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * q)) (-s / q) s := by
    have hpow := ((hasDerivAt_pow 2 s).neg).div_const (2 * q)
    refine hpow.congr_deriv ?_
    field_simp [hq]; ring
  have hmul := (hp1.sub hp2).mul hexp_arg.exp
  refine hmul.congr_deriv ?_
  dsimp only [Pi.sub_apply]
  field_simp [hq]; ring

private lemma integrableOn_pow_mul_exp_neg_div (k : ℕ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-s ^ 2 / (2 * q))) (Set.Ioi 0) := by
  have hb : 0 < (1 / (2 * q)) := by positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine IntegrableOn.congr_fun h (fun s _ ↦ ?_) measurableSet_Ioi
  rw [Real.rpow_natCast]
  ring_nf

private lemma integral_Ioi_pow_mul_exp_neg_div (k : ℕ) {q : ℝ} (hq : 0 < q) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * q)) =
      q ^ (((k : ℝ) + 1) / 2) * ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2 / 2) := by
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hscale : ∫ u in Set.Ioi (0 : ℝ), (Real.sqrt q * u) ^ k *
      Real.exp (-(Real.sqrt q * u) ^ 2 / (2 * q)) =
      (Real.sqrt q)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * q)) := by
    simpa only [smul_eq_mul, mul_zero] using
      integral_comp_mul_left_Ioi (fun s : ℝ ↦ s ^ k * Real.exp (-s ^ 2 / (2 * q))) 0 hsqrt
  have harg : (fun u : ℝ ↦ (Real.sqrt q * u) ^ k *
      Real.exp (-(Real.sqrt q * u) ^ 2 / (2 * q))) =
      fun u ↦ Real.sqrt q ^ k * (u ^ k * Real.exp (-u ^ 2 / 2)) := by
    funext u
    have hsq : (Real.sqrt q * u) ^ 2 / (2 * q) = u ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      field_simp [hq.ne']
    rw [mul_pow, show -(Real.sqrt q * u) ^ 2 / (2 * q) = -((Real.sqrt q * u) ^ 2 / (2 * q)) by
      ring, hsq, show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring]
    ring
  rw [harg, integral_const_mul] at hscale
  have hpow_eq : Real.sqrt q * Real.sqrt q ^ k = q ^ (((k : ℝ) + 1) / 2) := by
    rw [← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1; push_cast; ring
  calc ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * q))
      = Real.sqrt q * ((Real.sqrt q)⁻¹ *
          ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * q))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
    _ = Real.sqrt q * (Real.sqrt q ^ k *
          ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2 / 2)) := by rw [← hscale]
    _ = q ^ (((k : ℝ) + 1) / 2) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u ^ 2 / 2) := by
        rw [← mul_assoc, hpow_eq]

/-- Integrability of $s \mapsto Q_q(s)$ on $(0, \infty)$ for $q > 0$. -/
lemma integrableOn_rayleighDensity_Ioi {q : ℝ} (hq : 0 < q) :
    IntegrableOn (rayleighDensity q) (Set.Ioi 0) := by
  have h := (integrableOn_pow_mul_exp_neg_div 1 hq).const_mul (1 / q)
  refine IntegrableOn.congr_fun h (fun s _ ↦ ?_) measurableSet_Ioi
  rw [rayleighDensity_apply]; ring

/-- Integrability of $s \mapsto s Q_q(s)$ on $(0, \infty)$ for $q > 0$. -/
lemma integrableOn_mul_rayleighDensity_Ioi {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s ↦ s * rayleighDensity q s) (Set.Ioi 0) := by
  have h := (integrableOn_pow_mul_exp_neg_div 2 hq).const_mul (1 / q)
  refine IntegrableOn.congr_fun h (fun s _ ↦ ?_) measurableSet_Ioi
  rw [rayleighDensity_apply]; ring

/-- Tail integral $\int_t^\infty Q_q(s)\,ds = e^{-t^2 / (2q)}$ for $q > 0$ and
$t \in \mathbb{R}$. -/
theorem integral_rayleighDensity_Ioi {q t : ℝ} (hq : 0 < q) :
    ∫ s in Set.Ioi t, rayleighDensity q s = Real.exp (-t ^ 2 / (2 * q)) := by
  have hderiv : ∀ s ∈ Set.Ici t,
      HasDerivAt (fun x ↦ -Real.exp (-x ^ 2 / (2 * q))) (rayleighDensity q s) s := fun s _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * q)) (-s / q) s := by
      have hpow := ((hasDerivAt_pow 2 s).neg).div_const (2 * q)
      refine hpow.congr_deriv ?_
      field_simp [hq.ne']; ring
    rw [rayleighDensity_apply]
    refine harg.exp.neg.congr_deriv ?_
    field_simp [hq.ne']
  have hint : IntegrableOn (rayleighDensity q) (Set.Ioi t) := by
    have hfull : Integrable (fun s : ℝ ↦ (s / q) * Real.exp (-s ^ 2 / (2 * q))) := by
      have hi := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * q)) (by positivity)
        (s := (1 : ℝ)) (by norm_num)).const_mul (1 / q)
      refine hi.congr (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [Real.rpow_one]; ring_nf
    exact (hfull.congr (Eventually.of_forall fun s ↦ (rayleighDensity_apply q s).symm)).integrableOn
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / (2 * q))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ (1 / (2 * q)) * x ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity : 0 < 1 / (2 * q)))
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * q))) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).congr fun x ↦ ?_
      dsimp only [Function.comp_apply]; ring_nf
    simpa only [neg_zero] using hexp.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, zero_sub, neg_neg]

/-- Total mass normalization $\int_0^\infty Q_q(s)\,ds = 1$ for $q > 0$. -/
theorem integral_rayleighDensity_Ioi_eq_one {q : ℝ} (hq : 0 < q) :
    ∫ s in Set.Ioi (0 : ℝ), rayleighDensity q s = 1 := by
  simp [integral_rayleighDensity_Ioi hq]

/-- Mean of the Rayleigh density: $\int_0^\infty s Q_q(s)\,ds = \sqrt{\pi q / 2}$ for $q > 0$. -/
theorem integral_mul_rayleighDensity_Ioi {q : ℝ} (hq : 0 < q) :
    ∫ s in Set.Ioi (0 : ℝ), s * rayleighDensity q s = Real.sqrt (Real.pi * q / 2) := by
  have hint_tail : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * q))) (Set.Ioi 0) := by
    simpa only [pow_zero, one_mul] using integrableOn_pow_mul_exp_neg_div 0 hq
  have hint_prod : IntegrableOn (fun s : ℝ ↦ s * rayleighDensity q s) (Set.Ioi 0) :=
    integrableOn_mul_rayleighDensity_Ioi hq
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / (2 * q)))
        (s * rayleighDensity q s - Real.exp (-s ^ 2 / (2 * q))) s := fun s _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * q)) (-s / q) s := by
      have hpow := ((hasDerivAt_pow 2 s).neg).div_const (2 * q)
      refine hpow.congr_deriv ?_
      field_simp [hq.ne']; ring
    have hmul := (hasDerivAt_id' s).neg.mul harg.exp
    refine hmul.congr_deriv ?_
    dsimp only [Pi.neg_apply]
    rw [rayleighDensity_apply]
    field_simp [hq.ne']; ring
  have hlim : Tendsto (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / (2 * q))) atTop (𝓝 0) := by
    have hiso := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / (2 * q)) (by positivity) 1
    have hzero : Tendsto (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / (2 * q))) atTop (𝓝 0) := by
      have ho : (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / (2 * q))) =o[atTop]
          fun x : ℝ ↦ Real.exp (-(1 / 2) * x) := by
        refine hiso.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
        dsimp only
        rw [Real.rpow_one]; ring_nf
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2))).congr fun x ↦ ?_
        dsimp only [Function.comp_apply, id_eq]; ring_nf
      exact ho.tendsto_zero_of_tendsto hexp0
    simpa only [neg_mul, neg_zero] using hzero.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_prod.sub hint_tail) hlim
  rw [integral_sub hint_prod hint_tail] at hftc
  have hgaus : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ 2 / (2 * q)) =
      Real.sqrt (Real.pi * q / 2) := by
    have h := integral_gaussian_Ioi (1 / (2 * q))
    have hcongr : (fun x : ℝ ↦ Real.exp (-(1 / (2 * q)) * x ^ 2)) =
        fun x ↦ Real.exp (-x ^ 2 / (2 * q)) := by
      funext x; ring_nf
    rw [hcongr] at h
    have harg_eq : Real.pi / (1 / (2 * q)) = 4 * (Real.pi * q / 2) := by
      field_simp [hq.ne']; ring
    rw [h, harg_eq, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  simp only [neg_zero, zero_mul, sub_zero] at hftc
  linarith

/-- Summability of $n \mapsto n^k e^{-n^2 / (2q)}$ over $\mathbb{N}$ for $q > 0$. -/
lemma summable_nat_pow_mul_exp_neg_div (k : ℕ) {q : ℝ} (hq : 0 < q) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-(n : ℝ) ^ 2 / (2 * q))) := by
  let C : ℝ := (1 + (2 : ℝ) ^ (k + 2) * ((k + 2 : ℕ)! : ℝ)) * q ^ (((k + 2 : ℕ) : ℝ) / 2)
  have hsum_inv : Summable (fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)).mul_left C).congr fun n ↦ by
        simp [Function.comp_apply]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_inv
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hbd := pow_mul_exp_neg_div_le (k + 2) hq hn_pos.le
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hn_pos)]
  calc (((n + 1 : ℕ) : ℝ)) ^ k * Real.exp (-(((n + 1 : ℕ) : ℝ)) ^ 2 / (2 * q)) *
        ((n + 1 : ℕ) : ℝ) ^ 2
      = (((n + 1 : ℕ) : ℝ)) ^ (k + 2) * Real.exp (-(((n + 1 : ℕ) : ℝ)) ^ 2 / (2 * q)) := by
        rw [pow_add]; ring
    _ ≤ C := hbd

/-- Summability of $s \mapsto Q_q(s)$ over $\mathbb{N}$ for $q > 0$. -/
theorem summable_rayleighDensity {q : ℝ} (hq : 0 < q) :
    Summable (fun s : ℕ ↦ rayleighDensity q (s : ℝ)) := by
  have h := (summable_nat_pow_mul_exp_neg_div 1 hq).mul_left (1 / q)
  refine h.congr fun s ↦ ?_
  rw [rayleighDensity_apply]; ring

/-- Summability of $s \mapsto s Q_q(s)$ over $\mathbb{N}$ for $q > 0$. -/
theorem summable_mul_rayleighDensity {q : ℝ} (hq : 0 < q) :
    Summable (fun s : ℕ ↦ (s : ℝ) * rayleighDensity q (s : ℝ)) := by
  have h := (summable_nat_pow_mul_exp_neg_div 2 hq).mul_left (1 / q)
  refine h.congr fun s ↦ ?_
  rw [rayleighDensity_apply]; ring

/-! ### 2. Piecewise Linear Structure and Uniform Euler–Maclaurin Bound (Lemma 1) -/

private lemma affine_of_locally_affine_on_open_preconnected {I : Set ℝ} {g : ℝ → ℝ}
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hloc : ∀ x ∈ I, ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y ↦ m * y + c) :
    ∃ m c : ℝ, ∀ y ∈ I, g y = m * y + c := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨m₀, c₀, hg₀⟩ := hloc x₀ hx₀
  let U₁ : Set ℝ := {x ∈ I | g =ᶠ[𝓝 x] fun y ↦ m₀ * y + c₀}
  let U₂ : Set ℝ := {x ∈ I | ¬ g =ᶠ[𝓝 x] fun y ↦ m₀ * y + c₀}
  have hU₁ : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hmem : (I ∩ {y : ℝ | g y = m₀ * y + c₀}) ∈ 𝓝 x :=
      inter_mem (hopen.mem_nhds hx.1) hx.2
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hmem
    refine mem_nhds_iff.mpr ⟨V, fun z hz ↦ ⟨(hV_sub hz).1, ?_⟩, hV_open, hxV⟩
    exact Filter.eventually_of_mem (hV_open.mem_nhds hz) fun y hy ↦ (hV_sub hy).2
  have hU₂ : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨m₁, c₁, hg₁⟩ := hloc x hx.1
    have hmem : (I ∩ {y : ℝ | g y = m₁ * y + c₁}) ∈ 𝓝 x :=
      inter_mem (hopen.mem_nhds hx.1) hg₁
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp hmem
    refine mem_nhds_iff.mpr ⟨V, fun z hz ↦ ⟨(hV_sub hz).1, fun hz1 ↦ hx.2 ?_⟩, hV_open, hxV⟩
    have hagree : (fun y : ℝ ↦ m₁ * y + c₁) =ᶠ[𝓝 z] fun y ↦ m₀ * y + c₀ := by
      filter_upwards [Filter.eventually_of_mem (hV_open.mem_nhds hz) fun y hy ↦ (hV_sub hy).2,
        hz1] with y hy1 hy2
      exact hy1.symm.trans hy2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hagree
    have h0 := hball z (Metric.mem_ball_self hδ)
    have h1 := hball (z + δ / 2) (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    have hm : m₁ = m₀ := by
      have hd : (m₁ - m₀) * (δ / 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (half_pos hδ).ne')
    have hc : c₁ = c₀ := by rw [hm] at h0; linarith
    filter_upwards [hg₁] with y hy
    rw [hy, hm, hc]
  have hsub_union : I ⊆ U₁ ∪ U₂ := fun x hx ↦ by
    by_cases h : g =ᶠ[𝓝 x] fun y ↦ m₀ * y + c₀
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
  have hsubU₁ : I ⊆ U₁ :=
    hconn.subset_left_of_subset_union hU₁ hU₂ hdisj hsub_union ⟨x₀, hx₀, hx₀, hg₀⟩
  refine ⟨m₀, c₀, fun y hy ↦ ?_⟩
  exact (hsubU₁ hy).2.self_of_nhds

private lemma abs_bounded_on_Icc_of_locally_affine {g : ℝ → ℝ} (G : Finset ℝ) :
    ∀ k : ℕ, ∀ a b : ℝ, a ≤ b → #(G.filter (· ∈ Set.Ioo a b)) = k →
      (∀ x ∈ Set.Ioo a b \ (G : Set ℝ), ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y ↦ m * y + c) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ B := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b hab hcard hloc
    rcases hab.eq_or_lt with rfl | hlt
    · refine ⟨|g a|, abs_nonneg _, fun x hx ↦ ?_⟩
      have hxa : x = a := le_antisymm hx.2 hx.1
      rw [hxa]
    · by_cases hk0 : k = 0
      · subst hk0
        have hdisj : ∀ x ∈ Set.Ioo a b, x ∉ (G : Set ℝ) := fun x hx hxG ↦ by
          have hmem : x ∈ G.filter (· ∈ Set.Ioo a b) := Finset.mem_filter.mpr ⟨hxG, hx⟩
          rw [Finset.card_eq_zero.mp hcard] at hmem
          exact Finset.notMem_empty x hmem
        have hloc' : ∀ x ∈ Set.Ioo a b, ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y ↦ m * y + c :=
          fun x hx ↦ hloc x ⟨hx, hdisj x hx⟩
        have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by linarith, by linarith⟩
        obtain ⟨m, c, haff⟩ := affine_of_locally_affine_on_open_preconnected isOpen_Ioo
          isPreconnected_Ioo hne hloc'
        let B : ℝ := max (max |g a| |g b|) (|m| * max |a| |b| + |c|)
        refine ⟨B, le_trans (abs_nonneg (g a)) (le_trans (le_max_left _ _) (le_max_left _ _)),
          fun x hx ↦ ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · rw [haff x ⟨hax, hxb⟩]
            have hx_abs : |x| ≤ max |a| |b| := abs_le.mpr
              ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
               by linarith [le_abs_self b, le_max_right |a| |b|]⟩
            have hlin : |m * x + c| ≤ |m| * max |a| |b| + |c| := by
              calc |m * x + c| ≤ |m * x| + |c| := abs_add_le _ _
                _ = |m| * |x| + |c| := by rw [abs_mul]
                _ ≤ |m| * max |a| |b| + |c| := by gcongr
            exact hlin.trans (le_max_right _ _)
      · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero hk0)
        have hzab : z ∈ Set.Ioo a b := (Finset.mem_filter.mp hz).2
        have hIooL : G.filter (· ∈ Set.Ioo a z) ⊂ G.filter (· ∈ Set.Ioo a b) := by
          rw [Finset.ssubset_iff_of_subset (fun x hx ↦ by
            simp only [Finset.mem_filter, Set.mem_Ioo] at hx ⊢
            exact ⟨hx.1, hx.2.1, hx.2.2.trans hzab.2⟩)]
          refine ⟨z, hz, fun hmem ↦ ?_⟩
          have hzx : z < z := (Finset.mem_filter.mp hmem).2.2
          exact lt_irrefl z hzx
        have hIooR : G.filter (· ∈ Set.Ioo z b) ⊂ G.filter (· ∈ Set.Ioo a b) := by
          rw [Finset.ssubset_iff_of_subset (fun x hx ↦ by
            simp only [Finset.mem_filter, Set.mem_Ioo] at hx ⊢
            exact ⟨hx.1, hzab.1.trans hx.2.1, hx.2.2⟩)]
          refine ⟨z, hz, fun hmem ↦ ?_⟩
          have hzx : z < z := (Finset.mem_filter.mp hmem).2.1
          exact lt_irrefl z hzx
        obtain ⟨B₁, hB₁, hg₁⟩ := ih #(G.filter (· ∈ Set.Ioo a z))
          (hcard ▸ Finset.card_lt_card hIooL) a z hzab.1.le rfl
          (fun x hx ↦ hloc x ⟨⟨hx.1.1, hx.1.2.trans hzab.2⟩, hx.2⟩)
        obtain ⟨B₂, hB₂, hg₂⟩ := ih #(G.filter (· ∈ Set.Ioo z b))
          (hcard ▸ Finset.card_lt_card hIooR) z b hzab.2.le rfl
          (fun x hx ↦ hloc x ⟨⟨hzab.1.trans hx.1.1, hx.1.2⟩, hx.2⟩)
        refine ⟨max B₁ B₂, le_trans hB₁ (le_max_left _ _), fun x hx ↦ ?_⟩
        rcases le_total x z with hxz | hzx
        · exact (hg₁ x ⟨hx.1, hxz⟩).trans (le_max_left _ _)
        · exact (hg₂ x ⟨hzx, hx.2⟩).trans (le_max_right _ _)

/-- Structural decomposition of a function satisfying `IsPiecewiseLinearOn (Set.Ici 0) g`:
outside a bounded interval $[0, u_0]$, $g$ agrees identically with a single affine map
$s \mapsto m s + c$, while on $[0, u_0]$ the difference is uniformly bounded. -/
lemma piecewiseLinear_eventually_affine {g : ℝ → ℝ} (hg : IsPiecewiseLinearOn (Set.Ici 0) g) :
    ∃ u₀ m c B : ℝ, 0 ≤ u₀ ∧ 0 ≤ B ∧ (∀ s > u₀, g s = m * s + c) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) u₀, |g s - (m * s + c)| ≤ B) := by
  rw [isPiecewiseLinearOn_iff] at hg
  obtain ⟨F, hF⟩ := hg
  let u₀ : ℝ := (insert (0 : ℝ) F).max' (Finset.insert_nonempty 0 F)
  have hu₀_nn : 0 ≤ u₀ := Finset.le_max' _ 0 (Finset.mem_insert_self 0 F)
  have hIoi_loc : ∀ x ∈ Set.Ioi u₀, ∃ m c : ℝ, g =ᶠ[𝓝 x] fun y ↦ m * y + c := fun x hx ↦ by
    have hx_pos : (0 : ℝ) < x := lt_of_le_of_lt hu₀_nn hx
    have hx_notF : x ∉ (F : Set ℝ) := fun hxF ↦
      not_le_of_gt hx (Finset.le_max' _ x (Finset.mem_insert_of_mem hxF))
    obtain ⟨m, c, hc⟩ := hF x ⟨hx_pos.le, hx_notF⟩
    refine ⟨m, c, ?_⟩
    rw [nhdsWithin_eq_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx_pos) fun _ h ↦ le_of_lt h)] at hc
    exact hc
  have hne : (Set.Ioi u₀).Nonempty := ⟨u₀ + 1, lt_add_one u₀⟩
  obtain ⟨m, c, haff⟩ := affine_of_locally_affine_on_open_preconnected isOpen_Ioi
    isPreconnected_Ioi hne hIoi_loc
  have hloc_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) u₀ \ (F : Set ℝ),
      ∃ m' c' : ℝ, g =ᶠ[𝓝 x] fun y ↦ m' * y + c' := fun x hx ↦ by
    obtain ⟨m', c', hc'⟩ := hF x ⟨hx.1.1.le, hx.2⟩
    refine ⟨m', c', ?_⟩
    rw [nhdsWithin_eq_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx.1.1) fun _ h ↦ le_of_lt h)] at hc'
    exact hc'
  obtain ⟨Bg, hBg, hbd_g⟩ := abs_bounded_on_Icc_of_locally_affine F
    #(F.filter (· ∈ Set.Ioo 0 u₀)) 0 u₀ hu₀_nn rfl hloc_Ioo
  let B : ℝ := Bg + (|m| * u₀ + |c|)
  refine ⟨u₀, m, c, B, hu₀_nn, by positivity, haff, fun s hs ↦ ?_⟩
  have hg_s := hbd_g s hs
  have haff_s : |m * s + c| ≤ |m| * u₀ + |c| := by
    calc |m * s + c| ≤ |m * s| + |c| := abs_add_le _ _
      _ = |m| * |s| + |c| := by rw [abs_mul]
      _ = |m| * s + |c| := by rw [abs_of_nonneg hs.1]
      _ ≤ |m| * u₀ + |c| := by gcongr; exact hs.2
  exact (abs_sub (g s) (m * s + c)).trans (add_le_add hg_s haff_s)

/-- Linear growth bound $|g(s)| \le A + B s$ on $[0, \infty)$ for any function satisfying
`IsPiecewiseLinearOn (Set.Ici 0) g`. -/
lemma piecewiseLinear_abs_le {g : ℝ → ℝ} (hg : IsPiecewiseLinearOn (Set.Ici 0) g) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s ≥ 0, |g s| ≤ A + B * s := by
  obtain ⟨u₀, m, c, B₀, hu₀, hB₀, haff, hbd⟩ := piecewiseLinear_eventually_affine hg
  refine ⟨B₀ + |c|, |m|, by positivity, abs_nonneg m, fun s hs ↦ ?_⟩
  by_cases hle : s ≤ u₀
  · have h1 := hbd s ⟨hs, hle⟩
    have h2 : |m * s + c| ≤ |c| + |m| * s := by
      calc |m * s + c| ≤ |m * s| + |c| := abs_add_le _ _
        _ = |c| + |m| * s := by rw [abs_mul, abs_of_nonneg hs]; ring
    linarith [abs_sub_abs_le_abs_sub (g s) (m * s + c)]
  · rw [haff s (lt_of_not_ge hle)]
    calc |m * s + c| ≤ |m * s| + |c| := abs_add_le _ _
      _ = |c| + |m| * s := by rw [abs_mul, abs_of_nonneg hs]; ring
      _ ≤ B₀ + |c| + |m| * s := by linarith

/-- Integrability of $s \mapsto g(s) Q_q(s)$ on `intervalDomain a b` for $q > 0$ when $g$ is
piecewise linear on $[0, \infty)$. -/
lemma integrableOn_piecewiseLinear_mul_rayleighDensity {g : ℝ → ℝ}
    (hg : IsPiecewiseLinearOn (Set.Ici 0) g) {q : ℝ} (hq : 0 < q) (a : ℕ) (b : ℕ∞) :
    IntegrableOn (fun s ↦ g s * rayleighDensity q s) (intervalDomain a b) := by
  have hmeas_g : AEStronglyMeasurable (fun s ↦ g s * rayleighDensity q s)
      (volume.restrict (Set.Ioi 0)) := by
    obtain ⟨F, hF⟩ := hg
    let gInd : ℝ → ℝ := Set.indicator (Set.Ioi 0) g
    have hcont_ind : ∀ x ∉ ((insert (0 : ℝ) F : Finset ℝ) : Set ℝ), ContinuousAt gInd x := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro h
        apply hx
        rw [h]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self (0 : ℝ) F)
      have hxF : x ∉ (F : Set ℝ) := fun h ↦
        hx (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have hev : gInd =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun y hy ↦
            Set.indicator_of_notMem (not_lt.mpr hy.le) g
        exact continuousAt_const.congr hev.symm
      · obtain ⟨m', c', hc'⟩ := hF x ⟨hpos.le, hxF⟩
        rw [nhdsWithin_eq_nhds.mpr
          (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hpos) fun _ h ↦ le_of_lt h)] at hc'
        have hev : gInd =ᶠ[𝓝 x] fun y ↦ m' * y + c' := by
          filter_upwards [isOpen_Ioi.mem_nhds hpos, hc'] with y hy1 hy2
          dsimp only [gInd]
          rw [Set.indicator_of_mem hy1, hy2]
        exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.congr
          hev.symm
    have hsub_cnt : {x : ℝ | ¬ ContinuousAt gInd x} ⊆ ((insert (0 : ℝ) F : Finset ℝ) : Set ℝ) :=
      fun x hx ↦ by by_contra hmem; exact hx (hcont_ind x hmem)
    have hm_ind : StronglyMeasurable gInd :=
      StronglyMeasurable.of_countable_not_continuousAt
        ((insert (0 : ℝ) F).finite_toSet.countable.mono hsub_cnt)
    have hm_g : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
      hm_ind.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ Set.indicator_of_mem hx g)
    have hm_Q : AEStronglyMeasurable (rayleighDensity q) (volume.restrict (Set.Ioi 0)) := by
      have hc : Continuous (rayleighDensity q) := by
        have hfun : rayleighDensity q = fun s : ℝ ↦ (s / q) * Real.exp (-s ^ 2 / (2 * q)) :=
          funext (rayleighDensity_apply q)
        rw [hfun]; fun_prop
      exact hc.aestronglyMeasurable
    exact hm_g.mul hm_Q
  obtain ⟨A, B, _, _, hAB⟩ := piecewiseLinear_abs_le hg
  have hdom : IntegrableOn (fun s : ℝ ↦ (A + B * s) * rayleighDensity q s) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_rayleighDensity_Ioi hq).const_mul A).add
        ((integrableOn_mul_rayleighDensity_Ioi hq).const_mul B))
      (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hIoi_g : IntegrableOn (fun s ↦ g s * rayleighDensity q s) (Set.Ioi 0) := by
    refine hdom.mono' hmeas_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hQnn := rayleighDensity_nonneg hq hs.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hQnn]
    exact mul_le_mul_of_nonneg_right (hAB s hs.le) hQnn
  have hIci_g : IntegrableOn (fun s ↦ g s * rayleighDensity q s) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ))).mpr hIoi_g
  refine hIci_g.mono_set ?_
  cases b with
  | top => exact fun s hs ↦ le_trans (Nat.cast_nonneg a) hs
  | coe m => exact fun s hs ↦ le_trans (Nat.cast_nonneg a) hs.1

/-- Summability of $s \mapsto g(s) Q_q(s)$ over $\mathbb{N}$ for $q > 0$ when $g$ is piecewise
linear on $[0, \infty)$. -/
lemma summable_piecewiseLinear_mul_rayleighDensity {g : ℝ → ℝ}
    (hg : IsPiecewiseLinearOn (Set.Ici 0) g) {q : ℝ} (hq : 0 < q) :
    Summable (fun s : ℕ ↦ g (s : ℝ) * rayleighDensity q (s : ℝ)) := by
  obtain ⟨A, B, _, _, hAB⟩ := piecewiseLinear_abs_le hg
  have hdom : Summable (fun s : ℕ ↦ (A + B * (s : ℝ)) * rayleighDensity q (s : ℝ)) := by
    have h1 := (summable_rayleighDensity hq).mul_left A
    have h2 := (summable_mul_rayleighDensity hq).mul_left B
    exact (h1.add h2).congr fun s ↦ by ring
  refine Summable.of_norm_bounded hdom fun s ↦ ?_
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hQnn := rayleighDensity_nonneg hq hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hQnn]
  exact mul_le_mul_of_nonneg_right (hAB (s : ℝ) hs) hQnn

private lemma linear_mul_rayleighDensity_secondDeriv_abs_le {q m c s : ℝ}
    (hq : 0 < q) (hs : 0 ≤ s) :
    |(2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 + (m * s ^ 4 + c * s ^ 3) / q ^ 3) *
        Real.exp (-s ^ 2 / (2 * q))| ≤
      2 * |m| / q * Real.exp (-s ^ 2 / (2 * q)) +
        5 * |m| / q ^ 2 * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q))) +
        3 * |c| / q ^ 2 * (s * Real.exp (-s ^ 2 / (2 * q))) +
        |m| / q ^ 3 * (s ^ 4 * Real.exp (-s ^ 2 / (2 * q))) +
        |c| / q ^ 3 * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q))) := by
  have hexp_nn : 0 ≤ Real.exp (-s ^ 2 / (2 * q)) := (Real.exp_pos _).le
  have a1 : |2 * m / q| = 2 * |m| / q := by
    rw [abs_div, abs_mul, abs_of_pos hq, show |(2 : ℝ)| = 2 by norm_num]
  have a2 : |(5 * m * s ^ 2 + 3 * c * s) / q ^ 2| ≤
      (5 * |m| * s ^ 2 + 3 * |c| * s) / q ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hq)]
    gcongr
    calc |5 * m * s ^ 2 + 3 * c * s|
        ≤ |5 * m * s ^ 2| + |3 * c * s| := abs_add_le _ _
      _ = 5 * |m| * s ^ 2 + 3 * |c| * s := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(5 : ℝ)| = 5 by norm_num,
            show |(3 : ℝ)| = 3 by norm_num, abs_of_nonneg (sq_nonneg s), abs_of_nonneg hs]
  have a3 : |(m * s ^ 4 + c * s ^ 3) / q ^ 3| ≤
      (|m| * s ^ 4 + |c| * s ^ 3) / q ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hq 3)]
    gcongr
    calc |m * s ^ 4 + c * s ^ 3|
        ≤ |m * s ^ 4| + |c * s ^ 3| := abs_add_le _ _
      _ = |m| * s ^ 4 + |c| * s ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs 4), abs_of_nonneg (pow_nonneg hs 3)]
  have htri : |2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 +
      (m * s ^ 4 + c * s ^ 3) / q ^ 3| ≤
      2 * |m| / q + (5 * |m| * s ^ 2 + 3 * |c| * s) / q ^ 2 +
      (|m| * s ^ 4 + |c| * s ^ 3) / q ^ 3 := by
    linarith [abs_add_le (2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2)
      ((m * s ^ 4 + c * s ^ 3) / q ^ 3),
      abs_sub (2 * m / q) ((5 * m * s ^ 2 + 3 * c * s) / q ^ 2)]
  rw [abs_mul, abs_of_nonneg hexp_nn]
  calc |2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 +
        (m * s ^ 4 + c * s ^ 3) / q ^ 3| * Real.exp (-s ^ 2 / (2 * q))
      ≤ (2 * |m| / q + (5 * |m| * s ^ 2 + 3 * |c| * s) / q ^ 2 +
        (|m| * s ^ 4 + |c| * s ^ 3) / q ^ 3) * Real.exp (-s ^ 2 / (2 * q)) := by gcongr
    _ = 2 * |m| / q * Real.exp (-s ^ 2 / (2 * q)) +
        5 * |m| / q ^ 2 * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q))) +
        3 * |c| / q ^ 2 * (s * Real.exp (-s ^ 2 / (2 * q))) +
        |m| / q ^ 3 * (s ^ 4 * Real.exp (-s ^ 2 / (2 * q))) +
        |c| / q ^ 3 * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q))) := by ring

private lemma abs_linear_mul_rayleighDensity_le (m c : ℝ) {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) :
    |(m * s + c) * rayleighDensity q s| ≤ |m| * 2 + |c| * 3 := by
  have hq0 : 0 < q := by linarith
  have hQ := rayleighDensity_nonneg hq0 hs
  have h1 := mul_rayleighDensity_le_two q s
  have h2 : rayleighDensity q s ≤ 3 :=
    (rayleighDensity_le_three_div_sqrt hq0 hs).trans
      (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hq))
  calc |(m * s + c) * rayleighDensity q s|
      = |m * s + c| * rayleighDensity q s := by rw [abs_mul, abs_of_nonneg hQ]
    _ ≤ (|m| * s + |c|) * rayleighDensity q s := by
        gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hs])
    _ = |m| * (s * rayleighDensity q s) + |c| * rayleighDensity q s := by ring
    _ ≤ |m| * 2 + |c| * 3 := by gcongr

private lemma abs_linear_mul_rayleighDensity_deriv_le (m c : ℝ) {q s : ℝ} (hq : 1 ≤ q)
    (hs : 0 ≤ s) :
    |((2 * m * s + c) / q - (m * s ^ 3 + c * s ^ 2) / q ^ 2) * Real.exp (-s ^ 2 / (2 * q))| ≤
      2 * |m| * 3 + |c| * 1 + |m| * 49 + |c| * 9 := by
  have hq0 : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq0.ne'
  have hq_inv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hb0 : Real.exp (-s ^ 2 / (2 * q)) ≤ 1 := by
    rw [show -s ^ 2 / (2 * q) = -(s ^ 2 / (2 * q)) by ring, Real.exp_neg, inv_le_one_iff₀]
    exact Or.inr (Real.one_le_exp (by positivity))
  have hb1 : s * Real.exp (-s ^ 2 / (2 * q)) / q ≤ 3 := by
    calc s * Real.exp (-s ^ 2 / (2 * q)) / q
        = rayleighDensity q s := by rw [rayleighDensity_apply]; ring
      _ ≤ 3 := (rayleighDensity_le_three_div_sqrt hq0 hs).trans
          (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hq))
  have hb2 : s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2 ≤ 9 := by
    have hp := pow_mul_exp_neg_div_le 2 hq0 hs
    rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hp
    have hp' : s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) ≤ 9 * q := by
      norm_num [Nat.factorial] at hp; exact hp
    calc s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2
        ≤ (9 * q) / q ^ 2 := by gcongr
      _ = 9 * q⁻¹ := by field_simp [hq_ne]
      _ ≤ 9 * 1 := by gcongr
      _ = 9 := by ring
  have hb3 : s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2 ≤ 49 := by
    have hp := pow_mul_exp_neg_div_le 3 hq0 hs
    norm_num [Nat.factorial] at hp
    have hq32 : q ^ ((3 : ℝ) / 2) ≤ q ^ 2 := by
      rw [← Real.rpow_natCast q 2]
      exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    calc s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2
        ≤ (49 * q ^ ((3 : ℝ) / 2)) / q ^ 2 := by gcongr
      _ ≤ (49 * q ^ 2) / q ^ 2 := by gcongr
      _ = 49 := by field_simp [hq_ne]
  have hsplit : ((2 * m * s + c) / q - (m * s ^ 3 + c * s ^ 2) / q ^ 2) *
      Real.exp (-s ^ 2 / (2 * q)) =
      2 * m * (s * Real.exp (-s ^ 2 / (2 * q)) / q) +
      c * (Real.exp (-s ^ 2 / (2 * q)) / q) -
      m * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2) -
      c * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2) := by ring
  rw [hsplit]
  have hterm_c1 : |c * (Real.exp (-s ^ 2 / (2 * q)) / q)| ≤ |c| * 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hq0.le)]
    have : Real.exp (-s ^ 2 / (2 * q)) / q ≤ 1 := by
      calc Real.exp (-s ^ 2 / (2 * q)) / q ≤ 1 / q := by gcongr
        _ = q⁻¹ := one_div q
        _ ≤ 1 := hq_inv
    exact mul_le_mul_of_nonneg_left this (abs_nonneg c)
  have h1 : |2 * m * (s * Real.exp (-s ^ 2 / (2 * q)) / q)| ≤ 2 * |m| * 3 := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (div_nonneg (mul_nonneg hs (Real.exp_pos _).le) hq0.le)]
    gcongr
  have h3 : |m * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2)| ≤ |m| * 49 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hs 3)
      (Real.exp_pos _).le) (sq_nonneg q))]
    gcongr
  have h4 : |c * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2)| ≤ |c| * 9 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg s)
      (Real.exp_pos _).le) (sq_nonneg q))]
    gcongr
  have t1 := abs_sub (2 * m * (s * Real.exp (-s ^ 2 / (2 * q)) / q) +
    c * (Real.exp (-s ^ 2 / (2 * q)) / q) -
    m * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2))
    (c * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2))
  have t2 := abs_sub (2 * m * (s * Real.exp (-s ^ 2 / (2 * q)) / q) +
    c * (Real.exp (-s ^ 2 / (2 * q)) / q))
    (m * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q)) / q ^ 2))
  have t3 := abs_add_le (2 * m * (s * Real.exp (-s ^ 2 / (2 * q)) / q))
    (c * (Real.exp (-s ^ 2 / (2 * q)) / q))
  linarith

private lemma abs_intervalIntegral_periodicBernoulli_mul_secondDeriv_le (m c : ℝ) {q : ℝ}
    (hq : 1 ≤ q) {a k : ℕ} (hak : a ≤ k) :
    let h'' : ℝ → ℝ := fun s ↦
      (2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 + (m * s ^ 4 + c * s ^ 3) / q ^ 3) *
        Real.exp (-s ^ 2 / (2 * q))
    let I : ℕ → ℝ := fun r ↦ ∫ u in Set.Ioi (0 : ℝ), u ^ r * Real.exp (-u ^ 2 / 2)
    |(1 / 2) * ∫ x in (a : ℝ)..(k : ℝ), Asymptotics.periodicBernoulli 2 x * h'' x| ≤
      (2 * |m| * I 0 + 5 * |m| * I 2 + 3 * |c| * I 1 + |m| * I 4 + |c| * I 3) / 12 := by
  dsimp only
  set h'' : ℝ → ℝ := fun s ↦
    (2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 + (m * s ^ 4 + c * s ^ 3) / q ^ 3) *
      Real.exp (-s ^ 2 / (2 * q))
  set I : ℕ → ℝ := fun r ↦ ∫ u in Set.Ioi (0 : ℝ), u ^ r * Real.exp (-u ^ 2 / 2)
  have hq0 : 0 < q := by linarith
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hak_r : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
  have hI_nn : ∀ r, 0 ≤ I r := fun r ↦
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (pow_nonneg hu.le r) (Real.exp_pos _).le
  have hcont2 : ContinuousOn h'' (Set.Icc (a : ℝ) (k : ℝ)) :=
    (show Continuous h'' by dsimp only [h'']; fun_prop).continuousOn
  have hi_pb : IntervalIntegrable (fun x ↦ Asymptotics.periodicBernoulli 2 x * h'' x)
      volume (a : ℝ) (k : ℝ) :=
    (((Asymptotics.continuous_periodicBernoulli le_rfl).continuousOn).mul
      hcont2).intervalIntegrable_of_Icc hak_r
  have habs1 : |∫ x in (a : ℝ)..(k : ℝ), Asymptotics.periodicBernoulli 2 x * h'' x| ≤
      (1 / 6) * ∫ x in (a : ℝ)..(k : ℝ), |h'' x| := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hak_r).trans
      (intervalIntegral.integral_mono_on hak_r hi_pb.norm
        ((hcont2.norm.intervalIntegrable_of_Icc hak_r).const_mul (1 / 6)) fun x _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (Asymptotics.abs_periodicBernoulli_two_le x) (abs_nonneg _))
  let f0 : ℝ → ℝ := fun s ↦ 2 * |m| / q * Real.exp (-s ^ 2 / (2 * q))
  let f1 : ℝ → ℝ := fun s ↦ 3 * |c| / q ^ 2 * (s * Real.exp (-s ^ 2 / (2 * q)))
  let f2 : ℝ → ℝ := fun s ↦ 5 * |m| / q ^ 2 * (s ^ 2 * Real.exp (-s ^ 2 / (2 * q)))
  let f3 : ℝ → ℝ := fun s ↦ |c| / q ^ 3 * (s ^ 3 * Real.exp (-s ^ 2 / (2 * q)))
  let f4 : ℝ → ℝ := fun s ↦ |m| / q ^ 3 * (s ^ 4 * Real.exp (-s ^ 2 / (2 * q)))
  let dom : ℝ → ℝ := fun s ↦ f0 s + f2 s + f1 s + f4 s + f3 s
  have hi0 : IntegrableOn f0 (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_div 0 hq0).const_mul (2 * |m| / q))
      (fun s _ ↦ by simp only [f0, pow_zero, one_mul]) measurableSet_Ioi
  have hi1 : IntegrableOn f1 (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_div 1 hq0).const_mul (3 * |c| / q ^ 2))
      (fun s _ ↦ by simp only [f1, pow_one]) measurableSet_Ioi
  have hi2 : IntegrableOn f2 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_div 2 hq0).const_mul (5 * |m| / q ^ 2)
  have hi3 : IntegrableOn f3 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_div 3 hq0).const_mul (|c| / q ^ 3)
  have hi4 : IntegrableOn f4 (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_div 4 hq0).const_mul (|m| / q ^ 3)
  have hi02 : IntegrableOn (fun s ↦ f0 s + f2 s) (Set.Ioi 0) := hi0.add hi2
  have hi021 : IntegrableOn (fun s ↦ f0 s + f2 s + f1 s) (Set.Ioi 0) := hi02.add hi1
  have hi0214 : IntegrableOn (fun s ↦ f0 s + f2 s + f1 s + f4 s) (Set.Ioi 0) := hi021.add hi4
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := hi0214.add hi3
  have hint_abs_Ioi : IntegrableOn (fun x : ℝ ↦ |h'' x|) (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |h'' x|) (volume.restrict (Set.Ioi 0)) :=
      (show Continuous (fun x : ℝ ↦ |h'' x|) by dsimp only [h'']; fun_prop).aestronglyMeasurable
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_abs]
    exact linear_mul_rayleighDensity_secondDeriv_abs_le hq0 hs.le
  have hint_sub : ∫ x in (a : ℝ)..(k : ℝ), |h'' x| ≤ ∫ x in Set.Ioi (0 : ℝ), |h'' x| := by
    rw [intervalIntegral.integral_of_le hak_r]
    exact MeasureTheory.setIntegral_mono_set hint_abs_Ioi
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun x hx ↦ ha_nn.trans_lt hx.1)
  have hsum_bd : ∫ s in Set.Ioi (0 : ℝ), dom s ≤
      2 * |m| * I 0 + 5 * |m| * I 2 + 3 * |c| * I 1 + |m| * I 4 + |c| * I 3 := by
    rw [show ∫ s in Set.Ioi (0 : ℝ), dom s =
        (∫ s in Set.Ioi (0 : ℝ), f0 s) + (∫ s in Set.Ioi (0 : ℝ), f2 s) +
        (∫ s in Set.Ioi (0 : ℝ), f1 s) + (∫ s in Set.Ioi (0 : ℝ), f4 s) +
        (∫ s in Set.Ioi (0 : ℝ), f3 s) by
      dsimp only [dom]
      rw [MeasureTheory.integral_add hi0214 hi3, MeasureTheory.integral_add hi021 hi4,
        MeasureTheory.integral_add hi02 hi1, MeasureTheory.integral_add hi0 hi2]]
    dsimp only [f0, f1, f2, f3, f4]
    simp only [MeasureTheory.integral_const_mul]
    have e0 := integral_Ioi_pow_mul_exp_neg_div 0 hq0
    have e1 := integral_Ioi_pow_mul_exp_neg_div 1 hq0
    have e2 := integral_Ioi_pow_mul_exp_neg_div 2 hq0
    have e3 := integral_Ioi_pow_mul_exp_neg_div 3 hq0
    have e4 := integral_Ioi_pow_mul_exp_neg_div 4 hq0
    simp only [pow_zero, one_mul, pow_one] at e0 e1
    rw [e0, e1, e2, e3, e4]
    have hq_rpow_le : ∀ (α : ℝ) (r : ℕ), α ≤ (r : ℝ) → q ^ α / q ^ r ≤ 1 := fun α r hαr ↦ by
      rw [div_le_one (pow_pos hq0 r), ← Real.rpow_natCast q r]
      exact Real.rpow_le_rpow_of_exponent_le hq hαr
    have hterm : ∀ (K : ℝ) (r p : ℕ), 0 ≤ K → ((r : ℝ) + 1) / 2 ≤ (p : ℝ) →
        K / q ^ p * (q ^ (((r : ℝ) + 1) / 2) * I r) ≤ K * I r := fun K r p hK hrp ↦ by
      rw [show K / q ^ p * (q ^ (((r : ℝ) + 1) / 2) * I r) =
        K * I r * (q ^ (((r : ℝ) + 1) / 2) / q ^ p) by ring]
      exact mul_le_of_le_one_right (mul_nonneg hK (hI_nn r)) (hq_rpow_le _ p hrp)
    have b0 := hterm (2 * |m|) 0 1 (by positivity) (by norm_num)
    have b1 := hterm (3 * |c|) 1 2 (by positivity) (by norm_num)
    have b2 := hterm (5 * |m|) 2 2 (by positivity) (by norm_num)
    have b3 := hterm |c| 3 3 (by positivity) (by norm_num)
    have b4 := hterm |m| 4 3 (by positivity) (by norm_num)
    simp only [pow_one] at b0
    dsimp only [I] at b0 b1 b2 b3 b4 ⊢
    simp_rw [pow_zero, one_mul] at b0 ⊢
    simp_rw [pow_one] at b1 ⊢
    linarith
  have hint_Ioi_bd : ∫ x in Set.Ioi (0 : ℝ), |h'' x| ≤
      2 * |m| * I 0 + 5 * |m| * I 2 + 3 * |c| * I 1 + |m| * I 4 + |c| * I 3 :=
    le_trans (setIntegral_mono_on hint_abs_Ioi hdom_int measurableSet_Ioi
      fun s hs ↦ linear_mul_rayleighDensity_secondDeriv_abs_le hq0 hs.le) hsum_bd
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith

private lemma linear_mul_rayleighDensity_euler_maclaurin_bound (m c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ (a k : ℕ), a ≤ k →
      |∑ s ∈ Finset.Icc a k, (m * (s : ℝ) + c) * rayleighDensity q (s : ℝ) -
        ∫ s in Set.Icc (a : ℝ) (k : ℝ), (m * s + c) * rayleighDensity q s| ≤ C := by
  let h : ℝ → ℝ → ℝ := fun q s ↦ (m * s + c) * rayleighDensity q s
  let h' : ℝ → ℝ → ℝ := fun q s ↦
    ((2 * m * s + c) / q - (m * s ^ 3 + c * s ^ 2) / q ^ 2) * Real.exp (-s ^ 2 / (2 * q))
  let h'' : ℝ → ℝ → ℝ := fun q s ↦
    (2 * m / q - (5 * m * s ^ 2 + 3 * c * s) / q ^ 2 + (m * s ^ 4 + c * s ^ 3) / q ^ 3) *
      Real.exp (-s ^ 2 / (2 * q))
  let C_end : ℝ := |m| * 2 + |c| * 3
  let C_d : ℝ := 2 * |m| * 3 + |c| * 1 + |m| * 49 + |c| * 9
  let I : ℕ → ℝ := fun r ↦ ∫ u in Set.Ioi (0 : ℝ), u ^ r * Real.exp (-u ^ 2 / 2)
  let C_rem : ℝ :=
    (2 * |m| * I 0 + 5 * |m| * I 2 + 3 * |c| * I 1 + |m| * I 4 + |c| * I 3) / 12
  have hI_nn : ∀ r, 0 ≤ I r := fun r ↦
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (pow_nonneg hu.le r) (Real.exp_pos _).le
  have hC_rem_nn : 0 ≤ C_rem := by
    dsimp only [C_rem]
    have h0 := hI_nn 0; have h1 := hI_nn 1; have h2 := hI_nn 2
    have h3 := hI_nn 3; have h4 := hI_nn 4
    positivity
  refine ⟨C_end + C_d / 6 + C_rem, by positivity, fun {q} hq a k hak ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq0.ne'
  rcases hak.eq_or_lt with rfl | _
  · rw [Finset.Icc_self, Finset.sum_singleton, Set.Icc_self,
      MeasureTheory.integral_singleton, Measure.real_def, MeasureTheory.measure_singleton,
      ENNReal.toReal_zero, zero_smul, sub_zero]
    exact (abs_linear_mul_rayleighDensity_le m c hq (Nat.cast_nonneg a)).trans
      (by have hCd : 0 ≤ C_d := (by positivity); dsimp only [C_end]; linarith)
  · have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hak_z : (a : ℤ) ≤ (k : ℤ) := by exact_mod_cast hak
    have hak_r : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
    have hcont2 : ContinuousOn (h'' q) (Set.Icc (a : ℝ) (k : ℝ)) :=
      (show Continuous (h'' q) by dsimp only [h'']; fun_prop).continuousOn
    have hem := Asymptotics.trapezoidal_euler_maclaurin_second_order_derivChain
      (f := h q) (f' := h' q) (f'' := h'' q) hak_z
      (fun x _ ↦ hasDerivAt_linear_mul_rayleighDensity hq_ne m c x)
      (fun x _ ↦ hasDerivAt_linear_mul_rayleighDensity_deriv hq_ne m c x) hcont2
    have hsum_split : ∑ s ∈ Finset.Icc a k, h q (s : ℝ) =
        h q (a : ℝ) + ∑ n ∈ Finset.Ioc (a : ℤ) (k : ℤ), h q (n : ℝ) := by
      have hIoc_bij : ∑ n ∈ Finset.Ioc (a : ℤ) (k : ℤ), h q (n : ℝ) =
          ∑ s ∈ Finset.Ioc a k, h q (s : ℝ) := by
        refine Finset.sum_bij (fun n _ ↦ n.toNat)
          (fun n hn ↦ by rw [Finset.mem_Ioc] at hn ⊢; exact ⟨by omega, by omega⟩)
          (fun n₁ hn₁ n₂ hn₂ heq ↦ by rw [Finset.mem_Ioc] at hn₁ hn₂; omega)
          (fun s hs ↦ by
            rw [Finset.mem_Ioc] at hs
            exact ⟨(s : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast s⟩)
          (fun n hn ↦ by
            rw [Finset.mem_Ioc] at hn
            have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (by omega)
            rw [hcast])
      rw [hIoc_bij]
      have hIcc : Finset.Icc a k = insert a (Finset.Ioc a k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hint_eq : ∫ s in Set.Icc (a : ℝ) (k : ℝ), h q s = ∫ s in (a : ℝ)..(k : ℝ), h q s := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hak_r]
    simp only [Int.cast_natCast] at hem
    have hdiff_eq : ∑ s ∈ Finset.Icc a k, h q (s : ℝ) -
        ∫ s in Set.Icc (a : ℝ) (k : ℝ), h q s =
        (h q (a : ℝ) + h q (k : ℝ)) / 2 + (h' q (k : ℝ) - h' q (a : ℝ)) / 12 -
        (1 / 2) * ∫ x in (a : ℝ)..(k : ℝ), Asymptotics.periodicBernoulli 2 x * h'' q x := by
      linarith [hsum_split, hint_eq, hem]
    have hterm1 : |(h q (a : ℝ) + h q (k : ℝ)) / 2| ≤ C_end := by
      have ha1 := abs_linear_mul_rayleighDensity_le m c hq ha_nn
      have hk1 := abs_linear_mul_rayleighDensity_le m c hq hk_nn
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [abs_add_le (h q (a : ℝ)) (h q (k : ℝ))]
    have hterm2 : |(h' q (k : ℝ) - h' q (a : ℝ)) / 12| ≤ C_d / 6 := by
      have ha2 := abs_linear_mul_rayleighDensity_deriv_le m c hq ha_nn
      have hk2 := abs_linear_mul_rayleighDensity_deriv_le m c hq hk_nn
      rw [abs_div, show |(12 : ℝ)| = 12 by norm_num]
      linarith [abs_sub (h' q (k : ℝ)) (h' q (a : ℝ))]
    have hint_rem :
        |(1 / 2) * ∫ x in (a : ℝ)..(k : ℝ), Asymptotics.periodicBernoulli 2 x * h'' q x| ≤
          C_rem :=
      abs_intervalIntegral_periodicBernoulli_mul_secondDeriv_le m c hq hak
    rw [hdiff_eq]
    have htri := abs_sub ((h q (a : ℝ) + h q (k : ℝ)) / 2 + (h' q (k : ℝ) - h' q (a : ℝ)) / 12)
      ((1 / 2) * ∫ x in (a : ℝ)..(k : ℝ), Asymptotics.periodicBernoulli 2 x * h'' q x)
    have htri2 := abs_add_le ((h q (a : ℝ) + h q (k : ℝ)) / 2) ((h' q (k : ℝ) - h' q (a : ℝ)) / 12)
    linarith

/-- Uniform finite-$q$ Euler–Maclaurin approximation for the Rayleigh density: for any fixed
function $g : \mathbb{R} \to \mathbb{R}$ piecewise linear on $[0, \infty)$, there exists a constant
$C \ge 0$ such that $\lvert \sum_{s=a}^b g(s) Q_q(s) - \int_a^b g(s) Q_q(s)\,ds \rvert \le C$
uniformly for all $q \ge 1$ and all $a \in \mathbb{N}, b \in \mathbb{N} \cup \{\infty\}$ with
$a \le b$. -/
theorem rayleighSumOn_sub_rayleighIntegralOn_bound {g : ℝ → ℝ}
    (hg : IsPiecewiseLinearOn (Set.Ici 0) g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 1 ≤ q → ∀ (a : ℕ) (b : ℕ∞), (a : ℕ∞) ≤ b →
      |rayleighSumOn g q a b - rayleighIntegralOn g q a b| ≤ C := by
  obtain ⟨u₀, m, c, B₀, hu₀, hB₀, haff, hbd⟩ := piecewiseLinear_eventually_affine hg
  obtain ⟨C_lin, _, hlin_bd⟩ := linear_mul_rayleighDensity_euler_maclaurin_bound m c
  -- Bound the compact discrepancy on `[0, u₀]` between `g` and `m * s + c`.
  let K : ℕ := ⌊u₀⌋₊ + 1
  let C_sum_diff : ℝ := (K : ℝ) * B₀ * 3
  let C_int_diff : ℝ := B₀ * u₀ * 3
  refine ⟨C_lin + C_sum_diff + C_int_diff, by positivity, fun {q} hq a b hab ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  have hQ_le3 : ∀ {s : ℝ}, 0 ≤ s → rayleighDensity q s ≤ 3 := fun {s} hs ↦
    (rayleighDensity_le_three_div_sqrt hq0 hs).trans (div_le_self (by norm_num) hsqrt1)
  have hdiff_pt : ∀ s : ℕ, |g (s : ℝ) - (m * (s : ℝ) + c)| * rayleighDensity q (s : ℝ) ≤
      if s < K then B₀ * 3 else 0 := fun s ↦ by
    by_cases hsK : s < K
    · rw [ite_eq_left hsK]
      by_cases hsu : (s : ℝ) ≤ u₀
      · exact mul_le_mul (hbd s ⟨Nat.cast_nonneg s, hsu⟩)
          (hQ_le3 (Nat.cast_nonneg s)) (rayleighDensity_nonneg hq0 (Nat.cast_nonneg s)) hB₀
      · rw [haff s (lt_of_not_ge hsu), sub_self, abs_zero, zero_mul]; positivity
    · rw [ite_eq_right hsK]
      have hsu : u₀ < (s : ℝ) := by
        have hk : K ≤ s := Nat.le_of_not_lt hsK
        have hlt : u₀ < (K : ℝ) := by
          dsimp only [K]; push_cast; exact Nat.lt_floor_add_one u₀
        exact hlt.trans_le (by exact_mod_cast hk)
      rw [haff s hsu, sub_self, abs_zero, zero_mul]
  have hfin_bound : ∀ (k : ℕ), a ≤ k →
      |rayleighSumOn g q a (k : ℕ∞) - rayleighIntegralOn g q a (k : ℕ∞)| ≤
        C_lin + C_sum_diff + C_int_diff := fun k hak ↦ by
    rw [rayleighSumOn_coe, rayleighIntegralOn_def, intervalDomain_coe]
    have hsum_lin := hlin_bd hq a k hak
    have hsum_diff :
        |∑ s ∈ Finset.Icc a k, g (s : ℝ) * rayleighDensity q (s : ℝ) -
          ∑ s ∈ Finset.Icc a k, (m * (s : ℝ) + c) * rayleighDensity q (s : ℝ)| ≤ C_sum_diff := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ s ∈ Finset.Icc a k, (g (s : ℝ) * rayleighDensity q (s : ℝ) -
              (m * (s : ℝ) + c) * rayleighDensity q (s : ℝ))|
          ≤ ∑ s ∈ Finset.Icc a k,
              |(g (s : ℝ) - (m * (s : ℝ) + c)) * rayleighDensity q (s : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
            ring_nf
        _ = ∑ s ∈ Finset.Icc a k, |g (s : ℝ) - (m * (s : ℝ) + c)| * rayleighDensity q (s : ℝ) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [abs_mul, abs_of_nonneg (rayleighDensity_nonneg hq0 (Nat.cast_nonneg s))]
        _ ≤ ∑ s ∈ Finset.Icc a k, (if s < K then B₀ * 3 else 0) :=
            Finset.sum_le_sum fun s _ ↦ hdiff_pt s
        _ ≤ ∑ _s ∈ Finset.range K, (B₀ * 3) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) (fun _ _ _ ↦ by positivity)
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        _ = C_sum_diff := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hint_diff :
        |(∫ s in Set.Icc (a : ℝ) (k : ℝ), g s * rayleighDensity q s) -
          (∫ s in Set.Icc (a : ℝ) (k : ℝ), (m * s + c) * rayleighDensity q s)| ≤ C_int_diff := by
      have hi1 : IntegrableOn (fun s ↦ g s * rayleighDensity q s) (Set.Icc (a : ℝ) (k : ℝ)) :=
        integrableOn_piecewiseLinear_mul_rayleighDensity hg hq0 a (k : ℕ∞)
      have hi2 : IntegrableOn (fun s ↦ (m * s + c) * rayleighDensity q s)
          (Set.Icc (a : ℝ) (k : ℝ)) := by
        have hlin_pl : IsPiecewiseLinearOn (Set.Ici 0) (fun s ↦ m * s + c) :=
          ⟨∅, fun x _ ↦ ⟨m, c, Eventually.of_forall fun _ ↦ rfl⟩⟩
        exact integrableOn_piecewiseLinear_mul_rayleighDensity hlin_pl hq0 a (k : ℕ∞)
      have hsub := MeasureTheory.integral_sub hi1 hi2
      have hsub' : (∫ s in Set.Icc (a : ℝ) (k : ℝ), g s * rayleighDensity q s) -
          (∫ s in Set.Icc (a : ℝ) (k : ℝ), (m * s + c) * rayleighDensity q s) =
          ∫ s in Set.Icc (a : ℝ) (k : ℝ),
            (g s * rayleighDensity q s - (m * s + c) * rayleighDensity q s) := hsub.symm
      rw [hsub']
      have hi_abs : IntegrableOn (fun s ↦ |g s - (m * s + c)| * rayleighDensity q s)
          (Set.Icc (a : ℝ) (k : ℝ)) :=
        IntegrableOn.congr_fun (hi1.sub hi2).norm (fun s hs ↦ by
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul,
            abs_of_nonneg (rayleighDensity_nonneg hq0 (le_trans (Nat.cast_nonneg a) hs.1))])
          measurableSet_Icc
      have hle_abs : |∫ s in Set.Icc (a : ℝ) (k : ℝ),
          (g s * rayleighDensity q s - (m * s + c) * rayleighDensity q s)| ≤
          ∫ s in Set.Icc (a : ℝ) (k : ℝ), |g s - (m * s + c)| * rayleighDensity q s := by
        refine (MeasureTheory.abs_integral_le_integral_abs).trans_eq ?_
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg a) hs.1
        rw [← sub_mul, abs_mul, abs_of_nonneg (rayleighDensity_nonneg hq0 hs0)]
      have hle_u₀ : ∫ s in Set.Icc (a : ℝ) (k : ℝ), |g s - (m * s + c)| * rayleighDensity q s ≤
          ∫ s in Set.Icc (0 : ℝ) u₀, B₀ * 3 := by
        have hcongr_zero : ∫ s in Set.Icc (a : ℝ) (k : ℝ),
            |g s - (m * s + c)| * rayleighDensity q s =
            ∫ s in Set.Icc (a : ℝ) (k : ℝ) ∩ Set.Icc (0 : ℝ) u₀,
              |g s - (m * s + c)| * rayleighDensity q s := by
          refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ?_ ?_ ?_
          · exact (measurableSet_Icc (a := (a : ℝ)) (b := (k : ℝ))).nullMeasurableSet
          · exact Set.inter_subset_left
          · refine Eventually.of_forall fun s hs ↦ ?_
            have hs_ge0 : 0 ≤ s := le_trans (Nat.cast_nonneg a) (Set.mem_Icc.mp hs.1).1
            have hs_gt : u₀ < s := by
              by_contra hle
              exact hs.2 ⟨hs.1, Set.mem_Icc.mpr ⟨hs_ge0, not_lt.mp hle⟩⟩
            rw [haff s hs_gt, sub_self, abs_zero, zero_mul]
        rw [hcongr_zero]
        have hdom_u₀ : IntegrableOn (fun _ : ℝ ↦ B₀ * 3) (Set.Icc (0 : ℝ) u₀) :=
          integrableOn_const (by simp [Real.volume_Icc])
        refine (MeasureTheory.setIntegral_mono_on (hi_abs.mono_set Set.inter_subset_left)
          (hdom_u₀.mono_set Set.inter_subset_right) (measurableSet_Icc.inter measurableSet_Icc)
          fun s hs ↦ ?_).trans (MeasureTheory.setIntegral_mono_set hdom_u₀
            (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun _ h ↦ h.2))
        exact mul_le_mul (hbd s hs.2) (hQ_le3 (Set.mem_Icc.mp hs.2).1)
          (rayleighDensity_nonneg hq0 (Set.mem_Icc.mp hs.2).1) hB₀
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hu₀] at hle_u₀
      linarith
    set Sg : ℝ := ∑ s ∈ Finset.Icc a k, g (s : ℝ) * rayleighDensity q (s : ℝ)
    set Slin : ℝ := ∑ s ∈ Finset.Icc a k, (m * (s : ℝ) + c) * rayleighDensity q (s : ℝ)
    set Ig : ℝ := ∫ s in Set.Icc (a : ℝ) (k : ℝ), g s * rayleighDensity q s
    set Ilin : ℝ := ∫ s in Set.Icc (a : ℝ) (k : ℝ), (m * s + c) * rayleighDensity q s
    calc |Sg - Ig| = |(Sg - Slin) + (Slin - Ilin) - (Ig - Ilin)| := by ring_nf
      _ ≤ |(Sg - Slin) + (Slin - Ilin)| + |Ig - Ilin| := abs_sub _ _
      _ ≤ |Sg - Slin| + |Slin - Ilin| + |Ig - Ilin| := by gcongr; exact abs_add_le _ _
      _ ≤ C_sum_diff + C_lin + C_int_diff := by gcongr
      _ = C_lin + C_sum_diff + C_int_diff := by ring
  cases b with
  | coe k =>
    exact hfin_bound k (by exact_mod_cast hab)
  | top =>
    have hs_summ :
        Summable (fun k : ℕ ↦ g ((a + k : ℕ) : ℝ) * rayleighDensity q ((a + k : ℕ) : ℝ)) :=
      (summable_piecewiseLinear_mul_rayleighDensity hg hq0).comp_injective (add_right_injective a)
    have hlim_sum : Tendsto (fun N : ℕ ↦ rayleighSumOn g q a ((a + N : ℕ) : ℕ∞)) atTop
        (𝓝 (rayleighSumOn g q a ⊤)) := by
      rw [rayleighSumOn_top]
      have hhas' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
          g ((a + k : ℕ) : ℝ) * rayleighDensity q ((a + k : ℕ) : ℝ)) atTop
          (𝓝 (∑' k : ℕ, g ((a + k : ℕ) : ℝ) * rayleighDensity q ((a + k : ℕ) : ℝ))) :=
        hs_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine hhas'.congr' (Eventually.of_forall fun N ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [rayleighSumOn_coe]
      refine Finset.sum_bij (fun k _ ↦ a + k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right a k, by
          have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
        (fun s hs ↦ by
          rw [Finset.mem_Icc] at hs
          exact ⟨s - a, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    have hlim_int : Tendsto (fun N : ℕ ↦ rayleighIntegralOn g q a ((a + N : ℕ) : ℕ∞)) atTop
        (𝓝 (rayleighIntegralOn g q a ⊤)) := by
      have hIoi : IntegrableOn (fun s ↦ g s * rayleighDensity q s) (Set.Ioi (a : ℝ)) :=
        (integrableOn_piecewiseLinear_mul_rayleighDensity hg hq0 a ⊤).mono_set
          Set.Ioi_subset_Ici_self
      have hcast_top : Tendsto (fun N : ℕ ↦ ((a + N : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp
          ((Filter.tendsto_add_atTop_nat a).comp tendsto_id)).congr
          fun N ↦ by simp [Nat.add_comm]
      have hIoi_lim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a : ℝ) hIoi hcast_top
      rw [rayleighIntegralOn_def, intervalDomain_top, MeasureTheory.integral_Ici_eq_integral_Ioi]
      refine hIoi_lim.congr' (Eventually.of_forall fun N ↦ ?_)
      dsimp only
      rw [rayleighIntegralOn_def, intervalDomain_coe, MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_add_right a N)]
    have hlim_diff := (hlim_sum.sub hlim_int).abs
    exact le_of_tendsto hlim_diff
      (Eventually.of_forall fun N ↦ hfin_bound (a + N) (Nat.le_add_right a N))

/-- Uniform asymptotic $O(1)$ Euler–Maclaurin approximation for the Rayleigh density: for any fixed
piecewise linear function $g$ on $[0, \infty)$, there exists a single $C \ge 0$ valid for all
$a \le b$ such that `rayleighSumOn g q a b - rayleighIntegralOn g q a b` is $O(1)$ as $q \to \infty$
with constant $C$. -/
theorem isBigO_rayleighSumOn_sub_rayleighIntegralOn {g : ℝ → ℝ}
    (hg : IsPiecewiseLinearOn (Set.Ici 0) g) :
    ∃ C : ℝ, ∀ (a : ℕ) (b : ℕ∞), (a : ℕ∞) ≤ b →
      Asymptotics.IsBigOWith C atTop
        (fun q : ℝ ↦ rayleighSumOn g q a b - rayleighIntegralOn g q a b)
        (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := rayleighSumOn_sub_rayleighIntegralOn_bound hg
  refine ⟨C, fun a b hab ↦ ?_⟩
  rw [Asymptotics.isBigOWith_iff]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using hC hq a b hab

/-- At $q = 2$, $g(s) = s$, and $s = 1$, the second derivative of $h(s) = s Q_2(s)$ equals
$-\frac{1}{8} e^{-1/4}$ and differs from the expression
$\bigl(\frac{2 g'(s)}{q} - \frac{s^2 g'(s)}{q^3} + \frac{s^3 g(s)}{q^3} -
\frac{3 s g(s)}{q^2}\bigr) e^{-s^2 / (2q)}$ evaluated at $(q, s) = (2, 1)$ (which gives
$\frac{1}{4} e^{-1/4}$). -/
theorem iteratedDeriv_mul_rayleighDensity_two_ne_paper :
    iteratedDeriv 2 (fun s : ℝ ↦ s * rayleighDensity 2 s) 1 =
      -(1 / 8 : ℝ) * Real.exp (-(1 / 4 : ℝ)) ∧
    iteratedDeriv 2 (fun s : ℝ ↦ s * rayleighDensity 2 s) 1 ≠
      ((2 : ℝ) / 2 - 1 ^ 2 / 2 ^ 3 + 1 ^ 4 / 2 ^ 3 - 3 * 1 ^ 2 / 2 ^ 2) *
        Real.exp (-1 ^ 2 / (2 * 2)) := by
  have h1 : deriv (fun s : ℝ ↦ s * rayleighDensity 2 s) =
      fun x : ℝ ↦ ((2 * 1 * x + 0) / 2 - (1 * x ^ 3 + 0 * x ^ 2) / 2 ^ 2) *
        Real.exp (-x ^ 2 / (2 * 2)) := by
    funext x
    exact ((hasDerivAt_linear_mul_rayleighDensity (q := 2) (by norm_num) 1 0
      x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring_nf)).deriv
  have hval : iteratedDeriv 2 (fun s : ℝ ↦ s * rayleighDensity 2 s) 1 =
      -(1 / 8 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1,
      (hasDerivAt_linear_mul_rayleighDensity_deriv (q := 2) (by norm_num) 1 0 1).deriv]
    ring_nf
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hexp : Real.exp (-(1 / 4 : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have heq' : -(1 / 8 : ℝ) * Real.exp (-(1 / 4 : ℝ)) =
      (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
    have harg : (-1 ^ 2 / (2 * 2) : ℝ) = -(1 / 4 : ℝ) := by norm_num
    have hc : ((2 : ℝ) / 2 - 1 ^ 2 / 2 ^ 3 + 1 ^ 4 / 2 ^ 3 - 3 * 1 ^ 2 / 2 ^ 2) = 1 / 4 := by
      norm_num
    rw [harg, hc] at heq
    exact heq
  have hcoeff : -(1 / 8 : ℝ) = (1 / 4 : ℝ) := mul_right_cancel₀ hexp heq'
  norm_num at hcoeff

end Papers.arxiv_2506_12844
