module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, "Analysis of Discrete Stochastic Population Models with Normal Distribution",
arXiv:2504.14296 (v1), https://arxiv.org/abs/2504.14296. Original paper copyright (c) 2025 Haiyan
Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_14296/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Raw Moments and Nonlinear Logistic Moments of Real Gaussian Distributions

This module formalizes the normal density representation, affine standardization, binomial
raw-moment expansion, standard normal odd and even moment formulas via the Gamma function and
factorials, the first four raw moments of `ProbabilityTheory.gaussianReal`, and the `HasLaw`
expectation, variance, square-integrability, and nonlinear logistic moment identities for
real-valued normal random variables `X` and `X * (1 - X)` from Haiyan Wang, *Analysis of Discrete
Stochastic Population Models with Normal Distribution* (`arXiv:2504.14296v1`).

## Main declarations

- **Gaussian density and Lebesgue integral representation**:
  - `Papers.arxiv_2504_14296.gaussianPDFReal_eq_exp_div_sqrt`: explicit density formula
    `1 / √(2 * π * v) * exp (-(x - μ) ^ 2 / (2 * v))` for `v ≠ 0`.
  - `Papers.arxiv_2504_14296.integral_pow_gaussianReal_eq_integral_mul_pdf`: raw-moment integral
    against `gaussianPDFReal` for `v ≠ 0`.
- **Standardization and binomial raw-moment expansion**:
  - `Papers.arxiv_2504_14296.gaussianReal_map_add_mul_std`: pushforward of `gaussianReal 0 1`
    under `z ↦ μ + σ * z` equals `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`.
  - `Papers.arxiv_2504_14296.integral_pow_gaussianReal_eq_sum_std`: binomial expansion of the
    `n`th raw moment of `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` in terms of standard normal moments.
- **Standard normal odd and even raw moments**:
  - `Papers.arxiv_2504_14296.integral_pow_odd_stdGaussianReal`: odd raw moments of
    `gaussianReal 0 1` vanish.
  - `Papers.arxiv_2504_14296.integral_pow_even_stdGaussianReal_eq_gamma`: even raw moments of
    `gaussianReal 0 1` in terms of `Real.Gamma (n + 1 / 2)`.
  - `Papers.arxiv_2504_14296.integral_pow_even_stdGaussianReal`: factorial formula
    `(2 * n)! / (2 ^ n * n!)` for even raw moments of `gaussianReal 0 1`.
  - `Papers.arxiv_2504_14296.integral_pow_two_stdGaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_four_stdGaussianReal`: second and fourth moments `1` and
    `3` of `gaussianReal 0 1`.
- **First four raw moments of `gaussianReal μ v`**:
  - `Papers.arxiv_2504_14296.integral_pow_one_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_two_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_three_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_four_gaussianReal`.
- **Random-variable `HasLaw` moment and logistic transformation API**:
  - `Papers.arxiv_2504_14296.HasLaw.integrable_pow_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.memLp_two_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.variance_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_pow_two_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_pow_three_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_pow_four_of_gaussianReal`.
  - `Papers.arxiv_2504_14296.HasLaw.memLp_two_mul_one_sub_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_mul_one_sub_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_sq_mul_one_sub_of_gaussianReal`.

## Source correspondence

- `nomal4-18.tex` (`arXiv:2504.14296v1`):
  - Section 6 (`\label{appendix}`, ll. 378–385, normal density and moment integral):
    `gaussianPDFReal_eq_exp_div_sqrt`, `integral_pow_gaussianReal_eq_integral_mul_pdf`.
  - Section 6 (`\label{appendix}`, ll. 386–409, standardization `x = μ + σ z` and binomial
    expansion): `gaussianReal_map_add_mul_std`, `integral_pow_gaussianReal_eq_sum_std`.
  - Section 6 (`\label{appendix}`, ll. 410–447, odd/even standard normal moments and
    `\label{gamm}`): `integral_pow_odd_stdGaussianReal`,
    `integral_pow_even_stdGaussianReal_eq_gamma`, `integral_pow_even_stdGaussianReal`,
    `integral_pow_two_stdGaussianReal`, `integral_pow_four_stdGaussianReal`.
  - Section 2 (`\label{r1}`, ll. 76–80) and Section 6 (`\label{appendix}`, ll. 448–456, first four
    raw moments of `N(μ, σ ^ 2)`): `integral_pow_one_gaussianReal`,
    `integral_pow_two_gaussianReal`, `integral_pow_three_gaussianReal`,
    `integral_pow_four_gaussianReal`, `HasLaw.integrable_pow_of_gaussianReal`,
    `HasLaw.memLp_two_of_gaussianReal`, `HasLaw.integral_of_gaussianReal`,
    `HasLaw.variance_of_gaussianReal`, `HasLaw.integral_pow_two_of_gaussianReal`,
    `HasLaw.integral_pow_three_of_gaussianReal`, `HasLaw.integral_pow_four_of_gaussianReal`.
  - Section 2 (ll. 86–88 and `\label{eq:17b}`, ll. 112–123, moments of `X_t (1 - X_t)` and
    `X_t ^ 2 (1 - X_t) ^ 2`): `HasLaw.memLp_two_mul_one_sub_of_gaussianReal`,
    `HasLaw.integral_mul_one_sub_of_gaussianReal`,
    `HasLaw.integral_sq_mul_one_sub_of_gaussianReal`.
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Nat NNReal Real

namespace Papers.arxiv_2504_14296

/-! ### 1. Gaussian Density and Lebesgue Integral Representation -/

/-- For a real Gaussian distribution of nonzero variance `v`, the probability density function at
`x` equals `(1 / √(2 * π * v)) * exp (-(x - μ) ^ 2 / (2 * v))`. -/
theorem gaussianPDFReal_eq_exp_div_sqrt (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x =
      1 / √(2 * Real.pi * (v : ℝ)) * Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt : √(2 * Real.pi * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  apply mul_left_cancel₀ hsqrt
  rw [gaussianPDFReal_def, ← mul_assoc, mul_inv_cancel₀ hsqrt, ← mul_assoc,
    mul_one_div_cancel hsqrt]

/-- For a real Gaussian distribution of nonzero variance `v`, the `n`th raw moment equals the
Lebesgue integral of `x ^ n * gaussianPDFReal μ v x` over `ℝ`. -/
theorem integral_pow_gaussianReal_eq_integral_mul_pdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    ∫ x, x ^ n ∂gaussianReal μ v = ∫ x, x ^ n * gaussianPDFReal μ v x := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  congr 1 with x
  exact mul_comm (gaussianPDFReal μ v x) (x ^ n)

/-! ### 2. Standardization and Binomial Raw-Moment Expansion -/

/-- Pushing forward the standard normal measure `gaussianReal 0 1` along the affine map
`z ↦ μ + σ * z` yields the Gaussian measure `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem gaussianReal_map_add_mul_std (μ σ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ μ + σ * z) = gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have hcomp : (fun z : ℝ ↦ μ + σ * z) = (fun y : ℝ ↦ μ + y) ∘ (fun z : ℝ ↦ σ * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  congr 1

/-- Binomial expansion of the `n`th raw moment of `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` in terms
of the raw moments of the standard normal distribution `gaussianReal 0 1`. -/
theorem integral_pow_gaussianReal_eq_sum_std (μ σ : ℝ) (n : ℕ) :
    ∫ x, x ^ n ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * μ ^ (n - k) * σ ^ k * ∫ z, z ^ k ∂gaussianReal 0 1 := by
  rw [← gaussianReal_map_add_mul_std μ σ, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun z : ℝ ↦ (μ + σ * z) ^ n) =
      fun z : ℝ ↦ ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * μ ^ (n - k) * σ ^ k) * z ^ k := by
    ext z
    rw [add_comm μ (σ * z), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, integral_finsetSum _ fun k _ ↦ (TauCeti.integrable_pow_gaussianReal 0 1 k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mul_assoc]

/-! ### 3. Standard Normal Odd and Even Raw Moments -/

/-- Every odd raw moment of the standard normal distribution `gaussianReal 0 1` vanishes. -/
@[simp]
theorem integral_pow_odd_stdGaussianReal (n : ℕ) :
    ∫ z, z ^ (2 * n + 1) ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using h

/-- The `2 * n`th raw moment of the standard normal distribution `gaussianReal 0 1` equals
`(2 ^ n / √π) * Γ(n + 1 / 2)`. -/
theorem integral_pow_even_stdGaussianReal_eq_gamma (n : ℕ) :
    ∫ z, z ^ (2 * n) ∂gaussianReal 0 1 =
      (2 : ℝ) ^ n / √Real.pi * Real.Gamma ((n : ℝ) + 1 / 2) := by
  have habs : (∫ z : ℝ, z ^ (2 * n) ∂gaussianReal 0 1) =
      ∫ z : ℝ, |z - 0| ^ (2 * n) ∂gaussianReal 0 1 := by
    congr 1 with z
    simp only [sub_zero, pow_mul, sq_abs]
  rw [habs, TauCeti.Probability.integral_abs_sub_pow_gaussianReal]
  have hhalf_even : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
  have hhalf_succ : (((2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
  rw [NNReal.coe_one, mul_one, hhalf_even, Real.rpow_natCast, hhalf_succ]
  ring

private lemma two_mul_factorial_eq (n : ℕ) :
    (2 * n).factorial = 2 ^ n * n.factorial * (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial, Nat.add_sub_cancel, ← h1,
      Nat.doubleFactorial_two_mul]

/-- The `2 * n`th raw moment of the standard normal distribution `gaussianReal 0 1` equals
`(2 * n)! / (2 ^ n * n!)`. -/
theorem integral_pow_even_stdGaussianReal (n : ℕ) :
    ∫ z, z ^ (2 * n) ∂gaussianReal 0 1 =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  rw [integral_pow_even_stdGaussianReal_eq_gamma, Real.Gamma_nat_add_half, two_mul_factorial_eq]
  push_cast
  have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hpi, hpow, hfac]

/-- The second raw moment of the standard normal distribution `gaussianReal 0 1` equals `1`. -/
theorem integral_pow_two_stdGaussianReal : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa [Nat.factorial] using integral_pow_even_stdGaussianReal 1

/-- The fourth raw moment of the standard normal distribution `gaussianReal 0 1` equals `3`. -/
theorem integral_pow_four_stdGaussianReal : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := integral_pow_even_stdGaussianReal 2
  norm_num [Nat.factorial] at h
  exact h

/-! ### 4. First Four Raw Moments of `gaussianReal μ v` -/

private lemma gaussianReal_eq_std_sqrt (μ : ℝ) (v : ℝ≥0) :
    gaussianReal μ v = gaussianReal μ ⟨√(v : ℝ) ^ 2, sq_nonneg _⟩ := by
  congr 1
  exact Subtype.ext (Real.sq_sqrt v.coe_nonneg).symm

private lemma integral_const_one_stdGaussianReal : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
  simp

private lemma integral_pow_one_stdGaussianReal : ∫ z, z ^ 1 ∂gaussianReal 0 1 = 0 :=
  integral_pow_odd_stdGaussianReal 0

private lemma integral_pow_three_stdGaussianReal : ∫ z, z ^ 3 ∂gaussianReal 0 1 = 0 :=
  integral_pow_odd_stdGaussianReal 1

/-- The first raw moment (mean) of `gaussianReal μ v` is `μ`. -/
theorem integral_pow_one_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ∂gaussianReal μ v = μ :=
  integral_id_gaussianReal

/-- The second raw moment of `gaussianReal μ v` is `μ ^ 2 + v`. -/
theorem integral_pow_two_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal μ v = μ ^ 2 + (v : ℝ) := by
  rw [TauCeti.Probability.integral_sq_gaussianReal, add_comm]

/-- The third raw moment of `gaussianReal μ v` is `μ ^ 3 + 3 * μ * v`. -/
theorem integral_pow_three_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂gaussianReal μ v = μ ^ 3 + 3 * μ * (v : ℝ) := by
  rw [gaussianReal_eq_std_sqrt μ v, integral_pow_gaussianReal_eq_sum_std]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    integral_const_one_stdGaussianReal, integral_pow_one_stdGaussianReal,
    integral_pow_two_stdGaussianReal, integral_pow_three_stdGaussianReal,
    Real.sq_sqrt v.coe_nonneg, show Nat.choose 3 0 = 1 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring

/-- The fourth raw moment of `gaussianReal μ v` is `μ ^ 4 + 6 * μ ^ 2 * v + 3 * v ^ 2`. -/
theorem integral_pow_four_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal μ v = μ ^ 4 + 6 * μ ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  have hsqrt4 : √(v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
  rw [gaussianReal_eq_std_sqrt μ v, integral_pow_gaussianReal_eq_sum_std]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    integral_const_one_stdGaussianReal, integral_pow_one_stdGaussianReal,
    integral_pow_two_stdGaussianReal, integral_pow_three_stdGaussianReal,
    integral_pow_four_stdGaussianReal, Real.sq_sqrt v.coe_nonneg, hsqrt4,
    show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 2 = 6 from rfl,
    show Nat.choose 4 4 = 1 from rfl]
  push_cast
  ring

/-! ### 5. Random-Variable `HasLaw` Moments and Logistic Nonlinear Transformations -/

section HasLawMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}

/-- Every nonnegative integer power `X ^ n` of a real Gaussian random variable is integrable. -/
theorem HasLaw.integrable_pow_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P :=
  hX.integrable_fun_comp (TauCeti.integrable_pow_gaussianReal μ v n)

/-- Every real Gaussian random variable belongs to `L²(P)`. -/
theorem HasLaw.memLp_two_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    MemLp X 2 P :=
  hX.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)

/-- The expectation of a random variable with law `gaussianReal μ v` is `μ`. -/
theorem HasLaw.integral_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ∂P = μ := by
  rw [hX.integral_eq, integral_pow_one_gaussianReal]

/-- The variance of a random variable with law `gaussianReal μ v` is `v`. -/
theorem HasLaw.variance_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    variance X P = (v : ℝ) := by
  rw [hX.variance_eq, variance_id_gaussianReal]

/-- The second raw moment of a random variable with law `gaussianReal μ v` is `μ ^ 2 + v`. -/
theorem HasLaw.integral_pow_two_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ^ 2 ∂P = μ ^ 2 + (v : ℝ) := by
  rw [← integral_pow_two_gaussianReal μ v]
  exact hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable

/-- The third raw moment of a random variable with law `gaussianReal μ v` is
`μ ^ 3 + 3 * μ * v`. -/
theorem HasLaw.integral_pow_three_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ^ 3 ∂P = μ ^ 3 + 3 * μ * (v : ℝ) := by
  rw [← integral_pow_three_gaussianReal μ v]
  exact hX.integral_comp (f := fun x : ℝ ↦ x ^ 3) (continuous_pow 3).aestronglyMeasurable

/-- The fourth raw moment of a random variable with law `gaussianReal μ v` is
`μ ^ 4 + 6 * μ ^ 2 * v + 3 * v ^ 2`. -/
theorem HasLaw.integral_pow_four_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ^ 4 ∂P = μ ^ 4 + 6 * μ ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
  rw [← integral_pow_four_gaussianReal μ v]
  exact hX.integral_comp (f := fun x : ℝ ↦ x ^ 4) (continuous_pow 4).aestronglyMeasurable

/-- For a real Gaussian random variable `X`, the nonlinear logistic transform `X * (1 - X)` belongs
to `L²(P)`. -/
theorem HasLaw.memLp_two_mul_one_sub_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    MemLp (fun ω ↦ X ω * (1 - X ω)) 2 P := by
  have hpoly : MemLp (fun x : ℝ ↦ x * (1 - x)) 2 (gaussianReal μ v) := by
    let q : ℝ[X] := Polynomial.X * (1 - Polynomial.X)
    have h := TauCeti.memLp_two_eval_gaussianReal μ v q
    have heval : (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ x * (1 - x) := by
      ext x
      simp [q]
    rwa [heval] at h
  exact hX.memLp_fun_comp hpoly

/-- For a random variable `X` with law `gaussianReal μ v`, the expectation of `X * (1 - X)` equals
`μ - (μ ^ 2 + v)`. -/
theorem HasLaw.integral_mul_one_sub_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω * (1 - X ω) ∂P = μ - (μ ^ 2 + (v : ℝ)) := by
  have h1 : Integrable X P := by
    simpa only [pow_one] using HasLaw.integrable_pow_of_gaussianReal hX 1
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := HasLaw.integrable_pow_of_gaussianReal hX 2
  have hsub : (fun ω ↦ X ω * (1 - X ω)) = fun ω ↦ X ω - X ω ^ 2 := by
    ext ω
    ring
  rw [hsub, integral_sub h1 h2, HasLaw.integral_of_gaussianReal hX,
    HasLaw.integral_pow_two_of_gaussianReal hX]

/-- For a random variable `X` with law `gaussianReal μ v`, the expectation of
`X ^ 2 * (1 - X) ^ 2` equals
`μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 + (6 * μ ^ 2 * v - 6 * μ * v + v) + 3 * v ^ 2`. -/
theorem HasLaw.integral_sq_mul_one_sub_of_gaussianReal (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, X ω ^ 2 * (1 - X ω) ^ 2 ∂P =
      μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 + (6 * μ ^ 2 * (v : ℝ) - 6 * μ * (v : ℝ) + (v : ℝ)) +
        3 * (v : ℝ) ^ 2 := by
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := HasLaw.integrable_pow_of_gaussianReal hX 2
  have h3 : Integrable (fun ω ↦ 2 * X ω ^ 3) P :=
    (HasLaw.integrable_pow_of_gaussianReal hX 3).const_mul 2
  have h23 : Integrable (fun ω ↦ X ω ^ 2 - 2 * X ω ^ 3) P := h2.sub h3
  have h4 : Integrable (fun ω ↦ X ω ^ 4) P := HasLaw.integrable_pow_of_gaussianReal hX 4
  have hexp : (fun ω ↦ X ω ^ 2 * (1 - X ω) ^ 2) =
      fun ω ↦ (X ω ^ 2 - 2 * X ω ^ 3) + X ω ^ 4 := by
    ext ω
    ring
  rw [hexp, integral_add h23 h4, integral_sub h2 h3, integral_const_mul,
    HasLaw.integral_pow_two_of_gaussianReal hX, HasLaw.integral_pow_three_of_gaussianReal hX,
    HasLaw.integral_pow_four_of_gaussianReal hX]
  ring

end HasLawMoments

end Papers.arxiv_2504_14296
