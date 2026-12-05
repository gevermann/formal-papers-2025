module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Trigonometric Polynomial Summations and Oscillatory Sum Bounds

This module formalizes the displayed identity `\eqref{eq:lemma2}` in Proof Box 4 on closed-form
derivatives of complex exponential geometric sums and establishes uniform and asymptotic `O(N^L)`
/ `o(N^{L+1})` bounds for oscillatory trigonometric polynomial sums
`\sum_{n=1}^N n^L \cos(n\theta + \psi)` and `\sum_{n=1}^N n^L \sin(n\theta + \psi)`
(`L = 0, 1, 2`) from Section III and Proof Box 4 (Part 1) of `arXiv:2505.03098v1`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03098

open scoped BigOperators
open Filter Asymptotics

/-! ## Section 1: Summations of Trigonometric Polynomials (`\eqref{eq:lemma2}`) -/

/-- The complex exponential sum `f(ω) = ∑_{n=1}^N e^{j(nω + φ)}` from line 628 of
`arXiv:2505.03098v1`. -/
noncomputable def expTrigSum (N : ℕ) (φ ω : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) + (φ : ℂ)))

/-- The closed-form geometric series ratio
`e^{j(ω + φ)} (1 - e^{j N ω}) / (1 - e^{j ω})` from line 640 of `arXiv:2505.03098v1`. -/
noncomputable def expTrigClosedForm (N : ℕ) (φ ω : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω : ℂ) + (φ : ℂ))) *
    (1 - Complex.exp (Complex.I * (N : ℂ) * (ω : ℂ))) /
    (1 - Complex.exp (Complex.I * (ω : ℂ)))

private lemma expTrigSum_mul_one_sub (N : ℕ) (φ ω : ℝ) :
    expTrigSum N φ ω * (1 - Complex.exp (Complex.I * (ω : ℂ))) =
      Complex.exp (Complex.I * ((ω : ℂ) + (φ : ℂ))) *
        (1 - Complex.exp (Complex.I * (N : ℂ) * (ω : ℂ))) := by
  induction N with
  | zero =>
    simp [expTrigSum]
  | succ N ih =>
    have hle : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    rw [expTrigSum, Finset.sum_Icc_succ_top hle]
    change (expTrigSum N φ ω +
        Complex.exp (Complex.I * (((N + 1 : ℕ) : ℂ) * (ω : ℂ) + (φ : ℂ)))) *
      (1 - Complex.exp (Complex.I * (ω : ℂ))) = _
    rw [add_mul, ih]
    have h1 : Complex.exp (Complex.I * ((ω : ℂ) + (φ : ℂ))) *
        Complex.exp (Complex.I * (N : ℂ) * (ω : ℂ)) =
        Complex.exp (Complex.I * (((N : ℂ) + 1) * (ω : ℂ) + (φ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h2 : Complex.exp (Complex.I * (((N : ℂ) + 1) * (ω : ℂ) + (φ : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ)) =
        Complex.exp (Complex.I * ((ω : ℂ) + (φ : ℂ))) *
          Complex.exp (Complex.I * ((N : ℂ) + 1) * (ω : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    push_cast
    linear_combination -h1 - h2

/-- Geometric summation identity for `f(ω)` (lines 628, 640, 642 of `arXiv:2505.03098v1`). -/
theorem expTrigSum_eq_expTrigClosedForm (N : ℕ) (φ ω : ℝ)
    (hω : Complex.exp (Complex.I * (ω : ℂ)) ≠ 1) :
    expTrigSum N φ ω = expTrigClosedForm N φ ω := by
  have hsub : 1 - Complex.exp (Complex.I * (ω : ℂ)) ≠ 0 := sub_ne_zero.mpr hω.symm
  rw [expTrigClosedForm, eq_div_iff hsub]
  exact expTrigSum_mul_one_sub N φ ω

private lemma exp_I_mul_ne_one_of_cos_ne_one {ω : ℝ} (hω : Real.cos ω ≠ 1) :
    Complex.exp (Complex.I * (ω : ℂ)) ≠ 1 := by
  intro h
  apply hω
  have hre := congrArg Complex.re h
  rw [mul_comm Complex.I (ω : ℂ), Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  exact hre

/-- Geometric summation identity for `f(ω)` under the real condition `Real.cos ω ≠ 1`. -/
theorem expTrigSum_eq_expTrigClosedForm_of_cos_ne_one (N : ℕ) (φ ω : ℝ)
    (hω : Real.cos ω ≠ 1) :
    expTrigSum N φ ω = expTrigClosedForm N φ ω :=
  expTrigSum_eq_expTrigClosedForm N φ ω (exp_I_mul_ne_one_of_cos_ne_one hω)

/-- Equality of `L`-th order derivatives of the complex exponential sum and its closed-form
geometric series ratio away from `e^{j ω} = 1`. -/
theorem iteratedDeriv_expTrigSum_eq_expTrigClosedForm (N L : ℕ) (φ ω : ℝ)
    (hω : Complex.exp (Complex.I * (ω : ℂ)) ≠ 1) :
    iteratedDeriv L (expTrigSum N φ) ω = iteratedDeriv L (expTrigClosedForm N φ) ω := by
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hopen : IsOpen {x : ℝ | Complex.exp (Complex.I * (x : ℂ)) ≠ 1} :=
    isOpen_ne_fun hcont continuous_const
  have hev : expTrigSum N φ =ᶠ[nhds ω] expTrigClosedForm N φ :=
    Filter.eventually_of_mem (hopen.mem_nhds hω) fun x hx ↦
      expTrigSum_eq_expTrigClosedForm N φ x hx
  exact hev.iteratedDeriv_eq L

/-- Equality of `L`-th order derivatives of the complex exponential sum and its closed-form
geometric series ratio under `Real.cos ω ≠ 1`. -/
theorem iteratedDeriv_expTrigSum_eq_expTrigClosedForm_of_cos_ne_one (N L : ℕ) (φ ω : ℝ)
    (hω : Real.cos ω ≠ 1) :
    iteratedDeriv L (expTrigSum N φ) ω = iteratedDeriv L (expTrigClosedForm N φ) ω :=
  iteratedDeriv_expTrigSum_eq_expTrigClosedForm N L φ ω (exp_I_mul_ne_one_of_cos_ne_one hω)

private lemma hasDerivAt_expTrigTerm (n L : ℕ) (φ ω : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (Complex.I * (n : ℂ)) ^ L *
        Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ) + (φ : ℂ))))
      ((Complex.I * (n : ℂ)) ^ (L + 1) *
        Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) + (φ : ℂ)))) ω := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * ((n : ℂ) * (x : ℂ) + (φ : ℂ)))
      (Complex.I * (n : ℂ)) ω := by
    simpa [mul_one] using
      (((hasDerivAt_id ω).ofReal_comp.const_mul (n : ℂ)).add_const (φ : ℂ)).const_mul Complex.I
  have hexp := (hlin.cexp).const_mul ((Complex.I * (n : ℂ)) ^ L)
  convert hexp using 1
  rw [pow_succ]
  ring

/-- The `L`-th order derivative formula `\partial_ω^L f(ω) = ∑_{n=1}^N (j n)^L e^{j(nω + φ)}`
from line 644 of `arXiv:2505.03098v1`. -/
theorem iteratedDeriv_expTrigSum (N L : ℕ) (φ ω : ℝ) :
    iteratedDeriv L (expTrigSum N φ) ω =
      ∑ n ∈ Finset.Icc 1 N,
        (Complex.I * (n : ℂ)) ^ L *
          Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) + (φ : ℂ))) := by
  revert ω
  induction L with
  | zero =>
    intro ω
    simp [expTrigSum]
  | succ L ih =>
    intro ω
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv L (expTrigSum N φ) =
        fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
          (Complex.I * (n : ℂ)) ^ L *
            Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ) + (φ : ℂ))) :=
      funext ih
    rw [hfun]
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
          (Complex.I * (n : ℂ)) ^ L *
            Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ) + (φ : ℂ))))
        (∑ n ∈ Finset.Icc 1 N,
          (Complex.I * (n : ℂ)) ^ (L + 1) *
            Complex.exp (Complex.I * ((n : ℂ) * (ω : ℂ) + (φ : ℂ)))) ω := by
      simpa [Finset.sum_fn] using HasDerivAt.sum fun n _ ↦ hasDerivAt_expTrigTerm n L φ ω
    exact hsum.deriv

private lemma neg_I_pow_mul_iteratedDeriv_expTrigSum (N L : ℕ) (φ ω : ℝ) :
    (-Complex.I) ^ L * iteratedDeriv L (expTrigSum N φ) ω =
      ∑ n ∈ Finset.Icc 1 N,
        (((n : ℝ) ^ L : ℝ) : ℂ) *
          Complex.exp ((((n : ℝ) * ω + φ : ℝ) : ℂ) * Complex.I) := by
  rw [iteratedDeriv_expTrigSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_assoc, ← mul_pow]
  have hI : -Complex.I * (Complex.I * (n : ℂ)) = ((n : ℝ) : ℂ) := by
    calc -Complex.I * (Complex.I * (n : ℂ))
        = -(Complex.I * Complex.I) * (n : ℂ) := by ring
      _ = (n : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = ((n : ℝ) : ℂ) := by norm_cast
  rw [hI, ← Complex.ofReal_pow]
  congr 2
  push_cast
  ring

/-- First component of Equation `\eqref{eq:lemma2}` (lines 629–640 of `arXiv:2505.03098v1`):
`∑_{n=1}^N n^L \cos(nω + φ) = \mathsf{Re}((-j)^L \partial_ω^L f(ω))`. -/
theorem sum_pow_mul_cos_eq_re_iteratedDeriv (N L : ℕ) (φ ω : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.cos ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigSum N φ) ω).re := by
  rw [neg_I_pow_mul_iteratedDeriv_expTrigSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Second component of Equation `\eqref{eq:lemma2}` (lines 629–640 of `arXiv:2505.03098v1`):
`∑_{n=1}^N n^L \sin(nω + φ) = \mathsf{Im}((-j)^L \partial_ω^L f(ω))`. -/
theorem sum_pow_mul_sin_eq_im_iteratedDeriv (N L : ℕ) (φ ω : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.sin ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigSum N φ) ω).im := by
  rw [neg_I_pow_mul_iteratedDeriv_expTrigSum, Complex.im_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- Closed-form cosine identity of `\eqref{eq:lemma2}` in Proof Box 4 using the geometric series
ratio `expTrigClosedForm N φ` away from `e^{j ω} = 1`. -/
theorem sum_pow_mul_cos_eq_re_iteratedDeriv_closedForm (N L : ℕ) (φ ω : ℝ)
    (hω : Complex.exp (Complex.I * (ω : ℂ)) ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.cos ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigClosedForm N φ) ω).re := by
  rw [← iteratedDeriv_expTrigSum_eq_expTrigClosedForm N L φ ω hω]
  exact sum_pow_mul_cos_eq_re_iteratedDeriv N L φ ω

/-- Closed-form sine identity of `\eqref{eq:lemma2}` in Proof Box 4 using the geometric series
ratio `expTrigClosedForm N φ` away from `e^{j ω} = 1`. -/
theorem sum_pow_mul_sin_eq_im_iteratedDeriv_closedForm (N L : ℕ) (φ ω : ℝ)
    (hω : Complex.exp (Complex.I * (ω : ℂ)) ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.sin ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigClosedForm N φ) ω).im := by
  rw [← iteratedDeriv_expTrigSum_eq_expTrigClosedForm N L φ ω hω]
  exact sum_pow_mul_sin_eq_im_iteratedDeriv N L φ ω

/-- Closed-form cosine identity of `\eqref{eq:lemma2}` under `Real.cos ω ≠ 1`. -/
theorem sum_pow_mul_cos_eq_re_iteratedDeriv_closedForm_of_cos_ne_one (N L : ℕ) (φ ω : ℝ)
    (hω : Real.cos ω ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.cos ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigClosedForm N φ) ω).re :=
  sum_pow_mul_cos_eq_re_iteratedDeriv_closedForm N L φ ω (exp_I_mul_ne_one_of_cos_ne_one hω)

/-- Closed-form sine identity of `\eqref{eq:lemma2}` under `Real.cos ω ≠ 1`. -/
theorem sum_pow_mul_sin_eq_im_iteratedDeriv_closedForm_of_cos_ne_one (N L : ℕ) (φ ω : ℝ)
    (hω : Real.cos ω ≠ 1) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ L * Real.sin ((n : ℝ) * ω + φ) =
      ((-Complex.I) ^ L * iteratedDeriv L (expTrigClosedForm N φ) ω).im :=
  sum_pow_mul_sin_eq_im_iteratedDeriv_closedForm N L φ ω (exp_I_mul_ne_one_of_cos_ne_one hω)

/-! ## Section 2: Asymptotic Bounds for Oscillatory Trigonometric Sums (`L = 0, 1, 2`) -/

/-- If `|f N| ≤ C * N^k` for all `N`, then `f = O(N^k)` and `f = o(N^{k+1})` as `N → ∞`. -/
theorem isBigO_and_isLittleO_of_le_pow {f : ℕ → ℝ} (k : ℕ) (C : ℝ)
    (hf : ∀ N : ℕ, |f N| ≤ C * (N : ℝ) ^ k) :
    f =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ k) ∧
      f =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ (k + 1)) := by
  have hpow : ∀ N : ℕ, ‖(N : ℝ) ^ k‖ = (N : ℝ) ^ k := fun N ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N) k)]
  have hpow1 : ∀ N : ℕ, ‖(N : ℝ) ^ (k + 1)‖ = (N : ℝ) ^ (k + 1) := fun N ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N) (k + 1))]
  refine ⟨Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun N ↦ ?_),
    Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_⟩
  · rw [Real.norm_eq_abs, hpow]
    exact hf N
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (C / ε)
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    rw [Real.norm_eq_abs, hpow1]
    have hCN : C ≤ ε * (N : ℝ) := by
      have h1 : C / ε ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
      rwa [div_le_iff₀ hε, mul_comm] at h1
    calc |f N| ≤ C * (N : ℝ) ^ k := hf N
      _ ≤ (ε * (N : ℝ)) * (N : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hCN (pow_nonneg (Nat.cast_nonneg N) k)
      _ = ε * (N : ℝ) ^ (k + 1) := by rw [pow_succ', mul_assoc]

private lemma two_sin_half_mul_cos (x θ : ℝ) :
    2 * Real.sin (θ / 2) * Real.cos x = Real.sin (x + θ / 2) - Real.sin (x - θ / 2) := by
  have h1 := Real.sin_add x (θ / 2)
  have h2 := Real.sin_sub x (θ / 2)
  linarith

private lemma two_sin_half_mul_sin (x θ : ℝ) :
    2 * Real.sin (θ / 2) * Real.sin x = Real.cos (x - θ / 2) - Real.cos (x + θ / 2) := by
  have h1 := Real.cos_add x (θ / 2)
  have h2 := Real.cos_sub x (θ / 2)
  linarith

private lemma two_sin_half_mul_cos_succ (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * Real.cos (((N : ℝ) + 1) * θ + ψ) =
      Real.sin (((N : ℝ) + 1 + 1) * θ + ψ - θ / 2) -
        Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) := by
  have hstep := two_sin_half_mul_cos (((N : ℝ) + 1) * θ + ψ) θ
  have harg1 : ((N : ℝ) + 1) * θ + ψ + θ / 2 = ((N : ℝ) + 1 + 1) * θ + ψ - θ / 2 := by ring
  rw [harg1] at hstep
  exact hstep

private lemma two_sin_half_mul_sin_succ (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * Real.sin (((N : ℝ) + 1) * θ + ψ) =
      Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) -
        Real.cos (((N : ℝ) + 1 + 1) * θ + ψ - θ / 2) := by
  have hstep := two_sin_half_mul_sin (((N : ℝ) + 1) * θ + ψ) θ
  have harg1 : ((N : ℝ) + 1) * θ + ψ + θ / 2 = ((N : ℝ) + 1 + 1) * θ + ψ - θ / 2 := by ring
  rw [harg1] at hstep
  exact hstep

private lemma two_sin_half_mul_sum_cos (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ) =
      Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) - Real.sin (θ + ψ - θ / 2) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linarith [two_sin_half_mul_cos_succ N θ ψ]

private lemma two_sin_half_mul_sum_sin (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ) =
      Real.cos (θ + ψ - θ / 2) - Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linarith [two_sin_half_mul_sin_succ N θ ψ]

/-- Uniform `L = 0` bound on `∑_{n=1}^N \cos(nθ + ψ)` when `\sin(θ/2) ≠ 0`. -/
theorem abs_sum_cos_le (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ)| ≤ 1 / |Real.sin (θ / 2)| := by
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [le_div_iff₀ (abs_pos.mpr hθ), ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ)| * |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]
        ring
    _ = |Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) - Real.sin (θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_cos]
    _ ≤ |Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2)| + |Real.sin (θ + ψ - θ / 2)| :=
        abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 * 1 := by ring

/-- Uniform `L = 0` bound on `∑_{n=1}^N \sin(nθ + ψ)` when `\sin(θ/2) ≠ 0`. -/
theorem abs_sum_sin_le (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ)| ≤ 1 / |Real.sin (θ / 2)| := by
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [le_div_iff₀ (abs_pos.mpr hθ), ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ)| * |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]
        ring
    _ = |Real.cos (θ + ψ - θ / 2) - Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_sin]
    _ ≤ |Real.cos (θ + ψ - θ / 2)| + |Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2)| :=
        abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    _ = 2 * 1 := by ring

/-- `∑_{n=1}^N \cos(nθ + ψ) = O(1)` and `o(N)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_cos_isBigO_one_and_isLittleO_id (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ)) := by
  simpa using isBigO_and_isLittleO_of_le_pow 0 (1 / |Real.sin (θ / 2)|)
    fun N ↦ by simpa using abs_sum_cos_le N θ ψ hθ

/-- `∑_{n=1}^N \sin(nθ + ψ) = O(1)` and `o(N)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_sin_isBigO_one_and_isLittleO_id (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ)) := by
  simpa using isBigO_and_isLittleO_of_le_pow 0 (1 / |Real.sin (θ / 2)|)
    fun N ↦ by simpa using abs_sum_sin_le N θ ψ hθ

private lemma two_sin_half_mul_sum_mul_cos (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ) =
      (N : ℝ) * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) -
        ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ - θ / 2) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linear_combination ((N : ℝ) + 1) * two_sin_half_mul_cos_succ N θ ψ

private lemma two_sin_half_mul_sum_mul_sin (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ) =
      -(N : ℝ) * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) +
        ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ - θ / 2) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linear_combination ((N : ℝ) + 1) * two_sin_half_mul_sin_succ N θ ψ

/-- Explicit `L = 1` bound on `∑_{n=1}^N n \sin(nθ + ψ)` with leading coefficient
`(2 |\sin(θ/2)|)^{-1}` and `O(1)` remainder. -/
theorem abs_sum_mul_sin_le_half (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)| ≤
      (N : ℝ) / (2 * |Real.sin (θ / 2)|) + 1 / (2 * |Real.sin (θ / 2)| ^ 2) := by
  have hs : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have h2s : 0 < 2 * |Real.sin (θ / 2)| := mul_pos two_pos hs
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [← le_iff_le_of_cmp_eq_cmp (cmp_mul_pos_left h2s _ _)]
  calc 2 * |Real.sin (θ / 2)| *
        |∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)|
      = |2 * Real.sin (θ / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]
    _ = |-(N : ℝ) * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) +
          ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_mul_sin]
    _ ≤ |-(N : ℝ) * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2)| +
          |∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ - θ / 2)| := abs_add_le _ _
    _ ≤ (N : ℝ) * 1 + 1 / |Real.sin (θ / 2)| := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg N)
        · simpa [sub_eq_add_neg, add_assoc] using abs_sum_cos_le N θ (ψ - θ / 2) hθ
    _ = 2 * |Real.sin (θ / 2)| *
          ((N : ℝ) / (2 * |Real.sin (θ / 2)|) + 1 / (2 * |Real.sin (θ / 2)| ^ 2)) := by
        field_simp [hs.ne']

/-- Linear `L = 1` bound `|∑_{n=1}^N n \cos(nθ + ψ)| ≤ (1 / |\sin(θ/2)|) N` for `\sin(θ/2) ≠ 0`. -/
theorem abs_sum_mul_cos_le_linear (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ)| ≤
      (1 / |Real.sin (θ / 2)|) * (N : ℝ) := by
  have hs : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ)| * |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]
        ring
    _ = |(N : ℝ) * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) -
          ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_mul_cos]
    _ ≤ |(N : ℝ) * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2)| +
          |∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * θ + ψ - θ / 2)| := abs_sub _ _
    _ ≤ (N : ℝ) + (N : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
          simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Nat.cast_nonneg N)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ n ∈ Finset.Icc 1 N, |Real.sin ((n : ℝ) * θ + ψ - θ / 2)|
              ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ Real.abs_sin_le_one _
            _ = (N : ℝ) := by simp
    _ = 2 * (1 * (N : ℝ)) := by ring

/-- Linear `L = 1` bound `|∑_{n=1}^N n \sin(nθ + ψ)| ≤ (1 / |\sin(θ/2)|) N` for `\sin(θ/2) ≠ 0`. -/
theorem abs_sum_mul_sin_le_linear (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)| ≤
      (1 / |Real.sin (θ / 2)|) * (N : ℝ) := by
  have hs : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)| * |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]
        ring
    _ = |-(N : ℝ) * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) +
          ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_mul_sin]
    _ ≤ |-(N : ℝ) * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2)| +
          |∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * θ + ψ - θ / 2)| := abs_add_le _ _
    _ ≤ (N : ℝ) + (N : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
          simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg N)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ n ∈ Finset.Icc 1 N, |Real.cos ((n : ℝ) * θ + ψ - θ / 2)|
              ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ Real.abs_cos_le_one _
            _ = (N : ℝ) := by simp
    _ = 2 * (1 * (N : ℝ)) := by ring

/-- `∑_{n=1}^N n \cos(nθ + ψ) = O(N)` and `o(N^2)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_mul_cos_isBigO_id_and_isLittleO_sq (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ)) ∧
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  simpa using isBigO_and_isLittleO_of_le_pow 1 (1 / |Real.sin (θ / 2)|)
    fun N ↦ by simpa using abs_sum_mul_cos_le_linear N θ ψ hθ

/-- `∑_{n=1}^N n \sin(nθ + ψ) = O(N)` and `o(N^2)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_mul_sin_isBigO_id_and_isLittleO_sq (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ)) ∧
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.sin ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  simpa using isBigO_and_isLittleO_of_le_pow 1 (1 / |Real.sin (θ / 2)|)
    fun N ↦ by simpa using abs_sum_mul_sin_le_linear N θ ψ hθ

private lemma two_sin_half_mul_sum_sq_mul_cos (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ) =
      (N : ℝ) ^ 2 * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) -
        ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.sin ((n : ℝ) * θ + ψ - θ / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linear_combination ((N : ℝ) + 1) ^ 2 * two_sin_half_mul_cos_succ N θ ψ

private lemma two_sin_half_mul_sum_sq_mul_sin (N : ℕ) (θ ψ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ) =
      -(N : ℝ) ^ 2 * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) +
        ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.cos ((n : ℝ) * θ + ψ - θ / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), mul_add, ih]
    push_cast
    linear_combination ((N : ℝ) + 1) ^ 2 * two_sin_half_mul_sin_succ N θ ψ

private lemma abs_sum_two_mul_sub_one_le (N : ℕ) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    |∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * g n| ≤ 2 * (N : ℝ) ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 N, |(2 * (n : ℝ) - 1) * g n|
      ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        rw [abs_mul, abs_of_nonneg (by linarith)]
        calc (2 * (n : ℝ) - 1) * |g n|
            ≤ (2 * (n : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left (hg n) (by linarith)
          _ ≤ 2 * (N : ℝ) := by linarith
    _ = 2 * (N : ℝ) ^ 2 := by simp; ring

/-- Quadratic `L = 2` bound `|∑_{n=1}^N n^2 \cos(nθ + ψ)| ≤ (2 / |\sin(θ/2)|) N^2` for
`\sin(θ/2) ≠ 0`. -/
theorem abs_sum_sq_mul_cos_le_sq (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ)| ≤
      (2 / |Real.sin (θ / 2)|) * (N : ℝ) ^ 2 := by
  have hs : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ)| *
        |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]; ring
    _ = |(N : ℝ) ^ 2 * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2) -
          ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.sin ((n : ℝ) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_sq_mul_cos]
    _ ≤ |(N : ℝ) ^ 2 * Real.sin (((N : ℝ) + 1) * θ + ψ - θ / 2)| +
          |∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.sin ((n : ℝ) * θ + ψ - θ / 2)| :=
        abs_sub _ _
    _ ≤ (N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 := by
        refine add_le_add ?_ (abs_sum_two_mul_sub_one_le N _ fun _ ↦ Real.abs_sin_le_one _)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg (N : ℝ))
    _ ≤ 2 * (2 * (N : ℝ) ^ 2) := by
        have : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
        linarith

/-- Quadratic `L = 2` bound `|∑_{n=1}^N n^2 \sin(nθ + ψ)| ≤ (2 / |\sin(θ/2)|) N^2` for
`\sin(θ/2) ≠ 0`. -/
theorem abs_sum_sq_mul_sin_le_sq (N : ℕ) (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ)| ≤
      (2 / |Real.sin (θ / 2)|) * (N : ℝ) ^ 2 := by
  have hs : 0 < |Real.sin (θ / 2)| := abs_pos.mpr hθ
  have h2_abs : |(2 : ℝ)| = 2 := by norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, ← mul_le_mul_iff_right₀ two_pos]
  calc 2 * (|∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ)| *
        |Real.sin (θ / 2)|)
      = |2 * Real.sin (θ / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ)| := by
        rw [abs_mul (2 * Real.sin (θ / 2)), abs_mul 2, h2_abs]; ring
    _ = |-(N : ℝ) ^ 2 * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2) +
          ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.cos ((n : ℝ) * θ + ψ - θ / 2)| := by
        rw [two_sin_half_mul_sum_sq_mul_sin]
    _ ≤ |-(N : ℝ) ^ 2 * Real.cos (((N : ℝ) + 1) * θ + ψ - θ / 2)| +
          |∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) - 1) * Real.cos ((n : ℝ) * θ + ψ - θ / 2)| :=
        abs_add_le _ _
    _ ≤ (N : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 := by
        refine add_le_add ?_ (abs_sum_two_mul_sub_one_le N _ fun _ ↦ Real.abs_cos_le_one _)
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (N : ℝ))]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg (N : ℝ))
    _ ≤ 2 * (2 * (N : ℝ) ^ 2) := by
        have : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
        linarith

/-- `∑_{n=1}^N n^2 \cos(nθ + ψ) = O(N^2)` and `o(N^3)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_sq_mul_cos_isBigO_sq_and_isLittleO_cube (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 2) ∧
      (fun N : ℕ ↦
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  exact isBigO_and_isLittleO_of_le_pow 2 (2 / |Real.sin (θ / 2)|)
    fun N ↦ abs_sum_sq_mul_cos_le_sq N θ ψ hθ

/-- `∑_{n=1}^N n^2 \sin(nθ + ψ) = O(N^2)` and `o(N^3)` for `\sin(θ/2) ≠ 0`. -/
theorem sum_sq_mul_sin_isBigO_sq_and_isLittleO_cube (θ ψ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ)) =O[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 2) ∧
      (fun N : ℕ ↦
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ + ψ)) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  exact isBigO_and_isLittleO_of_le_pow 2 (2 / |Real.sin (θ / 2)|)
    fun N ↦ abs_sum_sq_mul_sin_le_sq N θ ψ hθ

end Papers.arxiv_2505_03098

end
