module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Short-time blowup
   statistics of a Brownian particle in repulsive potentials", arXiv:2509.01252 (v1),
   https://arxiv.org/abs/2509.01252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2509_01252.Constants

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# WKB Theory for the Laplace-Transformed Backward Fokker–Planck Equation

This module formalizes the WKB analysis of the Laplace-transformed backward Fokker–Planck
equation $\Pi''(x) + x^n \Pi'(x) = s \Pi(x)$ governing the blowup-time generating function
$\Pi(s, x, n)$ of an overdamped Brownian particle in a repulsive potential $U(x, n) =
-x^{n+1}/(n+1)$.

## Main declarations

- `laplaceGenerating`: Laplace transform $\Pi(s) = \int_0^\infty e^{-s T} P(T)\,dT$.
- `IsGeneratingODE` / `HasGeneratingBC`: backward Fokker–Planck Laplace ODE and spatial
  boundary conditions at $\pm\infty$.
- `isGeneratingODE_neg_of_odd` / `deriv_zero_of_even`: reflection invariance $x \mapsto -x$ for
  odd $n$ and the resulting Neumann condition $\Pi'(0) = 0$.
- `wkbHamiltonian` / `wkbDerivZero` / `hamiltonJacobi_wkbDerivZero`: leading-order WKB
  Hamilton–Jacobi equation $(S_0')^2 - x^n S_0' = s$ and its physical branch $S_0'(s, x)$.
- `hasDerivAt_wkbDerivZero` / `wkbDerivOne` / `wkbDerivOne_eq_transport`: subleading WKB
  transport equation $S_1'(x) = p'(x)/(2p(x) - x^n)$ and its explicit rational-radical form.
- `isGeneratingODE_exp_neg_iff`: exact Riccati/transport equivalence for the WKB ansatz
  $\Pi(x) = \exp(-S_0(x) - S_1(x))$.
- `wkbActionOne` / `hasDerivAt_wkbActionOne` / `wkbActionOne_zero` / `tendsto_wkbActionOne_atTop`:
  closed-form subleading WKB action $S_1(s, x)$ and its boundary limits.
- `wkbActionZero` / `hasDerivAt_wkbActionZero` / `tendsto_wkbActionZero_atTop` /
  `wkbActionZero_zero` / `wkbActionZero_eq_hypergeometric`: improper-integral representation of
  the leading WKB action $S_0(s, x)$, its evaluation $S_0(s, 0) = A_n s^{(n+1)/(2n)}$, and its
  Gaussian hypergeometric representation on $|x| < (4s)^{1/(2n)}$.
- `wkbAction` / `wkbApprox` / `tendsto_wkbApprox_atTop`: combined WKB action $S = S_0 + S_1$ and
  approximate generating function $\Pi_{\mathrm{WKB}}(s, x) = \exp(-S(s, x))$.

## Source correspondence

- `M2025_resub.tex` (`arXiv:2509.01252v1`), Section 2 and Section 3.1–3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01252

open Filter MeasureTheory Real
open scoped Topology

/-! ### Laplace-Transformed Backward Fokker–Planck ODE and Boundary Conditions -/

/-- Laplace transform $\Pi(s) = \int_0^\infty e^{-s T} P(T)\,dT$ of a blowup-time density $P$. -/
noncomputable def laplaceGenerating (P : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), Real.exp (-s * T) * P T

/-- Unapplied defining equation for `laplaceGenerating`. -/
theorem laplaceGenerating_def (P : ℝ → ℝ) :
    laplaceGenerating P = fun s ↦ ∫ T in Set.Ioi (0 : ℝ), Real.exp (-s * T) * P T := by
  rfl

/-- Evaluation formula for `laplaceGenerating`. -/
@[simp]
theorem laplaceGenerating_apply (P : ℝ → ℝ) (s : ℝ) :
    laplaceGenerating P s = ∫ T in Set.Ioi (0 : ℝ), Real.exp (-s * T) * P T := by
  rfl

/-- Backward Fokker–Planck Laplace ODE $\Pi''(x) + x^n \Pi'(x) = s \Pi(x)$. -/
def IsGeneratingODE (n : ℕ) (s : ℝ) (PiFn : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, deriv (deriv PiFn) x + x ^ n * deriv PiFn x = s * PiFn x

/-- Defining equivalence for `IsGeneratingODE`. -/
@[simp]
theorem isGeneratingODE_iff (n : ℕ) (s : ℝ) (PiFn : ℝ → ℝ) :
    IsGeneratingODE n s PiFn ↔
      ∀ x : ℝ, deriv (deriv PiFn) x + x ^ n * deriv PiFn x = s * PiFn x := by
  rfl

/-- Spatial boundary conditions $\Pi(x) \to 1$ as $x \to +\infty$ and $\Pi'(x) \to 0$ as
$x \to -\infty$ for the first-passage generating function. -/
def HasGeneratingBC (PiFn : ℝ → ℝ) : Prop :=
  Tendsto PiFn atTop (𝓝 1) ∧ Tendsto (deriv PiFn) atBot (𝓝 0)

/-- Defining equivalence for `HasGeneratingBC`. -/
@[simp]
theorem hasGeneratingBC_iff (PiFn : ℝ → ℝ) :
    HasGeneratingBC PiFn ↔ Tendsto PiFn atTop (𝓝 1) ∧ Tendsto (deriv PiFn) atBot (𝓝 0) := by
  rfl

/-- When $n$ is odd, reflection $x \mapsto -x$ preserves solutions of `IsGeneratingODE n s`. -/
theorem isGeneratingODE_neg_of_odd {n : ℕ} (hn : Odd n) {s : ℝ} {PiFn : ℝ → ℝ}
    (hPi : ContDiff ℝ 2 PiFn) (hode : IsGeneratingODE n s PiFn) :
    IsGeneratingODE n s (fun x ↦ PiFn (-x)) := by
  have hdiff1 : Differentiable ℝ PiFn := hPi.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv PiFn) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hPi).2.2.differentiable (by norm_num)
  have hderiv1 : deriv (fun y ↦ PiFn (-y)) = fun y ↦ -deriv PiFn (-y) := by
    ext y
    have hc : HasDerivAt (fun z ↦ PiFn (-z)) (deriv PiFn (-y) * (-1)) y :=
      (hdiff1.differentiableAt.hasDerivAt).comp y (hasDerivAt_neg y)
    simpa [mul_comm] using hc.deriv
  intro x
  have hderiv2 : deriv (deriv (fun y ↦ PiFn (-y))) x = deriv (deriv PiFn) (-x) := by
    rw [hderiv1]
    have hc : HasDerivAt (fun z ↦ -deriv PiFn (-z)) (-(deriv (deriv PiFn) (-x) * (-1))) x :=
      ((hdiff2.differentiableAt.hasDerivAt).comp x (hasDerivAt_neg x)).neg
    simpa using hc.deriv
  rw [hderiv2, hderiv1]
  have h := hode (-x)
  rw [hn.neg_pow] at h
  dsimp only
  linarith

/-- Any even function differentiable at the origin has vanishing derivative at $x = 0$. -/
theorem deriv_zero_of_even {PiFn : ℝ → ℝ} (heven : ∀ x : ℝ, PiFn (-x) = PiFn x)
    (hdiff : DifferentiableAt ℝ PiFn 0) : deriv PiFn 0 = 0 := by
  have hdiff0 : DifferentiableAt ℝ PiFn (-0) := by simpa using hdiff
  have hc : HasDerivAt (fun x ↦ PiFn (-x)) (deriv PiFn (-0) * (-1)) 0 :=
    hdiff0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hfun : (fun x ↦ PiFn (-x)) = PiFn := funext heven
  rw [hfun] at hc
  have hd : deriv PiFn 0 = deriv PiFn (-0) * (-1) := hc.deriv
  simp only [neg_zero, mul_neg, mul_one] at hd
  linarith

/-! ### WKB Ansatz, Exact Equation, and Leading / Subleading ODEs -/

/-- Time-independent WKB Hamiltonian $H(x, p) = p^2 - x^n p$. -/
def wkbHamiltonian (n : ℕ) (x p : ℝ) : ℝ :=
  p ^ 2 - x ^ n * p

/-- Unapplied defining equation for `wkbHamiltonian`. -/
theorem wkbHamiltonian_def (n : ℕ) :
    wkbHamiltonian n = fun x p ↦ p ^ 2 - x ^ n * p := by
  rfl

/-- Evaluation formula for `wkbHamiltonian`. -/
@[simp]
theorem wkbHamiltonian_apply (n : ℕ) (x p : ℝ) :
    wkbHamiltonian n x p = p ^ 2 - x ^ n * p := by
  rfl

/-- Physical branch $S_0'(s, x) = \frac{1}{2}(x^n - \sqrt{x^{2n} + 4s})$ of the leading-order
Hamilton–Jacobi equation. -/
noncomputable def wkbDerivZero (n : ℕ) (s x : ℝ) : ℝ :=
  (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) / 2

/-- Unapplied defining equation for `wkbDerivZero`. -/
theorem wkbDerivZero_def (n : ℕ) (s : ℝ) :
    wkbDerivZero n s = fun x ↦ (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) / 2 := by
  rfl

/-- Evaluation formula for `wkbDerivZero`. -/
@[simp]
theorem wkbDerivZero_apply (n : ℕ) (s x : ℝ) :
    wkbDerivZero n s x = (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) / 2 := by
  rfl

/-- `wkbDerivZero n s x` solves the stationary Hamilton–Jacobi equation $H(x, S_0'(x)) = s$. -/
theorem hamiltonJacobi_wkbDerivZero (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    wkbHamiltonian n x (wkbDerivZero n s x) = s := by
  have hnonneg : 0 ≤ x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  have hsq : Real.sqrt (x ^ (2 * n) + 4 * s) ^ 2 = x ^ (2 * n) + 4 * s := Real.sq_sqrt hnonneg
  have hpow : (x ^ n) ^ 2 = x ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  simp only [wkbHamiltonian, wkbDerivZero]
  linear_combination (1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * hpow

/-- Spatial derivative of $S_0'(s, x)$ for $n \ge 2$ and $s > 0$. -/
theorem hasDerivAt_wkbDerivZero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (wkbDerivZero n s)
      ((n : ℝ) * x ^ (n - 1) * (Real.sqrt (x ^ (2 * n) + 4 * s) - x ^ n) /
        (2 * Real.sqrt (x ^ (2 * n) + 4 * s))) x := by
  have hrad_pos : 0 < x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  have hsqrt_pos : 0 < Real.sqrt (x ^ (2 * n) + 4 * s) := Real.sqrt_pos.mpr hrad_pos
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * n) + 4 * s)
      (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1)) x :=
    (hasDerivAt_pow (2 * n) x).add_const (4 * s)
  have hd3 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ (2 * n) + 4 * s))
      (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) / (2 * Real.sqrt (x ^ (2 * n) + 4 * s))) x :=
    hd2.sqrt hrad_pos.ne'
  have hsub : HasDerivAt (wkbDerivZero n s)
      (((n : ℝ) * x ^ (n - 1) -
        ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) / (2 * Real.sqrt (x ^ (2 * n) + 4 * s))) / 2) x :=
    (hd1.sub hd3).div_const (2 : ℝ)
  have hpow_split : x ^ (2 * n - 1) = x ^ (n - 1) * x ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hsqrt_ne : Real.sqrt (x ^ (2 * n) + 4 * s) ≠ 0 := hsqrt_pos.ne'
  convert hsub using 1
  rw [hpow_split, hcast]
  field_simp [hsqrt_ne]

/-- Explicit subleading WKB derivative
$S_1'(s, x) = \frac{n x^{n-1} (x^n - \sqrt{x^{2n} + 4s})}{2 (x^{2n} + 4s)}$. -/
noncomputable def wkbDerivOne (n : ℕ) (s x : ℝ) : ℝ :=
  (n : ℝ) * x ^ (n - 1) * (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) /
    (2 * (x ^ (2 * n) + 4 * s))

/-- Unapplied defining equation for `wkbDerivOne`. -/
theorem wkbDerivOne_def (n : ℕ) (s : ℝ) :
    wkbDerivOne n s = fun x ↦
      (n : ℝ) * x ^ (n - 1) * (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) /
        (2 * (x ^ (2 * n) + 4 * s)) := by
  rfl

/-- Evaluation formula for `wkbDerivOne`. -/
@[simp]
theorem wkbDerivOne_apply (n : ℕ) (s x : ℝ) :
    wkbDerivOne n s x =
      (n : ℝ) * x ^ (n - 1) * (x ^ n - Real.sqrt (x ^ (2 * n) + 4 * s)) /
        (2 * (x ^ (2 * n) + 4 * s)) := by
  rfl

/-- `wkbDerivOne n s x` satisfies the subleading WKB transport equation
$S_1'(x) = p'(x) / (2 p(x) - x^n)$ where $p(x) = S_0'(s, x)$. -/
theorem wkbDerivOne_eq_transport {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    wkbDerivOne n s x =
      deriv (wkbDerivZero n s) x / (2 * wkbDerivZero n s x - x ^ n) := by
  have hrad_pos : 0 < x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  have hsqrt_pos : 0 < Real.sqrt (x ^ (2 * n) + 4 * s) := Real.sqrt_pos.mpr hrad_pos
  have hsq : Real.sqrt (x ^ (2 * n) + 4 * s) ^ 2 = x ^ (2 * n) + 4 * s :=
    Real.sq_sqrt hrad_pos.le
  rw [(hasDerivAt_wkbDerivZero hn hs x).deriv]
  have hden : 2 * wkbDerivZero n s x - x ^ n = -Real.sqrt (x ^ (2 * n) + 4 * s) := by
    simp only [wkbDerivZero]
    ring
  have hden_sq : 2 * (x ^ (2 * n) + 4 * s) = 2 * Real.sqrt (x ^ (2 * n) + 4 * s) ^ 2 := by
    rw [hsq]
  rw [hden]
  simp only [wkbDerivOne]
  rw [hden_sq]
  have hsqrt_ne : Real.sqrt (x ^ (2 * n) + 4 * s) ≠ 0 := hsqrt_pos.ne'
  field_simp [hsqrt_ne]
  ring

/-- The WKB ansatz $\Pi(x) = \exp(-S_0(x) - S_1(x))$ solves $\Pi'' + x^n \Pi' = s \Pi$ if and
only if $S = S_0 + S_1$ satisfies $(S')^2 - S'' - x^n S' = s$. -/
theorem isGeneratingODE_exp_neg_iff (n : ℕ) (s : ℝ) {S₀ S₁ : ℝ → ℝ}
    (hS₀ : ContDiff ℝ 2 S₀) (hS₁ : ContDiff ℝ 2 S₁) :
    IsGeneratingODE n s (fun x ↦ Real.exp (-S₀ x - S₁ x)) ↔
      ∀ x : ℝ, (deriv S₀ x + deriv S₁ x) ^ 2 -
        (deriv (deriv S₀) x + deriv (deriv S₁) x) -
        x ^ n * (deriv S₀ x + deriv S₁ x) = s := by
  have hd0_1 : Differentiable ℝ S₀ := hS₀.differentiable (by norm_num)
  have hd1_1 : Differentiable ℝ S₁ := hS₁.differentiable (by norm_num)
  have hd0_2 : Differentiable ℝ (deriv S₀) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hS₀).2.2.differentiable (by norm_num)
  have hd1_2 : Differentiable ℝ (deriv S₁) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hS₁).2.2.differentiable (by norm_num)
  have hfn : (fun x ↦ Real.exp (-S₀ x - S₁ x)) =
      fun x ↦ Real.exp (-(S₀ x + S₁ x)) := by
    ext x
    ring_nf
  have h1 : deriv (fun x ↦ Real.exp (-S₀ x - S₁ x)) =
      fun x ↦ -(deriv S₀ x + deriv S₁ x) * Real.exp (-S₀ x - S₁ x) := by
    rw [hfn]
    ext x
    have hc : HasDerivAt (fun y ↦ Real.exp (-(S₀ y + S₁ y)))
        (Real.exp (-(S₀ x + S₁ x)) * (-(deriv S₀ x + deriv S₁ x))) x :=
      (Real.hasDerivAt_exp _).comp x
        (((hd0_1.differentiableAt.hasDerivAt).add (hd1_1.differentiableAt.hasDerivAt)).neg)
    rw [hc.deriv]
    ring_nf
  have h2 : ∀ x : ℝ, deriv (deriv (fun y ↦ Real.exp (-S₀ y - S₁ y))) x =
      ((deriv S₀ x + deriv S₁ x) ^ 2 - (deriv (deriv S₀) x + deriv (deriv S₁) x)) *
        Real.exp (-S₀ x - S₁ x) := by
    intro x
    rw [h1]
    have ha : HasDerivAt (fun y ↦ -(deriv S₀ y + deriv S₁ y))
        (-(deriv (deriv S₀) x + deriv (deriv S₁) x)) x :=
      ((hd0_2.differentiableAt.hasDerivAt).add (hd1_2.differentiableAt.hasDerivAt)).neg
    have hb : HasDerivAt (fun y ↦ Real.exp (-S₀ y - S₁ y))
        (-(deriv S₀ x + deriv S₁ x) * Real.exp (-S₀ x - S₁ x)) x := by
      rw [hfn]
      have hc : HasDerivAt (fun y ↦ Real.exp (-(S₀ y + S₁ y)))
          (Real.exp (-(S₀ x + S₁ x)) * (-(deriv S₀ x + deriv S₁ x))) x :=
        (Real.hasDerivAt_exp _).comp x
          (((hd0_1.differentiableAt.hasDerivAt).add (hd1_1.differentiableAt.hasDerivAt)).neg)
      convert hc using 1
      ring_nf
    have hmul : HasDerivAt
        (fun y ↦ -(deriv S₀ y + deriv S₁ y) * Real.exp (-S₀ y - S₁ y))
        (-(deriv (deriv S₀) x + deriv (deriv S₁) x) * Real.exp (-S₀ x - S₁ x) +
          -(deriv S₀ x + deriv S₁ x) *
            (-(deriv S₀ x + deriv S₁ x) * Real.exp (-S₀ x - S₁ x))) x :=
      ha.mul hb
    rw [hmul.deriv]
    ring
  simp only [IsGeneratingODE]
  refine forall_congr' fun x ↦ ?_
  rw [h2 x, h1]
  have hexp_ne : Real.exp (-S₀ x - S₁ x) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    apply mul_right_cancel₀ hexp_ne
    linarith
  · intro h
    calc
      ((deriv S₀ x + deriv S₁ x) ^ 2 - (deriv (deriv S₀) x + deriv (deriv S₁) x)) *
          Real.exp (-S₀ x - S₁ x) +
        x ^ n * (-(deriv S₀ x + deriv S₁ x) * Real.exp (-S₀ x - S₁ x))
        = ((deriv S₀ x + deriv S₁ x) ^ 2 - (deriv (deriv S₀) x + deriv (deriv S₁) x) -
            x ^ n * (deriv S₀ x + deriv S₁ x)) * Real.exp (-S₀ x - S₁ x) := by ring
      _ = s * Real.exp (-S₀ x - S₁ x) := by rw [h]

/-- At the origin $x = 0$, $S_0'(s, 0) = -\sqrt{s} \ne 0$, signaling WKB breakdown for odd $n$. -/
theorem wkbDerivZero_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    wkbDerivZero n s 0 = -Real.sqrt s := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [wkbDerivZero, zero_pow hn0, zero_pow h2n0, zero_add]
  rw [Real.sqrt_mul' (4 : ℝ) hs, h4]
  ring

/-- At the origin $x = 0$, the subleading WKB derivative vanishes: $S_1'(s, 0) = 0$. -/
theorem wkbDerivOne_zero {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    wkbDerivOne n s 0 = 0 := by
  have hnm1 : n - 1 ≠ 0 := by omega
  simp [wkbDerivOne, zero_pow hnm1]

/-! ### Subleading WKB Action $S_1(s, x)$ and Spatial Asymptotics -/

/-- Positivity of the logarithm argument $x^{2n} + 4s - x^n \sqrt{x^{2n} + 4s}$ for all $s > 0$
and $x \in \mathbb{R}$. -/
theorem wkbLogArg_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s) := by
  have hrad_pos : 0 < x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  have hsqrt_pos : 0 < Real.sqrt (x ^ (2 * n) + 4 * s) := Real.sqrt_pos.mpr hrad_pos
  have hsq : Real.sqrt (x ^ (2 * n) + 4 * s) ^ 2 = x ^ (2 * n) + 4 * s :=
    Real.sq_sqrt hrad_pos.le
  have hlt : x ^ n < Real.sqrt (x ^ (2 * n) + 4 * s) := by
    by_cases hx : x ^ n ≤ 0
    · linarith
    · push Not at hx
      have hpow : (x ^ n) ^ 2 < Real.sqrt (x ^ (2 * n) + 4 * s) ^ 2 := by
        rw [hsq, ← pow_mul, mul_comm n 2]
        linarith
      nlinarith
  have hfac : x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s) =
      Real.sqrt (x ^ (2 * n) + 4 * s) * (Real.sqrt (x ^ (2 * n) + 4 * s) - x ^ n) := by
    linear_combination -hsq
  rw [hfac]
  exact mul_pos hsqrt_pos (sub_pos.mpr hlt)

/-- Subleading WKB action
$S_1(s, x) = \frac{1}{2} \ln(x^{2n} + 4s - x^n \sqrt{x^{2n} + 4s}) - \ln\sqrt{2s}$. -/
noncomputable def wkbActionOne (n : ℕ) (s x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s)) -
    Real.log (Real.sqrt (2 * s))

/-- Unapplied defining equation for `wkbActionOne`. -/
theorem wkbActionOne_def (n : ℕ) (s : ℝ) :
    wkbActionOne n s = fun x ↦
      (1 / 2 : ℝ) * Real.log (x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s)) -
        Real.log (Real.sqrt (2 * s)) := by
  rfl

/-- Evaluation formula for `wkbActionOne`. -/
@[simp]
theorem wkbActionOne_apply (n : ℕ) (s x : ℝ) :
    wkbActionOne n s x =
      (1 / 2 : ℝ) * Real.log (x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s)) -
        Real.log (Real.sqrt (2 * s)) := by
  rfl

/-- Spatial derivative of `wkbActionOne n s` equals `wkbDerivOne n s`. -/
theorem hasDerivAt_wkbActionOne {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (wkbActionOne n s) (wkbDerivOne n s x) x := by
  have hrad_pos : 0 < x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  have hsqrt_pos : 0 < Real.sqrt (x ^ (2 * n) + 4 * s) := Real.sqrt_pos.mpr hrad_pos
  have harg_pos : 0 < x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s) :=
    wkbLogArg_pos n hs x
  have hd_rad : HasDerivAt (fun y : ℝ ↦ y ^ (2 * n) + 4 * s)
      (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1)) x :=
    (hasDerivAt_pow (2 * n) x).add_const (4 * s)
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ (2 * n) + 4 * s))
      (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) / (2 * Real.sqrt (x ^ (2 * n) + 4 * s))) x :=
    hd_rad.sqrt hrad_pos.ne'
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_pow n x
  have hd_arg : HasDerivAt
      (fun y : ℝ ↦ y ^ (2 * n) + 4 * s - y ^ n * Real.sqrt (y ^ (2 * n) + 4 * s))
      (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) -
        ((n : ℝ) * x ^ (n - 1) * Real.sqrt (x ^ (2 * n) + 4 * s) +
          x ^ n * (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) /
            (2 * Real.sqrt (x ^ (2 * n) + 4 * s))))) x :=
    hd_rad.sub (hd_pow.mul hd_sqrt)
  have hd_log : HasDerivAt (wkbActionOne n s)
      ((1 / 2 : ℝ) * ((((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) -
        ((n : ℝ) * x ^ (n - 1) * Real.sqrt (x ^ (2 * n) + 4 * s) +
          x ^ n * (((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1) /
            (2 * Real.sqrt (x ^ (2 * n) + 4 * s))))) /
        (x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s)))) x :=
    ((hd_arg.log harg_pos.ne').const_mul (1 / 2 : ℝ)).sub_const (Real.log (Real.sqrt (2 * s)))
  have hpow_split : x ^ (2 * n - 1) = x ^ (n - 1) * x ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have hpow_2n : (x ^ n) ^ 2 = x ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  have hsqrt_ne : Real.sqrt ((x ^ n) ^ 2 + 4 * s) ≠ 0 := by
    rw [hpow_2n]
    exact hsqrt_pos.ne'
  have harg_ne : (x ^ n) ^ 2 + 4 * s - x ^ n * Real.sqrt ((x ^ n) ^ 2 + 4 * s) ≠ 0 := by
    rw [hpow_2n]
    exact harg_pos.ne'
  have hrad_ne : (x ^ n) ^ 2 + 4 * s ≠ 0 := by
    rw [hpow_2n]
    exact hrad_pos.ne'
  have hsq' : Real.sqrt ((x ^ n) ^ 2 + 4 * s) ^ 2 = (x ^ n) ^ 2 + 4 * s := by
    rw [hpow_2n]
    exact Real.sq_sqrt hrad_pos.le
  convert hd_log using 1
  simp only [wkbDerivOne]
  rw [hpow_split, hcast, ← hpow_2n]
  field_simp [hsqrt_ne, harg_ne, hrad_ne]
  linear_combination
    (x ^ n * Real.sqrt ((x ^ n) ^ 2 + 4 * s) - (x ^ n) ^ 2) *
      x ^ (n - 1) * hsq'

/-- Value of the subleading WKB action at the origin: $S_1(s, 0) = \ln\sqrt{2}$ for $s > 0$. -/
theorem wkbActionOne_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    wkbActionOne n s 0 = Real.log (Real.sqrt 2) := by
  have hn0 : n ≠ 0 := by omega
  have h2n0 : 2 * n ≠ 0 := by omega
  simp only [wkbActionOne, zero_pow hn0, zero_pow h2n0, zero_add, zero_mul, sub_zero]
  have h4s : 4 * s = (Real.sqrt 2 * Real.sqrt (2 * s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  rw [h4s, Real.log_pow]
  push_cast
  rw [Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne'
    (Real.sqrt_pos.mpr (by positivity)).ne']
  ring

/-- As $x \to +\infty$, the subleading WKB action $S_1(s, x)$ tends to $0$. -/
theorem tendsto_wkbActionOne_atTop {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    Tendsto (wkbActionOne n s) atTop (𝓝 0) := by
  have hpow_top : Tendsto (fun x : ℝ ↦ x ^ (2 * n)) atTop atTop :=
    tendsto_pow_atTop (by omega)
  have hdiv_zero : Tendsto (fun x : ℝ ↦ 4 * s / x ^ (2 * n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  have hsqrt_one : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + 4 * s / x ^ (2 * n))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + 4 * s / x ^ (2 * n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_zero
    have h0 := (Real.continuous_sqrt.continuousAt.tendsto).comp h1
    rw [Real.sqrt_one] at h0
    exact h0
  have hden_two : Tendsto
      (fun x : ℝ ↦ 1 + (Real.sqrt (1 + 4 * s / x ^ (2 * n)))⁻¹) atTop (𝓝 2) := by
    have hinv : Tendsto (fun x : ℝ ↦ (Real.sqrt (1 + 4 * s / x ^ (2 * n)))⁻¹) atTop (𝓝 1) := by
      simpa using hsqrt_one.inv₀ one_ne_zero
    convert tendsto_const_nhds.add hinv using 1
    norm_num
  have harg_lim : Tendsto
      (fun x : ℝ ↦ x ^ (2 * n) + 4 * s - x ^ n * Real.sqrt (x ^ (2 * n) + 4 * s))
      atTop (𝓝 (2 * s)) := by
    have hquot : Tendsto
        (fun x : ℝ ↦ (4 * s) / (1 + (Real.sqrt (1 + 4 * s / x ^ (2 * n)))⁻¹))
        atTop (𝓝 (2 * s)) := by
      convert tendsto_const_nhds.div hden_two (by norm_num : (2 : ℝ) ≠ 0) using 2
      ring
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxn_pos : 0 < x ^ n := pow_pos hx n
    have hx2n_pos : 0 < x ^ (2 * n) := pow_pos hx (2 * n)
    have hpow_2n : (x ^ n) ^ 2 = x ^ (2 * n) := by
      rw [← pow_mul, mul_comm n 2]
    have hpow_mul_self : x ^ n * x ^ n = x ^ (2 * n) := by
      rw [← sq, hpow_2n]
    have hrad_eq : x ^ (2 * n) + 4 * s = (x ^ n) ^ 2 * (1 + 4 * s / x ^ (2 * n)) := by
      rw [hpow_2n]
      field_simp [hx2n_pos.ne']
    have hsqrt_eq : Real.sqrt (x ^ (2 * n) + 4 * s) =
        x ^ n * Real.sqrt (1 + 4 * s / x ^ (2 * n)) := by
      rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hxn_pos.le]
    set u : ℝ := Real.sqrt (1 + 4 * s / x ^ (2 * n))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = 1 + 4 * s / x ^ (2 * n) := Real.sq_sqrt (by positivity)
    have hrad_u : x ^ (2 * n) + 4 * s = x ^ (2 * n) * u ^ 2 := by
      rw [hu_sq]
      field_simp [hx2n_pos.ne']
    have hden_ne : 1 + u⁻¹ ≠ 0 := by positivity
    rw [hsqrt_eq, ← mul_assoc, hpow_mul_self]
    field_simp [hx2n_pos.ne', hu_pos.ne', hden_ne]
    linear_combination -1 * hrad_u
  have hlog_lim : Tendsto (wkbActionOne n s) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (2 * s) - Real.log (Real.sqrt (2 * s)))) := by
    have hl := (Real.continuousAt_log (by positivity : 2 * s ≠ 0)).tendsto.comp harg_lim
    exact (tendsto_const_nhds.mul hl).sub tendsto_const_nhds
  have hzero : (1 / 2 : ℝ) * Real.log (2 * s) - Real.log (Real.sqrt (2 * s)) = 0 := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rwa [hzero] at hlog_lim

/-! ### Leading WKB Action $S_0(s, x)$ and Hypergeometric Representation -/

/-- Leading-order WKB action $S_0(s, x) = \int_x^\infty \frac{1}{2}(\sqrt{t^{2n} + 4s} - t^n)\,dt$
vanishing as $x \to +\infty$. -/
noncomputable def wkbActionZero (n : ℕ) (s x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2

/-- Unapplied defining equation for `wkbActionZero`. -/
theorem wkbActionZero_def (n : ℕ) (s : ℝ) :
    wkbActionZero n s =
      fun x ↦ ∫ t in Set.Ioi x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 := by
  rfl

/-- Evaluation formula for `wkbActionZero`. -/
@[simp]
theorem wkbActionZero_apply (n : ℕ) (s x : ℝ) :
    wkbActionZero n s x = ∫ t in Set.Ioi x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 := by
  rfl

private lemma wkbIntegrand_nonneg (n : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 ≤ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 := by
  have hrad_pos : 0 < t ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ t ^ (2 * n) := Even.pow_nonneg (even_two_mul n) t
    linarith
  have hsq : Real.sqrt (t ^ (2 * n) + 4 * s) ^ 2 = t ^ (2 * n) + 4 * s :=
    Real.sq_sqrt hrad_pos.le
  have hle : t ^ n ≤ Real.sqrt (t ^ (2 * n) + 4 * s) := by
    by_cases ht : t ^ n ≤ 0
    · linarith [Real.sqrt_nonneg (t ^ (2 * n) + 4 * s)]
    · push Not at ht
      have hpow : (t ^ n) ^ 2 ≤ Real.sqrt (t ^ (2 * n) + 4 * s) ^ 2 := by
        rw [hsq, ← pow_mul, mul_comm n 2]
        linarith
      nlinarith [Real.sqrt_nonneg (t ^ (2 * n) + 4 * s)]
  linarith

private lemma wkbIntegrand_le_rpow (n : ℕ) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 ≤ s * t ^ (-(n : ℝ)) := by
  have htn_pos : 0 < t ^ n := pow_pos ht n
  have hrad_pos : 0 < t ^ (2 * n) + 4 * s := by positivity
  have hsq : Real.sqrt (t ^ (2 * n) + 4 * s) ^ 2 = t ^ (2 * n) + 4 * s :=
    Real.sq_sqrt hrad_pos.le
  have hpow_2n : (t ^ n) ^ 2 = t ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  have hid : (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) *
      (Real.sqrt (t ^ (2 * n) + 4 * s) + t ^ n) = 4 * s := by
    linear_combination hsq - hpow_2n
  have hle : t ^ n ≤ Real.sqrt (t ^ (2 * n) + 4 * s) := by
    have hsq_le : t ^ n * t ^ n ≤
        Real.sqrt (t ^ (2 * n) + 4 * s) * Real.sqrt (t ^ (2 * n) + 4 * s) := by
      rw [← sq, ← sq, hsq, hpow_2n]
      linarith
    nlinarith [Real.sqrt_nonneg (t ^ (2 * n) + 4 * s)]
  have hsum_ge : 2 * t ^ n ≤ Real.sqrt (t ^ (2 * n) + 4 * s) + t ^ n := by linarith
  have hden_pos : 0 < Real.sqrt (t ^ (2 * n) + 4 * s) + t ^ n := by positivity
  have hbound1 : (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 ≤ s / t ^ n := by
    rw [div_le_div_iff₀ (by norm_num) htn_pos]
    nlinarith
  have hrpow : t ^ (-(n : ℝ)) = (t ^ n)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [hrpow, ← div_eq_mul_inv]
  exact hbound1

private lemma integrableOn_wkbIntegrand_Ioi {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2) (Set.Ioi a) := by
  have hcont : Continuous (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2) := by
    fun_prop
  set c : ℝ := max a 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  have hac : a ≤ c := le_max_left a 1
  have hdom : IntegrableOn (fun t : ℝ ↦ s * t ^ (-(n : ℝ))) (Set.Ioi c) := by
    have hlt : -(n : ℝ) < -1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    exact (integrableOn_Ioi_rpow_of_lt hlt hc_pos).const_mul s
  have hIoi_c : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2)
      (Set.Ioi c) := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (wkbIntegrand_nonneg n hs t)]
    exact wkbIntegrand_le_rpow n hs (lt_trans hc_pos ht)
  have hIoc : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2)
      (Set.Ioc a c) :=
    (hcont.intervalIntegrable a c).1
  rw [← Set.Ioc_union_Ioi_eq_Ioi hac]
  exact hIoc.union hIoi_c

/-- The spatial derivative of `wkbActionZero n s` equals `wkbDerivZero n s`. -/
theorem hasDerivAt_wkbActionZero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (wkbActionZero n s) (wkbDerivZero n s x) x := by
  set f : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2
  have hf_cont : Continuous f := by fun_prop
  set b : ℝ := x + 1
  have hleft : HasDerivAt (fun y : ℝ ↦ ∫ t in y..b, f t) (-f x) x :=
    intervalIntegral.integral_hasDerivAt_left (hf_cont.intervalIntegrable x b)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have hconst := hleft.const_add (∫ t in Set.Ioi b, f t)
  have heq : (fun y : ℝ ↦ (∫ t in Set.Ioi b, f t) + ∫ t in y..b, f t) =ᶠ[𝓝 x]
      wkbActionZero n s := by
    filter_upwards [Iio_mem_nhds (by linarith : x < b)] with y hy
    have hy_int : IntegrableOn f (Set.Ioi y) := integrableOn_wkbIntegrand_Ioi hn hs y
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hy_int (le_of_lt hy)
    change (∫ t in Set.Ioi b, f t) + ∫ t in y..b, f t = ∫ t in Set.Ioi y, f t
    linarith
  have hd := hconst.congr_of_eventuallyEq heq.symm
  convert hd using 1
  simp only [f, wkbDerivZero]
  ring

/-- As $x \to +\infty$, the leading WKB action $S_0(s, x)$ tends to $0$. -/
theorem tendsto_wkbActionZero_atTop {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Tendsto (wkbActionZero n s) atTop (𝓝 0) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlt : -(n : ℝ) < -1 := by linarith
  have hbound_lim : Tendsto
      (fun x : ℝ ↦ s * (-x ^ (-(n : ℝ) + 1) / (-(n : ℝ) + 1))) atTop (𝓝 0) := by
    have hpos : 0 < (n : ℝ) - 1 := by linarith
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-((n : ℝ) - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hpos
    have hrpow' : Tendsto (fun x : ℝ ↦ x ^ (-(n : ℝ) + 1)) atTop (𝓝 0) := by
      convert hrpow using 3
      ring
    simpa using (hrpow'.neg.div_const (-(n : ℝ) + 1)).const_mul s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ wkbIntegrand_nonneg n hs t
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hint_f : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2)
        (Set.Ioi x) := integrableOn_wkbIntegrand_Ioi hn hs x
    have hint_g : IntegrableOn (fun t : ℝ ↦ s * t ^ (-(n : ℝ))) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt hlt hx_pos).const_mul s
    have hle : ∫ t in Set.Ioi x, (Real.sqrt (t ^ (2 * n) + 4 * s) - t ^ n) / 2 ≤
        ∫ t in Set.Ioi x, s * t ^ (-(n : ℝ)) := by
      refine setIntegral_mono_on hint_f hint_g measurableSet_Ioi fun t ht ↦ ?_
      exact wkbIntegrand_le_rpow n hs (lt_trans hx_pos ht)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hx_pos] at hle
    exact hle

private lemma real_betaIntegral_eq_Gamma {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x : ℝ in 0..1, x ^ (u - 1) * (1 - x) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have huC : 0 < (u : ℂ).re := by simpa using hu
  have hvC : 0 < (v : ℂ).re := by simpa using hv
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) huC hvC
  have hre := congrArg Complex.re hC
  have hint := Complex.betaIntegral_convergent huC hvC
  have hre_lhs : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re =
      ∫ x : ℝ in 0..1, x ^ (u - 1) * (1 - x) ^ (v - 1) := by
    simp only [Complex.betaIntegral]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← RCLike.re_eq_complex_re, ← integral_re hint.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h1 : ((x : ℂ) ^ ((u : ℂ) - 1)) = ↑(x ^ (u - 1)) := by
      rw [Complex.ofReal_cpow hx0]
      push_cast
      rfl
    have h2 : ((1 - (x : ℂ)) ^ ((v : ℂ) - 1)) = ↑((1 - x) ^ (v - 1)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
      push_cast
      rfl
    rw [h1, h2, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hre_rhs : (Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) /
      Complex.Gamma ((u : ℂ) + (v : ℂ))).re =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    have hgu : Complex.Gamma (u : ℂ) = ↑(Real.Gamma u) := Complex.Gamma_ofReal u
    have hgv : Complex.Gamma (v : ℂ) = ↑(Real.Gamma v) := Complex.Gamma_ofReal v
    have hguv : Complex.Gamma ((u : ℂ) + (v : ℂ)) = ↑(Real.Gamma (u + v)) := by
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    rw [hgu, hgv, hguv, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  linarith

private lemma beta_kernel_intervalIntegrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (u - 1) * (1 - x) ^ (v - 1)) volume 0 1 := by
  have huC : 0 < (u : ℂ).re := by simpa using hu
  have hvC : 0 < (v : ℂ).re := by simpa using hv
  have hint := Complex.betaIntegral_convergent huC hvC
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine hint.1.re.congr_fun ?_ measurableSet_Ioc
  intro x hx
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h1 : ((x : ℂ) ^ ((u : ℂ) - 1)) = ↑(x ^ (u - 1)) := by
    rw [Complex.ofReal_cpow hx0]
    push_cast
    rfl
  have h2 : ((1 - (x : ℂ)) ^ ((v : ℂ) - 1)) = ↑((1 - x) ^ (v - 1)) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx1]
    push_cast
    rfl
  simp only [h1, h2, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

private lemma integral_beta_wkb_identity {n : ℕ} (hn : 2 ≤ n) :
    ∫ w : ℝ in (0 : ℝ)..1,
      w ^ (-(1 / (2 * (n : ℝ))) - 3 / 2) * (1 - w) ^ (1 / (2 * (n : ℝ)) - 1) *
        (1 - (1 - w) ^ ((1 / 2 : ℝ))) =
    ((n : ℝ) / ((n : ℝ) + 1)) *
      (Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma (1 / 2)) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  set p : ℝ := 1 / (2 * (n : ℝ))
  set q : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ))
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hpq : q + p = 1 / 2 := by
    simp only [p, q]
    field_simp [hn_ne]
    ring
  set F : ℝ → ℝ := fun w ↦
    -(2 * (n : ℝ) / ((n : ℝ) + 1)) * w ^ (-(((n : ℝ) + 1) / (2 * (n : ℝ)))) *
      ((1 - w) ^ p - (1 - w) ^ (p + 1 / 2))
  set h1 : ℝ → ℝ := fun w ↦
    w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) * (1 - (1 - w) ^ ((1 / 2 : ℝ)))
  set h2 : ℝ → ℝ := fun w ↦
    ((n : ℝ) / ((n : ℝ) + 1)) * (w ^ (q - 1) * (1 - w) ^ (p - 1))
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (h1 w - h2 w) w := by
    intro w hw
    have hw0 : 0 < w := hw.1
    have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
    have hdw : HasDerivAt (fun x : ℝ ↦ x ^ (-(((n : ℝ) + 1) / (2 * (n : ℝ)))))
        ((-(((n : ℝ) + 1) / (2 * (n : ℝ)))) * w ^ (-(((n : ℝ) + 1) / (2 * (n : ℝ))) - 1)) w := by
      convert HasDerivAt.rpow_const (hasDerivAt_id' w) (Or.inl hw0.ne') using 1
      ring
    have hd1w : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) w :=
      (hasDerivAt_id' w).const_sub 1
    have hdp1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p)
        (p * (1 - w) ^ (p - 1) * (-1)) w := by
      convert hd1w.rpow_const (Or.inl hw1.ne') using 1
      ring
    have hdp2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (p + 1 / 2))
        ((p + 1 / 2) * (1 - w) ^ (p + 1 / 2 - 1) * (-1)) w := by
      convert hd1w.rpow_const (Or.inl hw1.ne') using 1
      ring
    have hdF := ((hdw.const_mul (-(2 * (n : ℝ) / ((n : ℝ) + 1)))).mul (hdp1.sub hdp2))
    convert hdF using 1
    have hexp_w1 : -(((n : ℝ) + 1) / (2 * (n : ℝ))) - 1 = -p - 3 / 2 := by
      simp only [p]
      field_simp [hn_ne]
      ring
    have hexp_w2 : -(((n : ℝ) + 1) / (2 * (n : ℝ))) = (-p - 3 / 2) + 1 := by
      simp only [p]
      field_simp [hn_ne]
      ring
    have hexp_q : q - 1 = (-p - 3 / 2) + 1 := by
      simp only [p, q]
      field_simp [hn_ne]
      ring
    have h1w_split1 : (1 - w) ^ p = (1 - w) ^ (p - 1) * (1 - w) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hw1, Real.rpow_one]
    have h1w_split2 : (1 - w) ^ (p + 1 / 2) =
        (1 - w) ^ (p - 1) * (1 - w) * (1 - w) ^ ((1 / 2 : ℝ)) := by
      rw [show p + 1 / 2 = (p - 1) + 1 + 1 / 2 by ring,
        Real.rpow_add hw1, Real.rpow_add hw1, Real.rpow_one]
    have h1w_split3 : (1 - w) ^ (p + 1 / 2 - 1) =
        (1 - w) ^ (p - 1) * (1 - w) ^ ((1 / 2 : ℝ)) := by
      rw [show p + 1 / 2 - 1 = (p - 1) + 1 / 2 by ring, Real.rpow_add hw1]
    have hw_split : w ^ ((-p - 3 / 2) + 1) = w ^ (-p - 3 / 2) * w := by
      rw [Real.rpow_add hw0, Real.rpow_one]
    have hp_val : p + 1 / 2 = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
      simp only [p]
      field_simp [hn_ne]
      ring
    simp only [h1, h2, Pi.sub_apply]
    rw [hexp_w1, hexp_w2, hexp_q, hw_split, h1w_split1, h1w_split2, h1w_split3, hp_val]
    simp only [p]
    field_simp [hn_ne, hnp1_ne]
    ring
  have hint2 : IntervalIntegrable h2 volume 0 1 :=
    (beta_kernel_intervalIntegrable hq_pos hp_pos).const_mul _
  have hint1 : IntervalIntegrable h1 volume 0 1 := by
    have hmeas : Measurable h1 := by
      simp only [h1]
      fun_prop
    refine (beta_kernel_intervalIntegrable hq_pos hp_pos).mono_fun'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
    rw [Set.uIoc_of_le zero_le_one] at hw
    have hw0 : 0 < w := hw.1
    have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
    have hs_nn : 0 ≤ (1 - w) ^ ((1 / 2 : ℝ)) := Real.rpow_nonneg hw1 _
    have hs_le : 1 - (1 - w) ^ ((1 / 2 : ℝ)) ≤ w := by
      have hsq : ((1 - w) ^ ((1 / 2 : ℝ))) ^ 2 = 1 - w := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw1]
        norm_num
      nlinarith
    have hs_diff_nn : 0 ≤ 1 - (1 - w) ^ ((1 / 2 : ℝ)) := by
      have hle1 : (1 - w) ^ ((1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one hw1 (by linarith) (by norm_num)
      linarith
    simp only [h1]
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg hw1 _)) hs_diff_nn)]
    have hq_eq : q - 1 = (-p - 3 / 2) + 1 := by
      simp only [p, q]
      field_simp [hn_ne]
      ring
    rw [hq_eq, Real.rpow_add hw0, Real.rpow_one]
    calc
      w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) * (1 - (1 - w) ^ ((1 / 2 : ℝ)))
        ≤ w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) * w := by
          gcongr
      _ = w ^ (-p - 3 / 2) * w * (1 - w) ^ (p - 1) := by ring
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrew : Tendsto (fun w : ℝ ↦
        -(2 * (n : ℝ) / ((n : ℝ) + 1)) * w ^ q *
          ((1 - (1 - w) ^ ((1 / 2 : ℝ))) / w) * (1 - w) ^ p)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hq_lim : Tendsto (fun w : ℝ ↦ w ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℝ ↦ w ^ q) 0 :=
          continuousAt_id.rpow_const (Or.inr hq_pos.le)
        have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [zero_rpow hq_pos.ne'] at h0
      have hquot_lim : Tendsto
          (fun w : ℝ ↦ (1 - (1 - w) ^ ((1 / 2 : ℝ))) / w) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
        have hd : HasDerivAt (fun w : ℝ ↦ 1 - (1 - w) ^ ((1 / 2 : ℝ))) (1 / 2) 0 := by
          have h1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
          have h2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ ((1 / 2 : ℝ)))
              ((-1) * (1 / 2 : ℝ) * (1 - (0 : ℝ)) ^ ((1 / 2 : ℝ) - 1)) 0 :=
            h1.rpow_const (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))
          convert h2.const_sub 1 using 1
          norm_num
        have hsl := hd.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (fun y (hy : y ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp hy).ne'))
        convert hsl using 2 with w
        simp [div_eq_mul_inv, mul_comm]
      have hp_lim : Tendsto (fun w : ℝ ↦ (1 - w) ^ p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun w : ℝ ↦ (1 - w) ^ p) 0 :=
          (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr hp_pos.le)
        have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h0
      convert (((tendsto_const_nhds.mul hq_lim).mul hquot_lim).mul hp_lim) using 2
      ring
    refine hrew.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with w hw0 hw1
    have hw_pos : 0 < w := hw0
    have h1w_pos : 0 < 1 - w := sub_pos.mpr (Set.mem_Iio.mp hw1)
    have hq_exp : -(((n : ℝ) + 1) / (2 * (n : ℝ))) + 1 = q := by
      simp only [q]
      field_simp [hn_ne]
      ring
    have h1w_exp : (1 - w) ^ (p + 1 / 2) = (1 - w) ^ p * (1 - w) ^ ((1 / 2 : ℝ)) :=
      Real.rpow_add h1w_pos p (1 / 2)
    simp only [F]
    rw [h1w_exp, ← hq_exp, Real.rpow_add hw_pos, Real.rpow_one]
    field_simp [hw_pos.ne']
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hpow1 : Tendsto (fun w : ℝ ↦ w ^ (-(((n : ℝ) + 1) / (2 * (n : ℝ)))))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun w : ℝ ↦ w ^ (-(((n : ℝ) + 1) / (2 * (n : ℝ))))) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using h0
    have hpow2 : Tendsto (fun w : ℝ ↦ (1 - w) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℝ ↦ (1 - w) ^ p) 1 :=
        (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr hp_pos.le)
      have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [zero_rpow hp_pos.ne'] using h0
    have hpow3 : Tendsto (fun w : ℝ ↦ (1 - w) ^ (p + 1 / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hp2_pos : 0 < p + 1 / 2 := by positivity
      have hc : ContinuousAt (fun w : ℝ ↦ (1 - w) ^ (p + 1 / 2)) 1 :=
        (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr hp2_pos.le)
      have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simp only [sub_self] at h0
      rwa [zero_rpow hp2_pos.ne'] at h0
    convert ((tendsto_const_nhds.mul hpow1).mul (hpow2.sub hpow3)) using 2
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hderiv (hint1.sub hint2) hlim0 hlim1
  rw [sub_self, intervalIntegral.integral_sub hint1 hint2, sub_eq_zero] at hftc
  rw [hftc]
  simp only [h2, intervalIntegral.integral_const_mul]
  rw [real_betaIntegral_eq_Gamma hq_pos hp_pos, hpq]

private lemma integral_wkbUnit_eq_actionConst {n : ℕ} (hn : 2 ≤ n) :
    ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt (y ^ (2 * n) + 1) - y ^ n) / 2 =
      actionConst n / (2 : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  set p : ℝ := 1 / (2 * (n : ℝ))
  have hp_pos : 0 < p := by positivity
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hstep1 : ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt (y ^ (2 * n) + 1) - y ^ n) / 2 =
      ∫ u in Set.Ioi (0 : ℝ),
        (1 / (4 * (n : ℝ))) * u ^ (p - 1) * ((u + 1) ^ ((1 / 2 : ℝ)) - u ^ ((1 / 2 : ℝ))) := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun y : ℝ ↦ (Real.sqrt (y ^ (2 * n) + 1) - y ^ n) / 2) hp_pos
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have h1 : (u ^ p) ^ (2 * n) = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      have hexp : p * ((2 * n : ℕ) : ℝ) = 1 := by
        simp only [p]
        push_cast
        field_simp [hn_ne]
      rw [hexp, Real.rpow_one]
    have h2 : (u ^ p) ^ n = u ^ ((1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      congr 1
      simp only [p]
      field_simp [hn_ne]
    rw [smul_eq_mul, h1, h2, Real.sqrt_eq_rpow]
    simp only [p]
    ring
  have hstep2 : ∫ u in Set.Ioi (0 : ℝ),
        (1 / (4 * (n : ℝ))) * u ^ (p - 1) * ((u + 1) ^ ((1 / 2 : ℝ)) - u ^ ((1 / 2 : ℝ))) =
      (1 / (4 * (n : ℝ))) * ∫ w in (0 : ℝ)..1,
        w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) * (1 - (1 - w) ^ ((1 / 2 : ℝ))) := by
    let φ : ℝ → ℝ := fun w ↦ w⁻¹ - 1
    have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
        have hlt : 1 < w⁻¹ := one_lt_inv₀ hw0 |>.mpr hw1
        linarith
      · intro hu
        refine ⟨(u + 1)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
        rw [inv_inv]
        ring
    have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
      intro w1 hw1 w2 hw2 h
      simp only [φ] at h
      exact inv_inj.mp (by linarith)
    have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-(w ^ 2)⁻¹) (Set.Ioo 0 1) w := by
      intro w hw
      exact ((hasDerivAt_inv hw.1.ne').sub_const 1).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv hinj]
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw0 : 0 < w := hw.1
    have h1w0 : 0 < 1 - w := sub_pos.mpr hw.2
    have habs : |-(w ^ 2)⁻¹| = w ^ (-2 : ℝ) := by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hw0)),
        Real.rpow_neg hw0.le, Real.rpow_two]
    have hφ_eq : w⁻¹ - 1 = (1 - w) * w⁻¹ := by
      field_simp [hw0.ne']
    have hφ1_eq : (w⁻¹ - 1) + 1 = w⁻¹ := by ring
    have hr1 : (w⁻¹ - 1) ^ (p - 1) = (1 - w) ^ (p - 1) * w ^ (1 - p) := by
      rw [hφ_eq, Real.mul_rpow h1w0.le (inv_pos.mpr hw0).le,
        ← Real.rpow_neg_one, ← Real.rpow_mul hw0.le]
      congr 2
      ring
    have hr2 : ((w⁻¹ - 1) + 1) ^ ((1 / 2 : ℝ)) = w ^ (-(1 / 2 : ℝ)) := by
      rw [hφ1_eq, ← Real.rpow_neg_one, ← Real.rpow_mul hw0.le]
      congr 1
      ring
    have hr3 : (w⁻¹ - 1) ^ ((1 / 2 : ℝ)) = (1 - w) ^ ((1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ)) := by
      rw [hφ_eq, Real.mul_rpow h1w0.le (inv_pos.mpr hw0).le,
        ← Real.rpow_neg_one, ← Real.rpow_mul hw0.le]
      congr 2
      ring
    rw [smul_eq_mul, habs]
    change w ^ (-2 : ℝ) * ((1 / (4 * (n : ℝ))) * (w⁻¹ - 1) ^ (p - 1) *
        (((w⁻¹ - 1) + 1) ^ ((1 / 2 : ℝ)) - (w⁻¹ - 1) ^ ((1 / 2 : ℝ)))) =
      (1 / (4 * (n : ℝ))) * (w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) *
        (1 - (1 - w) ^ ((1 / 2 : ℝ))))
    rw [hr1, hr2, hr3]
    have hcombine : w ^ (-2 : ℝ) * w ^ (1 - p) * w ^ (-(1 / 2 : ℝ)) = w ^ (-p - 3 / 2) := by
      rw [← Real.rpow_add hw0, ← Real.rpow_add hw0]
      congr 1
      ring
    calc
      w ^ (-2 : ℝ) * ((1 / (4 * (n : ℝ))) * ((1 - w) ^ (p - 1) * w ^ (1 - p)) *
          (w ^ (-(1 / 2 : ℝ)) - (1 - w) ^ ((1 / 2 : ℝ)) * w ^ (-(1 / 2 : ℝ))))
        = (1 / (4 * (n : ℝ))) * ((w ^ (-2 : ℝ) * w ^ (1 - p) * w ^ (-(1 / 2 : ℝ))) *
            (1 - w) ^ (p - 1) * (1 - (1 - w) ^ ((1 / 2 : ℝ)))) := by ring
      _ = (1 / (4 * (n : ℝ))) * (w ^ (-p - 3 / 2) * (1 - w) ^ (p - 1) *
            (1 - (1 - w) ^ ((1 / 2 : ℝ)))) := by rw [hcombine]
  rw [hstep1, hstep2, integral_beta_wkb_identity hn, actionConst_eq_posGamma hn]
  have hp_ne' : p ≠ 0 := hp_ne
  have hg_rel : Real.Gamma (1 + p) = p * Real.Gamma p := by
    rw [add_comm, Real.Gamma_add_one hp_ne']
  have hg_p : Real.Gamma p = 2 * (n : ℝ) * Real.Gamma (1 + p) := by
    have := congrArg (fun x ↦ 2 * (n : ℝ) * x) hg_rel
    simp only [p] at this ⊢
    field_simp [hn_ne] at this ⊢
    linarith
  have hpow2 : (2 : ℝ) ^ (1 / (n : ℝ) - 1) / (2 : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ)) =
      (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub (by positivity)]
    have hexp : 1 / (n : ℝ) - 1 - ((n : ℝ) + 1) / (n : ℝ) = -2 := by
      field_simp [hn_ne]
      ring
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_two]
    norm_num
  rw [Real.Gamma_one_half_eq]
  change (1 / (4 * (n : ℝ))) * (((n : ℝ) / ((n : ℝ) + 1)) *
      (Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) * Real.Gamma p / Real.sqrt Real.pi)) =
    (2 * (n : ℝ)) / ((n : ℝ) + 1) *
      ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * Real.Gamma (1 + p) *
        Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) / Real.sqrt Real.pi /
      (2 : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ))
  rw [hg_p]
  calc
    (1 / (4 * (n : ℝ))) * (((n : ℝ) / ((n : ℝ) + 1)) *
        (Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ))) * (2 * (n : ℝ) * Real.Gamma (1 + p)) /
          Real.sqrt Real.pi))
      = (2 * (n : ℝ)) / ((n : ℝ) + 1) *
          ((1 / 4 : ℝ) * Real.Gamma (1 + p) *
            Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) / Real.sqrt Real.pi := by
        field_simp [hn_ne, hnp1_ne]
    _ = (2 * (n : ℝ)) / ((n : ℝ) + 1) *
          ((2 : ℝ) ^ (1 / (n : ℝ) - 1) * Real.Gamma (1 + p) *
            Real.Gamma (((n : ℝ) - 1) / (2 * (n : ℝ)))) / Real.sqrt Real.pi /
          (2 : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ)) := by
        rw [← hpow2]
        ring

/-- Evaluation of the leading WKB action at the origin:
$S_0(s, 0) = A_n s^{(n+1)/(2n)}$ for all $n \ge 2$ and $s > 0$. -/
theorem wkbActionZero_zero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    wkbActionZero n s 0 = actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set c : ℝ := (4 * s) ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc_2n : c ^ (2 * n) = 4 * s := by
    simp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hn_ne]
    rw [hexp, Real.rpow_one]
  have hc_n : c ^ n = Real.sqrt (4 * s) := by
    simp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1
    field_simp [hn_ne]
  have hscale : wkbActionZero n s 0 =
      (c * Real.sqrt (4 * s)) *
        ∫ y in Set.Ioi (0 : ℝ), (Real.sqrt (y ^ (2 * n) + 1) - y ^ n) / 2 := by
    let φ : ℝ → ℝ := fun y ↦ c * y
    have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mul_pos hc_pos hy
      · intro ht
        exact ⟨c⁻¹ * t, mul_pos (inv_pos.mpr hc_pos) ht, by field_simp [hc_pos.ne']⟩
    have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun y1 _ y2 _ h ↦
      mul_left_cancel₀ hc_pos.ne' h
    have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ c (Set.Ioi 0) y := by
      intro y _
      simpa [φ] using ((hasDerivAt_id y).const_mul c).hasDerivWithinAt
    simp only [wkbActionZero]
    conv_lhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hderiv hinj, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc_pos]
    change c * ((Real.sqrt ((c * y) ^ (2 * n) + 4 * s) - (c * y) ^ n) / 2) =
      (c * Real.sqrt (4 * s)) * ((Real.sqrt (y ^ (2 * n) + 1) - y ^ n) / 2)
    rw [mul_pow, mul_pow, hc_2n, hc_n]
    have hrad : 4 * s * y ^ (2 * n) + 4 * s = (4 * s) * (y ^ (2 * n) + 1) := by ring
    rw [hrad, Real.sqrt_mul (by positivity)]
    ring
  rw [hscale, integral_wkbUnit_eq_actionConst hn]
  have hpref : c * Real.sqrt (4 * s) =
      (2 : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ)) * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) := by
    simp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    have hexp : (1 : ℝ) / (2 * (n : ℝ)) + 1 / 2 = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
      field_simp [hn_ne]
      ring
    rw [hexp, Real.mul_rpow (by norm_num) hs.le]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    congr 2
    field_simp [hn_ne]
  rw [hpref]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']

private lemma hypergeometric_wkb_term_simpl {n : ℕ} (hn : 2 ≤ n) (s x : ℝ) (k : ℕ) :
    x * ((ordinaryHypergeometricCoefficient (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ)))
      (1 + 1 / (2 * (n : ℝ))) k) • (-(x ^ (2 * n) / (4 * s))) ^ k) =
    Ring.choose (1 / 2 : ℝ) k *
      ((1 / (4 * s)) ^ k * x ^ (2 * n * k + 1) / (2 * (n : ℝ) * k + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set b : ℝ := 1 / (2 * (n : ℝ))
  have hb_ne : ∀ j : ℕ, b + (j : ℝ) ≠ 0 := fun j ↦ by positivity
  have hpoch_ratio :
      (ascPochhammer ℝ k).eval b * ((ascPochhammer ℝ k).eval (1 + b))⁻¹ =
        1 / (2 * (n : ℝ) * k + 1) := by
    have hind : (ascPochhammer ℝ k).eval (1 + b) =
        (2 * (n : ℝ) * k + 1) * (ascPochhammer ℝ k).eval b := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
        have hstep : (1 + b + (m : ℝ)) * (2 * (n : ℝ) * m + 1) =
            (2 * (n : ℝ) * (m + 1 : ℕ) + 1) * (b + (m : ℝ)) := by
          simp only [b]
          push_cast
          field_simp [hn_ne]
          ring
        calc
          (2 * (n : ℝ) * m + 1) * (ascPochhammer ℝ m).eval b * (1 + b + (m : ℝ))
            = (1 + b + (m : ℝ)) * (2 * (n : ℝ) * m + 1) * (ascPochhammer ℝ m).eval b := by ring
          _ = (2 * (n : ℝ) * (m + 1 : ℕ) + 1) * (b + (m : ℝ)) * (ascPochhammer ℝ m).eval b := by
            rw [hstep]
          _ = (2 * (n : ℝ) * (m + 1 : ℕ) + 1) * ((ascPochhammer ℝ m).eval b * (b + (m : ℝ))) := by
            ring
    have hpoch_ne : (ascPochhammer ℝ k).eval b ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      have : b + (j : ℝ) = 0 := by linarith
      exact hb_ne j this
    have hden_ne : 2 * (n : ℝ) * k + 1 ≠ 0 := by positivity
    rw [hind]
    field_simp [hpoch_ne, hden_ne]
  have hbin : Ring.choose (1 / 2 : ℝ) k =
      ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ))) * (-1 : ℝ) ^ k := by
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval]
    have hsign : (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ)) =
        (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((1 / 2 : ℝ) - (k : ℝ) + 1) := by
      have := ascPochhammer_eval_neg_eq_descPochhammer (R := ℝ) ((1 / 2 : ℝ)) k
      rw [descPochhammer_eval_eq_ascPochhammer] at this
      exact this
    rw [hsign, smul_eq_mul]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ((1 / 2 : ℝ) - (k : ℝ) + 1)
        = (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval ((1 / 2 : ℝ) - (k : ℝ) + 1) *
            ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h1, mul_one]
      _ = (k.factorial : ℝ)⁻¹ *
            ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval ((1 / 2 : ℝ) - (k : ℝ) + 1)) *
            (-1 : ℝ) ^ k := by ring
  have hpow_neg : (-(x ^ (2 * n) / (4 * s))) ^ k =
      (-1 : ℝ) ^ k * ((1 / (4 * s)) ^ k * x ^ (2 * n * k)) := by
    rw [neg_pow, div_pow, pow_mul, one_div, inv_pow]
    ring
  rw [smul_eq_mul, ordinaryHypergeometricCoefficient]
  change x * (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ)) *
      (ascPochhammer ℝ k).eval b * ((ascPochhammer ℝ k).eval (1 + b))⁻¹) *
    (-(x ^ (2 * n) / (4 * s))) ^ k) =
    Ring.choose (1 / 2 : ℝ) k *
      ((1 / (4 * s)) ^ k * x ^ (2 * n * k + 1) / (2 * (n : ℝ) * k + 1))
  rw [mul_assoc ((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (-(1 / 2 : ℝ))),
    hpoch_ratio, hpow_neg, hbin, pow_succ']
  ring

private lemma hasDerivAt_hypergeometric_term {n : ℕ} (hn : 2 ≤ n) (s x : ℝ) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦
        y * ((ordinaryHypergeometricCoefficient (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ)))
          (1 + 1 / (2 * (n : ℝ))) k) • (-(y ^ (2 * n) / (4 * s))) ^ k))
      (Ring.choose (1 / 2 : ℝ) k * (x ^ (2 * n) / (4 * s)) ^ k) x := by
  have hfun : (fun y : ℝ ↦
      y * ((ordinaryHypergeometricCoefficient (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ)))
        (1 + 1 / (2 * (n : ℝ))) k) • (-(y ^ (2 * n) / (4 * s))) ^ k)) =
      fun y : ℝ ↦ Ring.choose (1 / 2 : ℝ) k *
        ((1 / (4 * s)) ^ k * y ^ (2 * n * k + 1) / (2 * (n : ℝ) * k + 1)) := by
    ext y
    exact hypergeometric_wkb_term_simpl hn s y k
  rw [hfun]
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ (2 * n * k + 1))
      (((2 * n * k + 1 : ℕ) : ℝ) * x ^ (2 * n * k)) x := by
    simpa using hasDerivAt_pow (2 * n * k + 1) x
  have hd2 := ((hd.const_mul ((1 / (4 * s)) ^ k)).div_const (2 * (n : ℝ) * k + 1)).const_mul
    (Ring.choose (1 / 2 : ℝ) k)
  have hden_ne : 2 * (n : ℝ) * k + 1 ≠ 0 := by positivity
  have hcast : ((2 * n * k + 1 : ℕ) : ℝ) = 2 * (n : ℝ) * k + 1 := by push_cast; ring
  convert hd2 using 1
  rw [hcast, div_pow, ← pow_mul, show (1 : ℝ) / (4 * s) = (4 * s)⁻¹ from one_div _, inv_pow]
  field_simp [hden_ne]

private lemma hasDerivAt_wkbHypergeometric_term {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s)
    {x : ℝ} (hx : |x| < (4 * s) ^ ((1 : ℝ) / (2 * (n : ℝ)))) :
    HasDerivAt (fun y : ℝ ↦
        y * ₂F₁ (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ))) (1 + 1 / (2 * (n : ℝ)))
          (-(y ^ (2 * n) / (4 * s))))
      (Real.sqrt (x ^ (2 * n) + 4 * s) / (2 * Real.sqrt s)) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set R : ℝ := (4 * s) ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_2n : R ^ (2 * n) = 4 * s := by
    simp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hn_ne]
    rw [hexp, Real.rpow_one]
  set r₀ : ℝ := |x| ^ (2 * n) / (4 * s)
  have hr₀_nn : 0 ≤ r₀ := by positivity
  have hr₀_lt : r₀ < 1 := by
    simp only [r₀]
    rw [div_lt_one (by positivity), ← hR_2n]
    exact pow_lt_pow_left₀ hx (abs_nonneg x) (by omega)
  set r : ℝ := (r₀ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  set B : ℝ := R * r ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have hB_pos : 0 < B := mul_pos hR_pos (Real.rpow_pos_of_pos hr_pos _)
  have hB_2n : B ^ (2 * n) = 4 * s * r := by
    simp only [B]
    rw [mul_pow, hR_2n, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    have hexp : (1 : ℝ) / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hn_ne]
    rw [hexp, Real.rpow_one]
  have hx_mem : x ∈ Set.Ioo (-B) B := by
    rw [Set.mem_Ioo, ← abs_lt]
    have hlt_pow : |x| ^ (2 * n) < B ^ (2 * n) := by
      rw [hB_2n]
      have : r₀ * (4 * s) < r * (4 * s) := mul_lt_mul_of_pos_right hr₀_lt_r (by positivity)
      simp only [r₀] at this
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ hB_pos.le hge (2 * n)) hlt_pow
  set u : ℕ → ℝ := fun k ↦ |Ring.choose (1 / 2 : ℝ) k| * r ^ k
  have hu_sum : Summable u := by
    have hfps : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 + z) ^ ((1 / 2 : ℝ)))
        (binomialSeries ℝ (1 / 2 : ℝ)) 0 1 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    have hmem : r ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hr_pos.le,
        ENNReal.ofReal_lt_one]
      exact hr_lt_one
    have hnsum := (hfps.hasSum hmem).summable.abs
    refine hnsum.congr fun k ↦ ?_
    simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, abs_mul, abs_pow,
      abs_of_pos hr_pos, u]
    ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ hasDerivAt_hypergeometric_term hn s y k)
    (fun k y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos (by positivity : 0 < 4 * s)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (abs_nonneg _)
      have hy_abs : |y| ≤ B := le_of_lt (abs_lt.mpr hy)
      have hy_2n : |y| ^ (2 * n) ≤ B ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg y) hy_abs (2 * n)
      rw [div_le_iff₀ (by positivity), mul_comm r]
      rw [← abs_pow] at hy_2n
      linarith)
    (⟨neg_lt_zero.mpr hB_pos, hB_pos⟩ : (0 : ℝ) ∈ Set.Ioo (-B) B)
    (by simp [summable_zero])
    hx_mem
  have hfun_eq : (fun y : ℝ ↦ ∑' k : ℕ,
      y * ((ordinaryHypergeometricCoefficient (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ)))
        (1 + 1 / (2 * (n : ℝ))) k) • (-(y ^ (2 * n) / (4 * s))) ^ k)) =
      fun y : ℝ ↦ y * ₂F₁ (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ))) (1 + 1 / (2 * (n : ℝ)))
        (-(y ^ (2 * n) / (4 * s))) := by
    ext y
    rw [tsum_mul_left, ordinaryHypergeometric_eq_tsum]
  rw [hfun_eq] at htsum
  convert htsum using 1
  have hfps : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 + z) ^ ((1 / 2 : ℝ)))
      (binomialSeries ℝ (1 / 2 : ℝ)) 0 1 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hx_nonneg : 0 ≤ x ^ (2 * n) / (4 * s) :=
    div_nonneg (Even.pow_nonneg (even_two_mul n) x) (by positivity)
  have hmem_x : x ^ (2 * n) / (4 * s) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_of_nonneg hx_nonneg,
      ENNReal.ofReal_lt_one]
    have habs_x : |x| ^ (2 * n) = x ^ (2 * n) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    simpa [r₀, habs_x] using hr₀_lt
  have hsum_val := (hfps.hasSum hmem_x).tsum_eq
  simp only [binomialSeries_apply, smul_eq_mul, zero_add, List.ofFn_const,
    List.prod_replicate] at hsum_val
  rw [hsum_val, ← Real.sqrt_eq_rpow]
  have hadd : 1 + x ^ (2 * n) / (4 * s) = (x ^ (2 * n) + 4 * s) / (4 * s) := by
    field_simp [hs.ne']
    ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnum_nn : 0 ≤ x ^ (2 * n) + 4 * s := by
    have hp : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    linarith
  rw [hadd, Real.sqrt_div hnum_nn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) s, h4]

/-- Hypergeometric representation of the leading WKB action $S_0(s, x)$ for $|x| < (4s)^{1/(2n)}$
($n \ge 2$, $s > 0$). -/
theorem wkbActionZero_eq_hypergeometric {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s)
    {x : ℝ} (hx : |x| < (4 * s) ^ ((1 : ℝ) / (2 * (n : ℝ)))) :
    wkbActionZero n s x =
      -Real.sqrt s * x *
          ₂F₁ (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ))) (1 + 1 / (2 * (n : ℝ)))
            (-(x ^ (2 * n) / (4 * s))) +
        x ^ (n + 1) / (2 * (n : ℝ) + 2) +
        actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) := by
  set R : ℝ := (4 * s) ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  set rhs : ℝ → ℝ := fun y ↦
    -Real.sqrt s * y *
        ₂F₁ (-(1 / 2 : ℝ)) (1 / (2 * (n : ℝ))) (1 + 1 / (2 * (n : ℝ)))
          (-(y ^ (2 * n) / (4 * s))) +
      y ^ (n + 1) / (2 * (n : ℝ) + 2) +
      actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))
  have hderiv_eq : ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (fun z ↦ wkbActionZero n s z - rhs z) 0 y := by
    intro y hy
    have hy_abs : |y| < R := abs_lt.mpr hy
    have hd1 := hasDerivAt_wkbActionZero hn hs y
    have hd_hyp := (hasDerivAt_wkbHypergeometric_term hn hs hy_abs).const_mul (-Real.sqrt s)
    have hd_poly : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / (2 * (n : ℝ) + 2))
        (((n + 1 : ℕ) : ℝ) * y ^ n / (2 * (n : ℝ) + 2)) y := by
      simpa using (hasDerivAt_pow (n + 1) y).div_const (2 * (n : ℝ) + 2)
    have hd_rhs := (hd_hyp.add hd_poly).add_const
      (actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))))
    have hsimp : wkbDerivZero n s y -
        (-Real.sqrt s * (Real.sqrt (y ^ (2 * n) + 4 * s) / (2 * Real.sqrt s)) +
          ((n + 1 : ℕ) : ℝ) * y ^ n / (2 * (n : ℝ) + 2)) = 0 := by
      have hnp1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have hden : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      simp only [wkbDerivZero]
      rw [hnp1]
      field_simp [hden, hsq]
      ring
    have hsub := hd1.sub hd_rhs
    rw [← hsimp]
    convert hsub using 1
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, rhs]
    ring
  have hconst : wkbActionZero n s x - rhs x = wkbActionZero n s 0 - rhs 0 :=
    (convex_Ioo (-R) R).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hderiv_eq y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hderiv_eq y hy).differentiableAt.fderivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hy), (hderiv_eq y hy).hasFDerivAt.fderiv]
        simp)
      (abs_lt.mp hx) (⟨neg_lt_zero.mpr hR_pos, hR_pos⟩ : (0 : ℝ) ∈ Set.Ioo (-R) R)
  have h0 : wkbActionZero n s 0 = rhs 0 := by
    simp only [rhs, mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero n), zero_div, zero_add]
    exact wkbActionZero_zero hn hs
  linarith

/-! ### Total WKB Action $S(s, x)$ and Approximate Generating Function $\Pi_{\mathrm{WKB}}(s, x)$ -/

/-- Combined leading and subleading WKB action $S(s, x) = S_0(s, x) + S_1(s, x)$. -/
noncomputable def wkbAction (n : ℕ) (s x : ℝ) : ℝ :=
  wkbActionZero n s x + wkbActionOne n s x

/-- Unapplied defining equation for `wkbAction`. -/
theorem wkbAction_def (n : ℕ) (s : ℝ) :
    wkbAction n s = fun x ↦ wkbActionZero n s x + wkbActionOne n s x := by
  rfl

/-- Evaluation formula for `wkbAction`. -/
@[simp]
theorem wkbAction_apply (n : ℕ) (s x : ℝ) :
    wkbAction n s x = wkbActionZero n s x + wkbActionOne n s x := by
  rfl

/-- Leading-plus-subleading WKB approximation $\Pi_{\mathrm{WKB}}(s, x) = \exp(-S(s, x))$
for the blowup-time generating function. -/
noncomputable def wkbApprox (n : ℕ) (s x : ℝ) : ℝ :=
  Real.exp (-wkbAction n s x)

/-- Unapplied defining equation for `wkbApprox`. -/
theorem wkbApprox_def (n : ℕ) (s : ℝ) :
    wkbApprox n s = fun x ↦ Real.exp (-wkbAction n s x) := by
  rfl

/-- Evaluation formula for `wkbApprox`. -/
@[simp]
theorem wkbApprox_apply (n : ℕ) (s x : ℝ) :
    wkbApprox n s x = Real.exp (-wkbAction n s x) := by
  rfl

/-- Evaluation of the combined WKB action at the origin:
$S(s, 0) = A_n s^{(n+1)/(2n)} + \ln\sqrt{2}$ for $n \ge 2$ and $s > 0$. -/
theorem wkbAction_zero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    wkbAction n s 0 =
      actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) + Real.log (Real.sqrt 2) := by
  simp only [wkbAction, wkbActionZero_zero hn hs, wkbActionOne_zero (by omega : 1 ≤ n) hs]

/-- Benchmark evaluation of the WKB generating function at $x = 0$ (exact for even $n$ at large
$s$): $\Pi_{\mathrm{WKB}}(s, 0) = \frac{1}{\sqrt{2}} \exp(-A_n s^{(n+1)/(2n)})$. -/
theorem wkbApprox_zero {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    wkbApprox n s 0 =
      (1 / Real.sqrt 2) * Real.exp (-actionConst n * s ^ (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
  simp only [wkbApprox, wkbAction_zero hn hs, neg_add, Real.exp_add]
  rw [Real.exp_neg (Real.log (Real.sqrt 2)), Real.exp_log (Real.sqrt_pos.mpr (by norm_num)),
    ← neg_mul]
  ring

/-- As $x \to +\infty$, the WKB generating function $\Pi_{\mathrm{WKB}}(s, x)$ satisfies the
upper boundary condition $\Pi_{\mathrm{WKB}}(s, x) \to 1$. -/
theorem tendsto_wkbApprox_atTop {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    Tendsto (wkbApprox n s) atTop (𝓝 1) := by
  have hS : Tendsto (fun x ↦ wkbActionZero n s x + wkbActionOne n s x) atTop (𝓝 0) := by
    simpa using (tendsto_wkbActionZero_atTop hn hs).add
      (tendsto_wkbActionOne_atTop (by omega : 1 ≤ n) hs)
  have h0 := (Real.continuous_exp.continuousAt.tendsto).comp hS.neg
  rw [neg_zero, Real.exp_zero] at h0
  exact h0

end Papers.arxiv_2509_01252
