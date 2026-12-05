module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjian Yuan, "On Gegenbauer polynomials and
   Wronskian determinants of trigonometric functions", arXiv:2501.11092,
   https://arxiv.org/abs/2501.11092 (DOI: 10.1080/10652469.2026.2620429). Original paper
   copyright (c) 2025 Minjian Yuan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2501_11092.DarbouxTheory
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Papers.arxiv_2501_11092.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Spectral Eigenbasis of the Inverse-Sine-Squared Schrödinger Operator

Formalization of Section 3 (Proposition 2 and Remark 1) of Minjian Yuan, *On Gegenbauer polynomials
and Wronskian determinants of trigonometric functions* (`arXiv:2501.11092`), establishing the
explicit Gegenbauer eigenfunctions $f_k^{(\mu)}$ of the differential operator
$\mathcal{L}_\mu = \frac{1}{2}\partial_x^2 - \mu \csc^2(\pi x)$ on $(0, 1)$, their $L^2((0, 1))$
orthogonality and squared norms, completeness as a Hilbert basis of $L^2((0, 1))$, and pointwise
summability of the killed Brownian motion transition density expansion.

## Main declarations

* `Papers.arxiv_2501_11092.cscPotential`,
  `Papers.arxiv_2501_11092.cscOperator`,
  `Papers.arxiv_2501_11092.spectralParam`: the potential $\mu \csc^2(\pi x)$, the
  half-Schrödinger operator $\mathcal{L}_\mu$, and the spectral index
  $\nu = \frac{1}{2}(1 + \sqrt{1 + 8\mu / \pi^2})$ together with its quadratic identity
  $\frac{1}{2}\nu(\nu - 1)\pi^2 = \mu$.
* `Papers.arxiv_2501_11092.spectralEigenfun`,
  `Papers.arxiv_2501_11092.spectralEigenfun_zero`,
  `Papers.arxiv_2501_11092.contDiffOn_spectralEigenfun`,
  `Papers.arxiv_2501_11092.tendsto_spectralEigenfun_zero`,
  `Papers.arxiv_2501_11092.tendsto_spectralEigenfun_one`: the eigenfunctions
  $f_k^{(\mu)}(x) = 2^{\nu - 1} \Gamma(\nu) \sin^\nu(\pi x) C_k^{(\nu)}(\cos(\pi x))$, their
  $\mu = 0$ reduction to $\sin(\pi (k + 1) x)$, $C^\infty$ smoothness on $(0, 1)$, and boundary
  vanishing at $0^+$ and $1^-$.
* `Papers.arxiv_2501_11092.cscOperator_spectralEigenfun`,
  `Papers.arxiv_2501_11092.integral_spectralEigenfun_mul_eq_zero`,
  `Papers.arxiv_2501_11092.integral_spectralEigenfun_sq`,
  `Papers.arxiv_2501_11092.spectralEigenfunLp`,
  `Papers.arxiv_2501_11092.spectralEigenbasisVec`,
  `Papers.arxiv_2501_11092.orthonormal_spectralEigenbasisVec`,
  `Papers.arxiv_2501_11092.orthogonal_span_spectralEigenbasisVec_eq_bot`,
  `Papers.arxiv_2501_11092.spectralHilbertBasis`: Proposition 2, proving the eigenvalue
  equation $\mathcal{L}_\mu f_k^{(\mu)} = -\frac{1}{2}\pi^2(\nu + k)^2 f_k^{(\mu)}$, $L^2(0, 1)$
  orthogonality and norm formula, and completeness of the normalized eigenbasis in
  $L^2((0, 1))$.
* `Papers.arxiv_2501_11092.killedBrownianKernel`,
  `Papers.arxiv_2501_11092.summable_killedBrownianKernel`: Remark 1, defining the spectral
  expansion of the transition probability density $p_t(x, y)$ and proving its pointwise
  convergence for all $\mu \ge 0$, $t > 0$, and $x, y \in (0, 1)$.

## Source correspondence

* `Wronskian_Determinant.tex` (`arXiv:2501.11092`):
  * `\eqref{def:L_mu}`: `cscPotential`, `cscOperator`.
  * `\eqref{def_nu}` and `\eqref{eqn:mu}`: `spectralParam`, `one_le_spectralParam`,
    `spectralParam_zero`, `spectralParam_half_mul_mul_pi_sq`, `spectralParam_mul_sub_one`.
  * `\label{Prop2}` and `\eqref{eqn:normf}`: `spectralEigenfun`, `spectralEigenfun_zero`,
    `contDiffOn_spectralEigenfun`, `tendsto_spectralEigenfun_zero`, `tendsto_spectralEigenfun_one`,
    `cscOperator_spectralEigenfun`, `integral_spectralEigenfun_mul_eq_zero`,
    `integral_spectralEigenfun_sq`, `spectralEigenfunLp`, `spectralEigenbasisVec`,
    `orthonormal_spectralEigenbasisVec`, `orthogonal_span_spectralEigenbasisVec_eq_bot`,
    `spectralHilbertBasis`.
  * Remark 1 and `\eqref{eqn:p_txy}`: `killedBrownianKernel`, `summable_killedBrownianKernel`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Polynomial Topology

namespace Papers.arxiv_2501_11092

/-! ### 1. Operator $\mathcal{L}_\mu$ and Spectral Parameter $\nu$ -/

/-- The inverse-sine-squared potential `μ * (sin (π * x))⁻¹ ^ 2` on `(0, 1)`. -/
@[expose] noncomputable def cscPotential (μ x : ℝ) : ℝ :=
  μ * (Real.sin (Real.pi * x))⁻¹ ^ 2

/-- Definitional formula for `Papers.arxiv_2501_11092.cscPotential`. -/
theorem cscPotential_def :
    cscPotential = fun μ x ↦ μ * (Real.sin (Real.pi * x))⁻¹ ^ 2 := rfl

@[simp, grind =]
theorem cscPotential_apply (μ x : ℝ) :
    cscPotential μ x = μ * (Real.sin (Real.pi * x))⁻¹ ^ 2 := rfl

/-- At coupling `μ = 0`, `cscPotential 0 x = 0`. -/
theorem cscPotential_zero (x : ℝ) : cscPotential 0 x = 0 := by
  simp

/-- The second-order linear differential operator
`L_μ f(x) = (1 / 2) f''(x) - μ csc^2(π x) f(x)`. -/
@[expose] noncomputable def cscOperator (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  halfSchrodingerOp (cscPotential μ) f x

/-- Definitional formula for `Papers.arxiv_2501_11092.cscOperator`. -/
theorem cscOperator_def :
    cscOperator = fun μ f x ↦ halfSchrodingerOp (cscPotential μ) f x := rfl

@[simp, grind =]
theorem cscOperator_apply (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cscOperator μ f x = halfSchrodingerOp (cscPotential μ) f x := rfl

/-- The spectral parameter `ν = (1 / 2) * (1 + √(1 + 8 * μ / π^2))`. -/
@[expose] noncomputable def spectralParam (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * μ / Real.pi ^ 2))

/-- Definitional formula for `Papers.arxiv_2501_11092.spectralParam`. -/
theorem spectralParam_def (μ : ℝ) :
    spectralParam μ = (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * μ / Real.pi ^ 2)) := rfl

/-- Lower bound `1 ≤ spectralParam μ` for `0 ≤ μ`. -/
theorem one_le_spectralParam {μ : ℝ} (hμ : 0 ≤ μ) : 1 ≤ spectralParam μ := by
  rw [spectralParam_def]
  have hrad : (1 : ℝ) ≤ 1 + 8 * μ / Real.pi ^ 2 := by
    have hnonneg : 0 ≤ 8 * μ / Real.pi ^ 2 := by positivity
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + 8 * μ / Real.pi ^ 2) := by
    simpa using Real.sqrt_le_sqrt hrad
  linarith

/-- Positivity `0 < spectralParam μ` for `0 ≤ μ`. -/
theorem spectralParam_pos {μ : ℝ} (hμ : 0 ≤ μ) : 0 < spectralParam μ := by
  linarith [one_le_spectralParam hμ]

/-- Nonnegativity `0 ≤ spectralParam μ` for `0 ≤ μ`. -/
theorem spectralParam_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ spectralParam μ :=
  (spectralParam_pos hμ).le

/-- Base value `spectralParam 0 = 1`. -/
@[simp]
theorem spectralParam_zero : spectralParam 0 = 1 := by
  rw [spectralParam_def]
  norm_num

/-- Evaluation at quantized coupling constants `μ_n = (1 / 2) * n * (n - 1) * π^2` for `1 ≤ n`:
`spectralParam μ_n = n`. -/
theorem spectralParam_half_mul_mul_pi_sq {n : ℕ} (hn : 1 ≤ n) :
    spectralParam ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) = (n : ℝ) := by
  rw [spectralParam_def]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  have hrad :
      1 + 8 * ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * Real.pi ^ 2) / Real.pi ^ 2 =
        (2 * (n : ℝ) - 1) ^ 2 := by
    field_simp [hpi]
    ring
  rw [hrad, Real.sqrt_sq hnonneg]
  ring

/-- Quadratic relation `(1 / 2) * ν * (ν - 1) * π^2 = μ` for `0 ≤ μ`. -/
theorem spectralParam_mul_sub_one {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 / 2 : ℝ) * spectralParam μ * (spectralParam μ - 1) * Real.pi ^ 2 = μ := by
  rw [spectralParam_def]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hnonneg : 0 ≤ 1 + 8 * μ / Real.pi ^ 2 := by positivity
  have hsq : Real.sqrt (1 + 8 * μ / Real.pi ^ 2) ^ 2 = 1 + 8 * μ / Real.pi ^ 2 :=
    Real.sq_sqrt hnonneg
  calc
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * μ / Real.pi ^ 2))) *
        ((1 / 2 : ℝ) * (1 + Real.sqrt (1 + 8 * μ / Real.pi ^ 2)) - 1) * Real.pi ^ 2
      = (1 / 8 : ℝ) * (Real.sqrt (1 + 8 * μ / Real.pi ^ 2) ^ 2 - 1) * Real.pi ^ 2 := by ring
    _ = (1 / 8 : ℝ) * (8 * μ / Real.pi ^ 2) * Real.pi ^ 2 := by rw [hsq]; ring
    _ = μ := by field_simp [hpi]

/-! ### 2. Eigenfunctions $f_k^{(\mu)}$, Smoothness, and Boundary Limits -/

/-- The `k`-th eigenfunction of `cscOperator μ` on `(0, 1)`:
`f_k^{(μ)}(x) = 2^{ν - 1} Γ(ν) sin^ν(π x) C_k^{(ν)}(cos(π x))`. -/
@[expose] noncomputable def spectralEigenfun (μ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
    (Real.sin (Real.pi * x)) ^ (spectralParam μ) *
    (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x))

/-- Definitional formula for `Papers.arxiv_2501_11092.spectralEigenfun`. -/
theorem spectralEigenfun_def (μ : ℝ) (k : ℕ) :
    spectralEigenfun μ k = fun x ↦
      (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        (Real.sin (Real.pi * x)) ^ (spectralParam μ) *
        (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x)) := rfl

@[simp, grind =]
theorem spectralEigenfun_apply (μ : ℝ) (k : ℕ) (x : ℝ) :
    spectralEigenfun μ k x =
      (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        (Real.sin (Real.pi * x)) ^ (spectralParam μ) *
        (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x)) := rfl

private lemma sin_pi_mul_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
    (by nlinarith [Real.pi_pos, hx.2])

/-- Specialization at `μ = 0`: `f_k^{(0)}(x) = sin(π (k + 1) x)` on `(0, 1)`. -/
theorem spectralEigenfun_zero (k : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    spectralEigenfun 0 k x = Real.sin (Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
  have _ := sin_pi_mul_pos hx
  rw [spectralEigenfun_apply, spectralParam_zero, sub_self, Real.rpow_zero, Real.Gamma_one,
    Real.rpow_one, Polynomial.gegenbauerPoly_one_eq_chebyshevU, one_mul, one_mul,
    show Real.pi * ((k + 1 : ℕ) : ℝ) * x = ((k + 1 : ℕ) : ℝ) * (Real.pi * x) by ring,
    sin_succ_mul_eq_sin_mul_eval_chebyshevU]

/-- Evaluation at `k = 0`:
`f_0^{(μ)}(x) = 2^{ν - 1} Γ(ν) sin^ν(π x)`. -/
theorem spectralEigenfun_zero_right (μ x : ℝ) :
    spectralEigenfun μ 0 x =
      (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        (Real.sin (Real.pi * x)) ^ (spectralParam μ) := by
  rw [spectralEigenfun_apply, Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, mul_one]

/-- Positivity of the ground-state eigenfunction `f_0^{(μ)}(x) > 0` on `(0, 1)` for `0 ≤ μ`. -/
theorem spectralEigenfun_zero_right_pos {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < spectralEigenfun μ 0 x := by
  have hν : 0 < spectralParam μ := spectralParam_pos hμ
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  rw [spectralEigenfun_zero_right]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hν))
    (Real.rpow_pos_of_pos hsin _)

private lemma contDiff_eval_poly_local {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (p : ℝ[X]) :
    ContDiff ℝ ∞ (fun t ↦ p.eval (b t)) := by
  have heq : (fun t ↦ p.eval (b t)) =
      fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (b t) ^ k := by
    ext t
    exact p.eval_eq_sum_range (b t)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hb.pow k)

/-- Smoothness `ContDiffOn ℝ ∞ (spectralEigenfun μ k) (Ioo 0 1)` for all `μ : ℝ` and `k : ℕ`. -/
theorem contDiffOn_spectralEigenfun (μ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (spectralEigenfun μ k) (Ioo 0 1) := by
  intro x hx
  have hsin_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sin (Real.pi * t)) x :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hpow_cd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (Real.sin (Real.pi * t)) ^ spectralParam μ) x := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (n := ∞) (sin_pi_mul_pos hx).ne').comp x hsin_cd
  have hcos_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (Real.pi * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hpoly_cd : ContDiffAt ℝ ∞
      (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval
        (Real.cos (Real.pi * t))) x :=
    (contDiff_eval_poly_local hcos_cd _).contDiffAt
  exact ((contDiffAt_const.mul hpow_cd).mul hpoly_cd).contDiffWithinAt

/-- Boundary vanishing of `spectralEigenfun μ k` as `x → 0⁺` for `0 ≤ μ`. -/
theorem tendsto_spectralEigenfun_zero {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    Tendsto (spectralEigenfun μ k) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hν : 0 < spectralParam μ := spectralParam_pos hμ
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[Ioi 0] 0) (𝓝 0) :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  have hrpow : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ)
      (𝓝[Ioi 0] 0) (𝓝 0) :=
    (((Real.continuous_rpow_const hν.le).tendsto 0).comp hsin).trans_eq
      (congrArg 𝓝 (Real.zero_rpow hν.ne'))
  have hpoly : Tendsto
      (fun x : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval
        (Real.cos (Real.pi * x)))
      (𝓝[Ioi 0] 0)
      (𝓝 ((Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval 1)) :=
    ((((Polynomial.continuous _).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto 0).mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  rw [spectralEigenfun_def]
  simpa using ((tendsto_const_nhds.mul hrpow).mul hpoly)

/-- Boundary vanishing of `spectralEigenfun μ k` as `x → 1⁻` for `0 ≤ μ`. -/
theorem tendsto_spectralEigenfun_one {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    Tendsto (spectralEigenfun μ k) (𝓝[Iio 1] 1) (𝓝 0) := by
  have hν : 0 < spectralParam μ := spectralParam_pos hμ
  have hsin : Tendsto (fun x : ℝ ↦ Real.sin (Real.pi * x)) (𝓝[Iio 1] 1) (𝓝 0) :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).tendsto 1).mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  have hrpow : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ)
      (𝓝[Iio 1] 1) (𝓝 0) :=
    (((Real.continuous_rpow_const hν.le).tendsto 0).comp hsin).trans_eq
      (congrArg 𝓝 (Real.zero_rpow hν.ne'))
  have hpoly : Tendsto
      (fun x : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval
        (Real.cos (Real.pi * x)))
      (𝓝[Iio 1] 1)
      (𝓝 ((Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (-1))) :=
    ((((Polynomial.continuous _).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto 1).mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  rw [spectralEigenfun_def]
  simpa using ((tendsto_const_nhds.mul hrpow).mul hpoly)

/-! ### 3. Proposition 2: Eigenvalue Equation, `L^2(0, 1)` Norm, and Hilbert Basis -/

private lemma hasDerivAt_sin_pi (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u)) (Real.pi * Real.cos (Real.pi * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)

private lemma hasDerivAt_cos_pi (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (Real.pi * u)) (-Real.pi * Real.sin (Real.pi * t)) t := by
  simpa [Function.comp_def, mul_comm, neg_mul] using
    (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)

private lemma hasDerivAt_sin_pi_rpow {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.sin (Real.pi * u)) ^ p)
      (p * Real.pi * Real.cos (Real.pi * t) * (Real.sin (Real.pi * t)) ^ (p - 1)) t := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl (sin_pi_mul_pos ht).ne')).comp t
    (hasDerivAt_sin_pi t)).congr_deriv ?_
  ring

private lemma hasDerivAt_eval_poly_cos_pi (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ P.eval (Real.cos (Real.pi * u)))
      (P.derivative.eval (Real.cos (Real.pi * t)) * (-Real.pi * Real.sin (Real.pi * t))) t := by
  simpa [Function.comp_def] using
    (P.hasDerivAt (Real.cos (Real.pi * t))).comp t (hasDerivAt_cos_pi t)

private lemma hasDerivAt_spectralEigenfun (μ : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (spectralEigenfun μ k)
      ((2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        (spectralParam μ * Real.pi * Real.cos (Real.pi * t) *
          (Real.sin (Real.pi * t)) ^ (spectralParam μ - 1) *
          (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * t)) -
          Real.pi * (Real.sin (Real.pi * t)) ^ (spectralParam μ + 1) *
          (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).derivative.eval
            (Real.cos (Real.pi * t)))) t := by
  have hsin := sin_pi_mul_pos ht
  have hd1 := hasDerivAt_sin_pi_rpow ht (spectralParam μ)
  have hd2 := hasDerivAt_eval_poly_cos_pi (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k) t
  have hfn : spectralEigenfun μ k = fun y ↦
      (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        ((Real.sin (Real.pi * y)) ^ (spectralParam μ) *
          (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * y))) :=
    funext fun _ ↦ by rw [spectralEigenfun_apply]; ring
  rw [hfn]
  refine ((hd1.fun_mul hd2).const_mul
    ((2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ))).congr_deriv ?_
  rw [Real.rpow_add_one hsin.ne']
  ring

/-- **Proposition 2 (eigenvalue equation)**: for `0 ≤ μ`, `k : ℕ`, and `x ∈ (0, 1)`,
`L_μ f_k^{(μ)}(x) = -(1 / 2) π^2 (ν + k)^2 f_k^{(μ)}(x)`. -/
theorem cscOperator_spectralEigenfun {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    cscOperator μ (spectralEigenfun μ k) x =
      -(1 / 2 : ℝ) * Real.pi ^ 2 * (spectralParam μ + (k : ℝ)) ^ 2 *
        spectralEigenfun μ k x := by
  set ν : ℝ := spectralParam μ
  set C₀ : ℝ := (2 : ℝ) ^ (ν - 1) * Real.Gamma ν
  set P : ℝ[X] := Polynomial.gegenbauerPoly ℝ ν k
  set s : ℝ := Real.sin (Real.pi * x)
  set c : ℝ := Real.cos (Real.pi * x)
  have hs : 0 < s := sin_pi_mul_pos hx
  let g : ℝ → ℝ := fun t ↦
    C₀ * (ν * Real.pi * Real.cos (Real.pi * t) * (Real.sin (Real.pi * t)) ^ (ν - 1) *
      P.eval (Real.cos (Real.pi * t)) -
      Real.pi * (Real.sin (Real.pi * t)) ^ (ν + 1) * P.derivative.eval (Real.cos (Real.pi * t)))
  have hev : deriv (spectralEigenfun μ k) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hasDerivAt_spectralEigenfun μ k ht).deriv
  have hd_cos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t)) (-Real.pi * s) x :=
    hasDerivAt_cos_pi x
  have hd_rpow1 : HasDerivAt (fun t : ℝ ↦ (Real.sin (Real.pi * t)) ^ (ν - 1))
      ((ν - 1) * Real.pi * c * s ^ (ν - 1 - 1)) x :=
    hasDerivAt_sin_pi_rpow hx (ν - 1)
  have hd_rpow2 : HasDerivAt (fun t : ℝ ↦ (Real.sin (Real.pi * t)) ^ (ν + 1))
      ((ν + 1) * Real.pi * c * s ^ (ν + 1 - 1)) x :=
    hasDerivAt_sin_pi_rpow hx (ν + 1)
  have hd_P : HasDerivAt (fun t : ℝ ↦ P.eval (Real.cos (Real.pi * t)))
      (P.derivative.eval c * (-Real.pi * s)) x :=
    hasDerivAt_eval_poly_cos_pi P x
  have hd_P' : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (Real.cos (Real.pi * t)))
      (P.derivative.derivative.eval c * (-Real.pi * s)) x :=
    hasDerivAt_eval_poly_cos_pi P.derivative x
  have hd_g : HasDerivAt g
      (C₀ * (((-Real.pi * s) * (ν * Real.pi) * s ^ (ν - 1) +
        (ν * Real.pi * c) * ((ν - 1) * Real.pi * c * s ^ (ν - 1 - 1))) * P.eval c +
        (ν * Real.pi * c * s ^ (ν - 1)) * (P.derivative.eval c * (-Real.pi * s)) -
        (((ν + 1) * Real.pi * c * s ^ (ν + 1 - 1)) * Real.pi * P.derivative.eval c +
          (Real.pi * s ^ (ν + 1)) * (P.derivative.derivative.eval c * (-Real.pi * s))))) x := by
    have hterm1 := ((hd_cos.const_mul (ν * Real.pi)).fun_mul hd_rpow1).fun_mul hd_P
    have hterm2 := (hd_rpow2.const_mul Real.pi).fun_mul hd_P'
    refine ((hterm1.fun_sub hterm2).const_mul C₀).congr_deriv ?_
    ring
  have hd2 : deriv (deriv (spectralEigenfun μ k)) x =
      C₀ * (((-Real.pi * s) * (ν * Real.pi) * s ^ (ν - 1) +
        (ν * Real.pi * c) * ((ν - 1) * Real.pi * c * s ^ (ν - 1 - 1))) * P.eval c +
        (ν * Real.pi * c * s ^ (ν - 1)) * (P.derivative.eval c * (-Real.pi * s)) -
        (((ν + 1) * Real.pi * c * s ^ (ν + 1 - 1)) * Real.pi * P.derivative.eval c +
          (Real.pi * s ^ (ν + 1)) * (P.derivative.derivative.eval c * (-Real.pi * s)))) :=
    hev.deriv_eq.trans hd_g.deriv
  have hs_sub1 : s ^ (ν - 1) = s ^ ν * s⁻¹ := by
    have h1 : s ^ ν = s ^ (ν - 1) * s := by
      rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
    rw [h1, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have hs_sub2 : s ^ (ν - 1 - 1) = s ^ ν * s⁻¹ ^ 2 := by
    have h1 : s ^ (ν - 1) = s ^ (ν - 1 - 1) * s := by
      rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
    calc
      s ^ (ν - 1 - 1) = (s ^ (ν - 1 - 1) * s) * s⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
      _ = s ^ (ν - 1) * s⁻¹ := by rw [← h1]
      _ = (s ^ ν * s⁻¹) * s⁻¹ := by rw [hs_sub1]
      _ = s ^ ν * s⁻¹ ^ 2 := by ring
  have hs_add1 : s ^ (ν + 1) = s ^ ν * s := Real.rpow_add_one hs.ne' ν
  have hs_add1_sub : s ^ (ν + 1 - 1) = s ^ ν := by rw [add_sub_cancel_right]
  have htrig : c ^ 2 = 1 - s ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hode := congrArg (Polynomial.eval c) (Polynomial.gegenbauerPoly_ode ℝ ν k)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_zero] at hode
  have hP'' : s ^ 2 * P.derivative.derivative.eval c =
      (2 * ν + 1) * c * P.derivative.eval c - (k : ℝ) * ((k : ℝ) + 2 * ν) * P.eval c := by
    linear_combination hode + P.derivative.derivative.eval c * htrig
  have hquad : (1 / 2 : ℝ) * ν * (ν - 1) * Real.pi ^ 2 = μ := spectralParam_mul_sub_one hμ
  rw [cscOperator_apply, halfSchrodingerOp_apply, cscPotential_apply, spectralEigenfun_apply]
  change (1 / 2 : ℝ) * deriv (deriv (spectralEigenfun μ k)) x -
      μ * s⁻¹ ^ 2 * (C₀ * s ^ ν * P.eval c) =
    -(1 / 2 : ℝ) * Real.pi ^ 2 * (ν + (k : ℝ)) ^ 2 * (C₀ * s ^ ν * P.eval c)
  rw [hd2, hs_sub1, hs_sub2, hs_add1, hs_add1_sub]
  have halg :
      (1 / 2 : ℝ) *
        (C₀ *
          (((-Real.pi * s) * (ν * Real.pi) * (s ^ ν * s⁻¹) +
            (ν * Real.pi * c) * ((ν - 1) * Real.pi * c * (s ^ ν * s⁻¹ ^ 2))) * P.eval c +
            (ν * Real.pi * c * (s ^ ν * s⁻¹)) * (P.derivative.eval c * (-Real.pi * s)) -
            (((ν + 1) * Real.pi * c * s ^ ν) * Real.pi * P.derivative.eval c +
              (Real.pi * (s ^ ν * s)) * (P.derivative.derivative.eval c * (-Real.pi * s))))) =
      (1 / 2 : ℝ) * C₀ * s ^ ν * Real.pi ^ 2 *
        (s ^ 2 * P.derivative.derivative.eval c - (2 * ν + 1) * c * P.derivative.eval c +
          (-ν + ν * (ν - 1) * c ^ 2 * s⁻¹ ^ 2) * P.eval c) := by
    field_simp [hs.ne']
    ring
  rw [halg, hP'', htrig]
  have hfin :
      (1 / 2 : ℝ) * C₀ * s ^ ν * Real.pi ^ 2 *
        ((2 * ν + 1) * c * P.derivative.eval c - (k : ℝ) * ((k : ℝ) + 2 * ν) * P.eval c -
          (2 * ν + 1) * c * P.derivative.eval c +
          (-ν + ν * (ν - 1) * (1 - s ^ 2) * s⁻¹ ^ 2) * P.eval c) -
      ((1 / 2 : ℝ) * ν * (ν - 1) * Real.pi ^ 2) * s⁻¹ ^ 2 * (C₀ * s ^ ν * P.eval c) =
      -(1 / 2 : ℝ) * Real.pi ^ 2 * (ν + (k : ℝ)) ^ 2 * (C₀ * s ^ ν * P.eval c) := by
    field_simp [hs.ne']
    ring
  rw [← hquad]
  exact hfin

private lemma integral_spectralEigenfun_mul_eq_polar (μ : ℝ) (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, spectralEigenfun μ k x * spectralEigenfun μ l x =
      ((2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ)) ^ 2 * Real.pi⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * spectralParam μ) *
          (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos θ) *
          (Polynomial.gegenbauerPoly ℝ (spectralParam μ) l).eval (Real.cos θ) := by
  set ν : ℝ := spectralParam μ
  set C₀ : ℝ := (2 : ℝ) ^ (ν - 1) * Real.Gamma ν
  have hcongr :
      ∫ x in (0 : ℝ)..1, spectralEigenfun μ k x * spectralEigenfun μ l x =
        ∫ x in (0 : ℝ)..1, C₀ ^ 2 *
          ((Real.sin (Real.pi * x)) ^ (2 * ν) *
            (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) *
            (Polynomial.gegenbauerPoly ℝ ν l).eval (Real.cos (Real.pi * x))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx_oo
    have hrpow : (Real.sin (Real.pi * x)) ^ ν * (Real.sin (Real.pi * x)) ^ ν =
        (Real.sin (Real.pi * x)) ^ (2 * ν) := by
      rw [← Real.rpow_add hsin, two_mul]
    simp only [spectralEigenfun_apply]
    calc
      C₀ * (Real.sin (Real.pi * x)) ^ ν *
          (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) *
          (C₀ * (Real.sin (Real.pi * x)) ^ ν *
            (Polynomial.gegenbauerPoly ℝ ν l).eval (Real.cos (Real.pi * x)))
        = C₀ ^ 2 * (((Real.sin (Real.pi * x)) ^ ν * (Real.sin (Real.pi * x)) ^ ν) *
            (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) *
            (Polynomial.gegenbauerPoly ℝ ν l).eval (Real.cos (Real.pi * x))) := by ring
      _ = C₀ ^ 2 * ((Real.sin (Real.pi * x)) ^ (2 * ν) *
            (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) *
            (Polynomial.gegenbauerPoly ℝ ν l).eval (Real.cos (Real.pi * x))) := by rw [hrpow]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ (Real.sin θ) ^ (2 * ν) *
      (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos θ) *
      (Polynomial.gegenbauerPoly ℝ ν l).eval (Real.cos θ)) Real.pi_ne_zero
    (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [hsub]
  ring

/-- **Proposition 2 (`L^2(0, 1)` orthogonality)**: for `0 ≤ μ` and `k ≠ l`,
`∫_0^1 f_k^{(μ)}(x) f_l^{(μ)}(x) dx = 0`. -/
theorem integral_spectralEigenfun_mul_eq_zero {μ : ℝ} (hμ : 0 ≤ μ) {k l : ℕ} (hkl : k ≠ l) :
    ∫ x in (0 : ℝ)..1, spectralEigenfun μ k x * spectralEigenfun μ l x = 0 := by
  rw [integral_spectralEigenfun_mul_eq_polar,
    Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero (spectralParam_pos hμ) hkl,
    mul_zero]

/-- **Proposition 2 (`L^2(0, 1)` squared norm)**: for `0 ≤ μ` and `k : ℕ`,
`∫_0^1 (f_k^{(μ)}(x))^2 dx = Γ(2ν + k) / (2 (ν + k) k!)`. -/
theorem integral_spectralEigenfun_sq {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (spectralEigenfun μ k x) ^ 2 =
      Real.Gamma (2 * spectralParam μ + (k : ℝ)) /
        (2 * (spectralParam μ + (k : ℝ)) * (k.factorial : ℝ)) := by
  set ν : ℝ := spectralParam μ
  have hν : 0 < ν := spectralParam_pos hμ
  have hsq_eq : (fun x : ℝ ↦ (spectralEigenfun μ k x) ^ 2) =
      fun x : ℝ ↦ spectralEigenfun μ k x * spectralEigenfun μ k x := funext fun _ ↦ sq _
  rw [hsq_eq, integral_spectralEigenfun_mul_eq_polar]
  have hsq_pol :
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * ν) *
        (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos θ) *
        (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ (2 * ν) *
        ((Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos θ)) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hsq_pol, Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq hν k]
  have h2pow : ((2 : ℝ) ^ (ν - 1)) ^ 2 * (2 : ℝ) ^ (1 - 2 * ν) = 2⁻¹ := by
    rw [sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show ν - 1 + (ν - 1) + (1 - 2 * ν) = -1 by ring, Real.rpow_neg zero_le_two, Real.rpow_one]
  have hΓ2 : (Real.Gamma ν) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_pos_of_pos hν).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hνk : ν + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show (k : ℝ) + 2 * ν = 2 * ν + (k : ℝ) by ring,
    show (k : ℝ) + ν = ν + (k : ℝ) by ring,
    show ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) ^ 2 * Real.pi⁻¹ *
        (Real.pi * (2 : ℝ) ^ (1 - 2 * ν) * Real.Gamma (2 * ν + (k : ℝ)) /
          ((k.factorial : ℝ) * (ν + (k : ℝ)) * (Real.Gamma ν) ^ 2)) =
      (((2 : ℝ) ^ (ν - 1)) ^ 2 * (2 : ℝ) ^ (1 - 2 * ν)) * (Real.pi⁻¹ * Real.pi) *
        ((Real.Gamma ν) ^ 2 / (Real.Gamma ν) ^ 2) *
        (Real.Gamma (2 * ν + (k : ℝ)) / ((k.factorial : ℝ) * (ν + (k : ℝ)))) by
      field_simp [hΓ2, hpi, hkf, hνk],
    h2pow, inv_mul_cancel₀ hpi, div_self hΓ2]
  field_simp [hkf, hνk]

/-- Strict positivity of `∫_0^1 (f_k^{(μ)}(x))^2 dx` for `0 ≤ μ` and `k : ℕ`. -/
theorem integral_spectralEigenfun_sq_pos {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    0 < ∫ x in (0 : ℝ)..1, (spectralEigenfun μ k x) ^ 2 := by
  rw [integral_spectralEigenfun_sq hμ k]
  have hν : 0 < spectralParam μ := spectralParam_pos hμ
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    (mul_pos (mul_pos two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (Nat.cast_pos.mpr k.factorial_pos))

private lemma rpow_sin_pi_le_one {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |(Real.sin (Real.pi * x)) ^ ν| ≤ 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  rw [abs_of_pos (Real.rpow_pos_of_pos hsin_pos _)]
  exact Real.rpow_le_one hsin_pos.le (Real.sin_le_one _) hν

/-- Membership `MemLp (spectralEigenfun μ k) 2 (volume.restrict (Ioo 0 1))` for `0 ≤ μ`. -/
theorem memLp_spectralEigenfun {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    MemLp (spectralEigenfun μ k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  set ν : ℝ := spectralParam μ
  have hν : 0 < ν := spectralParam_pos hμ
  let C : ℝ := (2 : ℝ) ^ (ν - 1) * Real.Gamma ν *
    (Polynomial.gegenbauerPoly ℝ ν k).eval 1
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖spectralEigenfun μ k x‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs, spectralEigenfun_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos two_pos _), abs_of_pos (Real.Gamma_pos_of_pos hν)]
    have h1 := rpow_sin_pi_le_one hν.le hx
    have h2 := Polynomial.abs_gegenbauerPoly_eval_cos_le hν k (Real.pi * x)
    have hconst : 0 ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν := by positivity
    calc
      (2 : ℝ) ^ (ν - 1) * Real.Gamma ν * |(Real.sin (Real.pi * x)) ^ ν| *
          |(Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x))|
        ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν * 1 * ((Polynomial.gegenbauerPoly ℝ ν k).eval 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hconst) h2 (abs_nonneg _)
            (mul_nonneg hconst zero_le_one)
      _ = C := by simp [C]
  exact MemLp.of_bound
    ((contDiffOn_spectralEigenfun μ k).continuousOn.aestronglyMeasurable measurableSet_Ioo) C hae

/-- The `k`-th eigenfunction `f_k^{(μ)}` viewed as an element of `L^2((0, 1), dx)`. -/
@[expose] noncomputable def spectralEigenfunLp (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_spectralEigenfun hμ k).toLp (spectralEigenfun μ k)

/-- Definitional formula for `Papers.arxiv_2501_11092.spectralEigenfunLp`. -/
theorem spectralEigenfunLp_def (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    spectralEigenfunLp μ hμ k = (memLp_spectralEigenfun hμ k).toLp (spectralEigenfun μ k) := rfl

/-- Almost-everywhere equality
`(spectralEigenfunLp μ hμ k : ℝ → ℝ) =ᵐ[...] spectralEigenfun μ k`. -/
theorem spectralEigenfunLp_ae_eq (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    (spectralEigenfunLp μ hμ k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      spectralEigenfun μ k :=
  (memLp_spectralEigenfun hμ k).coeFn_toLp

/-- Inner product of `spectralEigenfunLp μ hμ k` and `spectralEigenfunLp μ hμ l` in
`L^2((0, 1))`. -/
theorem inner_spectralEigenfunLp_eq_integral (μ : ℝ) (hμ : 0 ≤ μ) (k l : ℕ) :
    ⟪spectralEigenfunLp μ hμ k, spectralEigenfunLp μ hμ l⟫_ℝ =
      ∫ x in (0 : ℝ)..1, spectralEigenfun μ k x * spectralEigenfun μ l x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [spectralEigenfunLp_ae_eq μ hμ k, spectralEigenfunLp_ae_eq μ hμ l] with x hxk hxl
  simp [hxk, hxl, mul_comm]

/-- Orthogonality of distinct eigenfunctions `spectralEigenfunLp μ hμ k` and
`spectralEigenfunLp μ hμ l` in `L^2((0, 1))` for `0 ≤ μ` and `k ≠ l`. -/
theorem inner_spectralEigenfunLp_eq_zero {μ : ℝ} (hμ : 0 ≤ μ) {k l : ℕ} (hkl : k ≠ l) :
    ⟪spectralEigenfunLp μ hμ k, spectralEigenfunLp μ hμ l⟫_ℝ = 0 := by
  rw [inner_spectralEigenfunLp_eq_integral, integral_spectralEigenfun_mul_eq_zero hμ hkl]

/-- Squared `L^2((0, 1))` norm of `spectralEigenfunLp μ hμ k`. -/
theorem norm_sq_spectralEigenfunLp (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    ‖spectralEigenfunLp μ hμ k‖ ^ 2 =
      Real.Gamma (2 * spectralParam μ + (k : ℝ)) /
        (2 * (spectralParam μ + (k : ℝ)) * (k.factorial : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, inner_spectralEigenfunLp_eq_integral,
    ← integral_spectralEigenfun_sq hμ k]
  congr 1 with x
  ring

/-- Positivity `0 < ‖spectralEigenfunLp μ hμ k‖` in `L^2((0, 1))`. -/
theorem norm_spectralEigenfunLp_pos (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    0 < ‖spectralEigenfunLp μ hμ k‖ := by
  have hsq : 0 < ‖spectralEigenfunLp μ hμ k‖ ^ 2 := by
    rw [norm_sq_spectralEigenfunLp]
    have hν : 0 < spectralParam μ := spectralParam_pos hμ
    exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (mul_pos (mul_pos two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        (Nat.cast_pos.mpr k.factorial_pos))
  by_contra hle
  push Not at hle
  have h0 : ‖spectralEigenfunLp μ hμ k‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [h0] at hsq
  norm_num at hsq

/-- Nonvanishing `spectralEigenfunLp μ hμ k ≠ 0` in `L^2((0, 1))`. -/
theorem spectralEigenfunLp_ne_zero (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    spectralEigenfunLp μ hμ k ≠ 0 :=
  norm_ne_zero_iff.mp (norm_spectralEigenfunLp_pos μ hμ k).ne'

/-- Normalized `k`-th eigenfunction `‖f_k^{(μ)}‖⁻¹ • f_k^{(μ)}` in `L^2((0, 1))`. -/
@[expose] noncomputable def spectralEigenbasisVec (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ‖spectralEigenfunLp μ hμ k‖⁻¹ • spectralEigenfunLp μ hμ k

/-- Definitional formula for `Papers.arxiv_2501_11092.spectralEigenbasisVec`. -/
theorem spectralEigenbasisVec_def (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    spectralEigenbasisVec μ hμ k =
      ‖spectralEigenfunLp μ hμ k‖⁻¹ • spectralEigenfunLp μ hμ k := rfl

@[simp, grind =]
theorem spectralEigenbasisVec_apply (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    spectralEigenbasisVec μ hμ k =
      ‖spectralEigenfunLp μ hμ k‖⁻¹ • spectralEigenfunLp μ hμ k := rfl

/-- Orthonormality of `{spectralEigenbasisVec μ hμ k}_{k : ℕ}` in `L^2((0, 1))`. -/
theorem orthonormal_spectralEigenbasisVec {μ : ℝ} (hμ : 0 ≤ μ) :
    Orthonormal ℝ (spectralEigenbasisVec μ hμ) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [spectralEigenbasisVec_apply, spectralEigenbasisVec_apply, inner_smul_left, inner_smul_right]
  split_ifs with hkl
  · subst hkl
    have hne : ‖spectralEigenfunLp μ hμ k‖ ≠ 0 := (norm_spectralEigenfunLp_pos μ hμ k).ne'
    rw [real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    field_simp [hne]
  · rw [inner_spectralEigenfunLp_eq_integral, integral_spectralEigenfun_mul_eq_zero hμ hkl,
      mul_zero, mul_zero]

private lemma integrable_rpow_sin_pi_mul_lp {μ : ℝ} (hμ : 0 ≤ μ)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : ℝ → ℝ) (hφ_bd : ∃ M : ℝ, ∀ x, |φ x| ≤ M)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ * φ x * g x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hg_int : Integrable (fun x : ℝ ↦ g x) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp g).integrable one_le_two
  obtain ⟨M, hM⟩ := hφ_bd
  have hw_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ * φ x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hsin_m : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ((Real.continuous_rpow_const (spectralParam_nonneg hμ)).comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    exact hsin_m.mul hφ_meas
  refine Integrable.bdd_mul (c := M) hg_int hw_meas ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [one_mul] using
    mul_le_mul (rpow_sin_pi_le_one (spectralParam_nonneg hμ) hx) (hM x) (abs_nonneg _)
      zero_le_one

private lemma integral_sum_range_eq_zero {ν_meas : Measure ℝ} (F : ℕ → ℝ → ℝ)
    (hF_int : ∀ j : ℕ, Integrable (F j) ν_meas)
    (hF_zero : ∀ j : ℕ, ∫ x, F j x ∂ν_meas = 0) :
    ∀ m : ℕ, ∫ x, ∑ j ∈ Finset.range m, F j x ∂ν_meas = 0
  | 0 => by simp
  | m + 1 => by
    have hsum : (fun x ↦ ∑ j ∈ Finset.range (m + 1), F j x) =
        fun x ↦ (∑ j ∈ Finset.range m, F j x) + F m x :=
      funext fun _ ↦ Finset.sum_range_succ _ m
    have hint_m : ∀ r : ℕ, Integrable (fun x ↦ ∑ j ∈ Finset.range r, F j x) ν_meas := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have heq : (fun x ↦ ∑ j ∈ Finset.range (r + 1), F j x) =
            fun x ↦ (∑ j ∈ Finset.range r, F j x) + F r x :=
          funext fun _ ↦ Finset.sum_range_succ _ r
        rw [heq]
        exact ih.add (hF_int r)
    rw [hsum, integral_add (hint_m m) (hF_int m), integral_sum_range_eq_zero F hF_int hF_zero m,
      hF_zero m, add_zero]

private lemma integral_rpow_sin_pi_mul_cos_pow_eq_zero {μ : ℝ} (hμ : 0 ≤ μ)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (horth : ∀ k : ℕ,
      ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ *
        (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x)) *
        g x = 0) (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ *
      (Real.cos (Real.pi * x)) ^ n * g x = 0 := by
  let ν : ℝ := spectralParam μ
  have hν : 0 < ν := spectralParam_pos hμ
  let c : ℕ → ℝ := fun j ↦
    (((n - 2 * j : ℕ) : ℝ) + ν) * Real.Gamma ν /
      ((j.factorial : ℝ) * Real.Gamma (ν + (n : ℝ) - (j : ℝ) + 1))
  let F : ℕ → ℝ → ℝ := fun j x ↦
    ((n.factorial : ℝ) / (2 : ℝ) ^ n * c j) *
      ((Real.sin (Real.pi * x)) ^ ν *
        (Polynomial.gegenbauerPoly ℝ ν (n - 2 * j)).eval (Real.cos (Real.pi * x)) * g x)
  have hpow : (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν * (Real.cos (Real.pi * x)) ^ n * g x) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (n / 2 + 1), F j x := by
    ext x
    rw [Polynomial.pow_eq_sum_gegenbauerPoly hν n (Real.cos (Real.pi * x))]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [F, c]
    ring
  rw [hpow]
  refine integral_sum_range_eq_zero F (fun j ↦ ?_) (fun j ↦ ?_) (n / 2 + 1)
  · dsimp only [F]
    exact (integrable_rpow_sin_pi_mul_lp hμ g
      (fun x ↦ (Polynomial.gegenbauerPoly ℝ ν (n - 2 * j)).eval (Real.cos (Real.pi * x)))
      ⟨(Polynomial.gegenbauerPoly ℝ ν (n - 2 * j)).eval 1, fun x ↦
        Polynomial.abs_gegenbauerPoly_eval_cos_le hν (n - 2 * j) (Real.pi * x)⟩
      (((Polynomial.continuous _).comp
        (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable)).const_mul _
  · dsimp only [F]
    rw [integral_const_mul, horth (n - 2 * j), mul_zero]

private lemma integral_rpow_sin_pi_mul_poly_eq_zero {μ : ℝ} (hμ : 0 ≤ μ)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (horth : ∀ k : ℕ,
      ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ *
        (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x)) *
        g x = 0) (P : ℝ[X]) :
    ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ *
      P.eval (Real.cos (Real.pi * x)) * g x = 0 := by
  let ν : ℝ := spectralParam μ
  let F : ℕ → ℝ → ℝ := fun d x ↦
    P.coeff d * ((Real.sin (Real.pi * x)) ^ ν * (Real.cos (Real.pi * x)) ^ d * g x)
  have heq : (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν * P.eval (Real.cos (Real.pi * x)) * g x) =
      fun x : ℝ ↦ ∑ d ∈ Finset.range (P.natDegree + 1), F d x := by
    ext x
    rw [P.eval_eq_sum_range]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ by dsimp only [F]; ring
  rw [heq]
  refine integral_sum_range_eq_zero F (fun d ↦ ?_) (fun d ↦ ?_) (P.natDegree + 1)
  · dsimp only [F]
    exact (integrable_rpow_sin_pi_mul_lp hμ g (fun x ↦ (Real.cos (Real.pi * x)) ^ d)
      ⟨1, fun x ↦ by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)⟩
      (((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).pow d).aestronglyMeasurable)).const_mul _
  · dsimp only [F]
    rw [integral_const_mul, integral_rpow_sin_pi_mul_cos_pow_eq_zero hμ horth d, mul_zero]

private lemma integral_rpow_sin_pi_mul_continuous_eq_zero {μ : ℝ} (hμ : 0 ≤ μ)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (horth : ∀ k : ℕ,
      ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ *
        (Polynomial.gegenbauerPoly ℝ (spectralParam μ) k).eval (Real.cos (Real.pi * x)) *
        g x = 0) (φ : ℝ → ℝ) (hφ : Continuous φ) (hφ_bd : ∃ M : ℝ, ∀ x, |φ x| ≤ M) :
    ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ spectralParam μ * φ x * g x = 0 := by
  let ν : ℝ := spectralParam μ
  have hν : 0 ≤ ν := spectralParam_nonneg hμ
  have hg_int : Integrable (fun x : ℝ ↦ |g x|) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Lp.memLp g).integrable one_le_two).norm
  have hnorm_le : ∀ ε : ℝ, 0 < ε →
      |∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν * φ x * g x| ≤
        ε * ∫ x in Ioo (0 : ℝ) 1, |g x| := by
    intro ε hε
    let ψ : ℝ → ℝ := fun t ↦ φ (Real.arccos t / Real.pi)
    have hψ : ContinuousOn ψ (Icc (-1) 1) :=
      (hφ.comp (Real.continuous_arccos.div_const Real.pi)).continuousOn
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 ψ hψ ε hε
    have hP_int := integral_rpow_sin_pi_mul_poly_eq_zero hμ horth P
    have hφ_int := integrable_rpow_sin_pi_mul_lp hμ g φ hφ_bd hφ.aestronglyMeasurable
    have hP_int' := integrable_rpow_sin_pi_mul_lp hμ g
      (fun x ↦ P.eval (Real.cos (Real.pi * x)))
      ⟨∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d|, fun x ↦ by
        rw [P.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))⟩
      (((Polynomial.continuous P).comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    have hdiff_int : Integrable
        (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν *
          (φ x - P.eval (Real.cos (Real.pi * x))) * g x)
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hφ_int.sub hP_int').congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
    have hsub :
        ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν * φ x * g x =
          ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν *
            (φ x - P.eval (Real.cos (Real.pi * x))) * g x := by
      have heq : (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν *
            (φ x - P.eval (Real.cos (Real.pi * x))) * g x) =
          fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν * φ x * g x -
            (Real.sin (Real.pi * x)) ^ ν * P.eval (Real.cos (Real.pi * x)) * g x := by
        ext x; ring
      rw [heq, integral_sub hφ_int hP_int', hP_int, sub_zero]
    rw [hsub]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hdiff_int.norm (hg_int.const_mul ε) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hcos_mem : Real.cos (Real.pi * x) ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _
    have harccos : ψ (Real.cos (Real.pi * x)) = φ x := by
      dsimp only [ψ]
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hx.1.le) (by nlinarith [Real.pi_pos, hx.2]),
        mul_div_cancel_left₀ _ Real.pi_ne_zero]
    have hdiff : |φ x - P.eval (Real.cos (Real.pi * x))| ≤ ε := by
      rw [abs_sub_comm, ← harccos]
      exact (hP (Real.cos (Real.pi * x)) hcos_mem).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |(Real.sin (Real.pi * x)) ^ ν| * |φ x - P.eval (Real.cos (Real.pi * x))| * |g x|
        ≤ 1 * ε * |g x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (rpow_sin_pi_le_one hν hx) hdiff (abs_nonneg _) zero_le_one)
            (abs_nonneg _)
      _ = ε * |g x| := by ring
  have habs_le : |∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν * φ x * g x| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let C : ℝ := ∫ x in Ioo (0 : ℝ) 1, |g x|
    have hC : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have hε : 0 < δ / (C + 1) := div_pos hδ (by linarith)
    calc
      |∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν * φ x * g x|
        ≤ (δ / (C + 1)) * C := hnorm_le (δ / (C + 1)) hε
      _ ≤ 0 + δ := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  exact abs_nonpos_iff.mp habs_le

private lemma memLp_indicator_rpow_sin_pi_mul {μ : ℝ} (hμ : 0 ≤ μ)
    (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp ((Ioo (0 : ℝ) 1).indicator (fun x ↦ (Real.sin (Real.pi * x)) ^ spectralParam μ * g x))
      2 volume := by
  let ν : ℝ := spectralParam μ
  have hν : 0 ≤ ν := spectralParam_nonneg hμ
  have hw_meas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Real.continuous_rpow_const hν).comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hrest : MemLp (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν * g x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (Lp.memLp g).norm.mono' (hw_meas.mul (Lp.aestronglyMeasurable g)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (rpow_sin_pi_le_one hν hx)
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hrest

/-- **Proposition 2 (completeness in `L^2(0, 1)`)**: the orthogonal complement of the span of
`{spectralEigenbasisVec μ hμ k}_{k : ℕ}` in `L^2((0, 1), dx)` is `⊥`. -/
theorem orthogonal_span_spectralEigenbasisVec_eq_bot {μ : ℝ} (hμ : 0 ≤ μ) :
    (Submodule.span ℝ (Set.range (spectralEigenbasisVec μ hμ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  let ν : ℝ := spectralParam μ
  have hν : 0 < ν := spectralParam_pos hμ
  have horth_vec : ∀ k : ℕ, ⟪spectralEigenbasisVec μ hμ k, g⟫_ℝ = 0 := fun k ↦
    (Submodule.mem_orthogonal _ g).mp hg (spectralEigenbasisVec μ hμ k)
      (Submodule.subset_span ⟨k, rfl⟩)
  have horth : ∀ k : ℕ,
      ∫ x in Ioo (0 : ℝ) 1, (Real.sin (Real.pi * x)) ^ ν *
        (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) * g x = 0 := by
    intro k
    have hk1 := horth_vec k
    rw [spectralEigenbasisVec_apply, inner_smul_left] at hk1
    have hnorm_ne : ‖spectralEigenfunLp μ hμ k‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_spectralEigenfunLp_pos μ hμ k).ne'
    have hk2 : ⟪spectralEigenfunLp μ hμ k, g⟫_ℝ = 0 := (mul_eq_zero.mp hk1).resolve_left hnorm_ne
    rw [L2.inner_def] at hk2
    have hcongr :
        ∫ x in Ioo (0 : ℝ) 1, (spectralEigenfunLp μ hμ k : ℝ → ℝ) x * g x =
          ∫ x in Ioo (0 : ℝ) 1, ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) *
            ((Real.sin (Real.pi * x)) ^ ν *
              (Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x)) * g x) := by
      refine integral_congr_ae ?_
      filter_upwards [spectralEigenfunLp_ae_eq μ hμ k] with x hxk
      rw [hxk, spectralEigenfun_apply]
      ring
    simp only [RCLike.inner_apply, conj_trivial] at hk2
    have hk3 : ∫ x in Ioo (0 : ℝ) 1, (spectralEigenfunLp μ hμ k : ℝ → ℝ) x * g x = 0 := by
      simpa [mul_comm] using hk2
    rw [hcongr, integral_const_mul] at hk3
    have hC0 : (2 : ℝ) ^ (ν - 1) * Real.Gamma ν ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos hν)).ne'
    exact (mul_eq_zero.mp hk3).resolve_left hC0
  let h : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun x ↦ (Real.sin (Real.pi * x)) ^ ν * g x)
  have hh_mem : MemLp h 2 volume := memLp_indicator_rpow_sin_pi_mul hμ g
  let H : Lp ℝ 2 volume := hh_mem.toLp h
  have hH_norm_le : ∀ ε : ℝ, 0 < ε → ‖H‖ ^ 2 ≤ ‖H‖ * ε := by
    intro ε hε
    have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨φ, hφ_supp, heLp, hφ_cont, hφ_mem⟩ :=
      hh_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε'
    let Φ : Lp ℝ 2 volume := hφ_mem.toLp φ
    have hΦ_norm : ‖H - Φ‖ ≤ ε := by
      have hae_sub : ((H - Φ : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] h - φ :=
        (Lp.coeFn_sub H Φ).trans (hh_mem.coeFn_toLp.sub hφ_mem.coeFn_toLp)
      rw [Lp.norm_def, eLpNorm_congr_ae hae_sub]
      calc
        (eLpNorm (h - φ) 2 volume).toReal ≤ (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
        _ = ε := ENNReal.toReal_ofReal hε.le
    have hinner_zero : ⟪H, Φ⟫_ℝ = 0 := by
      simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
      have hae_mul : (fun x : ℝ ↦ (Φ : ℝ → ℝ) x * (H : ℝ → ℝ) x) =ᵐ[volume]
          (Ioo (0 : ℝ) 1).indicator
            (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ ν * φ x * g x) := by
        filter_upwards [hh_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with x hxH hxΦ
        rw [hxH, hxΦ]
        dsimp only [h]
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · simp only [hx, indicator_of_mem]; ring
        · simp [hx]
      rw [integral_congr_ae hae_mul, integral_indicator measurableSet_Ioo]
      obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
      exact integral_rpow_sin_pi_mul_continuous_eq_zero hμ horth φ hφ_cont
        ⟨M, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩
    calc
      ‖H‖ ^ 2 = ⟪H, H⟫_ℝ := (real_inner_self_eq_norm_sq H).symm
      _ = ⟪H, H - Φ⟫_ℝ := by rw [inner_sub_right, hinner_zero, sub_zero]
      _ ≤ ‖H‖ * ‖H - Φ‖ := real_inner_le_norm H (H - Φ)
      _ ≤ ‖H‖ * ε := mul_le_mul_of_nonneg_left hΦ_norm (norm_nonneg H)
  have hH_sq_le : ‖H‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hε : 0 < δ / (‖H‖ + 1) := div_pos hδ (by linarith [norm_nonneg H])
    calc
      ‖H‖ ^ 2 ≤ ‖H‖ * (δ / (‖H‖ + 1)) := hH_norm_le _ hε
      _ ≤ 0 + δ := by
        rw [zero_add, mul_div_assoc', div_le_iff₀ (by linarith [norm_nonneg H])]
        nlinarith [norm_nonneg H]
  have hH_zero : H = 0 := by
    have h0 : ‖H‖ = 0 := by nlinarith [norm_nonneg H]
    exact norm_eq_zero.mp h0
  have hh_ae : h =ᵐ[volume] 0 := by
    have hz : ((0 : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] 0 := Lp.coeFn_zero ℝ 2 volume
    rw [← hH_zero] at hz
    exact hh_mem.coeFn_toLp.symm.trans hz
  rw [Lp.ext_iff]
  have hg_zero_fn : ((0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  refine (EventuallyEq.trans ?_ hg_zero_fn.symm)
  have hh_ae_rest : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), h x = 0 :=
    ae_restrict_of_ae hh_ae
  rw [ae_restrict_iff' measurableSet_Ioo] at hh_ae_rest
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hh_ae_rest] with x hx_h hx
  simp only [h, hx, indicator_of_mem, mul_eq_zero] at hx_h
  exact (hx_h trivial).resolve_left (Real.rpow_pos_of_pos (sin_pi_mul_pos hx) _).ne'

/-- **Proposition 2 (Hilbert basis)**: for every `0 ≤ μ`, the normalized eigenfunctions
`{spectralEigenbasisVec μ hμ k}_{k : ℕ}` form a complete orthonormal Hilbert basis of
`L^2((0, 1), dx)`. -/
noncomputable def spectralHilbertBasis (μ : ℝ) (hμ : 0 ≤ μ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_spectralEigenbasisVec hμ)
    (orthogonal_span_spectralEigenbasisVec_eq_bot hμ)

@[simp, grind =]
theorem spectralHilbertBasis_apply (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) :
    spectralHilbertBasis μ hμ k = spectralEigenbasisVec μ hμ k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_spectralEigenbasisVec hμ)
    (orthogonal_span_spectralEigenbasisVec_eq_bot hμ)) k

/-! ### 4. Remark 1: Transition Density Kernel Expansion -/

/-- The spectral series expansion `\eqref{eqn:p_txy}` of the transition probability density
`p_t(x, y)` of Brownian motion on `(0, 1)` killed at rate `μ csc^2(π x)`. -/
@[expose] noncomputable def killedBrownianKernel (μ t x y : ℝ) : ℝ :=
  ∑' k : ℕ,
    Real.exp (-(Real.pi ^ 2 * t / 2) * (spectralParam μ + (k : ℝ)) ^ 2) *
      spectralEigenfun μ k x * spectralEigenfun μ k y *
      (2 * (spectralParam μ + (k : ℝ)) * (k.factorial : ℝ) /
        Real.Gamma (2 * spectralParam μ + (k : ℝ)))

/-- Definitional formula for `Papers.arxiv_2501_11092.killedBrownianKernel`. -/
theorem killedBrownianKernel_def (μ t x y : ℝ) :
    killedBrownianKernel μ t x y =
      ∑' k : ℕ,
        Real.exp (-(Real.pi ^ 2 * t / 2) * (spectralParam μ + (k : ℝ)) ^ 2) *
          spectralEigenfun μ k x * spectralEigenfun μ k y *
          (2 * (spectralParam μ + (k : ℝ)) * (k.factorial : ℝ) /
            Real.Gamma (2 * spectralParam μ + (k : ℝ))) := rfl

private lemma gamma_add_two_mul_div_factorial_le {ν : ℝ} (hν : 1 ≤ ν) :
    ∀ k : ℕ, Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ) ≤
      Real.Gamma (2 * ν) * (2 * ν) ^ k
  | 0 => by simp
  | k + 1 => by
    have hpos : 0 < (k : ℝ) + 2 * ν := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hΓ : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * ν) =
        ((k : ℝ) + 2 * ν) * Real.Gamma ((k : ℝ) + 2 * ν) := by
      rw [show ((k + 1 : ℕ) : ℝ) + 2 * ν = ((k : ℝ) + 2 * ν) + 1 by push_cast; ring,
        Real.Gamma_add_one hpos.ne']
    have hratio : ((k : ℝ) + 2 * ν) / ((k : ℝ) + 1) ≤ 2 * ν := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hrew : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * ν) / ((k + 1).factorial : ℝ) =
        ((k : ℝ) + 2 * ν) / ((k : ℝ) + 1) * (Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ)) := by
      rw [hΓ, hfac]
      field_simp [hk1, hkf]
    rw [hrew]
    calc
      ((k : ℝ) + 2 * ν) / ((k : ℝ) + 1) * (Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ))
        ≤ (2 * ν) * (Real.Gamma (2 * ν) * (2 * ν) ^ k) :=
          mul_le_mul hratio (gamma_add_two_mul_div_factorial_le hν k)
            (div_nonneg (Real.Gamma_pos_of_pos hpos).le (Nat.cast_nonneg _)) (by linarith)
      _ = Real.Gamma (2 * ν) * (2 * ν) ^ (k + 1) := by rw [pow_succ]; ring

private lemma abs_spectralEigenfun_le {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |spectralEigenfun μ k x| ≤
      (2 : ℝ) ^ (spectralParam μ - 1) * Real.Gamma (spectralParam μ) *
        (Real.Gamma ((k : ℝ) + 2 * spectralParam μ) /
          ((k.factorial : ℝ) * Real.Gamma (2 * spectralParam μ))) := by
  set ν : ℝ := spectralParam μ
  have hν : 0 < ν := spectralParam_pos hμ
  rw [spectralEigenfun_apply, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos two_pos _), abs_of_pos (Real.Gamma_pos_of_pos hν),
    ← Polynomial.eval_one_gegenbauerPoly_eq_gamma hν k]
  have h1 := rpow_sin_pi_le_one hν.le hx
  have h2 := Polynomial.abs_gegenbauerPoly_eval_cos_le hν k (Real.pi * x)
  have hconst : 0 ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν := by positivity
  calc
    (2 : ℝ) ^ (ν - 1) * Real.Gamma ν * |(Real.sin (Real.pi * x)) ^ ν| *
        |(Polynomial.gegenbauerPoly ℝ ν k).eval (Real.cos (Real.pi * x))|
      ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν * 1 * (Polynomial.gegenbauerPoly ℝ ν k).eval 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hconst) h2 (abs_nonneg _)
          (mul_nonneg hconst zero_le_one)
    _ = (2 : ℝ) ^ (ν - 1) * Real.Gamma ν * (Polynomial.gegenbauerPoly ℝ ν k).eval 1 := by ring

/-- **Remark 1 (pointwise convergence of `p_t(x, y)`)**: for all `0 ≤ μ`, `0 < t`, and
`x, y ∈ (0, 1)`, the spectral expansion `\eqref{eqn:p_txy}` is summable. -/
theorem summable_killedBrownianKernel {μ t x y : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Summable fun k : ℕ ↦
      Real.exp (-(Real.pi ^ 2 * t / 2) * (spectralParam μ + (k : ℝ)) ^ 2) *
        spectralEigenfun μ k x * spectralEigenfun μ k y *
        (2 * (spectralParam μ + (k : ℝ)) * (k.factorial : ℝ) /
          Real.Gamma (2 * spectralParam μ + (k : ℝ))) := by
  set ν : ℝ := spectralParam μ
  have hν1 : 1 ≤ ν := one_le_spectralParam hμ
  have hν : 0 < ν := spectralParam_pos hμ
  set α : ℝ := Real.pi ^ 2 * t / 2
  have hα : 0 < α := by positivity
  set C₀ : ℝ := (2 : ℝ) ^ (ν - 1) * Real.Gamma ν
  set C₁ : ℝ := 2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * Real.Gamma (2 * ν) * ν
  have hC₁ : 0 ≤ C₁ := by positivity
  have hbound : ∀ k : ℕ,
      ‖Real.exp (-α * (ν + (k : ℝ)) ^ 2) * spectralEigenfun μ k x * spectralEigenfun μ k y *
        (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ)))‖ ≤
        C₁ * (Real.exp (-α * (k : ℝ) ^ 2) * (4 * ν) ^ k) := by
    intro k
    have hΓ2ν : Real.Gamma (2 * ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓk : Real.Gamma (2 * ν + (k : ℝ)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hwt_nonneg : 0 ≤ 2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ)) := by
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hwt_nonneg]
    have hfx := abs_spectralEigenfun_le hμ k hx
    have hfy := abs_spectralEigenfun_le hμ k hy
    have hexp : Real.exp (-α * (ν + (k : ℝ)) ^ 2) ≤ Real.exp (-α * (k : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq_le : (k : ℝ) ^ 2 ≤ (ν + (k : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have hfac_bound := gamma_add_two_mul_div_factorial_le hν1 k
    have hlin_bound : ν + (k : ℝ) ≤ ν * (2 : ℝ) ^ k := by
      have hk2 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k))
      nlinarith
    have hprod_eigen :
        |spectralEigenfun μ k x| * |spectralEigenfun μ k y| *
          (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ))) ≤
          2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * (ν + (k : ℝ)) *
            (Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ)) := by
      have hnonneg_x : 0 ≤ C₀ * (Real.Gamma ((k : ℝ) + 2 * ν) /
          ((k.factorial : ℝ) * Real.Gamma (2 * ν))) := by positivity
      calc
        |spectralEigenfun μ k x| * |spectralEigenfun μ k y| *
            (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ)))
          ≤ (C₀ * (Real.Gamma ((k : ℝ) + 2 * ν) / ((k.factorial : ℝ) * Real.Gamma (2 * ν)))) *
              (C₀ * (Real.Gamma ((k : ℝ) + 2 * ν) / ((k.factorial : ℝ) * Real.Gamma (2 * ν)))) *
              (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hfx hfy (abs_nonneg _) hnonneg_x) hwt_nonneg
        _ = 2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * (ν + (k : ℝ)) *
              (Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ)) := by
            rw [show (k : ℝ) + 2 * ν = 2 * ν + (k : ℝ) by ring]
            field_simp [hΓ2ν, hΓk, hkf]
    calc
      Real.exp (-α * (ν + (k : ℝ)) ^ 2) * |spectralEigenfun μ k x| * |spectralEigenfun μ k y| *
          (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ)))
        = Real.exp (-α * (ν + (k : ℝ)) ^ 2) *
            (|spectralEigenfun μ k x| * |spectralEigenfun μ k y| *
              (2 * (ν + (k : ℝ)) * (k.factorial : ℝ) / Real.Gamma (2 * ν + (k : ℝ)))) := by ring
      _ ≤ Real.exp (-α * (k : ℝ) ^ 2) *
            (2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * (ν + (k : ℝ)) *
              (Real.Gamma ((k : ℝ) + 2 * ν) / (k.factorial : ℝ))) :=
          mul_le_mul hexp hprod_eigen (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (-α * (k : ℝ) ^ 2) *
            (2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * (ν * (2 : ℝ) ^ k) *
              (Real.Gamma (2 * ν) * (2 * ν) ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hlin_bound (by positivity))
            hfac_bound
            (div_nonneg (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
              (Nat.cast_nonneg _))
            (by positivity)
      _ = C₁ * (Real.exp (-α * (k : ℝ) ^ 2) * (4 * ν) ^ k) := by
          have h4 : (2 : ℝ) ^ k * (2 * ν) ^ k = (4 * ν) ^ k := by
            rw [← mul_pow]; ring_nf
          dsimp only [C₁]
          calc
            Real.exp (-α * (k : ℝ) ^ 2) *
                (2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * (ν * (2 : ℝ) ^ k) *
                  (Real.Gamma (2 * ν) * (2 * ν) ^ k))
              = 2 * (C₀ / Real.Gamma (2 * ν)) ^ 2 * Real.Gamma (2 * ν) * ν *
                  (Real.exp (-α * (k : ℝ) ^ 2) * ((2 : ℝ) ^ k * (2 * ν) ^ k)) := by ring
            _ = _ := by rw [h4]
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (Real.log (8 * ν) / α)
  have hgeom : Summable fun m : ℕ ↦ C₁ * (1 / 2 : ℝ) ^ (m + K₀) :=
    Summable.mul_left C₁
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective K₀))
  have htail : Summable fun m : ℕ ↦ C₁ * (Real.exp (-α * ((m + K₀ : ℕ) : ℝ) ^ 2) *
      (4 * ν) ^ (m + K₀)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hgeom
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have hk_ge : (K₀ : ℝ) ≤ ((m + K₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K₀ m
    have hlog_le : Real.log (8 * ν) ≤ α * ((m + K₀ : ℕ) : ℝ) := by
      have h1 : Real.log (8 * ν) ≤ (K₀ : ℝ) * α := ((div_lt_iff₀ hα).mp hK₀).le
      nlinarith
    have hexp_k : Real.exp (-α * ((m + K₀ : ℕ) : ℝ) ^ 2) ≤ ((8 * ν)⁻¹) ^ (m + K₀) := by
      have harg : -α * ((m + K₀ : ℕ) : ℝ) ^ 2 ≤ -(((m + K₀ : ℕ) : ℝ) * Real.log (8 * ν)) := by
        have hm_nonneg : (0 : ℝ) ≤ ((m + K₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc
        Real.exp (-α * ((m + K₀ : ℕ) : ℝ) ^ 2)
          ≤ Real.exp (-(((m + K₀ : ℕ) : ℝ) * Real.log (8 * ν))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-Real.log (8 * ν))) ^ (m + K₀) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        _ = ((8 * ν)⁻¹) ^ (m + K₀) := by
          rw [Real.exp_neg, Real.exp_log (by linarith)]
    calc
      Real.exp (-α * ((m + K₀ : ℕ) : ℝ) ^ 2) * (4 * ν) ^ (m + K₀)
        ≤ ((8 * ν)⁻¹) ^ (m + K₀) * (4 * ν) ^ (m + K₀) :=
          mul_le_mul_of_nonneg_right hexp_k (by positivity)
      _ = ((8 * ν)⁻¹ * (4 * ν)) ^ (m + K₀) := by rw [← mul_pow]
      _ = (1 / 2 : ℝ) ^ (m + K₀) := by
          congr 1; field_simp [hν.ne']; ring
  have hdom : Summable fun k : ℕ ↦ C₁ * (Real.exp (-α * (k : ℝ) ^ 2) * (4 * ν) ^ k) :=
    (summable_nat_add_iff K₀).mp htail
  exact Summable.of_norm_bounded hdom hbound

end Papers.arxiv_2501_11092
