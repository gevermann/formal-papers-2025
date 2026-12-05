module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07743.DirichletPoisson
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Benchmark Source Functions and Spectral Post-Processing Operators

This module formalizes under standard Lean axioms the five benchmark source functions on the
unit square $\Omega = [0, 1]^2$ and the four phase and spectral post-processing operators from
Section 3 of `arXiv:2506.07743v1`.

## Main declarations

* `Papers.«arxiv-2506.07743».sinusoidalSource`,
  `Papers.«arxiv-2506.07743».exactSinusoidalNegSol`:
  purely sinusoidal source $\sin(k_1 \pi x)\sin(k_2 \pi y)$, smoothness, boundary vanishing,
  Kronecker-delta Fourier sine coefficients, exact Dirichlet Poisson solutions for $k_1, k_2 \ge 1$,
  and finite-truncation recovery.
* `Papers.«arxiv-2506.07743».quarticPolySource`:
  biquadratic polynomial source $x(1 - x)y(1 - y)$, smoothness, boundary vanishing, interior
  positivity, sharp maximum $1 / 16$, exact $L^2([0, 1]^2)$ norm $1 / 30$, closed-form Fourier
  sine coefficients, and $\ell^1$ summability of the spectral solution coefficients.
* `Papers.«arxiv-2506.07743».anisotropicPolyFactor`,
  `Papers.«arxiv-2506.07743».anisotropicSinePolySource`:
  anisotropic polynomial-sine source
  $\sin(k_1 \pi x)\sin(k_2 \pi y)(x^2 + 2xy + 3y^2 - x + 4y + 5)$,
  strict global positive lower bound $13 / 8$ (and $19 / 4$ on $[0, 1]^2$), boundary vanishing,
  coordinate-swap asymmetry, and non-vanishing cross-mode spectral generation.
* `Papers.«arxiv-2506.07743».gaussianSource`,
  `Papers.«arxiv-2506.07743».gaussianPlusSineSource`:
  Gaussian and Gaussian-plus-sinusoidal sources, global positivity, unique unit peak at
  $(x_0, y_0)$, reflection symmetry around $(1/2, 1/2)$, separable 1D-integral coefficient
  factorization, boundary trace, and Fourier-sine superposition.
* `Papers.«arxiv-2506.07743».sinusoidalPostProcess`,
  `Papers.«arxiv-2506.07743».anisotropicPostProcess`,
  `Papers.«arxiv-2506.07743».gaussianPostProcess`,
  `Papers.«arxiv-2506.07743».gaussianSinePostProcess`:
  the four phase and spectral post-processing operators with modulus identities, parity
  reductions, AM-GM upper bounds, and $\ell^2$-norm preservation.

## Source correspondence

* Section 3, line 252: `sinusoidalSource`, `exactSinusoidalNegSol`,
  `spectralReconstruction_sinusoidalSource_eq`.
* Section 3, Eq. (20) (line 274): `sinusoidalPostProcess`, `norm_sinusoidalPostProcess`,
  `re_sinusoidalPostProcess_eq_zero_of_odd`, `sinusoidalPostProcess_of_even`.
* Section 3, line 302: `quarticPolySource`, `rectL2Norm_quarticPolySource`,
  `fourierSineCoeff_quarticPolySource`, `summable_abs_spectralSolutionCoeff_quarticPolySource`,
  `continuous_infiniteSpectralReconstruction_quarticPolySource`,
  `infiniteSpectralReconstruction_quarticPolySource_eq_zero_of_mem_frontier`,
  `tendstoUniformly_spectralReconstruction_quarticPolySource`.
* Section 3, Eq. (21) (lines 318–322): `anisotropicPolyFactor`, `anisotropicSinePolySource`,
  `anisotropicPolyFactor_ge`, `fourierSineCoeff_anisotropicSinePolySource_one_one_ne_zero`.
* Section 3, Eq. (22) (line 324): `anisotropicPostProcess`,
  `anisotropicPostProcess_eq_neg_one_pow`, `norm_anisotropicPostProcess_le`.
* Section 3, Eq. (23) (lines 349–352): `gaussianSource`, `gaussianSource_eq_one_iff`,
  `gaussianSource_half_symm`, `fourierSineCoeff_gaussianSource`.
* Section 3, Eq. (24) (line 355): `gaussianPostProcess`, `norm_gaussianPostProcess`,
  `sum_norm_sq_gaussianPostProcess`.
* Section 3, Eq. (25) (line 368): `gaussianPlusSineSource`,
  `gaussianPlusSineSource_eq_gaussianSource_of_mem_frontier`,
  `fourierSineCoeff_gaussianPlusSineSource`.
* Section 3, Eq. (26) (line 372): `gaussianSinePostProcess`,
  `gaussianSinePostProcess_eq_neg_one_pow`, `norm_gaussianSinePostProcess_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_07743

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped Real Topology Interval

/-! ### 1. Integration and Exponential Helpers -/

private lemma setIntegral_unitSquare_of_sep {g : EuclideanSpace ℝ (Fin 2) → ℝ} {gx gy : ℝ → ℝ}
    (hg : Continuous g) (hsep : ∀ x y, g (point2D x y) = gx x * gy y) :
    ∫ p in rectDomain 1 1, g p = (∫ x in (0 : ℝ)..1, gx x) * (∫ y in (0 : ℝ)..1, gy y) := by
  have hint : IntegrableOn g (rectDomain 1 1) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_rectDomain 1 1)
  rw [setIntegral_rectDomain_eq_intervalIntegral zero_le_one zero_le_one hint]
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, g (point2D x y)) = gx x * ∫ y in (0 : ℝ)..1, gy y :=
    fun x ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ hsep x y
  simp_rw [hinner, intervalIntegral.integral_mul_const]

private lemma integral_mul_one_sub_sq :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 = 1 / 30 := by
  let F : ℝ → ℝ := fun x ↦
    x * x * x / 3 - x * x * (x * x) / 2 + x * x * (x * x) * x / 5
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((x * (1 - x)) ^ 2) x := fun x _ ↦ by
    have hx1 := hasDerivAt_id' x
    have hx2 := hx1.mul hx1
    have hx3 := hx2.mul hx1
    have hx4 := hx2.mul hx2
    have hx5 := hx4.mul hx1
    have hF := ((hx3.div_const 3).sub (hx4.div_const 2)).add (hx5.div_const 5)
    convert hF using 1
    dsimp
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x * (1 - x)) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (x * (1 - x)) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

private lemma integral_mul_one_sub_mul_sin (k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.sin ((k : ℝ) * Real.pi * x) =
      2 * (1 - (-1 : ℝ) ^ k) / ((k : ℝ) * Real.pi) ^ 3 := by
  let ω : ℝ := (k : ℝ) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  let F : ℝ → ℝ := fun x ↦
    ((1 - 2 * x) / ω ^ 2) * Real.sin (ω * x) -
      (x * (1 - x) / ω + 2 / ω ^ 3) * Real.cos (ω * x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (x * (1 - x) * Real.sin (ω * x)) x := fun x _ ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) / ω ^ 2) (-2 / ω ^ 2) x := by
      convert (((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_id' x).const_mul 2)).div_const (ω ^ 2)) using 1
      ring
    have hbs : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul ω).sin
    have hterm1 := ha.mul hbs
    have hc : HasDerivAt (fun t : ℝ ↦ t * (1 - t) / ω + 2 / ω ^ 3) ((1 - 2 * x) / ω) x := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x) x := by
        have h_eq : (fun t : ℝ ↦ t * (1 - t)) = fun t ↦ t - t * t := funext fun t ↦ by ring
        rw [h_eq]
        convert (hasDerivAt_id' x).sub ((hasDerivAt_id' x).mul (hasDerivAt_id' x)) using 1
        ring
      convert (hpoly.div_const ω).add_const (2 / ω ^ 3) using 1
    have hbc : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-ω * Real.sin (ω * x)) x := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id' x).const_mul ω).cos
    have hterm2 := hc.mul hbc
    convert hterm1.sub hterm2 using 1
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (1 - x) * Real.sin (ω * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (1 - x) * Real.sin (ω * x)).intervalIntegrable 0 1
  change ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.sin (ω * x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin1 : Real.sin (ω * 1) = 0 := by
    dsimp [ω]; rw [mul_one]; exact Real.sin_nat_mul_pi k
  have hcos1 : Real.cos (ω * 1) = (-1 : ℝ) ^ k := by
    dsimp [ω]; rw [mul_one]; exact Real.cos_nat_mul_pi k
  have hF1 : F 1 = -2 * (-1 : ℝ) ^ k / ω ^ 3 := by
    dsimp [F]
    rw [hsin1, hcos1]
    ring
  have hF0 : F 0 = -2 / ω ^ 3 := by
    dsimp [F]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_mul, zero_div, zero_add]
    ring
  rw [hF1, hF0]
  dsimp [ω]
  ring

private lemma integral_mul_sin_pi_mul_sin_two_pi_eq_zero_of_symm {h : ℝ → ℝ}
    (hsymm : ∀ x, h (1 - x) = h x) :
    ∫ x in (0 : ℝ)..1, h x * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) = 0 := by
  let g : ℝ → ℝ := fun x ↦ h x * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x))
  have hcomp : ∫ x in (0 : ℝ)..1, g (1 - x) = ∫ x in (0 : ℝ)..1, g x := by
    simp
  have hodd : ∀ x : ℝ, g (1 - x) = -g x := fun x ↦ by
    dsimp [g]
    have h1 : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have h2 : Real.sin (2 * Real.pi * (1 - x)) = -Real.sin (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
        Real.sin_two_pi_sub]
    rw [hsymm x, h1, h2]
    ring
  have hneg : (∫ x in (0 : ℝ)..1, g (1 - x)) = -∫ x in (0 : ℝ)..1, g x := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  change ∫ x in (0 : ℝ)..1, g x = 0
  linarith

private lemma integral_id_mul_sin_pi_mul_sin_two_pi :
    ∫ x in (0 : ℝ)..1, x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x) =
      -8 / (9 * Real.pi ^ 2) := by
  have heq : (fun x : ℝ ↦ x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) =
      fun x ↦ (x * Real.cos (Real.pi * x) - x * Real.cos (3 * Real.pi * x)) / 2 := by
    ext x
    have h1 : 2 * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x) =
        Real.cos (Real.pi * x) - Real.cos (3 * Real.pi * x) := by
      have hc := Real.two_mul_sin_mul_sin (Real.pi * x) (2 * Real.pi * x)
      rw [show Real.pi * x - 2 * Real.pi * x = -(Real.pi * x) by ring, Real.cos_neg,
        show Real.pi * x + 2 * Real.pi * x = 3 * Real.pi * x by ring] at hc
      exact hc
    linarith [congrArg (x * ·) h1]
  let F : ℝ → ℝ := fun x ↦
    (x * Real.sin (Real.pi * x) / Real.pi + Real.cos (Real.pi * x) / Real.pi ^ 2 -
      x * Real.sin (3 * Real.pi * x) / (3 * Real.pi) -
      Real.cos (3 * Real.pi * x) / (9 * Real.pi ^ 2)) / 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_cos : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ,
      HasDerivAt (fun t ↦ t * Real.sin (c * t) / c + Real.cos (c * t) / c ^ 2)
        (x * Real.cos (c * x)) x := fun c hc x ↦ by
    have hsin : HasDerivAt (fun t ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).sin
    have hcos : HasDerivAt (fun t ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
      simpa [mul_comm, neg_mul] using ((hasDerivAt_id' x).const_mul c).cos
    have h1 := ((hasDerivAt_id' x).mul hsin).div_const c
    have h2 := hcos.div_const (c ^ 2)
    convert h1.add h2 using 1
    field_simp [hc]
    ring
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) x := fun x _ ↦ by
    have hd1 := hd_cos Real.pi hpi x
    have hd3 := hd_cos (3 * Real.pi) (mul_ne_zero three_ne_zero hpi) x
    have hF_eq : F = fun t ↦
        ((t * Real.sin (Real.pi * t) / Real.pi + Real.cos (Real.pi * t) / Real.pi ^ 2) -
          (t * Real.sin ((3 * Real.pi) * t) / (3 * Real.pi) +
            Real.cos ((3 * Real.pi) * t) / (3 * Real.pi) ^ 2)) / 2 := by
      ext t; dsimp [F]; ring
    have heq_pt : x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x) =
        (x * Real.cos (Real.pi * x) - x * Real.cos (3 * Real.pi * x)) / 2 := congrFun heq x
    rw [hF_eq, heq_pt]
    exact (hd1.sub hd3).div_const 2
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcos3 : Real.cos (3 * Real.pi * 1) = -1 := by
    rw [mul_one, show (3 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.cos_nat_mul_pi]
    norm_num
  have hsin3 : Real.sin (3 * Real.pi * 1) = 0 := by
    rw [mul_one, show (3 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi]
  have hF1 : F 1 = -4 / (9 * Real.pi ^ 2) := by
    dsimp [F]
    rw [mul_one, Real.sin_pi, Real.cos_pi, hsin3, hcos3]
    field_simp [hpi]
    ring
  have hF0 : F 0 = 4 / (9 * Real.pi ^ 2) := by
    dsimp [F]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_add]
    field_simp [hpi]
    ring
  rw [hF1, hF0]
  ring

private lemma integral_two_mul_sin_pi_sq :
    ∫ y in (0 : ℝ)..1, 2 * y * (Real.sin (Real.pi * y)) ^ 2 = 1 / 2 := by
  have hsymm : ∫ y in (0 : ℝ)..1, 2 * (1 - y) * (Real.sin (Real.pi * (1 - y))) ^ 2 =
      ∫ y in (0 : ℝ)..1, 2 * y * (Real.sin (Real.pi * y)) ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun z : ℝ ↦ 2 * z * (Real.sin (Real.pi * z)) ^ 2) (a := (0 : ℝ)) (b := (1 : ℝ)) 1
    norm_num at h
    exact h
  have hsin_symm : ∀ y : ℝ, Real.sin (Real.pi * (1 - y)) = Real.sin (Real.pi * y) := fun y ↦ by
    rw [show Real.pi * (1 - y) = Real.pi - Real.pi * y by ring, Real.sin_pi_sub]
  have hsplit : (fun y : ℝ ↦ 2 * (1 - y) * (Real.sin (Real.pi * (1 - y))) ^ 2) =
      fun y ↦ 2 * (Real.sin (Real.pi * y)) ^ 2 - 2 * y * (Real.sin (Real.pi * y)) ^ 2 := by
    ext y; rw [hsin_symm y]; ring
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ 2 * (Real.sin (Real.pi * y)) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ 2 * (Real.sin (Real.pi * y)) ^ 2).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ 2 * y * (Real.sin (Real.pi * y)) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦
      2 * y * (Real.sin (Real.pi * y)) ^ 2).intervalIntegrable 0 1
  rw [hsplit, intervalIntegral.integral_sub hint1 hint2] at hsymm
  have hsin_sq : ∫ y in (0 : ℝ)..1, 2 * (Real.sin (Real.pi * y)) ^ 2 = 1 := by
    let G : ℝ → ℝ := fun y ↦ y - Real.sin (2 * Real.pi * y) / (2 * Real.pi)
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (2 * (Real.sin (Real.pi * y)) ^ 2) y := fun y _ ↦ by
      have hsin : HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t))
          ((2 * Real.pi) * Real.cos (2 * Real.pi * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id' y).const_mul (2 * Real.pi)).sin
      convert (hasDerivAt_id' y).sub (hsin.div_const (2 * Real.pi)) using 1
      have hcos2 := Real.cos_two_mul (Real.pi * y)
      have hsq : Real.cos (Real.pi * y) ^ 2 + Real.sin (Real.pi * y) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (Real.pi * y)
      rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, hcos2]
      field_simp [Real.pi_ne_zero]
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
    simp [G, Real.sin_two_pi]
  linarith

private lemma complex_exp_neg_nat_mul_pi_mul_I (k : ℕ) :
    Complex.exp (- ((k : ℂ) * Real.pi * Complex.I)) = (-1 : ℂ) ^ k := by
  have heq : (- ((k : ℂ) * Real.pi * Complex.I)) =
      (((- ((k : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp

private lemma norm_complex_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (- Complex.I * (θ : ℂ))‖ = 1 := by
  have heq : (- Complex.I * (θ : ℂ)) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-! ### 2. Test Source 1: Purely Sinusoidal Source -/

/-- Purely sinusoidal benchmark source function
$f(x, y) = \sin(k_1 \pi x) \sin(k_2 \pi y)$ on $\Omega = [0, 1]^2$. -/
noncomputable def sinusoidalSource (k₁ k₂ : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  sineMode1 1 1 k₁ k₂

/-- Definitional unfolding of `sinusoidalSource`. -/
theorem sinusoidalSource_def (k₁ k₂ : ℕ) :
    sinusoidalSource k₁ k₂ = sineMode1 1 1 k₁ k₂ := by rfl

/-- Coordinate evaluation formula for `sinusoidalSource`. -/
theorem sinusoidalSource_apply (k₁ k₂ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidalSource k₁ k₂ p =
      Real.sin ((k₁ : ℝ) * Real.pi * p 0) * Real.sin ((k₂ : ℝ) * Real.pi * p 1) := by
  rw [sinusoidalSource_def, sineMode1_def, div_one, div_one]

/-- Global $C^\infty$ smoothness of `sinusoidalSource`. -/
theorem contDiff_sinusoidalSource {n : WithTop ℕ∞} (k₁ k₂ : ℕ) :
    ContDiff ℝ n (sinusoidalSource k₁ k₂) := by
  rw [sinusoidalSource_def]
  exact contDiff_sineMode1 1 1 k₁ k₂

/-- Homogeneous Dirichlet boundary vanishing of `sinusoidalSource` on
`frontier (rectDomain 1 1)`. -/
theorem sinusoidalSource_eq_zero_of_mem_frontier (k₁ k₂ : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (rectDomain 1 1)) :
    sinusoidalSource k₁ k₂ p = 0 := by
  rw [sinusoidalSource_def]
  exact sineMode1_eq_zero_of_mem_frontier zero_lt_one zero_lt_one k₁ k₂ hp

/-- Exact Kronecker-delta Fourier sine coefficients of `sinusoidalSource k₁ k₂` for
$k_1, k_2 \ge 1$. -/
theorem fourierSineCoeff_sinusoidalSource {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (i j : ℕ) :
    fourierSineCoeff 1 1 (sinusoidalSource k₁ k₂) i j =
      if i + 1 = k₁ ∧ j + 1 = k₂ then 1 else 0 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hk₁
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hk₂
  have hsrc : sinusoidalSource k₁ k₂ = sineMode 1 1 a b := by
    rw [sinusoidalSource_def, ha, hb, sineMode_eq_sineMode1]
  rw [hsrc, fourierSineCoeff_sineMode zero_lt_one zero_lt_one a b i j]
  exact if_congr (by omega) rfl rfl

/-- Exact closed-form Dirichlet Poisson solution for the positive-definite problem
$-\Delta u = f$ with purely sinusoidal source `sinusoidalSource k₁ k₂`:
$u(x, y) = \frac{\sin(k_1 \pi x)\sin(k_2 \pi y)}{\pi^2 (k_1^2 + k_2^2)}$. -/
noncomputable def exactSinusoidalNegSol (k₁ k₂ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sinusoidalSource k₁ k₂ p / (Real.pi ^ 2 * ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2))

/-- Definitional unfolding of `exactSinusoidalNegSol`. -/
theorem exactSinusoidalNegSol_def (k₁ k₂ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    exactSinusoidalNegSol k₁ k₂ p =
      sinusoidalSource k₁ k₂ p / (Real.pi ^ 2 * ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) := by rfl

/-- Exactness of `exactSinusoidalNegSol` as a strong $C^2(\Omega)$ solution of $-\Delta u = f$
with homogeneous Dirichlet boundary conditions on $\Omega = [0, 1]^2$ for $k_1, k_2 \ge 1$. -/
theorem isNegDirichletPoissonSolution_exactSinusoidalNegSol {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsNegDirichletPoissonSolution 1 1 (sinusoidalSource k₁ k₂) (exactSinusoidalNegSol k₁ k₂) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hk₁
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hk₂
  have heig : eigenvalue2D 1 1 a b = Real.pi ^ 2 * ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) := by
    rw [eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def, div_one, div_one]
    have haR : (k₁ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast ha
    have hbR : (k₂ : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hb
    rw [haR, hbR]
    ring
  have heq_smul : exactSinusoidalNegSol k₁ k₂ =
      (eigenvalue2D 1 1 a b)⁻¹ • sineMode 1 1 a b := by
    ext p
    rw [exactSinusoidalNegSol_def, sinusoidalSource_def, ha, hb, ← sineMode_eq_sineMode1,
      Pi.smul_apply, smul_eq_mul, heig, ha, hb, div_eq_inv_mul]
  rw [isNegDirichletPoissonSolution_def]
  refine ⟨?_, ?_, ?_⟩
  · exact (((contDiff_sinusoidalSource k₁ k₂).div_const _)).contDiffOn
  · intro p _
    rw [heq_smul, laplacian_smul _ (contDiff_sineMode 1 1 a b).contDiffAt, smul_eq_mul,
      laplacian_sineMode 1 1 a b p, sinusoidalSource_def, ha, hb, ← sineMode_eq_sineMode1]
    have hne : eigenvalue2D 1 1 a b ≠ 0 :=
      (eigenvalue2D_pos zero_lt_one zero_lt_one a b).ne'
    field_simp [hne]
  · intro p hp
    rw [exactSinusoidalNegSol_def, sinusoidalSource_eq_zero_of_mem_frontier k₁ k₂ hp, zero_div]

/-- Exactness of `- exactSinusoidalNegSol` as a strong $C^2(\Omega)$ solution of $\Delta u = f$
with homogeneous Dirichlet boundary conditions on $\Omega = [0, 1]^2$ for $k_1, k_2 \ge 1$. -/
theorem isDirichletPoissonSolution_neg_exactSinusoidalNegSol {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsDirichletPoissonSolution 1 1 (sinusoidalSource k₁ k₂)
      (- exactSinusoidalNegSol k₁ k₂) :=
  isDirichletPoissonSolution_neg_iff.mpr
    (isNegDirichletPoissonSolution_exactSinusoidalNegSol hk₁ hk₂)

/-- Exact finite-truncation recovery: whenever $1 \le k_1 \le \tau_x$ and
$1 \le k_2 \le \tau_y$, `spectralReconstruction` from the exact Fourier sine coefficients of
`sinusoidalSource k₁ k₂` reproduces `exactSinusoidalNegSol k₁ k₂` identically. -/
theorem spectralReconstruction_sinusoidalSource_eq {k₁ k₂ τx τy : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hτx : k₁ ≤ τx) (hτy : k₂ ≤ τy)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spectralReconstruction 1 1 τx τy
        (fun i j ↦ (fourierSineCoeff 1 1 (sinusoidalSource k₁ k₂) i j : ℂ)) p =
      exactSinusoidalNegSol k₁ k₂ p := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hk₁
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hk₂
  have ha_lt : a ∈ Finset.range τx := Finset.mem_range.mpr (by omega)
  have hb_lt : b ∈ Finset.range τy := Finset.mem_range.mpr (by omega)
  rw [spectralReconstruction_def]
  simp_rw [Complex.ofReal_re, fourierSineCoeff_sinusoidalSource hk₁ hk₂]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · have heig : eigenvalue2D 1 1 a b = Real.pi ^ 2 * ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) := by
      rw [eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def, div_one, div_one]
      have haR : (k₁ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast ha
      have hbR : (k₂ : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hb
      rw [haR, hbR]
      ring
    have haR : (k₁ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast ha
    have hbR : (k₂ : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hb
    rw [ite_eq_left ⟨by omega, by omega⟩, exactSinusoidalNegSol_def, sinusoidalSource_def,
      ha, hb, ← sineMode_eq_sineMode1, heig, haR, hbR]
    push_cast
    ring
  · intro j _ hj
    rw [ite_eq_right (fun h ↦ hj (by omega)), zero_div, zero_mul]
  · intro hb_not; exact absurd hb_lt hb_not
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right (fun h ↦ hi (by omega)), zero_div, zero_mul]
  · intro ha_not; exact absurd ha_lt ha_not

/-! ### 3. Test Source 2: Biquadratic / Quartic Polynomial Source -/

/-- Biquadratic polynomial benchmark source function
$f(x, y) = x(1 - x)y(1 - y)$ on $\Omega = [0, 1]^2$. -/
noncomputable def quarticPolySource (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * (1 - p 0) * p 1 * (1 - p 1)

/-- Definitional unfolding of `quarticPolySource`. -/
theorem quarticPolySource_def (p : EuclideanSpace ℝ (Fin 2)) :
    quarticPolySource p = p 0 * (1 - p 0) * p 1 * (1 - p 1) := by rfl

/-- Global $C^\infty$ smoothness of `quarticPolySource`. -/
theorem contDiff_quarticPolySource {n : WithTop ℕ∞} :
    ContDiff ℝ n quarticPolySource := by
  have hc0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 * (1 - p 0) * p 1 * (1 - p 1))
  fun_prop

/-- Homogeneous Dirichlet boundary vanishing of `quarticPolySource` on
`frontier (rectDomain 1 1)`. -/
theorem quarticPolySource_eq_zero_of_mem_frontier {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (rectDomain 1 1)) :
    quarticPolySource p = 0 := by
  rw [frontier_rectDomain 1 1] at hp
  rcases hp.2 with h | h | h | h <;> simp [quarticPolySource, h]

/-- Strict interior positivity of `quarticPolySource` on `interior (rectDomain 1 1)`. -/
theorem quarticPolySource_pos_of_mem_interior {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ interior (rectDomain 1 1)) :
    0 < quarticPolySource p := by
  rw [interior_rectDomain 1 1] at hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  rw [quarticPolySource_def]
  have hx1' : 0 < 1 - p 0 := sub_pos.mpr hx1
  have hy1' : 0 < 1 - p 1 := sub_pos.mpr hy1
  positivity

/-- Sharp global maximum $1 / 16$ of `quarticPolySource` on $\Omega = [0, 1]^2$. -/
theorem quarticPolySource_le_one_sixteenth {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rectDomain 1 1) :
    quarticPolySource p ≤ 1 / 16 := by
  rw [mem_rectDomain_iff] at hp
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hx_nonneg : 0 ≤ p 0 * (1 - p 0) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hy_nonneg : 0 ≤ p 1 * (1 - p 1) := mul_nonneg hy0 (sub_nonneg.mpr hy1)
  have hx_le : p 0 * (1 - p 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (p 0 - 1 / 2)]
  have hy_le : p 1 * (1 - p 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (p 1 - 1 / 2)]
  rw [quarticPolySource_def, mul_assoc (p 0 * (1 - p 0))]
  calc
    p 0 * (1 - p 0) * (p 1 * (1 - p 1)) ≤ (1 / 4) * (1 / 4) :=
      mul_le_mul hx_le hy_le hy_nonneg (by norm_num)
    _ = 1 / 16 := by norm_num

/-- `quarticPolySource` attains its maximum value $1 / 16$ at the center $(1/2, 1/2)$. -/
theorem quarticPolySource_center :
    quarticPolySource (point2D (1 / 2) (1 / 2)) = 1 / 16 := by
  rw [quarticPolySource_def, point2D_zero, point2D_one]
  norm_num

/-- Exact squared $L^2([0, 1]^2)$ norm of `quarticPolySource`: $\|f\|_{L^2(\Omega)}^2 = 1 / 900$. -/
theorem rectL2NormSq_quarticPolySource :
    rectL2NormSq 1 1 quarticPolySource = 1 / 900 := by
  rw [rectL2NormSq_def]
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ (quarticPolySource p) ^ 2) :=
    (contDiff_quarticPolySource (n := 0)).continuous.pow 2
  have hsep : ∀ x y : ℝ,
      (quarticPolySource (point2D x y)) ^ 2 = (x * (1 - x)) ^ 2 * (y * (1 - y)) ^ 2 := by
    intro x y
    rw [quarticPolySource_def, point2D_zero, point2D_one]
    ring
  rw [setIntegral_unitSquare_of_sep hcont hsep, integral_mul_one_sub_sq]
  norm_num

/-- Exact $L^2([0, 1]^2)$ norm of `quarticPolySource`: $\|f\|_{L^2(\Omega)} = 1 / 30$. -/
theorem rectL2Norm_quarticPolySource :
    rectL2Norm 1 1 quarticPolySource = 1 / 30 := by
  rw [rectL2Norm_def, rectL2NormSq_quarticPolySource,
    show (1 / 900 : ℝ) = (1 / 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact closed-form 2D Fourier sine coefficients of `quarticPolySource` on $[0, 1]^2$. -/
theorem fourierSineCoeff_quarticPolySource (i j : ℕ) :
    fourierSineCoeff 1 1 quarticPolySource i j =
      16 * (1 - (-1 : ℝ) ^ (i + 1)) * (1 - (-1 : ℝ) ^ (j + 1)) /
        (Real.pi ^ 6 * ((i : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) ^ 3) := by
  rw [fourierSineCoeff_eq_integral]
  have hcont : Continuous (fun p ↦ quarticPolySource p * sineMode 1 1 i j p) :=
    (contDiff_quarticPolySource (n := 0)).continuous.mul (continuous_sineMode 1 1 i j)
  have hsep : ∀ x y : ℝ,
      quarticPolySource (point2D x y) * sineMode 1 1 i j (point2D x y) =
        (x * (1 - x) * Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * x)) *
          (y * (1 - y) * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * y)) := by
    intro x y
    rw [quarticPolySource_def, sineMode_def, point2D_zero, point2D_one, div_one, div_one]
    rw [show Real.pi * ((i : ℝ) + 1) * x = ((i + 1 : ℕ) : ℝ) * Real.pi * x by push_cast; ring,
      show Real.pi * ((j : ℝ) + 1) * y = ((j + 1 : ℕ) : ℝ) * Real.pi * y by push_cast; ring]
    ring
  rw [setIntegral_unitSquare_of_sep hcont hsep,
    integral_mul_one_sub_mul_sin (i + 1) (by omega),
    integral_mul_one_sub_mul_sin (j + 1) (by omega)]
  push_cast
  have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hi0, hj0]
  ring

/-- Closed-form Fourier sine coefficients of `quarticPolySource` at double-even $0$-based indices
$(2r, 2s)$ (corresponding to odd $1$-based modes $(2r + 1, 2s + 1)$). -/
theorem fourierSineCoeff_quarticPolySource_even (r s : ℕ) :
    fourierSineCoeff 1 1 quarticPolySource (2 * r) (2 * s) =
      64 / (Real.pi ^ 6 * ((2 * (r : ℝ) + 1) ^ 3 * (2 * (s : ℝ) + 1) ^ 3)) := by
  rw [fourierSineCoeff_quarticPolySource]
  have hp1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hp2 : (-1 : ℝ) ^ (2 * s + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hp1, hp2]
  push_cast
  ring

/-- Vanishing of the Fourier sine coefficients of `quarticPolySource` whenever either $0$-based
index is odd (corresponding to an even $1$-based mode). -/
theorem fourierSineCoeff_quarticPolySource_of_odd {i j : ℕ} (h : Odd i ∨ Odd j) :
    fourierSineCoeff 1 1 quarticPolySource i j = 0 := by
  rw [fourierSineCoeff_quarticPolySource]
  rcases h with ⟨r, rfl⟩ | ⟨s, rfl⟩
  · have hp : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp [hp]
  · have hp : (-1 : ℝ) ^ (2 * s + 1 + 1) = 1 := by
      rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp [hp]

/-- Absolute summability of the spectral solution coefficients
$|\widehat{f}(i, j)| / \lambda_{i, j}$ for `quarticPolySource` on $\Omega = [0, 1]^2$. -/
theorem summable_abs_spectralSolutionCoeff_quarticPolySource :
    Summable (fun p : ℕ × ℕ ↦
      |fourierSineCoeff 1 1 quarticPolySource p.1 p.2| / eigenvalue2D 1 1 p.1 p.2) := by
  have h1d : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 3)⁻¹) := by
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ ↦
      ((n : ℝ) ^ 3)⁻¹) 1).mpr hs
  have h2d : Summable (fun p : ℕ × ℕ ↦
      (32 / Real.pi ^ 8) * ((((p.1 : ℝ) + 1) ^ 3)⁻¹ * (((p.2 : ℝ) + 1) ^ 3)⁻¹)) :=
    (h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
      (32 / Real.pi ^ 8)
  refine h2d.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · exact div_nonneg (abs_nonneg _) (eigenvalue2D_pos zero_lt_one zero_lt_one p.1 p.2).le
  · rw [fourierSineCoeff_quarticPolySource]
    have hnum1 : |1 - (-1 : ℝ) ^ (p.1 + 1)| ≤ 2 := by
      calc |1 - (-1 : ℝ) ^ (p.1 + 1)| ≤ |1| + |(-1 : ℝ) ^ (p.1 + 1)| := abs_sub _ _
        _ = 2 := by simp; norm_num
    have hnum2 : |1 - (-1 : ℝ) ^ (p.2 + 1)| ≤ 2 := by
      calc |1 - (-1 : ℝ) ^ (p.2 + 1)| ≤ |1| + |(-1 : ℝ) ^ (p.2 + 1)| := abs_sub _ _
        _ = 2 := by simp; norm_num
    have heig : 2 * Real.pi ^ 2 ≤ eigenvalue2D 1 1 p.1 p.2 := by
      rw [eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def, div_one, div_one]
      have hi : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have hj : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      nlinarith [sq_nonneg Real.pi, mul_self_le_mul_self zero_le_one hi,
        mul_self_le_mul_self zero_le_one hj]
    have hden_pos : 0 < Real.pi ^ 6 * ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 3 := by
      positivity
    have hcoeff_le :
        |16 * (1 - (-1 : ℝ) ^ (p.1 + 1)) * (1 - (-1 : ℝ) ^ (p.2 + 1)) /
            (Real.pi ^ 6 * ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 3)| ≤
          64 / (Real.pi ^ 6 * ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 3) := by
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      gcongr
      calc 16 * |1 - (-1 : ℝ) ^ (p.1 + 1)| * |1 - (-1 : ℝ) ^ (p.2 + 1)|
          ≤ 16 * 2 * 2 := by gcongr
        _ = 64 := by norm_num
    have hdiv_le :
        |16 * (1 - (-1 : ℝ) ^ (p.1 + 1)) * (1 - (-1 : ℝ) ^ (p.2 + 1)) /
            (Real.pi ^ 6 * ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 3)| /
            eigenvalue2D 1 1 p.1 p.2 ≤
          (64 / (Real.pi ^ 6 * ((p.1 : ℝ) + 1) ^ 3 * ((p.2 : ℝ) + 1) ^ 3)) /
            (2 * Real.pi ^ 2) :=
      div_le_div₀ (by positivity) hcoeff_le (by positivity) heig
    refine hdiv_le.trans_eq ?_
    field_simp [Real.pi_ne_zero]
    ring

/-- Continuity on $\mathbb{R}^2$ of the infinite Dirichlet spectral reconstruction for
`quarticPolySource` on $\Omega = [0, 1]^2$. -/
theorem continuous_infiniteSpectralReconstruction_quarticPolySource :
    Continuous (infiniteSpectralReconstruction 1 1
      (fun i j ↦ (fourierSineCoeff 1 1 quarticPolySource i j : ℂ))) :=
  continuous_infiniteSpectralReconstruction one_ne_zero one_ne_zero
    summable_abs_spectralSolutionCoeff_quarticPolySource

/-- Homogeneous Dirichlet boundary vanishing on `frontier (rectDomain 1 1)` of the infinite
spectral reconstruction for `quarticPolySource`. -/
theorem infiniteSpectralReconstruction_quarticPolySource_eq_zero_of_mem_frontier
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain 1 1)) :
    infiniteSpectralReconstruction 1 1
      (fun i j ↦ (fourierSineCoeff 1 1 quarticPolySource i j : ℂ)) p = 0 :=
  infiniteSpectralReconstruction_eq_zero_of_mem_frontier zero_lt_one zero_lt_one _ hp

/-- Uniform convergence on $\mathbb{R}^2$ of the truncated spectral reconstructions for
`quarticPolySource` to `infiniteSpectralReconstruction` as
$(\tau_x, \tau_y) \to (\infty, \infty)$. -/
theorem tendstoUniformly_spectralReconstruction_quarticPolySource :
    TendstoUniformly
      (fun nm : ℕ × ℕ ↦ spectralReconstruction 1 1 nm.1 nm.2
        (fun i j ↦ (fourierSineCoeff 1 1 quarticPolySource i j : ℂ)))
      (infiniteSpectralReconstruction 1 1
        (fun i j ↦ (fourierSineCoeff 1 1 quarticPolySource i j : ℂ)))
      (Filter.atTop ×ˢ Filter.atTop) :=
  tendstoUniformly_spectralReconstruction one_ne_zero one_ne_zero
    summable_abs_spectralSolutionCoeff_quarticPolySource

/-! ### 4. Test Source 3: Spatially Anisotropic Polynomial-Sine Source -/

/-- Spatially anisotropic quadratic polynomial factor
$P(x, y) = x^2 + 2xy + 3y^2 - x + 4y + 5$. -/
noncomputable def anisotropicPolyFactor (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 2 + 2 * p 0 * p 1 + 3 * (p 1) ^ 2 - p 0 + 4 * p 1 + 5

/-- Definitional unfolding of `anisotropicPolyFactor`. -/
theorem anisotropicPolyFactor_def (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicPolyFactor p =
      (p 0) ^ 2 + 2 * p 0 * p 1 + 3 * (p 1) ^ 2 - p 0 + 4 * p 1 + 5 := by rfl

/-- Spatially anisotropic polynomial-sine benchmark source
$f(x, y) = \sin(k_1 \pi x) \sin(k_2 \pi y) (x^2 + 2xy + 3y^2 - x + 4y + 5)$. -/
noncomputable def anisotropicSinePolySource (k₁ k₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sinusoidalSource k₁ k₂ p * anisotropicPolyFactor p

/-- Definitional unfolding of `anisotropicSinePolySource`. -/
theorem anisotropicSinePolySource_def (k₁ k₂ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicSinePolySource k₁ k₂ p =
      sinusoidalSource k₁ k₂ p * anisotropicPolyFactor p := by rfl

/-- Global $C^\infty$ smoothness of `anisotropicPolyFactor`. -/
theorem contDiff_anisotropicPolyFactor {n : WithTop ℕ∞} :
    ContDiff ℝ n anisotropicPolyFactor := by
  have hc0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ n
    (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (p 0) ^ 2 + 2 * p 0 * p 1 + 3 * (p 1) ^ 2 - p 0 + 4 * p 1 + 5)
  fun_prop

/-- Global $C^\infty$ smoothness of `anisotropicSinePolySource`. -/
theorem contDiff_anisotropicSinePolySource {n : WithTop ℕ∞} (k₁ k₂ : ℕ) :
    ContDiff ℝ n (anisotropicSinePolySource k₁ k₂) :=
  (contDiff_sinusoidalSource k₁ k₂).mul contDiff_anisotropicPolyFactor

/-- Sharp global positive lower bound $13 / 8 \le P(x, y)$ on all of $\mathbb{R}^2$ via
completing the square $P(x, y) = (x + y - 1/2)^2 + 2(y + 5/4)^2 + 13/8$. -/
theorem anisotropicPolyFactor_ge (p : EuclideanSpace ℝ (Fin 2)) :
    13 / 8 ≤ anisotropicPolyFactor p := by
  rw [anisotropicPolyFactor_def]
  nlinarith [sq_nonneg (p 0 + p 1 - 1 / 2), sq_nonneg (p 1 + 5 / 4)]

/-- Sharp positive lower bound $19 / 4 \le P(x, y)$ on $\Omega = [0, 1]^2$. -/
theorem anisotropicPolyFactor_ge_on_rectDomain {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rectDomain 1 1) :
    19 / 4 ≤ anisotropicPolyFactor p := by
  rw [mem_rectDomain_iff] at hp
  rw [anisotropicPolyFactor_def]
  have hx0 : 0 ≤ p 0 := hp.1.1
  have hy0 : 0 ≤ p 1 := hp.2.1
  nlinarith [sq_nonneg (p 0 - 1 / 2), sq_nonneg (p 1), mul_nonneg hx0 hy0]

/-- Strict positivity of `anisotropicPolyFactor` everywhere on $\mathbb{R}^2$. -/
theorem anisotropicPolyFactor_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < anisotropicPolyFactor p :=
  lt_of_lt_of_le (by norm_num) (anisotropicPolyFactor_ge p)

/-- Global minimum value $13 / 8$ of `anisotropicPolyFactor`, attained at $(7/4, -5/4)$. -/
theorem anisotropicPolyFactor_min_point :
    anisotropicPolyFactor (point2D (7 / 4) (-5 / 4)) = 13 / 8 := by
  rw [anisotropicPolyFactor_def, point2D_zero, point2D_one]
  norm_num

/-- Minimum value $19 / 4$ of `anisotropicPolyFactor` on $\Omega = [0, 1]^2$, attained at
$(1/2, 0)$. -/
theorem anisotropicPolyFactor_rectDomain_min_point :
    point2D (1 / 2) 0 ∈ rectDomain 1 1 ∧
      anisotropicPolyFactor (point2D (1 / 2) 0) = 19 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [mem_rectDomain_iff, point2D_zero, point2D_one]
    norm_num
  · rw [anisotropicPolyFactor_def, point2D_zero, point2D_one]
    norm_num

/-- Homogeneous Dirichlet boundary vanishing of `anisotropicSinePolySource` on
`frontier (rectDomain 1 1)`. -/
theorem anisotropicSinePolySource_eq_zero_of_mem_frontier (k₁ k₂ : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain 1 1)) :
    anisotropicSinePolySource k₁ k₂ p = 0 := by
  rw [anisotropicSinePolySource_def, sinusoidalSource_eq_zero_of_mem_frontier k₁ k₂ hp, zero_mul]

/-- Genuine spatial anisotropy of `anisotropicSinePolySource 3 3` under coordinate swap on
interior points $(1/4, 1/2)$ and $(1/2, 1/4)$ of $[0, 1]^2$. -/
theorem anisotropicSinePolySource_three_three_swap_ne :
    point2D (1 / 4) (1 / 2) ∈ interior (rectDomain 1 1) ∧
      point2D (1 / 2) (1 / 4) ∈ interior (rectDomain 1 1) ∧
      anisotropicSinePolySource 3 3 (point2D (1 / 4) (1 / 2)) ≠
        anisotropicSinePolySource 3 3 (point2D (1 / 2) (1 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
    norm_num
  · rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
    norm_num
  · rw [anisotropicSinePolySource_def, anisotropicSinePolySource_def,
      sinusoidalSource_apply, sinusoidalSource_apply,
      anisotropicPolyFactor_def, anisotropicPolyFactor_def]
    simp only [point2D_zero, point2D_one, Nat.cast_ofNat]
    have hs1 : Real.sin ((3 : ℝ) * Real.pi * (1 / 4)) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      linarith [Real.pi_pos]
    have hs2 : Real.sin ((3 : ℝ) * Real.pi * (1 / 2)) ≠ 0 := by
      rw [show (3 : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
      norm_num
    intro heq
    have hfact :
        Real.sin (3 * Real.pi * (1 / 4)) * Real.sin (3 * Real.pi * (1 / 2)) * (125 / 16) =
          Real.sin (3 * Real.pi * (1 / 4)) * Real.sin (3 * Real.pi * (1 / 2)) * (99 / 16) := by
      have hcomm : Real.sin (3 * Real.pi * (1 / 2)) * Real.sin (3 * Real.pi * (1 / 4)) =
          Real.sin (3 * Real.pi * (1 / 4)) * Real.sin (3 * Real.pi * (1 / 2)) := mul_comm _ _
      linarith
    have hmul : Real.sin (3 * Real.pi * (1 / 4)) * Real.sin (3 * Real.pi * (1 / 2)) ≠ 0 :=
      mul_ne_zero hs1 hs2
    have hcancel := mul_left_cancel₀ hmul hfact
    norm_num at hcancel

/-- Genuine spatial anisotropy of `anisotropicSinePolySource 4 4` under coordinate swap on
interior points $(1/8, 3/8)$ and $(3/8, 1/8)$ of $[0, 1]^2$. -/
theorem anisotropicSinePolySource_four_four_swap_ne :
    point2D (1 / 8) (3 / 8) ∈ interior (rectDomain 1 1) ∧
      point2D (3 / 8) (1 / 8) ∈ interior (rectDomain 1 1) ∧
      anisotropicSinePolySource 4 4 (point2D (1 / 8) (3 / 8)) ≠
        anisotropicSinePolySource 4 4 (point2D (3 / 8) (1 / 8)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
    norm_num
  · rw [interior_rectDomain 1 1]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, mem_Ioo]
    norm_num
  · rw [anisotropicSinePolySource_def, anisotropicSinePolySource_def,
      sinusoidalSource_apply, sinusoidalSource_apply,
      anisotropicPolyFactor_def, anisotropicPolyFactor_def]
    simp only [point2D_zero, point2D_one, Nat.cast_ofNat]
    have hs1 : Real.sin ((4 : ℝ) * Real.pi * (1 / 8)) = 1 := by
      rw [show (4 : ℝ) * Real.pi * (1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs2 : Real.sin ((4 : ℝ) * Real.pi * (3 / 8)) = -1 := by
      rw [show (4 : ℝ) * Real.pi * (3 / 8) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hs1, hs2]
    norm_num

/-- Exact value $-16 / (9 \pi^2)$ of the $(1, 0)$ Fourier sine coefficient (corresponding to
$1$-based mode $(2, 1)$) of `anisotropicSinePolySource 1 1`. -/
theorem fourierSineCoeff_anisotropicSinePolySource_one_one :
    fourierSineCoeff 1 1 (anisotropicSinePolySource 1 1) 1 0 = -16 / (9 * Real.pi ^ 2) := by
  rw [fourierSineCoeff_eq_integral]
  have hint : IntegrableOn
      (fun p ↦ anisotropicSinePolySource 1 1 p * sineMode 1 1 1 0 p) (rectDomain 1 1) volume :=
    ((contDiff_anisotropicSinePolySource 1 1 (n := (0 : WithTop ℕ∞))).continuous.mul
      (continuous_sineMode 1 1 1 0)).continuousOn.integrableOn_compact (isCompact_rectDomain 1 1)
  rw [setIntegral_rectDomain_eq_intervalIntegral zero_le_one zero_le_one hint]
  let C₁ : ℝ := ∫ y in (0 : ℝ)..1, (Real.sin (Real.pi * y)) ^ 2
  let C₂ : ℝ := ∫ y in (0 : ℝ)..1, 2 * y * (Real.sin (Real.pi * y)) ^ 2
  let C₃ : ℝ := ∫ y in (0 : ℝ)..1, (3 * y ^ 2 + 4 * y + 5) * (Real.sin (Real.pi * y)) ^ 2
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        anisotropicSinePolySource 1 1 (point2D x y) * sineMode 1 1 1 0 (point2D x y)) =
        (x ^ 2 - x) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₁ +
          (x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₂ +
          (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₃ := fun x ↦ by
    have hsplit : (fun y : ℝ ↦
        anisotropicSinePolySource 1 1 (point2D x y) * sineMode 1 1 1 0 (point2D x y)) =
        fun y ↦
          ((x ^ 2 - x) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x))) *
            (Real.sin (Real.pi * y)) ^ 2 +
          (x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) *
            (2 * y * (Real.sin (Real.pi * y)) ^ 2) +
          (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) *
            ((3 * y ^ 2 + 4 * y + 5) * (Real.sin (Real.pi * y)) ^ 2) := by
      ext y
      rw [anisotropicSinePolySource_def, sinusoidalSource_apply, anisotropicPolyFactor_def,
        sineMode_def, point2D_zero, point2D_one, div_one, div_one]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_add, mul_one]
      rw [show Real.pi * (1 + 1) * x = 2 * Real.pi * x by ring]
      ring
    have hi1 : IntervalIntegrable (fun y : ℝ ↦
        ((x ^ 2 - x) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x))) *
          (Real.sin (Real.pi * y)) ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun y : ℝ ↦
        (x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) *
          (2 * y * (Real.sin (Real.pi * y)) ^ 2)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun y : ℝ ↦
        (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) *
          ((3 * y ^ 2 + 4 * y + 5) * (Real.sin (Real.pi * y)) ^ 2)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable 0 1
    rw [hsplit, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have hx1 : IntervalIntegrable (fun x : ℝ ↦
      (x ^ 2 - x) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₁) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 1
  have hx2 : IntervalIntegrable (fun x : ℝ ↦
      (x * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₂) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 1
  have hx3 : IntervalIntegrable (fun x : ℝ ↦
      (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) * C₃) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hx1.add hx2) hx3, intervalIntegral.integral_add hx1 hx2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  have hI1 : ∫ x in (0 : ℝ)..1,
      (x ^ 2 - x) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) = 0 :=
    integral_mul_sin_pi_mul_sin_two_pi_eq_zero_of_symm (fun x ↦ by ring)
  have hI3 : ∫ x in (0 : ℝ)..1,
      (1 : ℝ) * (Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * x)) = 0 :=
    integral_mul_sin_pi_mul_sin_two_pi_eq_zero_of_symm (fun _ ↦ rfl)
  simp only [one_mul] at hI3
  rw [hI1, hI3, integral_id_mul_sin_pi_mul_sin_two_pi]
  have hC2 : C₂ = 1 / 2 := integral_two_mul_sin_pi_sq
  rw [hC2]
  ring

/-- Non-vanishing cross-mode spectral generation: the anisotropic polynomial factor excites
modes absent from `sinusoidalSource 1 1`. -/
theorem fourierSineCoeff_anisotropicSinePolySource_one_one_ne_zero :
    fourierSineCoeff 1 1 (anisotropicSinePolySource 1 1) 1 0 ≠ 0 := by
  rw [fourierSineCoeff_anisotropicSinePolySource_one_one]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))

/-! ### 5. Test Sources 4 and 5: Gaussian and Gaussian + Sinusoidal Sources -/

/-- Centered Gaussian benchmark source function
$f(x, y) = \exp(-((x - x_0)^2 + (y - y_0)^2))$. -/
noncomputable def gaussianSource (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (- ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2))

/-- Definitional unfolding of `gaussianSource`. -/
theorem gaussianSource_def (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource x₀ y₀ p = Real.exp (- ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) := by rfl

/-- Superposition of Gaussian and purely sinusoidal benchmark sources:
$f(x, y) = \exp(-((x - x_0)^2 + (y - y_0)^2)) + \sin(k_1 \pi x) \sin(k_2 \pi y)$. -/
noncomputable def gaussianPlusSineSource (x₀ y₀ : ℝ) (k₁ k₂ : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussianSource x₀ y₀ p + sinusoidalSource k₁ k₂ p

/-- Definitional unfolding of `gaussianPlusSineSource`. -/
theorem gaussianPlusSineSource_def (x₀ y₀ : ℝ) (k₁ k₂ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianPlusSineSource x₀ y₀ k₁ k₂ p =
      gaussianSource x₀ y₀ p + sinusoidalSource k₁ k₂ p := by rfl

/-- Global $C^\infty$ smoothness of `gaussianSource`. -/
theorem contDiff_gaussianSource {n : WithTop ℕ∞} (x₀ y₀ : ℝ) :
    ContDiff ℝ n (gaussianSource x₀ y₀) := by
  have hc0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ n
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (- ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)))
  fun_prop

/-- Global strict positivity of `gaussianSource`, showing in particular that it does not
vanish on `frontier (rectDomain 1 1)`. -/
theorem gaussianSource_pos (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussianSource x₀ y₀ p := by
  rw [gaussianSource_def]
  exact Real.exp_pos _

/-- Non-vanishing of `gaussianSource` everywhere on $\mathbb{R}^2$. -/
theorem gaussianSource_ne_zero (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource x₀ y₀ p ≠ 0 :=
  (gaussianSource_pos x₀ y₀ p).ne'

/-- Non-vanishing of `gaussianSource` on `frontier (rectDomain 1 1)`, witnessed at the corner
$(0, 0)$. -/
theorem exists_mem_frontier_gaussianSource_ne_zero (x₀ y₀ : ℝ) :
    ∃ p ∈ frontier (rectDomain 1 1), gaussianSource x₀ y₀ p ≠ 0 := by
  refine ⟨point2D 0 0, ?_, gaussianSource_ne_zero x₀ y₀ _⟩
  rw [frontier_rectDomain 1 1]
  simp [mem_rectDomain_iff, point2D_zero, point2D_one]

/-- Global upper bound `gaussianSource x₀ y₀ p ≤ 1`. -/
theorem gaussianSource_le_one (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource x₀ y₀ p ≤ 1 := by
  rw [gaussianSource_def, Real.exp_le_one_iff]
  have hsq : 0 ≤ (p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2 := by positivity
  linarith

/-- Unique global maximum characterization: `gaussianSource x₀ y₀ p = 1` if and only if
$p = (x_0, y_0)$. -/
theorem gaussianSource_eq_one_iff (x₀ y₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    gaussianSource x₀ y₀ p = 1 ↔ p = point2D x₀ y₀ := by
  rw [gaussianSource_def, Real.exp_eq_one_iff, neg_eq_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hx, hy⟩
    ext i
    fin_cases i
    · simpa [point2D_zero] using hx
    · simpa [point2D_one] using hy
  · intro hp
    subst hp
    exact ⟨point2D_zero x₀ y₀, point2D_one x₀ y₀⟩

/-- Reflection symmetry of the centered Gaussian `gaussianSource (1 / 2) (1 / 2)` across
$(x, y) \mapsto (1 - x, 1 - y)$. -/
theorem gaussianSource_half_symm (x y : ℝ) :
    gaussianSource (1 / 2) (1 / 2) (point2D (1 - x) (1 - y)) =
      gaussianSource (1 / 2) (1 / 2) (point2D x y) := by
  rw [gaussianSource_def, gaussianSource_def, point2D_zero, point2D_one,
    point2D_zero, point2D_one]
  congr 2
  ring

/-- Separable 1D-integral factorization of the Fourier sine coefficients of `gaussianSource`. -/
theorem fourierSineCoeff_gaussianSource (x₀ y₀ : ℝ) (i j : ℕ) :
    fourierSineCoeff 1 1 (gaussianSource x₀ y₀) i j =
      4 * (∫ x in (0 : ℝ)..1,
            Real.exp (- (x - x₀) ^ 2) * Real.sin (Real.pi * ((i : ℝ) + 1) * x)) *
          (∫ y in (0 : ℝ)..1,
            Real.exp (- (y - y₀) ^ 2) * Real.sin (Real.pi * ((j : ℝ) + 1) * y)) := by
  rw [fourierSineCoeff_eq_integral]
  have hcont : Continuous (fun p ↦ gaussianSource x₀ y₀ p * sineMode 1 1 i j p) :=
    (contDiff_gaussianSource x₀ y₀ (n := (0 : WithTop ℕ∞))).continuous.mul
      (continuous_sineMode 1 1 i j)
  have hsep : ∀ x y : ℝ,
      gaussianSource x₀ y₀ (point2D x y) * sineMode 1 1 i j (point2D x y) =
        (Real.exp (- (x - x₀) ^ 2) * Real.sin (Real.pi * ((i : ℝ) + 1) * x)) *
          (Real.exp (- (y - y₀) ^ 2) * Real.sin (Real.pi * ((j : ℝ) + 1) * y)) := by
    intro x y
    rw [gaussianSource_def, sineMode_def, point2D_zero, point2D_one, div_one, div_one,
      neg_add, Real.exp_add]
    ring
  rw [setIntegral_unitSquare_of_sep hcont hsep]
  ring

/-- Global $C^\infty$ smoothness of `gaussianPlusSineSource`. -/
theorem contDiff_gaussianPlusSineSource {n : WithTop ℕ∞} (x₀ y₀ : ℝ) (k₁ k₂ : ℕ) :
    ContDiff ℝ n (gaussianPlusSineSource x₀ y₀ k₁ k₂) :=
  (contDiff_gaussianSource x₀ y₀).add (contDiff_sinusoidalSource k₁ k₂)

/-- Boundary trace of `gaussianPlusSineSource` on `frontier (rectDomain 1 1)`: the sinusoidal
term vanishes, leaving only `gaussianSource x₀ y₀`. -/
theorem gaussianPlusSineSource_eq_gaussianSource_of_mem_frontier (x₀ y₀ : ℝ) (k₁ k₂ : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier (rectDomain 1 1)) :
    gaussianPlusSineSource x₀ y₀ k₁ k₂ p = gaussianSource x₀ y₀ p := by
  rw [gaussianPlusSineSource_def, sinusoidalSource_eq_zero_of_mem_frontier k₁ k₂ hp, add_zero]

/-- Fourier-sine superposition for `gaussianPlusSineSource`. -/
theorem fourierSineCoeff_gaussianPlusSineSource (x₀ y₀ : ℝ) (k₁ k₂ i j : ℕ) :
    fourierSineCoeff 1 1 (gaussianPlusSineSource x₀ y₀ k₁ k₂) i j =
      fourierSineCoeff 1 1 (gaussianSource x₀ y₀) i j +
        fourierSineCoeff 1 1 (sinusoidalSource k₁ k₂) i j := by
  have heq : gaussianPlusSineSource x₀ y₀ k₁ k₂ =
      gaussianSource x₀ y₀ + sinusoidalSource k₁ k₂ := rfl
  have hg_int : IntegrableOn (gaussianSource x₀ y₀) (rectDomain 1 1) volume :=
    (contDiff_gaussianSource x₀ y₀ (n := (0 : WithTop ℕ∞))).continuous.continuousOn
      |>.integrableOn_compact (isCompact_rectDomain 1 1)
  have hs_int : IntegrableOn (sinusoidalSource k₁ k₂) (rectDomain 1 1) volume :=
    (contDiff_sinusoidalSource k₁ k₂ (n := (0 : WithTop ℕ∞))).continuous.continuousOn
      |>.integrableOn_compact (isCompact_rectDomain 1 1)
  rw [heq]
  exact fourierSineCoeff_add hg_int hs_int i j

/-! ### 6. Phase and Spectral Post-Processing Operators -/

/-- Phase and spectral post-processing operator for the sinusoidal and quartic polynomial sources:
$B_{mn} = a_{mn} \exp(-i\pi \frac{m + n}{2}) \frac{(mn)^2}{(m + n)^3}$. -/
noncomputable def sinusoidalPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  a m n * Complex.exp (- Complex.I * Real.pi * (((m : ℂ) + (n : ℂ)) / 2)) *
    (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3)

/-- Definitional unfolding of `sinusoidalPostProcess`. -/
theorem sinusoidalPostProcess_def (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    sinusoidalPostProcess a m n =
      a m n * Complex.exp (- Complex.I * Real.pi * (((m : ℂ) + (n : ℂ)) / 2)) *
        (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3) := by rfl

/-- Exact complex modulus of `sinusoidalPostProcess`. -/
theorem norm_sinusoidalPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖sinusoidalPostProcess a m n‖ =
      ‖a m n‖ * (((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3) := by
  rw [sinusoidalPostProcess_def, norm_mul, norm_mul]
  have hphase : ‖Complex.exp (- Complex.I * Real.pi * (((m : ℂ) + (n : ℂ)) / 2))‖ = 1 := by
    have heq : (- Complex.I * Real.pi * (((m : ℂ) + (n : ℂ)) / 2)) =
        - Complex.I * ((Real.pi * (((m : ℝ) + (n : ℝ)) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_complex_exp_neg_I_mul_ofReal]
  have hspec : ‖(((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3)‖ =
      ((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  rw [hphase, mul_one, hspec]

/-- When $m + n$ is odd and $a_{mn}$ is real-valued, `sinusoidalPostProcess a m n` is purely
imaginary, so its real part vanishes. -/
theorem re_sinusoidalPostProcess_eq_zero_of_odd (a : ℕ → ℕ → ℂ) {m n : ℕ}
    (hodd : Odd (m + n)) (him : (a m n).im = 0) :
    (sinusoidalPostProcess a m n).re = 0 := by
  rcases hodd with ⟨k, hk⟩
  have hcast : ((m : ℂ) + (n : ℂ)) = 2 * (k : ℂ) + 1 := by
    have hnat : ((m + n : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := congrArg Nat.cast hk
    push_cast at hnat
    exact hnat
  have hexp : Complex.exp (- Complex.I * Real.pi * (((m : ℂ) + (n : ℂ)) / 2)) =
      (-1 : ℂ) ^ k * (- Complex.I) := by
    rw [hcast, show - Complex.I * Real.pi * ((2 * (k : ℂ) + 1) / 2) =
        (- ((k : ℂ) * Real.pi * Complex.I)) + (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
      Complex.exp_add, complex_exp_neg_nat_mul_pi_mul_I k, Complex.exp_mul_I]
    simp
  have ha : a m n = ((a m n).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hspec : (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3) =
      ((((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) := by
    push_cast; rfl
  have hsign : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [sinusoidalPostProcess_def, hexp, ha, hspec, hsign]
  have hprod : ((a m n).re : ℂ) * ((((-1 : ℝ) ^ k : ℝ) : ℂ) * (- Complex.I)) *
      ((((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) =
      ((- ((a m n).re * (-1 : ℝ) ^ k *
        (((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hprod, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Exact even-sum sign reduction of `sinusoidalPostProcess` when $m + n = 2k$. -/
theorem sinusoidalPostProcess_of_even (a : ℕ → ℕ → ℂ) {m n k : ℕ} (heven : m + n = 2 * k) :
    sinusoidalPostProcess a m n =
      (-1 : ℂ) ^ k * a m n * (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3) := by
  have hcast : ((m : ℂ) + (n : ℂ)) / 2 = (k : ℂ) := by
    have hnat : ((m + n : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) := congrArg Nat.cast heven
    push_cast at hnat
    rw [hnat]
    ring
  rw [sinusoidalPostProcess_def, hcast,
    show - Complex.I * Real.pi * (k : ℂ) = - ((k : ℂ) * Real.pi * Complex.I) by ring,
    complex_exp_neg_nat_mul_pi_mul_I k]
  ring

/-- Phase and spectral post-processing operator for the spatially anisotropic source:
$B_{mn} = a_{mn} \exp(-i\pi (m + n)) \frac{(mn)^2}{(m + n)^3}$. -/
noncomputable def anisotropicPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  a m n * Complex.exp (- Complex.I * Real.pi * ((m : ℂ) + (n : ℂ))) *
    (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3)

/-- Definitional unfolding of `anisotropicPostProcess`. -/
theorem anisotropicPostProcess_def (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    anisotropicPostProcess a m n =
      a m n * Complex.exp (- Complex.I * Real.pi * ((m : ℂ) + (n : ℂ))) *
        (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3) := by rfl

/-- Exact parity reduction of `anisotropicPostProcess`: the phase factor equals $(-1)^{m+n}$. -/
theorem anisotropicPostProcess_eq_neg_one_pow (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    anisotropicPostProcess a m n =
      (-1 : ℂ) ^ (m + n) * a m n * (((m * n : ℕ) : ℂ) ^ 2 / ((m + n : ℕ) : ℂ) ^ 3) := by
  rw [anisotropicPostProcess_def,
    show - Complex.I * Real.pi * ((m : ℂ) + (n : ℂ)) =
      - (((m + n : ℕ) : ℂ) * Real.pi * Complex.I) by push_cast; ring,
    complex_exp_neg_nat_mul_pi_mul_I (m + n)]
  ring

/-- Exact complex modulus of `anisotropicPostProcess`. -/
theorem norm_anisotropicPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖anisotropicPostProcess a m n‖ =
      ‖a m n‖ * (((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3) := by
  rw [anisotropicPostProcess_eq_neg_one_pow, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]

/-- Sharp AM-GM modulus upper bound
$\|B_{mn}\| \le \|a_{mn}\| \cdot \frac{m + n}{16}$ for `anisotropicPostProcess`. -/
theorem norm_anisotropicPostProcess_le (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖anisotropicPostProcess a m n‖ ≤ ‖a m n‖ * (((m : ℝ) + (n : ℝ)) / 16) := by
  rw [norm_anisotropicPostProcess]
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    simp
  · have hs_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by exact_mod_cast hpos
    have ham : 4 * ((m : ℝ) * (n : ℝ)) ≤ ((m : ℝ) + (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    have hmn_nonneg : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
    have hsq : ((m : ℝ) * (n : ℝ)) ^ 2 ≤ (((m : ℝ) + (n : ℝ)) ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ hmn_nonneg (by linarith) 2
    have hratio : ((m * n : ℕ) : ℝ) ^ 2 / ((m + n : ℕ) : ℝ) ^ 3 ≤
        ((m : ℝ) + (n : ℝ)) / 16 := by
      push_cast
      rw [div_le_div_iff₀ (pow_pos hs_pos 3) (by norm_num)]
      have h16 : 16 * ((m : ℝ) * (n : ℝ)) ^ 2 ≤ ((m : ℝ) + (n : ℝ)) ^ 4 := by
        linarith
      nlinarith [pow_pos hs_pos 3]
    exact mul_le_mul_of_nonneg_left hratio (norm_nonneg _)

/-- Phase post-processing operator for the Gaussian source:
$B_{mn} = a_{mn} \exp(-i\pi \frac{mn}{2})$. -/
noncomputable def gaussianPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  a m n * Complex.exp (- Complex.I * Real.pi * (((m * n : ℕ) : ℂ) / 2))

/-- Definitional unfolding of `gaussianPostProcess`. -/
theorem gaussianPostProcess_def (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    gaussianPostProcess a m n =
      a m n * Complex.exp (- Complex.I * Real.pi * (((m * n : ℕ) : ℂ) / 2)) := by rfl

/-- Pointwise unit-modulus preservation of `gaussianPostProcess`:
$\|B_{mn}\| = \|a_{mn}\|$. -/
theorem norm_gaussianPostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖gaussianPostProcess a m n‖ = ‖a m n‖ := by
  rw [gaussianPostProcess_def, norm_mul]
  have heq : (- Complex.I * Real.pi * (((m * n : ℕ) : ℂ) / 2)) =
      - Complex.I * ((Real.pi * (((m * n : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, norm_complex_exp_neg_I_mul_ofReal, mul_one]

/-- Finite $\ell^2$-norm preservation of `gaussianPostProcess` over any finite index product
$s \times t \subset \mathbb{N}^2$. -/
theorem sum_norm_sq_gaussianPostProcess (a : ℕ → ℕ → ℂ) (s t : Finset ℕ) :
    ∑ m ∈ s, ∑ n ∈ t, ‖gaussianPostProcess a m n‖ ^ 2 =
      ∑ m ∈ s, ∑ n ∈ t, ‖a m n‖ ^ 2 := by
  simp_rw [norm_gaussianPostProcess]

/-- Phase and spectral post-processing operator for the Gaussian-plus-sinusoidal source:
$B_{mn} = a_{mn} \exp(-i\pi mn) \frac{(mn)^2}{(m^2 + n^2)^{3/2}}$. -/
noncomputable def gaussianSinePostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  a m n * Complex.exp (- Complex.I * Real.pi * ((m * n : ℕ) : ℂ)) *
    (((m * n : ℕ) : ℂ) ^ 2 / ((((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ))

/-- Definitional unfolding of `gaussianSinePostProcess`. -/
theorem gaussianSinePostProcess_def (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    gaussianSinePostProcess a m n =
      a m n * Complex.exp (- Complex.I * Real.pi * ((m * n : ℕ) : ℂ)) *
        (((m * n : ℕ) : ℂ) ^ 2 / ((((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
  rfl

/-- Exact parity reduction of `gaussianSinePostProcess`: the phase factor equals $(-1)^{mn}$. -/
theorem gaussianSinePostProcess_eq_neg_one_pow (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    gaussianSinePostProcess a m n =
      (-1 : ℂ) ^ (m * n) * a m n *
        (((m * n : ℕ) : ℂ) ^ 2 / ((((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
  rw [gaussianSinePostProcess_def,
    show - Complex.I * Real.pi * ((m * n : ℕ) : ℂ) =
      - (((m * n : ℕ) : ℂ) * Real.pi * Complex.I) by ring,
    complex_exp_neg_nat_mul_pi_mul_I (m * n)]
  ring

/-- Exact complex modulus of `gaussianSinePostProcess`. -/
theorem norm_gaussianSinePostProcess (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖gaussianSinePostProcess a m n‖ =
      ‖a m n‖ * (((m * n : ℕ) : ℝ) ^ 2 / ((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [gaussianSinePostProcess_eq_neg_one_pow, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Sharp AM-GM modulus upper bound
$\|B_{mn}\| \le \|a_{mn}\| \frac{\sqrt{m^2 + n^2}}{4}$ for `gaussianSinePostProcess`. -/
theorem norm_gaussianSinePostProcess_le (a : ℕ → ℕ → ℂ) (m n : ℕ) :
    ‖gaussianSinePostProcess a m n‖ ≤
      ‖a m n‖ * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / 4 := by
  rw [norm_gaussianSinePostProcess]
  rcases Nat.eq_zero_or_pos (m * n) with h0 | hpos
  · simp only [h0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero]
    positivity
  · have hm : 0 < m := (Nat.pos_of_mul_pos_right hpos)
    have hn : 0 < n := (Nat.pos_of_mul_pos_left hpos)
    let s : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2
    have hs_pos : 0 < s := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsqrt_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hs_rpow : ((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
      have hcast : ((m ^ 2 + n ^ 2 : ℕ) : ℝ) = s := by push_cast; rfl
      rw [hcast, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have ham : 2 * ((m : ℝ) * (n : ℝ)) ≤ s := by
      dsimp [s]
      nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ))]
    have hsq : ((m : ℝ) * (n : ℝ)) ^ 2 ≤ s ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((m : ℝ) * (n : ℝ))) ham 2
      linarith
    have hratio : ((m * n : ℕ) : ℝ) ^ 2 / ((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.sqrt s / 4 := by
      rw [hs_rpow]
      push_cast
      rw [div_le_div_iff₀ (mul_pos hs_pos hsqrt_pos) (by norm_num)]
      calc
        ((m : ℝ) * (n : ℝ)) ^ 2 * 4 ≤ s ^ 2 := by linarith
        _ = (Real.sqrt s) ^ 2 * s := by rw [hsqrt_sq]; ring
        _ = Real.sqrt s * (s * Real.sqrt s) := by ring
    calc
      ‖a m n‖ * (((m * n : ℕ) : ℝ) ^ 2 / ((m ^ 2 + n ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))
          ≤ ‖a m n‖ * (Real.sqrt s / 4) := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ = ‖a m n‖ * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / 4 := by ring

end Papers.arxiv_2506_07743
