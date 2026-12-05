module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Convolution
public import Papers.arxiv_2502_05128.PartialDataMellin

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Broken-Ray Kernel and Mellin-Convolution Reduction for Partial-Data V-Line Tomography

This module formalizes the two-branch broken-ray polar geometry, the algebraic simplification of
the Section 4 trigonometric kernel $K_n(u)$, and the reduction of the scattered-branch angular
integral to a radial Mellin convolution under standard Lean axioms:

1. **Broken-ray polar geometry and kernel $K_n$**: `scatterPsi`, `branch1Angle`,
   `branch2Angle`, `scatterPoint`, `scatterPolarAngle`, `brokenRayAngularIntegral`, `vLineKernel`,
   `paperKernelTrig`, and the algebraic simplification `paperKernelTrig_eq_vLineKernel`.
2. **Mellin-convolution reduction of the scattered integral**:
   `brokenRayAngularIntegral_eq_mellinMulConv` reducing `brokenRayAngularIntegral θ n u t` to
   `MeasureTheory.mellinMulConv (fun r ↦ (r : ℂ) * u r) (vLineKernel θ n) t`.

## Source correspondence

From `main.tex` (Section 4, Proof of Theorem
`th: Melin transforms for Fourier coefficients`):
- Polar-angle map $\psi(u) = \arcsin(u\sin\theta) + \theta$ and branches
  $\beta_1 = 2\theta - \psi$, $\beta_2 = \pi + \psi$: `scatterPsi`, `branch1Angle`,
  `branch2Angle`.
- Scattered-branch radial kernel $h_n$ (repaired without the spurious $e^{i\theta}$):
  `vLineKernel`, `paperKernelTrig`, `paperKernelTrig_eq_vLineKernel`,
  `brokenRayAngularIntegral_eq_mellinMulConv`.

## Formalization notes

See `Papers/arxiv_2502_05128/README.md` (`## Formalization Notes`, Item 4) for the spurious
$e^{i\theta}$ factor on the piecewise kernel $h_n$ in `main.tex` Theorem 4.3
(`th: Melin transforms for Fourier coefficients`).
-/

@[expose] public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section BrokenRayKernel

/-- Polar-angle helper $\psi_\theta(u) = \arcsin(u \sin \theta) + \theta$. -/
noncomputable def scatterPsi (θ u : ℝ) : ℝ :=
  Real.arcsin (u * Real.sin θ) + θ

lemma scatterPsi_def (θ : ℝ) :
    scatterPsi θ = fun u : ℝ ↦ Real.arcsin (u * Real.sin θ) + θ := rfl

@[simp, grind =]
theorem scatterPsi_apply (θ u : ℝ) :
    scatterPsi θ u = Real.arcsin (u * Real.sin θ) + θ := rfl

/-- First-branch polar angle $\beta_1(u) = 2\theta - \psi_\theta(u) =
\theta - \arcsin(u\sin\theta)$ on the scattered segment $I_1$ ($0 < s < t\cos\theta$). -/
noncomputable def branch1Angle (θ u : ℝ) : ℝ :=
  2 * θ - scatterPsi θ u

lemma branch1Angle_def (θ : ℝ) :
    branch1Angle θ = fun u : ℝ ↦ 2 * θ - scatterPsi θ u := rfl

@[simp, grind =]
theorem branch1Angle_apply (θ u : ℝ) :
    branch1Angle θ u = 2 * θ - scatterPsi θ u := rfl

/-- Second-branch polar angle $\beta_2(u) = \pi + \psi_\theta(u) =
\pi + \theta + \arcsin(u\sin\theta)$ on the scattered segment $I_2$ ($s > t\cos\theta$). -/
noncomputable def branch2Angle (θ u : ℝ) : ℝ :=
  Real.pi + scatterPsi θ u

lemma branch2Angle_def (θ : ℝ) :
    branch2Angle θ = fun u : ℝ ↦ Real.pi + scatterPsi θ u := rfl

@[simp, grind =]
theorem branch2Angle_apply (θ u : ℝ) :
    branch2Angle θ u = Real.pi + scatterPsi θ u := rfl

/-- Point $(t - s\cos\theta, -s\sin\theta)$ along the scattered branch of the rotated broken ray
$BR(0, R - t)$. -/
noncomputable def scatterPoint (t θ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t - s * Real.cos θ, -(s * Real.sin θ)]

lemma scatterPoint_def (t θ : ℝ) :
    scatterPoint t θ = fun s : ℝ ↦ !₂[t - s * Real.cos θ, -(s * Real.sin θ)] := rfl

@[simp, grind =]
theorem scatterPoint_zero (t θ s : ℝ) : scatterPoint t θ s 0 = t - s * Real.cos θ := rfl

@[simp, grind =]
theorem scatterPoint_one (t θ s : ℝ) : scatterPoint t θ s 1 = -(s * Real.sin θ) := rfl

/-- Polar angle of `scatterPoint t θ s` in $(-\pi, \pi]$. -/
noncomputable def scatterPolarAngle (t θ s : ℝ) : ℝ :=
  Complex.arg ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ))

lemma scatterPolarAngle_def (t θ : ℝ) :
    scatterPolarAngle t θ = fun s : ℝ ↦
      Complex.arg ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)) := rfl

@[simp, grind =]
theorem scatterPolarAngle_apply (t θ s : ℝ) :
    scatterPolarAngle t θ s =
      Complex.arg ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)) := rfl

/-- Scattered-branch angular-mode integral $\int_I u(r) e^{in\beta}\,ds$ along $B(0, t)$. -/
noncomputable def brokenRayAngularIntegral (θ : ℝ) (n : ℤ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    u ‖scatterPoint t θ s‖ * Complex.exp (Complex.I * n * scatterPolarAngle t θ s)

lemma brokenRayAngularIntegral_def (θ : ℝ) (n : ℤ) (u : ℝ → ℂ) :
    brokenRayAngularIntegral θ n u = fun t : ℝ ↦
      ∫ s in Set.Ioi (0 : ℝ),
        u ‖scatterPoint t θ s‖ * Complex.exp (Complex.I * n * scatterPolarAngle t θ s) := rfl

@[simp, grind =]
theorem brokenRayAngularIntegral_apply (θ : ℝ) (n : ℤ) (u : ℝ → ℂ) (t : ℝ) :
    brokenRayAngularIntegral θ n u t =
      ∫ s in Set.Ioi (0 : ℝ),
        u ‖scatterPoint t θ s‖ * Complex.exp (Complex.I * n * scatterPolarAngle t θ s) := rfl

/-- Repaired broken-ray Mellin-convolution kernel $K_n(u)$ (without the spurious $e^{i\theta}$
factor): on $(0, 1]$ it equals $(-1)^n e^{in\psi_\theta(u)} / \sqrt{1 - u^2\sin^2\theta}$; on
$(1, 1/\sin\theta)$ it equals
$((-1)^n e^{in\psi_\theta(u)} + e^{in(2\theta - \psi_\theta(u))}) / \sqrt{1 - u^2\sin^2\theta}$;
and $0$ elsewhere. -/
noncomputable def vLineKernel (θ : ℝ) (n : ℤ) (u : ℝ) : ℂ :=
  if 0 < u ∧ u ≤ 1 then
    (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) /
      ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
  else if 1 < u ∧ u < (Real.sin θ)⁻¹ then
    ((-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
      Complex.exp (Complex.I * n * branch1Angle θ u)) /
      ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
  else 0

lemma vLineKernel_def (θ : ℝ) (n : ℤ) :
    vLineKernel θ n = fun u : ℝ ↦
      if 0 < u ∧ u ≤ 1 then
        (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) /
          ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
      else if 1 < u ∧ u < (Real.sin θ)⁻¹ then
        ((-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
          Complex.exp (Complex.I * n * branch1Angle θ u)) /
          ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
      else 0 := rfl

@[simp, grind =]
theorem vLineKernel_apply (θ : ℝ) (n : ℤ) (u : ℝ) :
    vLineKernel θ n u =
      if 0 < u ∧ u ≤ 1 then
        (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) /
          ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
      else if 1 < u ∧ u < (Real.sin θ)⁻¹ then
        ((-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ u) +
          Complex.exp (Complex.I * n * branch1Angle θ u)) /
          ((Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ)
      else 0 := rfl

/-- The explicit trigonometric Jacobian kernel (stripped of the erroneous $e^{i\theta}$ factor). -/
noncomputable def paperKernelTrig (θ : ℝ) (n : ℤ) (u : ℝ) : ℂ :=
  let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
  let ψ : ℝ := scatterPsi θ u
  let β₁ : ℝ := branch1Angle θ u
  let t2 : ℂ := (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * ψ) *
    (((1 + u * Real.cos ψ + u ^ 2 * Real.sin ψ * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 + 2 * u * Real.cos ψ) : ℝ) : ℂ)
  let t1 : ℂ := Complex.exp (Complex.I * n * β₁) *
    (((1 - u * Real.cos β₁ + u ^ 2 * Real.sin β₁ * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos β₁) : ℝ) : ℂ)
  if 0 < u ∧ u ≤ 1 then t2
  else if 1 < u ∧ u < (Real.sin θ)⁻¹ then t2 - t1
  else 0

lemma paperKernelTrig_def (θ : ℝ) (n : ℤ) :
    paperKernelTrig θ n = fun u : ℝ ↦
      let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
      let ψ : ℝ := scatterPsi θ u
      let β₁ : ℝ := branch1Angle θ u
      let t2 : ℂ := (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * ψ) *
        (((1 + u * Real.cos ψ + u ^ 2 * Real.sin ψ * (Real.sin θ / q)) /
          Real.sqrt (1 + u ^ 2 + 2 * u * Real.cos ψ) : ℝ) : ℂ)
      let t1 : ℂ := Complex.exp (Complex.I * n * β₁) *
        (((1 - u * Real.cos β₁ + u ^ 2 * Real.sin β₁ * (Real.sin θ / q)) /
          Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos β₁) : ℝ) : ℂ)
      if 0 < u ∧ u ≤ 1 then t2
      else if 1 < u ∧ u < (Real.sin θ)⁻¹ then t2 - t1
      else 0 := rfl

private lemma trig_scatterPsi_eq {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hu₀ : 0 < u) (hu₁ : u < (Real.sin θ)⁻¹) :
    let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
    let ψ : ℝ := scatterPsi θ u
    Real.cos ψ = q * Real.cos θ - u * Real.sin θ ^ 2 ∧
      Real.sin ψ = q * Real.sin θ + u * Real.sin θ * Real.cos θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hu₁ hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu₀.le hsin_pos.le
  have hsin_arc : Real.sin (Real.arcsin (u * Real.sin θ)) = u * Real.sin θ :=
    Real.sin_arcsin (by linarith) hlt1.le
  have hcos_arc : Real.cos (Real.arcsin (u * Real.sin θ)) =
      Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.cos_arcsin, mul_pow]
  dsimp only
  rw [scatterPsi_apply, Real.cos_add, Real.sin_add, hcos_arc, hsin_arc]
  refine ⟨by ring, by ring⟩

private lemma trig_branch1Angle_eq {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hu₀ : 0 < u) (hu₁ : u < (Real.sin θ)⁻¹) :
    let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
    let β₁ : ℝ := branch1Angle θ u
    Real.cos β₁ = q * Real.cos θ + u * Real.sin θ ^ 2 ∧
      Real.sin β₁ = q * Real.sin θ - u * Real.sin θ * Real.cos θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hu₁ hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hnn : 0 ≤ u * Real.sin θ := mul_nonneg hu₀.le hsin_pos.le
  have hsin_arc : Real.sin (Real.arcsin (u * Real.sin θ)) = u * Real.sin θ :=
    Real.sin_arcsin (by linarith) hlt1.le
  have hcos_arc : Real.cos (Real.arcsin (u * Real.sin θ)) =
      Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.cos_arcsin, mul_pow]
  have hβ : branch1Angle θ u = θ - Real.arcsin (u * Real.sin θ) := by
    rw [branch1Angle_apply, scatterPsi_apply]; ring
  dsimp only
  rw [hβ, Real.cos_sub, Real.sin_sub, hcos_arc, hsin_arc]
  refine ⟨by ring, by ring⟩

private lemma paperKernelTrig_t2_factor {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hu₀ : 0 < u) (hu₁ : u < (Real.sin θ)⁻¹) :
    let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
    let ψ : ℝ := scatterPsi θ u
    (1 + u * Real.cos ψ + u ^ 2 * Real.sin ψ * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 + 2 * u * Real.cos ψ) = q⁻¹ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hu₁ hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hq2_pos : 0 < 1 - u ^ 2 * Real.sin θ ^ 2 := by
    have hmul_pos : 0 ≤ u * Real.sin θ := mul_nonneg hu₀.le hsin_pos.le
    nlinarith
  set q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hq2_pos
  have hq_sq : q ^ 2 = 1 - u ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hq2_pos.le
  obtain ⟨hcosψ, hsinψ⟩ := trig_scatterPsi_eq hθ₀ hθ₁ hu₀ hu₁
  change (1 + u * Real.cos (scatterPsi θ u) +
      u ^ 2 * Real.sin (scatterPsi θ u) * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 + 2 * u * Real.cos (scatterPsi θ u)) = q⁻¹
  have hrad_eq : 1 + u ^ 2 + 2 * u * Real.cos (scatterPsi θ u) = (q + u * Real.cos θ) ^ 2 := by
    rw [hcosψ]
    linear_combination -hq_sq - u ^ 2 * Real.cos_sq_add_sin_sq θ
  have hden_pos : 0 < q + u * Real.cos θ := by positivity
  have hq_def : Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) = q := rfl
  rw [hrad_eq, Real.sqrt_sq hden_pos.le, hcosψ, hsinψ, hq_def]
  field_simp [hq_pos.ne', hden_pos.ne']
  linear_combination (u * Real.cos θ) * hq_sq

private lemma paperKernelTrig_t1_factor {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (hu₀ : 1 < u) (hu₁ : u < (Real.sin θ)⁻¹) :
    let q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
    let β₁ : ℝ := branch1Angle θ u
    (1 - u * Real.cos β₁ + u ^ 2 * Real.sin β₁ * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos β₁) = -q⁻¹ := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu₀
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hlt1 : u * Real.sin θ < 1 := calc
    u * Real.sin θ < (Real.sin θ)⁻¹ * Real.sin θ := mul_lt_mul_of_pos_right hu₁ hsin_pos
    _ = 1 := inv_mul_cancel₀ hsin_pos.ne'
  have hq2_pos : 0 < 1 - u ^ 2 * Real.sin θ ^ 2 := by
    have hmul_pos : 0 ≤ u * Real.sin θ := mul_nonneg hu_pos.le hsin_pos.le
    nlinarith
  set q : ℝ := Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hq2_pos
  have hq_sq : q ^ 2 = 1 - u ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hq2_pos.le
  obtain ⟨hcosβ, hsinβ⟩ := trig_branch1Angle_eq hθ₀ hθ₁ hu_pos hu₁
  change (1 - u * Real.cos (branch1Angle θ u) +
      u ^ 2 * Real.sin (branch1Angle θ u) * (Real.sin θ / q)) /
      Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos (branch1Angle θ u)) = -q⁻¹
  have hrad_eq : 1 + u ^ 2 - 2 * u * Real.cos (branch1Angle θ u) = (u * Real.cos θ - q) ^ 2 := by
    rw [hcosβ]
    linear_combination -hq_sq - u ^ 2 * Real.cos_sq_add_sin_sq θ
  have hden_sq : q ^ 2 < (u * Real.cos θ) ^ 2 := by
    have h1 : 1 < u ^ 2 := by nlinarith
    have hdiff : (u * Real.cos θ) ^ 2 - q ^ 2 = u ^ 2 - 1 := by
      rw [hq_sq]
      linear_combination u ^ 2 * Real.cos_sq_add_sin_sq θ
    linarith
  have hden_pos : 0 < u * Real.cos θ - q := by
    nlinarith [mul_nonneg hu_pos.le hcos_pos.le, hq_pos]
  have hq_def : Real.sqrt (1 - u ^ 2 * Real.sin θ ^ 2) = q := rfl
  rw [hrad_eq, Real.sqrt_sq hden_pos.le, hcosβ, hsinβ, hq_def]
  field_simp [hq_pos.ne', hden_pos.ne']
  linear_combination -(u * Real.cos θ) * hq_sq

/-- Algebraic simplification of `paperKernelTrig`: the trigonometric Jacobian factors cancel
identically to $\pm 1 / \sqrt{1 - u^2 \sin^2\theta}$, so `paperKernelTrig θ n u = vLineKernel θ n u`
for all $u \in \mathbb{R}$. -/
theorem paperKernelTrig_eq_vLineKernel {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (u : ℝ) :
    paperKernelTrig θ n u = vLineKernel θ n u := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < 1 := by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hinv_gt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
  rw [paperKernelTrig_def, vLineKernel_apply]
  dsimp only
  split_ifs with h1 h2
  · have hu₁ : u < (Real.sin θ)⁻¹ := h1.2.trans_lt hinv_gt
    rw [paperKernelTrig_t2_factor hθ₀ hθ₁ h1.1 hu₁]
    push_cast
    rw [div_eq_mul_inv]
  · have hu₀ : 0 < u := lt_trans zero_lt_one h2.1
    rw [paperKernelTrig_t2_factor hθ₀ hθ₁ hu₀ h2.2,
      paperKernelTrig_t1_factor hθ₀ hθ₁ h2.1 h2.2]
    push_cast
    ring
  · rfl

private lemma norm_sq_scatterPoint (t θ s : ℝ) :
    ‖scatterPoint t θ s‖ ^ 2 = (s - t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [scatterPoint_zero, scatterPoint_one]
  linear_combination (s ^ 2 - t ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma scatterComplex_re (t θ s : ℝ) :
    ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)).re =
      t - s * Real.cos θ := by
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma scatterComplex_im (t θ s : ℝ) :
    ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)).im =
      -(s * Real.sin θ) := by
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma scatterPoint_branch1_norm_and_phase {t θ r : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (ht : 0 < t) (ha : t * Real.sin θ < r) (n : ℤ) :
    let s : ℝ := t * Real.cos θ - Real.sqrt (r ^ 2 - (t * Real.sin θ) ^ 2)
    ‖scatterPoint t θ s‖ = r ∧
      Complex.exp (Complex.I * n * scatterPolarAngle t θ s) =
        Complex.exp (Complex.I * n * branch1Angle θ (t / r)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have ha_pos : 0 < t * Real.sin θ := mul_pos ht hsin_pos
  have hr_pos : 0 < r := ha_pos.trans ha
  have hrad_pos : 0 < r ^ 2 - (t * Real.sin θ) ^ 2 := by nlinarith
  set δ : ℝ := Real.sqrt (r ^ 2 - (t * Real.sin θ) ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hrad_pos
  have hδ_sq : δ ^ 2 = r ^ 2 - (t * Real.sin θ) ^ 2 := Real.sq_sqrt hrad_pos.le
  set s : ℝ := t * Real.cos θ - δ
  have hnorm_sq : ‖scatterPoint t θ s‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_scatterPoint]
    dsimp only [s]
    linear_combination hδ_sq
  have hnorm : ‖scatterPoint t θ s‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hnorm_sq
  refine ⟨hnorm, ?_⟩
  let z : ℂ := (t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)
  have hz_re : z.re = t - s * Real.cos θ := scatterComplex_re t θ s
  have hz_im : z.im = -(s * Real.sin θ) := scatterComplex_im t θ s
  have hz_norm_sq : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, ← sq, ← sq]
    calc (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
          ‖scatterPoint t θ s‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [scatterPoint_zero, scatterPoint_one]
      _ = r ^ 2 := hnorm_sq
  have hz_norm : ‖z‖ = r := (sq_eq_sq₀ (norm_nonneg z) hr_pos.le).mp hz_norm_sq
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr_pos.ne')
  have hu_pos : 0 < t / r := div_pos ht hr_pos
  have hu_lt : t / r < (Real.sin θ)⁻¹ := calc
    t / r = (t * Real.sin θ) / (r * Real.sin θ) := by field_simp [hsin_pos.ne']
    _ < r / (r * Real.sin θ) := div_lt_div_of_pos_right ha (mul_pos hr_pos hsin_pos)
    _ = (Real.sin θ)⁻¹ := by field_simp [hr_pos.ne']
  have hq_eq : Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2) = δ / r := by
    have h1 : 1 - (t / r) ^ 2 * Real.sin θ ^ 2 = (δ / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linear_combination -hδ_sq
    rw [h1, Real.sqrt_sq (div_nonneg hδ_pos.le hr_pos.le)]
  obtain ⟨hcosβ, hsinβ⟩ := trig_branch1Angle_eq hθ₀ hθ₁ hu_pos hu_lt
  rw [hq_eq] at hcosβ hsinβ
  have hz_div : z / (r : ℂ) = Complex.exp (Complex.I * branch1Angle θ (t / r)) := by
    have hexp : Complex.exp (Complex.I * branch1Angle θ (t / r)) =
        (Real.cos (branch1Angle θ (t / r)) : ℂ) +
          Complex.I * (Real.sin (branch1Angle θ (t / r)) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hexp_re : ((Real.cos (branch1Angle θ (t / r)) : ℂ) +
        Complex.I * (Real.sin (branch1Angle θ (t / r)) : ℂ)).re =
        Real.cos (branch1Angle θ (t / r)) := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hexp_im : ((Real.cos (branch1Angle θ (t / r)) : ℂ) +
        Complex.I * (Real.sin (branch1Angle θ (t / r)) : ℂ)).im =
        Real.sin (branch1Angle θ (t / r)) := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp]
    refine Complex.ext ?_ ?_
    · rw [Complex.div_ofReal_re, hz_re, hexp_re, hcosβ]
      field_simp [hr_pos.ne']
      dsimp only [s]
      linear_combination -t * Real.cos_sq_add_sin_sq θ
    · rw [Complex.div_ofReal_im, hz_im, hexp_im, hsinβ]
      field_simp [hr_pos.ne']
      dsimp only [s]
      ring
  have hbase : Complex.exp (scatterPolarAngle t θ s * Complex.I) =
      Complex.exp (branch1Angle θ (t / r) * Complex.I) := by
    change Complex.exp (Complex.arg z * Complex.I) = _
    rw [Complex.exp_arg_mul_I hz_ne, hz_norm, hz_div, mul_comm Complex.I]
  have hzpow := congrArg (fun w : ℂ ↦ w ^ n) hbase
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul] at hzpow
  simpa only [mul_comm Complex.I, mul_assoc] using hzpow

private lemma scatterPoint_branch2_norm_and_phase {t θ r : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) (ht : 0 < t) (ha : t * Real.sin θ < r) (n : ℤ) :
    let s : ℝ := t * Real.cos θ + Real.sqrt (r ^ 2 - (t * Real.sin θ) ^ 2)
    ‖scatterPoint t θ s‖ = r ∧
      Complex.exp (Complex.I * n * scatterPolarAngle t θ s) =
        (-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ (t / r)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have ha_pos : 0 < t * Real.sin θ := mul_pos ht hsin_pos
  have hr_pos : 0 < r := ha_pos.trans ha
  have hrad_pos : 0 < r ^ 2 - (t * Real.sin θ) ^ 2 := by nlinarith
  set δ : ℝ := Real.sqrt (r ^ 2 - (t * Real.sin θ) ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hrad_pos
  have hδ_sq : δ ^ 2 = r ^ 2 - (t * Real.sin θ) ^ 2 := Real.sq_sqrt hrad_pos.le
  set s : ℝ := t * Real.cos θ + δ
  have hnorm_sq : ‖scatterPoint t θ s‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_scatterPoint]
    dsimp only [s]
    linear_combination hδ_sq
  have hnorm : ‖scatterPoint t θ s‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hnorm_sq
  refine ⟨hnorm, ?_⟩
  let z : ℂ := (t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)
  have hz_re : z.re = t - s * Real.cos θ := scatterComplex_re t θ s
  have hz_im : z.im = -(s * Real.sin θ) := scatterComplex_im t θ s
  have hz_norm_sq : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im, ← sq, ← sq]
    calc (t - s * Real.cos θ) ^ 2 + (-(s * Real.sin θ)) ^ 2 =
          ‖scatterPoint t θ s‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [scatterPoint_zero, scatterPoint_one]
      _ = r ^ 2 := hnorm_sq
  have hz_norm : ‖z‖ = r := (sq_eq_sq₀ (norm_nonneg z) hr_pos.le).mp hz_norm_sq
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact hr_pos.ne')
  have hu_pos : 0 < t / r := div_pos ht hr_pos
  have hu_lt : t / r < (Real.sin θ)⁻¹ := calc
    t / r = (t * Real.sin θ) / (r * Real.sin θ) := by field_simp [hsin_pos.ne']
    _ < r / (r * Real.sin θ) := div_lt_div_of_pos_right ha (mul_pos hr_pos hsin_pos)
    _ = (Real.sin θ)⁻¹ := by field_simp [hr_pos.ne']
  have hq_eq : Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2) = δ / r := by
    have h1 : 1 - (t / r) ^ 2 * Real.sin θ ^ 2 = (δ / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linear_combination -hδ_sq
    rw [h1, Real.sqrt_sq (div_nonneg hδ_pos.le hr_pos.le)]
  obtain ⟨hcosψ, hsinψ⟩ := trig_scatterPsi_eq hθ₀ hθ₁ hu_pos hu_lt
  rw [hq_eq] at hcosψ hsinψ
  have hz_div : z / (r : ℂ) = -Complex.exp (Complex.I * scatterPsi θ (t / r)) := by
    have hexp : Complex.exp (Complex.I * scatterPsi θ (t / r)) =
        (Real.cos (scatterPsi θ (t / r)) : ℂ) +
          Complex.I * (Real.sin (scatterPsi θ (t / r)) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hexp_re : (-((Real.cos (scatterPsi θ (t / r)) : ℂ) +
        Complex.I * (Real.sin (scatterPsi θ (t / r)) : ℂ))).re =
        -Real.cos (scatterPsi θ (t / r)) := by
      rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hexp_im : (-((Real.cos (scatterPsi θ (t / r)) : ℂ) +
        Complex.I * (Real.sin (scatterPsi θ (t / r)) : ℂ))).im =
        -Real.sin (scatterPsi θ (t / r)) := by
      rw [Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp]
    refine Complex.ext ?_ ?_
    · rw [Complex.div_ofReal_re, hz_re, hexp_re, hcosψ]
      field_simp [hr_pos.ne']
      dsimp only [s]
      linear_combination -t * Real.cos_sq_add_sin_sq θ
    · rw [Complex.div_ofReal_im, hz_im, hexp_im, hsinψ]
      field_simp [hr_pos.ne']
      dsimp only [s]
      ring
  have hbase : Complex.exp (scatterPolarAngle t θ s * Complex.I) =
      (-1 : ℂ) * Complex.exp (scatterPsi θ (t / r) * Complex.I) := by
    change Complex.exp (Complex.arg z * Complex.I) = _
    rw [Complex.exp_arg_mul_I hz_ne, hz_norm, hz_div, mul_comm Complex.I, neg_one_mul]
  have hzpow := congrArg (fun w : ℂ ↦ w ^ n) hbase
  rw [mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul] at hzpow
  simpa only [mul_comm Complex.I, mul_assoc] using hzpow

private lemma sqrt_sub_sq_deriv {a r : ℝ} (ha : a < r) (ha0 : 0 ≤ a) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - a ^ 2))
      (r / Real.sqrt (r ^ 2 - a ^ 2)) r := by
  have hr2 : 0 < r ^ 2 - a ^ 2 := by nlinarith
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 - a ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).sub_const (a ^ 2))
  have hsq : Real.sqrt (r ^ 2 - a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  refine ((Real.hasDerivAt_sqrt hr2.ne').comp r hd).congr_deriv ?_
  field_simp [hsq]

/-- **Mellin-convolution reduction of the scattered integral**: for $0 < \theta < \pi / 2$, $t > 0$,
and any complex-valued function $u$ continuous on $[0, \infty)$ vanishing for $r \ge R$, the
scattered-branch angular-mode integral `brokenRayAngularIntegral θ n u t` equals the radial Mellin
convolution `MeasureTheory.mellinMulConv (fun r ↦ (r : ℂ) * u r) (vLineKernel θ n) t`. -/
theorem brokenRayAngularIntegral_eq_mellinMulConv {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {u : ℝ → ℂ} (hu_cont : ContinuousOn u (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) (hu_supp : ∀ r : ℝ, R ≤ r → u r = 0)
    {t : ℝ} (ht : 0 < t) :
    brokenRayAngularIntegral θ n u t =
      MeasureTheory.mellinMulConv (fun r : ℝ ↦ (r : ℂ) * u r) (vLineKernel θ n) t := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  set a : ℝ := t * Real.sin θ
  set s₀ : ℝ := t * Real.cos θ
  have ha_pos : 0 < a := mul_pos ht hsin_pos
  have hs₀_pos : 0 < s₀ := mul_pos ht hcos_pos
  have ha_lt_t : a < t := by
    calc a = t * Real.sin θ := rfl
      _ < t * 1 := mul_lt_mul_of_pos_left hsin_lt ht
      _ = t := mul_one t
  have ha2_s2 : a ^ 2 + s₀ ^ 2 = t ^ 2 := by
    dsimp only [a, s₀]
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq θ
  let F : ℝ → ℂ := fun s ↦
    u ‖scatterPoint t θ s‖ * Complex.exp (Complex.I * n * scatterPolarAngle t θ s)
  have hF_zero : ∀ s : ℝ, R + t ≤ s → F s = 0 := fun s hs ↦ by
    have hnorm : R ≤ ‖scatterPoint t θ s‖ := by
      have hs₀_le_t : s₀ ≤ t := by
        have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
        calc s₀ = t * Real.cos θ := rfl
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left hcos_le ht.le
          _ = t := mul_one t
      have hdiff : R ≤ s - s₀ := by linarith
      have hsq : R ^ 2 ≤ ‖scatterPoint t θ s‖ ^ 2 := by
        rw [norm_sq_scatterPoint]
        have h1 : R ^ 2 ≤ (s - s₀) ^ 2 := by nlinarith
        linarith [sq_nonneg a]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    simp [F, hu_supp _ hnorm]
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    have hnorm_cont : Continuous (fun s : ℝ ↦ ‖scatterPoint t θ s‖) := by
      have hsp : Continuous (scatterPoint t θ) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
      exact continuous_norm.comp hsp
    have hu_comp : ContinuousOn (fun s : ℝ ↦ u ‖scatterPoint t θ s‖) (Set.Ici 0) :=
      hu_cont.comp hnorm_cont.continuousOn fun _ _ ↦ norm_nonneg _
    have harg_cont : ContinuousOn (scatterPolarAngle t θ) (Set.Ici 0) := by
      refine continuousOn_of_forall_continuousAt fun s hs ↦ ?_
      let z : ℝ → ℂ := fun r ↦ (t - r * Real.cos θ : ℂ) + Complex.I * (-(r * Real.sin θ) : ℂ)
      have hz_slit : z s ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
        · left
          dsimp only [z]
          simp only [Complex.ofReal_zero, zero_mul, neg_zero, mul_zero, add_zero, sub_zero,
            Complex.ofReal_re]
          exact ht
        · right
          change ((t - s * Real.cos θ : ℂ) + Complex.I * (-(s * Real.sin θ) : ℂ)).im ≠ 0
          rw [scatterComplex_im]
          linarith [mul_pos hs_pos hsin_pos]
      exact (Complex.continuousAt_arg hz_slit).comp (by fun_prop)
    exact hu_comp.mul (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul continuousOn_const).mul
        (Complex.continuous_ofReal.comp_continuousOn harg_cont)))
  have hF_int_Ioi : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    have hIcc : MeasureTheory.IntegrableOn F (Set.Icc 0 (R + t)) :=
      (hF_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hIoc : MeasureTheory.Integrable (Set.indicator (Set.Ioc 0 (R + t)) F) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        (hIcc.mono_set Set.Ioc_subset_Icc_self)
    refine (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp
      (hIoc.congr (Filter.Eventually.of_forall fun s ↦ ?_))
    by_cases hs0 : 0 < s
    · by_cases hsS : s ≤ R + t
      · simp [hs0, hsS]
      · push Not at hsS
        simp [hs0, hsS.not_ge, hF_zero s hsS.le]
    · simp [hs0]
  have hF_int₁ : MeasureTheory.IntegrableOn F (Set.Ioo 0 s₀) :=
    hF_int_Ioi.mono_set Set.Ioo_subset_Ioi_self
  have hF_int₂ : MeasureTheory.IntegrableOn F (Set.Ioi s₀) :=
    hF_int_Ioi.mono_set (Set.Ioi_subset_Ioi hs₀_pos.le)
  have hsplit : brokenRayAngularIntegral θ n u t =
      (∫ s in Set.Ioo 0 s₀, F s) + ∫ s in Set.Ioi s₀, F s := by
    rw [brokenRayAngularIntegral_apply]
    change ∫ s in Set.Ioi 0, F s = _
    have hdisj : Disjoint (Set.Ioo 0 s₀) (Set.Ici s₀) :=
      Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.2, Set.mem_Ici.mp hy]
    have hunion : Set.Ioo 0 s₀ ∪ Set.Ici s₀ = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h)
        · exact h1
        · exact hs₀_pos.trans_le h
      · intro hx
        rcases lt_or_ge x s₀ with hlt | hge
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr hge
    have hF_int_Ici : MeasureTheory.IntegrableOn F (Set.Ici s₀) :=
      hF_int_Ioi.mono_set (Set.Ici_subset_Ioi.mpr hs₀_pos)
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hF_int₁ hF_int_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  let φ₁ : ℝ → ℝ := fun r ↦ s₀ - Real.sqrt (r ^ 2 - a ^ 2)
  let φ₁' : ℝ → ℝ := fun r ↦ -(r / Real.sqrt (r ^ 2 - a ^ 2))
  let φ₂ : ℝ → ℝ := fun r ↦ s₀ + Real.sqrt (r ^ 2 - a ^ 2)
  let φ₂' : ℝ → ℝ := fun r ↦ r / Real.sqrt (r ^ 2 - a ^ 2)
  have hφ₁_deriv : ∀ r ∈ Set.Ioo a t, HasDerivWithinAt φ₁ (φ₁' r) (Set.Ioo a t) r :=
    fun r hr ↦ ((sqrt_sub_sq_deriv hr.1 ha_pos.le).const_sub s₀).hasDerivWithinAt
  have hφ₁_ne : ∀ r ∈ Set.Ioo a t, φ₁' r ≠ 0 := fun r hr ↦ by
    have hr_pos : 0 < r := ha_pos.trans hr.1
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1])
    exact neg_ne_zero.mpr (div_pos hr_pos hsq_pos).ne'
  have hφ₁_inj : Set.InjOn φ₁ (Set.Ioo a t) := by
    have hanti : StrictAntiOn φ₁ (Set.Ioo a t) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only [φ₁]
      have hsq : r₁ ^ 2 - a ^ 2 < r₂ ^ 2 - a ^ 2 := by nlinarith [hr₁.1, ha_pos]
      linarith [Real.sqrt_lt_sqrt (by nlinarith [hr₁.1, ha_pos]) hsq]
    exact hanti.injOn
  have hφ₁_img : φ₁ '' Set.Ioo a t = Set.Ioo 0 s₀ := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨r, ⟨har, hrt⟩, rfl⟩
      have hrad_pos : 0 < r ^ 2 - a ^ 2 := by nlinarith
      have hrad_lt : r ^ 2 - a ^ 2 < s₀ ^ 2 := by nlinarith [ha2_s2]
      have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hrad_pos
      have hsq_lt : Real.sqrt (r ^ 2 - a ^ 2) < s₀ :=
        (Real.sqrt_lt' hs₀_pos).mpr hrad_lt
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hs0, hss₀⟩
      let r : ℝ := Real.sqrt ((s₀ - s) ^ 2 + a ^ 2)
      have hr2_gt : a ^ 2 < (s₀ - s) ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hss₀)]
      have hr2_lt : (s₀ - s) ^ 2 + a ^ 2 < t ^ 2 := by nlinarith [ha2_s2]
      refine ⟨r, ⟨(Real.lt_sqrt_of_sq_lt hr2_gt).trans_eq (by simp [r]),
        (Real.sqrt_lt' ht).mpr hr2_lt⟩, ?_⟩
      have hr_sq : r ^ 2 = (s₀ - s) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [φ₁]
      rw [show r ^ 2 - a ^ 2 = (s₀ - s) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      ring
  have hφ₂_deriv : ∀ r ∈ Set.Ioi a, HasDerivWithinAt φ₂ (φ₂' r) (Set.Ioi a) r :=
    fun r hr ↦ ((sqrt_sub_sq_deriv hr ha_pos.le).const_add s₀).hasDerivWithinAt
  have hφ₂_ne : ∀ r ∈ Set.Ioi a, φ₂' r ≠ 0 := fun r hr ↦ by
    have hr_pos : 0 < r := ha_pos.trans hr
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp hr])
    exact (div_pos hr_pos hsq_pos).ne'
  have hφ₂_inj : Set.InjOn φ₂ (Set.Ioi a) := by
    have hmono : StrictMonoOn φ₂ (Set.Ioi a) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only [φ₂]
      have hsq : r₁ ^ 2 - a ^ 2 < r₂ ^ 2 - a ^ 2 := by nlinarith [Set.mem_Ioi.mp hr₁, ha_pos]
      linarith [Real.sqrt_lt_sqrt (by nlinarith [Set.mem_Ioi.mp hr₁, ha_pos]) hsq]
    exact hmono.injOn
  have hφ₂_img : φ₂ '' Set.Ioi a = Set.Ioi s₀ := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨r, har, rfl⟩
      have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      linarith
    · intro hss₀
      let r : ℝ := Real.sqrt ((s - s₀) ^ 2 + a ^ 2)
      have hr2_gt : a ^ 2 < (s - s₀) ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hss₀)]
      refine ⟨r, Real.lt_sqrt_of_sq_lt hr2_gt, ?_⟩
      have hr_sq : r ^ 2 = (s - s₀) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [φ₂]
      rw [show r ^ 2 - a ^ 2 = (s - s₀) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      ring
  let B₁ : ℝ → ℂ := fun r ↦
    u r * (Complex.exp (Complex.I * n * branch1Angle θ (t / r)) /
      ((Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ))
  let B₂ : ℝ → ℂ := fun r ↦
    u r * ((-1 : ℂ) ^ n * Complex.exp (Complex.I * n * scatterPsi θ (t / r)) /
      ((Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2) : ℝ) : ℂ))
  have hjac_eq : ∀ {r : ℝ}, a < r →
      r / Real.sqrt (r ^ 2 - a ^ 2) = (Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2))⁻¹ :=
    fun {r} hr ↦ by
      have hr_pos : 0 < r := ha_pos.trans hr
      have hrad_pos : 0 < r ^ 2 - a ^ 2 := by nlinarith
      have h1 : 1 - (t / r) ^ 2 * Real.sin θ ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 := by
        dsimp only [a]; field_simp [hr_pos.ne']
      rw [h1, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hr_pos.le, inv_div]
  have hB₁_int : MeasureTheory.IntegrableOn B₁ (Set.Ioo a t) := by
    have himg := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hφ₁_deriv hφ₁_inj F).mp (hφ₁_img.symm ▸ hF_int₁)
    refine himg.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    have hr_pos : 0 < r := ha_pos.trans hr.1
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1])
    obtain ⟨hn, hp⟩ := scatterPoint_branch1_norm_and_phase hθ₀ hθ₁ ht hr.1 n
    have habs : |φ₁' r| = (Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      dsimp only [φ₁']
      rw [abs_neg, abs_of_pos (div_pos hr_pos hsq_pos), hjac_eq hr.1]
    dsimp only [F, B₁]
    rw [habs, Complex.real_smul, hn, hp]
    push_cast
    ring
  have hB₂_int : MeasureTheory.IntegrableOn B₂ (Set.Ioi a) := by
    have himg := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ₂_deriv hφ₂_inj F).mp (hφ₂_img.symm ▸ hF_int₂)
    refine himg.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := ha_pos.trans hr
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp hr])
    obtain ⟨hn, hp⟩ := scatterPoint_branch2_norm_and_phase hθ₀ hθ₁ ht hr n
    have habs : |φ₂' r| = (Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      dsimp only [φ₂']
      rw [abs_of_pos (div_pos hr_pos hsq_pos), hjac_eq hr]
    dsimp only [F, B₂]
    rw [habs, Complex.real_smul, hn, hp]
    push_cast
    ring
  have hint₁ : (∫ s in Set.Ioo 0 s₀, F s) = ∫ r in Set.Ioo a t, B₁ r := by
    rw [← hφ₁_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (convex_Ioo a t) hφ₁_deriv hφ₁_ne F]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := ha_pos.trans hr.1
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hr.1])
    obtain ⟨hn, hp⟩ := scatterPoint_branch1_norm_and_phase hθ₀ hθ₁ ht hr.1 n
    have habs : |φ₁' r| = (Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      dsimp only [φ₁']
      rw [abs_neg, abs_of_pos (div_pos hr_pos hsq_pos), hjac_eq hr.1]
    dsimp only [F, B₁]
    rw [habs, Complex.real_smul, hn, hp]
    push_cast
    ring
  have hint₂ : (∫ s in Set.Ioi s₀, F s) = ∫ r in Set.Ioi a, B₂ r := by
    rw [← hφ₂_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (convex_Ioi a) hφ₂_deriv hφ₂_ne F]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := ha_pos.trans hr
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - a ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp hr])
    obtain ⟨hn, hp⟩ := scatterPoint_branch2_norm_and_phase hθ₀ hθ₁ ht hr n
    have habs : |φ₂' r| = (Real.sqrt (1 - (t / r) ^ 2 * Real.sin θ ^ 2))⁻¹ := by
      dsimp only [φ₂']
      rw [abs_of_pos (div_pos hr_pos hsq_pos), hjac_eq hr]
    dsimp only [F, B₂]
    rw [habs, Complex.real_smul, hn, hp]
    push_cast
    ring
  let G : ℝ → ℂ := fun r ↦ u r * vLineKernel θ n (t / r)
  have hG_Ioo : ∀ r ∈ Set.Ioo a t, B₁ r + B₂ r = G r := fun r hr ↦ by
    have hr_pos : 0 < r := ha_pos.trans hr.1
    have hdiv_gt : 1 < t / r := (one_lt_div hr_pos).mpr hr.2
    have hdiv_lt : t / r < (Real.sin θ)⁻¹ := calc
      t / r = (t * Real.sin θ) / (r * Real.sin θ) := by field_simp [hsin_pos.ne']
      _ < r / (r * Real.sin θ) := div_lt_div_of_pos_right hr.1 (mul_pos hr_pos hsin_pos)
      _ = (Real.sin θ)⁻¹ := by field_simp [hr_pos.ne']
    dsimp only [G, B₁, B₂]
    rw [vLineKernel_apply]
    split_ifs with h1 h2
    · exfalso; linarith [h1.2, hdiv_gt]
    · ring
    · exfalso; exact h2 ⟨hdiv_gt, hdiv_lt⟩
  have hG_Ici : ∀ r ∈ Set.Ici t, B₂ r = G r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le ht hr
    have hdiv_pos : 0 < t / r := div_pos ht hr_pos
    have hdiv_le : t / r ≤ 1 := (div_le_one hr_pos).mpr hr
    dsimp only [G, B₂]
    rw [vLineKernel_apply]
    split_ifs with h1 h2
    · ring
    · exfalso; exact h1 ⟨hdiv_pos, hdiv_le⟩
    · exfalso; exact h1 ⟨hdiv_pos, hdiv_le⟩
  have hG_Ioc : ∀ r ∈ Set.Ioc 0 a, G r = 0 := fun r hr ↦ by
    have hdiv_ge : (Real.sin θ)⁻¹ ≤ t / r := calc
      (Real.sin θ)⁻¹ = r / (r * Real.sin θ) := by field_simp [hr.1.ne']
      _ ≤ (t * Real.sin θ) / (r * Real.sin θ) :=
          div_le_div_of_nonneg_right (by linarith [hr.2]) (mul_pos hr.1 hsin_pos).le
      _ = t / r := by field_simp [hsin_pos.ne']
    dsimp only [G]
    rw [vLineKernel_apply]
    split_ifs with h1 h2
    · exfalso
      have h1lt : 1 < (Real.sin θ)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt
      linarith [h1.2, hdiv_ge]
    · exfalso; exact not_lt_of_ge hdiv_ge h2.2
    · ring
  have hB₂_Ioo : MeasureTheory.IntegrableOn B₂ (Set.Ioo a t) :=
    hB₂_int.mono_set (fun r hr ↦ hr.1)
  have hB₂_Ici : MeasureTheory.IntegrableOn B₂ (Set.Ici t) :=
    hB₂_int.mono_set (fun r hr ↦ ha_lt_t.trans_le hr)
  have hdisj_at : Disjoint (Set.Ioo a t) (Set.Ici t) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ici.mp hy]
  have hunion_at : Set.Ioo a t ∪ Set.Ici t = Set.Ioi a := by
    ext r; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact ha_lt_t.trans_le h
    · intro hr
      rcases lt_or_ge r t with hlt | hge
      · exact Or.inl ⟨hr, hlt⟩
      · exact Or.inr hge
  have hG_int_Ioo : MeasureTheory.IntegrableOn G (Set.Ioo a t) :=
    (hB₁_int.add hB₂_Ioo).congr_fun hG_Ioo measurableSet_Ioo
  have hG_int_Ici : MeasureTheory.IntegrableOn G (Set.Ici t) :=
    hB₂_Ici.congr_fun hG_Ici measurableSet_Ici
  have hG_int_Ioi_a : MeasureTheory.IntegrableOn G (Set.Ioi a) := by
    rw [← hunion_at]
    exact hG_int_Ioo.union hG_int_Ici
  have hG_int_Ioc : MeasureTheory.IntegrableOn G (Set.Ioc 0 a) :=
    (MeasureTheory.integrableOn_zero (μ := MeasureTheory.volume) (s := Set.Ioc 0 a)).congr_fun
      (fun r hr ↦ (hG_Ioc r hr).symm) measurableSet_Ioc
  have hdisj_0a : Disjoint (Set.Ioc 0 a) (Set.Ioi a) :=
    Set.disjoint_iff_forall_ne.mpr fun x hx y hy _ ↦ by linarith [hx.2, Set.mem_Ioi.mp hy]
  have hunion_0a : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi 0 := by
    ext r; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact ha_pos.trans h
    · intro hr
      rcases le_or_gt r a with hle | hgt
      · exact Or.inl ⟨hr, hle⟩
      · exact Or.inr hgt
  rw [hsplit, hint₁, hint₂, ← hunion_at,
    MeasureTheory.setIntegral_union hdisj_at measurableSet_Ici hB₂_Ioo hB₂_Ici,
    ← add_assoc, ← MeasureTheory.integral_add hB₁_int hB₂_Ioo]
  have hIoo_eq : (∫ r in Set.Ioo a t, B₁ r + B₂ r) = ∫ r in Set.Ioo a t, G r :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hG_Ioo
  have hIci_eq : (∫ r in Set.Ici t, B₂ r) = ∫ r in Set.Ici t, G r :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ici hG_Ici
  rw [hIoo_eq, hIci_eq, ← MeasureTheory.setIntegral_union hdisj_at measurableSet_Ici
    hG_int_Ioo hG_int_Ici, hunion_at]
  have hzero_Ioc : (∫ r in Set.Ioc 0 a, G r) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hG_Ioc
  rw [← zero_add (∫ r in Set.Ioi a, G r), ← hzero_Ioc,
    ← MeasureTheory.setIntegral_union hdisj_0a measurableSet_Ioi hG_int_Ioc hG_int_Ioi_a,
    hunion_0a]
  rw [MeasureTheory.mellinMulConv_comm (fun r : ℝ ↦ (r : ℂ) * u r) (vLineKernel θ n) ht,
    MeasureTheory.mellinMulConv_eq_integral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  rw [Complex.real_smul]
  dsimp only [G]
  push_cast
  field_simp [hr_pos.ne']

end BrokenRayKernel

end Papers.arxiv_2502_05128
