module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.Integrals
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.SchattenNorm
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Rectangular Cauchy Contour Representation (`arXiv:2510.25571v1`)

This module formalizes Step 1 of the paper's contour perturbation framework (Section 3 and
Section 4):
1. Exact Cauchy residue evaluation of the scalar and matrix rectangular contour integral
   `(2π i)⁻¹ ∮_Γ z⁻¹ (zI - A)⁻¹ dz` when `0 ∉ [x₀, x₁]` and no eigenvalue of `A` lies on `Γ`,
   showing it equals `(cfc (fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex`.
2. Spectral-gap identification
   `A⁻¹.truncSvdTol tol = cfc (fun s ↦ if s ≠ 0 ∧ |s| ≤ tol⁻¹ then s⁻¹ else 0) A`
   for invertible real symmetric `A`, bridging directly to `(A⁻¹).truncatedSVD p` whenever a
   singular-value gap separates the `p` largest singular values of `A⁻¹` (i.e. `p` smallest
   singular values of `A`).

## Main declarations

- `rectContourIntegral`: oriented complex contour integral
  `(2π i)⁻¹ ∮_{\partial([x₀, x₁] × [-T, T])} g(z) dz`.
- `norm_rectContourIntegral_le`: arc-length triangle inequality
  `‖rectContourIntegral g x₀ x₁ T‖ ≤ (2π)⁻¹ * rectArcIntegral (fun z ↦ ‖g z‖) x₀ x₁ T`.
- `scalar_rectContourIntegral_inv_mul_inv_sub`: exact Cauchy residue evaluation of
  `(2π i)⁻¹ ∮_Γ z⁻¹ (z - lam)⁻¹ dz`.
- `matrix_rectContourIntegral_resolvent_eq_cfc`: matrix Riesz–Cauchy integral identity
  `rectContourIntegral (fun z ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T =`
  `(cfc (fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex`.
- `inv_truncSvdTol_eq_cfc_of_isHermitian`: spectral functional calculus identity for
  `(A⁻¹).truncSvdTol tol` of an invertible real symmetric matrix `A`.
- `posDef_truncatedSVD_inv_eq_rectContourIntegral`,
  `symm_truncatedSVD_inv_eq_add_rectContourIntegral`: single- and two-rectangle contour integral
  identities for `(A⁻¹).truncatedSVD p`.

## Source correspondence

- `inverse-arxiv.tex`, lines 601–625 (`Step 1` for positive
  definite `A`) and lines 912–926 (`Step 1` for general invertible symmetric `A`).

## Formalization notes

None in this module.
-/

public section

open Complex MeasureTheory Set intervalIntegral
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

/-! ### 1. Oriented Rectangular Contour Integral and Arc-Length Triangle Inequality -/

section RectContour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Oriented rectangular contour integral `(2π i)⁻¹ ∮_{\partial([x₀, x₁] × [-T, T])} f(z) dz`
around `Complex.rectBoundary (x₀ - T * I) (x₁ + T * I)`. -/
noncomputable def rectContourIntegral (f : ℂ → E) (x₀ x₁ T : ℝ) : E :=
  ((2 * (π : ℂ) * Complex.I)⁻¹) •
    ∫ t : ℝ in (0 : ℝ)..4,
      deriv (Complex.rectBoundary ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
        ((x₁ : ℂ) + (T : ℂ) * Complex.I)) t •
        f (Complex.rectBoundary ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
          ((x₁ : ℂ) + (T : ℂ) * Complex.I) t)

theorem rectContourIntegral_def (f : ℂ → E) (x₀ x₁ T : ℝ) :
    rectContourIntegral f x₀ x₁ T =
      ((2 * (π : ℂ) * Complex.I)⁻¹) •
        ∫ t : ℝ in (0 : ℝ)..4,
          deriv (Complex.rectBoundary ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
            ((x₁ : ℂ) + (T : ℂ) * Complex.I)) t •
            f (Complex.rectBoundary ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
              ((x₁ : ℂ) + (T : ℂ) * Complex.I) t) := by rfl

/-- Characterization of membership in `frontier (Rectangle (x₀ - T i) (x₁ + T i))` when
`x₀ ≤ x₁` and `0 ≤ T`. -/
theorem mem_frontier_rect_iff {x₀ x₁ T : ℝ} (hx : x₀ ≤ x₁) (hT : 0 ≤ T) {z : ℂ} :
    z ∈ frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)) ↔
      (z.re ∈ Icc x₀ x₁ ∧ (z.im = -T ∨ z.im = T)) ∨
        ((z.re = x₀ ∨ z.re = x₁) ∧ z.im ∈ Icc (-T) T) := by
  have hre1 : ((x₀ : ℂ) + (-T : ℝ) * Complex.I).re = x₀ := by simp
  have him1 : ((x₀ : ℂ) + (-T : ℝ) * Complex.I).im = -T := by simp
  have hre2 : ((x₁ : ℂ) + (T : ℂ) * Complex.I).re = x₁ := by simp
  have him2 : ((x₁ : ℂ) + (T : ℂ) * Complex.I).im = T := by simp
  rw [Complex.frontier_rectangle, hre1, him1, hre2, him2,
    uIcc_of_le hx, uIcc_of_le (by linarith : -T ≤ T)]
  simp [Complex.mem_reProdIm]

/-- Decomposition of `rectContourIntegral` into the four oriented edge integrals. -/
theorem rectContourIntegral_eq_edges {f : ℂ → E} {x₀ x₁ T : ℝ}
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)))) :
    rectContourIntegral f x₀ x₁ T =
      ((2 * (π : ℂ) * Complex.I)⁻¹) •
        ((∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (-T : ℝ) * Complex.I)) -
          (∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-T)..T, f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-T)..T, f ((x₀ : ℂ) + (y : ℂ) * Complex.I))) := by
  rw [rectContourIntegral_def, Complex.integral_rectBoundary hf]
  simp

/-- Triangle inequality bounding `‖rectContourIntegral f x₀ x₁ T‖` by the four-edge arc-length
integral `(2π)⁻¹ * rectArcIntegral (fun z ↦ ‖f z‖) x₀ x₁ T`. -/
theorem norm_rectContourIntegral_le {f : ℂ → E} {x₀ x₁ T : ℝ} (hx : x₀ ≤ x₁) (hT : 0 ≤ T)
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)))) :
    ‖rectContourIntegral f x₀ x₁ T‖ ≤ (2 * π)⁻¹ * rectArcIntegral (fun z ↦ ‖f z‖) x₀ x₁ T := by
  rw [rectContourIntegral_eq_edges hf, norm_smul, rectArcIntegral_def,
    vertArcIntegral_def, vertArcIntegral_def, horizArcIntegral_of_le _ hx,
    horizArcIntegral_of_le _ hx]
  have h2pi : ‖(2 * (π : ℂ) * Complex.I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2pi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set I1 := ∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (-T : ℝ) * Complex.I)
  set I2 := ∫ x : ℝ in x₀..x₁, f ((x : ℂ) + (T : ℂ) * Complex.I)
  set I3 := Complex.I • ∫ y : ℝ in (-T)..T, f ((x₁ : ℂ) + (y : ℂ) * Complex.I)
  set I4 := Complex.I • ∫ y : ℝ in (-T)..T, f ((x₀ : ℂ) + (y : ℂ) * Complex.I)
  have hbot : ‖I1‖ ≤ ∫ x : ℝ in x₀..x₁, ‖f ((x : ℂ) + (-T : ℝ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hx
  have htop : ‖I2‖ ≤ ∫ x : ℝ in x₀..x₁, ‖f ((x : ℂ) + (T : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hx
  have hright : ‖I3‖ ≤ ∫ y : ℝ in (-T)..T, ‖f ((x₁ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    dsimp [I3]; rw [norm_smul, Complex.norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hleft : ‖I4‖ ≤ ∫ y : ℝ in (-T)..T, ‖f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    dsimp [I4]; rw [norm_smul, Complex.norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have h12 : ‖I1 - I2‖ ≤ ‖I1‖ + ‖I2‖ := norm_sub_le I1 I2
  have h123 : ‖I1 - I2 + I3‖ ≤ ‖I1 - I2‖ + ‖I3‖ := norm_add_le (I1 - I2) I3
  have h1234 : ‖I1 - I2 + I3 - I4‖ ≤ ‖I1 - I2 + I3‖ + ‖I4‖ := norm_sub_le (I1 - I2 + I3) I4
  linarith

/-- Subtraction linearity of `rectContourIntegral` for continuous integrands on the frontier. -/
theorem rectContourIntegral_sub {f g : ℂ → E} {x₀ x₁ T : ℝ}
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I))))
    (hg : ContinuousOn g (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)))) :
    rectContourIntegral (fun z ↦ f z - g z) x₀ x₁ T =
      rectContourIntegral f x₀ x₁ T - rectContourIntegral g x₀ x₁ T := by
  set z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  set z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let C := (Complex.rectPolygon z₀ z₁).contourCycle
  have hbd : TauCeti.Contour.Cycle.trace C = frontier (Complex.Rectangle z₀ z₁) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have heq : ∀ h : ℂ → E,
      (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
        h (Complex.rectBoundary z₀ z₁ t)) = TauCeti.Contour.Cycle.integral h C := by
    intro h
    simp only [C, Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.integral_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  rw [rectContourIntegral_def, rectContourIntegral_def, rectContourIntegral_def]
  change (2 * (π : ℂ) * Complex.I)⁻¹ •
      (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
        (f (Complex.rectBoundary z₀ z₁ t) - g (Complex.rectBoundary z₀ z₁ t))) =
    (2 * (π : ℂ) * Complex.I)⁻¹ •
      (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
        f (Complex.rectBoundary z₀ z₁ t)) -
    (2 * (π : ℂ) * Complex.I)⁻¹ •
      (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
        g (Complex.rectBoundary z₀ z₁ t))
  rw [heq (fun z ↦ f z - g z), heq f, heq g,
    TauCeti.Contour.Cycle.integral_sub (hbd ▸ hf) (hbd ▸ hg), smul_sub]

/-- Continuous linear maps between complete normed spaces commute with `rectContourIntegral`. -/
theorem map_rectContourIntegral [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) {f : ℂ → E} {x₀ x₁ T : ℝ}
    (hf : ContinuousOn f (frontier (Complex.Rectangle ((x₀ : ℂ) + (-T : ℝ) * Complex.I)
      ((x₁ : ℂ) + (T : ℂ) * Complex.I)))) :
    L (rectContourIntegral f x₀ x₁ T) = rectContourIntegral (fun z ↦ L (f z)) x₀ x₁ T := by
  set z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  set z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let C := (Complex.rectPolygon z₀ z₁).contourCycle
  have hbd : TauCeti.Contour.Cycle.trace C = frontier (Complex.Rectangle z₀ z₁) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have heq1 : (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
      f (Complex.rectBoundary z₀ z₁ t)) = TauCeti.Contour.Cycle.integral f C := by
    simp only [C, Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.integral_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  have heq2 : (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
      L (f (Complex.rectBoundary z₀ z₁ t))) =
      TauCeti.Contour.Cycle.integral (fun z ↦ L (f z)) C := by
    simp only [C, Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.integral_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  rw [rectContourIntegral_def, rectContourIntegral_def, map_smul]
  change (2 * (π : ℂ) * Complex.I)⁻¹ • L (∫ t : ℝ in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z₀ z₁) t • f (Complex.rectBoundary z₀ z₁ t)) =
    (2 * (π : ℂ) * Complex.I)⁻¹ • ∫ t : ℝ in (0 : ℝ)..4,
      deriv (Complex.rectBoundary z₀ z₁) t • L (f (Complex.rectBoundary z₀ z₁ t))
  rw [heq1, heq2, TauCeti.Contour.Cycle.integral_comp_comm
    (fun _ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support (hbd ▸ hf))]

end RectContour

/-! ### 2. Scalar and Matrix Cauchy Residue Evaluation on Axis-Aligned Rectangles -/

section CauchyEvaluation

/-- Exact Cauchy evaluation of `(2π i)⁻¹ ∮_Γ (z - lam)⁻¹ dz` on `[x₀, x₁] × [-T, T]` for real
`lam ∉ {x₀, x₁}` and `x₀ < x₁`, `0 < T`. -/
theorem scalar_rectContourIntegral_inv_sub {x₀ x₁ T lam : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (hlam₀ : lam ≠ x₀) (hlam₁ : lam ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ (z - (lam : ℂ))⁻¹) x₀ x₁ T =
      if x₀ < lam ∧ lam < x₁ then 1 else 0 := by
  let z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  let z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let C := (Complex.rectPolygon z₀ z₁).contourCycle
  have hre0 : z₀.re = x₀ := by simp [z₀]
  have him0 : z₀.im = -T := by simp [z₀]
  have hre1 : z₁.re = x₁ := by simp [z₁]
  have him1 : z₁.im = T := by simp [z₁]
  have hbd : TauCeti.Contour.Cycle.trace C = frontier (Complex.Rectangle z₀ z₁) := by
    rw [Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
  have hoff : (lam : ℂ) ∉ TauCeti.Contour.Cycle.trace C := by
    rw [hbd, mem_frontier_rect_iff hx.le hT.le]
    rintro (⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩)
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_re] at h1; exact hlam₀ h1
    · simp only [ofReal_re] at h1; exact hlam₁ h1
  have hU : IsOpen (univ : Set ℂ) := isOpen_univ
  have hCU : TauCeti.Contour.Cycle.IsIn C univ :=
    TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _)
  have hnull : TauCeti.Contour.Cycle.IsNullHomologous C univ :=
    TauCeti.Contour.Cycle.isNullHomologous_univ C
  have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
    (f := fun _ : ℂ ↦ (1 : ℂ)) (z := (lam : ℂ)) hU (differentiableOn_const 1) hCU hnull hoff
  simp only [div_eq_mul_inv, one_mul, mul_one] at hcauchy
  have hraw : (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
      (Complex.rectBoundary z₀ z₁ t - (lam : ℂ))⁻¹) =
      TauCeti.Contour.Cycle.integral (fun w : ℂ ↦ (w - (lam : ℂ))⁻¹) C := by
    simp only [C, Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.integral_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  have hwind_eq : TauCeti.Contour.Cycle.windingNumber (lam : ℂ) C =
      TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ z₁) 0 4 (lam : ℂ) := by
    simp only [C, Polygon.contourCycle_def, Polygon.contourCurve_def,
      TauCeti.Contour.Cycle.windingNumber_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  have h2pi_ne : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [rectContourIntegral_def]
  change (2 * (π : ℂ) * Complex.I)⁻¹ •
    (∫ t : ℝ in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ z₁) t •
      (Complex.rectBoundary z₀ z₁ t - (lam : ℂ))⁻¹) = _
  rw [hraw, hcauchy, hwind_eq, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
  split_ifs with hmem
  · refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    rw [Complex.mem_reProdIm, hre0, hre1, him0, him1]
    exact ⟨⟨by simpa using hmem.1, by simpa using hmem.2⟩, ⟨by simp [hT], by simp [hT]⟩⟩
  · refine TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hrect ↦ ?_
    have hint := Complex.mem_Ioo_reProdIm_of_mem_rectangle
      (by rw [hre0, hre1]; exact hx.le) (by rw [him0, him1]; linarith) hrect (hbd ▸ hoff)
    rw [Complex.mem_reProdIm, hre0, hre1] at hint
    exact hmem ⟨by simpa using hint.1.1, by simpa using hint.1.2⟩

/-- Exact Cauchy evaluation of `(2π i)⁻¹ ∮_Γ z⁻¹ (z - lam)⁻¹ dz` when `0 ∉ [x₀, x₁]`, `lam ≠ 0`,
and `lam ∉ {x₀, x₁}`: equals `lam⁻¹` if `x₀ < lam < x₁` and `0` otherwise. -/
theorem scalar_rectContourIntegral_inv_mul_inv_sub {x₀ x₁ T lam : ℝ}
    (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (hlam_ne0 : lam ≠ 0) (hlam₀ : lam ≠ x₀) (hlam₁ : lam ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (lam : ℂ))⁻¹) x₀ x₁ T =
      if x₀ < lam ∧ lam < x₁ then ((lam : ℂ)⁻¹) else 0 := by
  let z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  let z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  have h0_ne_x0 : (0 : ℝ) ≠ x₀ := fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx.le⟩
  have h0_ne_x1 : (0 : ℝ) ≠ x₁ := fun h ↦ h0 ⟨h ▸ hx.le, h ▸ le_rfl⟩
  have h0_not_in : ¬ (x₀ < 0 ∧ 0 < x₁) := fun h ↦ h0 ⟨h.1.le, h.2.le⟩
  have hz_ne0 : ∀ z ∈ frontier (Complex.Rectangle z₀ z₁), z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [zero_im] at h1; linarith
    · simp only [zero_im] at h1; linarith
    · simp only [zero_re] at h1; exact h0_ne_x0 h1
    · simp only [zero_re] at h1; exact h0_ne_x1 h1
  have hz_ne_lam : ∀ z ∈ frontier (Complex.Rectangle z₀ z₁), z - (lam : ℂ) ≠ 0 := by
    intro z hz hsub
    have hzeq : z = (lam : ℂ) := sub_eq_zero.mp hsub
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_re] at h1; exact hlam₀ h1
    · simp only [ofReal_re] at h1; exact hlam₁ h1
  have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam_ne0
  have hpf : ∀ z ∈ frontier (Complex.Rectangle z₀ z₁),
      z⁻¹ * (z - (lam : ℂ))⁻¹ = (lam : ℂ)⁻¹ * (z - (lam : ℂ))⁻¹ - (lam : ℂ)⁻¹ * z⁻¹ := by
    intro z hz
    have hz0 := hz_ne0 z hz
    have hzl := hz_ne_lam z hz
    field_simp [hz0, hzl, hlamC]
    ring
  have hcont1 : ContinuousOn (fun z : ℂ ↦ (lam : ℂ)⁻¹ * (z - (lam : ℂ))⁻¹)
      (frontier (Complex.Rectangle z₀ z₁)) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hz_ne_lam)
  have hcont2 : ContinuousOn (fun z : ℂ ↦ (lam : ℂ)⁻¹ * z⁻¹)
      (frontier (Complex.Rectangle z₀ z₁)) :=
    continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id hz_ne0)
  have hcongr : rectContourIntegral (fun z : ℂ ↦ z⁻¹ * (z - (lam : ℂ))⁻¹) x₀ x₁ T =
      rectContourIntegral
        (fun z : ℂ ↦ (lam : ℂ)⁻¹ * (z - (lam : ℂ))⁻¹ - (lam : ℂ)⁻¹ * z⁻¹) x₀ x₁ T := by
    rw [rectContourIntegral_def, rectContourIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hpf _ (Complex.rectBoundary_mem_frontier t)]
  have hsmul : ∀ (c : ℂ) (g : ℂ → ℂ),
      rectContourIntegral (fun z ↦ c * g z) x₀ x₁ T = c * rectContourIntegral g x₀ x₁ T := by
    intro c g
    rw [rectContourIntegral_def, rectContourIntegral_def]
    simp only [smul_eq_mul]
    rw [show (∫ t : ℝ in (0 : ℝ)..4,
          deriv (Complex.rectBoundary z₀ z₁) t * (c * g (Complex.rectBoundary z₀ z₁ t))) =
        ∫ t : ℝ in (0 : ℝ)..4,
          c * (deriv (Complex.rectBoundary z₀ z₁) t * g (Complex.rectBoundary z₀ z₁ t)) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_const_mul]
    ring
  rw [hcongr, rectContourIntegral_sub hcont1 hcont2, hsmul, hsmul]
  have h_lam := scalar_rectContourIntegral_inv_sub hx hT hlam₀ hlam₁
  have h_zero := scalar_rectContourIntegral_inv_sub hx hT h0_ne_x0 h0_ne_x1
  simp only [ofReal_zero, sub_zero, h0_not_in, ↓reduceIte] at h_zero
  rw [h_lam, h_zero, mul_zero, sub_zero]
  split_ifs with hcond
  · exact mul_one _
  · exact mul_zero _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma complex_eigenvectorUnitary_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  intro U
  have h1 : (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h2 : (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  exact ⟨by rw [← Matrix.toComplex_conjTranspose, ← Matrix.toComplex_mul, h1, Matrix.toComplex_one],
    by rw [← Matrix.toComplex_conjTranspose, ← Matrix.toComplex_mul, h2, Matrix.toComplex_one]⟩

/-- `(cfc f A).toComplex` expressed via the spectral theorem of `A` in `Matrix ι ι ℂ`. -/
private lemma toComplex_cfc_eq_conjStarAlgAut {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    (cfc f A).toComplex =
      Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) *
        (Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ := by
  have hstar : (star hA.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := rfl
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.toComplex_mul, Matrix.toComplex_mul]
  change (hA.eigenvectorUnitary : Matrix ι ι ℝ).toComplex *
      (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)).toComplex *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ).toComplex = _
  rw [Matrix.toComplex_conjTranspose]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Spectral diagonalization of `complexResolvent A z` using the real eigenvector unitary of `A`. -/
theorem complexResolvent_eq_real_eigenvectorUnitary {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    complexResolvent A z =
      Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹) *
        (Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ))ᴴ := by
  let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨hU_mul, hU_mul'⟩ := complex_eigenvectorUnitary_mul hA
  have hA_spec : A.toComplex =
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have hspec := congr_arg Matrix.toComplex hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.toComplex_mul, Matrix.toComplex_mul] at hspec
    refine hspec.trans ?_
    change U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).toComplex *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ).toComplex = _
    rw [Matrix.toComplex_conjTranspose]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hshift : z • (1 : Matrix ι ι ℂ) - A.toComplex =
      U * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) * Uᴴ := by
    rw [hA_spec]
    have h1 : z • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι ↦ z) * Uᴴ := by
      rw [show Matrix.diagonal (fun _ : ι ↦ z) = z • (1 : Matrix ι ι ℂ) by
        ext i j; by_cases hij : i = j <;> simp [hij],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [h1, ← sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [complexResolvent_def, hshift]
  refine Matrix.inv_eq_right_inv ?_
  calc (U * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹) * Uᴴ)
      = U * (Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) *
          (Uᴴ * U) * Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹)) * Uᴴ := by
        rw [hU_mul', Matrix.mul_one]
    _ = U * 1 * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        have hdiag1 : (Matrix.diagonal fun i : ι ↦
            (z - (hA.eigenvalues i : ℂ)) * (z - (hA.eigenvalues i : ℂ))⁻¹) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
          · simp [hij]
        rw [hdiag1]
    _ = 1 := by rw [Matrix.mul_one, hU_mul]

/-- If `z ≠ hA.eigenvalues i` for all `i : ι`, then `z • 1 - A.toComplex` is invertible and
`z ∉ spectrum ℂ A.toComplex`. -/
theorem notMem_spectrum_toComplex_of_ne_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    z ∉ spectrum ℂ A.toComplex := by
  let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨hU_mul, hU_mul'⟩ := complex_eigenvectorUnitary_mul hA
  have hA_spec : A.toComplex =
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have hspec := congr_arg Matrix.toComplex hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.toComplex_mul, Matrix.toComplex_mul] at hspec
    refine hspec.trans ?_
    change U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).toComplex *
      ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ).toComplex = _
    rw [Matrix.toComplex_conjTranspose]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hshift : z • (1 : Matrix ι ι ℂ) - A.toComplex =
      U * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) * Uᴴ := by
    rw [hA_spec]
    have h1 : z • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι ↦ z) * Uᴴ := by
      rw [show Matrix.diagonal (fun _ : ι ↦ z) = z • (1 : Matrix ι ι ℂ) by
        ext i j; by_cases hij : i = j <;> simp [hij],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [h1, ← sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  let R := U * Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹) * Uᴴ
  have hmul1 : (z • (1 : Matrix ι ι ℂ) - A.toComplex) * R = 1 := by
    rw [hshift]
    calc (U * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) * Uᴴ) * R
        = U * (Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) *
            (Uᴴ * U) * Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹)) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hmul2 : R * (z • (1 : Matrix ι ι ℂ) - A.toComplex) = 1 := by
    rw [hshift]
    calc R * (U * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹) *
            (Uᴴ * U) * Matrix.diagonal (fun i ↦ z - (hA.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i))]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
  exact ⟨⟨z • 1 - A.toComplex, R, hmul1, hmul2⟩, rfl⟩

/-- Exact spectral norm of `complexResolvent A z` when `z` is off the real eigenvalues of `A`. -/
theorem norm_complexResolvent_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {z : ℂ} (hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ)) :
    ‖complexResolvent A z‖ = ‖fun i : ι ↦ (z - (hA.eigenvalues i : ℂ))⁻¹‖ := by
  rw [complexResolvent_eq_real_eigenvectorUnitary hA hz]
  let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  obtain ⟨_, hU_mul'⟩ := complex_eigenvectorUnitary_mul hA
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hU_mul'
  let Uu : Matrix.unitaryGroup ι ℂ := ⟨U, hU_mem⟩
  have hstar_coe : Uᴴ = ((star Uu : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) := rfl
  change ‖(Uu : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (z - (hA.eigenvalues i : ℂ))⁻¹) * Uᴴ‖ = _
  rw [hstar_coe, CStarRing.norm_mul_coe_unitary _ (star Uu),
    CStarRing.norm_coe_unitary_mul Uu, Matrix.l2_opNorm_diagonal]

/-- Upper bound `‖complexResolvent A z‖ ≤ δ⁻¹` whenever `0 < δ` and `δ ≤ ‖z - λ_i‖` for every
eigenvalue of `A`. -/
theorem norm_complexResolvent_le_of_dist_ge {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ i : ι, δ ≤ ‖z - (hA.eigenvalues i : ℂ)‖) :
    ‖complexResolvent A z‖ ≤ δ⁻¹ := by
  have hz : ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := fun i heq ↦ by
    have h0 := hdist i
    rw [heq, sub_self, norm_zero] at h0
    linarith
  rw [norm_complexResolvent_eq hA hz, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)]
  intro i
  rw [norm_inv]
  exact inv_anti₀ hδ (hdist i)

/-- **Matrix Riesz–Cauchy integral identity** (`inverse-arxiv.tex`, lines 617, 621, 916, 922):
for real symmetric `A` with no zero eigenvalue and no eigenvalue on `{x₀, x₁}`, if `0 ∉ [x₀, x₁]`,
`x₀ < x₁`, and `0 < T`, then
`(2π i)⁻¹ ∮_Γ z⁻¹ (zI - A)⁻¹ dz =`
`(cfc (fun s ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex`. -/
theorem matrix_rectContourIntegral_resolvent_eq_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {x₀ x₁ T : ℝ} (hx : x₀ < x₁) (hT : 0 < T) (h0 : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁))
    (heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0)
    (heig_x0 : ∀ i : ι, hA.eigenvalues i ≠ x₀)
    (heig_x1 : ∀ i : ι, hA.eigenvalues i ≠ x₁) :
    rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T =
      (cfc (fun s : ℝ ↦ if x₀ < s ∧ s < x₁ then s⁻¹ else 0) A).toComplex := by
  let z₀ : ℂ := (x₀ : ℂ) + (-T : ℝ) * Complex.I
  let z₁ : ℂ := (x₁ : ℂ) + (T : ℂ) * Complex.I
  let S := frontier (Complex.Rectangle z₀ z₁)
  have h0_ne_x0 : (0 : ℝ) ≠ x₀ := fun h ↦ h0 ⟨h ▸ le_rfl, h ▸ hx.le⟩
  have h0_ne_x1 : (0 : ℝ) ≠ x₁ := fun h ↦ h0 ⟨h ▸ hx.le, h ▸ le_rfl⟩
  have hz_ne0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [zero_im] at h1; linarith
    · simp only [zero_im] at h1; linarith
    · simp only [zero_re] at h1; exact h0_ne_x0 h1
    · simp only [zero_re] at h1; exact h0_ne_x1 h1
  have hz_ne_eig : ∀ z ∈ S, ∀ i : ι, z ≠ (hA.eigenvalues i : ℂ) := by
    intro z hz i hzeq
    rw [hzeq, mem_frontier_rect_iff hx.le hT.le] at hz
    rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_im] at h1; linarith
    · simp only [ofReal_re] at h1; exact heig_x0 i h1
    · simp only [ofReal_re] at h1; exact heig_x1 i h1
  let U : Matrix ι ι ℂ := Matrix.toComplex (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let diagCLM : (ι → ℂ) →L[ℂ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun d ↦ U * Matrix.diagonal d * Uᴴ
        map_add' := fun d₁ d₂ ↦ by
          have hadd : Matrix.diagonal (d₁ + d₂) = Matrix.diagonal d₁ + Matrix.diagonal d₂ := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hadd, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c d ↦ by
          simp only [RingHom.id_apply]
          have hsmul : Matrix.diagonal (c • d) = c • Matrix.diagonal d := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hsmul, Matrix.mul_smul, Matrix.smul_mul] }
  let g : ℂ → ι → ℂ := fun z i ↦ z⁻¹ * (z - (hA.eigenvalues i : ℂ))⁻¹
  have hg_cont : ContinuousOn g S :=
    continuousOn_pi.mpr fun i ↦ (ContinuousOn.inv₀ continuousOn_id hz_ne0).mul
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun z hz ↦ sub_ne_zero.mpr (hz_ne_eig z hz i))
  have hcongr : rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T =
      rectContourIntegral (fun z : ℂ ↦ diagCLM (g z)) x₀ x₁ T := by
    rw [rectContourIntegral_def, rectContourIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz : Complex.rectBoundary z₀ z₁ t ∈ S := Complex.rectBoundary_mem_frontier t
    congr 1
    rw [complexResolvent_eq_real_eigenvectorUnitary hA (hz_ne_eig _ hz)]
    change (Complex.rectBoundary z₀ z₁ t)⁻¹ •
        (U * Matrix.diagonal (fun i ↦ (Complex.rectBoundary z₀ z₁ t - (hA.eigenvalues i : ℂ))⁻¹) *
          Uᴴ) =
      U * Matrix.diagonal (g (Complex.rectBoundary z₀ z₁ t)) * Uᴴ
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [g, hij]
  rw [hcongr, ← map_rectContourIntegral diagCLM hg_cont, toComplex_cfc_eq_conjStarAlgAut hA]
  change U * Matrix.diagonal (rectContourIntegral g x₀ x₁ T) * Uᴴ =
    U * Matrix.diagonal (fun i ↦
      ((if x₀ < hA.eigenvalues i ∧ hA.eigenvalues i < x₁ then (hA.eigenvalues i)⁻¹ else 0 : ℝ) :
        ℂ)) * Uᴴ
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hproj := map_rectContourIntegral (ContinuousLinearMap.proj (R := ℂ) i) hg_cont
    change (rectContourIntegral g x₀ x₁ T) i =
        rectContourIntegral (fun z ↦ g z i) x₀ x₁ T at hproj
    rw [hproj,
      scalar_rectContourIntegral_inv_mul_inv_sub hx hT h0 (heig_ne0 i) (heig_x0 i) (heig_x1 i)]
    split_ifs <;> simp
  · simp [hij]

end CauchyEvaluation

/-! ### 3. Spectral-Gap Bridge to `Matrix.truncatedSVD` of `A⁻¹` -/

section TruncatedSVDBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenvalues of an invertible real symmetric matrix are nonzero. -/
theorem eigenvalues_ne_zero_of_isUnit {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hunit : IsUnit A)
    (i : ι) : hA.eigenvalues i ≠ 0 := by
  intro h0
  have hmem := hA.eigenvalues_mem_spectrum_real i
  rw [h0, spectrum.mem_iff, map_zero, zero_sub] at hmem
  exact hmem hunit.neg

/-- For an invertible real symmetric matrix `A` and threshold `0 < tol`, the tolerance-truncated SVD
`A⁻¹.truncSvdTol tol` equals `cfc (fun s ↦ if s ≠ 0 ∧ |s| ≤ tol⁻¹ then s⁻¹ else 0) A`. -/
theorem inv_truncSvdTol_eq_cfc_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hunit : IsUnit A) {tol : ℝ} (htol : 0 < tol) :
    A⁻¹.truncSvdTol tol = cfc (fun s : ℝ ↦ if s ≠ 0 ∧ |s| ≤ tol⁻¹ then s⁻¹ else 0) A := by
  have heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0 := eigenvalues_ne_zero_of_isUnit hA hunit
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ)
        = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ) := by rw [← hA_eq]
      _ = U * (Matrix.diagonal hA.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (heig_ne0 i)]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  let Sgn : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ if 0 < hA.eigenvalues i then (1 : ℝ) else -1)
  have hSgn_T : Sgnᵀ = Sgn := Matrix.diagonal_transpose _
  let V : Matrix ι ι ℝ := U * Sgn
  have hV_orth : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSgn_T]
    calc Sgn * Uᵀ * (U * Sgn)
        = Sgn * (Uᵀ * U) * Sgn := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            split_ifs <;> norm_num
          · simp [hij]
  have hU_orth : Uᴴ * U = 1 := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsvd : A⁻¹ = U * Matrix.diagonal (fun i ↦ |hA.eigenvalues i|⁻¹) * Vᴴ := by
    rw [hAinv_eq]
    dsimp only [V]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSgn_T]
    calc U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹) * Uᵀ
        = U * (Matrix.diagonal (fun i ↦ |hA.eigenvalues i|⁻¹) * Sgn) * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq]
            split_ifs with hpos
            · rw [abs_of_pos hpos, mul_one]
            · have hneg : hA.eigenvalues i < 0 :=
                lt_of_le_of_ne (not_lt.mp hpos) (heig_ne0 i)
              rw [abs_of_neg hneg, inv_neg, mul_neg_one, neg_neg]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = U * Matrix.diagonal (fun i ↦ |hA.eigenvalues i|⁻¹) * (Sgn * Uᵀ) := by
          simp only [Matrix.mul_assoc]
  have htrunc := Matrix.truncSvdTol_eq_of_svd (A := A⁻¹)
    (U := U) (V := V) (σ := fun i ↦ |hA.eigenvalues i|⁻¹)
    hsvd hU_orth hV_orth (fun i ↦ inv_nonneg.mpr (abs_nonneg _)) tol
  rw [htrunc, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  dsimp only [V]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSgn_T]
  change U * Matrix.diagonal (fun k ↦ if 0 < |hA.eigenvalues k|⁻¹ ∧ tol ≤ |hA.eigenvalues k|⁻¹
          then |hA.eigenvalues k|⁻¹ else 0) * (Sgn * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ if hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹
          then (hA.eigenvalues i)⁻¹ else 0) * Uᵀ
  calc U * Matrix.diagonal (fun k ↦ if 0 < |hA.eigenvalues k|⁻¹ ∧ tol ≤ |hA.eigenvalues k|⁻¹
          then |hA.eigenvalues k|⁻¹ else 0) * (Sgn * Uᵀ)
      = U * (Matrix.diagonal (fun k ↦ if 0 < |hA.eigenvalues k|⁻¹ ∧ tol ≤ |hA.eigenvalues k|⁻¹
          then |hA.eigenvalues k|⁻¹ else 0) * Sgn) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦
          if hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹
          then (hA.eigenvalues i)⁻¹ else 0) * Uᵀ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          have hne := heig_ne0 i
          have hpos_abs : 0 < |hA.eigenvalues i| := abs_pos.mpr hne
          have hpos_inv : 0 < |hA.eigenvalues i|⁻¹ := inv_pos.mpr hpos_abs
          have hiff : tol ≤ |hA.eigenvalues i|⁻¹ ↔ |hA.eigenvalues i| ≤ tol⁻¹ := by
            rw [le_inv_comm₀ htol hpos_abs]
          by_cases hle : |hA.eigenvalues i| ≤ tol⁻¹
          · have htol_le : tol ≤ |hA.eigenvalues i|⁻¹ := hiff.mpr hle
            have hc1 : 0 < |hA.eigenvalues i|⁻¹ ∧ tol ≤ |hA.eigenvalues i|⁻¹ := ⟨hpos_inv, htol_le⟩
            have hc2 : hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹ := ⟨hne, hle⟩
            simp only [hc1, hc2]
            by_cases hpos : 0 < hA.eigenvalues i
            · simp [hpos, abs_of_pos hpos]
            · have hneg : hA.eigenvalues i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
              simp [hpos, abs_of_neg hneg]
          · have hnot_tol : ¬ tol ≤ |hA.eigenvalues i|⁻¹ := fun h ↦ hle (hiff.mp h)
            simp [hle, hnot_tol]
        · simp [Matrix.diagonal_apply_ne _ hij]

/-- Single-rectangle contour representation of `(A⁻¹).truncatedSVD p` for a positive definite
matrix `A` (with `[Nonempty ι]`): if `0 < x₀ < x₁` separates the bottom `p` eigenvalues of `A`
from the remaining eigenvalues (`x₀ < λ_i < x₁` for the bottom `p` eigenvalues and `x₁ < λ_i` for
the rest), then
`((A⁻¹).truncatedSVD p).toComplex =`
`rectContourIntegral (fun z ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T`. -/
theorem posDef_truncatedSVD_inv_eq_rectContourIntegral [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {p : ℕ} {x₀ x₁ T : ℝ} (hx₀ : 0 < x₀) (hx : x₀ < x₁) (hT : 0 < T)
    (hp1 : 1 ≤ p) (hp_lt : p < Fintype.card ι)
    (hlo : x₀ < hA.isHermitian.minEigenvalue)
    (hsep1 : hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p, by omega⟩ < x₁)
    (hsep2 : x₁ < hA.isHermitian.eigenvalues₀ ⟨Fintype.card ι - p - 1, by omega⟩) :
    ((A⁻¹).truncatedSVD p).toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) x₀ x₁ T := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hunit : IsUnit A := hA.isUnit
  have hx₁_pos : 0 < x₁ := hx₀.trans hx
  have htol_pos : 0 < x₁⁻¹ := inv_pos.mpr hx₁_pos
  have h0_not : ¬ (x₀ ≤ 0 ∧ 0 ≤ x₁) := fun h ↦ absurd (hx₀.trans_le h.1) (lt_irrefl 0)
  have heig_pos : ∀ i : ι, 0 < hAh.eigenvalues i := fun i ↦
    hA.minEigenvalue_pos.trans_le (hAh.minEigenvalue_le_eigenvalues i)
  have heig_gt_x0 : ∀ i : ι, x₀ < hAh.eigenvalues i := fun i ↦
    hlo.trans_le (hAh.minEigenvalue_le_eigenvalues i)
  have heig_ne_x1 : ∀ i : ι, hAh.eigenvalues i ≠ x₁ := by
    intro i heq
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hAh k] at heq
    by_cases hk : (k : ℕ) ≤ Fintype.card ι - p - 1
    · have hge := hAh.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr hk : k ≤ ⟨Fintype.card ι - p - 1, by omega⟩)
      linarith [hsep2]
    · have hk' : Fintype.card ι - p ≤ (k : ℕ) := by omega
      have hle := hAh.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr hk' : ⟨Fintype.card ι - p, by omega⟩ ≤ k)
      linarith [hsep1]
  have hsvd_inv : ∀ k : Fin (Fintype.card ι),
      (Matrix.toEuclideanLin A⁻¹).singularValues k = (hAh.eigenvaluesInc k)⁻¹ := by
    intro k
    rw [Matrix.singularValues_toEuclideanLin_of_posSemidef hA.inv.posSemidef k,
      hA.eigenvalues₀_inv k]
  have htrunc_eq : A⁻¹.truncSvdTol x₁⁻¹ = A⁻¹.truncatedSVD p := by
    refine Matrix.truncSvdTol_eq_truncatedSVD A⁻¹ ?_ ?_
    · intro i hi
      have hi_lt : i < Fintype.card ι := lt_of_lt_of_le hi hp_lt.le
      rw [hsvd_inv ⟨i, hi_lt⟩, hAh.eigenvaluesInc_def]
      refine inv_anti₀ (hA.minEigenvalue_pos.trans_le (hAh.minEigenvalue_le_eigenvalues₀ _)) ?_
      have hrev : Fintype.card ι - p ≤ (⟨i, hi_lt⟩ : Fin (Fintype.card ι)).rev := by
        simp only [Fin.rev]; omega
      exact (hAh.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr hrev : ⟨Fintype.card ι - p, by omega⟩ ≤ _)).trans hsep1.le
    · rw [hsvd_inv ⟨p, hp_lt⟩, hAh.eigenvaluesInc_def]
      have hrev_eq :
          (⟨p, hp_lt⟩ : Fin (Fintype.card ι)).rev = ⟨Fintype.card ι - p - 1, by omega⟩ := by
        ext; simp [Fin.rev]; omega
      rw [hrev_eq]
      exact inv_strictAnti₀ hx₁_pos hsep2
  rw [← htrunc_eq, inv_truncSvdTol_eq_cfc_of_isHermitian hAh hunit htol_pos,
    inv_inv, matrix_rectContourIntegral_resolvent_eq_cfc hAh hx hT h0_not
      (fun i ↦ (heig_pos i).ne') (fun i ↦ (heig_gt_x0 i).ne') heig_ne_x1]
  congr 1
  rw [hAh.cfc_eq, hAh.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp only [Function.comp_apply]
  have hpos := heig_pos i
  have hgt := heig_gt_x0 i
  have hne1 := heig_ne_x1 i
  rw [abs_of_pos hpos]
  have hiff : (hAh.eigenvalues i ≠ 0 ∧ hAh.eigenvalues i ≤ x₁) ↔
      (x₀ < hAh.eigenvalues i ∧ hAh.eigenvalues i < x₁) :=
    ⟨fun ⟨_, hle⟩ ↦ ⟨hgt, lt_of_le_of_ne hle hne1⟩,
      fun ⟨_, hlt⟩ ↦ ⟨hpos.ne', hlt.le⟩⟩
  simp [hiff]

/-- Two-rectangle contour representation of `(A⁻¹).truncatedSVD p` for a general invertible real
symmetric matrix `A`: if `[b₁, b₀] ⊂ (-∞, 0)` and `[a₀, a₁] ⊂ (0, ∞)` enclose exactly the
eigenvalues of `A` with `|λ_i| ≤ tol⁻¹` while avoiding all eigenvalues on the boundary, then
`((A⁻¹).truncatedSVD p).toComplex` is the sum of the two rectangular contour integrals. -/
theorem symm_truncatedSVD_inv_eq_add_rectContourIntegral {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hunit : IsUnit A)
    {p : ℕ} {b₁ b₀ a₀ a₁ T tol : ℝ}
    (hb : b₁ < b₀) (hb₀ : b₀ < 0) (ha₀ : 0 < a₀) (ha : a₀ < a₁) (hT : 0 < T) (htol : 0 < tol)
    (htol_lo : ∀ j : ℕ, j < p → tol ≤ (Matrix.toEuclideanLin A⁻¹).singularValues j)
    (htol_hi : (Matrix.toEuclideanLin A⁻¹).singularValues p < tol)
    (heig_iff : ∀ i : ι,
      |hA.eigenvalues i| ≤ tol⁻¹ ↔
        (b₁ < hA.eigenvalues i ∧ hA.eigenvalues i < b₀) ∨
          (a₀ < hA.eigenvalues i ∧ hA.eigenvalues i < a₁))
    (heig_not_bd : ∀ i : ι,
      hA.eigenvalues i ≠ b₁ ∧ hA.eigenvalues i ≠ b₀ ∧
        hA.eigenvalues i ≠ a₀ ∧ hA.eigenvalues i ≠ a₁) :
    ((A⁻¹).truncatedSVD p).toComplex =
      rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) b₁ b₀ T +
        rectContourIntegral (fun z : ℂ ↦ z⁻¹ • complexResolvent A z) a₀ a₁ T := by
  have heig_ne0 : ∀ i : ι, hA.eigenvalues i ≠ 0 := eigenvalues_ne_zero_of_isUnit hA hunit
  have h0_b : ¬ (b₁ ≤ 0 ∧ 0 ≤ b₀) := fun h ↦ absurd (h.2.trans_lt hb₀) (lt_irrefl 0)
  have h0_a : ¬ (a₀ ≤ 0 ∧ 0 ≤ a₁) := fun h ↦ absurd (ha₀.trans_le h.1) (lt_irrefl 0)
  rw [← Matrix.truncSvdTol_eq_truncatedSVD A⁻¹ htol_lo htol_hi,
    inv_truncSvdTol_eq_cfc_of_isHermitian hA hunit htol,
    matrix_rectContourIntegral_resolvent_eq_cfc hA hb hT h0_b heig_ne0
      (fun i ↦ (heig_not_bd i).1) (fun i ↦ (heig_not_bd i).2.1),
    matrix_rectContourIntegral_resolvent_eq_cfc hA ha hT h0_a heig_ne0
      (fun i ↦ (heig_not_bd i).2.2.1) (fun i ↦ (heig_not_bd i).2.2.2),
    ← Matrix.toComplex_add]
  congr 1
  rw [hA.cfc_eq, hA.cfc_eq, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, ← map_add]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq]
    have hne0 := heig_ne0 i
    have hiff := heig_iff i
    by_cases h1 : b₁ < hA.eigenvalues i ∧ hA.eigenvalues i < b₀
    · have h2 : ¬ (a₀ < hA.eigenvalues i ∧ hA.eigenvalues i < a₁) := fun h ↦ by
        linarith [h1.2, hb₀, ha₀, h.1]
      have hcond : hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹ :=
        ⟨hne0, hiff.mpr (Or.inl h1)⟩
      simp [hcond, h1, h2]
    · by_cases h2 : a₀ < hA.eigenvalues i ∧ hA.eigenvalues i < a₁
      · have hcond : hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹ :=
          ⟨hne0, hiff.mpr (Or.inr h2)⟩
        simp [hcond, h1, h2]
      · have hcond : ¬ (hA.eigenvalues i ≠ 0 ∧ |hA.eigenvalues i| ≤ tol⁻¹) :=
          fun ⟨_, hle⟩ ↦ (hiff.mp hle).elim h1 h2
        simp [hcond, h1, h2]
  · simp [hij]

end TruncatedSVDBridge

end Papers.arxiv_2510_25571
