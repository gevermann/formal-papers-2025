module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_17958.Defs

import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Spherical-Coordinate Fourier and Inverse Fourier Integrals in 3D

Formalization of Section 2 (lines 44–154) and the inverse Fourier integral setup of Section 3
(lines 199–206) of *Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`),
under standard Lean axioms.

## Main declarations

- `fourierPhys_screenedGreen`, `fourierPhys_laplacianSmoothingOp`: 3D Fourier transforms of the
  screened Green's function `G` and smoothing operator `(1 - b² Δ) φ`.
- `ball_integral_exp_inner_rotation_invariant`, `exists_linearIsometryEquiv_map_eq_smul_e2`,
  `exists_rotation_map_eq_smul_e2`: orthogonal and proper `SO(3)` rotation invariance on balls and
  alignment of a nonzero vector with `e₂`.
- `integral_azimuthal_one`, `integral_polar_cexp_cos_mul_sin_eq_subst`,
  `integral_polar_cexp_cos_mul_sin`: evaluation of the azimuthal and polar angular integrals.
- `sphericalPoint`, `integral_ball_spherical_three`, `integral_ball_exp_inner_mul_radial`,
  `integral_spherical_three_exp_inner_mul_radial`: 3D spherical coordinate representation and
  radial sine reduction on `Metric.ball 0 R`.
- `invFourier_ball_screenedGreen_eq_radial_sine`: truncated inverse Fourier integral reduction.
- `integrable_cexp_div_one_add_sq_sq`, `invFourier_sq_eq_radial_sine`, `invFourier_sq_zero`:
  global `L¹` integrability, radial sine reduction, and origin evaluation for
  `(1 + b² ‖κ‖²)⁻²`.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eqs. (4), (6), (7) (lines 54, 63, 68): `fourierPhys_screenedGreen`.
- Eq. (6) (line 63): `fourierPhys_laplacianSmoothingOp`.
- Eqs. (9)–(16) (lines 79–112): `ball_integral_exp_inner_rotation_invariant`.
- Eq. (17) (lines 116–118): `exists_linearIsometryEquiv_map_eq_smul_e2`,
  `exists_rotation_map_eq_smul_e2`.
- Eqs. (18)–(20) (`eq:exp`, `eq:volel`, `eq:green2`, lines 122–135): `sphericalPoint`,
  `integral_ball_spherical_three`.
- Eq. (21) (`eq:tmp1`, line 139): `integral_azimuthal_one`.
- Eq. (22) (`eq:tmp2`, line 144): `integral_polar_cexp_cos_mul_sin_eq_subst`,
  `integral_polar_cexp_cos_mul_sin`.
- Eq. (23) (lines 149–153): `integral_ball_exp_inner_mul_radial`,
  `integral_spherical_three_exp_inner_mul_radial`, `invFourier_ball_screenedGreen_eq_radial_sine`.
- Eqs. (31)–(32) (lines 201–205): `integrable_cexp_div_one_add_sq_sq`,
  `invFourier_sq_eq_radial_sine`, `invFourier_sq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. 3D Fourier Transform of the Screened Green's Function and Smoothing Operator -/

section FourierTransforms

/-- The 3D Fourier transform of `screenedGreen b` equals `(1 + b² ‖κ‖²)⁻¹`. -/
theorem fourierPhys_screenedGreen {b : ℝ} (hb : 0 < b) (κ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (screenedGreen b x : ℂ) =
      (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  by_cases hκ : κ = 0
  · subst hκ
    have hre :
        (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ : ℂ)) *
            (screenedGreen b x : ℂ)) =
          ((∫ x : EuclideanSpace ℝ (Fin 3), screenedGreen b x : ℝ) : ℂ) := by
      simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      exact integral_complex_ofReal
    rw [hre, integral_screenedGreen hb]
    simp
  · have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
    let g : ℝ → ℂ := fun r ↦
      if r = 0 then 0 else ((Real.exp (-r / b) / (4 * Real.pi * b ^ 2 * r) : ℝ) : ℂ)
    have hg_eq : ∀ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ = (screenedGreen b x : ℂ) := fun x ↦ by
      dsimp only [g]
      by_cases hx : x = 0
      · simp [hx]
      · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnx h).elim), screenedGreen_of_ne_zero b hx]
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖x‖) volume :=
      (integrable_screenedGreen hb).ofReal.congr (Eventually.of_forall fun x ↦ (hg_eq x).symm)
    have hcomm :
        (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (screenedGreen b x : ℂ)) =
          ∫ x : EuclideanSpace ℝ (Fin 3),
            Complex.exp (-Complex.I * (⟪x, κ⟫_ℝ : ℂ)) * g ‖x‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm, hg_eq]
    rw [hcomm, MeasureTheory.fourierPhys_radial_finThree hg_int hκ]
    have hrad :
        (∫ r in Ioi (0 : ℝ), g r * (Real.sin (r * ‖κ‖) : ℂ) * (r : ℂ)) =
          (((4 * Real.pi * b ^ 2)⁻¹ *
            ∫ r in Ioi (0 : ℝ), Real.exp (-r / b) * Real.sin (r * ‖κ‖) : ℝ) : ℂ) := by
      have hcongr : Set.EqOn
          (fun r : ℝ ↦ g r * (Real.sin (r * ‖κ‖) : ℂ) * (r : ℂ))
          (fun r : ℝ ↦
            (((4 * Real.pi * b ^ 2)⁻¹ * (Real.exp (-r / b) * Real.sin (r * ‖κ‖)) : ℝ) : ℂ))
          (Ioi 0) := by
        intro r (hr : 0 < r)
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hr.ne' h).elim)]
        push_cast
        field_simp [hr.ne', Real.pi_ne_zero, hb.ne']
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal,
        integral_const_mul]
    have hlap :
        ∫ r in Ioi (0 : ℝ), Real.exp (-r / b) * Real.sin (r * ‖κ‖) =
          ‖κ‖⁻¹ * (1 + (b * ‖κ‖)⁻¹ ^ 2)⁻¹ := by
      have hs : 0 < (b * ‖κ‖)⁻¹ := inv_pos.mpr (mul_pos hb hκ_pos)
      have hsub := MeasureTheory.integral_comp_mul_right_Ioi
        (fun y : ℝ ↦ Real.exp (-(y * (b * ‖κ‖)⁻¹)) * Real.sin y) (0 : ℝ) hκ_pos
      rw [zero_mul, smul_eq_mul, TauCeti.integral_Ioi_exp_neg_mul_mul_sin hs] at hsub
      have hcongr : Set.EqOn
          (fun r : ℝ ↦ Real.exp (-r / b) * Real.sin (r * ‖κ‖))
          (fun r : ℝ ↦ Real.exp (-(r * ‖κ‖ * (b * ‖κ‖)⁻¹)) * Real.sin (r * ‖κ‖)) (Ioi 0) := by
        intro r _
        dsimp only
        rw [show -r / b = -(r * ‖κ‖ * (b * ‖κ‖)⁻¹) by field_simp [hb.ne', hκ_pos.ne']]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hsub, one_div]
    rw [hrad, hlap, ← Complex.ofReal_mul]
    congr 1
    field_simp [hb.ne', Real.pi_ne_zero, hκ_pos.ne']
    ring

private lemma integrable_laplacianSmoothingOp_of_compact {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    Integrable (laplacianSmoothingOp b φ) volume := by
  have hcont : Continuous (laplacianSmoothingOp b φ) := by
    have heq : laplacianSmoothingOp b φ = fun x ↦ φ x - b ^ 2 * Δ φ x :=
      laplacianSmoothingOp_def b φ
    rw [heq]
    exact hφ.continuous.sub (continuous_const.mul hφ.continuous_laplacian)
  have hsupp : HasCompactSupport (laplacianSmoothingOp b φ) := by
    have heq : laplacianSmoothingOp b φ = fun x ↦ φ x - b ^ 2 * Δ φ x :=
      laplacianSmoothingOp_def b φ
    rw [heq]
    exact hφc.sub hφc.laplacian.mul_left
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma fourierPhys_laplacianSmoothingOp_pos {b : ℝ} (hb : 0 < b)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (κ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (laplacianSmoothingOp b φ x : ℂ) =
      ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (φ x : ℂ) := by
  have hG_int : Integrable (screenedGreen b) volume := integrable_screenedGreen hb
  have hL_int : Integrable (laplacianSmoothingOp b φ) volume :=
    integrable_laplacianSmoothingOp_of_compact hφ hφc
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ := fun x y ↦
    Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
      ((screenedGreen b (x - y) * laplacianSmoothingOp b φ y : ℝ) : ℂ)
  have hcexp_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (continuous_const.inner continuous_id).measurable))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * (⟪κ, p.1⟫_ℝ : ℂ))) :=
      hcexp_meas.comp measurable_fst
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (screenedGreen b (p.1 - p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_screenedGreen b).comp (measurable_fst.sub measurable_snd))
    have h3 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (laplacianSmoothingOp b φ p.2 : ℂ)) (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hL_int.aestronglyMeasurable).comp_snd
    have heq : Function.uncurry F = fun p ↦
        Complex.exp (-Complex.I * (⟪κ, p.1⟫_ℝ : ℂ)) *
          (screenedGreen b (p.1 - p.2) : ℂ) * (laplacianSmoothingOp b φ p.2 : ℂ) := by
      ext ⟨x, y⟩
      simp [F, mul_assoc]
    rw [heq]
    exact (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).mul h3
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) := by
    refine (integrable_prod_iff' hF_meas).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · refine ((hG_int.comp_sub_right y).ofReal.const_mul
        (laplacianSmoothingOp b φ y : ℂ)).bdd_mul (c := 1) hcexp_meas.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_) |>.congr (Eventually.of_forall fun x ↦ ?_)
      · rw [show -Complex.I * (⟪κ, x⟫_ℝ : ℂ) = ((-⟪κ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      · dsimp only [Function.uncurry, F]
        rw [neg_mul]
        push_cast
        rw [mul_comm (laplacianSmoothingOp b φ y : ℂ)]
        rfl
    · have hnorm : (fun y ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖Function.uncurry F (x, y)‖) =
          fun y ↦ (∫ z : EuclideanSpace ℝ (Fin 3), screenedGreen b z) *
            |laplacianSmoothingOp b φ y| := by
        ext y
        have hpt : (fun x ↦ ‖Function.uncurry F (x, y)‖) =
            fun x ↦ |laplacianSmoothingOp b φ y| * screenedGreen b (x - y) := by
          ext x
          dsimp only [Function.uncurry_apply_pair, F]
          rw [norm_mul,
            show -Complex.I * (⟪κ, x⟫_ℝ : ℂ) = ((-⟪κ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (screenedGreen_nonneg b (x - y)), mul_comm]
        rw [hpt, integral_const_mul, integral_sub_right_eq_self (screenedGreen b) y, mul_comm]
      rw [hnorm]
      exact hL_int.abs.const_mul _
  have hlhs :
      (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (φ x : ℂ)) =
        (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ y : EuclideanSpace ℝ (Fin 3),
            Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) * (laplacianSmoothingOp b φ y : ℂ) := by
    calc (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (φ x : ℂ))
        = ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
            ((∫ y : EuclideanSpace ℝ (Fin 3),
              screenedGreen b (x - y) * laplacianSmoothingOp b φ y : ℝ) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [screenedGreen_fundamental_solution_weak hb hφ hφc x]
      _ = ∫ x : EuclideanSpace ℝ (Fin 3), ∫ y : EuclideanSpace ℝ (Fin 3), F x y := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [F]
          rw [← integral_complex_ofReal, integral_const_mul]
      _ = ∫ y : EuclideanSpace ℝ (Fin 3), ∫ x : EuclideanSpace ℝ (Fin 3), F x y :=
          integral_integral_swap hF_int
      _ = ∫ y : EuclideanSpace ℝ (Fin 3),
            (((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) * (laplacianSmoothingOp b φ y : ℂ)) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← integral_add_right_eq_self (fun x ↦ F x y) y]
          have hfactor : (fun z : EuclideanSpace ℝ (Fin 3) ↦ F (z + y) y) =
              fun z ↦ (Complex.exp (-Complex.I * (⟪κ, y⟫_ℝ : ℂ)) *
                  (laplacianSmoothingOp b φ y : ℂ)) *
                (Complex.exp (-Complex.I * (⟪κ, z⟫_ℝ : ℂ)) * (screenedGreen b z : ℂ)) := by
            ext z
            dsimp only [F]
            rw [add_sub_cancel_right, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
            push_cast
            ring
          rw [hfactor, integral_const_mul, fourierPhys_screenedGreen hb κ, mul_comm]
      _ = _ := by rw [integral_const_mul]
  have hmul := congrArg (fun z : ℂ ↦ ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) * z) hlhs
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
    one_mul] at hmul
  exact hmul.symm

/-- The 3D Fourier transform converts `(1 - b² Δ) φ` into multiplication by `1 + b² ‖κ‖²`
for every `b : ℝ`. -/
theorem fourierPhys_laplacianSmoothingOp (b : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (κ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (laplacianSmoothingOp b φ x : ℂ) =
      ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (φ x : ℂ) := by
  by_cases hb0 : b = 0
  · subst hb0
    simp
  · have hpos : 0 < |b| := abs_pos.mpr hb0
    have hop : laplacianSmoothingOp b φ = laplacianSmoothingOp |b| φ := by
      simp [laplacianSmoothingOp_def, sq_abs]
    rw [hop, fourierPhys_laplacianSmoothingOp_pos hpos hφ hφc κ, sq_abs]

end FourierTransforms

/-! ### 2. Rotation Invariance and z-Axis Alignment -/

section RotationInvariance

/-- Ball integrals of `exp (i ⟪κ, x⟫) w ‖κ‖` are invariant under orthogonal transformations
`O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
theorem ball_integral_exp_inner_rotation_invariant
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (w : ℝ → ℂ) :
    ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * w ‖κ‖ =
      ∫ κ' in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ', O x⟫_ℝ : ℂ)) * w ‖κ'‖ := by
  have hpre : O ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R = Metric.ball 0 R := by
    ext κ
    simp [Metric.mem_ball, dist_zero_right]
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  have hemb : MeasurableEmbedding O := O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hcov := hmp.setIntegral_preimage_emb hemb
    (fun κ' : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (Complex.I * (⟪κ', O x⟫_ℝ : ℂ)) * w ‖κ'‖)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
  rw [hpre] at hcov
  rw [← hcov]
  refine setIntegral_congr_fun measurableSet_ball fun κ _ ↦ ?_
  rw [O.inner_map_map κ x, O.norm_map κ]

/-- Any nonzero vector `x : EuclideanSpace ℝ (Fin 3)` can be mapped by an orthogonal linear
isometry onto the positive `z`-axis `‖x‖ • e₂`. -/
theorem exists_linearIsometryEquiv_map_eq_smul_e2
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      O x = ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let u : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx]
  have he2_norm : ‖e₂‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 2
  let O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (u - e₂))ᗮ.reflection
  refine ⟨O, ?_⟩
  have hOu : O u = e₂ := Submodule.reflection_sub (hu_norm.trans he2_norm.symm)
  calc O x = O (‖x‖ • u) := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnx, one_smul]
    _ = ‖x‖ • O u := O.map_smul ‖x‖ u
    _ = ‖x‖ • e₂ := by rw [hOu]

/-- Any nonzero vector `x : EuclideanSpace ℝ (Fin 3)` can be mapped by a proper `SO(3)` rotation
(`LinearMap.det O.toLinearMap = 1`) onto the positive `z`-axis `‖x‖ • e₂`. -/
theorem exists_rotation_map_eq_smul_e2
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∃ O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      O x = ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
        LinearMap.det O.toLinearMap = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let u : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hnx]
  have he2_norm : ‖e₂‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 2
  have hxu : x = ‖x‖ • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hnx, one_smul]
  by_cases hue2 : u = e₂
  · refine ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), ?_, LinearMap.det_id⟩
    change x = ‖x‖ • e₂
    exact hxu.trans (congrArg (‖x‖ • ·) hue2)
  · let R₁ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ℝ ∙ (u - e₂))ᗮ.reflection
    let R₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (ℝ ∙ e₀)ᗮ.reflection
    have hR₁u : R₁ u = e₂ := Submodule.reflection_sub (hu_norm.trans he2_norm.symm)
    have he₂_mem : e₂ ∈ (ℝ ∙ e₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.inner_eq_zero (by decide)
    have hR₂e₂ : R₂ e₂ = e₂ := Submodule.reflection_mem_subspace_eq_self he₂_mem
    have hdet_orth : ∀ {v : EuclideanSpace ℝ (Fin 3)}, v ≠ 0 →
        LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = -1 := by
      intro v hv
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
        pow_one]
    have hdet₁ : LinearMap.det R₁.toLinearMap = -1 := hdet_orth (sub_ne_zero.mpr hue2)
    have hdet₂ : LinearMap.det R₂.toLinearMap = -1 :=
      hdet_orth ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0)
    refine ⟨R₁.trans R₂, ?_, ?_⟩
    · calc (R₁.trans R₂) x = R₂ (R₁ x) := LinearIsometryEquiv.trans_apply R₁ R₂ x
        _ = R₂ (R₁ (‖x‖ • u)) := congrArg (fun y ↦ R₂ (R₁ y)) hxu
        _ = R₂ (‖x‖ • R₁ u) := by rw [R₁.map_smul]
        _ = R₂ (‖x‖ • e₂) := by rw [hR₁u]
        _ = ‖x‖ • R₂ e₂ := R₂.map_smul ‖x‖ e₂
        _ = ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by rw [hR₂e₂]
    · have hcomp : (R₁.trans R₂).toLinearMap = R₂.toLinearMap ∘ₗ R₁.toLinearMap := by
        ext y; rfl
      rw [hcomp, LinearMap.det_comp, hdet₂, hdet₁]
      ring

end RotationInvariance

/-! ### 3. Angular Integrals -/

section AngularIntegrals

/-- Azimuthal angular integral `∫ φ in 0..2π, 1 = 2π`. -/
theorem integral_azimuthal_one : ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) = 2 * Real.pi := by
  simp [intervalIntegral.integral_const]

/-- Substitution `u = cos θ` transforms `∫ θ in 0..π, exp(i a cos θ) sin θ dθ` into
`∫ u in (-1)..1, exp(i a u) du`. -/
theorem integral_polar_cexp_cos_mul_sin_eq_subst (a : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (a : ℂ) * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) =
      ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))
  let G : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, g t
  have hg_cont : Continuous g := by fun_prop
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 u)
      (hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter) hg_cont.continuousAt
  have hF_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ -G (Real.cos t)) (g (Real.cos θ) * (Real.sin θ : ℂ)) θ := by
    intro θ _
    have hcomp := (hG_deriv (Real.cos θ)).scomp θ (Real.hasDerivAt_cos θ)
    refine hcomp.neg.congr_deriv ?_
    simp [Complex.real_smul, mul_comm]
  have hF_int : IntervalIntegrable (fun θ ↦ g (Real.cos θ) * (Real.sin θ : ℂ)) volume 0 Real.pi :=
    (hg_cont.comp Real.continuous_cos |>.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      |>.intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]
  simp only [Real.cos_pi, Real.cos_zero, neg_sub_neg]
  change (∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..(-1), g t = ∫ u in (-1 : ℝ)..1, g u
  rw [intervalIntegral.integral_symm (-1) 0, sub_neg_eq_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-1) 0)
      (hg_cont.intervalIntegrable 0 1)]

/-- Polar angular integral `∫ θ in 0..π, exp(i a cos θ) sin θ dθ = 2 sin a / a` for `a ≠ 0`. -/
theorem integral_polar_cexp_cos_mul_sin {a : ℝ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (a : ℂ) * (Real.cos θ : ℂ)) * (Real.sin θ : ℂ) =
      ((2 * Real.sin a / a : ℝ) : ℂ) := by
  rw [integral_polar_cexp_cos_mul_sin_eq_subst a]
  have hc : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
  have hlin : (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) =
      fun u : ℝ ↦ Complex.exp ((Complex.I * (a : ℂ)) * (u : ℂ)) := by
    ext u; ring_nf
  rw [hlin, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg]
  rw [show Complex.I * (a : ℂ) = (a : ℂ) * Complex.I by ring,
    show -((a : ℂ) * Complex.I) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  field_simp [hI, haC]
  ring

end AngularIntegrals

/-! ### 4. 3D Spherical Coordinates and Radial Reduction -/

section SphericalCoordinates

/-- 3D spherical coordinate map `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphericalPoint (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

theorem sphericalPoint_def (r θ φ : ℝ) :
    sphericalPoint r θ φ =
      WithLp.toLp 2
        ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by
  rw [sphericalPoint]

@[simp] theorem sphericalPoint_apply_zero (r θ φ : ℝ) :
    sphericalPoint r θ φ 0 = r * Real.sin θ * Real.cos φ := by
  simp [sphericalPoint_def]

@[simp] theorem sphericalPoint_apply_one (r θ φ : ℝ) :
    sphericalPoint r θ φ 1 = r * Real.sin θ * Real.sin φ := by
  simp [sphericalPoint_def]

@[simp] theorem sphericalPoint_apply_two (r θ φ : ℝ) :
    sphericalPoint r θ φ 2 = r * Real.cos θ := by
  simp [sphericalPoint_def]

@[simp] theorem norm_sphericalPoint {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalPoint r θ φ‖ = r := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (∑ i : Fin 3, ‖sphericalPoint r θ φ i‖ ^ 2) = r ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, sphericalPoint_apply_zero, sphericalPoint_apply_one,
      sphericalPoint_apply_two]
    calc (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
          (r * Real.cos θ) ^ 2
        = r ^ 2 * Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
            r ^ 2 * Real.cos θ ^ 2 := by ring
      _ = r ^ 2 * Real.sin θ ^ 2 * 1 + r ^ 2 * Real.cos θ ^ 2 := by
          rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr]

theorem inner_sphericalPoint_basisFun_two (r θ φ : ℝ) :
    ⟪sphericalPoint r θ φ, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ = r * Real.cos θ := by
  simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]

private def sphericalProdEquiv : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)).symm

private lemma measurePreserving_sphericalProdEquiv :
    MeasurePreserving sphericalProdEquiv volume volume := by
  have he : MeasurePreserving
      (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))
      volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))
  exact he.symm

private lemma sphericalProdEquiv_apply (z x y : ℝ) :
    sphericalProdEquiv (z, (x, y)) = WithLp.toLp 2 ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

private lemma norm_sq_sphericalProdEquiv (z x y : ℝ) :
    ‖sphericalProdEquiv (z, (x, y))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [sphericalProdEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

private lemma sphericalProdEquiv_spherical (r θ φ : ℝ) :
    sphericalProdEquiv (r * Real.cos θ,
        (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ)) = sphericalPoint r θ φ := by
  rw [sphericalProdEquiv_apply, sphericalPoint_def]

private lemma sin_pos_of_mem_Ioo_neg_pi_pi {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hsin : 0 < Real.sin θ) : θ ∈ Ioo 0 Real.pi := by
  refine ⟨?_, hθ.2⟩
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hneg
  · simp at hsin
  · have hpos : -θ ∈ Ioo 0 Real.pi := ⟨neg_pos.mpr hneg, neg_lt.mp hθ.1⟩
    have hs : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi hpos.1 hpos.2
    rw [Real.sin_neg] at hs
    linarith

private lemma mem_Ioo_neg_pi_pi_sub_pi_iff {φ : ℝ} :
    φ - Real.pi ∈ Ioo (-Real.pi) Real.pi ↔ φ ∈ Ioo 0 (2 * Real.pi) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma neg_polarCoord_symm_sub_pi (ρ φ : ℝ) :
    -polarCoord.symm (ρ, φ - Real.pi) = (ρ * Real.cos φ, ρ * Real.sin φ) := by
  ext <;> simp [polarCoord, Real.cos_sub_pi, Real.sin_sub_pi]

private lemma spherical_polar_step {R C : ℝ} (hR_pos : 0 < R)
    {H : ℝ → ℝ × ℝ → ℂ} (hH_meas : Measurable (Function.uncurry H))
    (hH_bdd : ∀ z q, ‖H z q‖ ≤ C)
    (hH_vanish : ∀ z ρ φ : ℝ, R ≤ |ρ| → H z (ρ * Real.cos φ, ρ * Real.sin φ) = 0) (z : ℝ) :
    (∫ q : ℝ × ℝ, H z q) =
      ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ ρ in Ioi (0 : ℝ),
        (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ) := by
  have hneg : (∫ q : ℝ × ℝ, H z q) = ∫ q : ℝ × ℝ, H z (-q) :=
    (integral_neg_eq_self (fun q : ℝ × ℝ ↦ H z q) volume).symm
  rw [hneg, ← integral_comp_polarCoord_symm (fun q ↦ H z (-q))]
  have hrect_meas : MeasurableSet (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpol_meas : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
  have hind_eq :
      (polarCoord.target).indicator (fun p : ℝ × ℝ ↦ p.1 • H z (-polarCoord.symm p)) =
        (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ p.1 • H z (-polarCoord.symm p)) := by
    ext ⟨ρ, φ'⟩
    by_cases hp : (ρ, φ') ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
    · have hp' : (ρ, φ') ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
    · by_cases hp' : (ρ, φ') ∈ polarCoord.target
      · have hRρ : R ≤ ρ := by
          by_contra hlt
          push Not at hlt
          exact hp ⟨⟨hp'.1, hlt⟩, hp'.2⟩
        have hvan : H z (-polarCoord.symm (ρ, φ')) = 0 := by
          have hneg_pol : -polarCoord.symm (ρ, φ') =
              (ρ * Real.cos (φ' + Real.pi), ρ * Real.sin (φ' + Real.pi)) := by
            ext <;> simp [polarCoord, Real.cos_add_pi, Real.sin_add_pi]
          rw [hneg_pol]
          exact hH_vanish z ρ (φ' + Real.pi) ((le_abs_self ρ).trans' hRρ)
        rw [Set.indicator_of_mem hp', Set.indicator_of_notMem hp, hvan, smul_zero]
      · rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hint_rect : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • H z (-polarCoord.symm p))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hmp : Measurable (fun p : ℝ × ℝ ↦ p.1 • H z (-polarCoord.symm p)) :=
      measurable_fst.smul (hH_meas.comp (measurable_const.prodMk
        (measurable_neg.comp continuous_polarCoord_symm.measurable)))
    refine ⟨hmp.aestronglyMeasurable, ?_⟩
    have hvol : (volume.prod volume : Measure (ℝ × ℝ))
        (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
    refine HasFiniteIntegral.mono' (integrableOn_const (C := R * C) hvol).hasFiniteIntegral ?_
    filter_upwards [ae_restrict_mem hrect_meas] with ⟨ρ, φ'⟩ hp
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le]
    exact mul_le_mul hp.1.2.le (hH_bdd _ _) (norm_nonneg _) hR_pos.le
  have hstep_a :
      (∫ p in polarCoord.target, p.1 • H z (-polarCoord.symm p)) =
        ∫ φ' in Ioo (-Real.pi) Real.pi, ∫ ρ in Ioo 0 R,
          (ρ : ℂ) * H z (-polarCoord.symm (ρ, φ')) := by
    have hswap := setIntegral_prod_swap (Ioo (-Real.pi) Real.pi) (Ioo 0 R)
      ((fun p : ℝ × ℝ ↦ p.1 • H z (-polarCoord.symm p)) ∘ Prod.swap)
      (μ := volume) (ν := volume)
    simp only [Function.comp_apply, Prod.swap_swap] at hswap
    have hint_swap : IntegrableOn (fun p : ℝ × ℝ ↦ p.swap.1 • H z (-polarCoord.symm p.swap))
        (Ioo (-Real.pi) Real.pi ×ˢ Ioo 0 R) (volume.prod volume) := hint_rect.swap
    rw [← integral_indicator hpol_meas, hind_eq, integral_indicator hrect_meas,
      Measure.volume_eq_prod, hswap, setIntegral_prod _ hint_swap]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ' _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
    exact Complex.real_smul
  rw [hstep_a]
  have hshift :
      (∫ φ' in Ioo (-Real.pi) Real.pi, ∫ ρ in Ioo 0 R,
        (ρ : ℂ) * H z (-polarCoord.symm (ρ, φ'))) =
      ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ ρ in Ioo 0 R,
        (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ) := by
    rw [← integral_indicator measurableSet_Ioo,
      ← integral_sub_right_eq_self _ Real.pi,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
    by_cases hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)
    · have hφ' : φ - Real.pi ∈ Ioo (-Real.pi) Real.pi :=
        mem_Ioo_neg_pi_pi_sub_pi_iff.mpr hφ
      simp only [Set.indicator_of_mem hφ', Set.indicator_of_mem hφ]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
      rw [neg_polarCoord_symm_sub_pi]
    · have hφ' : φ - Real.pi ∉ Ioo (-Real.pi) Real.pi :=
        fun hc ↦ hφ (mem_Ioo_neg_pi_pi_sub_pi_iff.mp hc)
      simp [hφ', hφ]
  rw [hshift]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
  by_cases hρ : ρ ∈ Ioo 0 R
  · simp [hρ, hρ.1]
  · by_cases hρ' : ρ ∈ Ioi (0 : ℝ)
    · have hRρ : R ≤ ρ := by
        by_contra hlt
        push Not at hlt
        exact hρ ⟨hρ', hlt⟩
      simp [hρ, hρ', hH_vanish z ρ φ ((le_abs_self ρ).trans' hRρ)]
    · simp [hρ, hρ']

private lemma spherical_swap_step {R C : ℝ} (hR_pos : 0 < R)
    {H : ℝ → ℝ × ℝ → ℂ} (hH_meas : Measurable (Function.uncurry H))
    (hH_bdd : ∀ z q, ‖H z q‖ ≤ C)
    (hH_vanish : ∀ z ρ φ : ℝ, R ≤ |ρ| → H z (ρ * Real.cos φ, ρ * Real.sin φ) = 0)
    (hH_vanish_z : ∀ z x y : ℝ, R ≤ |z| → H z (x, y) = 0) :
    (∫ z : ℝ, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi),
        ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)) =
      ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z : ℝ,
        ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ) := by
  let K : ℝ → ℝ → ℂ := fun z φ ↦
    ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)
  have hK_eq_Ioo : ∀ z φ : ℝ, K z φ =
      ∫ ρ in Ioo 0 R, (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ) := by
    intro z φ
    dsimp only [K]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
    by_cases hρ : ρ ∈ Ioo 0 R
    · simp [hρ, hρ.1]
    · by_cases hρ' : ρ ∈ Ioi (0 : ℝ)
      · have hRρ : R ≤ ρ := by
          by_contra hlt
          push Not at hlt
          exact hρ ⟨hρ', hlt⟩
        simp [hρ, hρ', hH_vanish z ρ φ ((le_abs_self ρ).trans' hRρ)]
      · simp [hρ, hρ']
  have hK_vanish : ∀ z φ : ℝ, z ∉ Ioo (-R) R → K z φ = 0 := by
    intro z φ hz
    have hRz : R ≤ |z| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
      rcases hz with h1 | h2
      · exact (le_neg.mp h1).trans (neg_le_abs z)
      · exact h2.trans (le_abs_self z)
    dsimp only [K]
    have h0 : ∀ ρ : ℝ, (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ) = 0 := fun ρ ↦ by
      rw [hH_vanish_z z _ _ hRz, mul_zero]
    simp [h0]
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioo (-R) R)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
    have hmeas_inner : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (ρ : ℝ) ↦
        (Ioo 0 R).indicator
          (fun r ↦ (r : ℂ) * H p.1 (r * Real.cos p.2, r * Real.sin p.2)) ρ) := by
      refine Measurable.stronglyMeasurable ?_
      refine Measurable.indicator ?_ (measurableSet_Ioo.preimage measurable_snd)
      refine (Complex.continuous_ofReal.measurable.comp measurable_snd).mul ?_
      refine hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk ?_)
      have hφm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
      exact (measurable_snd.mul (Real.continuous_cos.measurable.comp hφm)).prodMk
        (measurable_snd.mul (Real.continuous_sin.measurable.comp hφm))
    have hK_meas : StronglyMeasurable (Function.uncurry K) := by
      have hfn : Function.uncurry K = fun p : ℝ × ℝ ↦
          ∫ ρ : ℝ, (Ioo 0 R).indicator
            (fun r ↦ (r : ℂ) * H p.1 (r * Real.cos p.2, r * Real.sin p.2)) ρ := by
        ext ⟨z, φ⟩
        rw [Function.uncurry_apply_pair, hK_eq_Ioo, ← integral_indicator measurableSet_Ioo]
      rw [hfn]
      exact hmeas_inner.integral_prod_right
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    have : IsFiniteMeasure (volume.restrict (Ioo (-R) R)) :=
      ⟨by simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ioo, ENNReal.ofReal_lt_top]⟩
    have : IsFiniteMeasure (volume.restrict (Ioo 0 (2 * Real.pi))) :=
      ⟨by simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ioo, ENNReal.ofReal_lt_top]⟩
    refine HasFiniteIntegral.mono' (integrable_const (c := R * C * R)
        (μ := (volume.restrict (Ioo (-R) R)).prod (volume.restrict (Ioo 0 (2 * Real.pi))))
        ).hasFiniteIntegral (Eventually.of_forall fun ⟨z, φ⟩ ↦ ?_)
    rw [Function.uncurry_apply_pair, hK_eq_Ioo]
    calc ‖∫ ρ in Ioo 0 R, (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)‖
        ≤ ∫ ρ in Ioo 0 R, ‖(ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo 0 R, R * C := by
          refine setIntegral_mono_on ?_ (integrableOn_const
            (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne) measurableSet_Ioo fun ρ hρ ↦ ?_
          · have hmρ : Measurable (fun ρ : ℝ ↦ (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)) :=
              Complex.continuous_ofReal.measurable.mul (hH_meas.comp (measurable_const.prodMk
                ((measurable_id.mul measurable_const).prodMk
                  (measurable_id.mul measurable_const))))
            exact ⟨hmρ.aestronglyMeasurable.norm, HasFiniteIntegral.mono'
              (integrableOn_const (C := R * C)
                (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne).hasFiniteIntegral
                (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
                  rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
                  exact mul_le_mul hρ.2.le (hH_bdd _ _) (norm_nonneg _) hR_pos.le)⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
            exact mul_le_mul hρ.2.le (hH_bdd _ _) (norm_nonneg _) hR_pos.le
      _ = R * C * R := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hR_pos.le, sub_zero, smul_eq_mul,
            mul_comm]
  have hleft : (∫ z : ℝ, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), K z φ) =
      ∫ z in Ioo (-R) R, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), K z φ := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioo (-R) R
    · simp [hz]
    · simp [hz, hK_vanish z _ hz]
  have hright : (∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z : ℝ, K z φ) =
      ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z in Ioo (-R) R, K z φ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioo (-R) R
    · simp [hz]
    · simp [hz, hK_vanish z φ hz]
  change (∫ z : ℝ, ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), K z φ) =
    ∫ φ in Ioo (0 : ℝ) (2 * Real.pi), ∫ z : ℝ, K z φ
  rw [hleft, hright]
  exact integral_integral_swap hK_int

private lemma spherical_meridian_step {R C : ℝ} (hR_pos : 0 < R)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 R))
    {H : ℝ → ℝ × ℝ → ℂ} (hH_meas : Measurable (Function.uncurry H))
    (hH_bdd : ∀ z q, ‖H z q‖ ≤ C)
    (hH_vanish : ∀ z ρ φ : ℝ, R ≤ |ρ| → H z (ρ * Real.cos φ, ρ * Real.sin φ) = 0)
    (hH_vanish_z : ∀ z x y : ℝ, R ≤ |z| → H z (x, y) = 0)
    (hH_vanish_sph : ∀ r θ φ : ℝ, R ≤ r → 0 ≤ r →
      H (r * Real.cos θ) (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ) = 0)
    (hH_eq : ∀ r θ φ : ℝ, r ∈ Ioo 0 R → θ ∈ Ioo 0 Real.pi →
      H (r * Real.cos θ) (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ) =
        f (sphericalPoint r θ φ))
    (φ : ℝ) :
    (∫ z : ℝ, ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)) =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
        f (sphericalPoint r θ φ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) := by
  let L : ℝ × ℝ → ℂ := fun q ↦
    if 0 < q.2 then (q.2 : ℂ) * H q.1 (q.2 * Real.cos φ, q.2 * Real.sin φ) else 0
  have hL_meas : Measurable L := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    refine (Complex.continuous_ofReal.measurable.comp measurable_snd).mul ?_
    exact hH_meas.comp (measurable_fst.prodMk
      ((measurable_snd.mul measurable_const).prodMk (measurable_snd.mul measurable_const)))
  have hL_vanish : ∀ q : ℝ × ℝ, q ∉ Ioo (-R) R ×ˢ Ioo 0 R → L q = 0 := by
    intro ⟨z, ρ⟩ hq
    by_cases hρ0 : 0 < ρ
    · have hnot : ¬(|z| < R ∧ ρ < R) := fun ⟨hz1, hρ1⟩ ↦ hq ⟨abs_lt.mp hz1, ⟨hρ0, hρ1⟩⟩
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hz | hρ
      · simp [L, hρ0, hH_vanish_z z _ _ hz]
      · simp [L, hρ0, hH_vanish z ρ φ ((le_abs_self ρ).trans' hρ)]
    · simp [L, hρ0]
  have hL_int : Integrable L volume := by
    have hL_ind : (Ioo (-R) R ×ˢ Ioo 0 R).indicator L = L := by
      ext q
      by_cases hq : q ∈ Ioo (-R) R ×ˢ Ioo 0 R
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq, hL_vanish q hq]
    rw [← hL_ind, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine ⟨hL_meas.aestronglyMeasurable.restrict, ?_⟩
    have hvol : (volume : Measure (ℝ × ℝ)) (Ioo (-R) R ×ˢ Ioo 0 R) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
    refine HasFiniteIntegral.mono' (integrableOn_const (C := R * C) hvol).hasFiniteIntegral ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨z, ρ⟩ hq
    simp only [L, hq.2.1, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.2.1.le]
    exact mul_le_mul hq.2.2.le (hH_bdd _ _) (norm_nonneg _) hR_pos.le
  have hprod :
      (∫ z : ℝ, ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * H z (ρ * Real.cos φ, ρ * Real.sin φ)) =
        ∫ q : ℝ × ℝ, L q := by
    have hL_int' : Integrable L (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, integral_prod L hL_int']
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
    by_cases hρ : 0 < ρ <;> simp [L, hρ]
  rw [hprod, ← integral_comp_polarCoord_symm L]
  have hpol_meas : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
  have hrect_meas : MeasurableSet (Ioo 0 R ×ˢ Ioo 0 Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hind_eq :
      (polarCoord.target).indicator (fun p : ℝ × ℝ ↦ p.1 • L (polarCoord.symm p)) =
        (Ioo 0 R ×ˢ Ioo 0 Real.pi).indicator
          (fun p : ℝ × ℝ ↦ f (sphericalPoint p.1 p.2 φ) * ((p.1 ^ 2 * Real.sin p.2 : ℝ) : ℂ)) := by
    ext ⟨r, θ⟩
    by_cases hp : (r, θ) ∈ Ioo 0 R ×ˢ Ioo 0 Real.pi
    · have hp' : (r, θ) ∈ polarCoord.target :=
        ⟨hp.1.1, ⟨(neg_lt_zero.mpr Real.pi_pos).trans hp.2.1, hp.2.2⟩⟩
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
      have hrsin : 0 < r * Real.sin θ := mul_pos hp.1.1 hsin
      rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
      simp only [polarCoord_symm_apply, L, hrsin, ↓reduceIte, Complex.real_smul]
      rw [hH_eq r θ φ hp.1 hp.2]
      push_cast
      ring
    · by_cases hp' : (r, θ) ∈ polarCoord.target
      · rw [Set.indicator_of_mem hp', Set.indicator_of_notMem hp]
        have hsin_or : r * Real.sin θ ≤ 0 ∨ R ≤ r := by
          by_cases hsin : 0 < r * Real.sin θ
          · right
            by_contra hrR
            push Not at hrR
            have hθ : θ ∈ Ioo 0 Real.pi :=
              sin_pos_of_mem_Ioo_neg_pi_pi hp'.2 ((mul_pos_iff_of_pos_left hp'.1).mp hsin)
            exact hp ⟨⟨hp'.1, hrR⟩, hθ⟩
          · left; exact not_lt.mp hsin
        rcases hsin_or with hle | hRr
        · simp [polarCoord_symm_apply, L, not_lt.mpr hle]
        · by_cases hrs : 0 < r * Real.sin θ
          · have hvan : H (r * Real.cos θ)
                (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ) = 0 :=
              hH_vanish_sph r θ φ hRr hp'.1.le
            simp [polarCoord_symm_apply, L, hrs, hvan]
          · simp [polarCoord_symm_apply, L, hrs]
      · rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
  have hint_sph : IntegrableOn
      (fun p : ℝ × ℝ ↦ f (sphericalPoint p.1 p.2 φ) * ((p.1 ^ 2 * Real.sin p.2 : ℝ) : ℂ))
      (Ioo 0 R ×ˢ Ioo 0 Real.pi) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont_sph : ContinuousOn
        (fun p : ℝ × ℝ ↦ f (sphericalPoint p.1 p.2 φ) * ((p.1 ^ 2 * Real.sin p.2 : ℝ) : ℂ))
        (Icc 0 R ×ˢ Icc 0 Real.pi) := by
      have hsph_cont : Continuous (fun p : ℝ × ℝ ↦ sphericalPoint p.1 p.2 φ) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
        refine continuous_pi fun i ↦ ?_
        fin_cases i <;> fun_prop
      have hf_comp : ContinuousOn (fun p : ℝ × ℝ ↦ f (sphericalPoint p.1 p.2 φ))
          (Icc 0 R ×ˢ Icc 0 Real.pi) := by
        refine hf.comp hsph_cont.continuousOn fun p hp ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_sphericalPoint hp.1.1]
        exact hp.1.2
      exact hf_comp.mul (by fun_prop)
    exact (hcont_sph.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator hpol_meas, hind_eq, integral_indicator hrect_meas,
    Measure.volume_eq_prod, setIntegral_prod _ hint_sph,
    intervalIntegral.integral_of_le hR_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- 3D spherical coordinate integral formula on `Metric.ball 0 R` for continuous functions. -/
theorem integral_ball_spherical_three {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 R)) :
    ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f κ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
        f (sphericalPoint r θ φ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  let F : EuclideanSpace ℝ (Fin 3) → ℂ := (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R).indicator f
  have hf_int_ball : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    (hf.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hf_int_ball
  have hF_meas : Measurable F := by
    classical
    have hcont : ContinuousOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
      hf.mono Metric.ball_subset_closedBall
    have hpw : F = Set.piecewise (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) f 0 := by
      ext κ; simp [F, Set.indicator, Set.piecewise]
    rw [hpw]
    exact ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn measurableSet_ball
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).exists_bound_of_continuousOn hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hR_pos.le))
  have hF_bdd : ∀ κ, ‖F κ‖ ≤ C := fun κ ↦ by
    by_cases hκ : κ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    · simpa [F, hκ] using hC κ (Metric.ball_subset_closedBall hκ)
    · simpa [F, hκ] using hC0
  let H : ℝ → ℝ × ℝ → ℂ := fun z q ↦ F (sphericalProdEquiv (z, q))
  have hH_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ H p.1 p.2) volume :=
    (measurePreserving_sphericalProdEquiv.integrable_comp_emb
      sphericalProdEquiv.measurableEmbedding).mpr hF_int
  have hH_meas : Measurable (Function.uncurry H) :=
    hF_meas.comp sphericalProdEquiv.measurable
  have hH_bdd : ∀ z q, ‖H z q‖ ≤ C := fun z q ↦ hF_bdd _
  have hH_vanish : ∀ z ρ φ : ℝ, R ≤ |ρ| → H z (ρ * Real.cos φ, ρ * Real.sin φ) = 0 := by
    intro z ρ φ hρ
    have hnorm : R ^ 2 ≤ ‖sphericalProdEquiv (z, (ρ * Real.cos φ, ρ * Real.sin φ))‖ ^ 2 := by
      rw [norm_sq_sphericalProdEquiv]
      have hring : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
        calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
            = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hring]
      nlinarith [sq_abs ρ, sq_nonneg z]
    have hnot : sphericalProdEquiv (z, (ρ * Real.cos φ, ρ * Real.sin φ)) ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact (le_of_sq_le_sq hnorm (norm_nonneg _))
    exact Set.indicator_of_notMem hnot f
  have hH_vanish_z : ∀ z x y : ℝ, R ≤ |z| → H z (x, y) = 0 := by
    intro z x y hz
    have hnorm : R ^ 2 ≤ ‖sphericalProdEquiv (z, (x, y))‖ ^ 2 := by
      rw [norm_sq_sphericalProdEquiv]
      nlinarith [sq_abs z, sq_nonneg x, sq_nonneg y]
    have hnot : sphericalProdEquiv (z, (x, y)) ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      exact (le_of_sq_le_sq hnorm (norm_nonneg _))
    exact Set.indicator_of_notMem hnot f
  have hH_vanish_sph : ∀ r θ φ : ℝ, R ≤ r → 0 ≤ r →
      H (r * Real.cos θ) (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ) = 0 := by
    intro r θ φ hRr hr0
    have hnot : sphericalPoint r θ φ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_sphericalPoint hr0, not_lt]
      exact hRr
    dsimp only [H, F]
    rw [sphericalProdEquiv_spherical, Set.indicator_of_notMem hnot]
  have hH_eq : ∀ r θ φ : ℝ, r ∈ Ioo 0 R → θ ∈ Ioo 0 Real.pi →
      H (r * Real.cos θ) (r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ) =
        f (sphericalPoint r θ φ) := by
    intro r θ φ hr _
    have hmem : sphericalPoint r θ φ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_sphericalPoint hr.1.le]
      exact hr.2
    dsimp only [H, F]
    rw [sphericalProdEquiv_spherical, Set.indicator_of_mem hmem]
  have step1 : ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f κ =
      ∫ z : ℝ, ∫ q : ℝ × ℝ, H z q := by
    rw [← integral_indicator measurableSet_ball]
    change ∫ κ, F κ = _
    rw [← measurePreserving_sphericalProdEquiv.integral_comp']
    exact integral_prod (fun p : ℝ × (ℝ × ℝ) ↦ H p.1 p.2) hH_int
  rw [step1]
  simp_rw [spherical_polar_step hR_pos hH_meas hH_bdd hH_vanish]
  rw [spherical_swap_step hR_pos hH_meas hH_bdd hH_vanish hH_vanish_z,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
  exact spherical_meridian_step hR_pos hf hH_meas hH_bdd hH_vanish hH_vanish_z
    hH_vanish_sph hH_eq φ

/-- Spherical reduction of `∫ κ in ball 0 R, exp (i ⟪κ, x⟫) w ‖κ‖` for `x ≠ 0` and `R ≥ 0`. -/
theorem integral_ball_exp_inner_mul_radial {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 R)) :
    ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (w ‖κ‖ : ℂ) =
      ((4 * Real.pi / ‖x‖ : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..R, ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hR with rfl | _
  · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_map_eq_smul_e2 hx
  rw [ball_integral_exp_inner_rotation_invariant O R x (fun t ↦ (w t : ℂ)), hO]
  have hcont : ContinuousOn (fun κ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (⟪κ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ : ℂ)) *
        (w ‖κ‖ : ℂ))
      (Metric.closedBall 0 R) := by
    have h1 : Continuous (fun κ : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (Complex.I *
          (⟪κ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ : ℂ))) := by fun_prop
    have h2 : ContinuousOn (fun κ : EuclideanSpace ℝ (Fin 3) ↦ (w ‖κ‖ : ℂ))
        (Metric.closedBall 0 R) := by
      refine Complex.continuous_ofReal.comp_continuousOn (hw.comp continuous_norm.continuousOn ?_)
      intro κ hκ
      exact ⟨norm_nonneg κ, mem_closedBall_zero_iff.mp hκ⟩
    exact h1.continuousOn.mul h2
  rw [integral_ball_spherical_three hR hcont]
  have hinner_eval : ∀ r θ φ : ℝ,
      ⟪sphericalPoint r θ φ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ =
        r * ‖x‖ * Real.cos θ := fun r θ φ ↦ by
    rw [inner_smul_right, inner_sphericalPoint_basisFun_two]
    ring
  have hr_integrand : ∀ φ : ℝ,
      (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I *
            (⟪sphericalPoint r θ φ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ : ℂ)) *
          (w ‖sphericalPoint r θ φ‖ : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
      ((2 / ‖x‖ : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..R, ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ) := by
    intro φ
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I *
              (⟪sphericalPoint r θ φ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ : ℂ)) *
            (w ‖sphericalPoint r θ φ‖ : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ))
        (fun r : ℝ ↦ ((2 / ‖x‖ : ℝ) : ℂ) * ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ))
        (Ioc 0 R) := by
      intro r hr
      dsimp only
      have hr_pos : 0 < r := hr.1
      have hfactor :
          (fun θ : ℝ ↦
            Complex.exp (Complex.I *
                (⟪sphericalPoint r θ φ, ‖x‖ • EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ : ℂ)) *
              (w ‖sphericalPoint r θ φ‖ : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
          fun θ : ℝ ↦
            ((w r * r ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((r * ‖x‖ : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
                (Real.sin θ : ℂ)) := by
        ext θ
        rw [hinner_eval, norm_sphericalPoint hr_pos.le]
        push_cast
        ring
      rw [hfactor, intervalIntegral.integral_const_mul,
        integral_polar_cexp_cos_mul_sin (mul_pos hr_pos hx_pos).ne', ← Complex.ofReal_mul]
      push_cast
      field_simp [hr_pos.ne', hx_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
  simp_rw [hr_integrand, intervalIntegral.integral_const, Complex.real_smul, sub_zero,
    ← mul_assoc]
  rw [show ((2 * Real.pi : ℝ) : ℂ) * ((2 / ‖x‖ : ℝ) : ℂ) = ((4 * Real.pi / ‖x‖ : ℝ) : ℂ) by
    push_cast; ring]

/-- Iterated 3D spherical coordinate integral `(φ, θ, r)` matching the ball radial sine formula
directly via `integral_azimuthal_one` and `integral_polar_cexp_cos_mul_sin`. -/
theorem integral_spherical_three_exp_inner_mul_radial {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 R)) :
    ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R,
        Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
          (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) =
      ((4 * Real.pi / ‖x‖ : ℝ) : ℂ) *
        ∫ r in (0 : ℝ)..R, ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hswap :
      (∫ θ in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R,
        Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
          (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
          (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    rw [Set.uIoc_of_le (Real.pi_pos.le), Set.uIoc_of_le hR]
    have hcont' : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.2 : ℂ) * (‖x‖ : ℂ) * (Real.cos p.1 : ℂ)) *
          (w p.2 : ℂ) * ((p.2 ^ 2 * Real.sin p.1 : ℝ) : ℂ))
        (Icc 0 Real.pi ×ˢ Icc 0 R) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.2 : ℂ) * (‖x‖ : ℂ) * (Real.cos p.1 : ℂ))) := by fun_prop
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 : ℂ)) (Icc 0 Real.pi ×ˢ Icc 0 R) :=
        Complex.continuous_ofReal.comp_continuousOn
          (hw.comp continuous_snd.continuousOn fun p hp ↦ hp.2)
      have h3 : Continuous (fun p : ℝ × ℝ ↦ ((p.2 ^ 2 * Real.sin p.1 : ℝ) : ℂ)) := by fun_prop
      exact (h1.continuousOn.mul h2).mul h3.continuousOn
    exact (hcont'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [hswap]
  have hr_eq :
      (∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
          (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
      ((2 / ‖x‖ : ℝ) : ℂ) * ∫ r in (0 : ℝ)..R, ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    have hcongr : Set.EqOn
        (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
            (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ))
        (fun r : ℝ ↦ ((2 / ‖x‖ : ℝ) : ℂ) * ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ))
        (Ioc 0 R) := by
      intro r hr
      dsimp only
      have hr_pos : 0 < r := hr.1
      have hfactor :
          (fun θ : ℝ ↦
            Complex.exp (Complex.I * (r : ℂ) * (‖x‖ : ℂ) * (Real.cos θ : ℂ)) *
              (w r : ℂ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
          fun θ : ℝ ↦
            ((w r * r ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((r * ‖x‖ : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
                (Real.sin θ : ℂ)) := by
        ext θ; push_cast; ring
      rw [hfactor, intervalIntegral.integral_const_mul,
        integral_polar_cexp_cos_mul_sin (mul_pos hr_pos hx_pos).ne', ← Complex.ofReal_mul]
      push_cast
      field_simp [hr_pos.ne', hx_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
  rw [hr_eq, intervalIntegral.integral_const, Complex.real_smul, sub_zero, ← mul_assoc]
  have haz : ((2 * Real.pi : ℝ) : ℂ) = ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) : ℝ) : ℂ) := by
    rw [integral_azimuthal_one]
  congr 1
  push_cast
  ring

/-- Truncated inverse Fourier integral reduction for `(1 + b² ‖κ‖²)⁻¹` on `Metric.ball 0 R`. -/
theorem invFourier_ball_screenedGreen_eq_radial_sine {b : ℝ} (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) =
      (((2 * Real.pi ^ 2 * b ^ 2 * ‖x‖)⁻¹ *
        ∫ u in (0 : ℝ)..(b * R), u * Real.sin ((‖x‖ / b) * u) / (1 + u ^ 2) : ℝ) : ℂ) := by
  let w : ℝ → ℝ := fun r ↦ (1 + b ^ 2 * r ^ 2)⁻¹
  have hw : ContinuousOn w (Set.Icc 0 R) := by
    refine Continuous.continuousOn ?_
    refine Continuous.inv₀ (by fun_prop) fun r ↦ by positivity
  have hdiv :
      (∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) =
      ∫ κ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) * (w ‖κ‖ : ℂ) := by
    refine setIntegral_congr_fun measurableSet_ball fun κ _ ↦ ?_
    simp [w, div_eq_mul_inv]
  rw [hdiv, integral_ball_exp_inner_mul_radial hR hx hw]
  have hreal_int :
      (∫ r in (0 : ℝ)..R, ((r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ)) =
        ((∫ r in (0 : ℝ)..R, r * Real.sin (r * ‖x‖) * w r : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hreal_int]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u * Real.sin ((‖x‖ / b) * u) / (1 + u ^ 2)) (a := 0) (b := R) hb.ne'
  rw [mul_zero, smul_eq_mul] at hsub
  have heq_r :
      (∫ r in (0 : ℝ)..R, (b * r) * Real.sin ((‖x‖ / b) * (b * r)) / (1 + (b * r) ^ 2)) =
      b * ∫ r in (0 : ℝ)..R, r * Real.sin (r * ‖x‖) * w r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [w]
    rw [show (‖x‖ / b) * (b * r) = r * ‖x‖ by field_simp [hb.ne'],
      show (b * r) ^ 2 = b ^ 2 * r ^ 2 by ring]
    ring
  rw [heq_r] at hsub
  have hint_eq :
      ∫ r in (0 : ℝ)..R, r * Real.sin (r * ‖x‖) * w r =
        (b ^ 2)⁻¹ * ∫ u in (0 : ℝ)..(b * R), u * Real.sin ((‖x‖ / b) * u) / (1 + u ^ 2) := by
    have hinv := congrArg (fun t ↦ b⁻¹ * t) hsub
    rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul, ← mul_assoc,
      show b⁻¹ * b⁻¹ = (b ^ 2)⁻¹ by ring] at hinv
    exact hinv
  rw [hint_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hb.ne', Real.pi_ne_zero, hx_ne]
  ring

/-- Global `L¹` integrability of `κ ↦ exp (i ⟪κ, r⟫) / (1 + b² ‖κ‖²)²` on `ℝ³`. -/
theorem integrable_cexp_div_one_add_sq_sq {b : ℝ} (hb : 0 < b)
    (r : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ))
      volume := by
  let g : ℝ → ℝ := fun s ↦ ((1 + b ^ 2 * s ^ 2) ^ 2)⁻¹
  have hg_int_on : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Ioi 0) volume := by
    have h01 : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Ioc 0 1) volume := by
      have hcont : Continuous (fun s : ℝ ↦ s ^ 2 * g s) := by
        refine (continuous_pow 2).mul (Continuous.inv₀ (by fun_prop) fun s ↦ by positivity)
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1i : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Ioi 1) volume := by
      have hrpow : IntegrableOn (fun s : ℝ ↦ (b ^ 4)⁻¹ * s ^ (-2 : ℝ)) (Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
      refine hrpow.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      dsimp only [g]
      rw [Real.norm_of_nonneg (by positivity)]
      have hden : b ^ 4 * s ^ 4 ≤ (1 + b ^ 2 * s ^ 2) ^ 2 := by
        have h1 : b ^ 2 * s ^ 2 ≤ 1 + b ^ 2 * s ^ 2 := le_add_of_nonneg_left zero_le_one
        have h2 : (b ^ 2 * s ^ 2) ^ 2 ≤ (1 + b ^ 2 * s ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (b ^ 2 * s ^ 2) ^ 2 = b ^ 4 * s ^ 4 by ring]
      calc s ^ 2 * ((1 + b ^ 2 * s ^ 2) ^ 2)⁻¹
          ≤ s ^ 2 * (b ^ 4 * s ^ 4)⁻¹ := by gcongr
        _ = (b ^ 4)⁻¹ * s ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hs0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hb.ne', hs0.ne']
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h01.union h1i
  have hreal_int : Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦ g ‖κ‖) volume := by
    rw [MeasureTheory.integrable_fun_norm_addHaar
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))),
      finrank_euclideanSpace_fin]
    simpa [smul_eq_mul] using hg_int_on
  have hmeas : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ)) volume := by
    have hcont : Continuous (fun κ : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun κ ↦
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by positivity))
    exact hcont.aestronglyMeasurable
  refine hreal_int.mono' hmeas (Eventually.of_forall fun κ ↦ ?_)
  rw [norm_div,
    show Complex.I * (⟪κ, r⟫_ℝ : ℂ) = ((⟪κ, r⟫_ℝ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp [g, div_eq_mul_inv]

/-- Radial sine reduction of `((2π)⁻³) ∫ exp(i ⟪κ, r⟫) / (1 + b² ‖κ‖²)² dκ` for `r ≠ 0`. -/
theorem invFourier_sq_eq_radial_sine {b : ℝ} (hb : 0 < b)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ κ : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ) =
      (((2 * Real.pi ^ 2 * b ^ 2 * ‖r‖)⁻¹ *
        ∫ u in Ioi (0 : ℝ), u * Real.sin ((‖r‖ / b) * u) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun s ↦ (((1 + b ^ 2 * s ^ 2) ^ 2 : ℝ)⁻¹ : ℂ)
  have hg_int : Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦ g ‖κ‖) volume := by
    have h0 := integrable_cexp_div_one_add_sq_sq hb 0
    refine h0.congr (Eventually.of_forall fun κ ↦ ?_)
    simp [g, div_eq_mul_inv]
  have hrewrite :
      (∫ κ : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) / ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ)) =
      ∫ κ : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪κ, r⟫_ℝ : ℂ)) * g ‖κ‖ := by
    refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
    simp [g, div_eq_mul_inv]
  rw [hrewrite, MeasureTheory.fourierPhys_pos_radial_finThree hg_int hr]
  have hreal_rad :
      (∫ s in Ioi (0 : ℝ), g s * (Real.sin (s * ‖r‖) : ℂ) * (s : ℂ)) =
        ((∫ s in Ioi (0 : ℝ), s * Real.sin (s * ‖r‖) / (1 + b ^ 2 * s ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hfn : (fun s : ℝ ↦ g s * (Real.sin (s * ‖r‖) : ℂ) * (s : ℂ)) =
        fun s : ℝ ↦ ((s * Real.sin (s * ‖r‖) / (1 + b ^ 2 * s ^ 2) ^ 2 : ℝ) : ℂ) := by
      ext s
      dsimp only [g]
      push_cast
      ring
    rw [hfn, integral_complex_ofReal]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u * Real.sin ((‖r‖ / b) * u) / (1 + u ^ 2) ^ 2) (0 : ℝ) hb
  rw [mul_zero, smul_eq_mul] at hsub
  have heq_s :
      (∫ s in Ioi (0 : ℝ), (b * s) * Real.sin ((‖r‖ / b) * (b * s)) / (1 + (b * s) ^ 2) ^ 2) =
      b * ∫ s in Ioi (0 : ℝ), s * Real.sin (s * ‖r‖) / (1 + b ^ 2 * s ^ 2) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show (‖r‖ / b) * (b * s) = s * ‖r‖ by field_simp [hb.ne'],
      show (b * s) ^ 2 = b ^ 2 * s ^ 2 by ring]
    ring
  rw [heq_s] at hsub
  have hint_eq :
      ∫ s in Ioi (0 : ℝ), s * Real.sin (s * ‖r‖) / (1 + b ^ 2 * s ^ 2) ^ 2 =
        (b ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * Real.sin ((‖r‖ / b) * u) / (1 + u ^ 2) ^ 2 := by
    have hinv := congrArg (fun t ↦ b⁻¹ * t) hsub
    rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul, ← mul_assoc,
      show b⁻¹ * b⁻¹ = (b ^ 2)⁻¹ by ring] at hinv
    exact hinv
  rw [hreal_rad, hint_eq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hr_ne : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  field_simp [hb.ne', Real.pi_ne_zero, hr_ne]
  ring

private lemma integral_Ioi_sq_div_one_add_sq_sq :
    ∫ u in Ioi (0 : ℝ), u ^ 2 / (1 + u ^ 2) ^ 2 = Real.pi / 4 := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / (1 + u ^ 2) ^ 2
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    have h01 : IntegrableOn g (Ioc 0 1) volume := by
      have hcont : Continuous g := by fun_prop (disch := intro u; positivity)
      exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1i : IntegrableOn g (Ioi 1) volume := by
      have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      refine hrpow.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      dsimp only [g]
      rw [Real.norm_of_nonneg (by positivity)]
      have hden : u ^ 4 ≤ (1 + u ^ 2) ^ 2 := by
        have h1 : u ^ 2 ≤ 1 + u ^ 2 := le_add_of_nonneg_left zero_le_one
        have h2 : (u ^ 2) ^ 2 ≤ (1 + u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
      calc u ^ 2 / (1 + u ^ 2) ^ 2
          ≤ u ^ 2 / u ^ 4 := by gcongr
        _ = u ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hu0.ne']
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h01.union h1i
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, g u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), g u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
  have hibp : ∀ R : ℝ,
      ∫ u in (0 : ℝ)..R, g u = -R / (2 * (1 + R ^ 2)) + 2⁻¹ * Real.arctan R := by
    intro R
    let U : ℝ → ℝ := fun u ↦ u
    let U' : ℝ → ℝ := fun _ ↦ 1
    let V : ℝ → ℝ := fun u ↦ -(2 * (1 + u ^ 2))⁻¹
    let V' : ℝ → ℝ := fun u ↦ u / (1 + u ^ 2) ^ 2
    have hU : ∀ u ∈ Set.uIcc 0 R, HasDerivAt U (U' u) u := fun u _ ↦ hasDerivAt_id u
    have hV : ∀ u ∈ Set.uIcc 0 R, HasDerivAt V (V' u) u := by
      intro u _
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (4 * u) u := by
        simpa [mul_comm, mul_assoc] using
          (((hasDerivAt_pow 2 u).const_add 1).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hinv := (hden.inv (by positivity : 2 * (1 + u ^ 2) ≠ 0)).neg
      refine hinv.congr_deriv ?_
      dsimp only [V']
      field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]
      ring
    have hU'_int : IntervalIntegrable U' volume 0 R := intervalIntegrable_const
    have hV'_int : IntervalIntegrable V' volume 0 R :=
      (by fun_prop (disch := intro u; positivity) : Continuous V').intervalIntegrable 0 R
    have heq : (∫ u in (0 : ℝ)..R, g u) = ∫ u in (0 : ℝ)..R, U u * V' u := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [g, U, V']
      ring
    rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int]
    have hrem : (∫ u in (0 : ℝ)..R, U' u * V u) = -(2⁻¹ * Real.arctan R) := by
      have hfn : (fun u : ℝ ↦ U' u * V u) = fun u : ℝ ↦ -(2⁻¹ * (1 + u ^ 2)⁻¹) := by
        ext u; dsimp only [U', V]; field_simp
      rw [hfn, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    rw [hrem]
    dsimp only [U, V]
    ring
  have htend_rhs : Tendsto (fun R : ℝ ↦ -R / (2 * (1 + R ^ 2)) + 2⁻¹ * Real.arctan R) atTop
      (𝓝 (Real.pi / 4)) := by
    have hterm1 : Tendsto (fun R : ℝ ↦ -R / (2 * (1 + R ^ 2))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨ε⁻¹, fun R hR ↦ ?_⟩
      have hε' : 0 < ε⁻¹ := inv_pos.mpr hε
      have hR_pos : 0 < R := hε'.trans_le hR
      rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos hR_pos,
        abs_of_pos (by positivity : 0 < 2 * (1 + R ^ 2))]
      have hbd : R / (2 * (1 + R ^ 2)) ≤ (2 * R)⁻¹ := by
        have h1 : 2 * R ^ 2 ≤ 2 * (1 + R ^ 2) := by linarith
        calc R / (2 * (1 + R ^ 2))
            ≤ R / (2 * R ^ 2) := by gcongr
          _ = (2 * R)⁻¹ := by field_simp [hR_pos.ne']
      have hlt : (2 * R)⁻¹ < ε := by
        have h2 : ε⁻¹ < 2 * R := by linarith
        exact inv_lt_of_inv_lt₀ hε h2
      exact hbd.trans_lt hlt
    have hterm2 : Tendsto (fun R : ℝ ↦ 2⁻¹ * Real.arctan R) atTop (𝓝 (Real.pi / 4)) := by
      have harc : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
        Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
      simpa [show (2 : ℝ)⁻¹ * (Real.pi / 2) = Real.pi / 4 by ring] using harc.const_mul (2 : ℝ)⁻¹
    simpa using hterm1.add hterm2
  have htend_lhs : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, g u) atTop (𝓝 (Real.pi / 4)) :=
    htend_rhs.congr (fun R ↦ (hibp R).symm)
  exact tendsto_nhds_unique htend_int htend_lhs

/-- At `r = 0`, `((2π)⁻³) ∫ (1 + b² ‖κ‖²)⁻² dκ = (8π b³)⁻¹`. -/
theorem invFourier_sq_zero {b : ℝ} (hb : 0 < b) :
    ((2 * Real.pi)⁻¹ ^ 3 : ℂ) *
        ∫ κ : EuclideanSpace ℝ (Fin 3),
          Complex.exp (Complex.I * (⟪κ, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ)) /
            ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ) =
      (((8 * Real.pi * b ^ 3 : ℝ)⁻¹ : ℝ) : ℂ) := by
  have hint : Integrable (fun κ : EuclideanSpace ℝ (Fin 3) ↦ ((1 + b ^ 2 * ‖κ‖ ^ 2) ^ 2)⁻¹)
      volume := by
    have h0 := (integrable_cexp_div_one_add_sq_sq hb 0).re
    refine h0.congr (Eventually.of_forall fun κ ↦ ?_)
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.ofReal_re]
  have hre :
      (∫ κ : EuclideanSpace ℝ (Fin 3),
        Complex.exp (Complex.I * (⟪κ, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ)) /
          ((1 + b ^ 2 * ‖κ‖ ^ 2 : ℝ) ^ 2 : ℂ)) =
      ((∫ κ : EuclideanSpace ℝ (Fin 3), ((1 + b ^ 2 * ‖κ‖ ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    exact integral_complex_ofReal
  rw [hre, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  simp_rw [smul_eq_mul]
  have hcongr_sphere : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (3 - 1) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((1 + b ^ 2 * ‖s • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ 2)⁻¹
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (4 * Real.pi) * (s ^ 2 / (1 + b ^ 2 * s ^ 2) ^ 2) := by
    intro s (hs : 0 < s)
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((1 + b ^ 2 * ‖s • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ 2)⁻¹ =
          ((1 + b ^ 2 * s ^ 2) ^ 2)⁻¹ := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs.le, norm_eq_of_mem_sphere u, mul_one]
    simp_rw [hconst, integral_const, smul_eq_mul]
    have hvol :
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ) = 4 * Real.pi := by
      have h1 := TauCeti.toSphere_volume_apply_univ (E := EuclideanSpace ℝ (Fin 3))
      rw [measureReal_def, h1, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
      have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2) = √Real.pi / 2 := by
        rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        ring
      have hpow : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
        rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hG, hpow]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      ring
    rw [hvol]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_sphere, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2) ^ 2) (0 : ℝ) hb
  rw [mul_zero, smul_eq_mul, integral_Ioi_sq_div_one_add_sq_sq] at hsub
  have heq_s :
      (∫ s in Ioi (0 : ℝ), (b * s) ^ 2 / (1 + (b * s) ^ 2) ^ 2) =
      b ^ 2 * ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + b ^ 2 * s ^ 2) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show (b * s) ^ 2 = b ^ 2 * s ^ 2 by ring]
    ring
  rw [heq_s] at hsub
  have hint_s :
      ∫ s in Ioi (0 : ℝ), s ^ 2 / (1 + b ^ 2 * s ^ 2) ^ 2 =
        (b ^ 3)⁻¹ * (Real.pi / 4) := by
    have hinv := congrArg (fun t ↦ (b ^ 2)⁻¹ * t) hsub
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hb.ne'), one_mul] at hinv
    rw [hinv]
    field_simp [hb.ne']
  rw [hint_s, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  field_simp [hb.ne', Real.pi_ne_zero]
  ring

end SphericalCoordinates

end Papers.arxiv_2508_17958

end
