module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19284.CylinderAndPseudosphere

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Half-Torus Curvature-Line Surface

Explicit global non-degenerate curved `CurvatureLineSurface Set.univ` witness realizing the inner
hyperbolic region `(ρ - 4 / 3)^2 + z^2 = 1` of a torus in curvature-line coordinates on `ℝ²`:

- `r(x, y) = ((4 / 3 - sech(3x / 5)) cos y, (4 / 3 - sech(3x / 5)) sin y, -tanh(3x / 5))`,
- `A₁(x, y) = 3 / (5 cosh(3x / 5))`, `A₂(x, y) = 4 / 3 - sech(3x / 5)`,
- `p(x, y) = 0`, `q(x, y) = tanh(3x / 5)`,
- `κ₁(x, y) = 1`, `κ₂(x, y) = -3 / (4 cosh(3x / 5) - 3) < 0`.

## Main declarations

- `Papers.arxiv_2510_19284.innerHalfTorus_unitNormal`,
  `Papers.arxiv_2510_19284.innerHalfTorusSurface`,
  `Papers.arxiv_2510_19284.innerHalfTorusSurface_unitNormal`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Scaled hyperbolic helpers on `u = 3x / 5` -/

private lemma vec3_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₀ : a₁ = a₂) (h₁ : b₁ = b₂) (h₂ : c₁ = c₂) : vec3 a₁ b₁ c₁ = vec3 a₂ b₂ c₂ := by
  ext i; fin_cases i <;> simp [h₀, h₁, h₂]

private lemma four_cosh_sub_three_pos (t : ℝ) : 0 < 4 * Real.cosh t - 3 := by
  linarith [Real.one_le_cosh t]

private lemma four_cosh_sub_three_ne (t : ℝ) : 4 * Real.cosh t - 3 ≠ 0 :=
  (four_cosh_sub_three_pos t).ne'

private lemma kappa2_mul_A2_neg (t : ℝ) :
    -(-3 / (4 * Real.cosh t - 3)) * (4 / 3 - 1 / Real.cosh t) = 1 / Real.cosh t := by
  have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h4 : 4 * Real.cosh t - 3 ≠ 0 := four_cosh_sub_three_ne t
  field_simp [h4, hch]

private lemma hasDerivAt_scale (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 * t / 5) (3 / 5) x := by
  have h : HasDerivAt (fun t : ℝ ↦ 3 * t / 5) (3 * 1 / 5) x :=
    ((hasDerivAt_id x).const_mul (3 : ℝ)).div_const (5 : ℝ)
  simpa using h

private lemma contDiff_scale : ContDiff ℝ 2 (fun t : ℝ ↦ 3 * t / 5) :=
  (contDiff_const.mul contDiff_id).div_const 5

private lemma hasDerivAt_cosh_scaled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (3 * t / 5))
      ((3 / 5) * Real.sinh (3 * x / 5)) x := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cosh (3 * x / 5)).comp x (hasDerivAt_scale x)

private lemma hasDerivAt_sech_scaled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
      (-(3 * Real.sinh (3 * x / 5)) / (5 * Real.cosh (3 * x / 5) ^ 2)) x := by
  have hval : (-Real.sinh (3 * x / 5) / Real.cosh (3 * x / 5) ^ 2) * (3 / 5) =
      -(3 * Real.sinh (3 * x / 5)) / (5 * Real.cosh (3 * x / 5) ^ 2) := by ring
  rw [← hval]
  simpa only [Function.comp_def] using (hasDerivAt_sech (3 * x / 5)).comp x (hasDerivAt_scale x)

private lemma hasDerivAt_rho_scaled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
      (3 * Real.sinh (3 * x / 5) / (5 * Real.cosh (3 * x / 5) ^ 2)) x := by
  have hval : -(-(3 * Real.sinh (3 * x / 5)) / (5 * Real.cosh (3 * x / 5) ^ 2)) =
      3 * Real.sinh (3 * x / 5) / (5 * Real.cosh (3 * x / 5) ^ 2) := by ring
  rw [← hval]
  exact (hasDerivAt_sech_scaled x).const_sub (4 / 3 : ℝ)

private lemma hasDerivAt_tanh_scaled (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.tanh (3 * t / 5))
      (3 / (5 * Real.cosh (3 * x / 5) ^ 2)) x := by
  have hval : (1 / Real.cosh (3 * x / 5) ^ 2) * (3 / 5) =
      3 / (5 * Real.cosh (3 * x / 5) ^ 2) := by ring
  rw [← hval]
  simpa only [Function.comp_def] using
    (hasDerivAt_tanh_self (3 * x / 5)).comp x (hasDerivAt_scale x)

private lemma diff_cosh_scaled (pt : Plane2) :
    DifferentiableAt ℝ (fun z : Plane2 ↦ Real.cosh (3 * z 0 / 5)) pt :=
  diff_comp_coord0 (f := fun t : ℝ ↦ Real.cosh (3 * t / 5))
    (hasDerivAt_cosh_scaled (pt 0)).differentiableAt

private lemma diff_tanh_scaled (pt : Plane2) :
    DifferentiableAt ℝ (fun z : Plane2 ↦ Real.tanh (3 * z 0 / 5)) pt :=
  diff_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
    (hasDerivAt_tanh_scaled (pt 0)).differentiableAt

private lemma diff_rho_scaled (pt : Plane2) :
    DifferentiableAt ℝ (fun z : Plane2 ↦ 4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) pt :=
  diff_comp_coord0 (f := fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
    (hasDerivAt_rho_scaled (pt 0)).differentiableAt

/-! ### Inner half-torus coordinate tangents and unit normal -/

private lemma innerHalfTorus_rx (pt : Plane2) :
    partialX (fun z ↦ vec3
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
      (-Real.tanh (3 * z 0 / 5))) pt =
      vec3
        ((3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) * Real.cos (pt 1))
        ((3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) * Real.sin (pt 1))
        (-(3 / (5 * Real.cosh (3 * pt 0 / 5) ^ 2))) := by
  have hrho := diff_rho_scaled pt
  have hth := diff_tanh_scaled pt
  have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
  rw [partialX_vec3_of_diff (diff_mul_plane hrho hc1) (diff_mul_plane hrho hs1)
    (diff_neg_plane hth),
    partialX_mul hrho hc1, partialX_mul hrho hs1, partialX_neg,
    partialX_comp_coord0 (f := fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
      (hasDerivAt_rho_scaled (pt 0)),
    partialX_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
      (hasDerivAt_tanh_scaled (pt 0)),
    partialX_comp_coord1 Real.differentiable_cos.differentiableAt,
    partialX_comp_coord1 Real.differentiable_sin.differentiableAt]
  ext i; fin_cases i <;> simp

private lemma innerHalfTorus_ry (pt : Plane2) :
    partialY (fun z ↦ vec3
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
      (-Real.tanh (3 * z 0 / 5))) pt =
      vec3
        ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * (-Real.sin (pt 1)))
        ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.cos (pt 1))
        0 := by
  have hrho := diff_rho_scaled pt
  have hth := diff_tanh_scaled pt
  have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
  rw [partialY_vec3_of_diff (diff_mul_plane hrho hc1) (diff_mul_plane hrho hs1)
    (diff_neg_plane hth),
    partialY_mul hrho hc1, partialY_mul hrho hs1, partialY_neg,
    partialY_comp_coord0 (f := fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
      (hasDerivAt_rho_scaled (pt 0)).differentiableAt,
    partialY_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
      (hasDerivAt_tanh_scaled (pt 0)).differentiableAt,
    partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
    partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1))]
  ext i; fin_cases i <;> simp

/-- Outward unit normal field `(cos y / cosh(3x / 5), sin y / cosh(3x / 5), tanh(3x / 5))`
of the inner half-torus parametrization on `Plane2`. -/
theorem innerHalfTorus_unitNormal (pt : Plane2) :
    ParametricSurface.unitNormal (fun z ↦ vec3
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
      (-Real.tanh (3 * z 0 / 5))) pt =
      vec3
        (Real.cos (pt 1) / Real.cosh (3 * pt 0 / 5))
        (Real.sin (pt 1) / Real.cosh (3 * pt 0 / 5))
        (Real.tanh (3 * pt 0 / 5)) := by
  have hch_pos : 0 < Real.cosh (3 * pt 0 / 5) := Real.cosh_pos _
  have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := hch_pos.ne'
  have ha₁ : 0 < 3 / (5 * Real.cosh (3 * pt 0 / 5)) := by positivity
  have ha₂ : 0 < 4 / 3 - 1 / Real.cosh (3 * pt 0 / 5) := by
    have hle : 1 / Real.cosh (3 * pt 0 / 5) ≤ 1 := (div_le_one hch_pos).mpr (Real.one_le_cosh _)
    linarith
  have hpos : 0 < (3 / (5 * Real.cosh (3 * pt 0 / 5))) *
      (4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) := mul_pos ha₁ ha₂
  have hnc : ParametricSurface.normalCross (fun z ↦ vec3
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
      ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
      (-Real.tanh (3 * z 0 / 5))) pt =
      ((3 / (5 * Real.cosh (3 * pt 0 / 5))) * (4 / 3 - 1 / Real.cosh (3 * pt 0 / 5))) •
        vec3
          (Real.cos (pt 1) / Real.cosh (3 * pt 0 / 5))
          (Real.sin (pt 1) / Real.cosh (3 * pt 0 / 5))
          (Real.tanh (3 * pt 0 / 5)) := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, ← partialX_def,
      ParametricSurface.paramTangent_def, ← partialY_def, innerHalfTorus_rx, innerHalfTorus_ry,
      cross_vec3, smul_vec3]
    apply vec3_eq
    · field_simp [hch]; ring
    · field_simp [hch]; ring
    · rw [Real.tanh_eq_sinh_div_cosh]
      have hsc := Real.cos_sq_add_sin_sq (pt 1)
      field_simp [hch]
      linear_combination (4 * Real.cosh (3 * pt 0 / 5) - 3) * Real.sinh (3 * pt 0 / 5) * hsc
  have hunit_norm : ‖vec3
      (Real.cos (pt 1) / Real.cosh (3 * pt 0 / 5))
      (Real.sin (pt 1) / Real.cosh (3 * pt 0 / 5))
      (Real.tanh (3 * pt 0 / 5))‖ = 1 := by
    apply norm_vec3_eq_one
    have hsc1 := Real.sin_sq_add_cos_sq (pt 1)
    have hsc2 := tanh_sq_add_sech_sq (3 * pt 0 / 5)
    linear_combination (1 / Real.cosh (3 * pt 0 / 5)) ^ 2 * hsc1 + hsc2
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hpos.le,
    hunit_norm, mul_one, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Global `CurvatureLineSurface Set.univ` witness realizing the inner hyperbolic region
`(ρ - 4 / 3)^2 + z^2 = 1` of a torus in curvature-line coordinates. -/
def innerHalfTorusSurface : CurvatureLineSurface Set.univ where
  r pt := vec3
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.cos (pt 1))
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.sin (pt 1))
    (-Real.tanh (3 * pt 0 / 5))
  X pt := vec3
    (Real.tanh (3 * pt 0 / 5) * Real.cos (pt 1))
    (Real.tanh (3 * pt 0 / 5) * Real.sin (pt 1))
    (-1 / Real.cosh (3 * pt 0 / 5))
  Y pt := vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0
  A₁ pt := 3 / (5 * Real.cosh (3 * pt 0 / 5))
  A₂ pt := 4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)
  p _ := 0
  q pt := Real.tanh (3 * pt 0 / 5)
  κ₁ _ := 1
  κ₂ pt := -3 / (4 * Real.cosh (3 * pt 0 / 5) - 3)
  isOpen_U := isOpen_univ
  contDiff_r := (contDiff_vec3
    ((contDiff_const.sub (contDiff_const.div
      (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0))
      fun _ ↦ (Real.cosh_pos _).ne')).mul (Real.contDiff_cos.comp contDiff_coord1))
    ((contDiff_const.sub (contDiff_const.div
      (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0))
      fun _ ↦ (Real.cosh_pos _).ne')).mul (Real.contDiff_sin.comp contDiff_coord1))
    (contDiff_tanh.comp (contDiff_scale.comp contDiff_coord0)).neg).contDiffOn
  contDiff_X := (contDiff_vec3
    ((contDiff_tanh.comp (contDiff_scale.comp contDiff_coord0)).mul
      (Real.contDiff_cos.comp contDiff_coord1))
    ((contDiff_tanh.comp (contDiff_scale.comp contDiff_coord0)).mul
      (Real.contDiff_sin.comp contDiff_coord1))
    (contDiff_const.div (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0))
      fun _ ↦ (Real.cosh_pos _).ne')).contDiffOn
  contDiff_Y := (contDiff_vec3
    (Real.contDiff_sin.comp contDiff_coord1).neg
    (Real.contDiff_cos.comp contDiff_coord1)
    contDiff_const).contDiffOn
  contDiff_A₁ := (contDiff_const.div
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0)))
    fun _ ↦ mul_ne_zero (by norm_num) (Real.cosh_pos _).ne').contDiffOn
  contDiff_A₂ := (contDiff_const.sub (contDiff_const.div
    (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0))
    fun _ ↦ (Real.cosh_pos _).ne')).contDiffOn
  contDiff_p := contDiffOn_const
  contDiff_q := (contDiff_tanh.comp (contDiff_scale.comp contDiff_coord0)).contDiffOn
  contDiff_κ₁ := contDiffOn_const
  contDiff_κ₂ := (contDiff_const.div
    ((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_scale.comp contDiff_coord0))).sub
      contDiff_const)
    fun _ ↦ four_cosh_sub_three_ne _).contDiffOn
  A₁_pos pt _ := div_pos (by norm_num) (mul_pos (by norm_num) (Real.cosh_pos (3 * pt 0 / 5)))
  A₂_pos pt _ := by
    have hle : 1 / Real.cosh (3 * pt 0 / 5) ≤ 1 :=
      (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
    linarith
  inner_XX pt _ := by
    rw [inner_vec3]
    have hsc1 := Real.sin_sq_add_cos_sq (pt 1)
    have hsc2 := tanh_sq_add_sech_sq (3 * pt 0 / 5)
    linear_combination Real.tanh (3 * pt 0 / 5) ^ 2 * hsc1 + hsc2
  inner_YY pt _ := by rw [inner_vec3]; linarith [Real.sin_sq_add_cos_sq (pt 1)]
  inner_XY _ _ := by rw [inner_vec3]; ring
  rx_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    rw [innerHalfTorus_rx, smul_vec3]
    apply vec3_eq
    · rw [Real.tanh_eq_sinh_div_cosh]; ring
    · rw [Real.tanh_eq_sinh_div_cosh]; ring
    · field_simp [hch]
  ry_eq pt _ := by
    rw [innerHalfTorus_ry, smul_vec3]; apply vec3_eq <;> ring
  Xy_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hth := diff_tanh_scaled pt
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    have hch0 := diff_cosh_scaled pt
    rw [partialY_vec3_of_diff (diff_mul_plane hth hc1) (diff_mul_plane hth hs1)
      (diff_div_plane (differentiableAt_const (-1 : ℝ)) hch0 hch),
      partialY_mul hth hc1, partialY_mul hth hs1,
      partialY_div (differentiableAt_const (-1 : ℝ)) hch0 hch,
      partialY_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
        (hasDerivAt_tanh_scaled (pt 0)).differentiableAt,
      partialY_comp_coord0 (f := fun t : ℝ ↦ Real.cosh (3 * t / 5))
        (hasDerivAt_cosh_scaled (pt 0)).differentiableAt,
      partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
      partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1)), smul_vec3]
    apply vec3_eq
    · ring
    · ring
    · simp [partialY_def]
  Yx_eq pt _ := by
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    rw [partialX_vec3_of_diff (diff_neg_plane hs1) hc1 (differentiableAt_const _),
      partialX_comp_coord1 (f := fun t : ℝ ↦ -Real.sin t)
        Real.differentiable_sin.neg.differentiableAt,
      partialX_comp_coord1 Real.differentiable_cos.differentiableAt, smul_vec3]
    apply vec3_eq <;> simp [partialX_def]
  A₁y_eq pt _ := by
    have h0 : partialY (fun z : Plane2 ↦ 3 / (5 * Real.cosh (3 * z 0 / 5))) pt = 0 :=
      partialY_comp_coord0 (f := fun t : ℝ ↦ 3 / (5 * Real.cosh (3 * t / 5)))
        ((differentiableAt_const (3 : ℝ)).div
          ((differentiableAt_const (5 : ℝ)).mul (hasDerivAt_cosh_scaled (pt 0)).differentiableAt)
          (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne'))
    rw [h0, zero_mul]
  A₂x_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    rw [partialX_comp_coord0 (f := fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
      (hasDerivAt_rho_scaled (pt 0)), Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]
  Nx_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3
        ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
        ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
        (-Real.tanh (3 * z 0 / 5))) =
        fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (3 * z 0 / 5))
          (Real.sin (z 1) / Real.cosh (3 * z 0 / 5)) (Real.tanh (3 * z 0 / 5)) :=
      funext innerHalfTorus_unitNormal
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    have hch0 := diff_cosh_scaled pt
    have hth := diff_tanh_scaled pt
    rw [hev, partialX_vec3_of_diff (diff_div_plane hc1 hch0 hch) (diff_div_plane hs1 hch0 hch) hth,
      partialX_div hc1 hch0 hch, partialX_div hs1 hch0 hch,
      partialX_comp_coord1 Real.differentiable_cos.differentiableAt,
      partialX_comp_coord1 Real.differentiable_sin.differentiableAt,
      partialX_comp_coord0 (f := fun t : ℝ ↦ Real.cosh (3 * t / 5))
        (hasDerivAt_cosh_scaled (pt 0)),
      partialX_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
        (hasDerivAt_tanh_scaled (pt 0)), smul_vec3]
    apply vec3_eq
    · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; ring
    · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; ring
    · field_simp [hch]
  Ny_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3
        ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.cos (z 1))
        ((4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.sin (z 1))
        (-Real.tanh (3 * z 0 / 5))) =
        fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (3 * z 0 / 5))
          (Real.sin (z 1) / Real.cosh (3 * z 0 / 5)) (Real.tanh (3 * z 0 / 5)) :=
      funext innerHalfTorus_unitNormal
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    rw [hev, partialY_vec3_of_diff (diff_div_plane hc1 (diff_cosh_scaled pt) hch)
      (diff_div_plane hs1 (diff_cosh_scaled pt) hch) (diff_tanh_scaled pt),
      partialY_div hc1 (diff_cosh_scaled pt) hch, partialY_div hs1 (diff_cosh_scaled pt) hch,
      partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
      partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1)),
      partialY_comp_coord0 (f := fun t : ℝ ↦ Real.cosh (3 * t / 5))
        (hasDerivAt_cosh_scaled (pt 0)).differentiableAt,
      partialY_comp_coord0 (f := fun t : ℝ ↦ Real.tanh (3 * t / 5))
        (hasDerivAt_tanh_scaled (pt 0)).differentiableAt, smul_vec3]
    rw [kappa2_mul_A2_neg]
    apply vec3_eq
    · field_simp [hch]; ring
    · field_simp [hch]; ring
    · simp
  H₀y_eq pt _ := by
    have h0 : partialY (fun z : Plane2 ↦ -(1 : ℝ) * (3 / (5 * Real.cosh (3 * z 0 / 5)))) pt = 0 :=
      partialY_comp_coord0 (f := fun t : ℝ ↦ -(1 : ℝ) * (3 / (5 * Real.cosh (3 * t / 5))))
        ((differentiableAt_const (-1 : ℝ)).mul ((differentiableAt_const (3 : ℝ)).div
          ((differentiableAt_const (5 : ℝ)).mul (hasDerivAt_cosh_scaled (pt 0)).differentiableAt)
          (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne')))
    rw [h0, zero_mul]
  K₀x_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have heq : (fun z : Plane2 ↦
        -(-3 / (4 * Real.cosh (3 * z 0 / 5) - 3)) * (4 / 3 - 1 / Real.cosh (3 * z 0 / 5))) =
        fun z ↦ 1 / Real.cosh (3 * z 0 / 5) := funext fun z ↦ kappa2_mul_A2_neg _
    rw [heq, partialX_comp_coord0 (f := fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
      (hasDerivAt_sech_scaled (pt 0)), Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]

theorem innerHalfTorusSurface_r_def : innerHalfTorusSurface.r = fun pt ↦ vec3
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.cos (pt 1))
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.sin (pt 1))
    (-Real.tanh (3 * pt 0 / 5)) := by rfl
theorem innerHalfTorusSurface_X_def : innerHalfTorusSurface.X = fun pt ↦ vec3
    (Real.tanh (3 * pt 0 / 5) * Real.cos (pt 1))
    (Real.tanh (3 * pt 0 / 5) * Real.sin (pt 1)) (-1 / Real.cosh (3 * pt 0 / 5)) := by rfl
theorem innerHalfTorusSurface_Y_def :
    innerHalfTorusSurface.Y = fun pt ↦ vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0 := by rfl
theorem innerHalfTorusSurface_A₁_def :
    innerHalfTorusSurface.A₁ = fun pt ↦ 3 / (5 * Real.cosh (3 * pt 0 / 5)) := by rfl
theorem innerHalfTorusSurface_A₂_def :
    innerHalfTorusSurface.A₂ = fun pt ↦ 4 / 3 - 1 / Real.cosh (3 * pt 0 / 5) := by rfl
theorem innerHalfTorusSurface_p_def : innerHalfTorusSurface.p = fun _ ↦ 0 := by rfl
theorem innerHalfTorusSurface_q_def :
    innerHalfTorusSurface.q = fun pt ↦ Real.tanh (3 * pt 0 / 5) := by rfl
theorem innerHalfTorusSurface_κ₁_def : innerHalfTorusSurface.κ₁ = fun _ ↦ 1 := by rfl
theorem innerHalfTorusSurface_κ₂_def :
    innerHalfTorusSurface.κ₂ = fun pt ↦ -3 / (4 * Real.cosh (3 * pt 0 / 5) - 3) := by rfl

@[simp] theorem innerHalfTorusSurface_r (pt : Plane2) : innerHalfTorusSurface.r pt = vec3
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.cos (pt 1))
    ((4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.sin (pt 1))
    (-Real.tanh (3 * pt 0 / 5)) := by rfl
@[simp] theorem innerHalfTorusSurface_X (pt : Plane2) : innerHalfTorusSurface.X pt = vec3
    (Real.tanh (3 * pt 0 / 5) * Real.cos (pt 1))
    (Real.tanh (3 * pt 0 / 5) * Real.sin (pt 1)) (-1 / Real.cosh (3 * pt 0 / 5)) := by rfl
@[simp] theorem innerHalfTorusSurface_Y (pt : Plane2) :
    innerHalfTorusSurface.Y pt = vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0 := by rfl
@[simp] theorem innerHalfTorusSurface_A₁ (pt : Plane2) :
    innerHalfTorusSurface.A₁ pt = 3 / (5 * Real.cosh (3 * pt 0 / 5)) := by rfl
@[simp] theorem innerHalfTorusSurface_A₂ (pt : Plane2) :
    innerHalfTorusSurface.A₂ pt = 4 / 3 - 1 / Real.cosh (3 * pt 0 / 5) := by rfl
@[simp] theorem innerHalfTorusSurface_p (pt : Plane2) : innerHalfTorusSurface.p pt = 0 := by rfl
@[simp] theorem innerHalfTorusSurface_q (pt : Plane2) :
    innerHalfTorusSurface.q pt = Real.tanh (3 * pt 0 / 5) := by rfl
@[simp] theorem innerHalfTorusSurface_κ₁ (pt : Plane2) : innerHalfTorusSurface.κ₁ pt = 1 := by rfl
@[simp] theorem innerHalfTorusSurface_κ₂ (pt : Plane2) :
    innerHalfTorusSurface.κ₂ pt = -3 / (4 * Real.cosh (3 * pt 0 / 5) - 3) := by rfl

theorem innerHalfTorusSurface_unitNormal (pt : Plane2) :
    ParametricSurface.unitNormal innerHalfTorusSurface.r pt = vec3
      (Real.cos (pt 1) / Real.cosh (3 * pt 0 / 5))
      (Real.sin (pt 1) / Real.cosh (3 * pt 0 / 5))
      (Real.tanh (3 * pt 0 / 5)) := by
  rw [innerHalfTorusSurface_r_def]; exact innerHalfTorus_unitNormal pt

end Papers.arxiv_2510_19284

end
