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

public import Papers.arxiv_2510_19284.InnerHalfTorus
public import Papers.arxiv_2510_19284.BacklundTransform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curved Membrane O Surface and 1st-Kind Bäcklund Witnesses

Explicit non-degenerate curved witnesses in `ℝ³` establishing joint satisfiability of all
structures and 1st-kind theorems of Yoshiki Jikumaru, *On the governing equations of membrane
O surfaces* (`arXiv:2510.19284v1`):

1. **`circularCylinderMembraneOSurface`**: unit circular cylinder `r(x, y) = (cos x, sin x, y)`
   on `Set.univ` with `q_n = 1`, `T₁ = 1`, `T₂ = 0`.
2. **`pseudosphereMembraneOSurface`**: Beltrami pseudosphere on `{pt : Plane2 | 0 < pt 0}` for
   any `q_n : ℝ` with `T₁ = (q_n / 2) sinh x`, `T₂ = -(q_n / 2) / sinh x`.
3. **`innerHalfTorusMembraneOSurfaceFirstKind`**: global `MembraneOSurfaceFirstKind Set.univ q_n`
   witness (`q_n ≠ 0`) on the inner half-torus `(ρ - 4 / 3)^2 + z^2 = 1` with `α = -log 2`,
   `e^ξ = 4 / (5 cosh(3x / 5))`, `h = 5 / 3 - 4 / (5 cosh(3x / 5))`.
4. **`innerHalfTorus_thm_main2_1st_witness`**: global `Set.univ` joint witness satisfying every
   hypothesis and conclusion of `thm_main2_1st` (`q_n = 2`, `m = 1`).

## Main declarations

- `Papers.arxiv_2510_19284.circularCylinderMembraneOSurface`,
  `Papers.arxiv_2510_19284.pseudosphereMembraneOSurface`,
  `Papers.arxiv_2510_19284.innerHalfTorusMembraneOSurfaceFirstKind`,
  `Papers.arxiv_2510_19284.innerHalfTorus_thm_main2_1st_witness`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Circular cylinder and Beltrami pseudosphere `MembraneOSurface` witnesses -/

/-- Explicit global `MembraneOSurface Set.univ 1` witness on the unit circular cylinder
`r(x, y) = (cos x, sin x, y)` with hoop stress `T₁ = 1` and axial stress `T₂ = 0`. -/
def circularCylinderMembraneOSurface : MembraneOSurface Set.univ 1 where
  toCurvatureLineSurface := circularCylinderSurface
  T₁ _ := 1
  T₂ _ := 0
  differentiable_T₁ _ _ := differentiableAt_const _
  differentiable_T₂ _ _ := differentiableAt_const _
  equilibrium := by
    rw [MembraneEquilibrium_def, InPlaneEquilibrium_def, OutOfPlaneEquilibrium_def]
    refine ⟨fun pt _ ↦ by
      rw [circularCylinderSurface_A₁_def, circularCylinderSurface_A₂_def]
      simp [partialX_def, partialY_def],
    fun pt _ ↦ by
      simp only [circularCylinderSurface_κ₁, circularCylinderSurface_κ₂]
      ring⟩

@[simp] theorem circularCylinderMembraneOSurface_toCurvatureLineSurface :
    circularCylinderMembraneOSurface.toCurvatureLineSurface = circularCylinderSurface := by rfl

@[simp] theorem circularCylinderMembraneOSurface_T₁ (pt : Plane2) :
    circularCylinderMembraneOSurface.T₁ pt = 1 := by rfl

@[simp] theorem circularCylinderMembraneOSurface_T₂ (pt : Plane2) :
    circularCylinderMembraneOSurface.T₂ pt = 0 := by rfl

/-- Explicit `MembraneOSurface {pt : Plane2 | 0 < pt 0} q_n` witness on Beltrami's pseudosphere
with `T₁(x, y) = (q_n / 2) sinh x` and `T₂(x, y) = -(q_n / 2) / sinh x`. -/
def pseudosphereMembraneOSurface (q_n : ℝ) :
    MembraneOSurface {pt : Plane2 | 0 < pt 0} q_n where
  toCurvatureLineSurface := pseudosphereSurface
  T₁ pt := (q_n / 2) * Real.sinh (pt 0)
  T₂ pt := -(q_n / 2) / Real.sinh (pt 0)
  differentiable_T₁ pt _ :=
    (diff_comp_coord0 Real.differentiable_sinh.differentiableAt).const_mul _
  differentiable_T₂ pt hpt :=
    diff_div_plane (differentiableAt_const _)
      (diff_comp_coord0 Real.differentiable_sinh.differentiableAt)
      ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
  equilibrium := by
    rw [MembraneEquilibrium_def, InPlaneEquilibrium_def, OutOfPlaneEquilibrium_def]
    refine ⟨fun pt hpt ↦ by
      have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
      have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
      have hch2 := Real.cosh_sq_sub_sinh_sq (pt 0)
      have hTx : partialX (fun z : Plane2 ↦ (q_n / 2) * Real.sinh (z 0)) pt =
          (q_n / 2) * Real.cosh (pt 0) :=
        partialX_comp_coord0 (f := fun t : ℝ ↦ (q_n / 2) * Real.sinh t)
          ((Real.hasDerivAt_sinh (pt 0)).const_mul _)
      have hTy : partialY (fun z : Plane2 ↦ -(q_n / 2) / Real.sinh (z 0)) pt = 0 :=
        partialY_comp_coord0 (f := fun t : ℝ ↦ -(q_n / 2) / Real.sinh t)
          ((differentiableAt_const _).fun_div Real.differentiable_sinh.differentiableAt hsh)
      have hAx : partialX pseudosphereSurface.A₂ pt =
          -Real.sinh (pt 0) / Real.cosh (pt 0) ^ 2 := by
        rw [pseudosphereSurface_A₂_def]
        exact partialX_comp_coord0 (hasDerivAt_sech (pt 0))
      have hAy : partialY pseudosphereSurface.A₁ pt = 0 := by
        rw [pseudosphereSurface_A₁_def]
        exact partialY_comp_coord0 (hasDerivAt_tanh_self (pt 0)).differentiableAt
      refine ⟨?_, ?_⟩
      · rw [hTx, hAx, pseudosphereSurface_A₂]
        field_simp [hsh, hch]
        linear_combination q_n * hch2
      · rw [hTy, hAy, zero_div, zero_mul, add_zero],
    fun pt hpt ↦ by
      have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
      simp only [pseudosphereSurface_κ₁, pseudosphereSurface_κ₂]
      field_simp [hsh]; ring⟩

@[simp] theorem pseudosphereMembraneOSurface_toCurvatureLineSurface (q_n : ℝ) :
    (pseudosphereMembraneOSurface q_n).toCurvatureLineSurface = pseudosphereSurface := by rfl

@[simp] theorem pseudosphereMembraneOSurface_T₁ (q_n : ℝ) (pt : Plane2) :
    (pseudosphereMembraneOSurface q_n).T₁ pt = (q_n / 2) * Real.sinh (pt 0) := by rfl

@[simp] theorem pseudosphereMembraneOSurface_T₂ (q_n : ℝ) (pt : Plane2) :
    (pseudosphereMembraneOSurface q_n).T₂ pt = -(q_n / 2) / Real.sinh (pt 0) := by rfl

/-! ### Global inner half-torus `MembraneOSurfaceFirstKind` and `thm_main2_1st` witness -/

private lemma four_cosh_sub_three_ne_w (t : ℝ) : 4 * Real.cosh t - 3 ≠ 0 := by
  linarith [Real.one_le_cosh t]

private lemma contDiff_scaled35 : ContDiff ℝ 2 (fun pt : Plane2 ↦ 3 * pt 0 / 5) :=
  ((contDiff_const.mul contDiff_coord0).div_const 5)

private lemma hasDerivAt_scaled35 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 3 * t / 5) (3 / 5) x := by
  simpa using ((hasDerivAt_id x).const_mul (3 : ℝ)).div_const (5 : ℝ)

private lemma hasDerivAt_cosh35 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (3 * t / 5)) (3 / 5 * Real.sinh (3 * x / 5)) x := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_cosh (3 * x / 5)).comp x (hasDerivAt_scaled35 x)

private lemma hasDerivAt_sinh35 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (3 * t / 5)) (3 / 5 * Real.cosh (3 * x / 5)) x := by
  rw [mul_comm]
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_sinh (3 * x / 5)).comp x (hasDerivAt_scaled35 x)

private lemma hasDerivAt_tanh35 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.tanh (3 * t / 5)) (3 / (5 * Real.cosh (3 * x / 5) ^ 2)) x := by
  have hval : 1 / Real.cosh (3 * x / 5) ^ 2 * (3 / 5) = 3 / (5 * Real.cosh (3 * x / 5) ^ 2) := by
    ring
  rw [← hval]
  simpa only [Function.comp_def] using
    (hasDerivAt_tanh_self (3 * x / 5)).comp x (hasDerivAt_scaled35 x)

private lemma hasDerivAt_sech35 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
      (-(3 * Real.sinh (3 * x / 5)) / (5 * Real.cosh (3 * x / 5) ^ 2)) x := by
  have hval : (-Real.sinh (3 * x / 5) / Real.cosh (3 * x / 5) ^ 2) * (3 / 5) =
      -(3 * Real.sinh (3 * x / 5)) / (5 * Real.cosh (3 * x / 5) ^ 2) := by ring
  rw [← hval]
  simpa only [Function.comp_def] using (hasDerivAt_sech (3 * x / 5)).comp x (hasDerivAt_scaled35 x)

private lemma sinh_neg_log_two : Real.sinh (-Real.log 2) = -(3 / 4 : ℝ) := by
  rw [Real.sinh_neg, Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma cosh_neg_log_two : Real.cosh (-Real.log 2) = (5 / 4 : ℝ) := by
  rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma exp_torus_xi (u : ℝ) :
    Real.exp (Real.log (4 / (5 * Real.cosh u))) = 4 / (5 * Real.cosh u) :=
  Real.exp_log (div_pos (by norm_num) (mul_pos (by norm_num) (Real.cosh_pos u)))

/-- Explicit global `MembraneOSurfaceFirstKind Set.univ q_n` witness on the inner half-torus
`(ρ - 4 / 3)^2 + z^2 = 1` for any nonzero normal load `q_n ≠ 0`, with `α = -log 2`,
`e^ξ = 4 / (5 cosh(3x / 5))`, and `h = 5 / 3 - 4 / (5 cosh(3x / 5))`. -/
def innerHalfTorusMembraneOSurfaceFirstKind (q_n : ℝ) (hqn : q_n ≠ 0) :
    MembraneOSurfaceFirstKind Set.univ q_n where
  toCurvatureLineSurface := innerHalfTorusSurface
  T₁ pt := q_n * (25 * Real.cosh (3 * pt 0 / 5) ^ 2 - 24 * Real.cosh (3 * pt 0 / 5) + 9) /
    (6 * (4 * Real.cosh (3 * pt 0 / 5) - 3))
  T₂ pt := q_n * (25 * Real.cosh (3 * pt 0 / 5) ^ 2 - 9) / 18
  differentiable_T₁ pt _ := by
    have hc := (hasDerivAt_cosh35 (pt 0)).differentiableAt
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦
        q_n * (25 * Real.cosh (3 * t / 5) ^ 2 - 24 * Real.cosh (3 * t / 5) + 9) /
          (6 * (4 * Real.cosh (3 * t / 5) - 3))) (pt 0) :=
      ((((((hc.pow 2).const_mul 25).sub (hc.const_mul 24)).add (differentiableAt_const _)).const_mul
        q_n).div (((hc.const_mul 4).sub (differentiableAt_const _)).const_mul 6)
        (mul_ne_zero (by norm_num) (four_cosh_sub_three_ne_w _)))
    exact diff_comp_coord0 hd
  differentiable_T₂ pt _ := by
    have hc := (hasDerivAt_cosh35 (pt 0)).differentiableAt
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦
        q_n * (25 * Real.cosh (3 * t / 5) ^ 2 - 9) / 18) (pt 0) :=
      (((((hc.pow 2).const_mul 25).sub (differentiableAt_const _)).const_mul q_n).div_const 18)
    exact diff_comp_coord0 hd
  equilibrium := by
    rw [MembraneEquilibrium_def, InPlaneEquilibrium_def, OutOfPlaneEquilibrium_def]
    refine ⟨fun pt _ ↦ by
      have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
      have h4 : 4 * Real.cosh (3 * pt 0 / 5) - 3 ≠ 0 := four_cosh_sub_three_ne_w _
      have hc := hasDerivAt_cosh35 (pt 0)
      have hd1 : HasDerivAt (fun t : ℝ ↦
          q_n * (25 * Real.cosh (3 * t / 5) ^ 2 - 24 * Real.cosh (3 * t / 5) + 9) /
            (6 * (4 * Real.cosh (3 * t / 5) - 3)))
          (q_n * (Real.sinh (3 * pt 0 / 5) *
            (50 * Real.cosh (3 * pt 0 / 5) ^ 2 - 75 * Real.cosh (3 * pt 0 / 5) + 18)) /
            (5 * (4 * Real.cosh (3 * pt 0 / 5) - 3) ^ 2)) (pt 0) := by
        have hnum := ((((hc.pow 2).const_mul 25).sub (hc.const_mul 24)).add
          (hasDerivAt_const (pt 0) 9)).const_mul q_n
        have hden := ((hc.const_mul 4).sub (hasDerivAt_const (pt 0) 3)).const_mul 6
        have hquot := hnum.fun_div hden (mul_ne_zero (by norm_num) h4)
        convert hquot using 1
        simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
        generalize Real.cosh (3 * pt 0 / 5) = ch, Real.sinh (3 * pt 0 / 5) = sh at h4 ⊢
        obtain ⟨c4, hc4⟩ : ∃ x, 4 * ch - 3 = x := ⟨_, rfl⟩
        have hc4_ne : c4 ≠ 0 := hc4 ▸ h4
        rw [hc4]; field_simp [hc4_ne]; rw [← hc4]; ring
      have hT1x : partialX (fun z : Plane2 ↦
          q_n * (25 * Real.cosh (3 * z 0 / 5) ^ 2 - 24 * Real.cosh (3 * z 0 / 5) + 9) /
            (6 * (4 * Real.cosh (3 * z 0 / 5) - 3))) pt =
          q_n * (Real.sinh (3 * pt 0 / 5) *
            (50 * Real.cosh (3 * pt 0 / 5) ^ 2 - 75 * Real.cosh (3 * pt 0 / 5) + 18)) /
            (5 * (4 * Real.cosh (3 * pt 0 / 5) - 3) ^ 2) :=
        partialX_comp_coord0 hd1
      have hA2x : partialX innerHalfTorusSurface.A₂ pt =
          3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2) := by
        rw [innerHalfTorusSurface_A₂_def]
        have hd_rho : HasDerivAt (fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
            (3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) (pt 0) := by
          have := (hasDerivAt_sech35 (pt 0)).const_sub (4 / 3 : ℝ)
          convert this using 1; ring
        exact partialX_comp_coord0 hd_rho
      have hT2y : partialY (fun z : Plane2 ↦
          q_n * (25 * Real.cosh (3 * z 0 / 5) ^ 2 - 9) / 18) pt = 0 :=
        partialY_comp_coord0 (f := fun t : ℝ ↦ q_n * (25 * Real.cosh (3 * t / 5) ^ 2 - 9) / 18)
          ((((hc.differentiableAt.pow 2).const_mul 25).sub (differentiableAt_const _)).const_mul
            q_n |>.div_const 18)
      have hA1y : partialY innerHalfTorusSurface.A₁ pt = 0 := by
        rw [innerHalfTorusSurface_A₁_def]
        exact partialY_comp_coord0 (f := fun t : ℝ ↦ 3 / (5 * Real.cosh (3 * t / 5)))
          ((differentiableAt_const _).fun_div (hc.differentiableAt.const_mul 5)
            (mul_ne_zero (by norm_num) hch))
      refine ⟨?_, ?_⟩
      · rw [hT1x, hA2x, innerHalfTorusSurface_A₂]
        generalize Real.cosh (3 * pt 0 / 5) = ch, Real.sinh (3 * pt 0 / 5) = sh at hch h4 ⊢
        obtain ⟨c4, hc4⟩ : ∃ x, 4 * ch - 3 = x := ⟨_, rfl⟩
        have hc4_ne : c4 ≠ 0 := hc4 ▸ h4
        have hA2_c4 : (4 / 3 - 1 / ch : ℝ) = c4 / (3 * ch) := by
          rw [← hc4]; field_simp [hch]
        rw [hc4, hA2_c4]; field_simp [hch, hc4_ne]; rw [← hc4]; ring
      · rw [hT2y, hA1y, zero_div, zero_mul, add_zero],
    fun pt _ ↦ by
      have h4 : 4 * Real.cosh (3 * pt 0 / 5) - 3 ≠ 0 := four_cosh_sub_three_ne_w _
      simp only [innerHalfTorusSurface_κ₁, innerHalfTorusSurface_κ₂]
      generalize Real.cosh (3 * pt 0 / 5) = ch at h4 ⊢
      obtain ⟨c4, hc4⟩ : ∃ x, 4 * ch - 3 = x := ⟨_, rfl⟩
      have hc4_ne : c4 ≠ 0 := hc4 ▸ h4
      rw [hc4]; field_simp [hc4_ne]; rw [← hc4]; ring⟩
  q_n_ne_zero := hqn
  h pt := 5 / 3 - 4 / (5 * Real.cosh (3 * pt 0 / 5))
  α _ := -Real.log 2
  ξ pt := Real.log (4 / (5 * Real.cosh (3 * pt 0 / 5)))
  contDiff_h := (contDiff_const.sub (contDiff_const.div
    (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_scaled35))
    fun _ ↦ mul_ne_zero (by norm_num) (Real.cosh_pos _).ne')).contDiffOn
  contDiff_α := contDiffOn_const
  contDiff_ξ := ((contDiff_const.div
    (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_scaled35))
    fun _ ↦ mul_ne_zero (by norm_num) (Real.cosh_pos _).ne').log
    fun _ ↦ div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne')).contDiffOn
  sinh_α_ne_zero _ _ := by rw [sinh_neg_log_two]; norm_num
  H₀_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [innerHalfTorusSurface_κ₁, innerHalfTorusSurface_A₁, exp_torus_xi, sinh_neg_log_two]
    field_simp [hch]
  K₀_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have h4 : 4 * Real.cosh (3 * pt 0 / 5) - 3 ≠ 0 := four_cosh_sub_three_ne_w _
    simp only [innerHalfTorusSurface_κ₂, innerHalfTorusSurface_A₂, exp_torus_xi, cosh_neg_log_two]
    field_simp [hch, h4]
  A₁_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [innerHalfTorusSurface_A₁, sinh_neg_log_two, cosh_neg_log_two]
    field_simp [hch]; ring
  A₂_eq pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [innerHalfTorusSurface_A₂, sinh_neg_log_two, cosh_neg_log_two]
    field_simp [hch]; ring
  firstIntegralX_norm pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    rw [innerHalfTorusSurface_κ₁, innerHalfTorusSurface_A₁]
    dsimp only
    generalize Real.cosh (3 * pt 0 / 5) = ch at hch ⊢
    field_simp [hch]; ring
  firstIntegralY_norm pt _ := by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have h4 : 4 * Real.cosh (3 * pt 0 / 5) - 3 ≠ 0 := four_cosh_sub_three_ne_w _
    rw [innerHalfTorusSurface_κ₂, innerHalfTorusSurface_A₂]
    dsimp only
    generalize Real.cosh (3 * pt 0 / 5) = ch at hch h4 ⊢
    obtain ⟨c4, hc4⟩ : ∃ x, 4 * ch - 3 = x := ⟨_, rfl⟩
    have hc4_ne : c4 ≠ 0 := hc4 ▸ h4
    rw [hc4]; field_simp [hch, hc4_ne]; rw [← hc4]; ring

/-- Joint global `Set.univ` witness satisfying every hypothesis and conclusion of `thm_main2_1st`
for `innerHalfTorusMembraneOSurfaceFirstKind 2` (`q_n = 2`, `m = 1`, `t = 3 / 5`,
`ν = cosh(3x / 5) e^y`, `α' = -log 2`). -/
theorem innerHalfTorus_thm_main2_1st_witness :
    let M := innerHalfTorusMembraneOSurfaceFirstKind 2 (by norm_num)
    let lam : Plane2 → ℝ := fun pt ↦ Real.tanh (3 * pt 0 / 5) * Real.exp (pt 1)
    let mu : Plane2 → ℝ := fun pt ↦ Real.exp (pt 1)
    let om : Plane2 → ℝ := fun pt ↦ Real.exp (pt 1) / Real.cosh (3 * pt 0 / 5)
    let phi : Plane2 → ℝ := fun pt ↦ (4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.exp (pt 1)
    let chi : Plane2 → ℝ := fun pt ↦
      (25 / 9 * Real.cosh (3 * pt 0 / 5) - 8 / 3 + 1 / Real.cosh (3 * pt 0 / 5)) *
        Real.exp (pt 1)
    let nu : Plane2 → ℝ := fun z ↦ backlundNu 2 (om z) (phi z) (chi z)
    let ξ' : Plane2 → ℝ := fun z ↦ backlundFirstKindXi 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
    let α' : Plane2 → ℝ := fun z ↦ backlundFirstKindAlpha (M.h z) (M.α z) (M.ξ z) (om z) (phi z)
    let h' : Plane2 → ℝ := fun z ↦ backlundFirstKindH 2 (M.h z) (M.ξ z) (om z) (phi z) (chi z)
    (∀ pt ∈ (Set.univ : Set Plane2),
      om pt ≠ 0 ∧
      nu pt ≠ 0 ∧
      0 < (2 / 2 : ℝ) * (om pt / nu pt) * Real.exp (-M.ξ pt) *
        (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) ∧
      0 < Real.exp (-M.α pt) *
        ((1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt)) /
          (1 + backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt))) ∧
      Real.sinh (α' pt) ≠ 0 ∧
      scalarLaxPairInvariant 2 1 (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0) ∧
    GoverningFirstKind Set.univ M.h M.α M.ξ ∧
    ScalarLaxPair Set.univ 2 1
      (fun z ↦ partialY M.α z + partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z)))
      (fun z ↦ partialX M.α z + partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z)))
      (fun z ↦ Real.cosh (M.α z) + M.h z * Real.sinh (M.α z))
      (fun z ↦ Real.sinh (M.α z) + M.h z * Real.cosh (M.α z))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 + M.h z ^ 2) * Real.sinh (M.α z) + 2 * M.h z * Real.cosh (M.α z)))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 + M.h z ^ 2) * Real.cosh (M.α z) + 2 * M.h z * Real.sinh (M.α z)))
      (fun z ↦ Real.exp (M.ξ z) * Real.sinh (M.α z))
      (fun z ↦ Real.exp (M.ξ z) * Real.cosh (M.α z))
      lam mu om phi chi ∧
    GoverningFirstKind Set.univ h' α' ξ' := by
  dsimp only
  let M := innerHalfTorusMembraneOSurfaceFirstKind 2 (by norm_num)
  let lam : Plane2 → ℝ := fun pt ↦ Real.tanh (3 * pt 0 / 5) * Real.exp (pt 1)
  let mu : Plane2 → ℝ := fun pt ↦ Real.exp (pt 1)
  let om : Plane2 → ℝ := fun pt ↦ Real.exp (pt 1) / Real.cosh (3 * pt 0 / 5)
  let phi : Plane2 → ℝ := fun pt ↦ (4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.exp (pt 1)
  let chi : Plane2 → ℝ := fun pt ↦
    (25 / 9 * Real.cosh (3 * pt 0 / 5) - 8 / 3 + 1 / Real.cosh (3 * pt 0 / 5)) * Real.exp (pt 1)
  have hom_ne : ∀ pt ∈ (Set.univ : Set Plane2), om pt ≠ 0 := fun pt _ ↦
    div_ne_zero (Real.exp_ne_zero _) (Real.cosh_pos _).ne'
  have hnu_eq : ∀ pt : Plane2, backlundNu 2 (om pt) (phi pt) (chi pt) =
      Real.cosh (3 * pt 0 / 5) * Real.exp (pt 1) := fun pt ↦ by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hexp : Real.exp (pt 1) ≠ 0 := Real.exp_ne_zero _
    rw [backlundNu_def]; dsimp only [om, phi, chi]; field_simp [hch, hexp]; ring
  have hnu_ne : ∀ pt ∈ (Set.univ : Set Plane2), backlundNu 2 (om pt) (phi pt) (chi pt) ≠ 0 :=
    fun pt _ ↦ by rw [hnu_eq]; exact mul_ne_zero (Real.cosh_pos _).ne' (Real.exp_ne_zero _)
  have ht_eq : ∀ pt : Plane2, backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) = 3 / 5 :=
    fun pt ↦ by
      have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
      have hexp : Real.exp (pt 1) ≠ 0 := Real.exp_ne_zero _
      rw [backlundFirstKindT_def]
      dsimp only [M, innerHalfTorusMembraneOSurfaceFirstKind, om, phi]
      rw [exp_torus_xi]; field_simp [hch, hexp]; ring
  have ht_pos : ∀ pt ∈ (Set.univ : Set Plane2),
      0 < (2 / 2 : ℝ) * (om pt / backlundNu 2 (om pt) (phi pt) (chi pt)) * Real.exp (-M.ξ pt) *
        (1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt) ^ 2) := fun pt _ ↦ by
    rw [hnu_eq, ht_eq]
    dsimp only [M, innerHalfTorusMembraneOSurfaceFirstKind, om]
    rw [Real.exp_neg, exp_torus_xi]
    have hch_pos : 0 < Real.cosh (3 * pt 0 / 5) := Real.cosh_pos _
    have hexp_pos : 0 < Real.exp (pt 1) := Real.exp_pos _
    positivity
  have ha_pos : ∀ pt ∈ (Set.univ : Set Plane2),
      0 < Real.exp (-M.α pt) *
        ((1 - backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt)) /
          (1 + backlundFirstKindT (M.h pt) (M.ξ pt) (om pt) (phi pt))) := fun pt _ ↦ by
    rw [ht_eq]
    dsimp only [M, innerHalfTorusMembraneOSurfaceFirstKind]
    rw [neg_neg, Real.exp_log (by norm_num)]
    norm_num
  have hα'_eq : ∀ pt : Plane2,
      backlundFirstKindAlpha (M.h pt) (M.α pt) (M.ξ pt) (om pt) (phi pt) = -Real.log 2 :=
    fun pt ↦ by
      rw [backlundFirstKindAlpha_def, ht_eq]
      dsimp only [M, innerHalfTorusMembraneOSurfaceFirstKind]
      rw [neg_neg, Real.exp_log (by norm_num)]
      have hhalf : (2 : ℝ) * ((1 - 3 / 5) / (1 + 3 / 5)) = (2 : ℝ)⁻¹ := by norm_num
      rw [hhalf, Real.log_inv]
  have hsinh_α' : ∀ pt ∈ (Set.univ : Set Plane2),
      Real.sinh (backlundFirstKindAlpha (M.h pt) (M.α pt) (M.ξ pt) (om pt) (phi pt)) ≠ 0 :=
    fun pt _ ↦ by rw [hα'_eq, sinh_neg_log_two]; norm_num
  have hinv : ∀ pt ∈ (Set.univ : Set Plane2),
      scalarLaxPairInvariant 2 1 (lam pt) (mu pt) (om pt) (phi pt) (chi pt) = 0 := fun pt _ ↦ by
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (3 * pt 0 / 5)
    rw [scalarLaxPairInvariant_def]
    dsimp only [lam, mu, om, phi, chi]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]
    linear_combination -81 * Real.exp (pt 1) ^ 2 * hch2
  obtain ⟨_, _, hgov, _⟩ := thm_main1_1st M
  have hcd_om : ContDiffOn ℝ 2 om Set.univ :=
    ((Real.contDiff_exp.comp contDiff_coord1).div (Real.contDiff_cosh.comp contDiff_scaled35)
      fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  have hcd_lam : ContDiffOn ℝ 2 lam Set.univ :=
    ((contDiff_tanh.comp contDiff_scaled35).mul
      (Real.contDiff_exp.comp contDiff_coord1)).contDiffOn
  have hcd_mu : ContDiffOn ℝ 2 mu Set.univ :=
    (Real.contDiff_exp.comp contDiff_coord1).contDiffOn
  have hcd_phi : ContDiffOn ℝ 2 phi Set.univ :=
    ((contDiff_const.sub (contDiff_const.div (Real.contDiff_cosh.comp contDiff_scaled35)
      fun _ ↦ (Real.cosh_pos _).ne')).mul
      (Real.contDiff_exp.comp contDiff_coord1)).contDiffOn
  have hcd_chi : ContDiffOn ℝ 2 chi Set.univ :=
    ((((contDiff_const.mul (Real.contDiff_cosh.comp contDiff_scaled35)).sub contDiff_const).add
      (contDiff_const.div (Real.contDiff_cosh.comp contDiff_scaled35)
        fun _ ↦ (Real.cosh_pos _).ne')).mul
      (Real.contDiff_exp.comp contDiff_coord1)).contDiffOn
  have hlax : ScalarLaxPair Set.univ 2 1
      (fun z ↦ partialY M.α z + partialY M.ξ z * (Real.sinh (M.α z) / Real.cosh (M.α z)))
      (fun z ↦ partialX M.α z + partialX M.ξ z * (Real.cosh (M.α z) / Real.sinh (M.α z)))
      (fun z ↦ Real.cosh (M.α z) + M.h z * Real.sinh (M.α z))
      (fun z ↦ Real.sinh (M.α z) + M.h z * Real.cosh (M.α z))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 + M.h z ^ 2) * Real.sinh (M.α z) + 2 * M.h z * Real.cosh (M.α z)))
      (fun z ↦ (2 / 2 : ℝ) * Real.exp (-M.ξ z) *
        ((1 + M.h z ^ 2) * Real.cosh (M.α z) + 2 * M.h z * Real.sinh (M.α z)))
      (fun z ↦ Real.exp (M.ξ z) * Real.sinh (M.α z))
      (fun z ↦ Real.exp (M.ξ z) * Real.cosh (M.α z))
      lam mu om phi chi := by
    rw [ScalarLaxPair_def]
    intro pt _
    have hch : Real.cosh (3 * pt 0 / 5) ≠ 0 := (Real.cosh_pos _).ne'
    have hch2 := Real.cosh_sq_sub_sinh_sq (3 * pt 0 / 5)
    have hαx : partialX M.α pt = 0 := by
      simp [M, innerHalfTorusMembraneOSurfaceFirstKind, partialX_def]
    have hαy : partialY M.α pt = 0 := by
      simp [M, innerHalfTorusMembraneOSurfaceFirstKind, partialY_def]
    have hξx : partialX M.ξ pt = -(3 / 5 : ℝ) * Real.tanh (3 * pt 0 / 5) := by
      have hd_div : HasDerivAt (fun t : ℝ ↦ 4 / (5 * Real.cosh (3 * t / 5)))
          (-(4 * 5 * (3 / 5 * Real.sinh (3 * pt 0 / 5))) /
            (5 * Real.cosh (3 * pt 0 / 5)) ^ 2) (pt 0) := by
        convert (hasDerivAt_const (pt 0) (4 : ℝ)).fun_div
          ((hasDerivAt_cosh35 (pt 0)).const_mul 5) (mul_ne_zero (by norm_num) hch) using 1
        ring
      have hd_log := hd_div.log (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hch))
      have hx : partialX M.ξ pt =
          (-(4 * 5 * (3 / 5 * Real.sinh (3 * pt 0 / 5))) /
            (5 * Real.cosh (3 * pt 0 / 5)) ^ 2) / (4 / (5 * Real.cosh (3 * pt 0 / 5))) :=
        partialX_comp_coord0 hd_log
      rw [hx, Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
    have hξy : partialY M.ξ pt = 0 := by
      have hd : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (4 / (5 * Real.cosh (3 * t / 5))))
          (pt 0) :=
        ((differentiableAt_const _).fun_div
          ((hasDerivAt_cosh35 (pt 0)).differentiableAt.const_mul 5)
          (mul_ne_zero (by norm_num) hch)).log
          (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hch))
      exact partialY_comp_coord0 hd
    have hlam_d0 := (hasDerivAt_tanh35 (pt 0)).differentiableAt
    have hlam_x : partialX lam pt =
        3 / (5 * Real.cosh (3 * pt 0 / 5) ^ 2) * Real.exp (pt 1) := by
      rw [show lam = fun z ↦ Real.tanh (3 * z 0 / 5) * Real.exp (z 1) from rfl,
        partialX_mul (diff_comp_coord0 hlam_d0)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialX_comp_coord0 (hasDerivAt_tanh35 (pt 0)),
        partialX_comp_coord1 Real.differentiable_exp.differentiableAt]
      ring
    have hlam_y : partialY lam pt = Real.tanh (3 * pt 0 / 5) * Real.exp (pt 1) := by
      rw [show lam = fun z ↦ Real.tanh (3 * z 0 / 5) * Real.exp (z 1) from rfl,
        partialY_mul (diff_comp_coord0 hlam_d0)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialY_comp_coord0 hlam_d0,
        partialY_comp_coord1 (Real.hasDerivAt_exp (pt 1))]
      ring
    have hmu_x : partialX mu pt = 0 :=
      partialX_comp_coord1 Real.differentiable_exp.differentiableAt
    have hmu_y : partialY mu pt = Real.exp (pt 1) :=
      partialY_comp_coord1 (Real.hasDerivAt_exp (pt 1))
    have hom_x : partialX om pt =
        -(3 * Real.sinh (3 * pt 0 / 5)) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2) * Real.exp (pt 1) := by
      rw [show om = fun z ↦ (1 / Real.cosh (3 * z 0 / 5)) * Real.exp (z 1) from by
          funext z; ring,
        partialX_mul (diff_comp_coord0 (f := fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
          (hasDerivAt_sech35 (pt 0)).differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialX_comp_coord0 (hasDerivAt_sech35 (pt 0)),
        partialX_comp_coord1 Real.differentiable_exp.differentiableAt]
      ring
    have hom_y : partialY om pt = Real.exp (pt 1) / Real.cosh (3 * pt 0 / 5) := by
      rw [show om = fun z ↦ (1 / Real.cosh (3 * z 0 / 5)) * Real.exp (z 1) from by
          funext z; ring,
        partialY_mul (diff_comp_coord0 (f := fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
          (hasDerivAt_sech35 (pt 0)).differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialY_comp_coord0 (f := fun t : ℝ ↦ 1 / Real.cosh (3 * t / 5))
          (hasDerivAt_sech35 (pt 0)).differentiableAt,
        partialY_comp_coord1 (Real.hasDerivAt_exp (pt 1))]
      ring
    have hphi_d0 : HasDerivAt (fun t : ℝ ↦ 4 / 3 - 1 / Real.cosh (3 * t / 5))
        (3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) (pt 0) := by
      convert (hasDerivAt_sech35 (pt 0)).const_sub (4 / 3 : ℝ) using 1; ring
    have hphi_x : partialX phi pt =
        3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2) * Real.exp (pt 1) := by
      rw [show phi = fun z ↦ (4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.exp (z 1) from rfl,
        partialX_mul (diff_comp_coord0 hphi_d0.differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialX_comp_coord0 hphi_d0,
        partialX_comp_coord1 Real.differentiable_exp.differentiableAt]
      ring
    have hphi_y : partialY phi pt = (4 / 3 - 1 / Real.cosh (3 * pt 0 / 5)) * Real.exp (pt 1) := by
      rw [show phi = fun z ↦ (4 / 3 - 1 / Real.cosh (3 * z 0 / 5)) * Real.exp (z 1) from rfl,
        partialY_mul (diff_comp_coord0 hphi_d0.differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialY_comp_coord0 hphi_d0.differentiableAt,
        partialY_comp_coord1 (Real.hasDerivAt_exp (pt 1))]
      ring
    have hchi_d0 : HasDerivAt (fun t : ℝ ↦
        25 / 9 * Real.cosh (3 * t / 5) - 8 / 3 + 1 / Real.cosh (3 * t / 5))
        (5 / 3 * Real.sinh (3 * pt 0 / 5) -
          3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) (pt 0) := by
      have hd := (((hasDerivAt_cosh35 (pt 0)).const_mul (25 / 9 : ℝ)).sub
        (hasDerivAt_const (pt 0) (8 / 3 : ℝ))).add (hasDerivAt_sech35 (pt 0))
      convert hd using 1; ring
    have hchi_x : partialX chi pt =
        (5 / 3 * Real.sinh (3 * pt 0 / 5) -
          3 * Real.sinh (3 * pt 0 / 5) / (5 * Real.cosh (3 * pt 0 / 5) ^ 2)) *
          Real.exp (pt 1) := by
      rw [show chi = fun z ↦
          (25 / 9 * Real.cosh (3 * z 0 / 5) - 8 / 3 + 1 / Real.cosh (3 * z 0 / 5)) *
            Real.exp (z 1) from rfl,
        partialX_mul (diff_comp_coord0 hchi_d0.differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialX_comp_coord0 hchi_d0,
        partialX_comp_coord1 Real.differentiable_exp.differentiableAt]
      ring
    have hchi_y : partialY chi pt =
        (25 / 9 * Real.cosh (3 * pt 0 / 5) - 8 / 3 + 1 / Real.cosh (3 * pt 0 / 5)) *
          Real.exp (pt 1) := by
      rw [show chi = fun z ↦
          (25 / 9 * Real.cosh (3 * z 0 / 5) - 8 / 3 + 1 / Real.cosh (3 * z 0 / 5)) *
            Real.exp (z 1) from rfl,
        partialY_mul (diff_comp_coord0 hchi_d0.differentiableAt)
          (diff_comp_coord1 Real.differentiable_exp.differentiableAt),
        partialY_comp_coord0 hchi_d0.differentiableAt,
        partialY_comp_coord1 (Real.hasDerivAt_exp (pt 1))]
      ring
    dsimp only [M, innerHalfTorusMembraneOSurfaceFirstKind] at hαx hαy hξx hξy ⊢
    rw [hαx, hαy, hξx, hξy, Real.exp_neg, exp_torus_xi, sinh_neg_log_two, cosh_neg_log_two,
      hlam_x, hlam_y, hmu_x, hmu_y, hom_x, hom_y, hphi_x, hphi_y, hchi_x, hchi_y]
    dsimp only [lam, mu, om, phi, chi]
    rw [Real.tanh_eq_sinh_div_cosh]
    generalize Real.cosh (3 * pt 0 / 5) = ch, Real.sinh (3 * pt 0 / 5) = sh,
      Real.exp (pt 1) = ey at hch hch2 ⊢
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · field_simp [hch]; ring
    · ring
    · field_simp [hch]
    · field_simp [hch]; ring
    · field_simp [hch]; ring
    · field_simp [hch]; ring
    · field_simp [hch]; linear_combination -1296 * ey * hch2
    · field_simp [hch]
    · field_simp [hch]; ring
    · field_simp [hch]; ring
  have hmain := thm_main2_1st isOpen_univ one_ne_zero
    M.contDiff_h M.contDiff_α M.contDiff_ξ hcd_lam hcd_mu hcd_om hcd_phi hcd_chi
    M.sinh_α_ne_zero hom_ne hnu_ne ht_pos ha_pos hsinh_α' hgov hlax hinv
  exact ⟨fun pt hpt ↦ ⟨hom_ne pt hpt, hnu_ne pt hpt, ht_pos pt hpt, ha_pos pt hpt,
    hsinh_α' pt hpt, hinv pt hpt⟩, hgov, hlax, hmain.2⟩

end Papers.arxiv_2510_19284

end
