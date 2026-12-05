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

public import Papers.arxiv_2510_19284.GaussCodazziEquations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular Cylinder and Beltrami Pseudosphere Curvature-Line Surfaces

Shared `Space3` coordinate-calculus utilities and explicit non-degenerate curved
`CurvatureLineSurface` witnesses for Yoshiki Jikumaru, *On the governing equations of membrane
O surfaces* (`arXiv:2510.19284v1`):

1. **Coordinate-calculus and `Space3` vector helpers**:
   `vec3`, `vec3_def`, `vec3_apply_{zero,one,two}`, `inner_vec3`, `cross_vec3`, `smul_vec3`,
   `norm_vec3_eq_one`, coordinate regularity and differentiation rules on `Plane2`, and hyperbolic
   derivative identities (`hasDerivAt_sech`, `hasDerivAt_tanh_self`, `tanh_sq_add_sech_sq`).
2. **Circular cylinder**: `circularCylinderSurface : CurvatureLineSurface Set.univ` with outward
   unit normal `cylinder_unitNormal` (`κ₁ = -1`, `κ₂ = 0`).
3. **Beltrami pseudosphere**: `pseudosphereSurface : CurvatureLineSurface {pt : Plane2 | 0 < pt 0}`
   with unit normal `pseudosphere_unitNormal` (`κ₁ = -1 / sinh x`, `κ₂ = sinh x`, `κ₁ κ₂ = -1`).

## Main declarations

- `Papers.arxiv_2510_19284.vec3`, `Papers.arxiv_2510_19284.circularCylinderSurface`,
  `Papers.arxiv_2510_19284.cylinder_unitNormal`,
  `Papers.arxiv_2510_19284.pseudosphereSurface`,
  `Papers.arxiv_2510_19284.pseudosphere_unitNormal`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### `Space3` vector helpers and coordinate partial calculus on `Plane2` -/

/-- Construct a `Space3` vector from three real coordinates. -/
def vec3 (a b c : ℝ) : Space3 := WithLp.toLp 2 ![a, b, c]

theorem vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := by rfl
@[simp] theorem vec3_apply_zero (a b c : ℝ) : vec3 a b c 0 = a := by rfl
@[simp] theorem vec3_apply_one (a b c : ℝ) : vec3 a b c 1 = b := by rfl
@[simp] theorem vec3_apply_two (a b c : ℝ) : vec3 a b c 2 = c := by rfl

/-- Euclidean inner product of two `vec3` vectors. -/
theorem inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  simp [vec3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Cross product of two `vec3` vectors in `Space3`. -/
theorem cross_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    WithLp.toLp 2 (WithLp.ofLp (vec3 a₁ b₁ c₁) ⨯₃ WithLp.ofLp (vec3 a₂ b₂ c₂)) =
      vec3 (b₁ * c₂ - c₁ * b₂) (c₁ * a₂ - a₁ * c₂) (a₁ * b₂ - b₁ * a₂) := by
  ext i; fin_cases i <;> simp [vec3, cross_apply]

/-- Scalar multiplication of a `vec3` vector. -/
theorem smul_vec3 (k a b c : ℝ) : k • vec3 a b c = vec3 (k * a) (k * b) (k * c) := by
  ext i; fin_cases i <;> simp [vec3]

/-- Norm-one criterion for `vec3` vectors. -/
theorem norm_vec3_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : ‖vec3 a b c‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

private def coordCLM (i : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

theorem contDiff_coord0 : ContDiff ℝ 2 (fun pt : Plane2 ↦ pt 0) :=
  (coordCLM 0).contDiff

theorem contDiff_coord1 : ContDiff ℝ 2 (fun pt : Plane2 ↦ pt 1) :=
  (coordCLM 1).contDiff

theorem hasFDerivAt_coord0 (pt : Plane2) :
    HasFDerivAt (fun z : Plane2 ↦ z 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) pt :=
  (coordCLM 0).hasFDerivAt

theorem hasFDerivAt_coord1 (pt : Plane2) :
    HasFDerivAt (fun z : Plane2 ↦ z 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) pt :=
  (coordCLM 1).hasFDerivAt

theorem diff_coord0 (pt : Plane2) : DifferentiableAt ℝ (fun z : Plane2 ↦ z 0) pt :=
  (hasFDerivAt_coord0 pt).differentiableAt

theorem diff_coord1 (pt : Plane2) : DifferentiableAt ℝ (fun z : Plane2 ↦ z 1) pt :=
  (hasFDerivAt_coord1 pt).differentiableAt

theorem diff_comp_coord0 {f : ℝ → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f (pt 0)) :
    DifferentiableAt ℝ (fun z : Plane2 ↦ f (z 0)) pt :=
  hf.comp pt (diff_coord0 pt)

theorem diff_comp_coord1 {f : ℝ → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f (pt 1)) :
    DifferentiableAt ℝ (fun z : Plane2 ↦ f (z 1)) pt :=
  hf.comp pt (diff_coord1 pt)

theorem contDiff_vec3 {n : WithTop ℕ∞} {f g h : Plane2 → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun pt ↦ vec3 (f pt) (g pt) (h pt)) := by
  have hpi : ContDiff ℝ n (fun pt (i : Fin 3) ↦ ![f pt, g pt, h pt] i) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> assumption
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

theorem hasFDerivAt_vec3 {f g h : Plane2 → ℝ} {f' g' h' : Plane2 →L[ℝ] ℝ} {pt : Plane2}
    (hf : HasFDerivAt f f' pt) (hg : HasFDerivAt g g' pt) (hh : HasFDerivAt h h' pt) :
    HasFDerivAt (fun z ↦ vec3 (f z) (g z) (h z))
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ ![f', g', h'] i)) pt := by
  have hpi : HasFDerivAt (fun z (i : Fin 3) ↦ ![f z, g z, h z] i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ ![f', g', h'] i) pt := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp pt hpi

theorem partialX_vec3 {f g h : Plane2 → ℝ} {f' g' h' : Plane2 →L[ℝ] ℝ} {pt : Plane2}
    (hf : HasFDerivAt f f' pt) (hg : HasFDerivAt g g' pt) (hh : HasFDerivAt h h' pt) :
    partialX (fun z ↦ vec3 (f z) (g z) (h z)) pt =
      vec3 (f' (EuclideanSpace.single 0 1)) (g' (EuclideanSpace.single 0 1))
        (h' (EuclideanSpace.single 0 1)) := by
  rw [partialX_def, (hasFDerivAt_vec3 hf hg hh).fderiv]
  ext i; fin_cases i <;> simp [vec3]

theorem partialY_vec3 {f g h : Plane2 → ℝ} {f' g' h' : Plane2 →L[ℝ] ℝ} {pt : Plane2}
    (hf : HasFDerivAt f f' pt) (hg : HasFDerivAt g g' pt) (hh : HasFDerivAt h h' pt) :
    partialY (fun z ↦ vec3 (f z) (g z) (h z)) pt =
      vec3 (f' (EuclideanSpace.single 1 1)) (g' (EuclideanSpace.single 1 1))
        (h' (EuclideanSpace.single 1 1)) := by
  rw [partialY_def, (hasFDerivAt_vec3 hf hg hh).fderiv]
  ext i; fin_cases i <;> simp [vec3]

theorem partialX_vec3_of_diff {f g h : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hh : DifferentiableAt ℝ h pt) :
    partialX (fun z ↦ vec3 (f z) (g z) (h z)) pt =
      vec3 (partialX f pt) (partialX g pt) (partialX h pt) := by
  simpa only [partialX_def] using partialX_vec3 hf.hasFDerivAt hg.hasFDerivAt hh.hasFDerivAt

theorem partialY_vec3_of_diff {f g h : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hh : DifferentiableAt ℝ h pt) :
    partialY (fun z ↦ vec3 (f z) (g z) (h z)) pt =
      vec3 (partialY f pt) (partialY g pt) (partialY h pt) := by
  simpa only [partialY_def] using partialY_vec3 hf.hasFDerivAt hg.hasFDerivAt hh.hasFDerivAt

theorem partialX_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {pt : Plane2}
    (hf : HasDerivAt f f' (pt 0)) : partialX (fun z : Plane2 ↦ f (z 0)) pt = f' := by
  have hd : HasFDerivAt (fun z : Plane2 ↦ f (z 0))
      (f' • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) pt := by
    simpa only [Function.comp_def] using hf.comp_hasFDerivAt pt (hasFDerivAt_coord0 pt)
  rw [partialX_def, hd.fderiv]; simp

theorem partialY_comp_coord0 {f : ℝ → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f (pt 0)) :
    partialY (fun z : Plane2 ↦ f (z 0)) pt = 0 := by
  have hline : (fun t : ℝ ↦ f ((pt + t • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane2)) 0)) =
      fun _ ↦ f (pt 0) := by funext t; simp
  have h0 := (hasDerivAt_lineY (diff_comp_coord0 hf)).unique
    (hline ▸ hasDerivAt_const (0 : ℝ) (f (pt 0)))
  simpa using h0

theorem partialX_comp_coord1 {f : ℝ → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f (pt 1)) :
    partialX (fun z : Plane2 ↦ f (z 1)) pt = 0 := by
  have hline : (fun t : ℝ ↦ f ((pt + t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane2)) 1)) =
      fun _ ↦ f (pt 1) := by funext t; simp
  have h0 := (hasDerivAt_lineX (diff_comp_coord1 hf)).unique
    (hline ▸ hasDerivAt_const (0 : ℝ) (f (pt 1)))
  simpa using h0

theorem partialY_comp_coord1 {f : ℝ → ℝ} {f' : ℝ} {pt : Plane2}
    (hf : HasDerivAt f f' (pt 1)) : partialY (fun z : Plane2 ↦ f (z 1)) pt = f' := by
  have hd : HasFDerivAt (fun z : Plane2 ↦ f (z 1))
      (f' • (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap) pt := by
    simpa only [Function.comp_def] using hf.comp_hasFDerivAt pt (hasFDerivAt_coord1 pt)
  rw [partialY_def, hd.fderiv]; simp

theorem diff_div_plane {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hg0 : g pt ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ f z / g z) pt := differentiableAt_fun_div hf hg hg0

theorem diff_sub_plane {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) :
    DifferentiableAt ℝ (fun z ↦ f z - g z) pt := hf.sub hg

theorem diff_mul_plane {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) :
    DifferentiableAt ℝ (fun z ↦ f z * g z) pt := hf.mul hg

theorem diff_neg_plane {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    DifferentiableAt ℝ (fun z ↦ -f z) pt := hf.neg

theorem contDiff_tanh : ContDiff ℝ 2 Real.tanh := by
  have heq : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

theorem differentiable_tanh_self : Differentiable ℝ Real.tanh :=
  contDiff_tanh.differentiable (by decide)

theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.cosh t) (-Real.sinh x / Real.cosh x ^ 2) x := by
  have heq : (fun t : ℝ ↦ 1 / Real.cosh t) = fun t ↦ (Real.cosh t)⁻¹ := funext fun _ ↦ one_div _
  rw [heq]; exact (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'

theorem hasDerivAt_tanh_self (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 / Real.cosh x ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']; linarith
  rwa [hval] at hd

theorem tanh_sq_add_sech_sq (x : ℝ) : Real.tanh x ^ 2 + (1 / Real.cosh x) ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have h1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

/-! ### Circular cylinder curvature-line surface -/

private lemma cylinder_rx (pt : Plane2) :
    partialX (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) pt =
      vec3 (-Real.sin (pt 0)) (Real.cos (pt 0)) 0 := by
  have hc0 := diff_comp_coord0 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs0 := diff_comp_coord0 (pt := pt) Real.differentiable_sin.differentiableAt
  rw [partialX_vec3_of_diff hc0 hs0 (diff_coord1 pt),
    partialX_comp_coord0 (Real.hasDerivAt_cos (pt 0)),
    partialX_comp_coord0 (Real.hasDerivAt_sin (pt 0)),
    partialX_comp_coord1 (f := fun t : ℝ ↦ t) differentiableAt_id]

private lemma cylinder_ry (pt : Plane2) :
    partialY (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) pt = vec3 0 0 1 := by
  have hc0 := diff_comp_coord0 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs0 := diff_comp_coord0 (pt := pt) Real.differentiable_sin.differentiableAt
  rw [partialY_vec3_of_diff hc0 hs0 (diff_coord1 pt),
    partialY_comp_coord0 Real.differentiable_cos.differentiableAt,
    partialY_comp_coord0 Real.differentiable_sin.differentiableAt,
    partialY_comp_coord1 (f := fun t : ℝ ↦ t) (hasDerivAt_id (pt 1))]

/-- Outward unit normal field `(cos x, sin x, 0)` of the unit circular cylinder. -/
theorem cylinder_unitNormal (pt : Plane2) :
    ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) pt =
      vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) 0 := by
  have hnc : ParametricSurface.normalCross
      (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) pt =
      vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) 0 := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, ← partialX_def,
      ParametricSurface.paramTangent_def, ← partialY_def, cylinder_rx, cylinder_ry, cross_vec3]
    ext i; fin_cases i <;> simp
  have hnorm : ‖vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) 0‖ = 1 :=
    norm_vec3_eq_one (by linarith [Real.sin_sq_add_cos_sq (pt 0)])
  rw [ParametricSurface.unitNormal_def, hnc, hnorm, inv_one, one_smul]

/-- Explicit curved `CurvatureLineSurface` witness for the unit circular cylinder
`r(x, y) = (cos x, sin x, y)` on `Set.univ` with `A₁ = A₂ = 1`, `κ₁ = -1`, `κ₂ = 0`, `p = q = 0`. -/
def circularCylinderSurface : CurvatureLineSurface Set.univ where
  r pt := vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) (pt 1)
  X pt := vec3 (-Real.sin (pt 0)) (Real.cos (pt 0)) 0
  Y _ := vec3 0 0 1
  A₁ _ := 1
  A₂ _ := 1
  p _ := 0
  q _ := 0
  κ₁ _ := -1
  κ₂ _ := 0
  isOpen_U := isOpen_univ
  contDiff_r := (contDiff_vec3
    (Real.contDiff_cos.comp contDiff_coord0)
    (Real.contDiff_sin.comp contDiff_coord0)
    contDiff_coord1).contDiffOn
  contDiff_X := (contDiff_vec3
    (Real.contDiff_sin.comp contDiff_coord0).neg
    (Real.contDiff_cos.comp contDiff_coord0)
    contDiff_const).contDiffOn
  contDiff_Y := contDiffOn_const
  contDiff_A₁ := contDiffOn_const
  contDiff_A₂ := contDiffOn_const
  contDiff_p := contDiffOn_const
  contDiff_q := contDiffOn_const
  contDiff_κ₁ := contDiffOn_const
  contDiff_κ₂ := contDiffOn_const
  A₁_pos _ _ := zero_lt_one
  A₂_pos _ _ := zero_lt_one
  inner_XX pt _ := by rw [inner_vec3]; linarith [Real.sin_sq_add_cos_sq (pt 0)]
  inner_YY _ _ := by rw [inner_vec3]; ring
  inner_XY _ _ := by rw [inner_vec3]; ring
  rx_eq pt _ := by rw [cylinder_rx, one_smul]
  ry_eq pt _ := by rw [cylinder_ry, one_smul]
  Xy_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) Real.differentiable_sin.differentiableAt
    rw [partialY_vec3_of_diff (diff_neg_plane hs0) hc0 (differentiableAt_const (0 : ℝ)),
      partialY_comp_coord0 (f := fun t : ℝ ↦ -Real.sin t)
        Real.differentiable_sin.differentiableAt.neg,
      partialY_comp_coord0 Real.differentiable_cos.differentiableAt]
    ext i; fin_cases i <;> simp [vec3, partialY_def]
  Yx_eq _ _ := by simp [partialX_def]
  A₁y_eq _ _ := by simp [partialY_def]
  A₂x_eq _ _ := by simp [partialX_def]
  Nx_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) Real.differentiable_sin.differentiableAt
    have hev : ParametricSurface.unitNormal
        (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) =
        fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) 0 := funext cylinder_unitNormal
    rw [hev, partialX_vec3_of_diff hc0 hs0 (differentiableAt_const (0 : ℝ)),
      partialX_comp_coord0 (Real.hasDerivAt_cos (pt 0)),
      partialX_comp_coord0 (Real.hasDerivAt_sin (pt 0))]
    ext i; fin_cases i <;> simp [vec3, partialX_def]
  Ny_eq pt _ := by
    have hc0 := diff_comp_coord0 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs0 := diff_comp_coord0 (pt := pt) Real.differentiable_sin.differentiableAt
    have hev : ParametricSurface.unitNormal
        (fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) (z 1)) =
        fun z ↦ vec3 (Real.cos (z 0)) (Real.sin (z 0)) 0 := funext cylinder_unitNormal
    rw [hev, partialY_vec3_of_diff hc0 hs0 (differentiableAt_const (0 : ℝ)),
      partialY_comp_coord0 Real.differentiable_cos.differentiableAt,
      partialY_comp_coord0 Real.differentiable_sin.differentiableAt]
    ext i; fin_cases i <;> simp [vec3, partialY_def]
  H₀y_eq _ _ := by simp [partialY_def]
  K₀x_eq _ _ := by simp [partialX_def]

theorem circularCylinderSurface_r_def :
    circularCylinderSurface.r =
      fun pt ↦ vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) (pt 1) := by rfl
theorem circularCylinderSurface_X_def :
    circularCylinderSurface.X =
      fun pt ↦ vec3 (-Real.sin (pt 0)) (Real.cos (pt 0)) 0 := by rfl
theorem circularCylinderSurface_Y_def :
    circularCylinderSurface.Y = fun _ ↦ vec3 0 0 1 := by rfl
theorem circularCylinderSurface_A₁_def : circularCylinderSurface.A₁ = fun _ ↦ 1 := by rfl
theorem circularCylinderSurface_A₂_def : circularCylinderSurface.A₂ = fun _ ↦ 1 := by rfl
theorem circularCylinderSurface_p_def : circularCylinderSurface.p = fun _ ↦ 0 := by rfl
theorem circularCylinderSurface_q_def : circularCylinderSurface.q = fun _ ↦ 0 := by rfl
theorem circularCylinderSurface_κ₁_def : circularCylinderSurface.κ₁ = fun _ ↦ -1 := by rfl
theorem circularCylinderSurface_κ₂_def : circularCylinderSurface.κ₂ = fun _ ↦ 0 := by rfl

@[simp] theorem circularCylinderSurface_r (pt : Plane2) :
    circularCylinderSurface.r pt =
      vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) (pt 1) := by rfl
@[simp] theorem circularCylinderSurface_X (pt : Plane2) :
    circularCylinderSurface.X pt =
      vec3 (-Real.sin (pt 0)) (Real.cos (pt 0)) 0 := by rfl
@[simp] theorem circularCylinderSurface_Y (pt : Plane2) :
    circularCylinderSurface.Y pt = vec3 0 0 1 := by rfl
@[simp] theorem circularCylinderSurface_A₁ (pt : Plane2) :
    circularCylinderSurface.A₁ pt = 1 := by rfl
@[simp] theorem circularCylinderSurface_A₂ (pt : Plane2) :
    circularCylinderSurface.A₂ pt = 1 := by rfl
@[simp] theorem circularCylinderSurface_p (pt : Plane2) :
    circularCylinderSurface.p pt = 0 := by rfl
@[simp] theorem circularCylinderSurface_q (pt : Plane2) :
    circularCylinderSurface.q pt = 0 := by rfl
@[simp] theorem circularCylinderSurface_κ₁ (pt : Plane2) :
    circularCylinderSurface.κ₁ pt = -1 := by rfl
@[simp] theorem circularCylinderSurface_κ₂ (pt : Plane2) :
    circularCylinderSurface.κ₂ pt = 0 := by rfl

theorem circularCylinderSurface_unitNormal (pt : Plane2) :
    ParametricSurface.unitNormal circularCylinderSurface.r pt =
      vec3 (Real.cos (pt 0)) (Real.sin (pt 0)) 0 := by
  rw [circularCylinderSurface_r_def]; exact cylinder_unitNormal pt

/-! ### Beltrami's pseudosphere curvature-line surface -/

private lemma hasDerivAt_id_sub_tanh (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t - Real.tanh t) (Real.tanh x ^ 2) x := by
  have hd := (hasDerivAt_id x).sub (hasDerivAt_tanh_self x)
  have hval : 1 - 1 / Real.cosh x ^ 2 = Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h1 := Real.cosh_sq_sub_sinh_sq x
    field_simp [(Real.cosh_pos x).ne']; linarith
  rwa [hval] at hd

private lemma pseudosphere_rx (pt : Plane2) :
    partialX (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
      (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) pt =
      vec3 (-Real.cos (pt 1) * Real.sinh (pt 0) / Real.cosh (pt 0) ^ 2)
        (-Real.sin (pt 1) * Real.sinh (pt 0) / Real.cosh (pt 0) ^ 2)
        (Real.tanh (pt 0) ^ 2) := by
  have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
  have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
  have hch0 := diff_comp_coord0 (pt := pt) Real.differentiable_cosh.differentiableAt
  have hth0 := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
  rw [partialX_vec3_of_diff (diff_div_plane hc1 hch0 hch) (diff_div_plane hs1 hch0 hch)
    (diff_sub_plane (diff_coord0 pt) hth0),
    partialX_div hc1 hch0 hch, partialX_div hs1 hch0 hch,
    partialX_comp_coord1 Real.differentiable_cos.differentiableAt,
    partialX_comp_coord1 Real.differentiable_sin.differentiableAt,
    partialX_comp_coord0 (Real.hasDerivAt_cosh (pt 0)),
    partialX_comp_coord0 (hasDerivAt_id_sub_tanh (pt 0))]
  ext i; fin_cases i <;> simp

private lemma pseudosphere_ry (pt : Plane2) :
    partialY (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
      (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) pt =
      vec3 (-Real.sin (pt 1) / Real.cosh (pt 0)) (Real.cos (pt 1) / Real.cosh (pt 0)) 0 := by
  have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
  have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
  have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
  have hch0 := diff_comp_coord0 (pt := pt) Real.differentiable_cosh.differentiableAt
  have hth0 := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
  rw [partialY_vec3_of_diff (diff_div_plane hc1 hch0 hch) (diff_div_plane hs1 hch0 hch)
    (diff_sub_plane (diff_coord0 pt) hth0),
    partialY_div hc1 hch0 hch, partialY_div hs1 hch0 hch,
    partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
    partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1)),
    partialY_comp_coord0 Real.differentiable_cosh.differentiableAt,
    partialY_comp_coord0 (f := fun t : ℝ ↦ t - Real.tanh t)
      (differentiableAt_id.sub differentiable_tanh_self.differentiableAt)]
  ext i; fin_cases i <;> simp <;> field_simp [hch]

/-- Unit normal field `(-tanh x cos y, -tanh x sin y, -sech x)` of Beltrami's pseudosphere on
`{pt : Plane2 | 0 < pt 0}`. -/
theorem pseudosphere_unitNormal {pt : Plane2} (hpt : 0 < pt 0) :
    ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
      (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) pt =
      vec3 (-Real.tanh (pt 0) * Real.cos (pt 1))
        (-Real.tanh (pt 0) * Real.sin (pt 1)) (-1 / Real.cosh (pt 0)) := by
  have hsh : 0 < Real.sinh (pt 0) := (Real.sinh_pos_iff (x := pt 0)).mpr hpt
  have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
  have htanh : 0 < Real.tanh (pt 0) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh (Real.cosh_pos (pt 0))
  have hnc : ParametricSurface.normalCross
      (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
        (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) pt =
      (Real.tanh (pt 0) / Real.cosh (pt 0)) •
        vec3 (-Real.tanh (pt 0) * Real.cos (pt 1))
          (-Real.tanh (pt 0) * Real.sin (pt 1)) (-1 / Real.cosh (pt 0)) := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def, ← partialX_def,
      ParametricSurface.paramTangent_def, ← partialY_def, pseudosphere_rx, pseudosphere_ry,
      cross_vec3, smul_vec3]
    have hsc := Real.sin_sq_add_cos_sq (pt 1)
    ext i; fin_cases i
    · simp [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
    · simp [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]
    · simp [Real.tanh_eq_sinh_div_cosh]; field_simp [hch]; linear_combination -hsc
  have hunit_norm : ‖vec3 (-Real.tanh (pt 0) * Real.cos (pt 1))
      (-Real.tanh (pt 0) * Real.sin (pt 1)) (-1 / Real.cosh (pt 0))‖ = 1 := by
    apply norm_vec3_eq_one
    have hsc1 := Real.sin_sq_add_cos_sq (pt 1)
    have hsc2 := tanh_sq_add_sech_sq (pt 0)
    linear_combination Real.tanh (pt 0) ^ 2 * hsc1 + hsc2
  have hpos : 0 < Real.tanh (pt 0) / Real.cosh (pt 0) := div_pos htanh (Real.cosh_pos (pt 0))
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hpos.le,
    hunit_norm, mul_one, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Beltrami's pseudosphere on `{pt : Plane2 | 0 < pt 0}` parametrized in curvature-line
coordinates `r(x, y) = (cos y / cosh x, sin y / cosh x, x - tanh x)` with `A₁ = tanh x`,
`A₂ = sech x`, `p = 0`, `q = -sech x`, `κ₁ = -1 / sinh x`, `κ₂ = sinh x`, and Gauss curvature
`κ₁ κ₂ = -1`. -/
def pseudosphereSurface : CurvatureLineSurface {pt : Plane2 | 0 < pt 0} where
  r pt := vec3 (Real.cos (pt 1) / Real.cosh (pt 0))
    (Real.sin (pt 1) / Real.cosh (pt 0)) (pt 0 - Real.tanh (pt 0))
  X pt := vec3 (-Real.cos (pt 1) / Real.cosh (pt 0))
    (-Real.sin (pt 1) / Real.cosh (pt 0)) (Real.tanh (pt 0))
  Y pt := vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0
  A₁ pt := Real.tanh (pt 0)
  A₂ pt := 1 / Real.cosh (pt 0)
  p _ := 0
  q pt := -1 / Real.cosh (pt 0)
  κ₁ pt := -1 / Real.sinh (pt 0)
  κ₂ pt := Real.sinh (pt 0)
  isOpen_U := isOpen_lt continuous_const (contDiff_coord0.continuous)
  contDiff_r := (contDiff_vec3
    ((Real.contDiff_cos.comp contDiff_coord1).div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne')
    ((Real.contDiff_sin.comp contDiff_coord1).div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne')
    (contDiff_coord0.sub (contDiff_tanh.comp contDiff_coord0))).contDiffOn
  contDiff_X := (contDiff_vec3
    ((Real.contDiff_cos.comp contDiff_coord1).neg.div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne')
    ((Real.contDiff_sin.comp contDiff_coord1).neg.div
      (Real.contDiff_cosh.comp contDiff_coord0) fun _ ↦ (Real.cosh_pos _).ne')
    (contDiff_tanh.comp contDiff_coord0)).contDiffOn
  contDiff_Y := (contDiff_vec3
    (Real.contDiff_sin.comp contDiff_coord1).neg
    (Real.contDiff_cos.comp contDiff_coord1)
    contDiff_const).contDiffOn
  contDiff_A₁ := (contDiff_tanh.comp contDiff_coord0).contDiffOn
  contDiff_A₂ := (contDiff_const.div (Real.contDiff_cosh.comp contDiff_coord0)
    fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  contDiff_p := contDiffOn_const
  contDiff_q := (contDiff_const.div (Real.contDiff_cosh.comp contDiff_coord0)
    fun _ ↦ (Real.cosh_pos _).ne').contDiffOn
  contDiff_κ₁ := contDiffOn_const.div (Real.contDiff_sinh.comp contDiff_coord0).contDiffOn
    fun pt hpt ↦ ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
  contDiff_κ₂ := (Real.contDiff_sinh.comp contDiff_coord0).contDiffOn
  A₁_pos pt hpt := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos ((Real.sinh_pos_iff (x := pt 0)).mpr hpt) (Real.cosh_pos _)
  A₂_pos _ _ := div_pos zero_lt_one (Real.cosh_pos _)
  inner_XX pt _ := by
    rw [inner_vec3]
    have hsc1 := Real.sin_sq_add_cos_sq (pt 1)
    have hsc2 := tanh_sq_add_sech_sq (pt 0)
    linear_combination (1 / Real.cosh (pt 0)) ^ 2 * hsc1 + hsc2
  inner_YY pt _ := by rw [inner_vec3]; linarith [Real.sin_sq_add_cos_sq (pt 1)]
  inner_XY _ _ := by rw [inner_vec3]; ring
  rx_eq pt _ := by
    rw [pseudosphere_rx, Real.tanh_eq_sinh_div_cosh]
    ext i; fin_cases i <;> simp [vec3] <;> ring
  ry_eq pt _ := by
    rw [pseudosphere_ry]; ext i; fin_cases i <;> simp [vec3] <;> ring
  Xy_eq pt _ := by
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos (pt 0)).ne'
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    have hch0 := diff_comp_coord0 (pt := pt) Real.differentiable_cosh.differentiableAt
    have hth0 := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
    rw [partialY_vec3_of_diff (diff_div_plane (diff_neg_plane hc1) hch0 hch)
      (diff_div_plane (diff_neg_plane hs1) hch0 hch) hth0,
      partialY_div (diff_neg_plane hc1) hch0 hch, partialY_div (diff_neg_plane hs1) hch0 hch,
      partialY_neg, partialY_neg, partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
      partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1)),
      partialY_comp_coord0 Real.differentiable_cosh.differentiableAt,
      partialY_comp_coord0 differentiable_tanh_self.differentiableAt]
    ext i; fin_cases i <;> simp [vec3] <;> field_simp [hch]
  Yx_eq pt _ := by
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    rw [partialX_vec3_of_diff (diff_neg_plane hs1) hc1 (differentiableAt_const _),
      partialX_comp_coord1 (f := fun t : ℝ ↦ -Real.sin t)
        Real.differentiable_sin.neg.differentiableAt,
      partialX_comp_coord1 Real.differentiable_cos.differentiableAt,
      partialX_comp_coord0 (hasDerivAt_const (pt 0) (0 : ℝ))]
    ext i; fin_cases i <;> simp [vec3]
  A₁y_eq pt _ := by
    rw [partialY_comp_coord0 differentiable_tanh_self.differentiableAt, zero_mul]
  A₂x_eq pt _ := by
    rw [partialX_comp_coord0 (hasDerivAt_sech (pt 0)), Real.tanh_eq_sinh_div_cosh]; ring
  Nx_eq pt hpt := by
    have hU := (isOpen_lt continuous_const contDiff_coord0.continuous).mem_nhds hpt
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
        (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) =ᶠ[nhds pt]
        fun z ↦ vec3 (-Real.tanh (z 0) * Real.cos (z 1))
          (-Real.tanh (z 0) * Real.sin (z 1)) (-1 / Real.cosh (z 0)) := by
      filter_upwards [hU] with z hz using pseudosphere_unitNormal hz
    rw [partialX_def, hev.fderiv_eq, ← partialX_def]
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
    have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    have hth0 := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
    have hch0 := diff_comp_coord0 (pt := pt) Real.differentiable_cosh.differentiableAt
    rw [partialX_vec3_of_diff (diff_mul_plane (diff_neg_plane hth0) hc1)
      (diff_mul_plane (diff_neg_plane hth0) hs1)
      (diff_div_plane (differentiableAt_const (-1 : ℝ)) hch0 hch),
      partialX_mul (diff_neg_plane hth0) hc1, partialX_mul (diff_neg_plane hth0) hs1,
      partialX_div (differentiableAt_const (-1 : ℝ)) hch0 hch, partialX_neg,
      partialX_comp_coord0 (hasDerivAt_tanh_self (pt 0)),
      partialX_comp_coord0 (Real.hasDerivAt_cosh (pt 0)),
      partialX_comp_coord1 Real.differentiable_cos.differentiableAt,
      partialX_comp_coord1 Real.differentiable_sin.differentiableAt]
    ext i; fin_cases i <;> simp [vec3, partialX_def, Real.tanh_eq_sinh_div_cosh] <;>
      field_simp [hsh, hch]
  Ny_eq pt hpt := by
    have hU := (isOpen_lt continuous_const contDiff_coord0.continuous).mem_nhds hpt
    have hev : ParametricSurface.unitNormal (fun z ↦ vec3 (Real.cos (z 1) / Real.cosh (z 0))
        (Real.sin (z 1) / Real.cosh (z 0)) (z 0 - Real.tanh (z 0))) =ᶠ[nhds pt]
        fun z ↦ vec3 (-Real.tanh (z 0) * Real.cos (z 1))
          (-Real.tanh (z 0) * Real.sin (z 1)) (-1 / Real.cosh (z 0)) := by
      filter_upwards [hU] with z hz using pseudosphere_unitNormal hz
    rw [partialY_def, hev.fderiv_eq, ← partialY_def]
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
    have hc1 := diff_comp_coord1 (pt := pt) Real.differentiable_cos.differentiableAt
    have hs1 := diff_comp_coord1 (pt := pt) Real.differentiable_sin.differentiableAt
    have hth0 := diff_comp_coord0 (pt := pt) differentiable_tanh_self.differentiableAt
    have hch0 := diff_comp_coord0 (pt := pt) Real.differentiable_cosh.differentiableAt
    rw [partialY_vec3_of_diff (diff_mul_plane (diff_neg_plane hth0) hc1)
      (diff_mul_plane (diff_neg_plane hth0) hs1)
      (diff_div_plane (differentiableAt_const (-1 : ℝ)) hch0 hch),
      partialY_mul (diff_neg_plane hth0) hc1, partialY_mul (diff_neg_plane hth0) hs1,
      partialY_div (differentiableAt_const (-1 : ℝ)) hch0 hch, partialY_neg,
      partialY_comp_coord0 differentiable_tanh_self.differentiableAt,
      partialY_comp_coord0 Real.differentiable_cosh.differentiableAt,
      partialY_comp_coord1 (Real.hasDerivAt_cos (pt 1)),
      partialY_comp_coord1 (Real.hasDerivAt_sin (pt 1))]
    ext i; fin_cases i <;>
      simp [vec3, partialY_def, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
  H₀y_eq pt hpt := by
    have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
    have hf : DifferentiableAt ℝ (fun x : ℝ ↦ -(-1 / Real.sinh x) * Real.tanh x) (pt 0) :=
      ((differentiableAt_const (-1 : ℝ)).div
        Real.differentiable_sinh.differentiableAt hsh).neg.mul
        differentiable_tanh_self.differentiableAt
    rw [partialY_comp_coord0 hf, zero_mul]
  K₀x_eq pt hpt := by
    have hsh : Real.sinh (pt 0) ≠ 0 := ((Real.sinh_pos_iff (x := pt 0)).mpr hpt).ne'
    have hch : Real.cosh (pt 0) ≠ 0 := (Real.cosh_pos _).ne'
    have heq : (fun z : Plane2 ↦ -Real.sinh (z 0) * (1 / Real.cosh (z 0))) =
        fun z ↦ -Real.tanh (z 0) := by
      funext z; rw [Real.tanh_eq_sinh_div_cosh]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.tanh t) (-(1 / Real.cosh (pt 0) ^ 2)) (pt 0) :=
      (hasDerivAt_tanh_self (pt 0)).neg
    rw [heq, partialX_comp_coord0 hd, Real.tanh_eq_sinh_div_cosh]
    field_simp [hsh, hch]

theorem pseudosphereSurface_r_def :
    pseudosphereSurface.r = fun pt ↦ vec3 (Real.cos (pt 1) / Real.cosh (pt 0))
      (Real.sin (pt 1) / Real.cosh (pt 0)) (pt 0 - Real.tanh (pt 0)) := by rfl
theorem pseudosphereSurface_X_def :
    pseudosphereSurface.X = fun pt ↦ vec3 (-Real.cos (pt 1) / Real.cosh (pt 0))
      (-Real.sin (pt 1) / Real.cosh (pt 0)) (Real.tanh (pt 0)) := by rfl
theorem pseudosphereSurface_Y_def :
    pseudosphereSurface.Y =
      fun pt ↦ vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0 := by rfl
theorem pseudosphereSurface_A₁_def :
    pseudosphereSurface.A₁ = fun pt ↦ Real.tanh (pt 0) := by rfl
theorem pseudosphereSurface_A₂_def :
    pseudosphereSurface.A₂ = fun pt ↦ 1 / Real.cosh (pt 0) := by rfl
theorem pseudosphereSurface_p_def : pseudosphereSurface.p = fun _ ↦ 0 := by rfl
theorem pseudosphereSurface_q_def :
    pseudosphereSurface.q = fun pt ↦ -1 / Real.cosh (pt 0) := by rfl
theorem pseudosphereSurface_κ₁_def :
    pseudosphereSurface.κ₁ = fun pt ↦ -1 / Real.sinh (pt 0) := by rfl
theorem pseudosphereSurface_κ₂_def :
    pseudosphereSurface.κ₂ = fun pt ↦ Real.sinh (pt 0) := by rfl

@[simp] theorem pseudosphereSurface_r (pt : Plane2) :
    pseudosphereSurface.r pt = vec3 (Real.cos (pt 1) / Real.cosh (pt 0))
      (Real.sin (pt 1) / Real.cosh (pt 0)) (pt 0 - Real.tanh (pt 0)) := by rfl
@[simp] theorem pseudosphereSurface_X (pt : Plane2) :
    pseudosphereSurface.X pt = vec3 (-Real.cos (pt 1) / Real.cosh (pt 0))
      (-Real.sin (pt 1) / Real.cosh (pt 0)) (Real.tanh (pt 0)) := by rfl
@[simp] theorem pseudosphereSurface_Y (pt : Plane2) :
    pseudosphereSurface.Y pt = vec3 (-Real.sin (pt 1)) (Real.cos (pt 1)) 0 := by rfl
@[simp] theorem pseudosphereSurface_A₁ (pt : Plane2) :
    pseudosphereSurface.A₁ pt = Real.tanh (pt 0) := by rfl
@[simp] theorem pseudosphereSurface_A₂ (pt : Plane2) :
    pseudosphereSurface.A₂ pt = 1 / Real.cosh (pt 0) := by rfl
@[simp] theorem pseudosphereSurface_p (pt : Plane2) :
    pseudosphereSurface.p pt = 0 := by rfl
@[simp] theorem pseudosphereSurface_q (pt : Plane2) :
    pseudosphereSurface.q pt = -1 / Real.cosh (pt 0) := by rfl
@[simp] theorem pseudosphereSurface_κ₁ (pt : Plane2) :
    pseudosphereSurface.κ₁ pt = -1 / Real.sinh (pt 0) := by rfl
@[simp] theorem pseudosphereSurface_κ₂ (pt : Plane2) :
    pseudosphereSurface.κ₂ pt = Real.sinh (pt 0) := by rfl

theorem pseudosphereSurface_unitNormal {pt : Plane2} (hpt : 0 < pt 0) :
    ParametricSurface.unitNormal pseudosphereSurface.r pt =
      vec3 (-Real.tanh (pt 0) * Real.cos (pt 1))
        (-Real.tanh (pt 0) * Real.sin (pt 1)) (-1 / Real.cosh (pt 0)) := by
  rw [pseudosphereSurface_r_def]; exact pseudosphere_unitNormal hpt

end Papers.arxiv_2510_19284

end
