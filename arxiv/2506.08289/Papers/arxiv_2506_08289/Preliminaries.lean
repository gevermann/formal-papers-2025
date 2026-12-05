module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. F. C. Barboza, T. F. Cruz, R. B. Leal,
   "Stereographic Projections on Some Quadric Surfaces", arXiv:2506.08289 (v1),
   https://arxiv.org/abs/2506.08289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Preliminaries: Euclidean Coordinates, Spherical Projection, Curves, Surfaces, and Ellipses

Foundational definitions and analytic formulas on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` for the formalization of *Stereographic Projections on Some Quadric
Surfaces* (`arXiv:2506.08289v1`):

1. Coordinate constructors `vec2`, `vec3`, north-pole ray `northPoleLine`, and coordinate formulas
   for `EuclideanSpace.cross3`.
2. Classical stereographic projection of the sphere of radius `r > 0` from the north pole
   `(0, 0, r)` onto the plane `z = 0`, bridged to `Metric.sphere 0 1`.
3. Regular planar curves, `EuclideanGeometry.curveArcLength`, and signed curvature bridged to
   `EuclideanGeometry.planarSignedCurvature`.
4. Regular surfaces in `ℝ³` via smooth coordinate charts that are homeomorphisms onto open
   surface neighborhoods with nonvanishing coordinate cross product, bridged to
   `ParametricSurface.paramTangent`, `ParametricSurface.normalCross`, and
   `ParametricSurface.firstFundForm`.
5. Axis-aligned planar ellipses on `EuclideanGeometry.axisEllipse` and
   `EuclideanGeometry.axisEllipseBoundary`: intrinsic eccentricity, focus-directrix bridge,
   standard trigonometric parametrization, signed curvature, arc-length scaling, and Lebesgue area.

## Main declarations

* `Papers.arxiv_2506_08289.vec2`, `Papers.arxiv_2506_08289.vec3`,
  `Papers.arxiv_2506_08289.northPoleLine`, `Papers.arxiv_2506_08289.cross3_vec3`,
  `Papers.arxiv_2506_08289.cross3_ne_zero_iff_jacobian_minors`.
* `Papers.arxiv_2506_08289.sphereSet`, `Papers.arxiv_2506_08289.sphereProj`,
  `Papers.arxiv_2506_08289.sphereParam`,
  `Papers.arxiv_2506_08289.sphereSet_one_eq_metricSphere`.
* `Papers.arxiv_2506_08289.IsRegularPlaneCurve`,
  `Papers.arxiv_2506_08289.planarSignedCurvature_eq_coord`,
  `Papers.arxiv_2506_08289.curveArcLength_scale_of_norm_deriv`.
* `Papers.arxiv_2506_08289.IsRegularParametrization`,
  `Papers.arxiv_2506_08289.isRegularParametrization_iff_injective_fderiv`,
  `Papers.arxiv_2506_08289.isRegularParametrization_iff_firstFundForm_posDef`,
  `Papers.arxiv_2506_08289.IsRegularSurface`.
* `Papers.arxiv_2506_08289.ellipseEccentricity`, `Papers.arxiv_2506_08289.ellipseCurve`,
  `Papers.arxiv_2506_08289.ellipseCurve_surjOn_axisEllipseBoundary`,
  `Papers.arxiv_2506_08289.curveArcLength_ellipseCurve_pos`,
  `Papers.arxiv_2506_08289.planarSignedCurvature_ellipseCurve`,
  `Papers.arxiv_2506_08289.curveArcLength_ellipseCurve_scale`,
  `Papers.arxiv_2506_08289.ellipseArea`, `Papers.arxiv_2506_08289.volume_axisEllipse_zero`,
  `Papers.arxiv_2506_08289.axisEllipseBoundary_zero_eq_focusDirectrixConic`.

## Source correspondence

* `projections.tex` (`arXiv:2506.08289`):
  - Section 1: `sphereSet`, `sphereNorthPole`, `sphereProj`,
    `sphereParam`, `sphereProj_sphereParam`, `sphereParam_sphereProj`, `northPoleLine`.
  - Section 2:
    * Definitions 1–2: `IsRegularPlaneCurve`.
    * Definition 3: `EuclideanGeometry.curveArcLength`.
    * Definition 4: `planarSignedCurvature_eq_coord`.
    * Definition 5 (`\label{definicao superficie}` & `\label{produto vetorial nao nulo}`):
      `partialU`, `partialV`, `IsRegularParametrization`, `IsRegularSurface`,
      `fderiv_apply_e1`, `fderiv_apply_e2`, `injective_fderiv_iff_cross3_ne_zero`,
      `cross3_ne_zero_iff_jacobian_minors`, `isRegularParametrization_iff_firstFundForm_posDef`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2506_08289

/-! ### Section 1: Euclidean Coordinate Constructors and 3D Cross Product -/

section EuclideanHelpers

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two Cartesian coordinates. -/
@[expose] noncomputable def vec2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

theorem vec2_def (u v : ℝ) : vec2 u v = WithLp.toLp 2 ![u, v] := rfl

@[simp]
theorem vec2_apply_zero (u v : ℝ) : vec2 u v 0 = u := rfl

@[simp]
theorem vec2_apply_one (u v : ℝ) : vec2 u v 1 = v := rfl

theorem vec2_eta (q : EuclideanSpace ℝ (Fin 2)) : vec2 (q 0) (q 1) = q := by
  ext i
  fin_cases i <;> rfl

theorem vec2_eq_iff {u₁ v₁ u₂ v₂ : ℝ} : vec2 u₁ v₁ = vec2 u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
  exact ⟨congr_arg (fun q ↦ q 0) h, congr_arg (fun q ↦ q 1) h⟩

theorem vec2_eq_smul_single (u v : ℝ) :
    vec2 u v = u • vec2 1 0 + v • vec2 0 1 := by
  ext i
  fin_cases i <;> simp [vec2_def]

theorem norm_vec2_sq (u v : ℝ) : ‖vec2 u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem norm_vec2 (u v : ℝ) : ‖vec2 u v‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

theorem contDiff_coord2 (i : Fin 2) :
    ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

theorem continuous_coord3 (i : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three Cartesian coordinates. -/
@[expose] noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

theorem vec3_eta (p : EuclideanSpace ℝ (Fin 3)) : vec3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

theorem vec3_eq_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩
  exact ⟨congr_arg (fun p ↦ p 0) h, congr_arg (fun p ↦ p 1) h, congr_arg (fun p ↦ p 2) h⟩

theorem vec3_eq_smul_single (x y z : ℝ) :
    vec3 x y z = x • vec3 1 0 0 + y • vec3 0 1 0 + z • vec3 0 0 1 := by
  ext i; fin_cases i <;> simp [vec3_def]

theorem hasDerivAt_vec2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (fun s ↦ vec2 (x s) (y s)) (vec2 x' y') t := by
  rw [show (fun s ↦ vec2 (x s) (y s)) = fun s ↦ x s • vec2 1 0 + y s • vec2 0 1 from
    funext fun s ↦ vec2_eq_smul_single _ _]
  convert (hx.smul_const (vec2 1 0)).add (hy.smul_const (vec2 0 1)) using 1
  exact vec2_eq_smul_single x' y'

theorem hasDerivAt_vec3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ vec3 (x s) (y s) (z s)) (vec3 x' y' z') t := by
  rw [show (fun s ↦ vec3 (x s) (y s) (z s)) =
      fun s ↦ x s • vec3 1 0 0 + y s • vec3 0 1 0 + z s • vec3 0 0 1 from
    funext fun s ↦ vec3_eq_smul_single _ _ _]
  convert ((hx.smul_const (vec3 1 0 0)).add (hy.smul_const (vec3 0 1 0))).add
    (hz.smul_const (vec3 0 0 1)) using 1
  exact vec3_eq_smul_single x' y' z'

theorem continuousOn_vec2 {α : Type*} [TopologicalSpace α] {x y : α → ℝ} {s : Set α}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) :
    ContinuousOn (fun a ↦ vec2 (x a) (y a)) s := by
  rw [show (fun a ↦ vec2 (x a) (y a)) = fun a ↦ x a • vec2 1 0 + y a • vec2 0 1 from
    funext fun a ↦ vec2_eq_smul_single _ _]
  exact (hx.smul continuousOn_const).add (hy.smul continuousOn_const)

theorem continuousOn_vec3 {α : Type*} [TopologicalSpace α] {x y z : α → ℝ} {s : Set α}
    (hx : ContinuousOn x s) (hy : ContinuousOn y s) (hz : ContinuousOn z s) :
    ContinuousOn (fun a ↦ vec3 (x a) (y a) (z a)) s := by
  rw [show (fun a ↦ vec3 (x a) (y a) (z a)) =
      fun a ↦ x a • vec3 1 0 0 + y a • vec3 0 1 0 + z a • vec3 0 0 1 from
    funext fun a ↦ vec3_eq_smul_single _ _ _]
  exact ((hx.smul continuousOn_const).add (hy.smul continuousOn_const)).add
    (hz.smul continuousOn_const)

theorem contDiffOn_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E → ℝ} {s : Set E} (hx : ContDiffOn ℝ ⊤ x s) (hy : ContDiffOn ℝ ⊤ y s)
    (hz : ContDiffOn ℝ ⊤ z s) : ContDiffOn ℝ ⊤ (fun a ↦ vec3 (x a) (y a) (z a)) s := by
  rw [show (fun a ↦ vec3 (x a) (y a) (z a)) =
      fun a ↦ x a • vec3 1 0 0 + y a • vec3 0 1 0 + z a • vec3 0 0 1 from
    funext fun a ↦ vec3_eq_smul_single _ _ _]
  exact ((hx.smul contDiffOn_const).add (hy.smul contDiffOn_const)).add
    (hz.smul contDiffOn_const)

/-- Coordinate evaluation of `EuclideanSpace.cross3` on `vec3` inputs. -/
theorem cross3_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    EuclideanSpace.cross3 (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) =
      vec3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := by
  rw [← vec3_eta (EuclideanSpace.cross3 _ _), vec3_eq_iff]
  exact ⟨EuclideanSpace.cross3_apply_zero _ _,
    EuclideanSpace.cross3_apply_one _ _, EuclideanSpace.cross3_apply_two _ _⟩

/-- The cross product `u × v` is nonzero iff at least one `2 × 2` minor is nonzero. -/
theorem cross3_ne_zero_iff_jacobian_minors (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.cross3 u v ≠ 0 ↔ (u 0 * v 1 - u 1 * v 0 ≠ 0) ∨
      (u 1 * v 2 - u 2 * v 1 ≠ 0) ∨ (u 0 * v 2 - u 2 * v 0 ≠ 0) := by
  have hz : (0 : EuclideanSpace ℝ (Fin 3)) = vec3 0 0 0 := by ext i; fin_cases i <;> rfl
  rw [ne_eq, ← vec3_eta (EuclideanSpace.cross3 u v), hz, vec3_eq_iff,
    EuclideanSpace.cross3_apply_zero, EuclideanSpace.cross3_apply_one,
    EuclideanSpace.cross3_apply_two]
  simp only [ne_eq, sub_eq_zero]
  rw [eq_comm (a := u.ofLp 2 * v.ofLp 0)]
  tauto

end EuclideanHelpers

/-! ### Section 2: Classical Spherical Stereographic Projection -/

section SphereStereographic

/-- The sphere `S²(r) = {(x, y, z) ∈ ℝ³ | x² + y² + z² = r²}` of radius `r`. -/
@[expose] def sphereSet (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2}

theorem sphereSet_def (r : ℝ) :
    sphereSet r = {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2} := rfl

/-- The unit sphere `sphereSet 1` coincides with `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem sphereSet_one_eq_metricSphere :
    sphereSet 1 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext p
  simp only [sphereSet_def, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
  rw [← sq_eq_sq₀ (norm_nonneg p) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- The north pole `N = (0, 0, r)` of `S²(r)`. -/
@[expose] noncomputable def sphereNorthPole (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 r

theorem sphereNorthPole_def (r : ℝ) : sphereNorthPole r = vec3 0 0 r := rfl

theorem sphereNorthPole_mem_sphereSet (r : ℝ) : sphereNorthPole r ∈ sphereSet r := by
  simp [sphereSet_def, sphereNorthPole_def]

/-- The affine line through `(0, 0, c)` and `(q₀, q₁, 0)` parametrized by
`t ↦ (t q₀, t q₁, (1 - t) c)`. -/
@[expose] noncomputable def northPoleLine (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (t * q 0) (t * q 1) ((1 - t) * c)

theorem northPoleLine_def (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    northPoleLine c q t = vec3 (t * q 0) (t * q 1) ((1 - t) * c) := rfl

/-- Stereographic projection `φ⁻¹ : S²(r) \ {N} → ℝ²` from the north pole `(0, 0, r)`. -/
@[expose] noncomputable def sphereProj (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (r * p 0 / (r - p 2)) (r * p 1 / (r - p 2))

theorem sphereProj_def (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphereProj r p = vec2 (r * p 0 / (r - p 2)) (r * p 1 / (r - p 2)) := rfl

/-- Inverse stereographic parametrization `φ : ℝ² → S²(r) \ {N}`. -/
@[expose] noncomputable def sphereParam (r : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let D := r ^ 2 + q 0 ^ 2 + q 1 ^ 2
  vec3 (2 * r ^ 2 * q 0 / D) (2 * r ^ 2 * q 1 / D) (r * (q 0 ^ 2 + q 1 ^ 2 - r ^ 2) / D)

theorem sphereParam_def (r : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sphereParam r q =
      vec3 (2 * r ^ 2 * q 0 / (r ^ 2 + q 0 ^ 2 + q 1 ^ 2))
        (2 * r ^ 2 * q 1 / (r ^ 2 + q 0 ^ 2 + q 1 ^ 2))
        (r * (q 0 ^ 2 + q 1 ^ 2 - r ^ 2) / (r ^ 2 + q 0 ^ 2 + q 1 ^ 2)) := rfl

theorem sphereParam_mem_sphereSet (r : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sphereParam r q ∈ sphereSet r := by
  by_cases hr : r = 0
  · simp [sphereSet_def, sphereParam_def, hr]
  · have hD : r ^ 2 + q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by positivity
    simp only [sphereSet_def, sphereParam_def, mem_ofPred_eq, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    field_simp [hD]
    ring

theorem sphereParam_ne_northPole {r : ℝ} (hr : r ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    sphereParam r q ≠ sphereNorthPole r := by
  intro h
  have hz := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  have hD : r ^ 2 + q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by positivity
  simp only [sphereParam_def, sphereNorthPole_def, vec3_apply_two] at hz
  rw [div_eq_iff hD] at hz
  have hcancel := mul_left_cancel₀ hr hz
  linarith [sq_pos_of_ne_zero hr]

theorem sphereProj_sphereParam {r : ℝ} (hr : r ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    sphereProj r (sphereParam r q) = q := by
  have hD : r ^ 2 + q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by positivity
  have hdiff : r - r * (q 0 ^ 2 + q 1 ^ 2 - r ^ 2) / (r ^ 2 + q 0 ^ 2 + q 1 ^ 2) =
      2 * r ^ 3 / (r ^ 2 + q 0 ^ 2 + q 1 ^ 2) := by
    field_simp [hD]
    ring
  rw [← vec2_eta q]
  simp only [sphereProj_def, sphereParam_def, vec2_apply_zero, vec2_apply_one, vec3_apply_zero,
    vec3_apply_one, vec3_apply_two, hdiff, vec2_eq_iff]
  constructor <;> · field_simp [hD, hr]

theorem sphereParam_sphereProj {r : ℝ} (hr : r ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ sphereSet r) (hne : p ≠ sphereNorthPole r) :
    sphereParam r (sphereProj r p) = p := by
  have hsub : r - p 2 ≠ 0 := by
    intro h0
    have hz : p 2 = r := by linarith
    have hxy : p 0 ^ 2 + p 1 ^ 2 = 0 := by
      have := hp
      simp only [sphereSet_def, mem_ofPred_eq, hz] at this
      linarith
    have hx : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    apply hne
    rw [← vec3_eta p, hx, hy, hz, sphereNorthPole_def]
  have hsq : p 0 ^ 2 + p 1 ^ 2 = (r - p 2) * (r + p 2) := by
    have := hp
    simp only [sphereSet_def, mem_ofPred_eq] at this
    linarith
  have hD : r ^ 2 + (r * p 0 / (r - p 2)) ^ 2 + (r * p 1 / (r - p 2)) ^ 2 =
      2 * r ^ 3 / (r - p 2) := by
    have h1 : (r * p 0 / (r - p 2)) ^ 2 + (r * p 1 / (r - p 2)) ^ 2 =
        r ^ 2 * (p 0 ^ 2 + p 1 ^ 2) / (r - p 2) ^ 2 := by
      field_simp [hsub]
    rw [add_assoc, h1, hsq]
    field_simp [hsub]
    ring
  have hnum : (r * p 0 / (r - p 2)) ^ 2 + (r * p 1 / (r - p 2)) ^ 2 - r ^ 2 =
      2 * r ^ 2 * p 2 / (r - p 2) := by
    have h1 : (r * p 0 / (r - p 2)) ^ 2 + (r * p 1 / (r - p 2)) ^ 2 =
        r ^ 2 * (p 0 ^ 2 + p 1 ^ 2) / (r - p 2) ^ 2 := by
      field_simp [hsub]
    rw [h1, hsq]
    field_simp [hsub]
    ring
  nth_rw 2 [← vec3_eta p]
  simp only [sphereParam_def, sphereProj_def, vec2_apply_zero, vec2_apply_one, vec3_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]
    field_simp [hsub, hr]
  · rw [hD]
    field_simp [hsub, hr]
  · rw [hD, hnum]
    field_simp [hsub, hr]

end SphereStereographic

/-! ### Section 3: Regular Planar Curves, Arc Length, and Signed Curvature -/

section PlanarCurves

/-- A parametrized differentiable curve `γ : ℝ → ℝ²` is regular on `I` when `γ` is differentiable
on `I` and `γ'(t) ≠ 0` for every `t ∈ I`. -/
@[expose] def IsRegularPlaneCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  DifferentiableOn ℝ γ I ∧ ∀ t ∈ I, deriv γ t ≠ 0

theorem isRegularPlaneCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    IsRegularPlaneCurve γ I ↔ DifferentiableOn ℝ γ I ∧ ∀ t ∈ I, deriv γ t ≠ 0 :=
  Iff.rfl

theorem curveArcLength_scale_of_norm_deriv {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h : ∀ s, ‖deriv γ₂ s‖ = c * ‖deriv γ₁ s‖) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength γ₂ t₀ t = c * EuclideanGeometry.curveArcLength γ₁ t₀ t := by
  simp only [EuclideanGeometry.curveArcLength_def, h, intervalIntegral.integral_const_mul]

/-- Explicit coordinate formula for `EuclideanGeometry.planarSignedCurvature`:
`k(t) = (x'(t) y''(t) - x''(t) y'(t)) / ((x'(t))² + (y'(t))²)^(3/2)`. -/
theorem planarSignedCurvature_eq_coord (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanGeometry.planarSignedCurvature γ t =
      (deriv γ t 0 * deriv (deriv γ) t 1 - deriv (deriv γ) t 0 * deriv γ t 1) /
        (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [EuclideanGeometry.planarSignedCurvature_def, EuclideanGeometry.planarCross_def,
    mul_comm (deriv (deriv γ) t 0) (deriv γ t 1)]
  congr 1
  have hnorm : ‖deriv γ t‖ = Real.sqrt (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hnorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

end PlanarCurves

/-! ### Section 4: Regular Surfaces in `ℝ³` -/

section RegularSurfaces

/-- Partial derivative `∂X/∂u` of `X : ℝ² → ℝ³` at `q = (u, v)`. -/
@[expose] noncomputable def partialU (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun u ↦ X (vec2 u (q 1))) (q 0)

theorem partialU_def (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2)) :
    partialU X q = deriv (fun u ↦ X (vec2 u (q 1))) (q 0) := rfl

/-- Partial derivative `∂X/∂v` of `X : ℝ² → ℝ³` at `q = (u, v)`. -/
@[expose] noncomputable def partialV (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun v ↦ X (vec2 (q 0) v)) (q 1)

theorem partialV_def (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2)) :
    partialV X q = deriv (fun v ↦ X (vec2 (q 0) v)) (q 1) := rfl

/-- A map `X : ℝ² → ℝ³` is a regular parametrization of `W ⊂ ℝ³` on `U ⊂ ℝ²` when `U` is open,
`X` is `C^∞` on `U`, `X` restricts to a homeomorphism `U ≃ₜ W`, and `(∂X/∂u × ∂X/∂v)(q) ≠ 0`
for all `q ∈ U`. -/
@[expose] def IsRegularParametrization (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (W : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen U ∧
  ContDiffOn ℝ ⊤ X U ∧
  MapsTo X U W ∧
  (∃ e : U ≃ₜ W, ∀ q : U, (e q : EuclideanSpace ℝ (Fin 3)) = X q) ∧
  ∀ q ∈ U, EuclideanSpace.cross3 (partialU X q) (partialV X q) ≠ 0

theorem isRegularParametrization_def (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (W : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRegularParametrization X U W ↔
      IsOpen U ∧ ContDiffOn ℝ ⊤ X U ∧ MapsTo X U W ∧
        (∃ e : U ≃ₜ W, ∀ q : U, (e q : EuclideanSpace ℝ (Fin 3)) = X q) ∧
        ∀ q ∈ U, EuclideanSpace.cross3 (partialU X q) (partialV X q) ≠ 0 :=
  Iff.rfl

/-- The differential `dX_q` maps `e₁ = (1, 0)` to `∂X/∂u(q)`. -/
theorem fderiv_apply_e1 {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    fderiv ℝ X q (vec2 1 0) = partialU X q := by
  have hX' : HasFDerivAt X (fderiv ℝ X q) (vec2 (q 0) (q 1)) := by
    simpa [vec2_eta] using hX.hasFDerivAt
  exact (hX'.comp_hasDerivAt (q 0)
    (hasDerivAt_vec2 (hasDerivAt_id (q 0)) (hasDerivAt_const (q 0) (q 1)))).deriv.symm

/-- The differential `dX_q` maps `e₂ = (0, 1)` to `∂X/∂v(q)`. -/
theorem fderiv_apply_e2 {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    fderiv ℝ X q (vec2 0 1) = partialV X q := by
  have hX' : HasFDerivAt X (fderiv ℝ X q) (vec2 (q 0) (q 1)) := by
    simpa [vec2_eta] using hX.hasFDerivAt
  exact (hX'.comp_hasDerivAt (q 1)
    (hasDerivAt_vec2 (hasDerivAt_const (q 1) (q 0)) (hasDerivAt_id (q 1)))).deriv.symm

/-- Bridge from `partialU X q` to `ParametricSurface.paramTangent X q 0`. -/
theorem partialU_eq_paramTangent {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    partialU X q = ParametricSurface.paramTangent X q 0 := by
  rw [ParametricSurface.paramTangent_def, ← fderiv_apply_e1 hX]
  congr 1
  ext i; fin_cases i <;> simp

/-- Bridge from `partialV X q` to `ParametricSurface.paramTangent X q 1`. -/
theorem partialV_eq_paramTangent {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    partialV X q = ParametricSurface.paramTangent X q 1 := by
  rw [ParametricSurface.paramTangent_def, ← fderiv_apply_e2 hX]
  congr 1
  ext i; fin_cases i <;> simp

/-- Bridge from `EuclideanSpace.cross3 (partialU X q) (partialV X q)` to
`ParametricSurface.normalCross X q`. -/
theorem cross3_partial_eq_normalCross {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    EuclideanSpace.cross3 (partialU X q) (partialV X q) = ParametricSurface.normalCross X q := by
  rw [partialU_eq_paramTangent hX, partialV_eq_paramTangent hX,
    EuclideanSpace.cross3_def, ParametricSurface.normalCross_def]

/-- For differentiable `X` at `q`, `dX_q` is injective iff `(∂X/∂u × ∂X/∂v)(q) ≠ 0`. -/
theorem injective_fderiv_iff_cross3_ne_zero
    {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 2)} (hX : DifferentiableAt ℝ X q) :
    Function.Injective (fderiv ℝ X q) ↔
      EuclideanSpace.cross3 (partialU X q) (partialV X q) ≠ 0 := by
  rw [ParametricSurface.injective_fderiv_iff_normalCross_ne_zero,
    cross3_partial_eq_normalCross hX]

/-- Equivalence between `IsRegularParametrization` and injectivity of the differential `dX_q`. -/
theorem isRegularParametrization_iff_injective_fderiv
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (W : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRegularParametrization X U W ↔ IsOpen U ∧ ContDiffOn ℝ ⊤ X U ∧ MapsTo X U W ∧
      (∃ e : U ≃ₜ W, ∀ q : U, (e q : EuclideanSpace ℝ (Fin 3)) = X q) ∧
      ∀ q ∈ U, Function.Injective (fderiv ℝ X q) := by
  rw [isRegularParametrization_def]
  exact and_congr_right fun hU ↦ and_congr_right fun hDiff ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ (injective_fderiv_iff_cross3_ne_zero
      ((hDiff.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq))).symm

/-- Equivalence between `IsRegularParametrization` and positive definiteness of
`ParametricSurface.firstFundForm X q` on `U`. -/
theorem isRegularParametrization_iff_firstFundForm_posDef
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (W : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRegularParametrization X U W ↔ IsOpen U ∧ ContDiffOn ℝ ⊤ X U ∧ MapsTo X U W ∧
      (∃ e : U ≃ₜ W, ∀ q : U, (e q : EuclideanSpace ℝ (Fin 3)) = X q) ∧
      ∀ q ∈ U, (ParametricSurface.firstFundForm X q).PosDef := by
  rw [isRegularParametrization_iff_injective_fderiv]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun q _ ↦
      (ParametricSurface.firstFundForm_posDef_iff X q).symm

/-- Every regular parametrization `X` has injective differential `dX_q` at each `q ∈ U`. -/
theorem isRegularParametrization_injective_fderiv
    {X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {W : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsRegularParametrization X U W) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ U) :
    Function.Injective (fderiv ℝ X q) :=
  ((isRegularParametrization_iff_injective_fderiv X U W).mp h).2.2.2.2 q hq

/-- A subset `S ⊂ ℝ³` is a regular surface when every `p ∈ S` admits an open neighborhood `V` in
`ℝ³` and a regular parametrization `X : U → V ∩ S`. -/
@[expose] def IsRegularSurface (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ S, ∃ (V : Set (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
    IsOpen V ∧ p ∈ V ∧ IsRegularParametrization X U (V ∩ S)

theorem isRegularSurface_def (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRegularSurface S ↔
      ∀ p ∈ S, ∃ (V : Set (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin 2)))
        (X : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
        IsOpen V ∧ p ∈ V ∧ IsRegularParametrization X U (V ∩ S) :=
  Iff.rfl

end RegularSurfaces

/-! ### Section 5: Axis-Aligned Planar Ellipses -/

section PlanarEllipses

/-- Coordinate membership characterization of `EuclideanGeometry.axisEllipseBoundary 0 A B`. -/
theorem mem_axisEllipseBoundary_zero_iff (A B : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ EuclideanGeometry.axisEllipseBoundary 0 A B ↔ (q 0 / A) ^ 2 + (q 1 / B) ^ 2 = 1 := by
  simp [EuclideanGeometry.mem_axisEllipseBoundary_iff, div_pow]

/-- Coordinate membership characterization of `EuclideanGeometry.axisEllipse 0 A B`. -/
theorem mem_axisEllipse_zero_iff (A B : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ EuclideanGeometry.axisEllipse 0 A B ↔ (q 0 / A) ^ 2 + (q 1 / B) ^ 2 ≤ 1 := by
  simp [EuclideanGeometry.mem_axisEllipse_iff, div_pow]

/-- The eccentricity `e = √(max(A, B)² - min(A, B)²) / max(A, B)` of an axis-aligned ellipse with
semi-axes `A, B`. -/
@[expose] noncomputable def ellipseEccentricity (A B : ℝ) : ℝ :=
  Real.sqrt (max A B ^ 2 - min A B ^ 2) / max A B

theorem ellipseEccentricity_def (A B : ℝ) :
    ellipseEccentricity A B = Real.sqrt (max A B ^ 2 - min A B ^ 2) / max A B := rfl

theorem ellipseEccentricity_of_ge {A B : ℝ} (h : B ≤ A) :
    ellipseEccentricity A B = Real.sqrt (A ^ 2 - B ^ 2) / A := by
  simp [ellipseEccentricity_def, max_eq_left h, min_eq_right h]

theorem ellipseEccentricity_of_le {A B : ℝ} (h : A ≤ B) :
    ellipseEccentricity A B = Real.sqrt (B ^ 2 - A ^ 2) / B := by
  simp [ellipseEccentricity_def, max_eq_right h, min_eq_left h]

theorem ellipseEccentricity_scale {A B s : ℝ} (hs : 0 < s) :
    ellipseEccentricity (s * A) (s * B) = ellipseEccentricity A B := by
  rw [ellipseEccentricity_def, ellipseEccentricity_def,
    ← mul_max_of_nonneg A B hs.le, ← mul_min_of_nonneg A B hs.le]
  have hsq : (s * max A B) ^ 2 - (s * min A B) ^ 2 = s ^ 2 * (max A B ^ 2 - min A B ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  by_cases hM : max A B = 0
  · simp [hM]
  · field_simp [hs.ne', hM]

/-- Focus-directrix characterization of `EuclideanGeometry.axisEllipseBoundary 0 A B` when
`0 < B < A`. -/
theorem axisEllipseBoundary_zero_eq_focusDirectrixConic {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    EuclideanGeometry.axisEllipseBoundary 0 A B =
      EuclideanGeometry.focusDirectrixConic
        ((ellipseEccentricity A B * A) • EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanGeometry.perpLine
          ((A / ellipseEccentricity A B) • EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (ellipseEccentricity A B) := by
  have hA : 0 < A := lt_trans hB hBA
  set u := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  set e := ellipseEccentricity A B
  have he_eq : e = Real.sqrt (A ^ 2 - B ^ 2) / A := ellipseEccentricity_of_ge hBA.le
  have hAB_sq : 0 < A ^ 2 - B ^ 2 := by nlinarith
  have he0 : 0 < e := by
    rw [he_eq]
    exact div_pos (Real.sqrt_pos.mpr hAB_sq) hA
  have he1 : e < 1 := by
    rw [he_eq, div_lt_one hA]
    have hlt : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 < A ^ 2 := by
      rw [Real.sq_sqrt hAB_sq.le]
      nlinarith [sq_pos_of_pos hB]
    nlinarith [Real.sqrt_nonneg (A ^ 2 - B ^ 2)]
  have hb_eq : A ^ 2 * (1 - e ^ 2) = B ^ 2 := by
    rw [he_eq, div_pow, Real.sq_sqrt hAB_sq.le]
    field_simp [hA.ne']
    ring
  have hrot : EuclideanGeometry.rot90 u = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [u, EuclideanSpace.basisFun_apply]
  ext Q
  have hfdc := EuclideanGeometry.mem_focusDirectrixConic_iff_ellipse
    (C := (0 : EuclideanSpace ℝ (Fin 2))) (Q := Q) hu hA he0 he1
  simp only [zero_add, sub_zero] at hfdc
  rw [mem_axisEllipseBoundary_zero_iff, hfdc, hrot, hb_eq, div_pow, div_pow]
  have hQ0 : ⟪Q, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ = Q 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.basisFun_apply]
  have hQ1 : ⟪Q, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ = Q 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.basisFun_apply]
  rw [hQ0, hQ1]

/-- Standard counterclockwise trigonometric parametrization `α(t) = (A cos t, B sin t)` of the
ellipse `x² / A² + y² / B² = 1`. -/
@[expose] noncomputable def ellipseCurve (A B t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (A * Real.cos t) (B * Real.sin t)

theorem ellipseCurve_def (A B t : ℝ) :
    ellipseCurve A B t = vec2 (A * Real.cos t) (B * Real.sin t) := rfl

theorem ellipseCurve_mem_axisEllipseBoundary {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (t : ℝ) :
    ellipseCurve A B t ∈ EuclideanGeometry.axisEllipseBoundary 0 A B := by
  rw [mem_axisEllipseBoundary_zero_iff, ellipseCurve_def, vec2_apply_zero, vec2_apply_one,
    mul_div_cancel_left₀ _ hA, mul_div_cancel_left₀ _ hB, Real.cos_sq_add_sin_sq]

theorem hasDerivAt_ellipseCurve (A B t : ℝ) :
    HasDerivAt (ellipseCurve A B) (vec2 (-A * Real.sin t) (B * Real.cos t)) t := by
  have hx : HasDerivAt (fun s ↦ A * Real.cos s) (-A * Real.sin t) t := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul A
  have hy : HasDerivAt (fun s ↦ B * Real.sin s) (B * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul B
  exact hasDerivAt_vec2 hx hy

theorem deriv_ellipseCurve (A B t : ℝ) :
    deriv (ellipseCurve A B) t = vec2 (-A * Real.sin t) (B * Real.cos t) :=
  (hasDerivAt_ellipseCurve A B t).deriv

theorem hasDerivAt_deriv_ellipseCurve (A B t : ℝ) :
    HasDerivAt (deriv (ellipseCurve A B)) (vec2 (-A * Real.cos t) (-B * Real.sin t)) t := by
  have heq : deriv (ellipseCurve A B) = fun s ↦ vec2 (-A * Real.sin s) (B * Real.cos s) :=
    funext (deriv_ellipseCurve A B)
  have hx : HasDerivAt (fun s ↦ -A * Real.sin s) (-A * Real.cos t) t := by
    simpa using (Real.hasDerivAt_sin t).const_mul (-A)
  have hy : HasDerivAt (fun s ↦ B * Real.cos s) (-B * Real.sin t) t := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul B
  rw [heq]
  exact hasDerivAt_vec2 hx hy

theorem deriv2_ellipseCurve (A B t : ℝ) :
    deriv (deriv (ellipseCurve A B)) t = vec2 (-A * Real.cos t) (-B * Real.sin t) :=
  (hasDerivAt_deriv_ellipseCurve A B t).deriv

theorem norm_deriv_ellipseCurve (A B t : ℝ) :
    ‖deriv (ellipseCurve A B) t‖ = Real.sqrt (A ^ 2 * Real.sin t ^ 2 + B ^ 2 * Real.cos t ^ 2) := by
  rw [deriv_ellipseCurve, norm_vec2]
  congr 1
  ring

theorem isRegularPlaneCurve_ellipseCurve {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    IsRegularPlaneCurve (ellipseCurve A B) univ := by
  refine ⟨fun t _ ↦ (hasDerivAt_ellipseCurve A B t).differentiableAt.differentiableWithinAt,
    fun t _ h0 ↦ ?_⟩
  have hsq : ‖deriv (ellipseCurve A B) t‖ ^ 2 = 0 := by simp [h0]
  rw [deriv_ellipseCurve, norm_vec2_sq] at hsq
  have hsum : A ^ 2 * Real.sin t ^ 2 + B ^ 2 * Real.cos t ^ 2 = 0 := by linarith
  have hsin : Real.sin t = 0 := by
    have : A ^ 2 * Real.sin t ^ 2 = 0 := by nlinarith [sq_nonneg (B * Real.cos t)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hA))
  have hcos : Real.cos t = 0 := by
    have : B ^ 2 * Real.cos t ^ 2 = 0 := by nlinarith [sq_nonneg (A * Real.sin t)]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hB))
  have h1 := Real.sin_sq_add_cos_sq t
  rw [hsin, hcos] at h1
  norm_num at h1

/-- Explicit signed curvature formula for `ellipseCurve A B`:
`k(t) = (A B) / (A² sin² t + B² cos² t)^(3/2)`. -/
theorem planarSignedCurvature_ellipseCurve (A B t : ℝ) :
    EuclideanGeometry.planarSignedCurvature (ellipseCurve A B) t =
      (A * B) / (A ^ 2 * Real.sin t ^ 2 + B ^ 2 * Real.cos t ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [planarSignedCurvature_eq_coord, deriv_ellipseCurve, deriv2_ellipseCurve]
  simp only [vec2_apply_zero, vec2_apply_one]
  have hnum : (-A * Real.sin t) * (-B * Real.sin t) - (-A * Real.cos t) * (B * Real.cos t) =
      A * B * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
  rw [hnum, Real.sin_sq_add_cos_sq, mul_one]
  congr 2
  ring

/-- Nonnegative scaling of both semi-axes scales arc length proportionally. -/
theorem curveArcLength_ellipseCurve_scale {A B s : ℝ} (hs : 0 ≤ s) (t₀ t : ℝ) :
    EuclideanGeometry.curveArcLength (ellipseCurve (s * A) (s * B)) t₀ t =
      s * EuclideanGeometry.curveArcLength (ellipseCurve A B) t₀ t := by
  have heq : ellipseCurve (s * A) (s * B) = fun τ ↦ s • ellipseCurve A B τ := by
    ext τ i
    fin_cases i <;> simp [ellipseCurve_def, mul_assoc]
  rw [heq, EuclideanGeometry.curveArcLength_smul hs]

/-- The Euclidean area `π A B` of an axis-aligned ellipse with semi-axes `A, B`. -/
@[expose] noncomputable def ellipseArea (A B : ℝ) : ℝ :=
  Real.pi * A * B

theorem ellipseArea_def (A B : ℝ) : ellipseArea A B = Real.pi * A * B := rfl

/-- The Lebesgue measure of the closed planar ellipse `EuclideanGeometry.axisEllipse 0 A B`
equals `π A B` for `A > 0`, `B > 0`. -/
theorem volume_axisEllipse_zero {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (MeasureTheory.volume (EuclideanGeometry.axisEllipse 0 A B)).toReal = ellipseArea A B := by
  rw [← MeasureTheory.measureReal_def, EuclideanGeometry.measureReal_axisEllipse 0 hA hB,
    ellipseArea_def]

/-- The arc length of `ellipseCurve A B` over `[t₀, t]` with `t₀ < t` is strictly positive
when `A ≠ 0` and `B ≠ 0`. -/
theorem curveArcLength_ellipseCurve_pos {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    {t₀ t : ℝ} (ht : t₀ < t) :
    0 < EuclideanGeometry.curveArcLength (ellipseCurve A B) t₀ t := by
  rw [EuclideanGeometry.curveArcLength_def, show (fun s ↦ ‖deriv (ellipseCurve A B) s‖) =
      fun s ↦ Real.sqrt (A ^ 2 * Real.sin s ^ 2 + B ^ 2 * Real.cos s ^ 2) from
    funext (norm_deriv_ellipseCurve A B)]
  have hcont : ContinuousOn
      (fun s ↦ Real.sqrt (A ^ 2 * Real.sin s ^ 2 + B ^ 2 * Real.cos s ^ 2)) (Icc t₀ t) :=
    ((continuous_const.mul (Real.continuous_sin.pow 2)).add
      (continuous_const.mul (Real.continuous_cos.pow 2))).sqrt.continuousOn
  have hpos : 0 < Real.sqrt (A ^ 2 * Real.sin t₀ ^ 2 + B ^ 2 * Real.cos t₀ ^ 2) := by
    rw [Real.sqrt_pos]
    have hm : 0 < min (A ^ 2) (B ^ 2) := lt_min (sq_pos_of_ne_zero hA) (sq_pos_of_ne_zero hB)
    nlinarith [min_le_left (A ^ 2) (B ^ 2), min_le_right (A ^ 2) (B ^ 2),
      sq_nonneg (Real.sin t₀), sq_nonneg (Real.cos t₀), Real.sin_sq_add_cos_sq t₀]
  exact intervalIntegral.integral_pos ht hcont (fun _ _ ↦ Real.sqrt_nonneg _)
    ⟨t₀, left_mem_Icc.mpr ht.le, hpos⟩

/-- The trigonometric parametrization `ellipseCurve A B` maps `[0, 2π]` surjectively onto
`EuclideanGeometry.axisEllipseBoundary 0 A B` when `A > 0` and `B > 0`. -/
theorem ellipseCurve_surjOn_axisEllipseBoundary {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Set.SurjOn (ellipseCurve A B) (Set.Icc 0 (2 * Real.pi))
      (EuclideanGeometry.axisEllipseBoundary 0 A B) := by
  intro q hq
  rw [mem_axisEllipseBoundary_zero_iff] at hq
  set u := q 0 / A; set v := q 1 / B; set θ := Real.arccos u
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (u - 1)]
  have hcos : Real.cos θ = u := Real.cos_arccos hu1 hu2
  have hsin : Real.sin θ = |v| := by
    rw [Real.sin_arccos, show (1 - u ^ 2 : ℝ) = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · refine ⟨θ, ⟨Real.arccos_nonneg u, by linarith [Real.arccos_le_pi u, Real.pi_pos]⟩, ?_⟩
    simp only [ellipseCurve_def, hcos, hsin, abs_of_nonneg hv, u, v,
      mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne', vec2_eta]
  · push Not at hv
    refine ⟨2 * Real.pi - θ, ⟨by linarith [Real.arccos_le_pi u, Real.pi_pos],
      by linarith [Real.arccos_nonneg u]⟩, ?_⟩
    simp only [ellipseCurve_def, Real.cos_two_pi_sub, Real.sin_two_pi_sub, hcos, hsin,
      abs_of_neg hv, neg_neg, u, v, mul_div_cancel₀ _ hA.ne', mul_div_cancel₀ _ hB.ne', vec2_eta]

/-- The image of `[0, 2π]` under `ellipseCurve A B` equals
`EuclideanGeometry.axisEllipseBoundary 0 A B` for `A, B > 0`. -/
theorem image_ellipseCurve_Icc {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ellipseCurve A B '' Set.Icc 0 (2 * Real.pi) =
      EuclideanGeometry.axisEllipseBoundary 0 A B :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun t _ ↦
    ellipseCurve_mem_axisEllipseBoundary hA.ne' hB.ne' t)
    (ellipseCurve_surjOn_axisEllipseBoundary hA hB)

end PlanarEllipses

end Papers.arxiv_2506_08289
