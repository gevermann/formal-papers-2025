module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12861.HyperbolicDilationHelices
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Boyadzhiev Curves and Complete `Theorem \ref{t31}` Characterization in `ℍ³`

Supplementary formalization for Subsection 3.1 (`Theorem \ref{t31}` and Boyadzhiev curves
`\eqref{h1}`) of Rafael López, *"A note on helices in the Euclidean space and in the hyperbolic
space"* (`arXiv:2507.12861v1`).

## Main declarations

* `Papers.arxiv_2507_12861.boyadzhievCurveEuclidean`, `Papers.arxiv_2507_12861.boyadzhievCurve`,
  and `Papers.arxiv_2507_12861.boyadzhievCurve_eq_reparam`: unparametrized Boyadzhiev curves
  `γ_{r,h}(t) = e^t (r cos t, r sin t, h)` (`r > 0`, `h > 0`) and their hyperbolic arc-length
  reparametrization (`\eqref{h1}`).
* `Papers.arxiv_2507_12861.boyadzhievAngle`, `cos_boyadzhievAngle`, `sin_boyadzhievAngle`,
  `boyadzhievCurve_eq_hypRotHelix`, `hypNorm_deriv_boyadzhievCurve`,
  `hypNorm_hypFieldVModel_boyadzhievCurve`, and `isHypGeneralHelixOn_boyadzhievCurve`:
  identification of `boyadzhievCurve r h` with `hypRotHelix h (r / h) (boyadzhievAngle r h)`.
* `Papers.arxiv_2507_12861.boyadzhievCurveEuclidean_mem_killingCylinder`,
  `Papers.arxiv_2507_12861.boyadzhievCurveEuclidean_constAngle_euclidean`, and
  `Papers.arxiv_2507_12861.isGeodesicInImplicitSurfaceOn_boyadzhievCurve`: cone containment,
  Euclidean constant-angle property, and geodesic property in `C_{r/h}`.
* `Papers.arxiv_2507_12861.hypAccel_boyadzhievCurve`, `hypCurvature_boyadzhievCurve`,
  `hypNormal_boyadzhievCurve`, `hypBinormal_boyadzhievCurve`, `hypTauB_boyadzhievCurve`,
  `hypTorsion_boyadzhievCurve`, and `boyadzhievCurve_axis_decomp`: explicit Frenet–Serret
  apparatus and axis decomposition for `boyadzhievCurve r h` (with third coordinate `r / h` in
  `∇_T T` and `N`).
* `Papers.arxiv_2507_12861.erratum_boyadzhiev_normal_counterexample`,
  `erratum_boyadzhiev_accel_counterexample`, `erratum_boyadzhiev_torsion_inner_counterexample`,
  and `erratum_hypFrenet_binormal_counterexample`: counterexamples to printed typos in
  `helix-space-for-arxiv.tex`.
* `Papers.arxiv_2507_12861.theorem_t31_full_iff` and
  `Papers.arxiv_2507_12861.exists_nondegenerate_boyadzhievCurve`: full bi-implication (`↔`)
  version of `theorem_t31_full` and unconditional non-degenerate Boyadzhiev curve witness.

## Source correspondence

* Subsection 3.1 (`\label{t31}` and lines 274–308, Boyadzhiev curves `\eqref{h1}`) of
  `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`).

## Formalization notes

* On line 208 of `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`), the third Frenet–Serret
  equation is printed as `∇_T B = -τ B` rather than `∇_T B = -τ N`
  (`erratum_hypFrenet_binormal_counterexample`).
* On lines 291 and 297, the third coordinate of `(-cos φ, -sin φ, 1)` in `∇_T T` and `N` for
  `γ_{r,h}` omits the factor `r / h` (`erratum_boyadzhiev_accel_counterexample` and
  `erratum_boyadzhiev_normal_counterexample`), and line 305 writes `τ = ⟨τ B, N⟩` instead of
  `τ = ⟨τ B, B⟩` (`erratum_boyadzhiev_torsion_inner_counterexample`).
-/

public section

open Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2507_12861

/-! ### Private Coordinate and Derivative Helpers -/

private lemma sqrt_one_add_div_sq' {r h : ℝ} (hh : 0 < h) :
    Real.sqrt (1 + (r / h) ^ 2) = Real.sqrt (r ^ 2 + h ^ 2) / h := by
  rw [show 1 + (r / h) ^ 2 = (r ^ 2 + h ^ 2) / h ^ 2 by field_simp [hh.ne']; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]

/-! ### Boyadzhiev Curves (`\eqref{h1}`, lines 274–308) -/

/-- Unparametrized Boyadzhiev curve (`Section 3.1`, line 275) in `ℍ³`:
`γ_{r,h}(t) = e^t (r cos t, r sin t, h)`. -/
def boyadzhievCurveEuclidean (r h t : ℝ) (hh : 0 < h) : H3 :=
  mkH3 (r * Real.exp t * Real.cos t) (r * Real.exp t * Real.sin t) (h * Real.exp t)
    (mul_pos hh (Real.exp_pos t))

/-- Definitional unfolding of `boyadzhievCurveEuclidean`. -/
theorem boyadzhievCurveEuclidean_def (r h t : ℝ) (hh : 0 < h) :
    boyadzhievCurveEuclidean r h t hh =
      mkH3 (r * Real.exp t * Real.cos t) (r * Real.exp t * Real.sin t) (h * Real.exp t)
        (mul_pos hh (Real.exp_pos t)) :=
  (rfl)

@[simp]
theorem coordX_boyadzhievCurveEuclidean (r h t : ℝ) (hh : 0 < h) :
    coordX (boyadzhievCurveEuclidean r h t hh) = r * Real.exp t * Real.cos t :=
  coordX_mkH3 _ _ _ _

@[simp]
theorem coordY_boyadzhievCurveEuclidean (r h t : ℝ) (hh : 0 < h) :
    coordY (boyadzhievCurveEuclidean r h t hh) = r * Real.exp t * Real.sin t :=
  coordY_mkH3 _ _ _ _

@[simp]
theorem coordZ_boyadzhievCurveEuclidean (r h t : ℝ) (hh : 0 < h) :
    coordZ (boyadzhievCurveEuclidean r h t hh) = h * Real.exp t :=
  coordZ_mkH3 _ _ _ _

/-- Arc-length parametrized Boyadzhiev curve (`\eqref{h1}`) in `ℍ³`:
`γ_{r,h}(s) = e^{φ(s)}(r cos φ(s), r sin φ(s), h)`, where `φ(s) = h s / √(2r² + h²)`. -/
def boyadzhievCurve (r h s : ℝ) (_hr : 0 < r) (hh : 0 < h) : H3 :=
  let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
  mkH3 (r * Real.exp φ * Real.cos φ) (r * Real.exp φ * Real.sin φ) (h * Real.exp φ)
    (mul_pos hh (Real.exp_pos _))

/-- Definitional unfolding of `boyadzhievCurve`. -/
theorem boyadzhievCurve_def (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    boyadzhievCurve r h s hr hh =
      let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
      mkH3 (r * Real.exp φ * Real.cos φ) (r * Real.exp φ * Real.sin φ) (h * Real.exp φ)
        (mul_pos hh (Real.exp_pos _)) :=
  (rfl)

@[simp]
theorem coordX_boyadzhievCurve (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    coordX (boyadzhievCurve r h s hr hh) =
      r * Real.exp (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) *
        Real.cos (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) :=
  coordX_mkH3 _ _ _ _

@[simp]
theorem coordY_boyadzhievCurve (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    coordY (boyadzhievCurve r h s hr hh) =
      r * Real.exp (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) *
        Real.sin (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) :=
  coordY_mkH3 _ _ _ _

@[simp]
theorem coordZ_boyadzhievCurve (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    coordZ (boyadzhievCurve r h s hr hh) =
      h * Real.exp (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) :=
  coordZ_mkH3 _ _ _ _

/-- Hyperbolic arc-length reparametrization relating `boyadzhievCurve` to
`boyadzhievCurveEuclidean` (`\eqref{h1}`, lines 278–280). -/
theorem boyadzhievCurve_eq_reparam (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    boyadzhievCurve r h s hr hh =
      boyadzhievCurveEuclidean r h (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) hh :=
  (rfl)

/-- Constant angle `θ` between `boyadzhievCurve r h` and `V = x ∂_x + y ∂_y + z ∂_z`. -/
def boyadzhievAngle (r h : ℝ) : ℝ :=
  Real.arccos (Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2))

/-- Definitional unfolding of `boyadzhievAngle`. -/
theorem boyadzhievAngle_def (r h : ℝ) :
    boyadzhievAngle r h =
      Real.arccos (Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2)) :=
  (rfl)

theorem cos_boyadzhievAngle (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    Real.cos (boyadzhievAngle r h) = Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
  have hle : Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hr])
  have hnonneg : 0 ≤ Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.cos_arccos (by linarith) hle

theorem sin_boyadzhievAngle (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    Real.sin (boyadzhievAngle r h) = r / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hnonneg : 0 ≤ Real.sin (boyadzhievAngle r h) :=
    Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsq : Real.sin (boyadzhievAngle r h) ^ 2 = (r / Real.sqrt (2 * r ^ 2 + h ^ 2)) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq (boyadzhievAngle r h)
    rw [cos_boyadzhievAngle r h hr hh, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le] at hcs
    rw [div_pow, Real.sq_sqrt h2.le]; field_simp [h2.ne'] at hcs ⊢; linarith
  exact (sq_eq_sq₀ hnonneg (div_nonneg hr.le (Real.sqrt_nonneg _))).mp hsq

/-- Exact identification of `boyadzhievCurve r h` with
`hypRotHelix h (r / h) (boyadzhievAngle r h)`. -/
theorem boyadzhievCurve_eq_hypRotHelix (r h s : ℝ) (hr : 0 < r) (hh : 0 < h) :
    boyadzhievCurve r h s hr hh =
      hypRotHelix h (r / h) (boyadzhievAngle r h) s hh (div_pos hr hh) := by
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have harg1 : Real.cos (boyadzhievAngle r h) / Real.sqrt (1 + (r / h) ^ 2) * s =
      h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
    rw [cos_boyadzhievAngle r h hr hh, sqrt_one_add_div_sq' hh]
    field_simp [hh.ne', (Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']
  have harg2 : s * Real.sin (boyadzhievAngle r h) / (r / h) =
      h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
    rw [sin_boyadzhievAngle r h hr hh]; field_simp [hr.ne', hh.ne', (Real.sqrt_pos.mpr h2).ne']
  apply ext_h3 <;>
    simp only [coordX_boyadzhievCurve, coordY_boyadzhievCurve, coordZ_boyadzhievCurve,
      coordX_hypRotHelix, coordY_hypRotHelix, coordZ_hypRotHelix, harg1, harg2] <;>
    field_simp [hh.ne']

/-- `boyadzhievCurve r h` is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    hypNorm (boyadzhievCurve r h s hr hh)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ boyadzhievCurve r h t hr hh)) s) = 1 := by
  have heq := funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh)
  rw [boyadzhievCurve_eq_hypRotHelix, heq]
  exact hypNorm_deriv_hypRotHelix h (r / h) (boyadzhievAngle r h) hh (div_pos hr hh) s

/-- Along `boyadzhievCurve r h`, `|V| = √(r² + h²) / h` (`Section 3.1`, line 285). -/
theorem hypNorm_hypFieldVModel_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    hypNorm (boyadzhievCurve r h s hr hh) (hypFieldVModel (boyadzhievCurve r h s hr hh)) =
      Real.sqrt (r ^ 2 + h ^ 2) / h := by
  rw [boyadzhievCurve_eq_hypRotHelix, hypRotHelix_eq_general,
    hypNorm_hypFieldVModel_hypRotHelixGeneral, sqrt_one_add_div_sq' hh]

/-- `boyadzhievCurve r h` is a general helix on `Set.univ` with axis `V` and angle
`boyadzhievAngle r h`. -/
theorem isHypGeneralHelixOn_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    IsHypGeneralHelixOn (fun s ↦ boyadzhievCurve r h s hr hh) hypFieldVModel Set.univ
      (boyadzhievAngle r h) := by
  rw [funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh)]
  exact isHypGeneralHelixOn_hypRotHelix h (r / h) (boyadzhievAngle r h) hh (div_pos hr hh)

/-- Hyperbolic curvature `κ = 2 r √(r² + h²) / (2r² + h²)` (`Section 3.1`, line 295) of
`boyadzhievCurve r h`. -/
theorem hypCurvature_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    hypCurvature (fun t ↦ boyadzhievCurve r h t hr hh) s =
      2 * r * Real.sqrt (r ^ 2 + h ^ 2) / (2 * r ^ 2 + h ^ 2) := by
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  rw [funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh), hypCurvature_hypRotHelix,
    sin_boyadzhievAngle r h hr hh, sqrt_one_add_div_sq' hh]
  simp only [div_pow, Real.sq_sqrt h2.le]
  field_simp [hr.ne', hh.ne', (Real.sqrt_pos.mpr h1).ne', h2.ne']; rw [Real.sq_sqrt h1.le]; ring

/-- Hyperbolic torsion `τ = h² / (2r² + h²)` (`Section 3.1`, line 306) of
`boyadzhievCurve r h`. -/
theorem hypTorsion_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    hypTorsion (fun t ↦ boyadzhievCurve r h t hr hh) s = h ^ 2 / (2 * r ^ 2 + h ^ 2) := by
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  rw [funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh), hypTorsion_hypRotHelix,
    sin_boyadzhievAngle r h hr hh, cos_boyadzhievAngle r h hr hh, sqrt_one_add_div_sq' hh]
  field_simp [hr.ne', hh.ne', (Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']
  rw [show r ^ 2 * 2 + h ^ 2 = 2 * r ^ 2 + h ^ 2 by ring, Real.sq_sqrt h2.le]

/-- Axis decomposition `V / |V| = cos θ T + sin θ B` (`Section 3.1`, line 308) for
`boyadzhievCurve r h`. -/
theorem boyadzhievCurve_axis_decomp (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ boyadzhievCurve r h t hr hh
    let θ := boyadzhievAngle r h
    (h / Real.sqrt (r ^ 2 + h ^ 2)) • hypFieldVModel (γ s) =
      Real.cos θ • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s + Real.sin θ • hypBinormal γ s := by
  dsimp only
  have heq := funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh)
  rw [boyadzhievCurve_eq_hypRotHelix, heq,
    ← show (Real.sqrt (1 + (r / h) ^ 2))⁻¹ = h / Real.sqrt (r ^ 2 + h ^ 2) by
      rw [sqrt_one_add_div_sq' hh, inv_div]]
  exact hypRotHelix_axis_decomp h (r / h) (boyadzhievAngle r h) hh (div_pos hr hh) s

/-- `boyadzhievCurve r h` is a geodesic in the Killing cylinder `C_{r/h}`. -/
theorem isGeodesicInImplicitSurfaceOn_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    IsGeodesicInImplicitSurfaceOn (fun s ↦ boyadzhievCurve r h s hr hh)
      (hypKillingCylinderFn (r / h)) Set.univ := by
  rw [funext (boyadzhievCurve_eq_hypRotHelix r h · hr hh)]
  exact isGeodesicInImplicitSurfaceOn_hypRotHelix h (r / h) (boyadzhievAngle r h) hh (div_pos hr hh)

private lemma coe_boyadzhievCurveEuclidean (r h t : ℝ) (hh : 0 < h) :
    (boyadzhievCurveEuclidean r h t hh : ModelH3) =
      mkModel (r * Real.exp t * Real.cos t) (r * Real.exp t * Real.sin t) (h * Real.exp t) := by
  rw [boyadzhievCurveEuclidean_def, coe_mkH3]

private lemma hasDerivAt_mkModel' {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ s : ℝ}
    (h₀ : HasDerivAt f₀ a₀ s) (h₁ : HasDerivAt f₁ a₁ s) (h₂ : HasDerivAt f₂ a₂ s) :
    HasDerivAt (fun t ↦ mkModel (f₀ t) (f₁ t) (f₂ t)) (mkModel a₀ a₁ a₂) s := by
  have hsum := ((h₀.smul_const e1Model).add (h₁.smul_const e2Model)).add (h₂.smul_const e3Model)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · apply ext_model <;> simp
  · apply ext_model <;> simp

private lemma hasDerivAt_boyadzhiev_terms (k s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (k * t)) (k * Real.exp (k * s)) s ∧
      HasDerivAt (fun t ↦ Real.exp (k * t) * Real.cos (k * t))
        (k * Real.exp (k * s) * (Real.cos (k * s) - Real.sin (k * s))) s ∧
      HasDerivAt (fun t ↦ Real.exp (k * t) * Real.sin (k * t))
        (k * Real.exp (k * s) * (Real.sin (k * s) + Real.cos (k * s))) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  have hexp : HasDerivAt (fun t ↦ Real.exp (k * t)) (k * Real.exp (k * s)) s :=
    (((Real.hasDerivAt_exp (k * s)).comp s hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t ↦ Real.cos (k * t)) (-k * Real.sin (k * s)) s :=
    (((Real.hasDerivAt_cos (k * s)).comp s hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (k * t)) (k * Real.cos (k * s)) s :=
    (((Real.hasDerivAt_sin (k * s)).comp s hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  exact ⟨hexp, (hexp.mul hcos).congr_deriv (by ring), (hexp.mul hsin).congr_deriv (by ring)⟩

/-! ### Euclidean Cone and Constant-Angle Properties of Boyadzhiev Curves -/

/-- Every unparametrized Boyadzhiev curve `γ_{r,h}(t) = e^t (r cos t, r sin t, h)` (`r > 0`,
`h > 0`) lies on the Killing cylinder (Euclidean cone) `C_{r/h}` (`Section 3.1`, line 276). -/
theorem boyadzhievCurveEuclidean_mem_killingCylinder (r h t : ℝ) (_hr : 0 < r) (hh : 0 < h) :
    boyadzhievCurveEuclidean r h t hh ∈ hypKillingCylinder (r / h) := by
  simp only [mem_hypKillingCylinder_iff, coordX_boyadzhievCurveEuclidean,
    coordY_boyadzhievCurveEuclidean, coordZ_boyadzhievCurveEuclidean]
  field_simp [hh.ne']
  linear_combination r ^ 2 * Real.exp t ^ 2 * Real.cos_sq_add_sin_sq t

/-- In Euclidean `ℝ³`, the tangent vector `γ'_{r,h}(t)` of the unparametrized Boyadzhiev curve
makes a constant angle with the position vector `γ_{r,h}(t)`, with cosine
`√(r² + h²) / √(2r² + h²)` (`Section 3.1`, lines 274–276). -/
theorem boyadzhievCurveEuclidean_constAngle_euclidean (r h t : ℝ) (_hr : 0 < r) (hh : 0 < h) :
    ⟪deriv (TauCeti.UpperHalfSpace.coe ∘ (fun u ↦ boyadzhievCurveEuclidean r h u hh)) t,
        (boyadzhievCurveEuclidean r h t hh : ModelH3)⟫ =
      ‖deriv (TauCeti.UpperHalfSpace.coe ∘ (fun u ↦ boyadzhievCurveEuclidean r h u hh)) t‖ *
        ‖(boyadzhievCurveEuclidean r h t hh : ModelH3)‖ *
        (Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2)) := by
  have hd : deriv (TauCeti.UpperHalfSpace.coe ∘ (fun u ↦ boyadzhievCurveEuclidean r h u hh)) t =
      mkModel (r * Real.exp t * (Real.cos t - Real.sin t))
        (r * Real.exp t * (Real.sin t + Real.cos t)) (h * Real.exp t) := by
    have hcoe : TauCeti.UpperHalfSpace.coe ∘ (fun u ↦ boyadzhievCurveEuclidean r h u hh) =
        fun u ↦ mkModel (r * (Real.exp (1 * u) * Real.cos (1 * u)))
          (r * (Real.exp (1 * u) * Real.sin (1 * u))) (h * Real.exp (1 * u)) := by
      ext u; rw [Function.comp_apply, coe_boyadzhievCurveEuclidean]; congr 1 <;> simp [mul_assoc]
    rw [hcoe]
    obtain ⟨hexp, hcos, hsin⟩ := hasDerivAt_boyadzhiev_terms 1 t
    refine (hasDerivAt_mkModel' (hcos.const_mul r) (hsin.const_mul r)
      (hexp.const_mul h)).deriv.trans ?_
    congr 1 <;> simp <;> ring
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hs2 : Real.sqrt (2 * r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hcs := Real.cos_sq_add_sin_sq t
  have hnorm_d :
      ‖deriv (TauCeti.UpperHalfSpace.coe ∘ (fun u ↦ boyadzhievCurveEuclidean r h u hh)) t‖ =
        Real.exp t * Real.sqrt (2 * r ^ 2 + h ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, hd, inner_mkModel, mul_pow, Real.sq_sqrt h2.le]
    linear_combination 2 * r ^ 2 * Real.exp t ^ 2 * hcs
  have hnorm_p :
      ‖(boyadzhievCurveEuclidean r h t hh : ModelH3)‖ =
        Real.exp t * Real.sqrt (r ^ 2 + h ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq, coe_boyadzhievCurveEuclidean r h t hh, inner_mkModel,
      mul_pow, Real.sq_sqrt h1.le]
    linear_combination r ^ 2 * Real.exp t ^ 2 * hcs
  rw [hnorm_d, hnorm_p, hd, coe_boyadzhievCurveEuclidean r h t hh, inner_mkModel]
  have hprod :
      Real.exp t * Real.sqrt (2 * r ^ 2 + h ^ 2) * (Real.exp t * Real.sqrt (r ^ 2 + h ^ 2)) *
        (Real.sqrt (r ^ 2 + h ^ 2) / Real.sqrt (2 * r ^ 2 + h ^ 2)) =
      Real.exp t ^ 2 * (r ^ 2 + h ^ 2) := by
    field_simp [hs2]
    rw [Real.sq_sqrt h1.le]
  rw [hprod]
  linear_combination r ^ 2 * Real.exp t ^ 2 * hcs

/-! ### Covariant Acceleration, Frenet Frame, and Counterexamples -/

private lemma deriv_coe_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ boyadzhievCurve r h t hr hh)) s =
      let k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
      mkModel
        (r * (k * Real.exp (k * s) * (Real.cos (k * s) - Real.sin (k * s))))
        (r * (k * Real.exp (k * s) * (Real.sin (k * s) + Real.cos (k * s))))
        (h * (k * Real.exp (k * s))) := by
  dsimp only
  set k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ boyadzhievCurve r h t hr hh) =
      fun t ↦ mkModel (r * (Real.exp (k * t) * Real.cos (k * t)))
        (r * (Real.exp (k * t) * Real.sin (k * t))) (h * Real.exp (k * t)) := by
    ext t
    rw [Function.comp_apply, boyadzhievCurve_def, coe_mkH3,
      show h * t / Real.sqrt (2 * r ^ 2 + h ^ 2) = k * t by simp only [k]; ring]
    congr 1 <;> ring
  rw [hcoe]
  obtain ⟨hexp, hcos, hsin⟩ := hasDerivAt_boyadzhiev_terms k s
  exact (hasDerivAt_mkModel' (hcos.const_mul r) (hsin.const_mul r) (hexp.const_mul h)).deriv

private lemma second_deriv_coe_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ boyadzhievCurve r h t hr hh))) s =
      let k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
      mkModel
        (-2 * r * k ^ 2 * Real.exp (k * s) * Real.sin (k * s))
        (2 * r * k ^ 2 * Real.exp (k * s) * Real.cos (k * s))
        (h * k ^ 2 * Real.exp (k * s)) := by
  dsimp only
  set k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
  have hd1 : deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ boyadzhievCurve r h t hr hh)) =
      fun t ↦ mkModel
        (r * k * (Real.exp (k * t) * Real.cos (k * t) - Real.exp (k * t) * Real.sin (k * t)))
        (r * k * (Real.exp (k * t) * Real.sin (k * t) + Real.exp (k * t) * Real.cos (k * t)))
        (h * k * Real.exp (k * t)) := by
    ext t; rw [deriv_coe_boyadzhievCurve]; dsimp only [k]; congr 1 <;> ring
  rw [hd1]
  obtain ⟨hexp, hcos, hsin⟩ := hasDerivAt_boyadzhiev_terms k s
  exact (hasDerivAt_mkModel'
    (((hcos.sub hsin).const_mul (r * k)).congr_deriv (by ring))
    (((hsin.add hcos).const_mul (r * k)).congr_deriv (by ring))
    ((hexp.const_mul (h * k)).congr_deriv (by ring))).deriv

private lemma deriv_coordZ_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    deriv (coordZ ∘ (fun t ↦ boyadzhievCurve r h t hr hh)) s =
      let k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
      h * k * Real.exp (k * s) := by
  dsimp only
  set k := h / Real.sqrt (2 * r ^ 2 + h ^ 2)
  have hz : coordZ ∘ (fun t ↦ boyadzhievCurve r h t hr hh) = fun t ↦ h * Real.exp (k * t) := by
    ext t
    rw [Function.comp_apply, coordZ_boyadzhievCurve,
      show h * t / Real.sqrt (2 * r ^ 2 + h ^ 2) = k * t by simp only [k]; ring]
  rw [hz]
  exact ((hasDerivAt_boyadzhiev_terms k s).1.const_mul h).deriv.trans (by ring)

/-- Hyperbolic covariant acceleration `∇_T T` of the arc-length-parametrized Boyadzhiev curve
`boyadzhievCurve r h` (`Section 3.1`, line 291, with third coordinate corrected to `r / h`). -/
theorem hypAccel_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
    hypAccel (fun t ↦ boyadzhievCurve r h t hr hh) s =
      (Real.exp φ * (2 * h ^ 2 * r) / (2 * r ^ 2 + h ^ 2)) •
        mkModel (-Real.cos φ) (-Real.sin φ) (r / h) := by
  dsimp only
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hs2 : Real.sqrt (2 * r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  rw [hypAccel_def, hypCovDerivAlong_def, second_deriv_coe_boyadzhievCurve,
    deriv_coe_boyadzhievCurve, deriv_coordZ_boyadzhievCurve, coordZ_boyadzhievCurve,
    inner_mkModel]
  dsimp only
  have harg : h / Real.sqrt (2 * r ^ 2 + h ^ 2) * s = h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
    ring
  rw [harg]
  generalize h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) = φ
  apply ext_model <;>
    simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, WithLp.sub_fst, WithLp.sub_snd,
      PiLp.sub_apply, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel, fst_e3Model_zero, fst_e3Model_one,
      snd_e3Model]
  · field_simp [hh.ne', hs2, h2.ne']
    rw [Real.sq_sqrt h2.le]
    ring
  · field_simp [hh.ne', hs2, h2.ne']
    rw [Real.sq_sqrt h2.le]
    ring
  · field_simp [hh.ne', hs2, h2.ne']
    rw [Real.sq_sqrt h2.le]
    linear_combination (2 * r ^ 2 * h ^ 2 + 4 * r ^ 4) * Real.cos_sq_add_sin_sq φ

/-- Hyperbolic principal normal vector `N` of the arc-length-parametrized Boyadzhiev curve
`boyadzhievCurve r h` (`Section 3.1`, line 297, with third coordinate corrected to `r / h`). -/
theorem hypNormal_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
    hypNormal (fun t ↦ boyadzhievCurve r h t hr hh) s =
      (Real.exp φ * h ^ 2 / Real.sqrt (r ^ 2 + h ^ 2)) •
        mkModel (-Real.cos φ) (-Real.sin φ) (r / h) := by
  dsimp only
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hs1 : Real.sqrt (r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [hypNormal_def, hypCurvature_boyadzhievCurve, hypAccel_boyadzhievCurve, smul_smul]
  congr 1
  field_simp [hr.ne', hh.ne', hs1, h2.ne']

/-- Hyperbolic binormal vector `B` of the arc-length-parametrized Boyadzhiev curve
`boyadzhievCurve r h` (`Section 3.1`, lines 298–303). -/
theorem hypBinormal_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
    hypBinormal (fun t ↦ boyadzhievCurve r h t hr hh) s =
      (h * Real.exp φ / (Real.sqrt (r ^ 2 + h ^ 2) * Real.sqrt (2 * r ^ 2 + h ^ 2))) •
        mkModel ((h ^ 2 + r ^ 2) * Real.sin φ + r ^ 2 * Real.cos φ)
          (-(h ^ 2 + r ^ 2) * Real.cos φ + r ^ 2 * Real.sin φ) (h * r) := by
  dsimp only
  have h1 : 0 < r ^ 2 + h ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hs1 : Real.sqrt (r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (2 * r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  rw [hypBinormal_def, hypCross_def, deriv_coe_boyadzhievCurve, hypNormal_boyadzhievCurve,
    coordZ_boyadzhievCurve]
  dsimp only
  have harg : h / Real.sqrt (2 * r ^ 2 + h ^ 2) * s = h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) := by
    ring
  rw [harg]
  generalize h * s / Real.sqrt (2 * r ^ 2 + h ^ 2) = φ
  apply ext_model <;>
    simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel]
  · field_simp [hh.ne', hs1, hs2, Real.exp_ne_zero]
    ring
  · field_simp [hh.ne', hs1, hs2, Real.exp_ne_zero]
    ring
  · field_simp [hh.ne', hs1, hs2, Real.exp_ne_zero]
    linear_combination Real.cos_sq_add_sin_sq φ

/-- Explicit formula for `τ B = ∇_T N + κ T` along `boyadzhievCurve r h`
(`Section 3.1`, lines 301–302). -/
theorem hypTauB_boyadzhievCurve (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ boyadzhievCurve r h t hr hh
    let φ := h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)
    hypCovDerivAlong γ (hypNormal γ) s +
        hypCurvature γ s • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s =
      (h ^ 3 * Real.exp φ /
          (Real.sqrt (h ^ 2 + r ^ 2) * (h ^ 2 + 2 * r ^ 2) ^ ((3 : ℝ) / 2))) •
        mkModel ((h ^ 2 + r ^ 2) * Real.sin φ + r ^ 2 * Real.cos φ)
          (-(h ^ 2 + r ^ 2) * Real.cos φ + r ^ 2 * Real.sin φ) (h * r) ∧
      hypTorsion γ s • hypBinormal γ s =
        (h ^ 3 * Real.exp φ /
            (Real.sqrt (h ^ 2 + r ^ 2) * (h ^ 2 + 2 * r ^ 2) ^ ((3 : ℝ) / 2))) •
          mkModel ((h ^ 2 + r ^ 2) * Real.sin φ + r ^ 2 * Real.cos φ)
            (-(h ^ 2 + r ^ 2) * Real.cos φ + r ^ 2 * Real.sin φ) (h * r) := by
  dsimp only
  let γ : ℝ → H3 := fun t ↦ boyadzhievCurve r h t hr hh
  have h1 : 0 < h ^ 2 + r ^ 2 := by positivity
  have h2 : 0 < 2 * r ^ 2 + h ^ 2 := by positivity
  have hs1 : Real.sqrt (h ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (2 * r ^ 2 + h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have htauB : hypTorsion γ s • hypBinormal γ s =
      (h ^ 3 * Real.exp (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) /
          (Real.sqrt (h ^ 2 + r ^ 2) * (h ^ 2 + 2 * r ^ 2) ^ ((3 : ℝ) / 2))) •
        mkModel
          ((h ^ 2 + r ^ 2) * Real.sin (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) +
            r ^ 2 * Real.cos (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)))
          (-(h ^ 2 + r ^ 2) * Real.cos (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)) +
            r ^ 2 * Real.sin (h * s / Real.sqrt (2 * r ^ 2 + h ^ 2)))
          (h * r) := by
    dsimp only [γ]
    rw [hypTorsion_boyadzhievCurve, hypBinormal_boyadzhievCurve, smul_smul]
    congr 1
    rw [show r ^ 2 + h ^ 2 = h ^ 2 + r ^ 2 by ring,
      show h ^ 2 + 2 * r ^ 2 = 2 * r ^ 2 + h ^ 2 by ring,
      show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
      Real.rpow_add h2, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [hs1, hs2, h2.ne']
  refine ⟨?_, htauB⟩
  have hγ3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ := by
    have heq : γ = fun t ↦ hypRotHelixGeneral h (r / h) (boyadzhievAngle r h) 0 1 t
        hh (div_pos hr hh) :=
      funext fun t ↦ (boyadzhievCurve_eq_hypRotHelix r h t hr hh).trans
        (hypRotHelix_eq_general h (r / h) (boyadzhievAngle r h) t hh (div_pos hr hh))
    rw [heq]
    exact contMDiff_hypRotHelixGeneral h (r / h) (boyadzhievAngle r h) 0 1 hh (div_pos hr hh)
  have hunit : ∀ t ∈ Set.univ, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1 :=
    fun t _ ↦ hypNorm_deriv_boyadzhievCurve r h hr hh t
  have hκ : 0 < hypCurvature γ s := by
    dsimp only [γ]
    rw [hypCurvature_boyadzhievCurve]
    positivity
  have hcov := hypCovDerivAlong_normal_eq isOpen_univ (mem_univ s) hγ3 hunit hκ
  change hypCovDerivAlong γ (hypNormal γ) s +
    hypCurvature γ s • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = _
  rw [hcov, neg_smul, neg_add_eq_sub, sub_add_cancel]
  exact htauB

private lemma deriv_boyadzhievCurve_two_one_zero :
    deriv (TauCeti.UpperHalfSpace.coe ∘
      (fun t ↦ boyadzhievCurve 2 1 t (by norm_num) zero_lt_one)) 0 =
      mkModel (2 / 3) (2 / 3) (1 / 3) := by
  rw [deriv_coe_boyadzhievCurve]
  have h9 : Real.sqrt (2 * 2 ^ 2 + 1 ^ 2 : ℝ) = 3 := by
    rw [show (2 * 2 ^ 2 + 1 ^ 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, h9]
  norm_num

/-- Counterexample at `(r, h, s) = (2, 1, 0)` refuting the literal principal normal formula
`N = e^φ (h² / √(r² + h²)) (-cos φ, -sin φ, 1)` printed on line 297 of `helix-space-for-arxiv.tex`
(missing the factor `r / h` in the third coordinate): the literal vector disagrees with
`hypNormal γ 0`, has squared hyperbolic norm `2 / 5` (hence hyperbolic norm `≠ 1`), and is not
orthogonal to the unit tangent vector `T(0)`. -/
theorem erratum_boyadzhiev_normal_counterexample :
    let γ := fun t ↦ boyadzhievCurve 2 1 t (by norm_num) zero_lt_one
    let nLit :=
      (Real.exp 0 * 1 ^ 2 / Real.sqrt (2 ^ 2 + 1 ^ 2)) • mkModel (-Real.cos 0) (-Real.sin 0) 1
    nLit ≠ hypNormal γ 0 ∧
      hypNorm (γ 0) nLit ^ 2 = 2 / 5 ∧
      hypNorm (γ 0) nLit ≠ 1 ∧
      hypInner (γ 0) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) 0) nLit ≠ 0 := by
  intro γ nLit
  have hγ0 : γ 0 = mkH3 2 0 1 zero_lt_one := by
    dsimp only [γ]
    rw [boyadzhievCurve_eq_reparam, mul_zero, zero_div, boyadzhievCurveEuclidean_def]
    simp
  have hz0 : coordZ (γ 0) = 1 := by rw [hγ0, coordZ_mkH3]
  have hs5 : Real.sqrt (2 ^ 2 + 1 ^ 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hN0 : hypNormal γ 0 =
      (Real.exp 0 * 1 ^ 2 / Real.sqrt (2 ^ 2 + 1 ^ 2)) •
        mkModel (-Real.cos 0) (-Real.sin 0) (2 / 1) := by
    simpa [γ] using hypNormal_boyadzhievCurve 2 1 (by norm_num) zero_lt_one 0
  have hne : nLit ≠ hypNormal γ 0 := by
    intro h
    have hsnd := congrArg (fun v : ModelH3 ↦ v.snd) (h.trans hN0)
    dsimp only [nLit] at hsnd
    simp only [Real.exp_zero, one_pow, mul_one, mkModel_smul, snd_mkModel] at hsnd
    have h12 : (1 : ℝ) = 2 := by
      have hmul := congrArg (fun x : ℝ ↦ x * Real.sqrt (2 ^ 2 + 1 ^ 2)) hsnd
      field_simp [hs5] at hmul; linarith
    norm_num at h12
  have hnorm_sq : hypNorm (γ 0) nLit ^ 2 = 2 / 5 := by
    rw [← hypInner_self, hypInner_def, hz0]
    dsimp only [nLit]
    rw [real_inner_smul_left, real_inner_smul_right, inner_mkModel]
    simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero]
    field_simp [hs5]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm_ne : hypNorm (γ 0) nLit ≠ 1 := by
    intro h; have h1 : hypNorm (γ 0) nLit ^ 2 = 1 := by rw [h, one_pow]
    linarith
  have horth_ne : hypInner (γ 0) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) 0) nLit ≠ 0 := by
    rw [hypInner_def, hz0]; dsimp only [γ, nLit]
    rw [deriv_boyadzhievCurve_two_one_zero, real_inner_smul_right, inner_mkModel]
    simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, one_pow, mul_one, one_div, div_one]
    intro h
    have hmul := congrArg (fun x : ℝ ↦ x * Real.sqrt (2 ^ 2 + 1 ^ 2)) h
    field_simp [hs5] at hmul; norm_num at hmul
  exact ⟨hne, hnorm_sq, hnorm_ne, horth_ne⟩

/-- Counterexample at `(r, h, s) = (2, 1, 0)` refuting the literal covariant acceleration formula
`∇_T T = e^φ (2 h² r / (2r² + h²)) (-cos φ, -sin φ, 1)` printed on line 291 of
`helix-space-for-arxiv.tex` (missing the factor `r / h` in the third coordinate): the literal
vector disagrees with `hypAccel γ 0`, has hyperbolic norm `≠ hypCurvature γ 0`, and is not
orthogonal to `T(0)`. -/
theorem erratum_boyadzhiev_accel_counterexample :
    let γ := fun t ↦ boyadzhievCurve 2 1 t (by norm_num) zero_lt_one
    let aLit :=
      (Real.exp 0 * (2 * 1 ^ 2 * 2) / (2 * 2 ^ 2 + 1 ^ 2)) •
        mkModel (-Real.cos 0) (-Real.sin 0) 1
    aLit ≠ hypAccel γ 0 ∧
      hypNorm (γ 0) aLit ^ 2 = 32 / 81 ∧
      hypNorm (γ 0) aLit ≠ hypCurvature γ 0 ∧
      hypInner (γ 0) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) 0) aLit ≠ 0 := by
  intro γ aLit
  have hγ0 : γ 0 = mkH3 2 0 1 zero_lt_one := by
    dsimp only [γ]
    rw [boyadzhievCurve_eq_reparam, mul_zero, zero_div, boyadzhievCurveEuclidean_def]
    simp
  have hz0 : coordZ (γ 0) = 1 := by rw [hγ0, coordZ_mkH3]
  have hA0 : hypAccel γ 0 =
      (Real.exp 0 * (2 * 1 ^ 2 * 2) / (2 * 2 ^ 2 + 1 ^ 2)) •
        mkModel (-Real.cos 0) (-Real.sin 0) (2 / 1) := by
    simpa [γ] using hypAccel_boyadzhievCurve 2 1 (by norm_num) zero_lt_one 0
  have hne : aLit ≠ hypAccel γ 0 := by
    intro h
    have hsnd := congrArg (fun v : ModelH3 ↦ v.snd) (h.trans hA0)
    dsimp only [aLit] at hsnd
    simp only [Real.exp_zero, one_pow, mul_one, mkModel_smul, snd_mkModel] at hsnd
    norm_num at hsnd
  have hnorm_sq : hypNorm (γ 0) aLit ^ 2 = 32 / 81 := by
    rw [← hypInner_self, hypInner_def, hz0]; dsimp only [aLit]
    rw [real_inner_smul_left, real_inner_smul_right, inner_mkModel]
    simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero]; norm_num
  have hnorm_ne : hypNorm (γ 0) aLit ≠ hypCurvature γ 0 := by
    intro h; have hsq := congrArg (· ^ 2) h; rw [hnorm_sq] at hsq; dsimp only [γ] at hsq
    rw [hypCurvature_boyadzhievCurve, div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have horth_ne : hypInner (γ 0) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) 0) aLit ≠ 0 := by
    rw [hypInner_def, hz0]; dsimp only [γ, aLit]
    rw [deriv_boyadzhievCurve_two_one_zero, real_inner_smul_right, inner_mkModel]
    simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero]; norm_num
  exact ⟨hne, hnorm_sq, hnorm_ne, horth_ne⟩

/-- Counterexample at `(r, h, s) = (1, 1, 0)` refuting the literal identity `τ = ⟨τ B, N⟩` printed
on line 305 of `helix-space-for-arxiv.tex`: since `⟨B, N⟩_H = 0`, `⟨τ B, N⟩_H = 0 ≠ 1 / 3 = τ`,
whereas `⟨τ B, B⟩_H = τ` for all `s : ℝ`. -/
theorem erratum_boyadzhiev_torsion_inner_counterexample :
    let γ := fun t ↦ boyadzhievCurve 1 1 t zero_lt_one zero_lt_one
    hypInner (γ 0) (hypTorsion γ 0 • hypBinormal γ 0) (hypNormal γ 0) = 0 ∧
      hypTorsion γ 0 = 1 / 3 ∧
      hypInner (γ 0) (hypTorsion γ 0 • hypBinormal γ 0) (hypNormal γ 0) ≠ hypTorsion γ 0 ∧
      ∀ s : ℝ, hypInner (γ s) (hypTorsion γ s • hypBinormal γ s) (hypBinormal γ s) =
        hypTorsion γ s := by
  intro γ
  have h0 : hypInner (γ 0) (hypTorsion γ 0 • hypBinormal γ 0) (hypNormal γ 0) = 0 := by
    rw [hypInner_smul_left, hypInner_binormal_normal_eq_zero, mul_zero]
  have hτ : hypTorsion γ 0 = 1 / 3 := by dsimp only [γ]; rw [hypTorsion_boyadzhievCurve]; norm_num
  have hne : hypInner (γ 0) (hypTorsion γ 0 • hypBinormal γ 0) (hypNormal γ 0) ≠
      hypTorsion γ 0 := by rw [h0, hτ]; norm_num
  refine ⟨h0, hτ, hne, fun s ↦ ?_⟩
  have hγ_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 2 γ := by
    have heq : γ = fun t ↦ hypRotHelixGeneral 1 (1 / 1) (boyadzhievAngle 1 1) 0 1 t
        zero_lt_one (div_pos zero_lt_one zero_lt_one) :=
      funext fun t ↦ (boyadzhievCurve_eq_hypRotHelix 1 1 t zero_lt_one zero_lt_one).trans
        (hypRotHelix_eq_general 1 (1 / 1) (boyadzhievAngle 1 1) t zero_lt_one
          (div_pos zero_lt_one zero_lt_one))
    rw [heq]
    exact contMDiff_hypRotHelixGeneral 1 (1 / 1) (boyadzhievAngle 1 1) 0 1 zero_lt_one
      (div_pos zero_lt_one zero_lt_one)
  have hunit : ∀ t ∈ Set.univ, hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1 :=
    fun t _ ↦ hypNorm_deriv_boyadzhievCurve 1 1 zero_lt_one zero_lt_one t
  have hκ : 0 < hypCurvature γ s := by dsimp only [γ]; rw [hypCurvature_boyadzhievCurve]; positivity
  rw [hypInner_smul_left,
    hypInner_binormal_self_eq_one isOpen_univ (mem_univ s) hγ_md hunit hκ, mul_one]

/-- Counterexample at `(m, c, θ, s) = (1, 1, π / 4, 0)` refuting the printed third Frenet–Serret
equation `∇_T B = -τ B` on line 208 of `helix-space-for-arxiv.tex`: along `hypRotHelix 1 1 (π/4)`,
`∇_T B = -τ N ≠ -τ B`. -/
theorem erratum_hypFrenet_binormal_counterexample :
    let γ : ℝ → H3 := fun t ↦ hypRotHelix 1 1 (Real.pi / 4) t zero_lt_one zero_lt_one
    hypCovDerivAlong γ (hypBinormal γ) 0 = -hypTorsion γ 0 • hypNormal γ 0 ∧
      hypCovDerivAlong γ (hypBinormal γ) 0 ≠ -hypTorsion γ 0 • hypBinormal γ 0 := by
  intro γ
  have heq : γ =
      fun t ↦ hypRotHelixGeneral 1 1 (Real.pi / 4) 0 1 t zero_lt_one zero_lt_one :=
    funext fun t ↦ hypRotHelix_eq_general 1 1 (Real.pi / 4) t zero_lt_one zero_lt_one
  have hγ3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) 3 γ := by
    rw [heq]; exact contMDiff_hypRotHelixGeneral 1 1 (Real.pi / 4) 0 1 zero_lt_one zero_lt_one
  have hunit : ∀ t ∈ Set.univ,
      hypNorm (γ t) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) t) = 1 :=
    fun t _ ↦ hypNorm_deriv_hypRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one t
  have hκ : 0 < hypCurvature γ 0 := by dsimp only [γ]; rw [hypCurvature_hypRotHelix]; positivity
  have hcov : hypCovDerivAlong γ (hypBinormal γ) 0 = -hypTorsion γ 0 • hypNormal γ 0 :=
    hypCovDerivAlong_binormal_eq isOpen_univ (mem_univ 0) hγ3 hunit hκ
  refine ⟨hcov, fun hbad ↦ ?_⟩
  have hinner := congrArg (fun v ↦ hypInner (γ 0) v (hypNormal γ 0)) (hcov.symm.trans hbad)
  rw [hypInner_smul_left, hypInner_smul_left, hypInner_normal_self_eq_one hκ,
    hypInner_binormal_normal_eq_zero, mul_one, mul_zero] at hinner
  have hτ_pos : 0 < hypTorsion γ 0 := by
    dsimp only [γ]; rw [hypTorsion_hypRotHelix, Real.sin_pi_div_four, Real.cos_pi_div_four]
    positivity
  linarith

/-! ### Complete Bi-Implication Form of `Theorem \ref{t31}` and Non-Degenerate Witness -/

/-- **Theorem `\ref{t31}` (Complete bi-implication)**: a `C²` curve `γ` on `(a, b)` (`a < b`) is
a general helix with axis `V = x ∂_x + y ∂_y + z ∂_z` and angle `θ` if and only if either `γ` lies
on the `z`-axis with `sin θ = 0`, `γ(s) = (0, 0, m e^{s cos θ})`, and `κ = τ = 0`, or `γ` agrees
on `(a, b)` with `hypRotHelixGeneral m c θ φ₀ σ` (`σ ∈ {-1, 1}`) having curvature and torsion
`\eqref{h01}`, lying in the Killing cylinder `C_c`, and forming a geodesic in `C_c`. -/
theorem theorem_t31_full_iff {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ↔
      ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧ Real.sin θ = 0 ∧
          (∃ (m : ℝ) (hm : 0 < m), ∀ s ∈ Ioo a b,
            γ s = mkH3 0 0 (m * Real.exp (Real.cos θ * s)) (mul_pos hm (Real.exp_pos _))) ∧
          ∀ s ∈ Ioo a b, hypCurvature γ s = 0 ∧ hypTorsion γ s = 0) ∨
        ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
          (∀ s ∈ Ioo a b, γ s = hypRotHelixGeneral m c θ φ₀ σ s hm hc) ∧
          (∀ s ∈ Ioo a b,
            hypCurvature γ s = (c ^ 2 + Real.sin θ ^ 2) / (c * Real.sqrt (1 + c ^ 2))) ∧
          (∀ s ∈ Ioo a b, hypTorsion γ s =
            σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)))) ∧
          (∀ s ∈ Ioo a b, γ s ∈ hypKillingCylinder c) ∧
          IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn c) (Ioo a b) := by
  refine ⟨theorem_t31_full hab, fun h ↦ (theorem_t31 hab).mpr ?_⟩
  rcases h with ⟨hxy, hsin0, ⟨m, hm, heq⟩, _⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq, _⟩
  · exact Or.inl ⟨hxy, hsin0, m, hm, heq⟩
  · exact Or.inr ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩

/-- Unconditional non-degenerate witness for Boyadzhiev curves (`(r, h) = (2, 1)`):
exhibits `boyadzhievCurve 2 1` as a non-geodesic general helix in `ℍ³` with axis `V` and angle
`boyadzhievAngle 2 1 = arccos (√5 / 3)`, strictly positive curvature `κ = 4 √5 / 9 > 0`,
nonzero torsion `τ = 1 / 9 ≠ 0`, containment in the Killing cylinder `C₂`, and geodesic
trajectory in `C₂`. -/
theorem exists_nondegenerate_boyadzhievCurve :
    let γ : ℝ → H3 := fun s ↦ boyadzhievCurve 2 1 s (by norm_num) zero_lt_one
    ¬ TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ModelH3) γ ∧
      IsHypGeneralHelixOn γ hypFieldVModel Set.univ (boyadzhievAngle 2 1) ∧
      (∀ s : ℝ, 0 < hypCurvature γ s) ∧
      (∀ s : ℝ, hypTorsion γ s ≠ 0) ∧
      (∀ s : ℝ, γ s ∈ hypKillingCylinder (2 / 1)) ∧
      IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn (2 / 1)) Set.univ := by
  intro γ
  refine ⟨?_, isHypGeneralHelixOn_boyadzhievCurve 2 1 (by norm_num) zero_lt_one,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    isGeodesicInImplicitSurfaceOn_boyadzhievCurve 2 1 (by norm_num) zero_lt_one⟩
  · intro hgeo
    have hacc0 : hypAccel γ 0 = 0 := (isGeodesicCurve_iff_hypAccel_eq_zero.mp hgeo).2 0
    have hκ0 : hypCurvature γ 0 = 0 := by rw [hypCurvature_def, hacc0, hypNorm_eq_zero]
    have hκ_pos : 0 < hypCurvature γ 0 := by
      dsimp only [γ]; rw [hypCurvature_boyadzhievCurve]; positivity
    exact hκ_pos.ne' hκ0
  · dsimp only [γ]; rw [hypCurvature_boyadzhievCurve]; positivity
  · dsimp only [γ]; rw [hypTorsion_boyadzhievCurve]; positivity
  · dsimp only [γ]; rw [boyadzhievCurve_eq_reparam]
    exact boyadzhievCurveEuclidean_mem_killingCylinder 2 1 _ (by norm_num) zero_lt_one

end Papers.arxiv_2507_12861
end
end
