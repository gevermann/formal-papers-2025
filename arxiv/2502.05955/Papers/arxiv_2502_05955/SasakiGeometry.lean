module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiano Brito, Jackeline Conrado, João
   Lucas, Giovanni Nunes, "Area-minimizing unit vector fields on some spherical annuli",
   arXiv:2502.05955, https://arxiv.org/abs/2502.05955. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GeographicChart

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sasaki Metric, Levi-Civita Connection, and Area of Unit Vector Fields on S²

This module formalizes the differential-geometric foundations on the punctured unit `2`-sphere
`𝕊² \ {N, S} ⊂ ℝ³` from Sections 1–3 of Brito, Conrado, Lucas, and Nunes (`arXiv:2502.05955`),
building directly on the canonical geographic chart and right-handed orthonormal frame of
`PaperLib.Geometry.Sphere.GeographicChart`.

## Main declarations

* `Papers.arxiv_2502_05955.spherePoint`, `Papers.arxiv_2502_05955.parallelUnit`,
  `Papers.arxiv_2502_05955.meridianUnit`: unit sphere parameterization `p(α, β)` and oriented
  orthonormal frame `{e₁, e₂}` tangent to parallels and meridians.
* `Papers.arxiv_2502_05955.frameField`, `Papers.arxiv_2502_05955.orthoFrameField`: unit tangent
  vector field `V = cos θ e₁ + sin θ e₂` and positively oriented normal field
  `V⊥ = -sin θ e₁ + cos θ e₂`.
* `Papers.arxiv_2502_05955.sphereCovDerivE1`, `Papers.arxiv_2502_05955.sphereCovDerivE2`:
  Levi-Civita covariant derivatives along `e₁` and `e₂` via orthogonal projection in `ℝ³`, yielding
  `∇_{e₁} e₁ = tan α e₂`, `∇_{e₁} e₂ = -tan α e₁`, and `∇_{e₂} e₁ = ∇_{e₂} e₂ = 0`.
* `Papers.arxiv_2502_05955.geodesicCurvTangent`, `Papers.arxiv_2502_05955.geodesicCurvOrtho`,
  `Papers.arxiv_2502_05955.geodesicCurvTangent_eq`,
  `Papers.arxiv_2502_05955.geodesicCurvOrtho_eq`,
  `Papers.arxiv_2502_05955.one_add_geodesicCurv_sq_eq`: geodesic curvatures `γ`, `δ` and the
  integrand identity `1 + γ² + δ² = 1 + (tan α + dθ(e₁))² + dθ(e₂)²`.
* `Papers.arxiv_2502_05955.sasakiGramMatrix`, `Papers.arxiv_2502_05955.det_sasakiGramMatrix`,
  `Papers.arxiv_2502_05955.sasakiAreaIntegrand`, `Papers.arxiv_2502_05955.annulusArea`:
  Sasaki metric Gram determinant on `T¹𝕊²` and the area functional `area(V)` on spherical annuli.

## Source correspondence

* `main.tex` (`arXiv:2502.05955`, Sections 1–3):
  - Equations `\label{Eq:volume}`, `\label{Eq:Area_Derivatives}`: `sasakiGramMatrix`,
    `det_sasakiGramMatrix`, `sasakiAreaIntegrand`, `annulusArea`.
  - Equations `\label{curva_geode_tangente}`, `\label{Eq: Vol_derivatives}`:
    `geodesicCurvTangent_eq`,
    `geodesicCurvOrtho_eq`, `one_add_geodesicCurv_sq_eq`,
    `det_sasakiGramMatrix_eq_one_add_geodesicCurv_sq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Theorem 1(i) and equation (9).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_05955

/-! ### 1. Geographic Frame `{e₁, e₂}` on `𝕊² \ {N, S}` -/

/-- Point `p(α, β) = (cos α cos β, cos α sin β, sin α)` on the unit Euclidean `2`-sphere `𝕊² ⊂ ℝ³`
at latitude `α` and longitude `β`. -/
noncomputable def spherePoint (α β : ℝ) : Fin 3 → ℝ :=
  Geometry.Sphere.unitNormal α β

theorem spherePoint_def (α β : ℝ) :
    spherePoint α β = Geometry.Sphere.unitNormal α β := rfl

/-- Unit tangent vector `e₁(β) = (-sin β, cos β, 0)` along the parallel at longitude `β`. -/
noncomputable def parallelUnit (β : ℝ) : Fin 3 → ℝ :=
  Geometry.Sphere.unitTangentPhi β

theorem parallelUnit_def (β : ℝ) :
    parallelUnit β = Geometry.Sphere.unitTangentPhi β := rfl

/-- Unit tangent vector `e₂(α, β) = (-sin α cos β, -sin α sin β, cos α)` along the meridian at
latitude `α` and longitude `β`. -/
noncomputable def meridianUnit (α β : ℝ) : Fin 3 → ℝ :=
  Geometry.Sphere.unitTangentTheta α β

theorem meridianUnit_def (α β : ℝ) :
    meridianUnit α β = Geometry.Sphere.unitTangentTheta α β := rfl

/-- North pole `(0, 0, 1)` of `𝕊² ⊂ ℝ³`. -/
def northPole : Fin 3 → ℝ := ![0, 0, 1]

/-- South pole `(0, 0, -1)` of `𝕊² ⊂ ℝ³`. -/
def southPole : Fin 3 → ℝ := ![0, 0, -1]

@[simp, grind =]
theorem spherePoint_dot_self (α β : ℝ) : spherePoint α β ⬝ᵥ spherePoint α β = 1 :=
  Geometry.Sphere.unitNormal_dot_self α β

@[simp, grind =]
theorem parallelUnit_dot_self (β : ℝ) : parallelUnit β ⬝ᵥ parallelUnit β = 1 :=
  Geometry.Sphere.unitTangentPhi_dot_self β

@[simp, grind =]
theorem meridianUnit_dot_self (α β : ℝ) : meridianUnit α β ⬝ᵥ meridianUnit α β = 1 :=
  Geometry.Sphere.unitTangentTheta_dot_self α β

@[simp, grind =]
theorem parallelUnit_dot_meridianUnit (α β : ℝ) :
    parallelUnit β ⬝ᵥ meridianUnit α β = 0 :=
  Geometry.Sphere.unitTangentPhi_dot_unitTangentTheta α β

@[simp, grind =]
theorem meridianUnit_dot_parallelUnit (α β : ℝ) :
    meridianUnit α β ⬝ᵥ parallelUnit β = 0 :=
  Geometry.Sphere.unitTangentTheta_dot_unitTangentPhi α β

@[simp, grind =]
theorem parallelUnit_dot_spherePoint (α β : ℝ) :
    parallelUnit β ⬝ᵥ spherePoint α β = 0 :=
  Geometry.Sphere.unitTangentPhi_dot_unitNormal α β

@[simp, grind =]
theorem meridianUnit_dot_spherePoint (α β : ℝ) :
    meridianUnit α β ⬝ᵥ spherePoint α β = 0 :=
  Geometry.Sphere.unitTangentTheta_dot_unitNormal α β

@[simp]
theorem parallelUnit_cross_meridianUnit (α β : ℝ) :
    parallelUnit β ⨯₃ meridianUnit α β = spherePoint α β :=
  Geometry.Sphere.unitTangentPhi_cross_unitTangentTheta α β

@[simp]
theorem parallelUnit_add_two_pi (β : ℝ) :
    parallelUnit (β + 2 * Real.pi) = parallelUnit β := by
  simp only [parallelUnit_def, Geometry.Sphere.unitTangentPhi_def]
  ext i; fin_cases i <;> simp

@[simp]
theorem meridianUnit_add_two_pi (α β : ℝ) :
    meridianUnit α (β + 2 * Real.pi) = meridianUnit α β := by
  simp only [meridianUnit_def, Geometry.Sphere.unitTangentTheta_def]
  ext i; fin_cases i <;> simp

@[simp]
theorem spherePoint_add_two_pi (α β : ℝ) :
    spherePoint α (β + 2 * Real.pi) = spherePoint α β := by
  simp only [spherePoint_def, Geometry.Sphere.unitNormal_def]
  ext i; fin_cases i <;> simp

/-- Every point at latitude `α ∈ (-π / 2, π / 2)` is distinct from the North pole `(0, 0, 1)`. -/
theorem spherePoint_ne_northPole {α : ℝ} (hα : α ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (β : ℝ) : spherePoint α β ≠ northPole := by
  intro h
  have hz := congr_fun h 2
  rw [spherePoint_def, Geometry.Sphere.unitNormal_def] at hz
  simp only [northPole, Matrix.cons_val] at hz
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩
  nlinarith [Real.cos_sq_add_sin_sq α]

/-- Every point at latitude `α ∈ (-π / 2, π / 2)` is distinct from the South pole `(0, 0, -1)`. -/
theorem spherePoint_ne_southPole {α : ℝ} (hα : α ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (β : ℝ) : spherePoint α β ≠ southPole := by
  intro h
  have hz := congr_fun h 2
  rw [spherePoint_def, Geometry.Sphere.unitNormal_def] at hz
  simp only [southPole, Matrix.cons_val] at hz
  have hcos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩
  nlinarith [Real.cos_sq_add_sin_sq α]

/-! ### 2. Unit Vector Field `V = cos θ e₁ + sin θ e₂` and Orthogonal Field `V⊥` -/

/-- Unit tangent vector field `V(α, β) = cos(θ(α, β)) e₁(β) + sin(θ(α, β)) e₂(α, β)` making
oriented angle `θ(α, β)` with the parallel direction `e₁`. -/
noncomputable def frameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) : Fin 3 → ℝ :=
  Real.cos (θ α β) • parallelUnit β + Real.sin (θ α β) • meridianUnit α β

theorem frameField_def (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β =
      Real.cos (θ α β) • parallelUnit β + Real.sin (θ α β) • meridianUnit α β := rfl

/-- Oriented orthogonal unit tangent vector field
`V⊥(α, β) = -sin(θ(α, β)) e₁(β) + cos(θ(α, β)) e₂(α, β)` compatible with `{e₁, e₂}`. -/
noncomputable def orthoFrameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) : Fin 3 → ℝ :=
  -Real.sin (θ α β) • parallelUnit β + Real.cos (θ α β) • meridianUnit α β

theorem orthoFrameField_def (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    orthoFrameField θ α β =
      -Real.sin (θ α β) • parallelUnit β + Real.cos (θ α β) • meridianUnit α β := rfl

/-- `frameField θ α β` is tangent to `𝕊²` at `(α, β)`. -/
theorem isTangential_frameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    Geometry.Sphere.IsTangential α β (frameField θ α β) :=
  Geometry.Sphere.isTangential_add
    (Geometry.Sphere.isTangential_smul _ (Geometry.Sphere.isTangential_unitTangentPhi α β))
    (Geometry.Sphere.isTangential_smul _ (Geometry.Sphere.isTangential_unitTangentTheta α β))

/-- `orthoFrameField θ α β` is tangent to `𝕊²` at `(α, β)`. -/
theorem isTangential_orthoFrameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    Geometry.Sphere.IsTangential α β (orthoFrameField θ α β) :=
  Geometry.Sphere.isTangential_add
    (Geometry.Sphere.isTangential_smul _ (Geometry.Sphere.isTangential_unitTangentPhi α β))
    (Geometry.Sphere.isTangential_smul _ (Geometry.Sphere.isTangential_unitTangentTheta α β))

/-- `frameField θ α β` has unit Euclidean norm. -/
@[simp, grind =]
theorem frameField_dot_self (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β ⬝ᵥ frameField θ α β = 1 := by
  simp only [frameField_def, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, parallelUnit_dot_self, meridianUnit_dot_self, parallelUnit_dot_meridianUnit,
    meridianUnit_dot_parallelUnit, mul_one, mul_zero, add_zero, zero_add]
  linear_combination Real.cos_sq_add_sin_sq (θ α β)

/-- `orthoFrameField θ α β` has unit Euclidean norm. -/
@[simp, grind =]
theorem orthoFrameField_dot_self (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    orthoFrameField θ α β ⬝ᵥ orthoFrameField θ α β = 1 := by
  simp only [orthoFrameField_def, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, parallelUnit_dot_self, meridianUnit_dot_self, parallelUnit_dot_meridianUnit,
    meridianUnit_dot_parallelUnit, mul_one, mul_zero, add_zero, zero_add]
  linear_combination Real.sin_sq_add_cos_sq (θ α β)

/-- `frameField θ α β` and `orthoFrameField θ α β` are mutually orthogonal. -/
@[simp, grind =]
theorem frameField_dot_orthoFrameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β ⬝ᵥ orthoFrameField θ α β = 0 := by
  simp only [frameField_def, orthoFrameField_def, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, parallelUnit_dot_self, meridianUnit_dot_self,
    parallelUnit_dot_meridianUnit, meridianUnit_dot_parallelUnit]
  ring

@[simp]
theorem frameField_dot_parallelUnit (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β ⬝ᵥ parallelUnit β = Real.cos (θ α β) := by
  simp [frameField_def, add_dotProduct, smul_dotProduct]

@[simp]
theorem frameField_dot_meridianUnit (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β ⬝ᵥ meridianUnit α β = Real.sin (θ α β) := by
  simp [frameField_def, add_dotProduct, smul_dotProduct]

/-- `{V, V⊥}` has the same orientation as `{e₁, e₂}`: `V × V⊥ = n`. -/
@[simp]
theorem frameField_cross_orthoFrameField (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    frameField θ α β ⨯₃ orthoFrameField θ α β = spherePoint α β := by
  rw [frameField_def, orthoFrameField_def, parallelUnit_def, meridianUnit_def, spherePoint_def,
    Geometry.Sphere.unitTangentPhi_def, Geometry.Sphere.unitTangentTheta_def,
    Geometry.Sphere.unitNormal_def]
  ext i; fin_cases i
  · dsimp only [cross_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    linear_combination (Real.cos α * Real.cos β) * Real.cos_sq_add_sin_sq (θ α β)
  · dsimp only [cross_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    linear_combination (Real.cos α * Real.sin β) * Real.cos_sq_add_sin_sq (θ α β)
  · dsimp only [cross_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    have htrig : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
    calc _ = (Real.cos (θ α β) ^ 2 + Real.sin (θ α β) ^ 2) * Real.sin α *
            (Real.sin β ^ 2 + Real.cos β ^ 2) := by ring
      _ = (Real.cos (θ α β) ^ 2 + Real.sin (θ α β) ^ 2) * Real.sin α * 1 := by rw [htrig]
      _ = Real.sin α := by linear_combination Real.sin α * Real.cos_sq_add_sin_sq (θ α β)

/-! ### 3. Spherical Levi-Civita Connection and Geodesic Curvatures `γ`, `δ` -/

/-- Tangential projection of a vector `w ∈ ℝ³` onto `T_{p(α, β)} 𝕊²`. -/
noncomputable def tangentProj (α β : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  w - (w ⬝ᵥ spherePoint α β) • spherePoint α β

theorem tangentProj_def (α β : ℝ) (w : Fin 3 → ℝ) :
    tangentProj α β w = w - (w ⬝ᵥ spherePoint α β) • spherePoint α β := rfl

theorem isTangential_tangentProj (α β : ℝ) (w : Fin 3 → ℝ) :
    Geometry.Sphere.IsTangential α β (tangentProj α β w) := by
  rw [Geometry.Sphere.isTangential_iff, tangentProj_def, ← spherePoint_def, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, spherePoint_dot_self, mul_one, sub_self]

/-- Spherical Levi-Civita covariant derivative `∇_{e₁} Y` along the unit parallel vector `e₁`,
defined as the tangential projection of `(cos α)⁻¹ ∂_β Y(α, β)`. -/
noncomputable def sphereCovDerivE1 (Y : ℝ → ℝ → Fin 3 → ℝ) (α β : ℝ) : Fin 3 → ℝ :=
  tangentProj α β ((Real.cos α)⁻¹ • deriv (fun β' ↦ Y α β') β)

/-- Spherical Levi-Civita covariant derivative `∇_{e₂} Y` along the unit meridian vector `e₂`,
defined as the tangential projection of `∂_α Y(α, β)`. -/
noncomputable def sphereCovDerivE2 (Y : ℝ → ℝ → Fin 3 → ℝ) (α β : ℝ) : Fin 3 → ℝ :=
  tangentProj α β (deriv (fun α' ↦ Y α' β) α)

private theorem hasDerivAt_parallelUnit (β : ℝ) :
    HasDerivAt parallelUnit ![-Real.cos β, -Real.sin β, 0] β := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact (Real.hasDerivAt_sin β).neg
  · exact Real.hasDerivAt_cos β
  · exact hasDerivAt_const β (0 : ℝ)

private theorem hasDerivAt_meridianUnit_beta (α β : ℝ) :
    HasDerivAt (fun β' ↦ meridianUnit α β')
      ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0] β := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert ((Real.hasDerivAt_cos β).const_mul (Real.sin α)).neg using 1
    · ext; rw [meridianUnit_def, Geometry.Sphere.unitTangentTheta_def]; simp
    · simp
  · convert ((Real.hasDerivAt_sin β).const_mul (Real.sin α)).neg using 1
    · ext; rw [meridianUnit_def, Geometry.Sphere.unitTangentTheta_def]; simp
    · simp
  · exact hasDerivAt_const β (Real.cos α)

private theorem hasDerivAt_meridianUnit_alpha (α β : ℝ) :
    HasDerivAt (fun α' ↦ meridianUnit α' β) (-spherePoint α β) α := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert ((Real.hasDerivAt_sin α).mul_const (Real.cos β)).neg using 1
    · ext; rw [meridianUnit_def, Geometry.Sphere.unitTangentTheta_def]; simp
    · rw [spherePoint_def, Geometry.Sphere.unitNormal_def]; simp
  · convert ((Real.hasDerivAt_sin α).mul_const (Real.sin β)).neg using 1
    · ext; rw [meridianUnit_def, Geometry.Sphere.unitTangentTheta_def]; simp
    · rw [spherePoint_def, Geometry.Sphere.unitNormal_def]; simp
  · exact Real.hasDerivAt_cos α

/-- Connection identity `∇_{e₁} e₁ = tan α e₂` on `𝕊² \ {N, S}`. -/
theorem sphereCovDerivE1_parallelUnit {α : ℝ} (hcos : Real.cos α ≠ 0) (β : ℝ) :
    sphereCovDerivE1 (fun _ β' ↦ parallelUnit β') α β = Real.tan α • meridianUnit α β := by
  have hd : deriv (fun β' ↦ parallelUnit β') β = ![-Real.cos β, -Real.sin β, 0] :=
    (hasDerivAt_parallelUnit β).deriv
  rw [sphereCovDerivE1, hd, tangentProj_def]
  have hdot : ((Real.cos α)⁻¹ • ![-Real.cos β, -Real.sin β, 0]) ⬝ᵥ spherePoint α β = -1 := by
    rw [smul_dotProduct, smul_eq_mul, spherePoint_def, Geometry.Sphere.unitNormal_def,
      Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    have h1 : (-Real.cos β * (Real.cos α * Real.cos β) +
        -Real.sin β * (Real.cos α * Real.sin β) + 0 * Real.sin α) = -Real.cos α := by
      linear_combination -Real.cos α * Real.sin_sq_add_cos_sq β
    rw [h1, mul_neg, inv_mul_cancel₀ hcos]
  rw [hdot, Real.tan_eq_sin_div_cos]
  have htrig : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  ext i; fin_cases i
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spherePoint_def,
      Geometry.Sphere.unitNormal_def, meridianUnit_def, Geometry.Sphere.unitTangentTheta_def,
      Matrix.cons_val, Fin.mk_zero]
    field_simp [hcos]
    calc _ = Real.cos β * (Real.sin α ^ 2 + Real.cos α ^ 2 - 1) - Real.cos β * Real.sin α ^ 2 := by
          ring
      _ = Real.cos β * (1 - 1) - Real.cos β * Real.sin α ^ 2 := by rw [htrig]
      _ = -(Real.cos β * Real.sin α ^ 2) := by ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spherePoint_def,
      Geometry.Sphere.unitNormal_def, meridianUnit_def, Geometry.Sphere.unitTangentTheta_def,
      Matrix.cons_val, Fin.mk_one]
    field_simp [hcos]
    calc _ = Real.sin β * (Real.sin α ^ 2 + Real.cos α ^ 2 - 1) - Real.sin β * Real.sin α ^ 2 := by
          ring
      _ = Real.sin β * (1 - 1) - Real.sin β * Real.sin α ^ 2 := by rw [htrig]
      _ = -(Real.sin β * Real.sin α ^ 2) := by ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spherePoint_def,
      Geometry.Sphere.unitNormal_def, meridianUnit_def, Geometry.Sphere.unitTangentTheta_def,
      Matrix.cons_val, Fin.reduceFinMk]
    field_simp [hcos]; ring

/-- Connection identity `∇_{e₁} e₂ = -tan α e₁` on `𝕊² \ {N, S}`. -/
theorem sphereCovDerivE1_meridianUnit {α : ℝ} (hcos : Real.cos α ≠ 0) (β : ℝ) :
    sphereCovDerivE1 meridianUnit α β = (-Real.tan α) • parallelUnit β := by
  have hd : deriv (fun β' ↦ meridianUnit α β') β =
      ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0] :=
    (hasDerivAt_meridianUnit_beta α β).deriv
  rw [sphereCovDerivE1, hd, tangentProj_def]
  have hdot :
      ((Real.cos α)⁻¹ • ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0]) ⬝ᵥ
        spherePoint α β = 0 := by
    rw [smul_dotProduct, smul_eq_mul, spherePoint_def, Geometry.Sphere.unitNormal_def,
      Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]
    ring
  rw [hdot, zero_smul, sub_zero, Real.tan_eq_sin_div_cos]
  ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul, parallelUnit_def, Geometry.Sphere.unitTangentPhi_def,
      Matrix.cons_val, Fin.mk_zero]
    field_simp [hcos]
  · simp only [Pi.smul_apply, smul_eq_mul, parallelUnit_def, Geometry.Sphere.unitTangentPhi_def,
      Matrix.cons_val, Fin.mk_one]
    field_simp [hcos]
  · simp [parallelUnit_def, Geometry.Sphere.unitTangentPhi_def]

/-- Connection identity `∇_{e₂} e₁ = 0` on `𝕊² \ {N, S}`. -/
theorem sphereCovDerivE2_parallelUnit (α β : ℝ) :
    sphereCovDerivE2 (fun _ β' ↦ parallelUnit β') α β = 0 := by
  simp [sphereCovDerivE2, tangentProj_def]

/-- Connection identity `∇_{e₂} e₂ = 0` on `𝕊² \ {N, S}`. -/
theorem sphereCovDerivE2_meridianUnit (α β : ℝ) :
    sphereCovDerivE2 meridianUnit α β = 0 := by
  have hd : deriv (fun α' ↦ meridianUnit α' β) α = -spherePoint α β :=
    (hasDerivAt_meridianUnit_alpha α β).deriv
  rw [sphereCovDerivE2, hd, tangentProj_def, neg_dotProduct, spherePoint_dot_self]
  module

/-- Directional derivative `dθ_p(e₁) = θ₁(p) = (cos α)⁻¹ ∂_β θ(α, β)` along `e₁`. -/
noncomputable def angleDerivE1 (θ : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  (Real.cos α)⁻¹ * deriv (fun β' ↦ θ α β') β

theorem angleDerivE1_def (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    angleDerivE1 θ α β = (Real.cos α)⁻¹ * deriv (fun β' ↦ θ α β') β := rfl

/-- Directional derivative `dθ_p(e₂) = θ₂(p) = ∂_α θ(α, β)` along `e₂`. -/
noncomputable def angleDerivE2 (θ : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  deriv (fun α' ↦ θ α' β) α

theorem angleDerivE2_def (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    angleDerivE2 θ α β = deriv (fun α' ↦ θ α' β) α := rfl

/-- Covariant derivative `∇_{e₁} V = (tan α + θ₁) V⊥` for `V = cos θ e₁ + sin θ e₂`. -/
theorem sphereCovDerivE1_frameField {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β) :
    sphereCovDerivE1 (frameField θ) α β =
      (Real.tan α + angleDerivE1 θ α β) • orthoFrameField θ α β := by
  let dθ := deriv (fun β' ↦ θ α β') β
  have h1 : HasDerivAt (fun β' ↦ Real.cos (θ α β') • parallelUnit β')
      ((-Real.sin (θ α β) * dθ) • parallelUnit β +
        Real.cos (θ α β) • ![-Real.cos β, -Real.sin β, 0]) β := by
    refine (((Real.hasDerivAt_cos (θ α β)).comp β hβ.hasDerivAt).smul
      (hasDerivAt_parallelUnit β)).congr_deriv ?_
    dsimp [dθ]; module
  have h2 : HasDerivAt (fun β' ↦ Real.sin (θ α β') • meridianUnit α β')
      ((Real.cos (θ α β) * dθ) • meridianUnit α β +
        Real.sin (θ α β) • ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0]) β := by
    refine (((Real.hasDerivAt_sin (θ α β)).comp β hβ.hasDerivAt).smul
      (hasDerivAt_meridianUnit_beta α β)).congr_deriv ?_
    dsimp [dθ]; module
  have hdV : deriv (fun β' ↦ frameField θ α β') β =
      (-Real.sin (θ α β) * dθ) • parallelUnit β +
        Real.cos (θ α β) • ![-Real.cos β, -Real.sin β, 0] +
        ((Real.cos (θ α β) * dθ) • meridianUnit α β +
          Real.sin (θ α β) • ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0]) :=
    (h1.add h2).deriv
  have hd1 : deriv (fun β' ↦ parallelUnit β') β = ![-Real.cos β, -Real.sin β, 0] :=
    (hasDerivAt_parallelUnit β).deriv
  have hd2 : deriv (fun β' ↦ meridianUnit α β') β =
      ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0] :=
    (hasDerivAt_meridianUnit_beta α β).deriv
  have hlin : sphereCovDerivE1 (frameField θ) α β =
      ((Real.cos α)⁻¹ * (-Real.sin (θ α β) * dθ)) • parallelUnit β +
        ((Real.cos α)⁻¹ * (Real.cos (θ α β) * dθ)) • meridianUnit α β +
        Real.cos (θ α β) • sphereCovDerivE1 (fun _ β' ↦ parallelUnit β') α β +
        Real.sin (θ α β) • sphereCovDerivE1 meridianUnit α β := by
    rw [sphereCovDerivE1, hdV, sphereCovDerivE1, hd1, sphereCovDerivE1, hd2,
      tangentProj_def, tangentProj_def, tangentProj_def]
    simp only [smul_add, add_dotProduct, smul_dotProduct, smul_eq_mul,
      parallelUnit_dot_spherePoint, meridianUnit_dot_spherePoint, mul_zero]
    rw [spherePoint_def, parallelUnit_def, meridianUnit_def, Geometry.Sphere.unitNormal_def,
      Geometry.Sphere.unitTangentPhi_def, Geometry.Sphere.unitTangentTheta_def]
    ext i; fin_cases i <;> simp <;> ring
  rw [hlin, sphereCovDerivE1_parallelUnit hcos β, sphereCovDerivE1_meridianUnit hcos β]
  simp only [angleDerivE1, orthoFrameField_def]
  ext i; fin_cases i <;> simp <;> ring

/-- Covariant derivative `∇_{e₂} V = θ₂ V⊥` for `V = cos θ e₁ + sin θ e₂`. -/
theorem sphereCovDerivE2_frameField {θ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    sphereCovDerivE2 (frameField θ) α β =
      angleDerivE2 θ α β • orthoFrameField θ α β := by
  let dθ := deriv (fun α' ↦ θ α' β) α
  have h1 : HasDerivAt (fun α' ↦ Real.cos (θ α' β) • parallelUnit β)
      ((-Real.sin (θ α β) * dθ) • parallelUnit β) α := by
    refine (((Real.hasDerivAt_cos (θ α β)).comp α hα.hasDerivAt).smul_const
      (parallelUnit β)).congr_deriv ?_
    dsimp [dθ]
  have h2 : HasDerivAt (fun α' ↦ Real.sin (θ α' β) • meridianUnit α' β)
      ((Real.cos (θ α β) * dθ) • meridianUnit α β +
        Real.sin (θ α β) • (-spherePoint α β)) α := by
    refine (((Real.hasDerivAt_sin (θ α β)).comp α hα.hasDerivAt).smul
      (hasDerivAt_meridianUnit_alpha α β)).congr_deriv ?_
    dsimp [dθ]; module
  have hdV : deriv (fun α' ↦ frameField θ α' β) α =
      (-Real.sin (θ α β) * dθ) • parallelUnit β +
        ((Real.cos (θ α β) * dθ) • meridianUnit α β + Real.sin (θ α β) • (-spherePoint α β)) :=
    (h1.add h2).deriv
  rw [sphereCovDerivE2, hdV, tangentProj_def]
  have hdot :
      ((-Real.sin (θ α β) * dθ) • parallelUnit β +
          ((Real.cos (θ α β) * dθ) • meridianUnit α β + Real.sin (θ α β) • (-spherePoint α β))) ⬝ᵥ
        spherePoint α β = -Real.sin (θ α β) := by
    simp only [add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      parallelUnit_dot_spherePoint, meridianUnit_dot_spherePoint, spherePoint_dot_self]
    ring
  rw [hdot, angleDerivE2, orthoFrameField_def]
  ext i; fin_cases i <;> simp <;> ring

/-- Covariant derivative `∇_{e₁} V⊥ = -(tan α + θ₁) V` for `V⊥ = -sin θ e₁ + cos θ e₂`. -/
theorem sphereCovDerivE1_orthoFrameField {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β) :
    sphereCovDerivE1 (orthoFrameField θ) α β =
      (-(Real.tan α + angleDerivE1 θ α β)) • frameField θ α β := by
  let dθ := deriv (fun β' ↦ θ α β') β
  have h1 : HasDerivAt (fun β' ↦ -Real.sin (θ α β') • parallelUnit β')
      ((-(Real.cos (θ α β) * dθ)) • parallelUnit β +
        (-Real.sin (θ α β)) • ![-Real.cos β, -Real.sin β, 0]) β := by
    refine ((((Real.hasDerivAt_sin (θ α β)).comp β hβ.hasDerivAt).neg).smul
      (hasDerivAt_parallelUnit β)).congr_deriv ?_
    dsimp [dθ]; module
  have h2 : HasDerivAt (fun β' ↦ Real.cos (θ α β') • meridianUnit α β')
      ((-Real.sin (θ α β) * dθ) • meridianUnit α β +
        Real.cos (θ α β) • ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0]) β := by
    refine (((Real.hasDerivAt_cos (θ α β)).comp β hβ.hasDerivAt).smul
      (hasDerivAt_meridianUnit_beta α β)).congr_deriv ?_
    dsimp [dθ]; module
  have hdV : deriv (fun β' ↦ orthoFrameField θ α β') β =
      (-(Real.cos (θ α β) * dθ)) • parallelUnit β +
        (-Real.sin (θ α β)) • ![-Real.cos β, -Real.sin β, 0] +
        ((-Real.sin (θ α β) * dθ) • meridianUnit α β +
          Real.cos (θ α β) • ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0]) :=
    (h1.add h2).deriv
  have hd1 : deriv (fun β' ↦ parallelUnit β') β = ![-Real.cos β, -Real.sin β, 0] :=
    (hasDerivAt_parallelUnit β).deriv
  have hd2 : deriv (fun β' ↦ meridianUnit α β') β =
      ![Real.sin α * Real.sin β, -(Real.sin α * Real.cos β), 0] :=
    (hasDerivAt_meridianUnit_beta α β).deriv
  have hlin : sphereCovDerivE1 (orthoFrameField θ) α β =
      ((Real.cos α)⁻¹ * (-(Real.cos (θ α β) * dθ))) • parallelUnit β +
        ((Real.cos α)⁻¹ * (-Real.sin (θ α β) * dθ)) • meridianUnit α β +
        (-Real.sin (θ α β)) • sphereCovDerivE1 (fun _ β' ↦ parallelUnit β') α β +
        Real.cos (θ α β) • sphereCovDerivE1 meridianUnit α β := by
    rw [sphereCovDerivE1, hdV, sphereCovDerivE1, hd1, sphereCovDerivE1, hd2,
      tangentProj_def, tangentProj_def, tangentProj_def]
    simp only [smul_add, add_dotProduct, smul_dotProduct, smul_eq_mul,
      parallelUnit_dot_spherePoint, meridianUnit_dot_spherePoint, mul_zero]
    rw [spherePoint_def, parallelUnit_def, meridianUnit_def, Geometry.Sphere.unitNormal_def,
      Geometry.Sphere.unitTangentPhi_def, Geometry.Sphere.unitTangentTheta_def]
    ext i; fin_cases i <;> simp <;> ring
  rw [hlin, sphereCovDerivE1_parallelUnit hcos β, sphereCovDerivE1_meridianUnit hcos β]
  simp only [angleDerivE1, frameField_def]
  ext i; fin_cases i <;> simp <;> ring

/-- Covariant derivative `∇_{e₂} V⊥ = -θ₂ V` for `V⊥ = -sin θ e₁ + cos θ e₂`. -/
theorem sphereCovDerivE2_orthoFrameField {θ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    sphereCovDerivE2 (orthoFrameField θ) α β =
      (-angleDerivE2 θ α β) • frameField θ α β := by
  let dθ := deriv (fun α' ↦ θ α' β) α
  have h1 : HasDerivAt (fun α' ↦ -Real.sin (θ α' β) • parallelUnit β)
      ((-(Real.cos (θ α β) * dθ)) • parallelUnit β) α := by
    refine ((((Real.hasDerivAt_sin (θ α β)).comp α hα.hasDerivAt).neg).smul_const
      (parallelUnit β)).congr_deriv ?_
    dsimp [dθ]
  have h2 : HasDerivAt (fun α' ↦ Real.cos (θ α' β) • meridianUnit α' β)
      ((-Real.sin (θ α β) * dθ) • meridianUnit α β +
        Real.cos (θ α β) • (-spherePoint α β)) α := by
    refine (((Real.hasDerivAt_cos (θ α β)).comp α hα.hasDerivAt).smul
      (hasDerivAt_meridianUnit_alpha α β)).congr_deriv ?_
    dsimp [dθ]; module
  have hdV : deriv (fun α' ↦ orthoFrameField θ α' β) α =
      (-(Real.cos (θ α β) * dθ)) • parallelUnit β +
        ((-Real.sin (θ α β) * dθ) • meridianUnit α β + Real.cos (θ α β) • (-spherePoint α β)) :=
    (h1.add h2).deriv
  rw [sphereCovDerivE2, hdV, tangentProj_def]
  have hdot :
      ((-(Real.cos (θ α β) * dθ)) • parallelUnit β +
          ((-Real.sin (θ α β) * dθ) • meridianUnit α β +
            Real.cos (θ α β) • (-spherePoint α β))) ⬝ᵥ spherePoint α β =
        -Real.cos (θ α β) := by
    simp only [add_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      parallelUnit_dot_spherePoint, meridianUnit_dot_spherePoint, spherePoint_dot_self]
    ring
  rw [hdot, angleDerivE2, frameField_def]
  ext i; fin_cases i <;> simp <;> ring

/-- Geodesic curvature `γ = g(∇_V V, V⊥)` associated to `V = cos θ e₁ + sin θ e₂`. -/
noncomputable def geodesicCurvTangent (θ : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  (Real.cos (θ α β) • sphereCovDerivE1 (frameField θ) α β +
    Real.sin (θ α β) • sphereCovDerivE2 (frameField θ) α β) ⬝ᵥ orthoFrameField θ α β

/-- Geodesic curvature `δ = g(∇_{V⊥} V⊥, V)` associated to `V⊥ = -sin θ e₁ + cos θ e₂`. -/
noncomputable def geodesicCurvOrtho (θ : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  ((-Real.sin (θ α β)) • sphereCovDerivE1 (orthoFrameField θ) α β +
    Real.cos (θ α β) • sphereCovDerivE2 (orthoFrameField θ) α β) ⬝ᵥ frameField θ α β

/-- Equation `\eqref{curva_geode_tangente}`:
`γ = cos(θ) (tan α + dθ(e₁)) + sin(θ) dθ(e₂)`. -/
theorem geodesicCurvTangent_eq {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β)
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    geodesicCurvTangent θ α β =
      Real.cos (θ α β) * (Real.tan α + angleDerivE1 θ α β) +
        Real.sin (θ α β) * angleDerivE2 θ α β := by
  rw [geodesicCurvTangent, sphereCovDerivE1_frameField hcos hβ, sphereCovDerivE2_frameField hα]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, orthoFrameField_dot_self, mul_one]

/-- Equation `\eqref{curva_geode_ortogonal}`:
`δ = sin(θ) (tan α + dθ(e₁)) - cos(θ) dθ(e₂)`. -/
theorem geodesicCurvOrtho_eq {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β)
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    geodesicCurvOrtho θ α β =
      Real.sin (θ α β) * (Real.tan α + angleDerivE1 θ α β) -
        Real.cos (θ α β) * angleDerivE2 θ α β := by
  rw [geodesicCurvOrtho, sphereCovDerivE1_orthoFrameField hcos hβ,
    sphereCovDerivE2_orthoFrameField hα]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, frameField_dot_self, mul_one]
  ring

/-- Equation `\eqref{Eq:Integrando_Volume}`:
`1 + γ² + δ² = 1 + (tan α + dθ(e₁))² + dθ(e₂)²`. -/
theorem one_add_geodesicCurv_sq_eq {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β)
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    1 + (geodesicCurvTangent θ α β) ^ 2 + (geodesicCurvOrtho θ α β) ^ 2 =
      1 + (Real.tan α + angleDerivE1 θ α β) ^ 2 + (angleDerivE2 θ α β) ^ 2 := by
  rw [geodesicCurvTangent_eq hcos hβ hα, geodesicCurvOrtho_eq hcos hβ hα]
  linear_combination
    ((Real.tan α + angleDerivE1 θ α β) ^ 2 + (angleDerivE2 θ α β) ^ 2) *
      Real.cos_sq_add_sin_sq (θ α β)

/-! ### 4. Sasaki Metric Gram Matrix and Area Functional on Spherical Annuli -/

/-- Orthonormal frame vector `e_i` on `𝕊² \ {N, S}` indexed by `i : Fin 2`. -/
noncomputable def sphereOrthonormalFrame (α β : ℝ) : Fin 2 → (Fin 3 → ℝ) :=
  ![parallelUnit β, meridianUnit α β]

/-- Covariant derivative `∇_{e_i} V` indexed by `i : Fin 2`. -/
noncomputable def frameFieldCovDeriv (θ : ℝ → ℝ → ℝ) (α β : ℝ) : Fin 2 → (Fin 3 → ℝ) :=
  ![sphereCovDerivE1 (frameField θ) α β, sphereCovDerivE2 (frameField θ) α β]

/-- Induced Sasaki metric Gram matrix `G_{ij} = g(e_i, e_j) + g(∇_{e_i} V, ∇_{e_j} V)` of the
section `V : 𝕊² \ {N, S} → T¹𝕊²` in the orthonormal frame `{e₁, e₂}`. -/
noncomputable def sasakiGramMatrix (θ : ℝ → ℝ → ℝ) (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    sphereOrthonormalFrame α β i ⬝ᵥ sphereOrthonormalFrame α β j +
      frameFieldCovDeriv θ α β i ⬝ᵥ frameFieldCovDeriv θ α β j

/-- The determinant of the Sasaki metric Gram matrix equals
`1 + (tan α + dθ(e₁))² + dθ(e₂)²`. -/
theorem det_sasakiGramMatrix {θ : ℝ → ℝ → ℝ} {α β : ℝ} (hcos : Real.cos α ≠ 0)
    (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β)
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    (sasakiGramMatrix θ α β).det =
      1 + (Real.tan α + angleDerivE1 θ α β) ^ 2 + (angleDerivE2 θ α β) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [sasakiGramMatrix, Matrix.of_apply, sphereOrthonormalFrame, frameFieldCovDeriv,
    Matrix.cons_val_zero, Matrix.cons_val_one, sphereCovDerivE1_frameField hcos hβ,
    sphereCovDerivE2_frameField hα, parallelUnit_dot_self, meridianUnit_dot_self,
    parallelUnit_dot_meridianUnit, meridianUnit_dot_parallelUnit, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, orthoFrameField_dot_self]
  ring

/-- Equality between the Sasaki metric Gram determinant and `1 + γ² + δ²`
(`\eqref{Eq:Integrando_Volume}`). -/
theorem det_sasakiGramMatrix_eq_one_add_geodesicCurv_sq {θ : ℝ → ℝ → ℝ} {α β : ℝ}
    (hcos : Real.cos α ≠ 0) (hβ : DifferentiableAt ℝ (fun β' ↦ θ α β') β)
    (hα : DifferentiableAt ℝ (fun α' ↦ θ α' β) α) :
    (sasakiGramMatrix θ α β).det =
      1 + (geodesicCurvTangent θ α β) ^ 2 + (geodesicCurvOrtho θ α β) ^ 2 := by
  rw [det_sasakiGramMatrix hcos hβ hα, one_add_geodesicCurv_sq_eq hcos hβ hα]

/-- Sasaki area integrand `cos α · √(1 + (tan α + θ₁)² + θ₂²)` in geographic coordinates `(α, β)`
(`\eqref{Eq: Vol_derivatives}`, `\eqref{Eq:Area_Derivatives}`). -/
noncomputable def sasakiAreaIntegrand (θ : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  Real.cos α * Real.sqrt (1 + (Real.tan α + angleDerivE1 θ α β) ^ 2 + (angleDerivE2 θ α β) ^ 2)

theorem sasakiAreaIntegrand_def (θ : ℝ → ℝ → ℝ) (α β : ℝ) :
    sasakiAreaIntegrand θ α β =
      Real.cos α *
        Real.sqrt (1 + (Real.tan α + angleDerivE1 θ α β) ^ 2 + (angleDerivE2 θ α β) ^ 2) := rfl

/-- Area `area(V) = vol(V(A_{α₀}))` of the unit vector field `V = cos θ e₁ + sin θ e₂` on the
spherical annulus `A_{α₀} = [-α₀, α₀] × (0, 2π]` induced by the Sasaki metric on `T¹𝕊²`. -/
noncomputable def annulusArea (α₀ : ℝ) (θ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ α in (-α₀)..α₀, ∫ β in (0 : ℝ)..(2 * Real.pi), sasakiAreaIntegrand θ α β

theorem annulusArea_def (α₀ : ℝ) (θ : ℝ → ℝ → ℝ) :
    annulusArea α₀ θ =
      ∫ α in (-α₀)..α₀, ∫ β in (0 : ℝ)..(2 * Real.pi), sasakiAreaIntegrand θ α β := rfl

end Papers.arxiv_2502_05955
