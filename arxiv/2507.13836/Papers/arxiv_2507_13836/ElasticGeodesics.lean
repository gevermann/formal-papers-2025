module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2507_13836.EmbeddedBundles

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elastic Geodesics in a Force Field and Piecewise-Linear Discretization

Formalization under standard Lean axioms of the geodesic Dirichlet energy and variational geodesic
equation from Section 1 (`\eqref{eq:Dirichlet}`, `\eqref{eq:GeodesicsVariational}`) together with
Section 6.1 of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Sphere projection, normalization retraction, and non-conservative winding force**:
  `sphereOrthProj`, `sphereOrthProj_eq_starProjection`,
  `sphereOrthProj_eq_submersedFiber_starProjection`,
  `mem_sphereSubmersedFiber_iff_sphereOrthProj`, `sphereOrthProjDeriv`,
  `hasFDerivAt_sphereOrthProj`, `sphereNormRetraction`, `norm_add_sq_eq_one_add_norm_sq`,
  `sphereNormRetraction_mem_sphere`, `hasFDerivAt_sphereNormRetraction_zero`, `windingForce`,
  `windingForce_not_symmetric_fderiv`.
- **Parametric interval-integral calculus helpers**:
  `hasDerivAt_const_add_smul`, `hasDerivAt_clm_apply_const`, `hasDerivAt_clm_apply_fun`,
  `hasDerivAt_intervalIntegral_of_continuous`, `hasDerivAt_integral_transported_inner`,
  `hasDerivAt_integral_dual_transport`.
- **Dirichlet energy, admissible curves, and continuous elastic geodesic Newton derivative**:
  `IsAdmissibleCurve`, `isAdmissibleCurve_sphereNormRetraction`, `geodesicDirichletEnergy`,
  `elasticGeodesicResidual`, `elasticGeodesicResidual_zero_force`,
  `hasDerivAt_geodesicDirichletEnergy`, `elasticGeodesicResidual_eq_projected`,
  `elasticGeodesicEuclideanDeriv`, `hasDerivAt_elasticGeodesicResidual`.
- **Piecewise-linear finite-element discretization and Newton system assembly**:
  `hatScalar`, `pwLinear`, `deriv_pwLinear_Ioo`, `integral_inner_deriv_pwLinear_subinterval`,
  `integral_inner_deriv_pwLinear`, `hatBasis`, `pwLinear_hatBasis`, `discreteGeodesicRHS`,
  `discreteGeodesicEuclideanDeriv`, `discreteGeodesicMatrixForm`,
  `discreteGeodesicMatrixForm_eq_add`, `assembledGeodesicRHS`, `assembledGeodesicMatrix`,
  `assembledGeodesicMatrix_eq_zero_of_not_adjacent`, `discreteNewtonNodalDir`,
  `discreteNewtonCurve`, `discreteNewtonCurve_eq_pwLinear`, `mulVec_assembledGeodesicMatrix`,
  `assembledNewtonSystem_iff_variational`, `discreteInfNorm`, `discreteInfNorm_pwLinear_interior`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Equations `\eqref{eq:Dirichlet}` and `\eqref{eq:GeodesicsVariational}` (lines 10–25, 592):
  `IsAdmissibleCurve`, `geodesicDirichletEnergy`, `elasticGeodesicResidual_zero_force`,
  `hasDerivAt_geodesicDirichletEnergy`.
- Section 6.1 (`\label{sec:ElasticGeodesics}`, lines 569–616) and
  `\eqref{eq:covariantDerivativeGeodesics}`: `elasticGeodesicResidual`,
  `elasticGeodesicResidual_eq_projected`, `elasticGeodesicEuclideanDeriv`,
  `hasDerivAt_elasticGeodesicResidual`.
- Discretization and Newton system assembly (lines 618–730, `\eqref{eq:orthbasis}`,
  `\eqref{eq:NewtonAb}`, `\eqref{eq:DiscretizationRHS}`,
  `\eqref{eq:DiscretizedEuclideanDerivative}`, `\eqref{eq:DiscretizationMatrix}`):
  `hatScalar`, `pwLinear`, `integral_inner_deriv_pwLinear`, `hatBasis`, `discreteGeodesicRHS`,
  `discreteGeodesicEuclideanDeriv`, `discreteGeodesicMatrixForm`, `assembledGeodesicRHS`,
  `assembledGeodesicMatrix`, `assembledGeodesicMatrix_eq_zero_of_not_adjacent`,
  `discreteNewtonNodalDir`, `discreteNewtonCurve`, `mulVec_assembledGeodesicMatrix`,
  `assembledNewtonSystem_iff_variational`.
- Numerical sphere setting (lines 731–810, `\eqref{eq:pointwiseRetraction}`):
  `discreteInfNorm`, `windingForce`, `windingForce_not_symmetric_fderiv`, `sphereOrthProj`,
  `sphereOrthProj_eq_submersedFiber_starProjection`, `sphereOrthProjDeriv`,
  `sphereNormRetraction`, `isAdmissibleCurve_sphereNormRetraction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2507_13836

/-! ### Sphere orthogonal projection, normalization retraction, and winding force -/

section SphereGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection onto the hyperplane orthogonal to `y`: `Id - ⟪y, ·⟫ • y`. -/
noncomputable def sphereOrthProj (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y

/-- Definitional formula for `sphereOrthProj`. -/
theorem sphereOrthProj_def (y : E) :
    sphereOrthProj y = ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y := rfl

@[simp, grind =]
theorem sphereOrthProj_apply (y u : E) : sphereOrthProj y u = u - ⟪y, u⟫_ℝ • y := rfl

/-- `sphereOrthProj y` fixes every vector orthogonal to `y`. -/
theorem sphereOrthProj_eq_self_of_inner_eq_zero {y v : E} (hv : ⟪y, v⟫_ℝ = 0) :
    sphereOrthProj y v = v := by simp [hv]

/-- For unit `y`, the image of `sphereOrthProj y` is orthogonal to `y`. -/
theorem inner_sphereOrthProj_left {y : E} (hy : ‖y‖ = 1) (u : E) :
    ⟪y, sphereOrthProj y u⟫_ℝ = 0 := by
  simp [sphereOrthProj_apply, inner_sub_right, inner_smul_right, hy]

/-- For unit `y`, `sphereOrthProj y` annihilates `y`. -/
theorem sphereOrthProj_self {y : E} (hy : ‖y‖ = 1) : sphereOrthProj y y = 0 := by
  simp [sphereOrthProj_apply, hy]

/-- For unit `y`, `sphereOrthProj y` is pointwise idempotent. -/
theorem sphereOrthProj_idem {y : E} (hy : ‖y‖ = 1) (u : E) :
    sphereOrthProj y (sphereOrthProj y u) = sphereOrthProj y u :=
  sphereOrthProj_eq_self_of_inner_eq_zero (inner_sphereOrthProj_left hy u)

/-- For unit `y`, `sphereOrthProj y` is idempotent as a continuous linear operator. -/
theorem sphereOrthProj_comp_self {y : E} (hy : ‖y‖ = 1) :
    (sphereOrthProj y).comp (sphereOrthProj y) = sphereOrthProj y := by
  ext u; exact sphereOrthProj_idem hy u

/-- For unit `y`, `sphereOrthProj y` equals `(ℝ ∙ y)ᗮ.starProjection`. -/
theorem sphereOrthProj_eq_starProjection {y : E} (hy : ‖y‖ = 1) :
    sphereOrthProj y = (ℝ ∙ y)ᗮ.starProjection := by
  have : CompleteSpace (ℝ ∙ y) := FiniteDimensional.completeSpace ℝ (ℝ ∙ y)
  rw [Submodule.starProjection_orthogonal (ℝ ∙ y)]
  ext u; simp [Submodule.starProjection_unit_singleton ℝ hy u]

/-- On the unit 2-sphere `S² ⊂ ℝ³`, `sphereOrthProj y` agrees with the orthogonal projection
`starProjection` onto the submersed tangent fibre `submersedFiber sphereConstraintDeriv y`. -/
theorem sphereOrthProj_eq_submersedFiber_starProjection
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereOrthProj (y : EuclideanSpace ℝ (Fin 3)) =
      (submersedFiber sphereConstraintDeriv y).starProjection := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [sphereOrthProj_eq_starProjection hy]
  have hSub := sphereSubmersedFiber_eq y
  exact Eq.symm (by
    generalize_proofs h1 h2
    revert h1
    rw [hSub]
    intro _
    rfl)

/-- Membership in the submersed sphere tangent fibre `submersedFiber sphereConstraintDeriv y` is
equivalent to invariance under `sphereOrthProj y`. -/
theorem mem_sphereSubmersedFiber_iff_sphereOrthProj
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ submersedFiber sphereConstraintDeriv y ↔
      sphereOrthProj (y : EuclideanSpace ℝ (Fin 3)) v = v := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [mem_submersedFiber_iff, sphereConstraintDeriv_apply]
  constructor
  · intro h
    have h0 : ⟪(y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ = 0 := by linarith
    exact sphereOrthProj_eq_self_of_inner_eq_zero h0
  · intro hv
    have h0 : ⟪(y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ = 0 := by
      rw [← hv]
      exact inner_sphereOrthProj_left hy v
    rw [h0, mul_zero]

/-- Fréchet derivative of `y ↦ sphereOrthProj y` at `y`: `v u ↦ -(⟪v, u⟫ • y) - (⟪y, u⟫ • v)`. -/
noncomputable def sphereOrthProjDeriv (y : E) : E →L[ℝ] E →L[ℝ] E :=
  -((ContinuousLinearMap.smulRightL ℝ E E).flip y ∘L (innerSL ℝ : E →L[ℝ] StrongDual ℝ E) +
    ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ y))

/-- Definitional formula for `sphereOrthProjDeriv`. -/
theorem sphereOrthProjDeriv_def (y : E) :
    sphereOrthProjDeriv y =
      -((ContinuousLinearMap.smulRightL ℝ E E).flip y ∘L (innerSL ℝ : E →L[ℝ] StrongDual ℝ E) +
        ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ y)) := rfl

@[simp, grind =]
theorem sphereOrthProjDeriv_apply (y v u : E) :
    sphereOrthProjDeriv y v u = -(⟪v, u⟫_ℝ • y) - (⟪y, u⟫_ℝ • v) := by
  simp [sphereOrthProjDeriv_def]; abel

/-- `sphereOrthProj` has Fréchet derivative `sphereOrthProjDeriv` at every `y : E`. -/
theorem hasFDerivAt_sphereOrthProj (y : E) :
    HasFDerivAt (sphereOrthProj (E := E)) (sphereOrthProjDeriv y) y := by
  let S : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)
  have hS : HasFDerivAt (fun x : E ↦ S x x)
      ((S y).comp (ContinuousLinearMap.id ℝ E) + S.flip y) y :=
    S.hasFDerivAt.clm_apply (hasFDerivAt_id y)
  have hProj : (sphereOrthProj (E := E)) = fun x ↦ ContinuousLinearMap.id ℝ E - S x x := by
    ext x u; rfl
  rw [hProj]
  convert (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) y).sub hS using 1
  ext v u; simp [S, sphereOrthProjDeriv_apply]; abel

/-- Exact `fderiv` formula for `sphereOrthProj`. -/
@[simp]
theorem fderiv_sphereOrthProj (y : E) :
    fderiv ℝ (sphereOrthProj (E := E)) y = sphereOrthProjDeriv y :=
  (hasFDerivAt_sphereOrthProj y).fderiv

/-- `sphereOrthProj` is infinitely smooth on `E`. -/
theorem contDiff_sphereOrthProj {n : WithTop ℕ∞} : ContDiff ℝ n (sphereOrthProj (E := E)) := by
  let S : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)
  have hProj : (sphereOrthProj (E := E)) = fun x ↦ ContinuousLinearMap.id ℝ E - S x x := by
    ext x u; rfl
  rw [hProj]
  exact contDiff_const.sub (S.contDiff.clm_apply contDiff_id)

/-- Pointwise normalization retraction `R_y(v) = ‖y + v‖⁻¹ • (y + v)` on the unit sphere. -/
noncomputable def sphereNormRetraction (y v : E) : E := ‖y + v‖⁻¹ • (y + v)

/-- Definitional formula for `sphereNormRetraction`. -/
theorem sphereNormRetraction_def (y v : E) :
    sphereNormRetraction y v = ‖y + v‖⁻¹ • (y + v) := rfl

@[simp, grind =]
theorem sphereNormRetraction_apply (y v : E) :
    sphereNormRetraction y v = ‖y + v‖⁻¹ • (y + v) := rfl

/-- Pythagorean identity `‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2` for unit `y` and orthogonal `v`. -/
theorem norm_add_sq_eq_one_add_norm_sq {y v : E} (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) :
    ‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by simp [norm_add_sq_real, hy, hv]

/-- For unit `y` and `⟪y, v⟫ = 0`, `sphereNormRetraction y v` lies on the unit sphere. -/
theorem sphereNormRetraction_mem_sphere {y v : E} (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) :
    sphereNormRetraction y v ∈ Metric.sphere (0 : E) 1 := by
  have hsq : ‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := norm_add_sq_eq_one_add_norm_sq hy hv
  have hne : ‖y + v‖ ≠ 0 := fun h ↦ by
    have : (1 : ℝ) + ‖v‖ ^ 2 = 0 := by simpa [h] using hsq.symm
    linarith [sq_nonneg ‖v‖]
  have hpos : 0 < ‖y + v‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
  rw [mem_sphere_zero_iff_norm, sphereNormRetraction_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Zero-step retraction identity: `sphereNormRetraction y 0 = y` for unit `y`. -/
theorem sphereNormRetraction_zero {y : E} (hy : ‖y‖ = 1) : sphereNormRetraction y 0 = y := by
  simp [hy]

/-- For unit `y`, `sphereNormRetraction y` has Fréchet derivative `sphereOrthProj y` at `0`. -/
theorem hasFDerivAt_sphereNormRetraction_zero {y : E} (hy : ‖y‖ = 1) :
    HasFDerivAt (sphereNormRetraction y) (sphereOrthProj y) 0 := by
  have hAdd : HasFDerivAt (fun v : E ↦ y + v) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add y
  have hNormSq : HasFDerivAt (fun v : E ↦ ‖y + v‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) 0 :=
    hAdd.norm_sq.congr_fderiv (by ext v; simp)
  have hSqrt : HasFDerivAt (fun v : E ↦ ‖y + v‖) (innerSL ℝ y) 0 := by
    have h1 : ‖y + (0 : E)‖ ^ 2 ≠ 0 := by simp [hy]
    have h0 : HasFDerivAt (fun v : E ↦ Real.sqrt (‖y + v‖ ^ 2)) (innerSL ℝ y) 0 :=
      ((Real.hasDerivAt_sqrt h1).comp_hasFDerivAt 0 hNormSq).congr_fderiv (by ext v; simp [hy])
    exact h0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg (y + v))).symm)
  have hInv : HasFDerivAt (fun v : E ↦ ‖y + v‖⁻¹) (-innerSL ℝ y) 0 := by
    have h1 : ‖y + (0 : E)‖ ≠ 0 := by simp [hy]
    refine ((hasFDerivAt_inv h1).comp 0 hSqrt).congr_fderiv ?_
    ext v; simp [hy]
  refine ((hInv.smul hAdd).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  ext v; simp [hy]; abel

/-- First-order consistency of `sphereNormRetraction` on the tangent space: for unit `y` and `v`
orthogonal to `y`, the directional derivative of `sphereNormRetraction y` at `0` along `v` is
`v`. -/
theorem fderiv_sphereNormRetraction_zero_of_inner_eq_zero {y v : E}
    (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) : fderiv ℝ (sphereNormRetraction y) 0 v = v := by
  rw [(hasFDerivAt_sphereNormRetraction_zero hy).fderiv]
  exact sphereOrthProj_eq_self_of_inner_eq_zero hv

/-- Scaled non-conservative winding force field on `ℝ³`:
`ω(y) = (3 y₂ / (y₀² + y₁²)) ⟪(-y₁, y₀, 0), ·⟫`. -/
noncomputable def windingForce (y : EuclideanSpace ℝ (Fin 3)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) •
    innerSL ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-y 1, y 0, 0])

/-- Definitional formula for `windingForce`. -/
theorem windingForce_def (y : EuclideanSpace ℝ (Fin 3)) :
    windingForce y =
      (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) •
        innerSL ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-y 1, y 0, 0]) := rfl

@[simp, grind =]
theorem windingForce_apply (y v : EuclideanSpace ℝ (Fin 3)) :
    windingForce y v = (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) * (-y 1 * v 0 + y 0 * v 1) := by
  rw [windingForce_def, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

/-- Fréchet derivative of `windingForce` at the equatorial base point `(1, 0, 0)`. -/
theorem hasFDerivAt_windingForce_base :
    let y₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
    HasFDerivAt windingForce
      (((3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).smulRight (innerSL ℝ e₁))
      y₀ := by
  intro y₀ e₁
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let num : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 3 * y 2
  let den : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let vec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (-y 1) • y₀ + (y 0) • e₁
  have hNum : HasFDerivAt num ((3 : ℝ) • p2) y₀ := p2.hasFDerivAt.const_mul 3
  have hDen : HasFDerivAt den ((2 : ℝ) • p0) y₀ := by
    refine ((p0.hasFDerivAt.pow 2).fun_add (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
    ext u; simp [p0, p1, y₀]
  have hDen0 : den y₀ ≠ 0 := by simp [den, y₀]
  have hScal : HasFDerivAt (fun y ↦ num y / den y) ((3 : ℝ) • p2) y₀ := by
    have hInv : HasFDerivAt (fun y ↦ (den y)⁻¹) ((-(2 : ℝ)) • p0) y₀ := by
      refine ((hasFDerivAt_inv hDen0).comp y₀ hDen).congr_fderiv ?_
      ext u; simp [den, y₀, p0]
    refine ((hNum.fun_mul hInv).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (num y) (den y)).symm)
    ext u; simp [num, den, y₀, p2]
  have hVec : HasFDerivAt (fun y ↦ innerSL ℝ (vec y))
      ((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).comp
        (((-p1).smulRight y₀) + (p0.smulRight e₁))) y₀ :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp y₀
      ((p1.hasFDerivAt.fun_neg.smul_const y₀).fun_add (p0.hasFDerivAt.smul_const e₁))
  have hVecY0 : vec y₀ = e₁ := by ext i; fin_cases i <;> simp [vec, y₀, e₁]
  have hScalY0 : num y₀ / den y₀ = 0 := by simp [num, den, y₀]
  refine ((hScal.smul hVec).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)
  · ext u v; simp [hScalY0, hVecY0, p2]
  · have hVecEq : vec u = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-u 1, u 0, 0] := by
      ext i; fin_cases i <;> simp [vec, y₀, e₁]
    change windingForce u = (num u / den u) • innerSL ℝ (vec u)
    rw [windingForce_def, hVecEq]

/-- Non-conservativity of `windingForce`: at `y₀ = (1, 0, 0) ∈ S²` with tangent vectors
`e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)`, `fderiv ℝ windingForce y₀` is asymmetric (`3 ≠ 0`). -/
theorem windingForce_not_symmetric_fderiv :
    let y₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]
    y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ⟪y₀, e₁⟫_ℝ = 0 ∧ ⟪y₀, e₂⟫_ℝ = 0 ∧
      fderiv ℝ windingForce y₀ e₂ e₁ = 3 ∧ fderiv ℝ windingForce y₀ e₁ e₂ = 0 ∧
      fderiv ℝ windingForce y₀ e₂ e₁ ≠ fderiv ℝ windingForce y₀ e₁ e₂ := by
  intro y₀ e₁ e₂
  have hy₀ : y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, y₀]
  have he₁ : ⟪y₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, y₀, e₁]
  have he₂ : ⟪y₀, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, y₀, e₂]
  have hfderiv : fderiv ℝ windingForce y₀ =
      ((3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).smulRight (innerSL ℝ e₁) :=
    hasFDerivAt_windingForce_base.fderiv
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₁]
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₁, e₂]
  have h21 : fderiv ℝ windingForce y₀ e₂ e₁ = 3 := by
    rw [hfderiv, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, he11]
    simp [e₂]
  have h12 : fderiv ℝ windingForce y₀ e₁ e₂ = 0 := by
    rw [hfderiv, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, he12]
    simp
  exact ⟨hy₀, he₁, he₂, h21, h12, by rw [h21, h12]; norm_num⟩

end SphereGeometry

/-! ### Parametric interval-integral calculus helpers -/

section CalculusHelpers

/-- Scalar-line derivative of `x ↦ a + x • b` in a real normed space. -/
theorem hasDerivAt_const_add_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : G) (ε : ℝ) : HasDerivAt (fun x : ℝ ↦ a + x • b) b ε := by
  simpa using (hasDerivAt_const ε a).fun_add ((hasDerivAt_id ε).smul_const b)

/-- Derivative of applying a differentiable curve of continuous linear maps to a fixed vector. -/
theorem hasDerivAt_clm_apply_const {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ → E →L[ℝ] G} {c' : E →L[ℝ] G} {ε : ℝ} (hc : HasDerivAt c c' ε) (u : E) :
    HasDerivAt (fun x ↦ c x u) (c' u) ε := by
  simpa using (hc.hasFDerivAt.clm_apply (hasFDerivAt_const u ε)).hasDerivAt

/-- Product rule for applying a differentiable curve of continuous linear maps to a differentiable
vector-valued curve. -/
theorem hasDerivAt_clm_apply_fun {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℝ → E →L[ℝ] G} {c' : E →L[ℝ] G} {u : ℝ → E} {u' : E} {ε : ℝ}
    (hc : HasDerivAt c c' ε) (hu : HasDerivAt u u' ε) :
    HasDerivAt (fun x ↦ c x (u x)) (c ε u' + c' (u ε)) ε := by
  simpa using (hc.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt

private theorem transportedCurve_deriv_properties {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → E →L[ℝ] E} {γ δγ φ : ℝ → E}
    (hP : ContDiff ℝ 2 P) (hγ : ContDiff ℝ 2 γ)
    (hδγ : ContDiff ℝ 2 δγ) (hφ : ContDiff ℝ 2 φ) :
    ∃ (dψdt d2ψdεdt : ℝ → ℝ → E),
      Continuous dψdt.uncurry ∧ Continuous d2ψdεdt.uncurry ∧
      (∀ ε t, deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t = dψdt ε t) ∧
      (∀ ε t, HasDerivAt (fun x ↦ dψdt x t) (d2ψdεdt ε t) ε) ∧
      (∀ t, d2ψdεdt 0 t = deriv (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) t) := by
  let dψdt : ℝ → ℝ → E := fun ε t ↦
    fderiv ℝ P (γ t + ε • δγ t) (deriv γ t + ε • deriv δγ t) (φ t) +
      P (γ t + ε • δγ t) (deriv φ t)
  let d2ψdεdt : ℝ → ℝ → E := fun ε t ↦
    fderiv ℝ (fderiv ℝ P) (γ t + ε • δγ t) (δγ t) (deriv γ t + ε • deriv δγ t) (φ t) +
      fderiv ℝ P (γ t + ε • δγ t) (deriv δγ t) (φ t) +
      fderiv ℝ P (γ t + ε • δγ t) (δγ t) (deriv φ t)
  have hcCont : Continuous (fun p : ℝ × ℝ ↦ γ p.2 + p.1 • δγ p.2) :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδγ.continuous.comp continuous_snd))
  have hdcCont : Continuous (fun p : ℝ × ℝ ↦ deriv γ p.2 + p.1 • deriv δγ p.2) :=
    ((hγ.continuous_deriv one_le_two).comp continuous_snd).add
      (continuous_fst.smul ((hδγ.continuous_deriv one_le_two).comp continuous_snd))
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hdψCont : Continuous dψdt.uncurry :=
    (((hDP.continuous.comp hcCont).clm_apply hdcCont).clm_apply
      (hφ.continuous.comp continuous_snd)).add
      ((hP.continuous.comp hcCont).clm_apply
        ((hφ.continuous_deriv one_le_two).comp continuous_snd))
  have hd2ψCont : Continuous d2ψdεdt.uncurry :=
    ((((((hDP.continuous_fderiv one_ne_zero).comp hcCont).clm_apply
        (hδγ.continuous.comp continuous_snd)).clm_apply hdcCont).clm_apply
        (hφ.continuous.comp continuous_snd)).add
      (((hDP.continuous.comp hcCont).clm_apply
        ((hδγ.continuous_deriv one_le_two).comp continuous_snd)).clm_apply
        (hφ.continuous.comp continuous_snd))).add
      (((hDP.continuous.comp hcCont).clm_apply (hδγ.continuous.comp continuous_snd)).clm_apply
        ((hφ.continuous_deriv one_le_two).comp continuous_snd))
  have hdψ : ∀ ε t, deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t = dψdt ε t := fun ε t ↦ by
    have hct := (hγ.differentiable (by simp) t).hasDerivAt.fun_add
      ((hδγ.differentiable (by simp) t).hasDerivAt.const_smul ε)
    have hPt := (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hct
    simpa [dψdt, add_comm] using
      (hasDerivAt_clm_apply_fun hPt (hφ.differentiable (by simp) t).hasDerivAt).deriv
  have hd2ψ : ∀ ε t, HasDerivAt (fun x ↦ dψdt x t) (d2ψdεdt ε t) ε := fun ε t ↦ by
    have hcx := hasDerivAt_const_add_smul (γ t) (δγ t) ε
    have hDPx : HasDerivAt (fun x ↦ fderiv ℝ P (γ t + x • δγ t))
        (fderiv ℝ (fderiv ℝ P) (γ t + ε • δγ t) (δγ t)) ε :=
      (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hcx
    have hTerm12 := hasDerivAt_clm_apply_const
      (hasDerivAt_clm_apply_fun hDPx (hasDerivAt_const_add_smul (deriv γ t) (deriv δγ t) ε)) (φ t)
    have hPx : HasDerivAt (fun x ↦ P (γ t + x • δγ t))
        (fderiv ℝ P (γ t + ε • δγ t) (δγ t)) ε :=
      (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε hcx
    have h123 := hTerm12.fun_add (hasDerivAt_clm_apply_const hPx (deriv φ t))
    convert h123 using 1; simp [d2ψdεdt]; abel
  have hSymm : ∀ t, d2ψdεdt 0 t = deriv (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) t := fun t ↦ by
    have hDPt : HasDerivAt (fun s ↦ fderiv ℝ P (γ s))
        (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t)) t :=
      (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt
    have h12 := hasDerivAt_clm_apply_fun hDPt (hδγ.differentiable (by simp) t).hasDerivAt
    have h123 : HasDerivAt (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) _ t :=
      hasDerivAt_clm_apply_fun h12 (hφ.differentiable (by simp) t).hasDerivAt
    have hSchwarz : fderiv ℝ (fderiv ℝ P) (γ t) (δγ t) (deriv γ t) =
        fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) :=
      (hP.contDiffAt.isSymmSndFDerivAt (by simp)).eq (δγ t) (deriv γ t)
    rw [h123.deriv]
    simp [d2ψdεdt, hSchwarz]
    abel
  exact ⟨dψdt, d2ψdεdt, hdψCont, hd2ψCont, hdψ, hd2ψ, hSymm⟩

/-- Leibniz differentiation under the interval integral at `ε = 0` for jointly continuous
integrands `G` and parameter derivatives `G'`. -/
theorem hasDerivAt_intervalIntegral_of_continuous {a b : ℝ} {G G' : ℝ → ℝ → ℝ}
    (hG : Continuous G.uncurry) (hG' : Continuous G'.uncurry)
    (hderiv : ∀ ε t, HasDerivAt (fun x ↦ G x t) (G' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in a..b, G ε t) (∫ t in a..b, G' 0 t) (0 : ℝ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc a b) hG'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun ε ↦
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hG'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
      exact hC (ε, t) ⟨⟨hε.1.le, hε.2.le⟩, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ε _ ↦ hderiv ε t)).2

/-- Derivative at `ε = 0` of the weighted inner-product integral along a projection-transported
test curve `s ↦ P (v s + ε • δv s) (φv s)`. -/
theorem hasDerivAt_integral_transported_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℝ} (hab : a ≠ b) {σ : ℝ → ℝ}
    {P : E → E →L[ℝ] E} {v δv φv : ℝ → E} (hσ : Continuous σ) (hP : ContDiff ℝ 2 P)
    (hv : ContDiff ℝ 2 v) (hδv : ContDiff ℝ 2 δv) (hφv : ContDiff ℝ 2 φv)
    (hPφ : ∀ t ∈ Set.uIcc a b, P (v t) (φv t) = φv t) :
    HasDerivAt
      (fun ε ↦ ∫ t in a..b, σ t * ⟪deriv (fun s ↦ v s + ε • δv s) t,
          deriv (fun s ↦ P (v s + ε • δv s) (φv s)) t⟫_ℝ)
      ((∫ t in a..b, σ t * ⟪deriv δv t, deriv φv t⟫_ℝ) +
        ∫ t in a..b, σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      (0 : ℝ) := by
  obtain ⟨dψdt, d2ψdεdt, hdψCont, hd2ψCont, hdψ, hd2ψ, hSymm⟩ :=
    transportedCurve_deriv_properties hP hv hδv hφv
  let G : ℝ → ℝ → ℝ := fun ε t ↦ σ t * ⟪deriv v t + ε • deriv δv t, dψdt ε t⟫_ℝ
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    σ t * (⟪deriv v t + ε • deriv δv t, d2ψdεdt ε t⟫_ℝ + ⟪deriv δv t, dψdt ε t⟫_ℝ)
  have hdvCont : Continuous (fun q : ℝ × ℝ ↦ deriv v q.2 + q.1 • deriv δv q.2) :=
    ((hv.continuous_deriv one_le_two).comp continuous_snd).add
      (continuous_fst.smul ((hδv.continuous_deriv one_le_two).comp continuous_snd))
  have hIntDeriv :=
    hasDerivAt_intervalIntegral_of_continuous (a := a) (b := b) (G := G) (G' := G')
      ((hσ.comp continuous_snd).mul (hdvCont.inner hdψCont))
      ((hσ.comp continuous_snd).mul ((hdvCont.inner hd2ψCont).add
        (((hδv.continuous_deriv one_le_two).comp continuous_snd).inner hdψCont)))
      (fun ε t ↦ ((hasDerivAt_const_add_smul (deriv v t) (deriv δv t) ε).inner ℝ
        (hd2ψ ε t)).const_mul (σ t))
  have hFunEq : (fun ε ↦ ∫ t in a..b, σ t * ⟪deriv (fun s ↦ v s + ε • δv s) t,
      deriv (fun s ↦ P (v s + ε • δv s) (φv s)) t⟫_ℝ) = fun ε ↦ ∫ t in a..b, G ε t := by
    ext ε; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdv : deriv (fun s ↦ v s + ε • δv s) t = deriv v t + ε • deriv δv t :=
      ((hv.differentiable (by simp) t).hasDerivAt.fun_add
        ((hδv.differentiable (by simp) t).hasDerivAt.const_smul ε)).deriv
    rw [hdv, hdψ ε t]
  have hCompP : Differentiable ℝ (fun s ↦ P (v s) (φv s)) := fun s ↦
    ((hP.differentiable (by simp) _).comp s (hv.differentiable (by simp) s)).clm_apply
      (hφv.differentiable (by simp) s)
  have hdPφ : ∀ t ∈ Set.uIcc a b, dψdt 0 t = deriv φv t := fun t ht ↦ by
    rw [← hdψ 0 t]; simp only [zero_smul, add_zero]
    have huniq := (uniqueDiffOn_Icc (min_lt_max.mpr hab)).uniqueDiffWithinAt ht
    rw [← (hCompP t).hasDerivAt.hasDerivWithinAt.derivWithin huniq,
      ← (hφv.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin huniq]
    exact derivWithin_congr hPφ (hPφ t ht)
  have hI1 : IntervalIntegrable (fun t ↦ σ t * ⟪deriv δv t, deriv φv t⟫_ℝ)
      MeasureTheory.volume a b :=
    (hσ.mul ((hδv.continuous_deriv one_le_two).inner
      (hφv.continuous_deriv one_le_two))).intervalIntegrable a b
  have hI2 : IntervalIntegrable
      (fun t ↦ σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      MeasureTheory.volume a b := by
    have hSymmCont : Continuous (fun t ↦ deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t) := by
      have hEq : (fun t ↦ deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t) = d2ψdεdt 0 := by
        ext t; exact (hSymm t).symm
      rw [hEq]; exact hd2ψCont.comp (continuous_const.prodMk continuous_id)
    exact (hσ.mul ((hv.continuous_deriv one_le_two).inner hSymmCont)).intervalIntegrable a b
  have hEqOn : Set.EqOn (G' 0)
      (fun t ↦ σ t * ⟪deriv δv t, deriv φv t⟫_ℝ +
        σ t * ⟪deriv v t, deriv (fun s ↦ fderiv ℝ P (v s) (δv s) (φv s)) t⟫_ℝ)
      (Set.uIcc a b) := fun t ht ↦ by
    simp only [G', zero_smul, add_zero]; rw [hSymm t, hdPφ t ht]; ring
  rw [hFunEq]; convert hIntDeriv using 1; symm
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_add hI1 hI2]

/-- Derivative at `ε = 0` of the dual pairing integral along a projection-transported test curve
`t ↦ P (γ t + ε • δγ t) (φ t)`. -/
theorem hasDerivAt_integral_dual_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {α α' : ℝ → ℝ → StrongDual ℝ E}
    {P : E → E →L[ℝ] E} {γ δγ φ : ℝ → E}
    (hα : Continuous α.uncurry) (hα' : Continuous α'.uncurry)
    (hdα : ∀ ε t, HasDerivAt (fun x ↦ α x t) (α' ε t) ε)
    (hP : ContDiff ℝ 2 P) (hγ : ContDiff ℝ 2 γ) (hδγ : ContDiff ℝ 2 δγ) (hφ : ContDiff ℝ 2 φ)
    (hPφ : ∀ t ∈ Set.uIcc a b, P (γ t) (φ t) = φ t) :
    HasDerivAt
      (fun ε ↦ ∫ t in a..b, α ε t (P (γ t + ε • δγ t) (φ t)))
      ((∫ t in a..b, α' 0 t (φ t)) + ∫ t in a..b, α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t)))
      (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε t ↦ α ε t (P (γ t + ε • δγ t) (φ t))
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    α ε t (fderiv ℝ P (γ t + ε • δγ t) (δγ t) (φ t)) + α' ε t (P (γ t + ε • δγ t) (φ t))
  have hcCont : Continuous (fun q : ℝ × ℝ ↦ γ q.2 + q.1 • δγ q.2) :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδγ.continuous.comp continuous_snd))
  have hψCont : Continuous (fun q : ℝ × ℝ ↦ P (γ q.2 + q.1 • δγ q.2) (φ q.2)) :=
    (hP.continuous.comp hcCont).clm_apply (hφ.continuous.comp continuous_snd)
  have hIntDeriv :=
    hasDerivAt_intervalIntegral_of_continuous (a := a) (b := b) (G := G) (G' := G')
      (hα.clm_apply hψCont)
      ((hα.clm_apply ((((hP.continuous_fderiv (by simp)).comp hcCont).clm_apply
        (hδγ.continuous.comp continuous_snd)).clm_apply (hφ.continuous.comp continuous_snd))).add
        (hα'.clm_apply hψCont))
      (fun ε t ↦ hasDerivAt_clm_apply_fun (hdα ε t) (hasDerivAt_clm_apply_const
        ((hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε
          (hasDerivAt_const_add_smul (γ t) (δγ t) ε)) (φ t)))
  have hI1 : IntervalIntegrable (fun t ↦ α' 0 t (φ t)) MeasureTheory.volume a b :=
    ((hα'.comp (continuous_const.prodMk continuous_id)).clm_apply
      hφ.continuous).intervalIntegrable a b
  have hI2 : IntervalIntegrable (fun t ↦ α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t)))
      MeasureTheory.volume a b :=
    ((hα.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((((hP.continuous_fderiv (by simp)).comp hγ.continuous).clm_apply
        hδγ.continuous).clm_apply hφ.continuous)).intervalIntegrable a b
  have hEqOn : Set.EqOn (G' 0)
      (fun t ↦ α' 0 t (φ t) + α 0 t (fderiv ℝ P (γ t) (δγ t) (φ t))) (Set.uIcc a b) :=
    fun t ht ↦ by simp only [G', zero_smul, add_zero]; rw [hPφ t ht, add_comm]
  convert hIntDeriv using 1; symm
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_add hI1 hI2]

end CalculusHelpers

/-! ### Dirichlet energy, admissible curves, and continuous elastic geodesic Newton derivative -/

section ElasticGeodesics

/-- Admissibility of a curve `γ : ℝ → E` on `Set.uIcc 0 T` taking values in `M ⊆ E` and connecting
boundary points `γ 0 = γ₀` and `γ T = γT`. -/
def IsAdmissibleCurve {E : Type*} (M : Set E) (T : ℝ) (γ₀ γT : E) (γ : ℝ → E) : Prop :=
  γ 0 = γ₀ ∧ γ T = γT ∧ ∀ t ∈ Set.uIcc 0 T, γ t ∈ M
theorem isAdmissibleCurve_def {E : Type*} (M : Set E) (T : ℝ) (γ₀ γT : E) (γ : ℝ → E) :
    IsAdmissibleCurve M T γ₀ γT γ =
      (γ 0 = γ₀ ∧ γ T = γT ∧ ∀ t ∈ Set.uIcc 0 T, γ t ∈ M) := rfl
@[simp, grind =]
theorem isAdmissibleCurve_iff {E : Type*} (M : Set E) (T : ℝ) (γ₀ γT : E) (γ : ℝ → E) :
    IsAdmissibleCurve M T γ₀ γT γ ↔
      γ 0 = γ₀ ∧ γ T = γT ∧ ∀ t ∈ Set.uIcc 0 T, γ t ∈ M := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise sphere normalization retraction preserves `IsAdmissibleCurve` on the unit sphere for
any tangent perturbation `δγ` vanishing at the endpoints `0` and `T`. -/
theorem isAdmissibleCurve_sphereNormRetraction {T : ℝ} {γ₀ γT : E} {γ δγ : ℝ → E}
    (hγ : IsAdmissibleCurve (Metric.sphere (0 : E) 1) T γ₀ γT γ)
    (hδ0 : δγ 0 = 0) (hδT : δγ T = 0)
    (htan : ∀ t ∈ Set.uIcc 0 T, ⟪γ t, δγ t⟫_ℝ = 0) :
    IsAdmissibleCurve (Metric.sphere (0 : E) 1) T γ₀ γT
      (fun t ↦ sphereNormRetraction (γ t) (δγ t)) := by
  rcases hγ with ⟨h0, hT, hmem⟩
  have hnorm0 : ‖γ 0‖ = 1 := mem_sphere_zero_iff_norm.mp (hmem 0 Set.left_mem_uIcc)
  have hnormT : ‖γ T‖ = 1 := mem_sphere_zero_iff_norm.mp (hmem T Set.right_mem_uIcc)
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [hδ0, sphereNormRetraction_zero hnorm0, h0]
  · dsimp only; rw [hδT, sphereNormRetraction_zero hnormT, hT]
  · exact sphereNormRetraction_mem_sphere (mem_sphere_zero_iff_norm.mp (hmem t ht)) (htan t ht)

/-- Dirichlet energy `(1 / 2) * ∫₀ᵀ ‖γ'(t)‖² dt` of a curve `γ : ℝ → E` on `[0, T]`. -/
noncomputable def geodesicDirichletEnergy (T : ℝ) (γ : ℝ → E) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv γ t‖ ^ 2
theorem geodesicDirichletEnergy_def (T : ℝ) (γ : ℝ → E) :
    geodesicDirichletEnergy T γ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖deriv γ t‖ ^ 2 := rfl

/-- Weak variational residual `F(γ)φ = ∫₀ᵀ (⟪γ'(t), φ'(t)⟫ + ω(γ(t))(φ(t))) dt` for an elastic
geodesic in a force field `ω`. -/
noncomputable def elasticGeodesicResidual (T : ℝ) (ω : E → StrongDual ℝ E) (γ φ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, (⟪deriv γ t, deriv φ t⟫_ℝ + ω (γ t) (φ t))
theorem elasticGeodesicResidual_def (T : ℝ) (ω : E → StrongDual ℝ E) (γ φ : ℝ → E) :
    elasticGeodesicResidual T ω γ φ =
      ∫ t in (0 : ℝ)..T, (⟪deriv γ t, deriv φ t⟫_ℝ + ω (γ t) (φ t)) := rfl

/-- For zero external force `ω = 0`, `elasticGeodesicResidual` reduces to the classical
variational geodesic pairing `∫₀ᵀ ⟪γ'(t), φ'(t)⟫ dt`. -/
@[simp]
theorem elasticGeodesicResidual_zero_force (T : ℝ) (γ φ : ℝ → E) :
    elasticGeodesicResidual T 0 γ φ = ∫ t in (0 : ℝ)..T, ⟪deriv γ t, deriv φ t⟫_ℝ := by
  simp [elasticGeodesicResidual_def]

/-- First variation of `geodesicDirichletEnergy`: differentiating `geodesicDirichletEnergy` along
`γ + ε • φ` at `ε = 0` yields `elasticGeodesicResidual T 0 γ φ`. -/
theorem hasDerivAt_geodesicDirichletEnergy {T : ℝ} {γ φ : ℝ → E}
    (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ) :
    HasDerivAt (fun ε ↦ geodesicDirichletEnergy T (fun t ↦ γ t + ε • φ t))
      (elasticGeodesicResidual T 0 γ φ) (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε t ↦ (1 / 2 : ℝ) * ‖deriv γ t + ε • deriv φ t‖ ^ 2
  let G' : ℝ → ℝ → ℝ := fun ε t ↦ ⟪deriv γ t + ε • deriv φ t, deriv φ t⟫_ℝ
  have hdcCont : Continuous (fun q : ℝ × ℝ ↦ deriv γ q.2 + q.1 • deriv φ q.2) :=
    ((hγ.continuous_deriv le_rfl).comp continuous_snd).add
      (continuous_fst.smul ((hφ.continuous_deriv le_rfl).comp continuous_snd))
  have hIntDeriv :=
    hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := T) (G := G) (G' := G')
      (continuous_const.mul (hdcCont.norm.pow 2))
      (hdcCont.inner ((hφ.continuous_deriv le_rfl).comp continuous_snd))
      (fun ε t ↦ by
        convert ((hasDerivAt_const_add_smul (deriv γ t) (deriv φ t) ε).norm_sq).const_mul
          (1 / 2 : ℝ) using 1
        ring)
  have hFunEq : (fun ε ↦ geodesicDirichletEnergy T (fun t ↦ γ t + ε • φ t)) =
      fun ε ↦ ∫ t in (0 : ℝ)..T, G ε t := by
    ext ε
    rw [geodesicDirichletEnergy_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcd : deriv (fun s ↦ γ s + ε • φ s) t = deriv γ t + ε • deriv φ t :=
      ((hγ.differentiable one_ne_zero t).hasDerivAt.fun_add
        ((hφ.differentiable one_ne_zero t).hasDerivAt.const_smul ε)).deriv
    simp [G, hcd]
  rw [hFunEq]
  simpa [G', elasticGeodesicResidual_zero_force] using hIntDeriv

/-- Projected representation of `elasticGeodesicResidual`: whenever `P (γ t) (φ t) = φ t` along
`Set.uIcc 0 T`, replacing `φ` by `t ↦ P (γ t) (φ t)` leaves the residual unchanged. -/
theorem elasticGeodesicResidual_eq_projected {T : ℝ} {ω : E → StrongDual ℝ E}
    {P : E → E →L[ℝ] E} {γ φ : ℝ → E}
    (hP : ContDiff ℝ 1 P) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hPφ : ∀ t ∈ Set.uIcc 0 T, P (γ t) (φ t) = φ t) :
    elasticGeodesicResidual T ω γ φ =
      elasticGeodesicResidual T ω γ (fun t ↦ P (γ t) (φ t)) := by
  by_cases hT : T = 0
  · subst hT; simp [elasticGeodesicResidual_def]
  have hComp : Differentiable ℝ (fun s ↦ P (γ s) (φ s)) := fun s ↦
    ((hP.differentiable one_ne_zero _).comp s (hγ.differentiable one_ne_zero s)).clm_apply
      (hφ.differentiable one_ne_zero s)
  rw [elasticGeodesicResidual_def, elasticGeodesicResidual_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have huniq := (uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hT))).uniqueDiffWithinAt ht
  have hd : deriv (fun s ↦ P (γ s) (φ s)) t = deriv φ t := by
    rw [← (hComp t).hasDerivAt.hasDerivWithinAt.derivWithin huniq,
      ← (hφ.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin huniq]
    exact derivWithin_congr hPφ (hPφ t ht)
  rw [hd, hPφ t ht]

/-- Ambient Euclidean derivative `F'_{\mathbb{R}^d}(γ)δγ φ = ∫₀ᵀ (⟪δγ'(t), φ'(t)⟫ +
ω'(γ(t))δγ(t)φ(t)) dt` of the elastic geodesic residual. -/
noncomputable def elasticGeodesicEuclideanDeriv (T : ℝ)
    (ω' : E → E →L[ℝ] StrongDual ℝ E) (γ δγ φ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, (⟪deriv δγ t, deriv φ t⟫_ℝ + ω' (γ t) (δγ t) (φ t))

/-- Definitional formula for `elasticGeodesicEuclideanDeriv`. -/
theorem elasticGeodesicEuclideanDeriv_def (T : ℝ) (ω' : E → E →L[ℝ] StrongDual ℝ E)
    (γ δγ φ : ℝ → E) :
    elasticGeodesicEuclideanDeriv T ω' γ δγ φ =
      ∫ t in (0 : ℝ)..T, (⟪deriv δγ t, deriv φ t⟫_ℝ + ω' (γ t) (δγ t) (φ t)) := rfl

/-- Continuous covariant Newton derivative identity for elastic geodesics under pointwise
orthogonal-projection covector back-transport. -/
theorem hasDerivAt_elasticGeodesicResidual {T : ℝ} {ω : E → StrongDual ℝ E}
    {P : E → E →L[ℝ] E} {γ δγ φ : ℝ → E}
    (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P)
    (hγ : ContDiff ℝ 2 γ) (hδγ : ContDiff ℝ 2 δγ) (hφ : ContDiff ℝ 2 φ)
    (hPφ : ∀ t ∈ Set.uIcc 0 T, P (γ t) (φ t) = φ t) :
    HasDerivAt
      (fun ε ↦ elasticGeodesicResidual T ω (fun t ↦ γ t + ε • δγ t)
        (fun t ↦ P (γ t + ε • δγ t) (φ t)))
      (elasticGeodesicEuclideanDeriv T (fderiv ℝ ω) γ δγ φ +
        elasticGeodesicResidual T ω γ (fun t ↦ fderiv ℝ P (γ t) (δγ t) (φ t)))
      (0 : ℝ) := by
  by_cases hT : T = 0
  · subst hT
    simpa [elasticGeodesicResidual_def, elasticGeodesicEuclideanDeriv_def] using
      hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hInner := hasDerivAt_integral_transported_inner (a := 0) (b := T) (Ne.symm hT)
    (σ := fun _ ↦ 1) continuous_const hP hγ hδγ hφ hPφ
  let α : ℝ → ℝ → StrongDual ℝ E := fun ε t ↦ ω (γ t + ε • δγ t)
  let α' : ℝ → ℝ → StrongDual ℝ E := fun ε t ↦ fderiv ℝ ω (γ t + ε • δγ t) (δγ t)
  have hcCont : Continuous (fun q : ℝ × ℝ ↦ γ q.2 + q.1 • δγ q.2) :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (hδγ.continuous.comp continuous_snd))
  have hDual := hasDerivAt_integral_dual_transport (a := 0) (b := T) (α := α) (α' := α')
    (hω.continuous.comp hcCont)
    (((hω.continuous_fderiv one_ne_zero).comp hcCont).clm_apply
      (hδγ.continuous.comp continuous_snd))
    (fun ε t ↦ (hω.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε
      (hasDerivAt_const_add_smul (γ t) (δγ t) ε))
    hP hγ hδγ hφ hPφ
  have hFunEq : (fun ε ↦ elasticGeodesicResidual T ω (fun t ↦ γ t + ε • δγ t)
      (fun t ↦ P (γ t + ε • δγ t) (φ t))) =
      fun ε ↦ (∫ t in (0 : ℝ)..T, (1 : ℝ) * ⟪deriv (fun s ↦ γ s + ε • δγ s) t,
        deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, α ε t (P (γ t + ε • δγ t) (φ t))) := by
    ext ε
    have hcε : ContDiff ℝ 2 (fun s ↦ γ s + ε • δγ s) := hγ.add (contDiff_const.smul hδγ)
    have hψε : ContDiff ℝ 2 (fun s ↦ P (γ s + ε • δγ s) (φ s)) := (hP.comp hcε).clm_apply hφ
    have hI1 : IntervalIntegrable (fun t ↦ ⟪deriv (fun s ↦ γ s + ε • δγ s) t,
        deriv (fun s ↦ P (γ s + ε • δγ s) (φ s)) t⟫_ℝ) MeasureTheory.volume 0 T :=
      ((hcε.continuous_deriv one_le_two).inner
        (hψε.continuous_deriv one_le_two)).intervalIntegrable 0 T
    have hI2 : IntervalIntegrable (fun t ↦ α ε t (P (γ t + ε • δγ t) (φ t)))
        MeasureTheory.volume 0 T :=
      ((hω.continuous.comp hcε.continuous).clm_apply hψε.continuous).intervalIntegrable 0 T
    rw [elasticGeodesicResidual_def, intervalIntegral.integral_add hI1 hI2]; simp [α]
  have hη : ContDiff ℝ 1 (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) :=
    (((hP.fderiv_right (m := 1) le_rfl).comp (hγ.of_le one_le_two)).clm_apply
      (hδγ.of_le one_le_two)).clm_apply (hφ.of_le one_le_two)
  have hJ1 : IntervalIntegrable (fun t ↦ ⟪deriv δγ t, deriv φ t⟫_ℝ) MeasureTheory.volume 0 T :=
    ((hδγ.continuous_deriv one_le_two).inner (hφ.continuous_deriv one_le_two)).intervalIntegrable
      0 T
  have hJ2 : IntervalIntegrable (fun t ↦ fderiv ℝ ω (γ t) (δγ t) (φ t))
      MeasureTheory.volume 0 T :=
    ((((hω.continuous_fderiv one_ne_zero).comp hγ.continuous).clm_apply
      hδγ.continuous).clm_apply hφ.continuous).intervalIntegrable 0 T
  have hK1 : IntervalIntegrable
      (fun t ↦ ⟪deriv γ t, deriv (fun s ↦ fderiv ℝ P (γ s) (δγ s) (φ s)) t⟫_ℝ)
      MeasureTheory.volume 0 T :=
    ((hγ.continuous_deriv one_le_two).inner (hη.continuous_deriv le_rfl)).intervalIntegrable 0 T
  have hK2 : IntervalIntegrable (fun t ↦ ω (γ t) (fderiv ℝ P (γ t) (δγ t) (φ t)))
      MeasureTheory.volume 0 T :=
    ((hω.continuous.comp hγ.continuous).clm_apply ((((hP.continuous_fderiv (by simp)).comp
      hγ.continuous).clm_apply hδγ.continuous).clm_apply hφ.continuous)).intervalIntegrable 0 T
  rw [hFunEq]; convert hInner.add hDual using 1
  simp only [one_mul, α, α', zero_smul, add_zero, elasticGeodesicEuclideanDeriv_def,
    elasticGeodesicResidual_def, intervalIntegral.integral_add hJ1 hJ2,
    intervalIntegral.integral_add hK1 hK2]
  ring

/-! ### Piecewise-linear finite-element discretization -/

/-- Scalar piecewise-linear hat function centered at grid node `i : Fin (N + 2)`. -/
noncomputable def hatScalar {N : ℕ} (h : ℝ) (i : Fin (N + 2)) (t : ℝ) : ℝ :=
  max 0 (1 - |t / h - (i : ℝ)|)

/-- Definitional formula for `hatScalar`. -/
theorem hatScalar_def {N : ℕ} (h : ℝ) (i : Fin (N + 2)) (t : ℝ) :
    hatScalar h i t = max 0 (1 - |t / h - (i : ℝ)|) := rfl

@[simp, grind =]
theorem hatScalar_node {N : ℕ} {h : ℝ} (hh : 0 < h) (i j : Fin (N + 2)) :
    hatScalar h i ((j : ℝ) * h) = if i = j then 1 else 0 := by
  rw [hatScalar_def, mul_div_cancel_right₀ _ hh.ne']
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (j : ℕ) ≠ (i : ℕ) := fun hval ↦ hij (Fin.ext hval.symm)
    have hge : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    simp [hij, max_eq_left (sub_nonpos.mpr hge)]

/-- `hatScalar h i t` vanishes outside `((i : ℝ) - 1) * h .. ((i : ℝ) + 1) * h` for `h > 0`. -/
theorem hatScalar_eq_zero_of_outside {N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (N + 2)) {t : ℝ}
    (ht : t ≤ ((i : ℝ) - 1) * h ∨ ((i : ℝ) + 1) * h ≤ t) : hatScalar h i t = 0 := by
  rw [hatScalar_def, max_eq_left]; rw [sub_nonpos, le_abs]
  rcases ht with ht | ht
  · right; have hdiv : t / h ≤ (i : ℝ) - 1 := (div_le_iff₀ hh).mpr ht; linarith
  · left; have hdiv : (i : ℝ) + 1 ≤ t / h := (le_div_iff₀ hh).mpr ht; linarith

/-- Continuous piecewise-linear interpolant with nodal values `y : Fin (N + 2) → E`. -/
noncomputable def pwLinear {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E) (t : ℝ) : E :=
  ∑ i : Fin (N + 2), hatScalar h i t • y i

/-- Definitional formula for `pwLinear`. -/
theorem pwLinear_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E) (t : ℝ) :
    pwLinear h y t = ∑ i : Fin (N + 2), hatScalar h i t • y i := rfl

/-- `pwLinear h y` interpolates `y` at every grid node `(k : ℝ) * h` for `h > 0`. -/
@[simp]
theorem pwLinear_node {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E) (k : Fin (N + 2)) :
    pwLinear h y ((k : ℝ) * h) = y k := by simp [pwLinear_def, hatScalar_node hh]

/-- Left boundary evaluation `pwLinear h y 0 = y 0` for `h > 0`. -/
@[simp]
theorem pwLinear_zero {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E) :
    pwLinear h y 0 = y 0 := by
  simpa using pwLinear_node hh y 0

/-- Right boundary evaluation `pwLinear h y ((N + 1) * h) = y (Fin.last (N + 1))` for `h > 0`. -/
@[simp]
theorem pwLinear_end {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E) :
    pwLinear h y (((N : ℝ) + 1) * h) = y (Fin.last (N + 1)) := by
  simpa [Fin.val_last, Nat.cast_add, Nat.cast_one] using pwLinear_node hh y (Fin.last (N + 1))

/-- On `[k * h, (k + 1) * h]`, `pwLinear h y` equals the affine interpolant of `y`. -/
theorem pwLinear_eq_on_subinterval {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E)
    (k : Fin (N + 1)) {t : ℝ} (ht₀ : (k : ℝ) * h ≤ t) (ht₁ : t ≤ ((k : ℝ) + 1) * h) :
    pwLinear h y t = y k.castSucc + ((t - (k : ℝ) * h) / h) • (y k.succ - y k.castSucc) := by
  have hklt : k.castSucc ≠ k.succ := fun hEq ↦ by
    have := congr_arg Fin.val hEq; simp at this
  have hZero : ∀ i : Fin (N + 2), i ∉ ({k.castSucc, k.succ} : Finset _) →
      hatScalar h i t • y i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hval0 : (i : ℕ) ≠ (k : ℕ) := fun hEq ↦ hi.1 (Fin.ext hEq)
    have hout : t ≤ ((i : ℝ) - 1) * h ∨ ((i : ℝ) + 1) * h ≤ t := by
      rcases lt_or_gt_of_ne hval0 with hlt | hgt
      · right; exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le) ht₀
      · left
        have hval1 : (i : ℕ) ≠ (k : ℕ) + 1 := fun hEq ↦ hi.2 (Fin.ext hEq)
        have hlt1 : (k : ℕ) + 1 < (i : ℕ) := by omega
        have hle : ((k : ℝ) + 1) ≤ (i : ℝ) - 1 := by
          have : ((k : ℕ) + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt1
          linarith
        exact le_trans ht₁ (mul_le_mul_of_nonneg_right hle hh.le)
    rw [hatScalar_eq_zero_of_outside hh i hout, zero_smul]
  rw [pwLinear_def, ← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset _))
    (fun i _ hi ↦ hZero i hi), Finset.sum_pair hklt]
  have hθ0 : 0 ≤ t / h - (k : ℝ) := sub_nonneg.mpr ((le_div_iff₀ hh).mpr ht₀)
  have hθ1 : t / h - (k : ℝ) ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
  have hHat0 : hatScalar h k.castSucc t = 1 - (t / h - (k : ℝ)) := by
    rw [hatScalar_def, Fin.val_castSucc, abs_of_nonneg hθ0, max_eq_right]; linarith
  have hHat1 : hatScalar h k.succ t = t / h - (k : ℝ) := by
    rw [hatScalar_def, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      abs_of_nonpos (by linarith), max_eq_right] <;> linarith
  have hθeq : (t - (k : ℝ) * h) / h = t / h - (k : ℝ) := by field_simp [hh.ne']
  rw [hHat0, hHat1, ← hθeq, sub_smul, one_smul, smul_sub]; abel

/-- Constant finite-difference derivative `h⁻¹ • (z_{k+1} - z_k)` of `pwLinear h z` on each open
subinterval `(k * h, (k + 1) * h)`. -/
theorem deriv_pwLinear_Ioo {N : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin (N + 2) → E)
    (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    deriv (pwLinear h z) t = h⁻¹ • (z k.succ - z k.castSucc) := by
  let a := (k : ℝ) * h
  have hScalar : HasDerivAt (fun s ↦ (s - a) / h) h⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const h
  have hLin : HasDerivAt (fun s ↦ z k.castSucc + ((s - a) / h) • (z k.succ - z k.castSucc))
      (h⁻¹ • (z k.succ - z k.castSucc)) t := by
    simpa using (hasDerivAt_const t (z k.castSucc)).fun_add
      (hScalar.smul_const (z k.succ - z k.castSucc))
  exact (hLin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
    fun s hs ↦ pwLinear_eq_on_subinterval hh z k hs.1.le hs.2.le)).deriv

/-- Exactness of the Dirichlet inner-product integral on `[k * h, (k + 1) * h]` for `h > 0`. -/
theorem integral_inner_deriv_pwLinear_subinterval {N : ℕ} {h : ℝ} (hh : 0 < h)
    (y δy : Fin (N + 2) → E) (k : Fin (N + 1)) :
    ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
      h * ⟪h⁻¹ • (y k.succ - y k.castSucc), h⁻¹ • (δy k.succ - δy k.castSucc)⟫_ℝ := by
  let a := (k : ℝ) * h
  let b := ((k : ℝ) + 1) * h
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hAE : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b →
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
        ⟪h⁻¹ • (y k.succ - y k.castSucc), h⁻¹ • (δy k.succ - δy k.castSucc)⟫_ℝ := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton (μ := MeasureTheory.volume) b)] with t ht hIoc
    have hIoo : t ∈ Set.Ioo a b :=
      ⟨hIoc.1, lt_of_le_of_ne hIoc.2
        (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht)⟩
    rw [deriv_pwLinear_Ioo hh y k hIoo, deriv_pwLinear_Ioo hh δy k hIoo]
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_const, smul_eq_mul]
  have hLen : b - a = h := by dsimp [a, b]; ring
  rw [hLen]

/-- Exactness of the total Dirichlet inner-product integral on `[0, (N + 1) * h]`. -/
theorem integral_inner_deriv_pwLinear {N : ℕ} {h : ℝ} (hh : 0 < h) (y δy : Fin (N + 2) → E) :
    ∫ t in (0 : ℝ)..((N + 1 : ℝ) * h),
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
      h * ∑ i : Fin (N + 1),
        ⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hInt : ∀ k < N + 1, IntervalIntegrable
      (fun t ↦ ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ)
      MeasureTheory.volume (a k) (a (k + 1)) := fun k hk ↦ by
    let kFin : Fin (N + 1) := ⟨k, hk⟩
    have hab : a k ≤ a (k + 1) := by simp only [a, Nat.cast_add, Nat.cast_one]; nlinarith
    have hEqAE : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (a k) (a (k + 1))),
        ⟪h⁻¹ • (y kFin.succ - y kFin.castSucc), h⁻¹ • (δy kFin.succ - δy kFin.castSucc)⟫_ℝ =
          ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
      have hNe := MeasureTheory.compl_mem_ae_iff.mpr
        (MeasureTheory.measure_singleton (μ := MeasureTheory.volume) (a (k + 1)))
      filter_upwards [hNe] with t ht hIoc
      have hIoo : t ∈ Set.Ioo ((kFin : ℝ) * h) (((kFin : ℝ) + 1) * h) :=
        ⟨by simpa [a, kFin] using hIoc.1, lt_of_le_of_ne (by simpa [a, kFin] using hIoc.2)
          (by simpa [a, kFin, Set.mem_compl_iff, Set.mem_singleton_iff] using ht)⟩
      rw [deriv_pwLinear_Ioo hh y kFin hIoo, deriv_pwLinear_Ioo hh δy kFin hIoo]
    exact intervalIntegrable_const.congr_ae hEqAE
  have hSum := intervalIntegral.sum_integral_adjacent_intervals hInt
  rw [show a 0 = 0 from by simp [a], show a (N + 1) = (N + 1 : ℝ) * h from by simp [a]] at hSum
  rw [← hSum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa [a] using integral_inner_deriv_pwLinear_subinterval hh y δy k

end ElasticGeodesics

/-! ### Nodal hat basis and assembled Newton linear system -/

section HatBasisSection

variable {E : Type*} [Zero E]

/-- Nodal basis vector `hatBasis v i j` supported on interior node `i.1 + 1`, vanishing at
boundary nodes `0` and `N + 1` and taking value `v i j` at `i.1 + 1`. -/
def hatBasis {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) : Fin (N + 2) → E :=
  fun k ↦ if k = i.castSucc.succ then v i j else 0
theorem hatBasis_def {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j = fun k ↦ if k = i.castSucc.succ then v i j else 0 := rfl
@[simp, grind =]
theorem hatBasis_zero {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j 0 = 0 := by simp [hatBasis_def, Fin.ext_iff]
@[simp, grind =]
theorem hatBasis_last {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j (Fin.last (N + 1)) = 0 := by
  have hne : Fin.last (N + 1) ≠ i.castSucc.succ := fun hEq ↦ by
    have := congr_arg Fin.val hEq
    simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at this
    omega
  simp [hatBasis_def, hne]
@[simp, grind =]
theorem hatBasis_succ {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j i.castSucc.succ = v i j := by simp [hatBasis_def]

/-- `hatBasis v i j` vanishes at any node `k ≠ i.castSucc.succ`. -/
theorem hatBasis_eq_zero_of_ne {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m)
    {k : Fin (N + 2)} (hk : k ≠ i.castSucc.succ) : hatBasis v i j k = 0 := by
  simp [hatBasis_def, hk]

end HatBasisSection

section DiscretizedAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Piecewise-linear interpolant of `hatBasis v i j`. -/
theorem pwLinear_hatBasis {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (i : Fin N) (j : Fin m) (t : ℝ) :
    pwLinear h (hatBasis v i j) t = hatScalar h i.castSucc.succ t • v i j := by
  simp [pwLinear_def, hatBasis_def]

/-- `pwLinear h (hatBasis v i j)` vanishes outside `[(i : ℝ) * h, ((i : ℝ) + 2) * h]`. -/
theorem pwLinear_hatBasis_eq_zero_of_not_mem {N m : ℕ} {h : ℝ} (hh : 0 < h)
    (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) {t : ℝ}
    (ht : t ≤ (i : ℝ) * h ∨ ((i : ℝ) + 2) * h ≤ t) :
    pwLinear h (hatBasis v i j) t = 0 := by
  rw [pwLinear_hatBasis, hatScalar_eq_zero_of_outside hh i.castSucc.succ, zero_smul]
  rcases ht with ht | ht
  · left; simpa [Fin.val_succ, Fin.val_castSucc] using ht
  · right; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith

/-- Trapezoidal discretization of the elastic geodesic residual `F(γ)φ`. -/
noncomputable def discreteGeodesicRHS {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (δy : Fin (N + 2) → E) : ℝ :=
  h * ∑ i : Fin (N + 1),
    (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ +
      (w i.castSucc (δy i.castSucc) + w i.succ (δy i.succ)) / 2)
theorem discreteGeodesicRHS_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (δy : Fin (N + 2) → E) :
    discreteGeodesicRHS h y w δy =
      h * ∑ i : Fin (N + 1),
        (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ +
          (w i.castSucc (δy i.castSucc) + w i.succ (δy i.succ)) / 2) := rfl

/-- Trapezoidal discretization of the Euclidean derivative `F'_{\mathbb{R}^d}(γ)δy₂ δy₁`. -/
noncomputable def discreteGeodesicEuclideanDeriv {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ δy₁ : Fin (N + 2) → E) : ℝ :=
  h * ∑ i : Fin (N + 1),
    (⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc), h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
      (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
        w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2)
theorem discreteGeodesicEuclideanDeriv_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' δy₂ δy₁ =
      h * ∑ i : Fin (N + 1),
        (⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc), h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
          (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
            w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2) := rfl

/-- Full three-sum trapezoidal discretization of `Q^*_{F(γ)} ∘ F'(γ)δy₂ δy₁`. -/
noncomputable def discreteGeodesicMatrixForm {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) : ℝ :=
  let P : Fin (N + 2) → E := fun i ↦ P' (y i) (δy₂ i) (δy₁ i)
  h * ∑ i : Fin (N + 1),
    (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (P i.succ - P i.castSucc)⟫_ℝ +
      (w i.castSucc (P i.castSucc) + w i.succ (P i.succ)) / 2) +
  h * ∑ i : Fin (N + 1),
    ⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc), h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
  h * ∑ i : Fin (N + 1),
    (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
      w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2
theorem discreteGeodesicMatrixForm_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ δy₁ =
      (let P : Fin (N + 2) → E := fun i ↦ P' (y i) (δy₂ i) (δy₁ i)
      h * ∑ i : Fin (N + 1),
        (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (P i.succ - P i.castSucc)⟫_ℝ +
          (w i.castSucc (P i.castSucc) + w i.succ (P i.succ)) / 2) +
      h * ∑ i : Fin (N + 1),
        ⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc), h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
      h * ∑ i : Fin (N + 1),
        (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
          w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2) := rfl

/-- `discreteGeodesicMatrixForm` splits into `discreteGeodesicRHS` and
`discreteGeodesicEuclideanDeriv`. -/
theorem discreteGeodesicMatrixForm_eq_add {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ δy₁ =
      discreteGeodesicRHS h y w (fun i ↦ P' (y i) (δy₂ i) (δy₁ i)) +
        discreteGeodesicEuclideanDeriv h y w' δy₂ δy₁ := by
  rw [discreteGeodesicMatrixForm_def, discreteGeodesicRHS_def, discreteGeodesicEuclideanDeriv_def]
  simp_rw [Finset.sum_add_distrib, mul_add]; ring

/-- Linearity of `discreteGeodesicRHS` with respect to finite linear combinations of test nodal
vectors. -/
theorem discreteGeodesicRHS_sum {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E) (c : ι → ℝ)
    (δy : ι → Fin (N + 2) → E) :
    discreteGeodesicRHS h y w (fun k ↦ ∑ q ∈ s, c q • δy q k) =
      ∑ q ∈ s, c q * discreteGeodesicRHS h y w (δy q) := by
  simp only [discreteGeodesicRHS_def, ← Finset.sum_sub_distrib, Finset.smul_sum, inner_sum,
    map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c q), inner_smul_right]; ring

/-- Linearity of `discreteGeodesicEuclideanDeriv` in its first perturbation argument `δy₂`. -/
theorem discreteGeodesicEuclideanDeriv_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w' : E → E →L[ℝ] StrongDual ℝ E) (c : ι → ℝ)
    (δy₂ : ι → Fin (N + 2) → E) (δy₁ : Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' (fun k ↦ ∑ q ∈ s, c q • δy₂ q k) δy₁ =
      ∑ q ∈ s, c q * discreteGeodesicEuclideanDeriv h y w' (δy₂ q) δy₁ := by
  simp only [discreteGeodesicEuclideanDeriv_def, ← Finset.sum_sub_distrib, Finset.smul_sum,
    sum_inner, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c q), inner_smul_left, RCLike.conj_to_real]; ring

/-- Linearity of `discreteGeodesicEuclideanDeriv` in its second test argument `δy₁`. -/
theorem discreteGeodesicEuclideanDeriv_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ : Fin (N + 2) → E)
    (c : ι → ℝ) (δy₁ : ι → Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' δy₂ (fun k ↦ ∑ p ∈ s, c p • δy₁ p k) =
      ∑ p ∈ s, c p * discreteGeodesicEuclideanDeriv h y w' δy₂ (δy₁ p) := by
  simp only [discreteGeodesicEuclideanDeriv_def, ← Finset.sum_sub_distrib, Finset.smul_sum,
    inner_sum, map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c p), inner_smul_right]; ring

/-- Linearity of `discreteGeodesicMatrixForm` in its perturbation argument `δy₂`. -/
theorem discreteGeodesicMatrixForm_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E)
    (c : ι → ℝ) (δy₂ : ι → Fin (N + 2) → E) (δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' (fun k ↦ ∑ q ∈ s, c q • δy₂ q k) δy₁ =
      ∑ q ∈ s, c q * discreteGeodesicMatrixForm h y w w' P' (δy₂ q) δy₁ := by
  rw [discreteGeodesicMatrixForm_eq_add]
  have hP : (fun i ↦ P' (y i) (∑ q ∈ s, c q • δy₂ q i) (δy₁ i)) =
      fun i ↦ ∑ q ∈ s, c q • P' (y i) (δy₂ q i) (δy₁ i) := by
    ext i; rw [map_sum, sum_apply]; exact Finset.sum_congr rfl fun q _ ↦ by simp [map_smul]
  rw [hP, discreteGeodesicRHS_sum, discreteGeodesicEuclideanDeriv_sum_left,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [discreteGeodesicMatrixForm_eq_add, mul_add]

/-- Linearity of `discreteGeodesicMatrixForm` in its test argument `δy₁`. -/
theorem discreteGeodesicMatrixForm_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E)
    (δy₂ : Fin (N + 2) → E) (c : ι → ℝ) (δy₁ : ι → Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ (fun k ↦ ∑ p ∈ s, c p • δy₁ p k) =
      ∑ p ∈ s, c p * discreteGeodesicMatrixForm h y w w' P' δy₂ (δy₁ p) := by
  rw [discreteGeodesicMatrixForm_eq_add]
  have hP : (fun i ↦ P' (y i) (δy₂ i) (∑ p ∈ s, c p • δy₁ p i)) =
      fun i ↦ ∑ p ∈ s, c p • P' (y i) (δy₂ i) (δy₁ p i) := by
    ext i; rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
  rw [hP, discreteGeodesicRHS_sum, discreteGeodesicEuclideanDeriv_sum_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [discreteGeodesicMatrixForm_eq_add, mul_add]

/-- Assembled right-hand side vector `b_{(i, j)} = F(γ) φ_{(i, j)}` over `Fin N × Fin m`. -/
noncomputable def assembledGeodesicRHS {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) : Fin N × Fin m → ℝ :=
  fun p ↦ discreteGeodesicRHS h y w (hatBasis v p.1 p.2)
theorem assembledGeodesicRHS_def {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) :
    assembledGeodesicRHS h y w v = fun p ↦ discreteGeodesicRHS h y w (hatBasis v p.1 p.2) := rfl
@[simp, grind =]
theorem assembledGeodesicRHS_apply {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) (p : Fin N × Fin m) :
    assembledGeodesicRHS h y w v p = discreteGeodesicRHS h y w (hatBasis v p.1 p.2) := rfl

/-- Assembled Newton matrix `A_{(i₁, j₁), (i₂, j₂)} = Q^*_{F(γ)} ∘ F'(γ) φ_{(i₂, j₂)}
φ_{(i₁, j₁)}`. -/
noncomputable def assembledGeodesicMatrix {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2)
theorem assembledGeodesicMatrix_def {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) :
    assembledGeodesicMatrix h y w w' P' v =
      Matrix.of fun p q ↦
        discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2) := rfl
@[simp, grind =]
theorem assembledGeodesicMatrix_apply {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) (p q : Fin N × Fin m) :
    assembledGeodesicMatrix h y w w' P' v p q =
      discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2) := rfl

/-- Block-tridiagonal sparsity of the assembled Newton matrix: if `i₁.1 + 1 < i₂.1 ∨
i₂.1 + 1 < i₁.1`, then `assembledGeodesicMatrix ... (i₁, j₁) (i₂, j₂) = 0`. -/
theorem assembledGeodesicMatrix_eq_zero_of_not_adjacent {N m : ℕ} (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E)
    {i₁ i₂ : Fin N} (j₁ j₂ : Fin m) (hadj : i₁.1 + 1 < i₂.1 ∨ i₂.1 + 1 < i₁.1) :
    assembledGeodesicMatrix h y w w' P' v (i₁, j₁) (i₂, j₂) = 0 := by
  have hiNe : i₁ ≠ i₂ := fun hEq ↦ by subst hEq; omega
  have hProdZero : ∀ k : Fin (N + 2),
      hatBasis v i₂ j₂ k = 0 ∨ hatBasis v i₁ j₁ k = 0 := fun k ↦ by
    by_cases hk1 : k = i₁.castSucc.succ
    · left; refine hatBasis_eq_zero_of_ne v i₂ j₂ fun hk2 ↦ hiNe ?_
      have := congr_arg Fin.val (hk1.symm.trans hk2)
      simp only [Fin.val_succ, Fin.val_castSucc] at this; exact Fin.ext (by omega)
    · right; exact hatBasis_eq_zero_of_ne v i₁ j₁ hk1
  have hP0 : ∀ k, P' (y k) (hatBasis v i₂ j₂ k) (hatBasis v i₁ j₁ k) = 0 := fun k ↦ by
    rcases hProdZero k with hk | hk <;> simp [hk]
  have hw0 : ∀ k, w' (y k) (hatBasis v i₂ j₂ k) (hatBasis v i₁ j₁ k) = 0 := fun k ↦ by
    rcases hProdZero k with hk | hk <;> simp [hk]
  have hDiff0 : ∀ k : Fin (N + 1),
      (hatBasis v i₂ j₂ k.succ - hatBasis v i₂ j₂ k.castSucc = 0) ∨
        (hatBasis v i₁ j₁ k.succ - hatBasis v i₁ j₁ k.castSucc = 0) := fun k ↦ by
    by_cases hk1 : k.1 = i₁.1 ∨ k.1 = i₁.1 + 1
    · left
      simp only [hatBasis_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | simp
    · right
      simp only [hatBasis_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | simp
  rw [assembledGeodesicMatrix_apply, discreteGeodesicMatrixForm_def]
  dsimp only
  simp only [hP0, hw0, sub_zero, smul_zero, inner_zero_right, map_zero, add_zero, zero_div,
    Finset.sum_const_zero, mul_zero, zero_add]
  have hInnerSum : ∑ k : Fin (N + 1),
      ⟪h⁻¹ • (hatBasis v i₂ j₂ k.succ - hatBasis v i₂ j₂ k.castSucc),
        h⁻¹ • (hatBasis v i₁ j₁ k.succ - hatBasis v i₁ j₁ k.castSucc)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rcases hDiff0 k with hk | hk <;> simp [hk]
  rw [hInnerSum, mul_zero]

/-- Reconstructed nodal Newton direction `δy_k = ∑_{(i, j)} ξ_{(i, j)} φ_{(i, j)}(t_k)` from
basis coordinates `ξ : Fin N × Fin m → ℝ`. -/
noncomputable def discreteNewtonNodalDir {N m : ℕ} (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) : Fin (N + 2) → E :=
  fun k ↦ ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k
theorem discreteNewtonNodalDir_def {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ = fun k ↦ ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k := rfl
@[simp, grind =]
theorem discreteNewtonNodalDir_apply {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ)
    (k : Fin (N + 2)) :
    discreteNewtonNodalDir v ξ k = ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k := rfl
/-- `discreteNewtonNodalDir v ξ` vanishes at the left boundary node `0`. -/
theorem discreteNewtonNodalDir_zero {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ 0 = 0 := by simp

/-- `discreteNewtonNodalDir v ξ` vanishes at the right boundary node `Fin.last (N + 1)`. -/
theorem discreteNewtonNodalDir_last {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ (Fin.last (N + 1)) = 0 := by simp

/-- At each interior node `i.castSucc.succ`, `discreteNewtonNodalDir v ξ` expands in the local
tangent basis `v i`. -/
theorem discreteNewtonNodalDir_succ {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ)
    (i : Fin N) :
    discreteNewtonNodalDir v ξ i.castSucc.succ = ∑ j : Fin m, ξ (i, j) • v i j := by
  rw [discreteNewtonNodalDir_apply, Fintype.sum_prod_type]
  have hZero : ∀ i' : Fin N, i' ≠ i →
      (∑ j : Fin m, ξ (i', j) • hatBasis v i' j i.castSucc.succ) = 0 := fun i' hi' ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.castSucc.succ ≠ i'.castSucc.succ := fun hEq ↦ hi' (by
      have := congr_arg Fin.val hEq
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      exact Fin.ext (by omega))
    rw [hatBasis_eq_zero_of_ne v i' j hne, smul_zero]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ hZero i' hi')
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Piecewise-linear Newton direction curve `δγ(t) = ∑_{(i, j)} ξ_{(i, j)} φ_{(i, j)}(t)`
reconstructed from coordinates `ξ : Fin N × Fin m → ℝ`. -/
noncomputable def discreteNewtonCurve {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) : E :=
  ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t
theorem discreteNewtonCurve_def {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) :
    discreteNewtonCurve h v ξ t =
      ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t := rfl
@[simp, grind =]
theorem discreteNewtonCurve_apply {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) :
    discreteNewtonCurve h v ξ t =
      ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t := rfl

/-- `discreteNewtonCurve h v ξ` coincides with the piecewise-linear interpolant of
`discreteNewtonNodalDir v ξ`. -/
theorem discreteNewtonCurve_eq_pwLinear {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) :
    discreteNewtonCurve h v ξ t = pwLinear h (discreteNewtonNodalDir v ξ) t := by
  simp only [discreteNewtonCurve_apply, pwLinear_def, discreteNewtonNodalDir_apply]
  calc
    ∑ p : Fin N × Fin m, ξ p • ∑ k : Fin (N + 2), hatScalar h k t • hatBasis v p.1 p.2 k
      = ∑ p : Fin N × Fin m,
          ∑ k : Fin (N + 2), hatScalar h k t • (ξ p • hatBasis v p.1 p.2 k) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ smul_comm (ξ p) (hatScalar h k t) _
    _ = ∑ k : Fin (N + 2), hatScalar h k t • ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.smul_sum.symm

/-- Matrix-vector action `(A *ᵥ ξ)_p` evaluates `discreteGeodesicMatrixForm` on the reconstructed
Newton direction `discreteNewtonNodalDir v ξ` and basis test vector `hatBasis v p.1 p.2`. -/
theorem mulVec_assembledGeodesicMatrix {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (p : Fin N × Fin m) :
    (assembledGeodesicMatrix h y w w' P' v).mulVec ξ p =
      discreteGeodesicMatrixForm h y w w' P'
        (discreteNewtonNodalDir v ξ) (hatBasis v p.1 p.2) := by
  rw [discreteNewtonNodalDir_def, discreteGeodesicMatrixForm_sum_left Finset.univ, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [assembledGeodesicMatrix_apply, mul_comm]

/-- Galerkin equivalence for the assembled discrete Newton system: `A *ᵥ ξ + b = 0` holds if and
only if the discrete linearized variational equation holds against all discrete test directions
`discreteNewtonNodalDir v η` in the span of the tangent basis. -/
theorem assembledNewtonSystem_iff_variational {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    (assembledGeodesicMatrix h y w w' P' v).mulVec ξ + assembledGeodesicRHS h y w v = 0 ↔
      ∀ η : Fin N × Fin m → ℝ,
        discreteGeodesicMatrixForm h y w w' P' (discreteNewtonNodalDir v ξ)
            (discreteNewtonNodalDir v η) +
          discreteGeodesicRHS h y w (discreteNewtonNodalDir v η) = 0 := by
  constructor
  · intro hSys η
    rw [discreteNewtonNodalDir_def v η, discreteGeodesicMatrixForm_sum_right Finset.univ,
      discreteGeodesicRHS_sum Finset.univ, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp := congr_fun hSys p
    simp only [Pi.add_apply, Pi.zero_apply, mulVec_assembledGeodesicMatrix,
      assembledGeodesicRHS_apply] at hp
    rw [← mul_add, hp, mul_zero]
  · intro hVar
    ext p
    simp only [Pi.add_apply, Pi.zero_apply, mulVec_assembledGeodesicMatrix,
      assembledGeodesicRHS_apply]
    let η : Fin N × Fin m → ℝ := fun q ↦ if q = p then 1 else 0
    have hη : discreteNewtonNodalDir v η = hatBasis v p.1 p.2 := by
      ext k
      simp [discreteNewtonNodalDir_apply, η]
    simpa [hη] using hVar η

end DiscretizedAssembly

/-! ### Discrete infinity norm over interior grid points -/

section DiscreteInfNormSection

/-- Discrete infinity norm `‖δγ‖_{γ, ∞} = max_{i} ‖δy_i‖` over `N > 0` interior grid points. -/
noncomputable def discreteInfNorm {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖δy i‖)

/-- Definitional formula for `discreteInfNorm`. -/
theorem discreteInfNorm_def {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) :
    discreteInfNorm δy = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖δy i‖) := rfl

/-- Each nodal norm `‖δy i‖` is bounded by `discreteInfNorm δy`. -/
theorem norm_le_discreteInfNorm {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) (i : Fin N) :
    ‖δy i‖ ≤ discreteInfNorm δy :=
  Finset.le_sup' (fun j : Fin N ↦ ‖δy j‖) (Finset.mem_univ i)

/-- `discreteInfNorm δy` is nonnegative. -/
theorem discreteInfNorm_nonneg {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) : 0 ≤ discreteInfNorm δy :=
  le_trans (norm_nonneg (δy 0)) (norm_le_discreteInfNorm δy 0)

/-- Characterization of `discreteInfNorm δy ≤ C` as a uniform pointwise bound. -/
@[simp]
theorem discreteInfNorm_le_iff {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) {C : ℝ} :
    discreteInfNorm δy ≤ C ↔ ∀ i : Fin N, ‖δy i‖ ≤ C := by simp [discreteInfNorm_def]

/-- Evaluating `discreteInfNorm` along the interior grid points `((i : ℝ) + 1) * h` of a
piecewise-linear curve `pwLinear h δy` recovers the nodal norm on `i ↦ δy i.castSucc.succ`. -/
theorem discreteInfNorm_pwLinear_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (δy : Fin (N + 2) → E) :
    discreteInfNorm (fun i : Fin N ↦ pwLinear h δy (((i : ℝ) + 1) * h)) =
      discreteInfNorm (fun i : Fin N ↦ δy i.castSucc.succ) := by
  congr 1
  ext i
  simpa [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using
    pwLinear_node hh δy i.castSucc.succ

end DiscreteInfNormSection

end Papers.arxiv_2507_13836
