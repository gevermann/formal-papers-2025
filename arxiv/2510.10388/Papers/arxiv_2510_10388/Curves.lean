module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Molodyk, "On the Complexity of Bicycle
   Unitracks", arXiv:2510.10388, https://arxiv.org/abs/2510.10388. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MetricVariation

/-!
# Basic Properties of Immersed Planar Curves and the Bicycle Map

Formalization of Section 2 ("Basic Properties") of Ivan Molodyk,
*On the Complexity of Bicycle Unitracks* (`arXiv:2510.10388`).

## Main declarations

* `PlanarCurve`, `ImmersedPlanarCurve`: smooth immersed curves `γ : [a, b] → ℝ²` (the space `X`).
* `ImmersedPlanarCurve.unitTangent`: the unit tangent vector `T(t) = γ'(t) / ‖γ'(t)‖`.
* `PlanarCurve.curveLength`, `ImmersedPlanarCurve.curveLength`: arc length `∫ t in a..b, ‖γ'(t)‖`,
  equal to `(eVariationOn γ.toFun γ.domain).toReal` (`curveLength_eq_toReal_eVariationOn`).
* `bicycleMap`: the bicycle map `φ(γ) = γ + T` mapping `X → X`.
* `curveLength_le_bicycleMap`, `curveLength_bicycleMap_eq_iff`,
  `curveLength_lt_bicycleMap_of_not_const_unitTangent`: arc length never decreases under `φ`,
  with equality if and only if `γ` has constant unit tangent.
* `maxY_lt_bicycleMap_of_left_lt`, `bicycleMap_minY_lt_of_lt_left`,
  `maxY_lt_bicycleMap_of_strict_interior`: repaired vertical-extremum expansion results for `φ`.
* `locMaxCounterexampleCurve`, `locMaxCounterexample_witness`: an explicit `C^∞` non-constant-`y`
  curve on `[0, 1]` attaining its maximum `y` in `(0, 1)` for which `max v = max y`, showing that
  the literal statement in `arXiv:2510.10388` requires a boundary-strictness hypothesis.

## Source correspondence

* Section 2, map `φ : X → X`: `bicycleMap`
* Section 2, Lemma 2.1: `curveLength_le_bicycleMap`, `curveLength_bicycleMap_eq_iff`,
  `curveLength_lt_bicycleMap_of_not_const_unitTangent`
* Section 2, Proposition 2.2: repaired in `maxY_lt_bicycleMap_of_left_lt`,
  `bicycleMap_minY_lt_of_lt_left`, and `maxY_lt_bicycleMap_of_strict_interior`; literal statement
  refuted by `locMaxCounterexample_witness`

## Formalization notes

* In `arXiv:2510.10388` (Section 2, Proposition 2.2), assuming only that `y` is
  non-constant and attains its maximum at an interior point of `[a, b]` does not imply
  `max v > max y`: for `γ(t) = (t, -expNegInvGlue (t - 1/2))` on `[0, 1]`, the function `y`
  attains its maximum `0` on `[0, 1/2]` (hence in `(0, 1)`) and is non-constant (`y(1) < 0`),
  whereas `v(t) ≤ 0` on `[0, 1]` and `v(1/4) = 0`, so `max v = max y = 0`. Requiring
  `y(a) < max y` (or `y(a), y(b) < max y`) repairs the proposition.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10388

/-! ### Planar coordinates -/

/-- Construct a point in the Euclidean plane `ℝ²` from Cartesian coordinates `(x, y)`. -/
def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- The horizontal (`x`) coordinate of a point in `ℝ²`. -/
def planeX (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- The vertical (`y`) coordinate of a point in `ℝ²`. -/
def planeY (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

theorem planePt_def (x y : ℝ) : planePt x y = WithLp.toLp 2 ![x, y] := rfl

theorem planeX_def (p : EuclideanSpace ℝ (Fin 2)) : planeX p = p 0 := rfl

theorem planeY_def (p : EuclideanSpace ℝ (Fin 2)) : planeY p = p 1 := rfl

@[simp]
theorem planePt_zero (x y : ℝ) : planePt x y 0 = x := rfl

@[simp]
theorem planePt_one (x y : ℝ) : planePt x y 1 = y := rfl

@[simp]
theorem planeX_planePt (x y : ℝ) : planeX (planePt x y) = x := rfl

@[simp]
theorem planeY_planePt (x y : ℝ) : planeY (planePt x y) = y := rfl

@[simp]
theorem planePt_eta (p : EuclideanSpace ℝ (Fin 2)) : planePt (planeX p) (planeY p) = p := by
  ext i
  fin_cases i <;> rfl

theorem planePt_ext {p q : EuclideanSpace ℝ (Fin 2)}
    (hx : planeX p = planeX q) (hy : planeY p = planeY q) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

@[simp]
theorem planeX_zero : planeX 0 = 0 := rfl

@[simp]
theorem planeY_zero : planeY 0 = 0 := rfl

@[simp]
theorem planeX_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planeX (p + q) = planeX p + planeX q := rfl

@[simp]
theorem planeY_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planeY (p + q) = planeY p + planeY q := rfl

@[simp]
theorem planeX_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    planeX (p - q) = planeX p - planeX q := rfl

@[simp]
theorem planeY_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    planeY (p - q) = planeY p - planeY q := rfl

@[simp]
theorem planeX_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeX (c • p) = c * planeX p := rfl

@[simp]
theorem planeY_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeY (c • p) = c * planeY p := rfl

theorem norm_sq_eq_planeX_sq_add_planeY_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = planeX p ^ 2 + planeY p ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, planeX_def, planeY_def]

theorem inner_eq_planeX_mul_add_planeY_mul (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = planeX p * planeX q + planeY p * planeY q := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, planeX_def, planeY_def, mul_comm]

private noncomputable def planeXCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private noncomputable def planeYCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

private theorem planeXCLM_apply (p : EuclideanSpace ℝ (Fin 2)) : planeXCLM p = planeX p := rfl

private theorem planeYCLM_apply (p : EuclideanSpace ℝ (Fin 2)) : planeYCLM p = planeY p := rfl

@[fun_prop]
theorem continuous_planeX : Continuous planeX :=
  planeXCLM.continuous

@[fun_prop]
theorem continuous_planeY : Continuous planeY :=
  planeYCLM.continuous

@[fun_prop]
theorem contDiff_planeX {n : WithTop ℕ∞} : ContDiff ℝ n planeX :=
  planeXCLM.contDiff

@[fun_prop]
theorem contDiff_planeY {n : WithTop ℕ∞} : ContDiff ℝ n planeY :=
  planeYCLM.contDiff

/-! ### Planar curves and immersed curves -/

/-- A parametrized planar curve `γ : [a, b] → ℝ²` bundled with its parameter endpoints `a` and `b`
and its coordinate map `toFun : ℝ → ℝ²`. -/
@[ext]
structure PlanarCurve where
  /-- Left endpoint `a` of the parameter domain `[a, b]`. -/
  a : ℝ
  /-- Right endpoint `b` of the parameter domain `[a, b]`. -/
  b : ℝ
  /-- Ambient coordinate map `ℝ → ℝ²`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 2)

namespace PlanarCurve

/-- The closed parameter interval `[a, b]` of a planar curve. -/
def domain (γ : PlanarCurve) : Set ℝ := Set.Icc γ.a γ.b

/-- The `x`-coordinate function of a planar curve. -/
def x (γ : PlanarCurve) (t : ℝ) : ℝ := planeX (γ.toFun t)

/-- The `y`-coordinate function of a planar curve. -/
def y (γ : PlanarCurve) (t : ℝ) : ℝ := planeY (γ.toFun t)

/-- The velocity vector `derivWithin γ.toFun γ.domain t` of a planar curve. -/
noncomputable def vel (γ : PlanarCurve) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  derivWithin γ.toFun γ.domain t

theorem domain_def (γ : PlanarCurve) : γ.domain = Set.Icc γ.a γ.b := rfl

theorem x_def (γ : PlanarCurve) (t : ℝ) : γ.x t = planeX (γ.toFun t) := rfl

theorem y_def (γ : PlanarCurve) (t : ℝ) : γ.y t = planeY (γ.toFun t) := rfl

theorem vel_def (γ : PlanarCurve) (t : ℝ) : γ.vel t = derivWithin γ.toFun γ.domain t := rfl

/-- A planar curve `γ : [a, b] → ℝ²` is smoothly immersed if `a < b`, `γ` is `C^∞` on `[a, b]`,
and its velocity never vanishes on `[a, b]`. -/
def IsImmersed (γ : PlanarCurve) : Prop :=
  γ.a < γ.b ∧ ContDiffOn ℝ ∞ γ.toFun γ.domain ∧
    ∀ t ∈ γ.domain, derivWithin γ.toFun γ.domain t ≠ 0

theorem isImmersed_def (γ : PlanarCurve) :
    γ.IsImmersed ↔ γ.a < γ.b ∧ ContDiffOn ℝ ∞ γ.toFun γ.domain ∧
      ∀ t ∈ γ.domain, derivWithin γ.toFun γ.domain t ≠ 0 :=
  Iff.rfl

theorem isImmersed_iff (γ : PlanarCurve) :
    γ.IsImmersed ↔ γ.a < γ.b ∧ ContDiffOn ℝ ∞ γ.toFun γ.domain ∧
      ∀ t ∈ γ.domain, γ.vel t ≠ 0 :=
  Iff.rfl

/-- The arc length of a planar curve on `[a, b]`. -/
noncomputable def curveLength (γ : PlanarCurve) : ℝ :=
  ∫ t in γ.a..γ.b, ‖derivWithin γ.toFun γ.domain t‖

theorem curveLength_def (γ : PlanarCurve) :
    γ.curveLength = ∫ t in γ.a..γ.b, ‖γ.vel t‖ :=
  rfl

/-- The supremum of the `y`-coordinate on `[a, b]`. -/
noncomputable def maxY (γ : PlanarCurve) : ℝ :=
  sSup (γ.y '' γ.domain)

/-- The infimum of the `y`-coordinate on `[a, b]`. -/
noncomputable def minY (γ : PlanarCurve) : ℝ :=
  sInf (γ.y '' γ.domain)

theorem maxY_def (γ : PlanarCurve) : γ.maxY = sSup (γ.y '' γ.domain) := rfl

theorem minY_def (γ : PlanarCurve) : γ.minY = sInf (γ.y '' γ.domain) := rfl

theorem le_maxY {γ : PlanarCurve} (hc : ContinuousOn γ.y γ.domain) {t : ℝ}
    (ht : t ∈ γ.domain) : γ.y t ≤ γ.maxY :=
  le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove (mem_image_of_mem γ.y ht)

theorem minY_le {γ : PlanarCurve} (hc : ContinuousOn γ.y γ.domain) {t : ℝ}
    (ht : t ∈ γ.domain) : γ.minY ≤ γ.y t :=
  csInf_le (isCompact_Icc.image_of_continuousOn hc).bddBelow (mem_image_of_mem γ.y ht)

theorem maxY_mem {γ : PlanarCurve} (hab : γ.a ≤ γ.b) (hc : ContinuousOn γ.y γ.domain) :
    γ.maxY ∈ γ.y '' γ.domain :=
  (isCompact_Icc.image_of_continuousOn hc).sSup_mem
    ((nonempty_Icc.mpr hab).image γ.y)

theorem minY_mem {γ : PlanarCurve} (hab : γ.a ≤ γ.b) (hc : ContinuousOn γ.y γ.domain) :
    γ.minY ∈ γ.y '' γ.domain :=
  (isCompact_Icc.image_of_continuousOn hc).sInf_mem
    ((nonempty_Icc.mpr hab).image γ.y)

theorem exists_y_eq_maxY {γ : PlanarCurve} (hab : γ.a ≤ γ.b) (hc : ContinuousOn γ.y γ.domain) :
    ∃ t ∈ γ.domain, γ.y t = γ.maxY :=
  maxY_mem hab hc

theorem exists_y_eq_minY {γ : PlanarCurve} (hab : γ.a ≤ γ.b) (hc : ContinuousOn γ.y γ.domain) :
    ∃ t ∈ γ.domain, γ.y t = γ.minY :=
  minY_mem hab hc

end PlanarCurve

/-- The space `X` of infinitely smooth immersed planar curves parametrized by closed intervals. -/
def ImmersedPlanarCurve : Type :=
  { γ : PlanarCurve // γ.IsImmersed }

instance : CoeOut ImmersedPlanarCurve PlanarCurve := ⟨Subtype.val⟩

namespace ImmersedPlanarCurve

/-- Left endpoint of the parameter interval. -/
def a (γ : ImmersedPlanarCurve) : ℝ := γ.1.a

/-- Right endpoint of the parameter interval. -/
def b (γ : ImmersedPlanarCurve) : ℝ := γ.1.b

/-- Underlying parametrized curve `ℝ → ℝ²`. -/
def toFun (γ : ImmersedPlanarCurve) : ℝ → EuclideanSpace ℝ (Fin 2) := γ.1.toFun

/-- Closed parameter interval `[γ.a, γ.b]`. -/
def domain (γ : ImmersedPlanarCurve) : Set ℝ := γ.1.domain

/-- Horizontal coordinate `x(t)` of an immersed planar curve. -/
def x (γ : ImmersedPlanarCurve) (t : ℝ) : ℝ := γ.1.x t

/-- Vertical coordinate `y(t)` of an immersed planar curve. -/
def y (γ : ImmersedPlanarCurve) (t : ℝ) : ℝ := γ.1.y t

/-- Velocity vector `derivWithin γ.toFun γ.domain t` of an immersed planar curve. -/
noncomputable def vel (γ : ImmersedPlanarCurve) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.1.vel t

theorem hab (γ : ImmersedPlanarCurve) : γ.a < γ.b := γ.2.1

theorem contDiffOn (γ : ImmersedPlanarCurve) : ContDiffOn ℝ ∞ γ.toFun γ.domain := γ.2.2.1

theorem immersed (γ : ImmersedPlanarCurve) : ∀ t ∈ γ.domain, γ.vel t ≠ 0 := γ.2.2.2

@[ext]
theorem ext {γ₁ γ₂ : ImmersedPlanarCurve}
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b) (hfun : γ₁.toFun = γ₂.toFun) : γ₁ = γ₂ :=
  Subtype.ext (PlanarCurve.ext ha hb hfun)

theorem uniqueDiffOn_domain (γ : ImmersedPlanarCurve) : UniqueDiffOn ℝ γ.domain :=
  uniqueDiffOn_Icc γ.hab

theorem a_mem_domain (γ : ImmersedPlanarCurve) : γ.a ∈ γ.domain :=
  left_mem_Icc.mpr γ.hab.le

theorem b_mem_domain (γ : ImmersedPlanarCurve) : γ.b ∈ γ.domain :=
  right_mem_Icc.mpr γ.hab.le

theorem continuousOn_toFun (γ : ImmersedPlanarCurve) : ContinuousOn γ.toFun γ.domain :=
  γ.contDiffOn.continuousOn

theorem continuousOn_x (γ : ImmersedPlanarCurve) : ContinuousOn γ.x γ.domain :=
  continuous_planeX.comp_continuousOn γ.continuousOn_toFun

theorem continuousOn_y (γ : ImmersedPlanarCurve) : ContinuousOn γ.y γ.domain :=
  continuous_planeY.comp_continuousOn γ.continuousOn_toFun

theorem differentiableOn_toFun (γ : ImmersedPlanarCurve) : DifferentiableOn ℝ γ.toFun γ.domain :=
  γ.contDiffOn.differentiableOn (by simp)

theorem contDiffOn_x (γ : ImmersedPlanarCurve) : ContDiffOn ℝ ∞ γ.x γ.domain :=
  contDiff_planeX.comp_contDiffOn γ.contDiffOn

theorem contDiffOn_y (γ : ImmersedPlanarCurve) : ContDiffOn ℝ ∞ γ.y γ.domain :=
  contDiff_planeY.comp_contDiffOn γ.contDiffOn

theorem differentiableOn_x (γ : ImmersedPlanarCurve) : DifferentiableOn ℝ γ.x γ.domain :=
  γ.contDiffOn_x.differentiableOn (by simp)

theorem differentiableOn_y (γ : ImmersedPlanarCurve) : DifferentiableOn ℝ γ.y γ.domain :=
  γ.contDiffOn_y.differentiableOn (by simp)

theorem contDiffOn_vel (γ : ImmersedPlanarCurve) : ContDiffOn ℝ ∞ γ.vel γ.domain := by
  change ContDiffOn ℝ ∞ (derivWithin γ.toFun γ.domain) γ.domain
  exact (contDiffOn_infty_iff_derivWithin γ.uniqueDiffOn_domain).1 γ.contDiffOn |>.2

theorem continuousOn_vel (γ : ImmersedPlanarCurve) : ContinuousOn γ.vel γ.domain :=
  γ.contDiffOn_vel.continuousOn

theorem differentiableOn_vel (γ : ImmersedPlanarCurve) : DifferentiableOn ℝ γ.vel γ.domain :=
  γ.contDiffOn_vel.differentiableOn (by simp)

theorem norm_vel_pos (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) : 0 < ‖γ.vel t‖ :=
  norm_pos_iff.mpr (γ.immersed t ht)

theorem hasDerivWithinAt_toFun (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    HasDerivWithinAt γ.toFun (γ.vel t) γ.domain t :=
  (γ.differentiableOn_toFun t ht).hasDerivWithinAt

theorem derivWithin_x (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    derivWithin γ.x γ.domain t = planeX (γ.vel t) := by
  have h : HasDerivWithinAt (fun u ↦ planeXCLM (γ.toFun u))
      (planeXCLM (γ.vel t)) γ.domain t :=
    planeXCLM.hasFDerivAt.comp_hasDerivWithinAt t (γ.hasDerivWithinAt_toFun ht)
  exact h.derivWithin (γ.uniqueDiffOn_domain t ht)

theorem derivWithin_y (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    derivWithin γ.y γ.domain t = planeY (γ.vel t) := by
  have h : HasDerivWithinAt (fun u ↦ planeYCLM (γ.toFun u))
      (planeYCLM (γ.vel t)) γ.domain t :=
    planeYCLM.hasFDerivAt.comp_hasDerivWithinAt t (γ.hasDerivWithinAt_toFun ht)
  exact h.derivWithin (γ.uniqueDiffOn_domain t ht)

/-! ### Unit tangent vector -/

/-- The unit tangent vector `T(t) = γ'(t) / ‖γ'(t)‖` of an immersed planar curve. -/
noncomputable def unitTangent (γ : ImmersedPlanarCurve) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ‖γ.vel t‖⁻¹ • γ.vel t

theorem unitTangent_def (γ : ImmersedPlanarCurve) (t : ℝ) :
    γ.unitTangent t = ‖γ.vel t‖⁻¹ • γ.vel t :=
  rfl

theorem norm_unitTangent (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    ‖γ.unitTangent t‖ = 1 := by
  rw [unitTangent_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (γ.norm_vel_pos ht).ne'

theorem contDiffOn_unitTangent (γ : ImmersedPlanarCurve) :
    ContDiffOn ℝ ∞ γ.unitTangent γ.domain := by
  have hnorm : ContDiffOn ℝ ∞ (fun t ↦ ‖γ.vel t‖) γ.domain :=
    γ.contDiffOn_vel.norm ℝ γ.immersed
  have hinv : ContDiffOn ℝ ∞ (fun t ↦ ‖γ.vel t‖⁻¹) γ.domain :=
    hnorm.inv fun t ht ↦ (γ.norm_vel_pos ht).ne'
  exact hinv.smul γ.contDiffOn_vel

theorem continuousOn_unitTangent (γ : ImmersedPlanarCurve) :
    ContinuousOn γ.unitTangent γ.domain :=
  γ.contDiffOn_unitTangent.continuousOn

theorem differentiableOn_unitTangent (γ : ImmersedPlanarCurve) :
    DifferentiableOn ℝ γ.unitTangent γ.domain :=
  γ.contDiffOn_unitTangent.differentiableOn (by simp)

theorem hasDerivWithinAt_unitTangent (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    HasDerivWithinAt γ.unitTangent (derivWithin γ.unitTangent γ.domain t) γ.domain t :=
  (γ.differentiableOn_unitTangent t ht).hasDerivWithinAt

theorem inner_unitTangent_derivWithin_unitTangent_eq_zero (γ : ImmersedPlanarCurve)
    {t : ℝ} (ht : t ∈ γ.domain) :
    ⟪γ.unitTangent t, derivWithin γ.unitTangent γ.domain t⟫ = 0 := by
  have h1 : HasDerivWithinAt (fun u ↦ ‖γ.unitTangent u‖ ^ 2)
      (2 * ⟪γ.unitTangent t, derivWithin γ.unitTangent γ.domain t⟫) γ.domain t :=
    (γ.hasDerivWithinAt_unitTangent ht).norm_sq
  have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 γ.domain t :=
    hasDerivWithinAt_const t γ.domain (1 : ℝ)
  have heq : EqOn (fun u ↦ ‖γ.unitTangent u‖ ^ 2) (fun _ ↦ (1 : ℝ)) γ.domain := by
    intro u hu
    dsimp only
    rw [γ.norm_unitTangent hu, one_pow]
  have h2' : HasDerivWithinAt (fun u ↦ ‖γ.unitTangent u‖ ^ 2) 0 γ.domain t :=
    h2.congr heq (heq ht)
  have hd1 := h1.derivWithin (γ.uniqueDiffOn_domain t ht)
  have hd2 := h2'.derivWithin (γ.uniqueDiffOn_domain t ht)
  linarith

theorem inner_vel_derivWithin_unitTangent_eq_zero (γ : ImmersedPlanarCurve)
    {t : ℝ} (ht : t ∈ γ.domain) :
    ⟪γ.vel t, derivWithin γ.unitTangent γ.domain t⟫ = 0 := by
  have hvel : γ.vel t = ‖γ.vel t‖ • γ.unitTangent t := by
    rw [unitTangent_def, smul_smul, mul_inv_cancel₀ (γ.norm_vel_pos ht).ne', one_smul]
  rw [hvel, inner_smul_left, RCLike.conj_to_real,
    γ.inner_unitTangent_derivWithin_unitTangent_eq_zero ht, mul_zero]

/-! ### Curve length and total variation -/

/-- The arc length of an immersed planar curve on `[γ.a, γ.b]`. -/
noncomputable def curveLength (γ : ImmersedPlanarCurve) : ℝ :=
  γ.1.curveLength

theorem curveLength_def (γ : ImmersedPlanarCurve) :
    γ.curveLength = ∫ t in γ.a..γ.b, ‖γ.vel t‖ :=
  rfl

theorem continuousOn_norm_vel (γ : ImmersedPlanarCurve) :
    ContinuousOn (fun t ↦ ‖γ.vel t‖) γ.domain :=
  γ.continuousOn_vel.norm

theorem intervalIntegrable_norm_vel (γ : ImmersedPlanarCurve) :
    IntervalIntegrable (fun t ↦ ‖γ.vel t‖) volume γ.a γ.b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le γ.hab.le]
  exact γ.continuousOn_norm_vel

theorem curveLength_eq_toReal_eVariationOn (γ : ImmersedPlanarCurve) :
    γ.curveLength = (eVariationOn γ.toFun γ.domain).toReal := by
  have hvar : eVariationOn γ.toFun γ.domain = ∫⁻ t in γ.domain, ‖γ.vel t‖ₑ :=
    TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin (γ.contDiffOn.of_le (by simp))
  have hae : AEStronglyMeasurable γ.vel (volume.restrict γ.domain) :=
    γ.continuousOn_vel.aestronglyMeasurable measurableSet_Icc
  rw [curveLength_def, intervalIntegral.integral_of_le γ.hab.le,
    MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  change ∫ t in γ.domain, ‖γ.vel t‖ = (eVariationOn γ.toFun γ.domain).toReal
  rw [hvar, MeasureTheory.integral_norm_eq_lintegral_eNorm hae]

theorem curveLength_pos (γ : ImmersedPlanarCurve) : 0 < γ.curveLength := by
  rw [curveLength_def]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on γ.intervalIntegrable_norm_vel
    (fun t ht ↦ γ.norm_vel_pos (Ioo_subset_Icc_self ht)) γ.hab

theorem dist_endpoints_le_curveLength (γ : ImmersedPlanarCurve) :
    ‖γ.toFun γ.b - γ.toFun γ.a‖ ≤ γ.curveLength := by
  have hvar : BoundedVariationOn γ.toFun γ.domain := by
    change eVariationOn γ.toFun (Icc γ.1.a γ.1.b) ≠ ⊤
    rw [TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin (γ.contDiffOn.of_le (by simp))]
    have hcont : ContinuousOn (fun t ↦ ‖γ.vel t‖) γ.domain := γ.continuousOn_norm_vel
    have hint : IntegrableOn (fun t ↦ ‖γ.vel t‖) (Icc γ.1.a γ.1.b) volume :=
      (γ.continuousOn_norm_vel).integrableOn_Icc
    exact lt_top_iff_ne_top.mp (by
      simpa [HasFiniteIntegral, eNorm_norm, ImmersedPlanarCurve.toFun,
        ImmersedPlanarCurve.vel, PlanarCurve.vel, PlanarCurve.domain] using
        hint.hasFiniteIntegral)
  have hdist := hvar.dist_le γ.b_mem_domain γ.a_mem_domain
  rwa [dist_eq_norm, ← γ.curveLength_eq_toReal_eVariationOn] at hdist

end ImmersedPlanarCurve

/-! ### Bicycle map and Lemma 2.1 -/

/-- Pointwise formula for the bicycle map `φ(γ)(t) = γ(t) + γ'(t) / ‖γ'(t)‖`. -/
noncomputable def bicycleMapFun (γ : ImmersedPlanarCurve) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.toFun t + γ.unitTangent t

/-- Underlying `PlanarCurve` of `φ(γ)` before packaging immersion. -/
noncomputable def bicycleMapCurve (γ : ImmersedPlanarCurve) : PlanarCurve :=
  ⟨γ.a, γ.b, bicycleMapFun γ⟩

theorem vel_bicycleMapCurve (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    (bicycleMapCurve γ).vel t = γ.vel t + derivWithin γ.unitTangent γ.domain t := by
  have hsum : HasDerivWithinAt (bicycleMapFun γ)
      (γ.vel t + derivWithin γ.unitTangent γ.domain t) γ.domain t :=
    (γ.hasDerivWithinAt_toFun ht).add (γ.hasDerivWithinAt_unitTangent ht)
  change derivWithin (bicycleMapFun γ) γ.domain t = _
  exact hsum.derivWithin (γ.uniqueDiffOn_domain t ht)

theorem norm_sq_vel_bicycleMapCurve (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    ‖(bicycleMapCurve γ).vel t‖ ^ 2 =
      ‖γ.vel t‖ ^ 2 + ‖derivWithin γ.unitTangent γ.domain t‖ ^ 2 := by
  rw [vel_bicycleMapCurve γ ht, norm_add_sq_real,
    γ.inner_vel_derivWithin_unitTangent_eq_zero ht]
  ring

theorem isImmersed_bicycleMapCurve (γ : ImmersedPlanarCurve) :
    (bicycleMapCurve γ).IsImmersed := by
  refine ⟨γ.hab, γ.contDiffOn.add γ.contDiffOn_unitTangent, fun t ht ↦ ?_⟩
  change (bicycleMapCurve γ).vel t ≠ 0
  intro hzero
  have hsq : ‖(bicycleMapCurve γ).vel t‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_vel_bicycleMapCurve γ ht] at hsq
  have hle : ‖γ.vel t‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖derivWithin γ.unitTangent γ.domain t‖]
  have hpos : 0 < ‖γ.vel t‖ ^ 2 := sq_pos_of_pos (γ.norm_vel_pos ht)
  linarith

/-- The bicycle map `φ : X → X`, sending `γ` to `t ↦ γ(t) + γ'(t) / ‖γ'(t)‖`. -/
noncomputable def bicycleMap (γ : ImmersedPlanarCurve) : ImmersedPlanarCurve :=
  ⟨bicycleMapCurve γ, isImmersed_bicycleMapCurve γ⟩

@[simp]
theorem bicycleMap_a (γ : ImmersedPlanarCurve) : (bicycleMap γ).a = γ.a := rfl

@[simp]
theorem bicycleMap_b (γ : ImmersedPlanarCurve) : (bicycleMap γ).b = γ.b := rfl

@[simp]
theorem bicycleMap_domain (γ : ImmersedPlanarCurve) : (bicycleMap γ).domain = γ.domain := rfl

theorem bicycleMap_toFun (γ : ImmersedPlanarCurve) (t : ℝ) :
    (bicycleMap γ).toFun t = γ.toFun t + γ.unitTangent t := rfl

theorem bicycleMap_x (γ : ImmersedPlanarCurve) (t : ℝ) :
    (bicycleMap γ).x t = γ.x t + planeX (γ.unitTangent t) := rfl

theorem bicycleMap_y (γ : ImmersedPlanarCurve) (t : ℝ) :
    (bicycleMap γ).y t = γ.y t + planeY (γ.unitTangent t) := rfl

theorem bicycleMap_vel (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    (bicycleMap γ).vel t = γ.vel t + derivWithin γ.unitTangent γ.domain t :=
  vel_bicycleMapCurve γ ht

theorem norm_vel_le_norm_vel_bicycleMap (γ : ImmersedPlanarCurve) {t : ℝ} (ht : t ∈ γ.domain) :
    ‖γ.vel t‖ ≤ ‖(bicycleMap γ).vel t‖ := by
  have hsq : ‖γ.vel t‖ ^ 2 ≤ ‖(bicycleMap γ).vel t‖ ^ 2 := by
    change ‖γ.vel t‖ ^ 2 ≤ ‖(bicycleMapCurve γ).vel t‖ ^ 2
    rw [norm_sq_vel_bicycleMapCurve γ ht]
    linarith [sq_nonneg ‖derivWithin γ.unitTangent γ.domain t‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Lemma 2.1**: The bicycle map does not decrease arc length. -/
theorem curveLength_le_bicycleMap (γ : ImmersedPlanarCurve) :
    γ.curveLength ≤ (bicycleMap γ).curveLength := by
  rw [ImmersedPlanarCurve.curveLength_def, ImmersedPlanarCurve.curveLength_def,
    bicycleMap_a, bicycleMap_b]
  refine intervalIntegral.integral_mono_on γ.hab.le γ.intervalIntegrable_norm_vel
    ((bicycleMap γ).intervalIntegrable_norm_vel) fun t ht ↦ ?_
  exact norm_vel_le_norm_vel_bicycleMap γ ht

/-- **Lemma 2.1 (equality case)**: `(bicycleMap γ).curveLength = γ.curveLength` if and
only if the derivative of the unit tangent vanishes identically on `[γ.a, γ.b]`. -/
theorem curveLength_bicycleMap_eq_iff (γ : ImmersedPlanarCurve) :
    (bicycleMap γ).curveLength = γ.curveLength ↔
      ∀ t ∈ γ.domain, derivWithin γ.unitTangent γ.domain t = 0 := by
  constructor
  · intro heq t ht
    have hbi : IntervalIntegrable (fun u ↦ ‖(bicycleMap γ).vel u‖) volume γ.a γ.b := by
      simpa only [bicycleMap_a, bicycleMap_b] using (bicycleMap γ).intervalIntegrable_norm_vel
    have hdiff_int : ∫ u in γ.a..γ.b, (‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖) = 0 := by
      rw [intervalIntegral.integral_sub hbi γ.intervalIntegrable_norm_vel]
      change (bicycleMap γ).curveLength - γ.curveLength = 0
      linarith
    have hcont : ContinuousOn (fun u ↦ ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖) γ.domain :=
      (bicycleMap γ).continuousOn_norm_vel.sub γ.continuousOn_norm_vel
    have hnonneg : ∀ u ∈ Ioc γ.a γ.b, 0 ≤ ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖ := by
      intro u hu
      exact sub_nonneg.mpr (norm_vel_le_norm_vel_bicycleMap γ (Ioc_subset_Icc_self hu))
    rw [intervalIntegral.integral_of_le γ.hab.le] at hdiff_int
    have hae : (fun u ↦ ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖) =ᶠ[ae (volume.restrict (Ioc γ.a γ.b))]
        fun _ ↦ 0 := by
      have hint : IntegrableOn (fun u ↦ ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖) (Ioc γ.a γ.b) :=
        (hbi.sub γ.intervalIntegrable_norm_vel).1
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg) hint).mp hdiff_int
    have hae' : ∀ᵐ x ∂volume, x ∈ Ioc γ.a γ.b → ‖(bicycleMap γ).vel x‖ - ‖γ.vel x‖ = 0 :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae
    have hzero_on : ∀ u ∈ γ.domain, ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖ = 0 := by
      intro u hu
      by_contra hne
      have hpos : 0 < ‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖ :=
        lt_of_le_of_ne (sub_nonneg.mpr (norm_vel_le_norm_vel_bicycleMap γ hu)) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousOn_iff.mp hcont u hu (‖(bicycleMap γ).vel u‖ - ‖γ.vel u‖) hpos
      have hopen : IsOpen (Metric.ball u δ ∩ Ioo γ.a γ.b) :=
        Metric.isOpen_ball.inter isOpen_Ioo
      have hne_open : (Metric.ball u δ ∩ Ioo γ.a γ.b).Nonempty := by
        rcases lt_or_ge u γ.b with hub | hub
        · rcases lt_or_ge γ.a u with hau | hau
          · exact ⟨u, Metric.mem_ball_self hδ, hau, hub⟩
          · have hau' : u = γ.a := le_antisymm hau hu.1
            subst hau'
            let v := γ.a + min (δ / 2) ((γ.b - γ.a) / 2)
            have hmin : 0 < min (δ / 2) ((γ.b - γ.a) / 2) :=
              lt_min (half_pos hδ) (half_pos (sub_pos.mpr γ.hab))
            refine ⟨v, ?_, ?_, ?_⟩
            · rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg hmin.le]
              exact (min_le_left _ _).trans_lt (half_lt_self hδ)
            · exact lt_add_of_pos_right γ.a hmin
            · linarith [min_le_right (δ / 2) ((γ.b - γ.a) / 2)]
        · have hub' : u = γ.b := le_antisymm hu.2 hub
          subst hub'
          let v := γ.b - min (δ / 2) ((γ.b - γ.a) / 2)
          have hmin : 0 < min (δ / 2) ((γ.b - γ.a) / 2) :=
            lt_min (half_pos hδ) (half_pos (sub_pos.mpr γ.hab))
          refine ⟨v, ?_, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith), neg_sub, sub_sub_cancel]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)
          · linarith [min_le_right (δ / 2) ((γ.b - γ.a) / 2)]
          · exact sub_lt_self γ.b hmin
      have hmeas : 0 < volume (Metric.ball u δ ∩ Ioo γ.a γ.b) :=
        hopen.measure_pos volume hne_open
      have hfreq : ∃ᶠ x in ae volume, x ∈ Metric.ball u δ ∩ Ioo γ.a γ.b := by
        intro hnot
        have hzero_set : volume (Metric.ball u δ ∩ Ioo γ.a γ.b) = 0 := by
          simpa [Set.inter_def] using ae_iff.mp hnot
        exact hmeas.ne' hzero_set
      obtain ⟨x, hxmem, hx0⟩ := (hfreq.and_eventually hae').exists
      have hfx : ‖(bicycleMap γ).vel x‖ - ‖γ.vel x‖ = 0 :=
        hx0 (Ioo_subset_Ioc_self hxmem.2)
      have hlt := hball x (Ioo_subset_Icc_self hxmem.2) hxmem.1
      rw [Real.dist_eq, hfx, zero_sub, abs_neg, abs_of_pos hpos] at hlt
      exact lt_irrefl _ hlt
    have hnorm_eq : ‖(bicycleMap γ).vel t‖ = ‖γ.vel t‖ := sub_eq_zero.mp (hzero_on t ht)
    have hsq : ‖(bicycleMap γ).vel t‖ ^ 2 = ‖γ.vel t‖ ^ 2 := by rw [hnorm_eq]
    change ‖(bicycleMapCurve γ).vel t‖ ^ 2 = ‖γ.vel t‖ ^ 2 at hsq
    rw [norm_sq_vel_bicycleMapCurve γ ht] at hsq
    have hnorm0 : ‖derivWithin γ.unitTangent γ.domain t‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hzero
    rw [ImmersedPlanarCurve.curveLength_def, ImmersedPlanarCurve.curveLength_def,
      bicycleMap_a, bicycleMap_b]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le γ.hab.le] at ht
    change ‖(bicycleMapCurve γ).vel t‖ = ‖γ.vel t‖
    rw [vel_bicycleMapCurve γ ht, hzero t ht, add_zero]

/-- **Lemma 2.1 (constant unit tangent characterization)**: `(bicycleMap γ).curveLength =
γ.curveLength` if and only if `γ.unitTangent` is constant on `[γ.a, γ.b]`. -/
theorem curveLength_bicycleMap_eq_iff_const_unitTangent (γ : ImmersedPlanarCurve) :
    (bicycleMap γ).curveLength = γ.curveLength ↔
      ∀ t ∈ γ.domain, γ.unitTangent t = γ.unitTangent γ.a := by
  rw [curveLength_bicycleMap_eq_iff]
  constructor
  · intro hderiv t ht
    refine (convex_Icc γ.a γ.b).is_const_of_fderivWithin_eq_zero
      γ.differentiableOn_unitTangent (fun v hv ↦ ContinuousLinearMap.ext_ring ?_)
      ht γ.a_mem_domain
    have hd := (γ.hasDerivWithinAt_unitTangent hv).hasFDerivWithinAt
    change (fderivWithin ℝ γ.unitTangent γ.domain v) 1 = (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 1
    rw [hd.fderivWithin (γ.uniqueDiffOn_domain v hv)]
    simpa using hderiv v hv
  · intro hconst t ht
    have hzero : HasDerivWithinAt (fun _ : ℝ ↦ γ.unitTangent γ.a) 0 γ.domain t :=
      hasDerivWithinAt_const t γ.domain _
    have hsame : HasDerivWithinAt γ.unitTangent 0 γ.domain t :=
      hzero.congr (fun u hu ↦ hconst u hu) (hconst t ht)
    exact hsame.derivWithin (γ.uniqueDiffOn_domain t ht)

/-- Strict length increase under the bicycle map whenever `γ` is not a straight line segment
(i.e. `γ.unitTangent` is not constant on `[γ.a, γ.b]`). -/
theorem curveLength_lt_bicycleMap_of_not_const_unitTangent (γ : ImmersedPlanarCurve)
    (h : ∃ t ∈ γ.domain, γ.unitTangent t ≠ γ.unitTangent γ.a) :
    γ.curveLength < (bicycleMap γ).curveLength := by
  refine lt_of_le_of_ne (curveLength_le_bicycleMap γ) ?_
  intro heq
  have heq' := heq.symm
  rw [curveLength_bicycleMap_eq_iff_const_unitTangent] at heq'
  rcases h with ⟨t, ht, hne⟩
  exact hne (heq' t ht)

/-! ### Proposition 2.2: repaired vertical-extremum expansion -/

/-- **Repaired Proposition 2.2**: if `γ.y γ.a < max y`, then `max y` strictly
increases under the bicycle map `φ`. No assumption on `x'` is required. -/
theorem maxY_lt_bicycleMap_of_left_lt (γ : ImmersedPlanarCurve)
    (hleft : γ.y γ.a < γ.1.maxY) :
    γ.1.maxY < (bicycleMap γ).1.maxY := by
  set M : ℝ := γ.1.maxY
  let S : Set ℝ := {t ∈ γ.domain | γ.y t = M}
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hyt⟩ := PlanarCurve.exists_y_eq_maxY γ.hab.le γ.continuousOn_y
    exact ⟨t, ht, hyt⟩
  have hS_closed : IsClosed S := by
    have hpre : IsClosed {t ∈ γ.domain | γ.y t ∈ ({M} : Set ℝ)} :=
      γ.continuousOn_y.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    simpa [S] using hpre
  have hS_bdd : BddBelow S := ⟨γ.a, fun t ht ↦ ht.1.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_dom : tstar ∈ γ.domain := htstar_mem.1
  have htstar_y : γ.y tstar = M := htstar_mem.2
  have ha_lt_tstar : γ.a < tstar := by
    refine lt_of_le_of_ne htstar_dom.1 ?_
    intro h_eq
    have : γ.y γ.a = M := h_eq ▸ htstar_y
    exact hleft.ne this
  by_contra hnot
  have hle_M : (bicycleMap γ).1.maxY ≤ M := le_of_not_gt hnot
  have hsub : Icc γ.a tstar ⊆ γ.domain :=
    fun t ht ↦ ⟨ht.1, ht.2.trans htstar_dom.2⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (γ.continuousOn_norm_vel.mono hsub)
  let K : ℝ := max C 1
  have hvel_le_K : ∀ t ∈ Icc γ.a tstar, ‖γ.vel t‖ ≤ K := by
    intro t ht
    have hnorm := hC t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
    exact hnorm.trans (le_max_left C 1)
  have hy_le_M : ∀ t ∈ Icc γ.a tstar, γ.y t ≤ M :=
    fun t ht ↦ PlanarCurve.le_maxY γ.continuousOn_y (hsub ht)
  have hderiv_bound : ∀ t ∈ Icc γ.a tstar,
      derivWithin γ.y γ.domain t ≤ K * (M - γ.y t) := by
    intro t ht
    have htb : t ∈ γ.domain := hsub ht
    have hphi_le : (bicycleMap γ).y t ≤ M :=
      (PlanarCurve.le_maxY (bicycleMap γ).continuousOn_y htb).trans hle_M
    rw [bicycleMap_y, ImmersedPlanarCurve.unitTangent_def, planeY_smul,
      ← γ.derivWithin_y htb] at hphi_le
    have hvel_pos : 0 < ‖γ.vel t‖ := γ.norm_vel_pos htb
    have h1 : ‖γ.vel t‖⁻¹ * derivWithin γ.y γ.domain t ≤ M - γ.y t := by linarith
    have h2 : derivWithin γ.y γ.domain t ≤ ‖γ.vel t‖ * (M - γ.y t) := by
      have := mul_le_mul_of_nonneg_left h1 hvel_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvel_pos.ne', one_mul] at this
    have h3 : ‖γ.vel t‖ * (M - γ.y t) ≤ K * (M - γ.y t) :=
      mul_le_mul_of_nonneg_right (hvel_le_K t ht) (sub_nonneg.mpr (hy_le_M t ht))
    exact h2.trans h3
  let g : ℝ → ℝ := fun t ↦ (M - γ.y t) * Real.exp (K * t)
  have hg_cont : ContinuousOn g (Icc γ.a tstar) :=
    (continuousOn_const.sub (γ.continuousOn_y.mono hsub)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_diff : DifferentiableOn ℝ g (interior (Icc γ.a tstar)) := by
    rw [interior_Icc]
    have hy_diff : DifferentiableOn ℝ γ.y (Ioo γ.a tstar) :=
      γ.differentiableOn_y.mono (Ioo_subset_Icc_self.trans hsub)
    exact (differentiableOn_const M |>.sub hy_diff).mul
      ((differentiable_const K |>.mul differentiable_id).exp.differentiableOn)
  have hg_deriv_nonneg : ∀ t ∈ interior (Icc γ.a tstar), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have htd : t ∈ Ioo γ.a tstar := ht
    have htc : t ∈ Icc γ.a tstar := Ioo_subset_Icc_self htd
    have htb : t ∈ γ.domain := hsub htc
    have hIoo_sub : Ioo γ.a tstar ⊆ γ.domain := Ioo_subset_Icc_self.trans hsub
    have hy_at : HasDerivAt γ.y (derivWithin γ.y γ.domain t) t := by
      have hdw : HasDerivWithinAt γ.y (derivWithin γ.y γ.domain t) (Ioo γ.a tstar) t :=
        ((γ.differentiableOn_y t htb).hasDerivWithinAt).mono hIoo_sub
      exact hdw.hasDerivAt (isOpen_Ioo.mem_nhds htd)
    have hexp_at : HasDerivAt (fun u ↦ Real.exp (K * u)) (K * Real.exp (K * t)) t := by
      have hmul : HasDerivAt (fun u ↦ K * u) K t := by
        simpa using (hasDerivAt_id t).const_mul K
      simpa [mul_comm] using hmul.exp
    have hg_at : HasDerivAt g
        ((-derivWithin γ.y γ.domain t) * Real.exp (K * t) +
          (M - γ.y t) * (K * Real.exp (K * t))) t := by
      convert ((hasDerivAt_const t M).sub hy_at).mul hexp_at using 1
      dsimp
      ring
    rw [hg_at.deriv]
    have hfac : (-derivWithin γ.y γ.domain t) * Real.exp (K * t) +
        (M - γ.y t) * (K * Real.exp (K * t)) =
        (K * (M - γ.y t) - derivWithin γ.y γ.domain t) * Real.exp (K * t) := by
      ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr (hderiv_bound t htc)) (Real.exp_pos _).le
  have hg_mono : MonotoneOn g (Icc γ.a tstar) :=
    monotoneOn_of_deriv_nonneg (convex_Icc γ.a tstar) hg_cont hg_diff hg_deriv_nonneg
  have hga_le : g γ.a ≤ g tstar :=
    hg_mono (left_mem_Icc.mpr ha_lt_tstar.le) (right_mem_Icc.mpr ha_lt_tstar.le) ha_lt_tstar.le
  have hga_pos : 0 < g γ.a :=
    mul_pos (sub_pos.mpr hleft) (Real.exp_pos _)
  have hgt_zero : g tstar = 0 := by
    simp [g, htstar_y]
  linarith

/-- Symmetric version of repaired Proposition 2.2 for the minimum `y`-coordinate:
if `min y < γ.y γ.a`, then `min y` strictly decreases under `φ`. -/
theorem bicycleMap_minY_lt_of_lt_left (γ : ImmersedPlanarCurve)
    (hleft : γ.1.minY < γ.y γ.a) :
    (bicycleMap γ).1.minY < γ.1.minY := by
  let γnegCurve : PlanarCurve := ⟨γ.a, γ.b, fun t ↦ -γ.toFun t⟩
  have hneg_vel : ∀ t ∈ γ.domain, γnegCurve.vel t = -γ.vel t := by
    intro t ht
    have hd : HasDerivWithinAt (fun u ↦ -γ.toFun u) (-γ.vel t) γ.domain t :=
      (γ.hasDerivWithinAt_toFun ht).neg
    exact hd.derivWithin (γ.uniqueDiffOn_domain t ht)
  have hneg_imm : γnegCurve.IsImmersed := by
    refine ⟨γ.hab, γ.contDiffOn.neg, fun t ht ↦ ?_⟩
    change γnegCurve.vel t ≠ 0
    rw [hneg_vel t ht, neg_ne_zero]
    exact γ.immersed t ht
  let γneg : ImmersedPlanarCurve := ⟨γnegCurve, hneg_imm⟩
  have hy_neg : ∀ t, γneg.y t = -γ.y t := fun t ↦ rfl
  have hmax_neg : γneg.1.maxY = -γ.1.minY := by
    apply le_antisymm
    · obtain ⟨t, ht, hmax⟩ := PlanarCurve.exists_y_eq_maxY γneg.hab.le γneg.continuousOn_y
      have ht' : t ∈ γ.domain := ht
      have hmin := PlanarCurve.minY_le γ.continuousOn_y ht'
      have hyt : γneg.1.y t = -γ.1.y t := hy_neg t
      linarith
    · obtain ⟨t, ht, hmin⟩ := PlanarCurve.exists_y_eq_minY γ.hab.le γ.continuousOn_y
      have ht' : t ∈ γneg.domain := ht
      have hmax := PlanarCurve.le_maxY γneg.continuousOn_y ht'
      have hyt : γneg.1.y t = -γ.1.y t := hy_neg t
      linarith
  have hleft_neg : γneg.y γneg.a < γneg.1.maxY := by
    rw [hmax_neg, hy_neg]
    exact neg_lt_neg hleft
  have hexp := maxY_lt_bicycleMap_of_left_lt γneg hleft_neg
  have hunit_neg : ∀ t ∈ γ.domain, γneg.unitTangent t = -γ.unitTangent t := by
    intro t ht
    rw [ImmersedPlanarCurve.unitTangent_def, ImmersedPlanarCurve.unitTangent_def]
    change ‖γnegCurve.vel t‖⁻¹ • γnegCurve.vel t = -(‖γ.vel t‖⁻¹ • γ.vel t)
    rw [hneg_vel t ht, norm_neg, smul_neg]
  have hphi_y_neg : ∀ t ∈ γ.domain, (bicycleMap γneg).y t = -(bicycleMap γ).y t := by
    intro t ht
    rw [bicycleMap_y, bicycleMap_y, hy_neg, hunit_neg t ht]
    have hpy : planeY (-γ.unitTangent t) = -planeY (γ.unitTangent t) := rfl
    rw [hpy]
    ring
  have hmax_phi : (bicycleMap γneg).1.maxY = -(bicycleMap γ).1.minY := by
    apply le_antisymm
    · obtain ⟨t, ht, hmax⟩ := PlanarCurve.exists_y_eq_maxY
        (bicycleMap γneg).hab.le (bicycleMap γneg).continuousOn_y
      have ht' : t ∈ γ.domain := ht
      have hmin := PlanarCurve.minY_le (bicycleMap γ).continuousOn_y ht'
      have hyt : (bicycleMap γneg).1.y t = -(bicycleMap γ).1.y t := hphi_y_neg t ht'
      linarith
    · obtain ⟨t, ht, hmin⟩ := PlanarCurve.exists_y_eq_minY
        (bicycleMap γ).hab.le (bicycleMap γ).continuousOn_y
      have ht' : t ∈ γ.domain := ht
      have hmax := PlanarCurve.le_maxY (bicycleMap γneg).continuousOn_y ht'
      have hyt : (bicycleMap γneg).1.y t = -(bicycleMap γ).1.y t := hphi_y_neg t ht'
      linarith
  rw [hmax_neg, hmax_phi] at hexp
  exact neg_lt_neg_iff.mp hexp

/-- Corollary of `maxY_lt_bicycleMap_of_left_lt` when both endpoints satisfy `y(a), y(b) < max y`
(the natural hypothesis behind an interior maximum). -/
theorem maxY_lt_bicycleMap_of_strict_interior (γ : ImmersedPlanarCurve)
    (hbd : γ.y γ.a < γ.1.maxY ∧ γ.y γ.b < γ.1.maxY) :
    γ.1.maxY < (bicycleMap γ).1.maxY :=
  maxY_lt_bicycleMap_of_left_lt γ hbd.1

/-! ### Counterexample to the literal reading of Proposition 2.2 -/

/-- Coordinate map `t ↦ (t, -expNegInvGlue (t - 1/2))` for the Proposition `loc-maximum`
counterexample. -/
noncomputable def counterexampleFun (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePt t (-expNegInvGlue (t - 1 / 2))

private theorem contDiff_counterexampleFun : ContDiff ℝ ∞ counterexampleFun := by
  have hx : ContDiff ℝ ∞ (fun t : ℝ ↦ t) := contDiff_id
  have hy : ContDiff ℝ ∞ (fun t : ℝ ↦ -expNegInvGlue (t - 1 / 2)) :=
    ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).neg
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [counterexampleFun] using hx
  · simpa [counterexampleFun] using hy

private theorem hasDerivWithinAt_counterexampleFun (t : ℝ) :
    HasDerivWithinAt counterexampleFun
      (planePt 1 (deriv (fun u ↦ -expNegInvGlue (u - 1 / 2)) t)) (Set.Icc (0 : ℝ) 1) t := by
  have hx : HasDerivWithinAt (fun u : ℝ ↦ u) 1 (Set.Icc (0 : ℝ) 1) t :=
    (hasDerivAt_id t).hasDerivWithinAt
  have hy_diff : DifferentiableAt ℝ (fun u ↦ -expNegInvGlue (u - 1 / 2)) t :=
    ((expNegInvGlue.contDiff (n := ⊤)).comp
      (contDiff_id.sub contDiff_const)).neg.differentiable (by simp) t
  have hy : HasDerivWithinAt (fun u ↦ -expNegInvGlue (u - 1 / 2))
      (deriv (fun u ↦ -expNegInvGlue (u - 1 / 2)) t) (Set.Icc (0 : ℝ) 1) t :=
    hy_diff.hasDerivAt.hasDerivWithinAt
  have hcomb : counterexampleFun =
      fun u : ℝ ↦ u • planePt 1 0 + (-expNegInvGlue (u - 1 / 2)) • planePt 0 1 := by
    ext u i
    fin_cases i <;> simp [counterexampleFun, planePt]
  have hpt : planePt 1 (deriv (fun u ↦ -expNegInvGlue (u - 1 / 2)) t) =
      (1 : ℝ) • planePt 1 0 + (deriv (fun u ↦ -expNegInvGlue (u - 1 / 2)) t) • planePt 0 1 := by
    ext i
    fin_cases i <;> simp [planePt]
  rw [hcomb, hpt]
  exact (hx.smul_const (planePt 1 0)).add (hy.smul_const (planePt 0 1))

/-- Explicit `C^∞` curve `γ(t) = (t, -expNegInvGlue (t - 1/2))` on `[0, 1]` refuting the
literal reading of Proposition 2.2 when `γ(a) = max y` is allowed. -/
noncomputable def locMaxCounterexampleCurve : ImmersedPlanarCurve :=
  ⟨⟨0, 1, counterexampleFun⟩, by
    refine ⟨zero_lt_one, contDiff_counterexampleFun.contDiffOn, fun t ht ↦ ?_⟩
    have hd := hasDerivWithinAt_counterexampleFun t
    change derivWithin counterexampleFun (Set.Icc (0 : ℝ) 1) t ≠ 0
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    intro hzero
    have h0 : planeX (planePt 1 (deriv (fun u ↦ -expNegInvGlue (u - 1 / 2)) t)) = 0 := by
      rw [hzero, planeX_zero]
    simp at h0⟩

theorem locMaxCounterexample_a : locMaxCounterexampleCurve.a = 0 := rfl

theorem locMaxCounterexample_b : locMaxCounterexampleCurve.b = 1 := rfl

theorem locMaxCounterexample_y (t : ℝ) :
    locMaxCounterexampleCurve.y t = -expNegInvGlue (t - 1 / 2) := rfl

theorem locMaxCounterexample_y_nonpos (t : ℝ) :
    locMaxCounterexampleCurve.y t ≤ 0 := by
  rw [locMaxCounterexample_y]
  exact neg_nonpos.mpr (expNegInvGlue.nonneg _)

theorem locMaxCounterexample_maxY :
    locMaxCounterexampleCurve.1.maxY = 0 := by
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro y ⟨t, _, rfl⟩
    exact locMaxCounterexample_y_nonpos t
  · have hmem : (1 / 4 : ℝ) ∈ locMaxCounterexampleCurve.domain := by
      change (1 / 4 : ℝ) ∈ Set.Icc 0 1
      norm_num
    have h0 : locMaxCounterexampleCurve.y (1 / 4) = 0 := by
      rw [locMaxCounterexample_y, expNegInvGlue.zero_of_nonpos (by norm_num), neg_zero]
    rw [← h0]
    exact PlanarCurve.le_maxY locMaxCounterexampleCurve.continuousOn_y hmem

theorem locMaxCounterexample_bicycleMap_maxY :
    (bicycleMap locMaxCounterexampleCurve).1.maxY = 0 := by
  have hy_anti : Antitone locMaxCounterexampleCurve.y := by
    intro s t hst
    rw [locMaxCounterexample_y, locMaxCounterexample_y, neg_le_neg_iff]
    exact expNegInvGlue.monotone (sub_le_sub_right hst _)
  have hphi_le : ∀ t ∈ locMaxCounterexampleCurve.domain,
      (bicycleMap locMaxCounterexampleCurve).y t ≤ 0 := by
    intro t ht
    rw [bicycleMap_y, ImmersedPlanarCurve.unitTangent_def, planeY_smul,
      ← locMaxCounterexampleCurve.derivWithin_y ht]
    have hy_diff : DifferentiableAt ℝ locMaxCounterexampleCurve.y t := by
      change DifferentiableAt ℝ (fun u ↦ -expNegInvGlue (u - 1 / 2)) t
      exact ((expNegInvGlue.contDiff (n := ⊤)).comp
        (contDiff_id.sub contDiff_const)).neg.differentiable (by simp) t
    have hdw : derivWithin locMaxCounterexampleCurve.y locMaxCounterexampleCurve.domain t =
        deriv locMaxCounterexampleCurve.y t :=
      (hy_diff.hasDerivAt.hasDerivWithinAt).derivWithin
        (locMaxCounterexampleCurve.uniqueDiffOn_domain t ht)
    have hderiv_nonpos : deriv locMaxCounterexampleCurve.y t ≤ 0 :=
      hy_anti.deriv_nonpos
    have hterm_nonpos :
        ‖locMaxCounterexampleCurve.vel t‖⁻¹ *
          derivWithin locMaxCounterexampleCurve.y locMaxCounterexampleCurve.domain t ≤ 0 := by
      rw [hdw]
      exact mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr (norm_nonneg _)) hderiv_nonpos
    linarith [locMaxCounterexample_y_nonpos t]
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro y ⟨t, ht, rfl⟩
    exact hphi_le t ht
  · have hmem : (1 / 4 : ℝ) ∈ locMaxCounterexampleCurve.domain := by
      change (1 / 4 : ℝ) ∈ Set.Icc 0 1
      norm_num
    have hflat : ∀ᶠ u in 𝓝 (1 / 4 : ℝ), locMaxCounterexampleCurve.y u = 0 := by
      have hlt : (1 / 4 : ℝ) < 1 / 2 := by norm_num
      filter_upwards [gt_mem_nhds hlt] with u hu
      rw [locMaxCounterexample_y, expNegInvGlue.zero_of_nonpos (by linarith), neg_zero]
    have hderiv0 : derivWithin locMaxCounterexampleCurve.y
        locMaxCounterexampleCurve.domain (1 / 4) = 0 := by
      have hd0 : HasDerivAt locMaxCounterexampleCurve.y 0 (1 / 4) :=
        (hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hflat
      exact hd0.hasDerivWithinAt.derivWithin
        (locMaxCounterexampleCurve.uniqueDiffOn_domain (1 / 4) hmem)
    have hval0 : (bicycleMap locMaxCounterexampleCurve).y (1 / 4) = 0 := by
      rw [bicycleMap_y, ImmersedPlanarCurve.unitTangent_def, planeY_smul,
        ← locMaxCounterexampleCurve.derivWithin_y hmem, hderiv0, mul_zero, add_zero,
        locMaxCounterexample_y, expNegInvGlue.zero_of_nonpos (by norm_num), neg_zero]
    rw [← hval0]
    exact PlanarCurve.le_maxY (bicycleMap locMaxCounterexampleCurve).continuousOn_y hmem

/-- Complete witness refuting the literal statement of Proposition 2.2 when `γ(a) =
max y` is not excluded: `γ` is `C^∞` and immersed on `[0, 1]`, attains its maximum `y` in the
interior `(0, 1)`, has non-constant `y`, and yet `max v = max y`. -/
theorem locMaxCounterexample_witness :
    let γ := locMaxCounterexampleCurve
    (∃ t₀ ∈ Set.Ioo γ.a γ.b, γ.y t₀ = γ.1.maxY) ∧
    (¬ ∀ t ∈ γ.domain, γ.y t = γ.y γ.a) ∧
    ¬ (γ.1.maxY < (bicycleMap γ).1.maxY) := by
  refine ⟨⟨1 / 4, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [locMaxCounterexample_a]; norm_num
  · rw [locMaxCounterexample_b]; norm_num
  · rw [locMaxCounterexample_maxY, locMaxCounterexample_y,
      expNegInvGlue.zero_of_nonpos (by norm_num), neg_zero]
  · intro hconst
    have h1 := hconst 1 locMaxCounterexampleCurve.b_mem_domain
    rw [locMaxCounterexample_y, locMaxCounterexample_y, locMaxCounterexample_a] at h1
    have h0 : expNegInvGlue (0 - 1 / 2) = 0 :=
      expNegInvGlue.zero_of_nonpos (by norm_num)
    have hpos : 0 < expNegInvGlue (1 - 1 / 2) :=
      expNegInvGlue.pos_of_pos (by norm_num)
    linarith
  · rw [locMaxCounterexample_maxY, locMaxCounterexample_bicycleMap_maxY]
    exact lt_irrefl 0

/-- Non-constancy of `γ.y` on `γ.domain` is equivalent to not being identically equal to
`γ.y γ.a`. -/
theorem not_const_y_iff (γ : ImmersedPlanarCurve) :
    (¬ ∀ t ∈ γ.domain, γ.y t = γ.y γ.a) ↔ (¬ ∃ c : ℝ, ∀ t ∈ γ.domain, γ.y t = c) := by
  refine not_congr ⟨fun h ↦ ⟨γ.y γ.a, h⟩, ?_⟩
  rintro ⟨c, hc⟩ t ht
  rw [hc t ht, hc γ.a γ.a_mem_domain]

/-- Disproof of the literal statement of Proposition 2.2 without a boundary-strictness
hypothesis: there exists an immersed smooth curve with non-constant `y` attaining its maximum in
`(a, b)` that fails `max y < max (φ(γ)).y`. -/
theorem not_prop_loc_maximum :
    ¬ ∀ γ : ImmersedPlanarCurve,
      (¬ ∃ c : ℝ, ∀ t ∈ γ.domain, γ.y t = c) →
      (∃ t₀ ∈ Set.Ioo γ.a γ.b, γ.y t₀ = γ.1.maxY) →
      γ.1.maxY < (bicycleMap γ).1.maxY := by
  intro h
  obtain ⟨ht₀, hnc, hnotlt⟩ := locMaxCounterexample_witness
  exact hnotlt (h locMaxCounterexampleCurve
    ((not_const_y_iff locMaxCounterexampleCurve).mp hnc) ht₀)

/-! ### Unconditional non-vacuity witness for repaired Proposition 2.2 -/

/-- Explicit `C^∞` immersed curve `t ↦ (t, t * (1 - t))` on `[0, 1]` providing an
unconditional non-vacuity witness for `maxY_lt_bicycleMap_of_left_lt` and
`maxY_lt_bicycleMap_of_strict_interior`. -/
noncomputable def locMaxWitnessCurve : ImmersedPlanarCurve :=
  ⟨⟨0, 1, fun t ↦ planePt t (t * (1 - t))⟩, by
    have hcont : ContDiff ℝ ∞ (fun t : ℝ ↦ planePt t (t * (1 - t))) := by
      have hx : ContDiff ℝ ∞ (fun t : ℝ ↦ t) := contDiff_id
      have hy : ContDiff ℝ ∞ (fun t : ℝ ↦ t * (1 - t)) :=
        contDiff_id.mul (contDiff_const.sub contDiff_id)
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using hx
      · simpa using hy
    refine ⟨zero_lt_one, hcont.contDiffOn, fun t ht ↦ ?_⟩
    have hx : HasDerivWithinAt (fun u : ℝ ↦ u) 1 (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    have hy : HasDerivWithinAt (fun u : ℝ ↦ u * (1 - u))
        (1 * (1 - t) + t * (0 - 1)) (Set.Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id' t).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).hasDerivWithinAt
    have hcomb : (fun u : ℝ ↦ planePt u (u * (1 - u))) =
        fun u : ℝ ↦ u • planePt 1 0 + (u * (1 - u)) • planePt 0 1 := by
      ext u i
      fin_cases i <;> simp [planePt]
    have hpt : planePt 1 (1 * (1 - t) + t * (0 - 1)) =
        (1 : ℝ) • planePt 1 0 + (1 * (1 - t) + t * (0 - 1)) • planePt 0 1 := by
      ext i
      fin_cases i <;> simp [planePt]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ planePt u (u * (1 - u)))
        (planePt 1 (1 * (1 - t) + t * (0 - 1))) (Set.Icc (0 : ℝ) 1) t := by
      rw [hcomb, hpt]
      exact (hx.smul_const (planePt 1 0)).add (hy.smul_const (planePt 0 1))
    change derivWithin (fun u : ℝ ↦ planePt u (u * (1 - u))) (Set.Icc (0 : ℝ) 1) t ≠ 0
    rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    intro hzero
    have h0 : planeX (planePt 1 (1 * (1 - t) + t * (0 - 1))) = 0 := by
      rw [hzero, planeX_zero]
    simp at h0⟩

theorem locMaxWitness_lt :
    locMaxWitnessCurve.y locMaxWitnessCurve.a < locMaxWitnessCurve.1.maxY ∧
      locMaxWitnessCurve.y locMaxWitnessCurve.b < locMaxWitnessCurve.1.maxY := by
  have hhalf_mem : (1 / 2 : ℝ) ∈ locMaxWitnessCurve.domain := by
    change (1 / 2 : ℝ) ∈ Set.Icc 0 1
    norm_num
  have hle : locMaxWitnessCurve.y (1 / 2) ≤ locMaxWitnessCurve.1.maxY :=
    PlanarCurve.le_maxY locMaxWitnessCurve.continuousOn_y hhalf_mem
  have hy_half : locMaxWitnessCurve.y (1 / 2) = 1 / 4 := by
    change planeY (planePt (1 / 2 : ℝ) ((1 / 2) * (1 - 1 / 2))) = 1 / 4
    norm_num
  have hy_a : locMaxWitnessCurve.y locMaxWitnessCurve.a = 0 := by
    change planeY (planePt (0 : ℝ) ((0 : ℝ) * (1 - 0))) = 0
    norm_num
  have hy_b : locMaxWitnessCurve.y locMaxWitnessCurve.b = 0 := by
    change planeY (planePt (1 : ℝ) ((1 : ℝ) * (1 - 1))) = 0
    norm_num
  constructor <;> linarith

theorem locMaxWitness_bicycleMap_lt :
    locMaxWitnessCurve.1.maxY < (bicycleMap locMaxWitnessCurve).1.maxY :=
  maxY_lt_bicycleMap_of_strict_interior locMaxWitnessCurve locMaxWitness_lt

end Papers.arxiv_2510_10388
