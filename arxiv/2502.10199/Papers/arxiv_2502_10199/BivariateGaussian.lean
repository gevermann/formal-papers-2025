module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bivariate Gaussian Dynamics (`§3.4`, Example 2)

Formalization of Section 3.4 (`subsec:worked-out-example`) and Example 2 (`ex:gaussian`) of
Andrieu and Sanz-Serna ("On the unconventional Hug integrator", `arXiv:2502.10199`):

## Main declarations

- `ellipseParam`, `ellipseMetric`, `ellipseUnitTangent`, `ellipseUnitNormal`: angular
  parameterization and orthonormal moving frame on the ellipse `-a x₁² - b x₂² = -1` (`a, b > 0`),
  aligned with `tangentProj` and `normalProj`.
- `gaussianNPrimePerp`, `gaussianNPrimePar`: explicit rank-1 projector-derivative operators for
  the bivariate Gaussian (`Example 2`).
- `reducedHugRHS`, `IsReducedHugSolution`, `hug_ode_lift_of_isReducedHugSolution`: reduction of
  the 4D Hug ODE to the 2D `(φ, p)` system (`\eqref{eq:edophi}`–`\eqref{eq:edop}`) and exact lift
  back to `(x(t), v(t))`.
- `reducedEnergy`, `hasDerivAt_reducedEnergy_zero`, `reducedEnergy_eq_initial`: conserved energy
  integral `(c² - p²) / μ(φ)` of the reduced 2D system.
- `reducedHugRHS_eq_zero_iff`, `reducedHugJacobianDet`, `reducedHugJacobianDet_pos_of_even`,
  `reducedHugJacobianDet_neg_of_odd`: classification of equilibria into centers (`j` even) and
  saddles (`j` odd) for `b > a > 0`.
- `exists_heteroclinic_reducedHugSolution`: explicit heteroclinic connection joining the saddles
  `(-π/2, 0)` and `(π/2, 0)`.
- `rotation_of_reducedEnergy_lt`, `libration_of_reducedEnergy_gt`: separation of trajectories
  into unbounded monotone rotation (`E < c² / b`) and bounded libration (`E > c² / b`).
- Note on `ellipseUnitNormal`: `ellipseUnitNormal` uses the outward normal sign `+b¹/² sin φ`
  orthogonal to `ellipseUnitTangent` and parallel to `∇f(x) = -2 [a¹/² cos φ, b¹/² sin φ]ᵀ`
  (see `README.md#formalization-notes` and `Errata.lean`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section EllipseGeometryAndFrames

/-- Angular parameterization `x(φ) = [a⁻¹/² cos φ, b⁻¹/² sin φ]ᵀ` of the bivariate Gaussian level
set `-a x₁² - b x₂² = -1` (`§3.4`, line 502). -/
def ellipseParam (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt a)⁻¹ * Real.cos φ, (Real.sqrt b)⁻¹ * Real.sin φ]

theorem ellipseParam_def (a b φ : ℝ) :
    ellipseParam a b φ =
      WithLp.toLp 2 ![(Real.sqrt a)⁻¹ * Real.cos φ, (Real.sqrt b)⁻¹ * Real.sin φ] := rfl

@[simp, grind =]
theorem ellipseParam_apply_zero (a b φ : ℝ) :
    ellipseParam a b φ 0 = (Real.sqrt a)⁻¹ * Real.cos φ := rfl

@[simp, grind =]
theorem ellipseParam_apply_one (a b φ : ℝ) :
    ellipseParam a b φ 1 = (Real.sqrt b)⁻¹ * Real.sin φ := rfl

/-- For `a, b > 0`, `ellipseParam a b φ` lies on the level set `gaussianLogDensity a b x = -1`. -/
theorem gaussianLogDensity_ellipseParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    gaussianLogDensity a b (ellipseParam a b φ) 0 = -1 := by
  rw [gaussianLogDensity_apply, ellipseParam_apply_zero, ellipseParam_apply_one]
  have hsqa : a * ((Real.sqrt a)⁻¹ * Real.cos φ) ^ 2 = Real.cos φ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
    field_simp [ha.ne']
  have hsqb : b * ((Real.sqrt b)⁻¹ * Real.sin φ) ^ 2 = Real.sin φ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hb.le]
    field_simp [hb.ne']
  rw [hsqa, hsqb, Real.cos_sq_add_sin_sq]

/-- For `a, b > 0`, `ellipseParam a b φ` is nonzero for every angle `φ`. -/
theorem ellipseParam_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ellipseParam a b φ ≠ 0 := by
  intro h0
  have hval := gaussianLogDensity_ellipseParam ha hb φ
  rw [h0, gaussianLogDensity_apply] at hval
  simp at hval

/-- The bivariate Gaussian constraint has full row rank at every `ellipseParam a b φ`
(`a, b > 0`). -/
theorem hasFullRowRankAt_gaussianLogDensity_ellipseParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (φ : ℝ) : HasFullRowRankAt (gaussianLogDensity a b) (ellipseParam a b φ) :=
  hasFullRowRankAt_gaussianLogDensity ha hb (ellipseParam_ne_zero ha hb φ)

/-- The angular metric factor `μ(φ) = a cos² φ + b sin² φ` (`\eqref{eq:mu}`, line 510). -/
def ellipseMetric (a b φ : ℝ) : ℝ :=
  a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2

theorem ellipseMetric_def (a b φ : ℝ) :
    ellipseMetric a b φ = a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 := rfl

theorem min_le_ellipseMetric (a b φ : ℝ) : min a b ≤ ellipseMetric a b φ := by
  have hcos : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
  have hsin : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
  calc min a b
      = min a b * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = min a b * Real.cos φ ^ 2 + min a b * Real.sin φ ^ 2 := by ring
    _ ≤ a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 := by
        gcongr
        · exact min_le_left a b
        · exact min_le_right a b

theorem ellipseMetric_le_max (a b φ : ℝ) : ellipseMetric a b φ ≤ max a b := by
  have hcos : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
  have hsin : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
  calc a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2
      ≤ max a b * Real.cos φ ^ 2 + max a b * Real.sin φ ^ 2 := by
        gcongr
        · exact le_max_left a b
        · exact le_max_right a b
    _ = max a b * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = max a b := by rw [Real.cos_sq_add_sin_sq, mul_one]

theorem ellipseMetric_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    0 < ellipseMetric a b φ :=
  lt_of_lt_of_le (lt_min ha hb) (min_le_ellipseMetric a b φ)

theorem ellipseMetric_neg (a b φ : ℝ) : ellipseMetric a b (-φ) = ellipseMetric a b φ := by
  simp [ellipseMetric_def]

/-- Angular derivative `dμ/dφ = (b - a) sin(2φ)` of `ellipseMetric a b`. -/
theorem hasDerivAt_ellipseMetric (a b φ : ℝ) :
    HasDerivAt (ellipseMetric a b) ((b - a) * Real.sin (2 * φ)) φ := by
  have hcos : HasDerivAt (fun θ ↦ Real.cos θ ^ 2) (2 * Real.cos φ ^ 1 * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).pow 2
  have hsin : HasDerivAt (fun θ ↦ Real.sin θ ^ 2) (2 * Real.sin φ ^ 1 * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).pow 2
  have hsum : HasDerivAt (ellipseMetric a b)
      (a * (2 * Real.cos φ ^ 1 * (-Real.sin φ)) + b * (2 * Real.sin φ ^ 1 * Real.cos φ)) φ :=
    (hcos.const_mul a).add (hsin.const_mul b)
  refine hsum.congr_deriv ?_
  rw [Real.sin_two_mul]
  ring

/-- Angular derivative `d(μ⁻¹/²)/dφ = (1/2)(a - b) μ⁻³/² sin(2φ)` for `a, b > 0`. -/
theorem hasDerivAt_inv_sqrt_ellipseMetric {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    HasDerivAt (fun θ ↦ (Real.sqrt (ellipseMetric a b θ))⁻¹)
      ((1 / 2) * (a - b) * (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * Real.sin (2 * φ)) φ := by
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  have hsqrt : HasDerivAt (fun θ ↦ Real.sqrt (ellipseMetric a b θ))
      ((1 / (2 * Real.sqrt (ellipseMetric a b φ))) * ((b - a) * Real.sin (2 * φ))) φ :=
    (Real.hasDerivAt_sqrt hμ.ne').comp φ (hasDerivAt_ellipseMetric a b φ)
  have hsqrt_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  refine (hsqrt.inv hsqrt_ne).congr_deriv ?_
  field_simp [hsqrt_ne]
  ring

/-- Unit tangent vector `t(φ) = μ⁻¹/² [-b¹/² sin φ, a¹/² cos φ]ᵀ` (`§3.4`, line 506). -/
def ellipseUnitTangent (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (ellipseMetric a b φ))⁻¹ •
    WithLp.toLp 2 ![-(Real.sqrt b) * Real.sin φ, Real.sqrt a * Real.cos φ]

theorem ellipseUnitTangent_def (a b φ : ℝ) :
    ellipseUnitTangent a b φ = (Real.sqrt (ellipseMetric a b φ))⁻¹ •
      WithLp.toLp 2 ![-(Real.sqrt b) * Real.sin φ, Real.sqrt a * Real.cos φ] := rfl

@[simp, grind =]
theorem ellipseUnitTangent_apply_zero (a b φ : ℝ) :
    ellipseUnitTangent a b φ 0 =
      (Real.sqrt (ellipseMetric a b φ))⁻¹ * (-(Real.sqrt b) * Real.sin φ) := rfl

@[simp, grind =]
theorem ellipseUnitTangent_apply_one (a b φ : ℝ) :
    ellipseUnitTangent a b φ 1 = (Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) :=
  rfl

/-- Unit normal vector `n(φ) = μ⁻¹/² [a¹/² cos φ, b¹/² sin φ]ᵀ` (`§3.4`, line 514 repaired sign). -/
def ellipseUnitNormal (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (ellipseMetric a b φ))⁻¹ •
    WithLp.toLp 2 ![Real.sqrt a * Real.cos φ, Real.sqrt b * Real.sin φ]

theorem ellipseUnitNormal_def (a b φ : ℝ) :
    ellipseUnitNormal a b φ = (Real.sqrt (ellipseMetric a b φ))⁻¹ •
      WithLp.toLp 2 ![Real.sqrt a * Real.cos φ, Real.sqrt b * Real.sin φ] := rfl

@[simp, grind =]
theorem ellipseUnitNormal_apply_zero (a b φ : ℝ) :
    ellipseUnitNormal a b φ 0 = (Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) :=
  rfl

@[simp, grind =]
theorem ellipseUnitNormal_apply_one (a b φ : ℝ) :
    ellipseUnitNormal a b φ 1 = (Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt b * Real.sin φ) :=
  rfl

/-- `ellipseUnitTangent a b φ` has unit Euclidean norm for `a, b > 0`. -/
theorem norm_ellipseUnitTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ‖ellipseUnitTangent a b φ‖ = 1 := by
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, one_pow]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one]
  calc ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (-(Real.sqrt b) * Real.sin φ)) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (-(Real.sqrt b) * Real.sin φ)) +
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ))
      = ((Real.sqrt (ellipseMetric a b φ)) ^ 2)⁻¹ *
          ((Real.sqrt a) ^ 2 * Real.cos φ ^ 2 + (Real.sqrt b) ^ 2 * Real.sin φ ^ 2) := by ring
    _ = (ellipseMetric a b φ)⁻¹ * ellipseMetric a b φ := by
          rw [Real.sq_sqrt hμ.le, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, ellipseMetric_def]
    _ = 1 := inv_mul_cancel₀ hμ.ne'

/-- `ellipseUnitNormal a b φ` has unit Euclidean norm for `a, b > 0`. -/
theorem norm_ellipseUnitNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ‖ellipseUnitNormal a b φ‖ = 1 := by
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, one_pow]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one]
  calc ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) +
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt b * Real.sin φ)) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt b * Real.sin φ))
      = ((Real.sqrt (ellipseMetric a b φ)) ^ 2)⁻¹ *
          ((Real.sqrt a) ^ 2 * Real.cos φ ^ 2 + (Real.sqrt b) ^ 2 * Real.sin φ ^ 2) := by ring
    _ = (ellipseMetric a b φ)⁻¹ * ellipseMetric a b φ := by
          rw [Real.sq_sqrt hμ.le, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, ellipseMetric_def]
    _ = 1 := inv_mul_cancel₀ hμ.ne'

/-- `ellipseUnitTangent a b φ` and `ellipseUnitNormal a b φ` are orthogonal. -/
theorem inner_ellipseUnitTangent_ellipseUnitNormal (a b φ : ℝ) :
    ⟪ellipseUnitTangent a b φ, ellipseUnitNormal a b φ⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one,
    ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one]
  ring

private lemma mem_tangentSubspace_ellipseUnitTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ellipseUnitTangent a b φ ∈ tangentSubspace (gaussianLogDensity a b) (ellipseParam a b φ) := by
  rw [mem_tangentSubspace_iff]
  ext i
  fin_cases i
  change fderiv ℝ (gaussianLogDensity a b) (ellipseParam a b φ) (ellipseUnitTangent a b φ) 0 = 0
  rw [fderiv_gaussianLogDensity_apply, ellipseParam_apply_zero, ellipseParam_apply_one,
    ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one]
  have ha' : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
    have hsq : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha.le).symm
    calc a * (Real.sqrt a)⁻¹ = Real.sqrt a ^ 2 * (Real.sqrt a)⁻¹ := by congr 1
      _ = Real.sqrt a := by field_simp [(Real.sqrt_pos.mpr ha).ne']
  have hb' : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
    have hsq : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb.le).symm
    calc b * (Real.sqrt b)⁻¹ = Real.sqrt b ^ 2 * (Real.sqrt b)⁻¹ := by congr 1
      _ = Real.sqrt b := by field_simp [(Real.sqrt_pos.mpr hb).ne']
  calc -2 * a * ((Real.sqrt a)⁻¹ * Real.cos φ) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (-(Real.sqrt b) * Real.sin φ)) -
        2 * b * ((Real.sqrt b)⁻¹ * Real.sin φ) *
        ((Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ))
      = 2 * (a * (Real.sqrt a)⁻¹) * Real.sqrt b * (Real.sqrt (ellipseMetric a b φ))⁻¹ *
          Real.cos φ * Real.sin φ -
        2 * (b * (Real.sqrt b)⁻¹) * Real.sqrt a * (Real.sqrt (ellipseMetric a b φ))⁻¹ *
          Real.sin φ * Real.cos φ := by ring
    _ = 0 := by rw [ha', hb']; ring

private lemma mem_normalSubspace_ellipseUnitNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ellipseUnitNormal a b φ ∈ normalSubspace (gaussianLogDensity a b) (ellipseParam a b φ) := by
  rw [mem_normalSubspace_iff]
  intro v hv
  have hv0 : -2 * a * ellipseParam a b φ 0 * v 0 - 2 * b * ellipseParam a b φ 1 * v 1 = 0 := by
    rw [← fderiv_gaussianLogDensity_apply, (mem_tangentSubspace_iff _ _ _).mp hv]
    rfl
  have ha' : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
    have hsq : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha.le).symm
    calc a * (Real.sqrt a)⁻¹ = Real.sqrt a ^ 2 * (Real.sqrt a)⁻¹ := by congr 1
      _ = Real.sqrt a := by field_simp [(Real.sqrt_pos.mpr ha).ne']
  have hb' : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
    have hsq : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb.le).symm
    calc b * (Real.sqrt b)⁻¹ = Real.sqrt b ^ 2 * (Real.sqrt b)⁻¹ := by congr 1
      _ = Real.sqrt b := by field_simp [(Real.sqrt_pos.mpr hb).ne']
  rw [ellipseParam_apply_zero, ellipseParam_apply_one] at hv0
  have hlin : Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1 = 0 := by
    have h1 : -2 * (Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1) = 0 := by
      calc -2 * (Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1)
          = -2 * ((a * (Real.sqrt a)⁻¹) * Real.cos φ * v 0 +
              (b * (Real.sqrt b)⁻¹) * Real.sin φ * v 1) := by rw [ha', hb']
        _ = -2 * a * ((Real.sqrt a)⁻¹ * Real.cos φ) * v 0 -
              2 * b * ((Real.sqrt b)⁻¹ * Real.sin φ) * v 1 := by ring
        _ = 0 := hv0
    linarith
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one]
  calc (Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) * v 0 +
        (Real.sqrt (ellipseMetric a b φ))⁻¹ * (Real.sqrt b * Real.sin φ) * v 1
      = (Real.sqrt (ellipseMetric a b φ))⁻¹ *
          (Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1) := by ring
    _ = 0 := by rw [hlin, mul_zero]

@[simp]
theorem tangentProj_ellipseUnitTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    tangentProj (gaussianLogDensity a b) (ellipseParam a b φ) (ellipseUnitTangent a b φ) =
      ellipseUnitTangent a b φ :=
  (mem_tangentSubspace_iff_tangentProj_eq_self _ _ _).mp
    (mem_tangentSubspace_ellipseUnitTangent ha hb φ)

@[simp]
theorem normalProj_ellipseUnitTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    normalProj (gaussianLogDensity a b) (ellipseParam a b φ) (ellipseUnitTangent a b φ) = 0 :=
  (mem_tangentSubspace_iff_normalProj_eq_zero _ _ _).mp
    (mem_tangentSubspace_ellipseUnitTangent ha hb φ)

@[simp]
theorem normalProj_ellipseUnitNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    normalProj (gaussianLogDensity a b) (ellipseParam a b φ) (ellipseUnitNormal a b φ) =
      ellipseUnitNormal a b φ :=
  (mem_normalSubspace_iff_normalProj_eq_self _ _ _).mp
    (mem_normalSubspace_ellipseUnitNormal ha hb φ)

@[simp]
theorem tangentProj_ellipseUnitNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    tangentProj (gaussianLogDensity a b) (ellipseParam a b φ) (ellipseUnitNormal a b φ) = 0 := by
  rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply,
    normalProj_ellipseUnitNormal ha hb φ, sub_self]

/-- Angular derivative `dx/dφ = (ab)⁻¹/² μ¹/² t(φ)` of `ellipseParam a b`. -/
theorem hasDerivAt_ellipseParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    HasDerivAt (ellipseParam a b)
      (((Real.sqrt (a * b))⁻¹ * Real.sqrt (ellipseMetric a b φ)) • ellipseUnitTangent a b φ) φ := by
  have h0 : HasDerivAt (fun θ ↦ (Real.sqrt a)⁻¹ * Real.cos θ)
      ((Real.sqrt a)⁻¹ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (Real.sqrt a)⁻¹
  have h1 : HasDerivAt (fun θ ↦ (Real.sqrt b)⁻¹ * Real.sin θ)
      ((Real.sqrt b)⁻¹ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (Real.sqrt b)⁻¹
  have hvec := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hfun :
      ((fun θ ↦ ((Real.sqrt a)⁻¹ * Real.cos θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        fun θ ↦ ((Real.sqrt b)⁻¹ * Real.sin θ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      ellipseParam a b := by
    ext θ i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [hfun] at hvec
  have hμ_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipseMetric_pos ha hb φ)).ne'
  refine hvec.congr_deriv ?_
  ext i
  fin_cases i
  · simp only [ellipseUnitTangent_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.zero_eta, ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero]
    rw [Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]
  · simp only [ellipseUnitTangent_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, zero_add]
    rw [Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]

/-- Angular derivative `dt/dφ = -(ab)¹/² μ⁻¹ n(φ)` of `ellipseUnitTangent a b`. -/
theorem hasDerivAt_ellipseUnitTangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    HasDerivAt (ellipseUnitTangent a b)
      (-(Real.sqrt (a * b) * (ellipseMetric a b φ)⁻¹) • ellipseUnitNormal a b φ) φ := by
  let s : ℝ → ℝ := fun θ ↦ (Real.sqrt (ellipseMetric a b θ))⁻¹
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    (-(Real.sqrt b) * Real.sin θ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (Real.sqrt a * Real.cos θ) • EuclideanSpace.single (1 : Fin 2) 1
  have heq : ellipseUnitTangent a b = fun θ ↦ s θ • u θ := by
    ext θ i
    fin_cases i <;> simp [s, u, EuclideanSpace.single]
  have hs : HasDerivAt s
      ((1 / 2) * (a - b) * (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * Real.sin (2 * φ)) φ :=
    hasDerivAt_inv_sqrt_ellipseMetric ha hb φ
  have hu0 : HasDerivAt (fun θ ↦ -(Real.sqrt b) * Real.sin θ) (-(Real.sqrt b) * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (-(Real.sqrt b))
  have hu1 : HasDerivAt (fun θ ↦ Real.sqrt a * Real.cos θ) (-(Real.sqrt a) * Real.sin φ) φ := by
    simpa [neg_mul] using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt a)
  have hu := (hu0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hu1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  have hμ_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsqμ : Real.sqrt (ellipseMetric a b φ) ^ 2 = ellipseMetric a b φ := Real.sq_sqrt hμ.le
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  rw [heq]
  refine (hs.smul hu).congr_deriv ?_
  ext i
  fin_cases i
  · dsimp only [s, u]
    simp only [ellipseUnitNormal_apply_zero, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.zero_eta, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
      add_zero]
    rw [Real.sin_two_mul, Real.sqrt_mul ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]
    rw [hsqμ, hsqa, ellipseMetric_def]
    calc _ = (-(Real.cos φ * a * b * Real.sin φ ^ 2) - Real.cos φ ^ 3 * a ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = _ := by
            rw [Real.cos_sq_add_sin_sq φ]
            ring
  · dsimp only [s, u]
    simp only [ellipseUnitNormal_apply_one, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
      zero_add]
    rw [Real.sin_two_mul, Real.sqrt_mul ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]
    rw [hsqμ, hsqb, ellipseMetric_def]
    calc _ = (-(Real.sin φ * a * Real.cos φ ^ 2 * b) - Real.sin φ ^ 3 * b ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = _ := by
            rw [Real.cos_sq_add_sin_sq φ]
            ring

/-- Angular derivative `dn/dφ = (ab)¹/² μ⁻¹ t(φ)` of `ellipseUnitNormal a b`. -/
theorem hasDerivAt_ellipseUnitNormal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    HasDerivAt (ellipseUnitNormal a b)
      ((Real.sqrt (a * b) * (ellipseMetric a b φ)⁻¹) • ellipseUnitTangent a b φ) φ := by
  let s : ℝ → ℝ := fun θ ↦ (Real.sqrt (ellipseMetric a b θ))⁻¹
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    (Real.sqrt a * Real.cos θ) • EuclideanSpace.single (0 : Fin 2) 1 +
    (Real.sqrt b * Real.sin θ) • EuclideanSpace.single (1 : Fin 2) 1
  have heq : ellipseUnitNormal a b = fun θ ↦ s θ • w θ := by
    ext θ i
    fin_cases i <;> simp [s, w, EuclideanSpace.single]
  have hs : HasDerivAt s
      ((1 / 2) * (a - b) * (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * Real.sin (2 * φ)) φ :=
    hasDerivAt_inv_sqrt_ellipseMetric ha hb φ
  have hw0 : HasDerivAt (fun θ ↦ Real.sqrt a * Real.cos θ) (-(Real.sqrt a) * Real.sin φ) φ := by
    simpa [neg_mul] using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt a)
  have hw1 : HasDerivAt (fun θ ↦ Real.sqrt b * Real.sin θ) (Real.sqrt b * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (Real.sqrt b)
  have hw := (hw0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hw1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  have hμ_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsqμ : Real.sqrt (ellipseMetric a b φ) ^ 2 = ellipseMetric a b φ := Real.sq_sqrt hμ.le
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  rw [heq]
  refine (hs.smul hw).congr_deriv ?_
  ext i
  fin_cases i
  · dsimp only [s, w]
    simp only [ellipseUnitTangent_apply_zero, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.zero_eta, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
      add_zero]
    rw [Real.sin_two_mul, Real.sqrt_mul ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]
    rw [hsqμ, hsqb, ellipseMetric_def]
    calc _ = (-(Real.sin φ * a * Real.cos φ ^ 2 * b) - Real.sin φ ^ 3 * b ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = _ := by
            rw [Real.cos_sq_add_sin_sq φ]
            ring
  · dsimp only [s, w]
    simp only [ellipseUnitTangent_apply_one, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero,
      zero_add]
    rw [Real.sin_two_mul, Real.sqrt_mul ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', hμ_ne]
    rw [hsqμ, hsqa, ellipseMetric_def]
    calc _ = (Real.cos φ * a * b * Real.sin φ ^ 2 + Real.cos φ ^ 3 * a ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = _ := by
            rw [Real.cos_sq_add_sin_sq φ]
            ring

end EllipseGeometryAndFrames

section ReducedHugODEAndLift

/-- Rank-1 normal component `N'_⊥(x)[w] z` of the projector derivative for `f(x) = -a x₁² - b x₂²`
(`Example 2`, line 355). -/
def gaussianNPrimePerp (a b : ℝ) (x w z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (a * b * (w 1 * x 0 - w 0 * x 1) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) ^ 2 *
    (-b * x 1 * z 0 + a * x 0 * z 1)) • WithLp.toLp 2 ![a * x 0, b * x 1]

/-- Rank-1 tangential component `N'_∥(x)[w] z = (N'_⊥(x)[w])ᵀ z` of the projector derivative for
`f(x) = -a x₁² - b x₂²` (`Example 2`, line 364). -/
def gaussianNPrimePar (a b : ℝ) (x w z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (a * b * (w 1 * x 0 - w 0 * x 1) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) ^ 2 *
    (a * x 0 * z 0 + b * x 1 * z 1)) • WithLp.toLp 2 ![-b * x 1, a * x 0]

/-- `gaussianNPrimePar a b x w` is the Euclidean adjoint (transpose) of
`gaussianNPrimePerp a b x w`. -/
theorem inner_gaussianNPrimePerp_eq_inner_gaussianNPrimePar (a b : ℝ)
    (x w z u : EuclideanSpace ℝ (Fin 2)) :
    ⟪gaussianNPrimePerp a b x w z, u⟫_ℝ = ⟪z, gaussianNPrimePar a b x w u⟫_ℝ := by
  simp only [gaussianNPrimePerp, gaussianNPrimePar, PiLp.inner_apply,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Right-hand side of the reduced 2D `(φ, p)` ODE system (`\eqref{eq:edophi}`–`\eqref{eq:edop}`,
lines 525–530). -/
def reducedHugRHS (a b c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b z.1))⁻¹ * z.2,
   (1 / 2) * Real.sqrt (a * b) * (a - b) *
     (Real.sqrt (ellipseMetric a b z.1))⁻¹ ^ 3 * Real.sin (2 * z.1) * (c ^ 2 - z.2 ^ 2))

theorem reducedHugRHS_def (a b c : ℝ) (z : ℝ × ℝ) :
    reducedHugRHS a b c z =
      (Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b z.1))⁻¹ * z.2,
       (1 / 2) * Real.sqrt (a * b) * (a - b) *
         (Real.sqrt (ellipseMetric a b z.1))⁻¹ ^ 3 * Real.sin (2 * z.1) * (c ^ 2 - z.2 ^ 2)) := rfl

/-- Predicate asserting that `(φ, p)` solves the reduced 2D Hug system
`\eqref{eq:edophi}`–`\eqref{eq:edop}` globally on `ℝ`. -/
def IsReducedHugSolution (a b c : ℝ) (φ p : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt φ (reducedHugRHS a b c (φ t, p t)).1 t ∧
    HasDerivAt p (reducedHugRHS a b c (φ t, p t)).2 t

private lemma gaussianNPrime_frame_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ p n : ℝ) :
    let x := ellipseParam a b φ
    let v := p • ellipseUnitTangent a b φ + n • ellipseUnitNormal a b φ
    let w := tangentProj (gaussianLogDensity a b) x v - normalProj (gaussianLogDensity a b) x v
    let κ := (1 / 2) * Real.sqrt (a * b) * (a - b) *
      (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * Real.sin (2 * φ)
    gaussianNPrimePar a b x w v - gaussianNPrimePerp a b x w v =
      (n * (κ * n + a * b * (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * p)) •
        ellipseUnitTangent a b φ -
      (p * (κ * n + a * b * (Real.sqrt (ellipseMetric a b φ))⁻¹ ^ 3 * p)) •
        ellipseUnitNormal a b φ := by
  intro x v w κ
  have hw_eq : w = p • ellipseUnitTangent a b φ - n • ellipseUnitNormal a b φ := by
    have htan : tangentProj (gaussianLogDensity a b) x v = p • ellipseUnitTangent a b φ := by
      dsimp only [v, x]
      rw [map_add, map_smul, map_smul,
        tangentProj_ellipseUnitTangent ha hb φ,
        tangentProj_ellipseUnitNormal ha hb φ,
        smul_zero, add_zero]
    have hnorm : normalProj (gaussianLogDensity a b) x v = n • ellipseUnitNormal a b φ := by
      dsimp only [v, x]
      rw [map_add, map_smul, map_smul,
        normalProj_ellipseUnitTangent ha hb φ,
        normalProj_ellipseUnitNormal ha hb φ,
        smul_zero, zero_add]
    dsimp only [w]
    rw [htan, hnorm]
  have hμ : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  have hμ_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have ha_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsqμ : Real.sqrt (ellipseMetric a b φ) ^ 2 = ellipseMetric a b φ := Real.sq_sqrt hμ.le
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hcube_a : Real.sqrt a ^ 3 = a * Real.sqrt a := by
    calc Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a := by ring
      _ = a * Real.sqrt a := by rw [hsqa]
  have hcube_b : Real.sqrt b ^ 3 = b * Real.sqrt b := by
    calc Real.sqrt b ^ 3 = Real.sqrt b ^ 2 * Real.sqrt b := by ring
      _ = b * Real.sqrt b := by rw [hsqb]
  have hpow4_a : Real.sqrt a ^ 4 = a ^ 2 := by
    calc Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 := by ring
      _ = a ^ 2 := by rw [hsqa]
  have hpow4_b : Real.sqrt b ^ 4 = b ^ 2 := by
    calc Real.sqrt b ^ 4 = (Real.sqrt b ^ 2) ^ 2 := by ring
      _ = b ^ 2 := by rw [hsqb]
  have hpow5_a : Real.sqrt a ^ 5 = a ^ 2 * Real.sqrt a := by
    calc Real.sqrt a ^ 5 = (Real.sqrt a ^ 2) ^ 2 * Real.sqrt a := by ring
      _ = a ^ 2 * Real.sqrt a := by rw [hsqa]
  have hpow5_b : Real.sqrt b ^ 5 = b ^ 2 * Real.sqrt b := by
    calc Real.sqrt b ^ 5 = (Real.sqrt b ^ 2) ^ 2 * Real.sqrt b := by ring
      _ = b ^ 2 * Real.sqrt b := by rw [hsqb]
  have hab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hdenom : a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2 = ellipseMetric a b φ := by
    simp only [x, ellipseParam_apply_zero, ellipseParam_apply_one, ellipseMetric_def]
    field_simp [ha_ne, hb_ne]
    rw [hsqa, hsqb]
    ring
  have hw_cross : w 1 * x 0 - w 0 * x 1 =
      (Real.sqrt (ellipseMetric a b φ))⁻¹ *
        (p + ((a - b) / (2 * (Real.sqrt a * Real.sqrt b))) * Real.sin (2 * φ) * n) := by
    rw [hw_eq]
    simp only [x, ellipseParam_apply_zero, ellipseParam_apply_one,
      ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one,
      ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Real.sin_two_mul]
    field_simp [ha_ne, hb_ne, hμ_ne]
    calc Real.cos φ * Real.sqrt b * (p * Real.sqrt a * Real.cos φ - n * Real.sqrt b * Real.sin φ) -
          Real.sqrt a * Real.sin φ *
            (-(p * Real.sqrt b * Real.sin φ) - Real.sqrt a * Real.cos φ * n)
        = Real.cos φ * n * Real.sin φ * (Real.sqrt a ^ 2 - Real.sqrt b ^ 2) +
            Real.sqrt a * Real.sqrt b * p * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = p * Real.sqrt a * Real.sqrt b + Real.cos φ * n * Real.sin φ * (a - b) := by
            rw [hsqa, hsqb, Real.cos_sq_add_sin_sq φ]
            ring
  ext i
  fin_cases i
  · simp only [gaussianNPrimePar, gaussianNPrimePerp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hdenom, hw_cross]
    simp only [v, x, κ, ellipseParam_apply_zero, ellipseParam_apply_one,
      ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one,
      ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
    field_simp [ha_ne, hb_ne, hμ_ne]
    rw [hab, hsqμ, ellipseMetric_def]
    ring_nf
    rw [hpow5_a, hpow5_b, hpow4_a, hpow4_b, hcube_a, hcube_b, hsqa, hsqb]
    ring
  · simp only [gaussianNPrimePar, gaussianNPrimePerp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hdenom, hw_cross]
    simp only [v, x, κ, ellipseParam_apply_zero, ellipseParam_apply_one,
      ellipseUnitTangent_apply_zero, ellipseUnitTangent_apply_one,
      ellipseUnitNormal_apply_zero, ellipseUnitNormal_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [ha_ne, hb_ne, hμ_ne]
    rw [hab, hsqμ, ellipseMetric_def]
    ring_nf
    rw [hpow5_a, hpow5_b, hpow4_a, hpow4_b, hcube_a, hcube_b, hsqa, hsqb]
    ring

/-- **4D Hug ODE Lift (`§3.4`, lines 520–530)**: given `(φ, p)` solving the reduced 2D system
`\eqref{eq:edophi}`–`\eqref{eq:edop}` and `n(t)` satisfying `p(t)² + n(t)² = c²` and
`dn/dt = -(1/2)(ab)¹/²(a - b)μ⁻³/² sin(2φ) p n`, the curve `x(t) = ellipseParam a b (φ t)` and
velocity `v(t) = p(t) t(φ(t)) + n(t) n(φ(t))` stay on `gaussianLogDensity a b x = -1`, conserve
`‖v(t)‖² = c²`, and solve the full 4D Hug ODE `\eqref{eq:odebis1}`–`\eqref{eq:odebis2}`. -/
theorem hug_ode_lift_of_isReducedHugSolution {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {φ p n : ℝ → ℝ} (hsol : IsReducedHugSolution a b c φ p)
    (hconst : ∀ t, p t ^ 2 + n t ^ 2 = c ^ 2)
    (hn : ∀ t, HasDerivAt n
      (-(1 / 2) * Real.sqrt (a * b) * (a - b) *
        (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t) * p t * n t) t)
    (t : ℝ) :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ellipseParam a b (φ s)
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
      p s • ellipseUnitTangent a b (φ s) + n s • ellipseUnitNormal a b (φ s)
    gaussianLogDensity a b (x t) 0 = -1 ∧
      ‖v t‖ ^ 2 = c ^ 2 ∧
      HasDerivAt x (tangentProj (gaussianLogDensity a b) (x t) (v t)) t ∧
      HasDerivAt v
        (gaussianNPrimePar a b (x t)
          (tangentProj (gaussianLogDensity a b) (x t) (v t) -
            normalProj (gaussianLogDensity a b) (x t) (v t)) (v t) -
         gaussianNPrimePerp a b (x t)
          (tangentProj (gaussianLogDensity a b) (x t) (v t) -
            normalProj (gaussianLogDensity a b) (x t) (v t)) (v t)) t := by
  intro x v
  obtain ⟨hφ, hp⟩ := hsol t
  have hμ : 0 < ellipseMetric a b (φ t) := ellipseMetric_pos ha hb (φ t)
  have hμ_ne : Real.sqrt (ellipseMetric a b (φ t)) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hab_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  refine ⟨gaussianLogDensity_ellipseParam ha hb (φ t), ?_, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [real_inner_add_add_self, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_ellipseUnitTangent_ellipseUnitNormal, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_ellipseUnitTangent ha hb (φ t),
      norm_ellipseUnitNormal ha hb (φ t)]
    linarith [hconst t]
  · have hx_comp := (hasDerivAt_ellipseParam ha hb (φ t)).scomp t hφ
    have htan_v : tangentProj (gaussianLogDensity a b) (x t) (v t) =
        p t • ellipseUnitTangent a b (φ t) := by
      dsimp only [x, v]
      rw [map_add, map_smul, map_smul,
        tangentProj_ellipseUnitTangent ha hb (φ t),
        tangentProj_ellipseUnitNormal ha hb (φ t),
        smul_zero, add_zero]
    rw [htan_v]
    refine hx_comp.congr_deriv ?_
    rw [smul_smul]
    congr 1
    dsimp only [reducedHugRHS]
    field_simp [hab_ne, hμ_ne]
  · have ht_comp := (hasDerivAt_ellipseUnitTangent ha hb (φ t)).scomp t hφ
    have hn_comp := (hasDerivAt_ellipseUnitNormal ha hb (φ t)).scomp t hφ
    have hv_deriv := (hp.smul ht_comp).add ((hn t).smul hn_comp)
    rw [gaussianNPrime_frame_eval ha hb (φ t) (p t) (n t)]
    refine hv_deriv.congr_deriv ?_
    have hsqμ : Real.sqrt (ellipseMetric a b (φ t)) ^ 2 = ellipseMetric a b (φ t) :=
      Real.sq_sqrt hμ.le
    have hinv_prod : (ellipseMetric a b (φ t))⁻¹ * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ =
        (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 := by
      calc (ellipseMetric a b (φ t))⁻¹ * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹
          = ((Real.sqrt (ellipseMetric a b (φ t))) ^ 2)⁻¹ *
              (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ := by rw [hsqμ]
        _ = (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 := by
              rw [inv_pow]; ring
    have hcp : c ^ 2 - p t ^ 2 = n t ^ 2 := by linarith [hconst t]
    dsimp only [reducedHugRHS]
    simp only [Function.comp_apply, smul_smul]
    rw [hcp]
    have hcoeff_t :
        ((1 / 2) * Real.sqrt (a * b) * (a - b) *
            (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t) * n t ^ 2) +
          n t * ((Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ * p t) *
            (Real.sqrt (a * b) * (ellipseMetric a b (φ t))⁻¹)) =
        n t * (((1 / 2) * Real.sqrt (a * b) * (a - b) *
            (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t)) * n t +
          a * b * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * p t) := by
      calc _ = n t * (((1 / 2) * Real.sqrt (a * b) * (a - b) *
              (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t)) * n t +
            (Real.sqrt (a * b)) ^ 2 * ((ellipseMetric a b (φ t))⁻¹ *
              (Real.sqrt (ellipseMetric a b (φ t)))⁻¹) * p t) := by ring
        _ = _ := by
            rw [Real.sq_sqrt (mul_pos ha hb).le, hinv_prod]
    have hcoeff_n :
        p t * ((Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ * p t) *
            -(Real.sqrt (a * b) * (ellipseMetric a b (φ t))⁻¹)) +
          (-(1 / 2) * Real.sqrt (a * b) * (a - b) *
            (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t) * p t * n t) =
        -(p t * (((1 / 2) * Real.sqrt (a * b) * (a - b) *
            (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t)) * n t +
          a * b * (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * p t)) := by
      calc _ = -(p t * (((1 / 2) * Real.sqrt (a * b) * (a - b) *
              (Real.sqrt (ellipseMetric a b (φ t)))⁻¹ ^ 3 * Real.sin (2 * φ t)) * n t +
            (Real.sqrt (a * b)) ^ 2 * ((ellipseMetric a b (φ t))⁻¹ *
              (Real.sqrt (ellipseMetric a b (φ t)))⁻¹) * p t)) := by ring
        _ = _ := by
            rw [Real.sq_sqrt (mul_pos ha hb).le, hinv_prod]
    have hsub_n : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (c : ℝ), u - c • w = u + (-c) • w := by
      intro u w c
      rw [sub_eq_add_neg, neg_smul]
    rw [hsub_n, ← hcoeff_t, ← hcoeff_n]
    module

end ReducedHugODEAndLift

section PhasePlaneAndRegimes

/-- The boundary lines `p = ±c` (`|p| = c`) are invariant under the reduced 2D system
(`§3.4`, line 531). -/
theorem reducedHugRHS_snd_eq_zero_of_abs_eq {a b c φ p : ℝ} (hp : |p| = c) :
    (reducedHugRHS a b c (φ, p)).2 = 0 := by
  have hsq : c ^ 2 - p ^ 2 = 0 := by
    rw [← hp, sq_abs, sub_self]
  simp [reducedHugRHS_def, hsq]

/-- Isotropic case `a = b` (`§3.4`, line 540): `p(t)` stays constant at `p(0)` and `φ(t)` varies
linearly with `t` at angular velocity `√a · p(0)` (so `φ(t) = φ(0) + p(0) t` when `a = 1`). -/
theorem isotropic_reducedHugSolution {a c : ℝ} (ha : 0 < a) {φ p : ℝ → ℝ}
    (hsol : IsReducedHugSolution a a c φ p) :
    ∀ t, p t = p 0 ∧ φ t = φ 0 + Real.sqrt a * p 0 * t := by
  have hp_const : ∀ t, p t = p 0 := by
    have hderiv : ∀ s, HasDerivAt p 0 s := by
      intro s
      have h := (hsol s).2
      simpa [reducedHugRHS_def] using h
    intro t
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hφ_deriv : ∀ s, HasDerivAt φ (Real.sqrt a * p 0) s := by
    intro s
    have h := (hsol s).1
    have hμ : ellipseMetric a a (φ s) = a := by
      calc a * Real.cos (φ s) ^ 2 + a * Real.sin (φ s) ^ 2
          = a * (Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2) := by ring
        _ = a := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hscale : Real.sqrt (a * a) * (Real.sqrt a)⁻¹ = Real.sqrt a := by
      calc Real.sqrt (a * a) * (Real.sqrt a)⁻¹
          = a * (Real.sqrt a)⁻¹ := by rw [Real.sqrt_mul_self ha.le]
        _ = (Real.sqrt a * Real.sqrt a) * (Real.sqrt a)⁻¹ := by rw [Real.mul_self_sqrt ha.le]
        _ = Real.sqrt a := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', mul_one]
    refine h.congr_deriv ?_
    dsimp only [reducedHugRHS]
    rw [hμ, hscale, hp_const s]
  intro t
  refine ⟨hp_const t, ?_⟩
  have hlin : ∀ s, HasDerivAt (fun r ↦ φ r - Real.sqrt a * p 0 * r) 0 s := by
    intro s
    refine ((hφ_deriv s).sub ((hasDerivAt_id s).const_mul (Real.sqrt a * p 0))).congr_deriv ?_
    ring
  have hdiff := is_const_of_deriv_eq_zero (fun s ↦ (hlin s).differentiableAt)
    (fun s ↦ (hlin s).deriv) t 0
  simp only [mul_zero, sub_zero] at hdiff
  linarith

/-- Conserved energy integral `E(φ, p) = (c² - p²) / μ(φ)` of the reduced 2D Hug system
`\eqref{eq:edophi}`–`\eqref{eq:edop}`. -/
def reducedEnergy (a b c φ p : ℝ) : ℝ :=
  (c ^ 2 - p ^ 2) / ellipseMetric a b φ

theorem reducedEnergy_def (a b c φ p : ℝ) :
    reducedEnergy a b c φ p = (c ^ 2 - p ^ 2) / ellipseMetric a b φ := rfl

/-- Along any solution `(φ, p)` of `\eqref{eq:edophi}`–`\eqref{eq:edop}` (`a, b > 0`), the time
derivative of `reducedEnergy a b c (φ t) (p t)` vanishes identically. -/
theorem hasDerivAt_reducedEnergy_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {φ p : ℝ → ℝ} (hsol : IsReducedHugSolution a b c φ p) (t : ℝ) :
    HasDerivAt (fun s ↦ reducedEnergy a b c (φ s) (p s)) 0 t := by
  obtain ⟨hφ, hp⟩ := hsol t
  have hμ : 0 < ellipseMetric a b (φ t) := ellipseMetric_pos ha hb (φ t)
  have hμ_ne : Real.sqrt (ellipseMetric a b (φ t)) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsqμ : Real.sqrt (ellipseMetric a b (φ t)) ^ 2 = ellipseMetric a b (φ t) :=
    Real.sq_sqrt hμ.le
  have hμ_deriv : HasDerivAt (fun s ↦ ellipseMetric a b (φ s))
      ((b - a) * Real.sin (2 * φ t) * (reducedHugRHS a b c (φ t, p t)).1) t :=
    (hasDerivAt_ellipseMetric a b (φ t)).comp t hφ
  have hnum_deriv : HasDerivAt (fun s ↦ c ^ 2 - p s ^ 2)
      (0 - (2 : ℕ) * p t ^ (2 - 1) * (reducedHugRHS a b c (φ t, p t)).2) t :=
    (hasDerivAt_const t (c ^ 2)).sub (hp.pow 2)
  refine (hnum_deriv.div hμ_deriv hμ.ne').congr_deriv ?_
  dsimp only [reducedHugRHS]
  field_simp [hμ_ne]
  rw [hsqμ]
  ring

/-- Conservation of `reducedEnergy` along solutions of the reduced 2D Hug system. -/
theorem reducedEnergy_eq_initial {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {φ p : ℝ → ℝ} (hsol : IsReducedHugSolution a b c φ p) (t : ℝ) :
    reducedEnergy a b c (φ t) (p t) = reducedEnergy a b c (φ 0) (p 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_reducedEnergy_zero ha hb hsol s).differentiableAt)
    (fun s ↦ (hasDerivAt_reducedEnergy_zero ha hb hsol s).deriv) t 0

theorem reducedEnergy_saddle (a b c : ℝ) :
    reducedEnergy a b c (Real.pi / 2) 0 = c ^ 2 / b := by
  simp [reducedEnergy_def, ellipseMetric_def]

theorem reducedEnergy_center (a b c : ℝ) :
    reducedEnergy a b c 0 0 = c ^ 2 / a := by
  simp [reducedEnergy_def, ellipseMetric_def]

/-- Equilibria of the reduced 2D system for `a, b > 0`, `a ≠ b`, `c > 0` (`§3.4`, line 541):
`reducedHugRHS a b c (φ, p) = (0, 0) ↔ p = 0 ∧ ∃ j : ℤ, φ = j * π / 2`. -/
theorem reducedHugRHS_eq_zero_iff {a b c φ p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hc : 0 < c) :
    reducedHugRHS a b c (φ, p) = (0, 0) ↔ p = 0 ∧ ∃ j : ℤ, φ = (j : ℝ) * Real.pi / 2 := by
  have hμ_ne : Real.sqrt (ellipseMetric a b φ) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipseMetric_pos ha hb φ)).ne'
  have hab_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [reducedHugRHS_def, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : p = 0 := by
      rcases mul_eq_zero.mp h1 with hzero | hp
      · exfalso
        exact mul_ne_zero hab_ne (inv_ne_zero hμ_ne) hzero
      · exact hp
    subst hp
    norm_num at h2
    simp only [hab_ne, hsub_ne, false_or, or_false] at h2
    rcases h2 with (hμ0 | hsin) | hc0
    · exact absurd hμ0 hμ_ne
    · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin
      exact ⟨rfl, j, by linarith⟩
    · exact absurd hc0 hc.ne'
  · rintro ⟨rfl, j, rfl⟩
    refine ⟨by simp, ?_⟩
    have hsin : Real.sin (2 * ((j : ℝ) * Real.pi / 2)) = 0 := by
      have harg : 2 * ((j : ℝ) * Real.pi / 2) = (j : ℝ) * Real.pi := by ring
      rw [harg]
      exact Real.sin_int_mul_pi j
    simp [hsin]

/-- Jacobian determinant `det DF(φ, 0) = a b (b - a) μ(φ)⁻² c² cos(2φ)` of `reducedHugRHS a b c`
at an equilibrium `(φ, 0)`. -/
def reducedHugJacobianDet (a b c φ : ℝ) : ℝ :=
  a * b * (b - a) * (ellipseMetric a b φ)⁻¹ ^ 2 * c ^ 2 * Real.cos (2 * φ)

/-- Fréchet derivative of `reducedHugRHS a b c` at an equilibrium `(j * π / 2, 0)` (`a, b > 0`),
whose Jacobian determinant equals `reducedHugJacobianDet a b c (j * π / 2)`. -/
theorem hasFDerivAt_reducedHugRHS_at_equilibrium {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℤ) :
    let φ₀ : ℝ := (j : ℝ) * Real.pi / 2
    let α : ℝ := Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b φ₀))⁻¹
    let β : ℝ := Real.sqrt (a * b) * (a - b) *
      (Real.sqrt (ellipseMetric a b φ₀))⁻¹ ^ 3 * Real.cos (2 * φ₀) * c ^ 2
    HasFDerivAt (reducedHugRHS a b c)
      ((α • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (β • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (φ₀, 0) ∧
    -(α * β) = reducedHugJacobianDet a b c φ₀ := by
  intro φ₀ α β
  have hμ : 0 < ellipseMetric a b φ₀ := ellipseMetric_pos ha hb φ₀
  have hμ_ne : Real.sqrt (ellipseMetric a b φ₀) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsin₀ : Real.sin (2 * φ₀) = 0 := by
    have harg : 2 * φ₀ = (j : ℝ) * Real.pi := by dsimp only [φ₀]; ring
    rw [harg]
    exact Real.sin_int_mul_pi j
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ (reducedHugRHS a b c z).1)
      (α • ContinuousLinearMap.snd ℝ ℝ ℝ) (φ₀, 0) := by
    have h1_scalar : HasDerivAt
        (fun θ ↦ Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b θ))⁻¹)
        (Real.sqrt (a * b) *
          ((1 / 2) * (a - b) * (Real.sqrt (ellipseMetric a b φ₀))⁻¹ ^ 3 * Real.sin (2 * φ₀))) φ₀ :=
      (hasDerivAt_inv_sqrt_ellipseMetric ha hb φ₀).const_mul (Real.sqrt (a * b))
    have h1 := h1_scalar.comp_hasFDerivAt (φ₀, 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ₀, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rcases z with ⟨u, v⟩
    simp [α, hsin₀]
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ (reducedHugRHS a b c z).2)
      (β • ContinuousLinearMap.fst ℝ ℝ ℝ) (φ₀, 0) := by
    let g : ℝ → ℝ := fun θ ↦
      (1 / 2) * Real.sqrt (a * b) * (a - b) *
        (Real.sqrt (ellipseMetric a b θ))⁻¹ ^ 3 * Real.sin (2 * θ)
    have hpow3 : HasDerivAt (fun θ ↦ (Real.sqrt (ellipseMetric a b θ))⁻¹ ^ 3)
        (3 * (Real.sqrt (ellipseMetric a b φ₀))⁻¹ ^ 2 *
          ((1 / 2) * (a - b) * (Real.sqrt (ellipseMetric a b φ₀))⁻¹ ^ 3 * Real.sin (2 * φ₀))) φ₀ :=
      (hasDerivAt_inv_sqrt_ellipseMetric ha hb φ₀).pow 3
    have h2x : HasDerivAt (fun θ : ℝ ↦ 2 * θ) 2 φ₀ := by
      simpa using (hasDerivAt_id φ₀).const_mul 2
    have hsin2 : HasDerivAt (fun θ ↦ Real.sin (2 * θ)) (Real.cos (2 * φ₀) * 2) φ₀ :=
      (Real.hasDerivAt_sin (2 * φ₀)).comp φ₀ h2x
    have hg : HasDerivAt g
        ((1 / 2) * Real.sqrt (a * b) * (a - b) *
          ((Real.sqrt (ellipseMetric a b φ₀))⁻¹ ^ 3 * (Real.cos (2 * φ₀) * 2))) φ₀ := by
      have hprod := (hpow3.mul hsin2).const_mul ((1 / 2) * Real.sqrt (a * b) * (a - b))
      have hfun : (fun y ↦ (1 / 2) * Real.sqrt (a * b) * (a - b) *
          (((fun θ ↦ (Real.sqrt (ellipseMetric a b θ))⁻¹ ^ 3) *
            fun θ ↦ Real.sin (2 * θ)) y)) = g := by
        ext θ; dsimp only [g, Pi.mul_apply]; ring
      rw [hfun] at hprod
      refine hprod.congr_deriv ?_
      simp [hsin₀]
    have hg_fderiv :=
      hg.comp_hasFDerivAt (φ₀, 0)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    have hp2 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (φ₀, 0)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt))
    have hcp := (hasFDerivAt_const (c ^ 2) (φ₀, 0)).sub hp2
    refine (hg_fderiv.mul hcp).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rcases z with ⟨u, v⟩
    simp [β, g]
    ring
  refine ⟨hfst.prodMk hsnd, ?_⟩
  dsimp only [α, β, reducedHugJacobianDet]
  have hsqμ : Real.sqrt (ellipseMetric a b φ₀) ^ 2 = ellipseMetric a b φ₀ := Real.sq_sqrt hμ.le
  have hsq4 : Real.sqrt (ellipseMetric a b φ₀) ^ 4 = ellipseMetric a b φ₀ ^ 2 := by
    calc Real.sqrt (ellipseMetric a b φ₀) ^ 4
        = (Real.sqrt (ellipseMetric a b φ₀) ^ 2) ^ 2 := by ring
      _ = ellipseMetric a b φ₀ ^ 2 := by rw [hsqμ]
  field_simp [hμ_ne]
  rw [hsq4, Real.sq_sqrt (mul_pos ha hb).le]
  ring

/-- For `b > a > 0` and `c > 0`, every equilibrium `(j * π / 2, 0)` with `j` even has strictly
positive Jacobian determinant (linear center) (`§3.4`, line 541). -/
theorem reducedHugJacobianDet_pos_of_even {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    {j : ℤ} (hj : Even j) :
    0 < reducedHugJacobianDet a b c ((j : ℝ) * Real.pi / 2) := by
  dsimp only [reducedHugJacobianDet]
  have harg : 2 * ((j : ℝ) * Real.pi / 2) = (j : ℝ) * Real.pi := by ring
  rw [harg]
  have hcos : Real.cos ((j : ℝ) * Real.pi) = 1 := by
    rw [Real.cos_int_mul_pi]
    obtain ⟨k, rfl⟩ := hj
    rw [← two_mul, zpow_mul]
    norm_num
  rw [hcos, mul_one]
  have hb : 0 < b := ha.trans hab
  have hμ : 0 < ellipseMetric a b ((j : ℝ) * Real.pi / 2) := ellipseMetric_pos ha hb _
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

/-- For `b > a > 0` and `c > 0`, every equilibrium `(j * π / 2, 0)` with `j` odd has strictly
negative Jacobian determinant (linear saddle) (`§3.4`, line 541). -/
theorem reducedHugJacobianDet_neg_of_odd {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    {j : ℤ} (hj : Odd j) :
    reducedHugJacobianDet a b c ((j : ℝ) * Real.pi / 2) < 0 := by
  dsimp only [reducedHugJacobianDet]
  have harg : 2 * ((j : ℝ) * Real.pi / 2) = (j : ℝ) * Real.pi := by ring
  rw [harg]
  have hcos : Real.cos ((j : ℝ) * Real.pi) = -1 := by
    rw [Real.cos_int_mul_pi]
    obtain ⟨k, rfl⟩ := hj
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
    norm_num
  rw [hcos, mul_neg_one]
  have hb : 0 < b := ha.trans hab
  have hμ : 0 < ellipseMetric a b ((j : ℝ) * Real.pi / 2) := ellipseMetric_pos ha hb _
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < a * b * (b - a) * (ellipseMetric a b ((j : ℝ) * Real.pi / 2))⁻¹ ^ 2 * c ^ 2 := by
    positivity
  linarith

/-- On the separatrix branch `p = c √(1 - μ(φ)/b)` (`b > a > 0`), `reducedEnergy` equals the
saddle energy `c² / b`. -/
theorem reducedEnergy_separatrix {a b c : ℝ} (ha : 0 < a) (hab : a < b) (φ : ℝ) :
    reducedEnergy a b c φ (c * Real.sqrt (1 - ellipseMetric a b φ / b)) = c ^ 2 / b := by
  have hb : 0 < b := ha.trans hab
  have hμ_pos : 0 < ellipseMetric a b φ := ellipseMetric_pos ha hb φ
  have hμ_le : ellipseMetric a b φ ≤ b := by
    simpa [max_eq_right hab.le] using ellipseMetric_le_max a b φ
  have hnonneg : 0 ≤ 1 - ellipseMetric a b φ / b := by
    rw [sub_nonneg, div_le_one hb]
    exact hμ_le
  dsimp only [reducedEnergy]
  rw [mul_pow, Real.sq_sqrt hnonneg]
  field_simp [hb.ne', hμ_pos.ne']
  ring

/-- **Heteroclinic connection (`§3.4`, lines 542–546)**: for `b > a > 0` and `c > 0`, there exists
a smooth solution `(φ(t), p(t))` of `\eqref{eq:edophi}`–`\eqref{eq:edop}` with `p(t) > 0` joining
the saddle `(-π/2, 0)` as `t → -∞` to the adjacent saddle `(π/2, 0)` as `t → +∞`. -/
theorem exists_heteroclinic_reducedHugSolution {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    ∃ φ p : ℝ → ℝ,
      IsReducedHugSolution a b c φ p ∧
      (∀ t, 0 < p t) ∧
      Tendsto φ atBot (𝓝 (-Real.pi / 2)) ∧
      Tendsto φ atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto p atBot (𝓝 0) ∧
      Tendsto p atTop (𝓝 0) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  let sI : Set ℝ := Set.Ioo (-Real.pi / 2) (Real.pi / 2)
  have hcos_sI : ∀ θ ∈ sI, 0 < Real.cos θ := by
    intro θ hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have huIcc_sI : ∀ {x y : ℝ}, x ∈ sI → y ∈ sI → Set.uIcc x y ⊆ sI := by
    intro x y hx hy θ hθ
    rw [Set.mem_uIcc] at hθ
    rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  let g : ℝ → ℝ := fun θ ↦
    Real.sqrt (ellipseMetric a b θ) / (c * Real.sqrt (a * (b - a)) * Real.cos θ)
  let F : ℝ → ℝ := fun u ↦ ∫ θ in (0 : ℝ)..u, g θ
  have hg_cont : ContinuousOn g sI := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := hcos_sI θ hθ
    have hdenom_ne : c * Real.sqrt (a * (b - a)) * Real.cos θ ≠ 0 := by positivity
    exact ((Real.continuous_sqrt.comp
      ((Real.continuous_cos.pow 2).const_mul a |>.add
        ((Real.continuous_sin.pow 2).const_mul b))).continuousAt.div
      ((continuous_const.mul Real.continuous_cos).continuousAt) hdenom_ne).continuousWithinAt
  have hg_pos : ∀ θ ∈ sI, 0 < g θ := by
    intro θ hθ
    have hμ : 0 < ellipseMetric a b θ := ellipseMetric_pos ha hb θ
    have hcos : 0 < Real.cos θ := hcos_sI θ hθ
    dsimp only [g]
    positivity
  have hF_deriv : ∀ u ∈ sI, HasDerivAt F (g u) u := by
    intro u hu
    have h0 : (0 : ℝ) ∈ sI := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hint : IntervalIntegrable g volume 0 u :=
      (hg_cont.mono (huIcc_sI h0 hu)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hF_cont : ContinuousOn F sI := HasDerivAt.continuousOn hF_deriv
  have hF_strict : StrictMonoOn F sI := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g) (convex_Ioo _ _) hF_cont ?_ ?_
    · rw [interior_Ioo]
      intro u hu
      exact (hF_deriv u hu).hasDerivWithinAt
    · rw [interior_Ioo]
      exact hg_pos
  have hF_neg : ∀ u ∈ sI, F (-u) = -F u := by
    intro u hu
    dsimp only [F]
    have h0neg : (0 : ℝ) = -(0 : ℝ) := by ring
    rw [← intervalIntegral.integral_symm, h0neg, ← intervalIntegral.integral_comp_neg]
    congr 1
    ext θ
    simp [g, ellipseMetric_neg]
  have hsin_le_self : ∀ {y : ℝ}, 0 ≤ y → Real.sin y ≤ y := by
    intro y hy
    have hmono : MonotoneOn (fun t : ℝ ↦ t - Real.sin t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (fun t _ ↦ ((hasDerivAt_id t).sub
          (Real.hasDerivAt_sin t)).differentiableAt.differentiableWithinAt)
        fun t _ ↦ ?_
      have hd : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [Real.cos_le_one t]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simp only [Real.sin_zero, sub_zero] at h0
    linarith
  have hF_unbounded_top : ∀ M : ℝ, ∃ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), M < F u := by
    intro M
    let δ₀ : ℝ := 1 / (2 * c * Real.sqrt (b - a))
    have hδ₀ : 0 < δ₀ := by positivity
    let x : ℕ → ℝ := fun k ↦ Real.pi / 2 - (Real.pi / 4) * (1 / 2 : ℝ) ^ k
    have hx_mem : ∀ k : ℕ, 1 ≤ k → x k ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      intro k hk
      have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 / 2 :=
        calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          _ = 1 / 2 := pow_one _
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      dsimp only [x]
      exact ⟨by nlinarith, by nlinarith⟩
    have hstep : ∀ k : ℕ, 1 ≤ k → δ₀ ≤ ∫ θ in x k..x (k + 1), g θ := by
      intro k hk
      have hxk : x k < x (k + 1) := by
        dsimp only [x]
        have hlt : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k)
        nlinarith [Real.pi_pos]
      have hsub_sI : Set.Icc (x k) (x (k + 1)) ⊆ sI := by
        intro θ hθ
        have h1 := (hx_mem k hk).1
        have h2 := (hx_mem (k + 1) (Nat.le_succ_of_le hk)).2
        exact ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 h2⟩
      have hbound : ∀ θ ∈ Set.Icc (x k) (x (k + 1)),
          (4 / (Real.pi * c * Real.sqrt (b - a))) * (2 : ℝ) ^ k ≤ g θ := by
        intro θ hθ
        have hθ_sI : θ ∈ sI := hsub_sI hθ
        have hcos_pos : 0 < Real.cos θ := hcos_sI θ hθ_sI
        have hcos_le : Real.cos θ ≤ (Real.pi / 4) * (1 / 2 : ℝ) ^ k := by
          have hdiff_nonneg : 0 ≤ Real.pi / 2 - θ := sub_nonneg.mpr hθ_sI.2.le
          have hsin_le : Real.cos θ ≤ Real.pi / 2 - θ := by
            rw [← Real.sin_pi_div_two_sub]
            exact hsin_le_self hdiff_nonneg
          have hle_xk : Real.pi / 2 - θ ≤ (Real.pi / 4) * (1 / 2 : ℝ) ^ k := by
            have : x k ≤ θ := hθ.1
            dsimp only [x] at this
            linarith
          exact hsin_le.trans hle_xk
        have hsqrta : Real.sqrt a ≤ Real.sqrt (ellipseMetric a b θ) := by
          apply Real.sqrt_le_sqrt
          have : min a b = a := min_eq_left hab.le
          conv_lhs => rw [← this]
          exact min_le_ellipseMetric a b θ
        have h1 : Real.sqrt a /
            (c * Real.sqrt (a * (b - a)) * ((Real.pi / 4) * (1 / 2 : ℝ) ^ k)) ≤ g θ := by
          dsimp only [g]
          have hd1 : 0 < c * Real.sqrt (a * (b - a)) * Real.cos θ := by positivity
          have hd2 : c * Real.sqrt (a * (b - a)) * Real.cos θ ≤
              c * Real.sqrt (a * (b - a)) * ((Real.pi / 4) * (1 / 2 : ℝ) ^ k) := by gcongr
          exact div_le_div₀ (Real.sqrt_nonneg _) hsqrta hd1 hd2
        refine le_trans ?_ h1
        rw [Real.sqrt_mul ha.le (b - a)]
        field_simp [(Real.sqrt_pos.mpr ha).ne', hc.ne', (Real.sqrt_pos.mpr hba).ne',
          Real.pi_ne_zero]
        rw [← mul_pow]
        norm_num
      have hint_const : IntervalIntegrable
          (fun _ : ℝ ↦ (4 / (Real.pi * c * Real.sqrt (b - a))) * (2 : ℝ) ^ k) volume
          (x k) (x (k + 1)) :=
        intervalIntegrable_const
      have hint_g : IntervalIntegrable g volume (x k) (x (k + 1)) :=
        (hg_cont.mono (Set.uIcc_of_le hxk.le ▸ hsub_sI)).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hxk.le hint_const hint_g hbound
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      refine le_trans ?_ hmono
      have hlen : x (k + 1) - x k = (Real.pi / 8) * (1 / 2 : ℝ) ^ k := by
        dsimp only [x]
        rw [pow_succ]
        ring
      have hpow_one : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hlen]
      calc δ₀ = (4 / (Real.pi * c * Real.sqrt (b - a))) * (Real.pi / 8) * 1 := by
            dsimp only [δ₀]
            field_simp [hc.ne', (Real.sqrt_pos.mpr hba).ne', Real.pi_ne_zero]
            norm_num
        _ = (4 / (Real.pi * c * Real.sqrt (b - a))) * (Real.pi / 8) *
              ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [hpow_one]
        _ = (4 / (Real.pi * c * Real.sqrt (b - a))) * (2 : ℝ) ^ k *
              ((Real.pi / 8) * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ ((Real.pi / 8) * (1 / 2 : ℝ) ^ k) *
              ((4 / (Real.pi * c * Real.sqrt (b - a))) * (2 : ℝ) ^ k) := by ring_nf; exact le_rfl
    have hsum : ∀ N : ℕ, (N : ℝ) * δ₀ ≤ F (x (N + 1)) := by
      intro N
      induction N with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, Nat.zero_add]
        have hx1 := hx_mem 1 le_rfl
        have hsub0 : Set.Icc (0 : ℝ) (x 1) ⊆ sI := by
          intro θ hθ
          exact ⟨by linarith [Real.pi_pos, hθ.1], lt_of_le_of_lt hθ.2 hx1.2⟩
        exact intervalIntegral.integral_nonneg hx1.1.le
          (fun θ hθ ↦ (hg_pos θ (hsub0 hθ)).le)
      | succ k ih =>
        have hxk1 := hx_mem (k + 1) (Nat.le_add_left 1 k)
        have hxk2 := hx_mem (k + 2) (Nat.le_add_left 1 (k + 1))
        have h0_sI : (0 : ℝ) ∈ sI := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hxk1_sI : x (k + 1) ∈ sI := ⟨by linarith [Real.pi_pos, hxk1.1], hxk1.2⟩
        have hxk2_sI : x (k + 2) ∈ sI := ⟨by linarith [Real.pi_pos, hxk2.1], hxk2.2⟩
        have hsplit : F (x (k + 2)) = F (x (k + 1)) + ∫ θ in x (k + 1)..x (k + 2), g θ := by
          dsimp only [F]
          exact (intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont.mono (huIcc_sI h0_sI hxk1_sI)).intervalIntegrable)
            ((hg_cont.mono (huIcc_sI hxk1_sI hxk2_sI)).intervalIntegrable)).symm
        rw [hsplit, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih (hstep (k + 1) (Nat.le_add_left 1 k))
    obtain ⟨N, hN⟩ := exists_nat_gt (M / δ₀)
    refine ⟨x (N + 1), hx_mem (N + 1) (Nat.le_add_left 1 N), ?_⟩
    have hM : M < (N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀).mp hN
    exact lt_of_lt_of_le hM (hsum N)
  have hF_surj : Set.SurjOn F sI Set.univ := by
    intro t _
    obtain ⟨u₁, hu₁, hgt₁⟩ := hF_unbounded_top (-t)
    obtain ⟨u₂, hu₂, hgt₂⟩ := hF_unbounded_top t
    have hu₁_sI : -u₁ ∈ sI := ⟨by linarith [hu₁.2], by linarith [hu₁.1, Real.pi_pos]⟩
    have hu₂_sI : u₂ ∈ sI := ⟨by linarith [Real.pi_pos, hu₂.1], hu₂.2⟩
    have hle : -u₁ ≤ u₂ := by linarith [hu₁.1, hu₂.1]
    have hcc : Set.Icc (-u₁) u₂ ⊆ sI := by
      intro θ hθ
      exact ⟨lt_of_lt_of_le hu₁_sI.1 hθ.1, lt_of_le_of_lt hθ.2 hu₂_sI.2⟩
    have ht_mem : t ∈ Set.Icc (F (-u₁)) (F u₂) := by
      rw [hF_neg u₁ ⟨by linarith [Real.pi_pos, hu₁.1], hu₁.2⟩]
      exact ⟨by linarith, hgt₂.le⟩
    obtain ⟨θ, hθ_cc, hθ_eq⟩ := intermediate_value_Icc hle (hF_cont.mono hcc) ht_mem
    exact ⟨θ, hcc hθ_cc, hθ_eq⟩
  let φ : ℝ → ℝ := fun t ↦ Classical.choose (hF_surj (Set.mem_univ t))
  have hφ_mem : ∀ t, φ t ∈ sI := fun t ↦ (Classical.choose_spec (hF_surj (Set.mem_univ t))).1
  have hφ_eq : ∀ t, F (φ t) = t := fun t ↦ (Classical.choose_spec (hF_surj (Set.mem_univ t))).2
  have hφ_cont : ∀ t, ContinuousAt φ t := by
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η : ℝ := min (ε / 2) (min (φ t - (-Real.pi / 2)) (Real.pi / 2 - φ t) / 2)
    have hη : 0 < η := by
      have h1 := (hφ_mem t).1
      have h2 := (hφ_mem t).2
      dsimp only [η]
      positivity
    have hlo_mem : φ t - η ∈ sI := by
      have h1 := (hφ_mem t).1
      have h2 := (hφ_mem t).2
      have hη1 : η ≤ (φ t - (-Real.pi / 2)) / 2 :=
        (min_le_right _ _).trans ((div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
      exact ⟨by linarith, by linarith⟩
    have hhi_mem : φ t + η ∈ sI := by
      have h1 := (hφ_mem t).1
      have h2 := (hφ_mem t).2
      have hη2 : η ≤ (Real.pi / 2 - φ t) / 2 :=
        (min_le_right _ _).trans ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two))
      exact ⟨by linarith, by linarith⟩
    have hF_lo : F (φ t - η) < t := by
      conv_rhs => rw [← hφ_eq t]
      exact hF_strict hlo_mem (hφ_mem t) (by linarith [hη])
    have hF_hi : t < F (φ t + η) := by
      conv_lhs => rw [← hφ_eq t]
      exact hF_strict (hφ_mem t) hhi_mem (by linarith [hη])
    refine ⟨min (t - F (φ t - η)) (F (φ t + η) - t), lt_min (by linarith) (by linarith), ?_⟩
    intro s hs
    rw [Real.dist_eq] at hs ⊢
    have hs_lo : F (φ t - η) < s := by
      have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1
      linarith
    have hs_hi : s < F (φ t + η) := by
      have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))).2
      linarith
    have hφs_gt : φ t - η < φ s := by
      by_contra hle
      push Not at hle
      have : s ≤ F (φ t - η) := by
        rw [← hφ_eq s]
        exact hF_strict.monotoneOn (hφ_mem s) hlo_mem hle
      linarith
    have hφs_lt : φ s < φ t + η := by
      by_contra hle
      push Not at hle
      have : F (φ t + η) ≤ s := by
        rw [← hφ_eq s]
        exact hF_strict.monotoneOn hhi_mem (hφ_mem s) hle
      linarith
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hφ_deriv : ∀ t, HasDerivAt φ ((g (φ t))⁻¹) t := by
    intro t
    exact HasDerivAt.of_local_left_inverse (hφ_cont t) (hF_deriv (φ t) (hφ_mem t))
      (hg_pos (φ t) (hφ_mem t)).ne' (Eventually.of_forall hφ_eq)
  have hφ_top : Tendsto φ atTop (𝓝 (Real.pi / 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let u : ℝ := max 0 (Real.pi / 2 - min (ε / 2) (Real.pi / 4))
    have hu_sI : u ∈ sI := by
      dsimp only [u]
      refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_left _ _)
      · exact max_lt (half_pos Real.pi_pos) (by
          have : 0 < min (ε / 2) (Real.pi / 4) := lt_min (half_pos hε) (by positivity)
          linarith)
    refine ⟨F u + 1, fun t ht ↦ ?_⟩
    have hlt_u : u < φ t := by
      by_contra hle
      push Not at hle
      have : t ≤ F u := by
        rw [← hφ_eq t]
        exact hF_strict.monotoneOn (hφ_mem t) hu_sI hle
      linarith
    have hlt_pi : φ t < Real.pi / 2 := (hφ_mem t).2
    have hu_ge : Real.pi / 2 - min (ε / 2) (Real.pi / 4) ≤ u := le_max_right _ _
    have hmin_le : min (ε / 2) (Real.pi / 4) ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hφ_neg_symm : ∀ t, φ (-t) = -φ t := by
    intro t
    have hneg_mem : -φ t ∈ sI := ⟨by linarith [(hφ_mem t).2], by linarith [(hφ_mem t).1]⟩
    exact hF_strict.injOn (hφ_mem (-t)) hneg_mem
      (by rw [hφ_eq (-t), hF_neg (φ t) (hφ_mem t), hφ_eq t])
  have hφ_bot : Tendsto φ atBot (𝓝 (-Real.pi / 2)) := by
    have hcomp : Tendsto (fun t ↦ -φ (-t)) atBot (𝓝 (-Real.pi / 2)) := by
      have heq : -(Real.pi / 2) = -Real.pi / 2 := by ring
      rw [← heq]
      exact (hφ_top.comp tendsto_neg_atBot_atTop).neg
    simpa [hφ_neg_symm] using hcomp
  let p : ℝ → ℝ := fun t ↦ c * Real.sqrt ((b - a) / b) * Real.cos (φ t)
  have hp_pos : ∀ t, 0 < p t := by
    intro t
    have hcos : 0 < Real.cos (φ t) := hcos_sI (φ t) (hφ_mem t)
    dsimp only [p]
    positivity
  have hp_top : Tendsto p atTop (𝓝 0) := by
    have hcos_top : Tendsto (fun t ↦ Real.cos (φ t)) atTop (𝓝 0) := by
      have ht := (Real.continuous_cos.tendsto (Real.pi / 2)).comp hφ_top
      rwa [Real.cos_pi_div_two] at ht
    simpa [p] using hcos_top.const_mul (c * Real.sqrt ((b - a) / b))
  have hp_bot : Tendsto p atBot (𝓝 0) := by
    have hcos_bot : Tendsto (fun t ↦ Real.cos (φ t)) atBot (𝓝 0) := by
      have hcos_neg : Real.cos (-Real.pi / 2) = 0 := by
        rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
      have ht := (Real.continuous_cos.tendsto (-Real.pi / 2)).comp hφ_bot
      rwa [hcos_neg] at ht
    simpa [p] using hcos_bot.const_mul (c * Real.sqrt ((b - a) / b))
  refine ⟨φ, p, ?_, hp_pos, hφ_bot, hφ_top, hp_bot, hp_top⟩
  intro t
  have hμ : 0 < ellipseMetric a b (φ t) := ellipseMetric_pos ha hb (φ t)
  have hμ_ne : Real.sqrt (ellipseMetric a b (φ t)) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hcos_ne : Real.cos (φ t) ≠ 0 := (hcos_sI (φ t) (hφ_mem t)).ne'
  refine ⟨?_, ?_⟩
  · refine (hφ_deriv t).congr_deriv ?_
    dsimp only [g, p, reducedHugRHS]
    rw [Real.sqrt_mul ha.le (b - a), Real.sqrt_div hba.le b, Real.sqrt_mul ha.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne',
      (Real.sqrt_pos.mpr hba).ne', hc.ne', hcos_ne, hμ_ne]
  · have hp_d : HasDerivAt p (c * Real.sqrt ((b - a) / b) *
        (-Real.sin (φ t) * (g (φ t))⁻¹)) t :=
      ((Real.hasDerivAt_cos (φ t)).comp t (hφ_deriv t)).const_mul (c * Real.sqrt ((b - a) / b))
    refine hp_d.congr_deriv ?_
    have hcp : c ^ 2 - p t ^ 2 = c ^ 2 * ellipseMetric a b (φ t) / b := by
      dsimp only [p]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hba.le hb.le)]
      have hsin_sq : Real.sin (φ t) ^ 2 = 1 - Real.cos (φ t) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (φ t)]
      rw [ellipseMetric_def, hsin_sq]
      field_simp [hb.ne']
      ring
    dsimp only [g, reducedHugRHS]
    rw [hcp, Real.sin_two_mul, Real.sqrt_mul ha.le (b - a), Real.sqrt_mul ha.le b,
      Real.sqrt_div hba.le b]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne',
      (Real.sqrt_pos.mpr hba).ne', hc.ne', hcos_ne, hμ_ne]
    rw [Real.sq_sqrt hμ.le, Real.sq_sqrt hba.le, Real.sq_sqrt hb.le]
    ring

/-- **Rotation regime (`§3.4`, lines 547–556)**: for `0 < a < b`, any trajectory with initial
energy `reducedEnergy a b c (φ 0) (p 0) < c² / b` has `p(t) ≠ 0` for all `t`, so `p(t)` never
changes sign and `φ(t)` is strictly monotone on `ℝ` (winding around the ellipse indefinitely). -/
theorem rotation_of_reducedEnergy_lt {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    {φ p : ℝ → ℝ} (hsol : IsReducedHugSolution a b c φ p)
    (hlt : reducedEnergy a b c (φ 0) (p 0) < c ^ 2 / b) :
    (∀ t, p t ≠ 0) ∧ (0 < p 0 → StrictMono φ) ∧ (p 0 < 0 → StrictAnti φ) := by
  have hb : 0 < b := ha.trans hab
  have hp_ne : ∀ t, p t ≠ 0 := by
    intro t hp0
    have hE := reducedEnergy_eq_initial ha hb hsol t
    rw [hp0, reducedEnergy_def] at hE
    norm_num at hE
    have hμ_pos : 0 < ellipseMetric a b (φ t) := ellipseMetric_pos ha hb (φ t)
    have hμ_le : ellipseMetric a b (φ t) ≤ b := by
      simpa [max_eq_right hab.le] using ellipseMetric_le_max a b (φ t)
    have hle : c ^ 2 / b ≤ c ^ 2 / ellipseMetric a b (φ t) :=
      div_le_div_of_nonneg_left (sq_nonneg c) hμ_pos hμ_le
    linarith
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.continuousAt
  refine ⟨hp_ne, ?_, ?_⟩
  · intro hp0
    have hp_pos : ∀ t, 0 < p t := by
      intro t
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt_p | heq_p
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (p t) (p 0) := ⟨hlt_p.le, hp0.le⟩
        rcases le_total t 0 with ht0 | h0t
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hp_cont.continuousOn h0_mem
          exact hp_ne s hs
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hp_cont.continuousOn h0_mem
          exact hp_ne s hs
      · exact hp_ne t heq_p
    intro t₁ t₂ ht
    obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope φ
      (fun r ↦ (reducedHugRHS a b c (φ r, p r)).1) ht
      (fun r _ ↦ (hsol r).1.continuousAt.continuousWithinAt) (fun r _ ↦ (hsol r).1)
    have hpos : 0 < (reducedHugRHS a b c (φ s, p s)).1 := by
      dsimp only [reducedHugRHS]
      have hμ : 0 < ellipseMetric a b (φ s) := ellipseMetric_pos ha hb (φ s)
      have hps : 0 < p s := hp_pos s
      positivity
    rw [hs] at hpos
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hpos)
  · intro hp0
    have hp_neg : ∀ t, p t < 0 := by
      intro t
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hgt_p | heq_p
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (p 0) (p t) := ⟨hp0.le, hgt_p.le⟩
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc h0t hp_cont.continuousOn h0_mem
          exact hp_ne s hs
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hp_cont.continuousOn h0_mem
          exact hp_ne s hs
      · exact hp_ne t heq_p.symm
    intro t₁ t₂ ht
    obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope φ
      (fun r ↦ (reducedHugRHS a b c (φ r, p r)).1) ht
      (fun r _ ↦ (hsol r).1.continuousAt.continuousWithinAt) (fun r _ ↦ (hsol r).1)
    have hneg : (reducedHugRHS a b c (φ s, p s)).1 < 0 := by
      dsimp only [reducedHugRHS]
      have hμ : 0 < ellipseMetric a b (φ s) := ellipseMetric_pos ha hb (φ s)
      have hps : p s < 0 := hp_neg s
      have hfac : 0 < Real.sqrt (a * b) * (Real.sqrt (ellipseMetric a b (φ s)))⁻¹ := by positivity
      nlinarith
    rw [hs] at hneg
    rcases div_neg_iff.mp hneg with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith [sub_pos.mpr ht]

/-- **Libration / folding-back regime (`§3.4`, lines 547–559)**: for `0 < a < b`, any trajectory
with initial energy `reducedEnergy a b c (φ 0) (p 0) > c² / b` has `cos²(φ(t))` bounded strictly
away from `0` for all `t`, so `φ(t)` never crosses any saddle angle `(2k + 1)π/2` and the curve
`x(t)` folds back on itself whenever `p(t) = 0`. -/
theorem libration_of_reducedEnergy_gt {a b c : ℝ} (ha : 0 < a) (hab : a < b)
    {φ p : ℝ → ℝ} (hsol : IsReducedHugSolution a b c φ p)
    (hgt : c ^ 2 / b < reducedEnergy a b c (φ 0) (p 0)) :
    0 < reducedEnergy a b c (φ 0) (p 0) ∧
      0 < (b - c ^ 2 / reducedEnergy a b c (φ 0) (p 0)) / (b - a) ∧
      (∀ t, (b - c ^ 2 / reducedEnergy a b c (φ 0) (p 0)) / (b - a) ≤ Real.cos (φ t) ^ 2) ∧
      (∀ t (k : ℤ), φ t ≠ (2 * (k : ℝ) + 1) * Real.pi / 2) := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  let E₀ : ℝ := reducedEnergy a b c (φ 0) (p 0)
  have hE₀_pos : 0 < E₀ := lt_of_le_of_lt (div_nonneg (sq_nonneg c) hb.le) hgt
  have hbound_pos : 0 < (b - c ^ 2 / E₀) / (b - a) := by
    have hlt_b : c ^ 2 / E₀ < b := (div_lt_comm₀ hb hE₀_pos).mp hgt
    exact div_pos (sub_pos.mpr hlt_b) hba
  have hcos_bound : ∀ t, (b - c ^ 2 / E₀) / (b - a) ≤ Real.cos (φ t) ^ 2 := by
    intro t
    have hμ_pos : 0 < ellipseMetric a b (φ t) := ellipseMetric_pos ha hb (φ t)
    have hE := reducedEnergy_eq_initial ha hb hsol t
    change (c ^ 2 - p t ^ 2) / ellipseMetric a b (φ t) = E₀ at hE
    have hE_le : E₀ ≤ c ^ 2 / ellipseMetric a b (φ t) := by
      rw [← hE]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (p t)]) hμ_pos.le
    have hμ_le : ellipseMetric a b (φ t) ≤ c ^ 2 / E₀ :=
      (le_div_iff₀ hE₀_pos).mpr
        (by linarith [mul_comm E₀ (ellipseMetric a b (φ t)), (le_div_iff₀ hμ_pos).mp hE_le])
    have hμ_eq : ellipseMetric a b (φ t) = b - (b - a) * Real.cos (φ t) ^ 2 := by
      have hsin : Real.sin (φ t) ^ 2 = 1 - Real.cos (φ t) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (φ t)]
      rw [ellipseMetric_def, hsin]
      ring
    rw [hμ_eq] at hμ_le
    exact (div_le_iff₀ hba).mpr (by linarith)
  refine ⟨hE₀_pos, hbound_pos, hcos_bound, ?_⟩
  intro t k hk
  have hcos_zero : Real.cos (φ t) = 0 := by
    rw [hk, show (2 * (k : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  have hle := hcos_bound t
  rw [hcos_zero] at hle
  norm_num at hle
  linarith

end PhasePlaneAndRegimes

end Papers.arxiv_2502_10199
