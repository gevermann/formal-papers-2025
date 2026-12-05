module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compressible Inviscid MHD, Jump Conditions, and Rectilinear Current-Vortex Sheets

This module formalizes the physical and log-density compressible inviscid MHD systems,
Rankine–Hugoniot and Kelvin–Helmholtz tangential-discontinuity boundary conditions, stationary
rectilinear current-vortex sheet configurations with transverse magnetic field, and admissible
smooth cutoff functions from Section 1 and Section 2.1 of Binqiang Xie, Yueyang Feng, and Ying
Zhang, *"The stability of current vortex sheets with transverse magnetic field"*,
`arXiv:2504.18303v1`, under standard Lean axioms.

## Main declarations

- **Domains, interface geometry, and jumps**:
  `upperHalfSpace`, `lowerHalfSpace`, `flatInterface`, `tangentialProj`, `movingUpperDomain`,
  `movingLowerDomain`, `movingInterface`, `frontNormal`, `frontTangent1`, `frontTangent2`,
  `inner_frontNormal_frontTangent1`, `inner_frontNormal_frontTangent2`, `interfaceJump`.
- **Polytropic thermodynamics and compressible inviscid MHD**:
  `polytropicPressure`, `soundSpeed`, `logSoundSpeedSq`, `soundSpeed_sq_eq_logSoundSpeedSq`,
  `logSoundSpeedSq_pos`, `directionalDeriv`, `partialDeriv`, `partialDeriv3`, `spatialGrad`,
  `spatialDiv`, `spatialCurl`, `crossProd`, `tensorFluxDiv`, `totalPressure`, `massFlux`,
  `IsClassicalMHDSolutionOn`, `IsLogDensityMHDSolutionOn`,
  `isClassicalMHDSolutionOn_iff_logDensity`, `SatisfiesRankineHugoniot`,
  `SatisfiesKHBoundary`, `SatisfiesLogKHBoundary`,
  `satisfiesKHBoundary_of_rankineHugoniot_zero_massFlux`.
- **Rectilinear current-vortex sheet configurations and physical remarks**:
  `RectilinearConfig`, `RectilinearConfig.alfvenSpeedSq`, `RectilinearConfig.alfvenSpeed`,
  `RectilinearConfig.magnetoAcousticSpeedSq`, `RectilinearConfig.magnetoAcousticSpeed`,
  `RectilinearConfig.machNumberB`, `RectilinearConfig.eulerMachNumber`,
  `RectilinearConfig.ofPolytropic`, `RectilinearConfig.isClassicalMHDSolutionOn_upper`,
  `RectilinearConfig.isClassicalMHDSolutionOn_lower`, `RectilinearConfig.satisfiesKHBoundary`,
  `RectilinearConfig.c_lt_magnetoAcousticSpeed`,
  `exists_rectilinearConfig_eulerSupersonic_mhdSubsonic`,
  `RectilinearConfig.tendsto_magnetoAcousticSpeed_zero`,
  `RectilinearConfig.tendsto_machNumberB_zero`,
  `RectilinearConfig.inner_upperVelVec_upperMagVec`,
  `RectilinearConfig.inner_lowerVelVec_lowerMagVec`.
- **Admissible smooth cutoff**:
  `IsAdmissibleCutoff`, `exists_isAdmissibleCutoff`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Equations `(1.1)`–`(1.3)` and `(A1.1)`: `polytropicPressure`, `soundSpeed`, `logSoundSpeedSq`,
  `IsClassicalMHDSolutionOn`, `IsLogDensityMHDSolutionOn`,
  `isClassicalMHDSolutionOn_iff_logDensity`.
- Equations `(1.4)`–`(1.8)` and `(1.11)`: `movingUpperDomain`, `movingLowerDomain`,
  `movingInterface`, `frontNormal`, `frontTangent1`, `frontTangent2`, `interfaceJump`, `massFlux`,
  `totalPressure`, `SatisfiesRankineHugoniot`, `SatisfiesKHBoundary`, `SatisfiesLogKHBoundary`,
  `satisfiesKHBoundary_of_rankineHugoniot_zero_massFlux`, `satisfiesKHBoundary_iff_logKHBoundary`.
- Subsection 1.1 (`(1.12)`–`(1.16)`), Subsection 2.1 (`(2.1)`–`(2.4)`), Remark 2.1, and
  Remarks 2.2–2.4: `RectilinearConfig` and its speed, Mach-number, orthogonality, and
  vanishing-field limit API.
- Subsection 1.2 (`(1.17)`–`(1.19)`): `upperHalfSpace`, `lowerHalfSpace`, `flatInterface`,
  `IsAdmissibleCutoff`, `exists_isAdmissibleCutoff`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2504_18303

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Domains, Interface Geometry, and Jump Notation -/

/-- Two-component Euclidean tangential vector $(x_1, x_2) \in \mathbb{R}^2$. -/
def vec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]

lemma vec2_def (x₀ x₁ : ℝ) : vec2 x₀ x₁ = WithLp.toLp 2 ![x₀, x₁] := rfl
@[simp, grind =] lemma vec2_zero (x₀ x₁ : ℝ) : vec2 x₀ x₁ 0 = x₀ := rfl
@[simp, grind =] lemma vec2_one (x₀ x₁ : ℝ) : vec2 x₀ x₁ 1 = x₁ := rfl

/-- Three-component Euclidean spatial vector $(x_1, x_2, x_3) \in \mathbb{R}^3$. -/
def vec3 (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x₀, x₁, x₂]

lemma vec3_def (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ = WithLp.toLp 2 ![x₀, x₁, x₂] := rfl
@[simp, grind =] lemma vec3_zero (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 0 = x₀ := rfl
@[simp, grind =] lemma vec3_one (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 1 = x₁ := rfl
@[simp, grind =] lemma vec3_two (x₀ x₁ x₂ : ℝ) : vec3 x₀ x₁ x₂ 2 = x₂ := rfl

private lemma vec3_eq_sum (x : EuclideanSpace ℝ (Fin 3)) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp

@[simp] lemma vec3_coords (x : EuclideanSpace ℝ (Fin 3)) : vec3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

@[simp] lemma vec2_coords (x' : EuclideanSpace ℝ (Fin 2)) : vec2 (x' 0) (x' 1) = x' := by
  ext i; fin_cases i <;> rfl

private lemma inner_eq_coord_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma norm_sq_eq_coord_sum (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord_sum]; ring

/-- Fixed upper half-space $\Omega^+ = \{x \in \mathbb{R}^3 : x_3 > 0\}$. -/
def upperHalfSpace : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 2}

lemma upperHalfSpace_def : upperHalfSpace = {x | 0 < x 2} := rfl
@[simp, grind =] lemma mem_upperHalfSpace {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperHalfSpace ↔ 0 < x 2 := Iff.rfl

/-- Fixed lower half-space $\Omega^- = \{x \in \mathbb{R}^3 : x_3 < 0\}$. -/
def lowerHalfSpace : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 < 0}

lemma lowerHalfSpace_def : lowerHalfSpace = {x | x 2 < 0} := rfl
@[simp, grind =] lemma mem_lowerHalfSpace {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lowerHalfSpace ↔ x 2 < 0 := Iff.rfl

/-- Fixed flat interface $\Gamma = \{x \in \mathbb{R}^3 : x_3 = 0\}$. -/
def flatInterface : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0}

lemma flatInterface_def : flatInterface = {x | x 2 = 0} := rfl
@[simp, grind =] lemma mem_flatInterface {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ flatInterface ↔ x 2 = 0 := Iff.rfl

/-- Openness of the fixed upper half-space $\Omega^+$. -/
theorem isOpen_upperHalfSpace : IsOpen upperHalfSpace :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)

/-- Openness of the fixed lower half-space $\Omega^-$. -/
theorem isOpen_lowerHalfSpace : IsOpen lowerHalfSpace :=
  isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const

/-- Orthogonal projection $x \mapsto (x_1, x_2)$ onto tangential coordinates. -/
def tangentialProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := vec2 (x 0) (x 1)

lemma tangentialProj_def (x : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj x = vec2 (x 0) (x 1) := rfl
@[simp, grind =] lemma tangentialProj_zero (x : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj x 0 = x 0 := rfl
@[simp, grind =] lemma tangentialProj_one (x : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj x 1 = x 1 := rfl
@[simp, grind =] lemma tangentialProj_vec3 (x₀ x₁ x₂ : ℝ) :
    tangentialProj (vec3 x₀ x₁ x₂) = vec2 x₀ x₁ := rfl

/-- Smoothness of the tangential coordinate projection. -/
theorem contDiff_tangentialProj {n : WithTop ℕ∞} : ContDiff ℝ n tangentialProj :=
  contDiff_piLp' 2 fun i ↦ by fin_cases i <;> exact contDiff_piLp_apply 2

/-- Moving upper fluid domain $\Omega^+(t) = \{x \in \mathbb{R}^3 : x_3 > f(t, x_1, x_2)\}$. -/
def movingUpperDomain (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | f t (tangentialProj x) < x 2}

lemma movingUpperDomain_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    movingUpperDomain f t = {x | f t (tangentialProj x) < x 2} := rfl
@[simp, grind =] lemma mem_movingUpperDomain {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ movingUpperDomain f t ↔ f t (tangentialProj x) < x 2 := Iff.rfl

/-- Moving lower fluid domain $\Omega^-(t) = \{x \in \mathbb{R}^3 : x_3 < f(t, x_1, x_2)\}$. -/
def movingLowerDomain (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 < f t (tangentialProj x)}

lemma movingLowerDomain_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    movingLowerDomain f t = {x | x 2 < f t (tangentialProj x)} := rfl
@[simp, grind =] lemma mem_movingLowerDomain {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ movingLowerDomain f t ↔ x 2 < f t (tangentialProj x) := Iff.rfl

/-- Moving free-surface discontinuity interface
$\Gamma(t) = \{x \in \mathbb{R}^3 : x_3 = f(t, x_1, x_2)\}$. -/
def movingInterface (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = f t (tangentialProj x)}

lemma movingInterface_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    movingInterface f t = {x | x 2 = f t (tangentialProj x)} := rfl
@[simp, grind =] lemma mem_movingInterface {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ movingInterface f t ↔ x 2 = f t (tangentialProj x) := Iff.rfl

@[simp] lemma movingUpperDomain_zero (t : ℝ) : movingUpperDomain 0 t = upperHalfSpace := rfl
@[simp] lemma movingLowerDomain_zero (t : ℝ) : movingLowerDomain 0 t = lowerHalfSpace := rfl
@[simp] lemma movingInterface_zero (t : ℝ) : movingInterface 0 t = flatInterface := rfl

/-- Tangential coordinate partial derivative $\partial_{x_i} g(x')$ on $\mathbb{R}^2$. -/
def tangentialPartial (i : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s : ℝ ↦ g (x' + s • EuclideanSpace.single i 1)) 0

lemma tangentialPartial_def (i : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    tangentialPartial i g x' = deriv (fun s : ℝ ↦ g (x' + s • EuclideanSpace.single i 1)) 0 := rfl

/-- Agreement of `tangentialPartial` with the Fréchet derivative along the $i$-th basis vector. -/
theorem tangentialPartial_eq_fderiv {i : Fin 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x' : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g x') :
    tangentialPartial i g x' = fderiv ℝ g x' (EuclideanSpace.single i 1) := by
  have hline : HasDerivAt (fun s : ℝ ↦ x' + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x'
  have hg' : HasFDerivAt g (fderiv ℝ g x') (x' + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt 0 hline).deriv

/-- Upward non-unit normal vector $n = (-\partial_1 f, -\partial_2 f, 1)$ to $\Gamma(t)$. -/
def frontNormal (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-tangentialPartial 0 (f t) x') (-tangentialPartial 1 (f t) x') 1

lemma frontNormal_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    frontNormal f t x' =
      vec3 (-tangentialPartial 0 (f t) x') (-tangentialPartial 1 (f t) x') 1 := rfl
@[simp, grind =] lemma frontNormal_zero_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontNormal f t x' 0 = -tangentialPartial 0 (f t) x' := rfl
@[simp, grind =] lemma frontNormal_one_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontNormal f t x' 1 = -tangentialPartial 1 (f t) x' := rfl
@[simp, grind =] lemma frontNormal_two_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontNormal f t x' 2 = 1 := rfl

/-- First coordinate tangent vector $\tau_1 = (1, 0, \partial_1 f)$ to $\Gamma(t)$. -/
def frontTangent1 (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 1 0 (tangentialPartial 0 (f t) x')

lemma frontTangent1_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    frontTangent1 f t x' = vec3 1 0 (tangentialPartial 0 (f t) x') := rfl
@[simp, grind =] lemma frontTangent1_zero_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent1 f t x' 0 = 1 := rfl
@[simp, grind =] lemma frontTangent1_one_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent1 f t x' 1 = 0 := rfl
@[simp, grind =] lemma frontTangent1_two_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent1 f t x' 2 = tangentialPartial 0 (f t) x' := rfl

/-- Second coordinate tangent vector $\tau_2 = (0, 1, \partial_2 f)$ to $\Gamma(t)$. -/
def frontTangent2 (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 1 (tangentialPartial 1 (f t) x')

lemma frontTangent2_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    frontTangent2 f t x' = vec3 0 1 (tangentialPartial 1 (f t) x') := rfl
@[simp, grind =] lemma frontTangent2_zero_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent2 f t x' 0 = 0 := rfl
@[simp, grind =] lemma frontTangent2_one_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent2 f t x' 1 = 1 := rfl
@[simp, grind =] lemma frontTangent2_two_coord (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) : frontTangent2 f t x' 2 = tangentialPartial 1 (f t) x' := rfl

/-- Orthogonality of the interface normal $n$ and the first tangent vector $\tau_1$. -/
@[simp]
theorem inner_frontNormal_frontTangent1 (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    ⟪frontNormal f t x', frontTangent1 f t x'⟫_ℝ = 0 := by
  rw [inner_eq_coord_sum]; simp

/-- Orthogonality of the interface normal $n$ and the second tangent vector $\tau_2$. -/
@[simp]
theorem inner_frontNormal_frontTangent2 (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) :
    ⟪frontNormal f t x', frontTangent2 f t x'⟫_ℝ = 0 := by
  rw [inner_eq_coord_sum]; simp

@[simp]
theorem frontNormal_zero (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    frontNormal 0 t x' = vec3 0 0 1 := by
  ext i; fin_cases i <;> simp [frontNormal, tangentialPartial]

/-- Jump $[\varphi] = \varphi^+ - \varphi^-$ of a quantity across the discontinuity surface. -/
def interfaceJump {α : Type*} [Sub α] (φPos φNeg : α) : α := φPos - φNeg

lemma interfaceJump_def {α : Type*} [Sub α] (φPos φNeg : α) :
    interfaceJump φPos φNeg = φPos - φNeg := rfl
@[simp, grind =] lemma interfaceJump_apply {α : Type*} [Sub α] (φPos φNeg : α) :
    interfaceJump φPos φNeg = φPos - φNeg := rfl

/-! ### 2. Polytropic Thermodynamics and Compressible Inviscid MHD -/

/-- Polytropic gas pressure law $p(\rho) = A \rho^\gamma$. -/
def polytropicPressure (A γGas ρ : ℝ) : ℝ := A * ρ ^ γGas

lemma polytropicPressure_def (A γGas ρ : ℝ) : polytropicPressure A γGas ρ = A * ρ ^ γGas := rfl
@[simp, grind =] lemma polytropicPressure_apply (A γGas ρ : ℝ) :
    polytropicPressure A γGas ρ = A * ρ ^ γGas := rfl
lemma polytropicPressure_one (γGas ρ : ℝ) : polytropicPressure 1 γGas ρ = ρ ^ γGas :=
  one_mul (ρ ^ γGas)

/-- Acoustic speed of sound $c(\rho) = \sqrt{p'(\rho)}$. -/
def soundSpeed (p : ℝ → ℝ) (ρ : ℝ) : ℝ := Real.sqrt (deriv p ρ)

lemma soundSpeed_def (p : ℝ → ℝ) (ρ : ℝ) : soundSpeed p ρ = Real.sqrt (deriv p ρ) := rfl
@[simp, grind =] lemma soundSpeed_apply (p : ℝ → ℝ) (ρ : ℝ) :
    soundSpeed p ρ = Real.sqrt (deriv p ρ) := rfl

/-- Squared sound speed $c^2(\sigma) = \gamma e^{\sigma(\gamma - 1)}$ in terms of log-density
$\sigma = \log \rho$ under the normalized polytropic law $p(\rho) = \rho^\gamma$. -/
def logSoundSpeedSq (γGas σ : ℝ) : ℝ := γGas * Real.exp (σ * (γGas - 1))

lemma logSoundSpeedSq_def (γGas σ : ℝ) :
    logSoundSpeedSq γGas σ = γGas * Real.exp (σ * (γGas - 1)) := rfl
@[simp, grind =] lemma logSoundSpeedSq_apply (γGas σ : ℝ) :
    logSoundSpeedSq γGas σ = γGas * Real.exp (σ * (γGas - 1)) := rfl

/-- Strict positivity of `logSoundSpeedSq` for $\gamma \ge 1$. -/
theorem logSoundSpeedSq_pos {γGas : ℝ} (hγ : 1 ≤ γGas) (σ : ℝ) :
    0 < logSoundSpeedSq γGas σ :=
  mul_pos (lt_of_lt_of_le zero_lt_one hγ) (Real.exp_pos _)

/-- Exact identity $c(\rho)^2 = \gamma e^{\sigma(\gamma - 1)}$ for $\rho > 0$ and $\gamma \ge 1$. -/
theorem soundSpeed_sq_eq_logSoundSpeedSq {γGas ρ : ℝ} (hγ : 1 ≤ γGas) (hρ : 0 < ρ) :
    soundSpeed (fun r ↦ r ^ γGas) ρ ^ 2 = logSoundSpeedSq γGas (Real.log ρ) := by
  have hd : deriv (fun r : ℝ ↦ r ^ γGas) ρ = γGas * ρ ^ (γGas - 1) := by
    simpa using (Real.hasStrictDerivAt_rpow_const (Or.inl hρ.ne') (p := γGas)).hasDerivAt.deriv
  have hnonneg : 0 ≤ γGas * ρ ^ (γGas - 1) :=
    mul_nonneg (zero_le_one.trans hγ) (Real.rpow_nonneg hρ.le _)
  rw [soundSpeed_def, hd, Real.sq_sqrt hnonneg, logSoundSpeedSq_def, Real.rpow_def_of_pos hρ]

/-- Strict positivity of the normalized polytropic sound speed for $\gamma \ge 1$ and $\rho > 0$. -/
theorem soundSpeed_polytropic_pos {γGas ρ : ℝ} (hγ : 1 ≤ γGas) (hρ : 0 < ρ) :
    0 < soundSpeed (fun r ↦ r ^ γGas) ρ := by
  have hd : deriv (fun r : ℝ ↦ r ^ γGas) ρ = γGas * ρ ^ (γGas - 1) := by
    simpa using (Real.hasStrictDerivAt_rpow_const (Or.inl hρ.ne') (p := γGas)).hasDerivAt.deriv
  rw [soundSpeed_def, hd]
  exact Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hγ) (Real.rpow_pos_of_pos hρ _))

/-- Genuine Fréchet directional derivative $(w \cdot \nabla)\Phi(x) = D\Phi(x)(w)$. -/
def directionalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin 3)) (Φ : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) : E := fderiv ℝ Φ x w

lemma directionalDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin 3)) (Φ : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) : directionalDeriv w Φ x = fderiv ℝ Φ x w := rfl
@[simp, grind =] lemma directionalDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : EuclideanSpace ℝ (Fin 3)) (Φ : EuclideanSpace ℝ (Fin 3) → E)
    (x : EuclideanSpace ℝ (Fin 3)) : directionalDeriv w Φ x = fderiv ℝ Φ x w := rfl

/-- Spatial coordinate partial derivative $\partial_{x_i} \varphi(x)$ on $\mathbb{R}^3$. -/
def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3)
    (Φ : EuclideanSpace ℝ (Fin 3) → E) (x : EuclideanSpace ℝ (Fin 3)) : E :=
  deriv (fun s : ℝ ↦ Φ (x + s • EuclideanSpace.single i 1)) 0

lemma partialDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 3)
    (Φ : EuclideanSpace ℝ (Fin 3) → E) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i Φ x = deriv (fun s : ℝ ↦ Φ (x + s • EuclideanSpace.single i 1)) 0 := rfl

/-- Normal ($x_3$) partial derivative $\partial_3 \varphi(x)$ on `EuclideanSpace ℝ (Fin 3)`. -/
def partialDeriv3 (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  partialDeriv 2 φ x

lemma partialDeriv3_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 φ x = partialDeriv 2 φ x := rfl
@[simp, grind =] lemma partialDeriv3_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : partialDeriv3 φ x = partialDeriv 2 φ x := rfl

/-- Agreement of `partialDeriv` with the Fréchet derivative along `EuclideanSpace.single i 1`. -/
theorem partialDeriv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : Fin 3} {Φ : EuclideanSpace ℝ (Fin 3) → E} {x : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    partialDeriv i Φ x = fderiv ℝ Φ x (EuclideanSpace.single i 1) := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hΦ.hasFDerivAt
  exact (hΦ'.comp_hasDerivAt 0 hline).deriv

/-- Spatial gradient $\nabla \varphi(x) \in \mathbb{R}^3$ via the Fréchet derivative. -/
def spatialGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)

lemma spatialGrad_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialGrad φ x = WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl
@[simp, grind =] lemma spatialGrad_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialGrad φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

/-- Riesz duality identity $\langle \nabla \varphi(x), w \rangle = (w \cdot \nabla)\varphi(x)$. -/
@[simp]
theorem inner_spatialGrad_left (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) :
    ⟪spatialGrad φ x, w⟫_ℝ = directionalDeriv w φ x := by
  rw [inner_eq_coord_sum, directionalDeriv_def]
  conv_rhs => rw [vec3_eq_sum w]
  simp [map_add, map_smul, mul_comm]

@[simp]
theorem inner_spatialGrad_right (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x w : EuclideanSpace ℝ (Fin 3)) :
    ⟪w, spatialGrad φ x⟫_ℝ = directionalDeriv w φ x := by
  rw [real_inner_comm, inner_spatialGrad_left]

/-- Spatial divergence $\mathrm{div}\,V(x) = \sum_{i=1}^3 \partial_i V_i(x)$. -/
def spatialDiv (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ V x (EuclideanSpace.single i 1) i

lemma spatialDiv_def (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv V x = ∑ i : Fin 3, fderiv ℝ V x (EuclideanSpace.single i 1) i := rfl
@[simp, grind =] lemma spatialDiv_apply (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv V x = ∑ i : Fin 3, fderiv ℝ V x (EuclideanSpace.single i 1) i := rfl

/-- Spatial curl $\nabla \times V(x)$ on `EuclideanSpace ℝ (Fin 3)`. -/
def spatialCurl (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let d := fderiv ℝ V x
  vec3 (d (EuclideanSpace.single 1 1) 2 - d (EuclideanSpace.single 2 1) 1)
       (d (EuclideanSpace.single 2 1) 0 - d (EuclideanSpace.single 0 1) 2)
       (d (EuclideanSpace.single 0 1) 1 - d (EuclideanSpace.single 1 1) 0)

lemma spatialCurl_def (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl V x =
      vec3 (fderiv ℝ V x (EuclideanSpace.single 1 1) 2 -
            fderiv ℝ V x (EuclideanSpace.single 2 1) 1)
           (fderiv ℝ V x (EuclideanSpace.single 2 1) 0 -
            fderiv ℝ V x (EuclideanSpace.single 0 1) 2)
           (fderiv ℝ V x (EuclideanSpace.single 0 1) 1 -
            fderiv ℝ V x (EuclideanSpace.single 1 1) 0) := rfl

/-- Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`. -/
def crossProd (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma crossProd_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd u v =
      vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := rfl
@[simp, grind =] lemma crossProd_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] lemma crossProd_one (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] lemma crossProd_two (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Divergence of the rank-two tensor product $F \otimes G$ on `EuclideanSpace ℝ (Fin 3)`. -/
def tensorFluxDiv (F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ spatialDiv (fun y ↦ G y i • F y) x

lemma tensorFluxDiv_def (F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    tensorFluxDiv F G x = WithLp.toLp 2 fun i ↦ spatialDiv (fun y ↦ G y i • F y) x := rfl
@[simp, grind =] lemma tensorFluxDiv_apply
    (F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tensorFluxDiv F G x i = spatialDiv (fun y ↦ G y i • F y) x := rfl

/-- Total magneto-fluid pressure $q = p + \frac{1}{2}\|H\|^2$. -/
def totalPressure (pVal : ℝ) (H : EuclideanSpace ℝ (Fin 3)) : ℝ := pVal + ‖H‖ ^ 2 / 2

lemma totalPressure_def (pVal : ℝ) (H : EuclideanSpace ℝ (Fin 3)) :
    totalPressure pVal H = pVal + ‖H‖ ^ 2 / 2 := rfl
@[simp, grind =] lemma totalPressure_apply (pVal : ℝ) (H : EuclideanSpace ℝ (Fin 3)) :
    totalPressure pVal H = pVal + ‖H‖ ^ 2 / 2 := rfl

/-- Mass transfer flux $j = \rho (\partial_t f - \langle u, n \rangle)$ across $\Gamma(t)$. -/
def massFlux (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ * (deriv (fun s ↦ f s x') t - ⟪u, frontNormal f t x'⟫_ℝ)

lemma massFlux_def (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    massFlux ρ u f t x' = ρ * (deriv (fun s ↦ f s x') t - ⟪u, frontNormal f t x'⟫_ℝ) := rfl
@[simp, grind =] lemma massFlux_apply (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    massFlux ρ u f t x' = ρ * (deriv (fun s ↦ f s x') t - ⟪u, frontNormal f t x'⟫_ℝ) := rfl

/-- Classical compressible inviscid MHD system in conservation form with divergence-free magnetic
field constraint on a space-time domain $I \times U \subseteq \mathbb{R} \times \mathbb{R}^3$. -/
def IsClassicalMHDSolutionOn (p : ℝ → ℝ) (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    0 < ρ t x ∧
    deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0 ∧
    deriv (fun s ↦ ρ s x • u s x) t +
      tensorFluxDiv (fun y ↦ ρ t y • u t y) (u t) x - tensorFluxDiv (H t) (H t) x +
      spatialGrad (fun y ↦ totalPressure (p (ρ t y)) (H t y)) x = 0 ∧
    deriv (fun s ↦ H s x) t - spatialCurl (fun y ↦ crossProd (u t y) (H t y)) x = 0 ∧
    spatialDiv (H t) x = 0

lemma isClassicalMHDSolutionOn_def (p : ℝ → ℝ) (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsClassicalMHDSolutionOn p I U ρ u H ↔
      ∀ t ∈ I, ∀ x ∈ U,
        0 < ρ t x ∧
        deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0 ∧
        deriv (fun s ↦ ρ s x • u s x) t +
          tensorFluxDiv (fun y ↦ ρ t y • u t y) (u t) x - tensorFluxDiv (H t) (H t) x +
          spatialGrad (fun y ↦ totalPressure (p (ρ t y)) (H t y)) x = 0 ∧
        deriv (fun s ↦ H s x) t - spatialCurl (fun y ↦ crossProd (u t y) (H t y)) x = 0 ∧
        spatialDiv (H t) x = 0 := Iff.rfl

/-- Non-conservative log-density compressible inviscid MHD system for $(\sigma, u, H)$ with
$\rho = e^\sigma$ and normalized polytropic pressure $p(\rho) = \rho^\gamma$. -/
def IsLogDensityMHDSolutionOn (γGas : ℝ) (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ U,
    deriv (fun s ↦ σ s x) t + directionalDeriv (u t x) (σ t) x + spatialDiv (u t) x = 0 ∧
    deriv (fun s ↦ u s x) t + directionalDeriv (u t x) (u t) x -
      (Real.exp (σ t x))⁻¹ • directionalDeriv (H t x) (H t) x +
      logSoundSpeedSq γGas (σ t x) • spatialGrad (σ t) x +
      (Real.exp (σ t x))⁻¹ • spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x = 0 ∧
    deriv (fun s ↦ H s x) t + directionalDeriv (u t x) (H t) x +
      spatialDiv (u t) x • H t x - directionalDeriv (H t x) (u t) x = 0 ∧
    spatialDiv (H t) x = 0

lemma isLogDensityMHDSolutionOn_def (γGas : ℝ) (I : Set ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsLogDensityMHDSolutionOn γGas I U σ u H ↔
      ∀ t ∈ I, ∀ x ∈ U,
        deriv (fun s ↦ σ s x) t + directionalDeriv (u t x) (σ t) x + spatialDiv (u t) x = 0 ∧
        deriv (fun s ↦ u s x) t + directionalDeriv (u t x) (u t) x -
          (Real.exp (σ t x))⁻¹ • directionalDeriv (H t x) (H t) x +
          logSoundSpeedSq γGas (σ t x) • spatialGrad (σ t) x +
          (Real.exp (σ t x))⁻¹ • spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x = 0 ∧
        deriv (fun s ↦ H s x) t + directionalDeriv (u t x) (H t) x +
          spatialDiv (u t) x • H t x - directionalDeriv (H t x) (u t) x = 0 ∧
        spatialDiv (H t) x = 0 := Iff.rfl

private lemma hasFDerivAt_coord {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hV : DifferentiableAt ℝ V x) (i : Fin 3) :
    HasFDerivAt (fun y ↦ V y i) ((EuclideanSpace.proj i).comp (fderiv ℝ V x)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hV.hasFDerivAt

private lemma fderiv_coord_apply {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x w : EuclideanSpace ℝ (Fin 3)} (hV : DifferentiableAt ℝ V x) (i : Fin 3) :
    fderiv ℝ (fun y ↦ V y i) x w = fderiv ℝ V x w i :=
  DFunLike.congr_fun (hasFDerivAt_coord hV i).fderiv w

private lemma spatialDiv_smul {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ x) (hV : DifferentiableAt ℝ V x) :
    spatialDiv (fun y ↦ φ y • V y) x =
      directionalDeriv (V x) φ x + φ x * spatialDiv V x := by
  have hd : fderiv ℝ (fun y ↦ φ y • V y) x =
      φ x • fderiv ℝ V x + (fderiv ℝ φ x).smulRight (V x) :=
    (hφ.hasFDerivAt.smul hV.hasFDerivAt).fderiv
  rw [spatialDiv_def, hd, ← inner_spatialGrad_left, inner_eq_coord_sum, spatialDiv_def]
  simp only [Fin.sum_univ_three, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
  ring

private lemma tensorFluxDiv_eq {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    tensorFluxDiv F G x = spatialDiv F x • G x + directionalDeriv (F x) G x := by
  ext i
  have hGi : DifferentiableAt ℝ (fun y ↦ G y i) x := (hasFDerivAt_coord hG i).differentiableAt
  rw [tensorFluxDiv_apply, spatialDiv_smul hGi hF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    directionalDeriv_def, directionalDeriv_def, fderiv_coord_apply hG i]
  ring

private lemma spatialCurl_crossProd_eq {u H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u x) (hH : DifferentiableAt ℝ H x) :
    spatialCurl (fun y ↦ crossProd (u y) (H y)) x =
      spatialDiv H x • u x + directionalDeriv (H x) u x -
      spatialDiv u x • H x - directionalDeriv (u x) H x := by
  have huc := fun j ↦ hasFDerivAt_coord hu j
  have hHc := fun j ↦ hasFDerivAt_coord hH j
  let L0 := ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ u x)).smulRight (H x 2) +
    u x 1 • ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (fderiv ℝ H x)) -
    (((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (fderiv ℝ u x)).smulRight (H x 1) +
      u x 2 • ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ H x)))
  let L1 := ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (fderiv ℝ u x)).smulRight (H x 0) +
    u x 2 • ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ H x)) -
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ u x)).smulRight (H x 2) +
      u x 0 • ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (fderiv ℝ H x)))
  let L2 := ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ u x)).smulRight (H x 1) +
    u x 0 • ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ H x)) -
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (fderiv ℝ u x)).smulRight (H x 0) +
      u x 1 • ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (fderiv ℝ H x)))
  have hd0 : HasFDerivAt (fun y ↦ u y 1 * H y 2 - u y 2 * H y 1) L0 x := by
    refine (((huc 1).mul (hHc 2)).sub ((huc 2).mul (hHc 1))).congr_fderiv ?_
    ext w; simp [L0]; ring
  have hd1 : HasFDerivAt (fun y ↦ u y 2 * H y 0 - u y 0 * H y 2) L1 x := by
    refine (((huc 2).mul (hHc 0)).sub ((huc 0).mul (hHc 2))).congr_fderiv ?_
    ext w; simp [L1]; ring
  have hd2 : HasFDerivAt (fun y ↦ u y 0 * H y 1 - u y 1 * H y 0) L2 x := by
    refine (((huc 0).mul (hHc 1)).sub ((huc 1).mul (hHc 0))).congr_fderiv ?_
    ext w; simp [L2]; ring
  have hcuH : HasFDerivAt (fun y ↦ crossProd (u y) (H y))
      (L0.smulRight (EuclideanSpace.single 0 1) +
       L1.smulRight (EuclideanSpace.single 1 1) +
       L2.smulRight (EuclideanSpace.single 2 1)) x := by
    have hsum : (fun y ↦ crossProd (u y) (H y)) = fun y ↦
        (u y 1 * H y 2 - u y 2 * H y 1) • EuclideanSpace.single 0 1 +
        (u y 2 * H y 0 - u y 0 * H y 2) • EuclideanSpace.single 1 1 +
        (u y 0 * H y 1 - u y 1 * H y 0) • EuclideanSpace.single 2 1 := by
      ext y j; fin_cases j <;> simp [crossProd]
    rw [hsum]
    exact ((hd0.smul_const _).add (hd1.smul_const _)).add (hd2.smul_const _)
  have hdir : ∀ (V W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
      directionalDeriv (V x) W x j =
        V x 0 * fderiv ℝ W x (EuclideanSpace.single 0 1) j +
        V x 1 * fderiv ℝ W x (EuclideanSpace.single 1 1) j +
        V x 2 * fderiv ℝ W x (EuclideanSpace.single 2 1) j := fun V W j ↦ by
    rw [directionalDeriv_def]; conv_lhs => rw [vec3_eq_sum (V x)]
    simp [map_add, map_smul]
  have hdf : ∀ w i, fderiv ℝ (fun y ↦ crossProd (u y) (H y)) x w i =
      (if i = 0 then L0 w else 0) + (if i = 1 then L1 w else 0) +
        (if i = 2 then L2 w else 0) := by
    intro w i
    rw [hcuH.fderiv]
    fin_cases i <;> simp
  ext j
  rw [spatialCurl_def]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir,
    spatialDiv_def, Fin.sum_univ_three]
  fin_cases j <;>
    simp [L0, L1, L2, hdf] <;>
    ring

/-- Equivalence between the conservation-form compressible inviscid MHD system and the
non-conservative log-density formulation for $C^1$ fields with $\rho = e^\sigma$ and polytropic
pressure $p(\rho) = \rho^\gamma$. -/
theorem isClassicalMHDSolutionOn_iff_logDensity {γGas : ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {σ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hσt : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ σ s x) t)
    (hut : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hσx : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (σ t) x)
    (hux : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (u t) x)
    (hHx : ∀ t ∈ I, ∀ x ∈ U, DifferentiableAt ℝ (H t) x) :
    IsClassicalMHDSolutionOn (fun r ↦ r ^ γGas) I U (fun t x ↦ Real.exp (σ t x)) u H ↔
      IsLogDensityMHDSolutionOn γGas I U σ u H := by
  rw [isClassicalMHDSolutionOn_def, isLogDensityMHDSolutionOn_def]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  set ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s y ↦ Real.exp (σ s y)
  have hρpos : 0 < ρ t x := Real.exp_pos (σ t x)
  have hρne : ρ t x ≠ 0 := hρpos.ne'
  have hρt : HasDerivAt (fun s ↦ ρ s x) (ρ t x * deriv (fun s ↦ σ s x) t) t := by
    simpa [mul_comm] using (hσt t ht x hx).hasDerivAt.exp
  have hρx : HasFDerivAt (ρ t) (ρ t x • fderiv ℝ (σ t) x) x :=
    (hσx t ht x hx).hasFDerivAt.exp
  have hcont_eq : deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x =
      ρ t x * (deriv (fun s ↦ σ s x) t + directionalDeriv (u t x) (σ t) x +
        spatialDiv (u t) x) := by
    rw [hρt.deriv, spatialDiv_smul hρx.differentiableAt (hux t ht x hx)]
    simp only [directionalDeriv_def, hρx.fderiv, smul_apply, smul_eq_mul]
    ring
  have hdt_ρu : deriv (fun s ↦ ρ s x • u s x) t =
      deriv (fun s ↦ ρ s x) t • u t x + ρ t x • deriv (fun s ↦ u s x) t := by
    have hd := (hρt.differentiableAt.hasDerivAt.smul (hut t ht x hx).hasDerivAt).deriv
    change deriv ((fun s ↦ ρ s x) • (fun s ↦ u s x)) t = _
    rw [hd, add_comm]
  have hdiv_ρuu : tensorFluxDiv (fun y ↦ ρ t y • u t y) (u t) x =
      spatialDiv (fun y ↦ ρ t y • u t y) x • u t x +
        ρ t x • directionalDeriv (u t x) (u t) x := by
    have hprod : DifferentiableAt ℝ (fun y ↦ ρ t y • u t y) x :=
      hρx.differentiableAt.smul (hux t ht x hx)
    rw [tensorFluxDiv_eq hprod (hux t ht x hx)]
    simp [map_smul]
  have hdiv_HH : tensorFluxDiv (H t) (H t) x =
      spatialDiv (H t) x • H t x + directionalDeriv (H t x) (H t) x :=
    tensorFluxDiv_eq (hHx t ht x hx) (hHx t ht x hx)
  have hp_fderiv : HasFDerivAt (fun y ↦ (ρ t y) ^ γGas)
      ((ρ t x * logSoundSpeedSq γGas (σ t x)) • fderiv ℝ (σ t) x) x := by
    have hrpow : HasFDerivAt (fun r : ℝ ↦ r ^ γGas)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (γGas * (ρ t x) ^ (γGas - 1))) (ρ t x) :=
      (Real.hasStrictDerivAt_rpow_const (Or.inl hρne) (p := γGas)).hasDerivAt.hasFDerivAt
    refine (hrpow.comp x hρx).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      logSoundSpeedSq_def]
    rw [Real.rpow_def_of_pos hρpos, Real.log_exp]; ring
  have hnormH_diff : DifferentiableAt ℝ (fun y ↦ ‖H t y‖ ^ 2 / 2) x := by
    have hsq : (fun y ↦ ‖H t y‖ ^ 2 / 2) = fun y ↦ (2 : ℝ)⁻¹ * ⟪H t y, H t y⟫_ℝ := by
      ext y; rw [real_inner_self_eq_norm_sq]; ring
    rw [hsq]
    exact (differentiableAt_const _).mul ((hHx t ht x hx).inner ℝ (hHx t ht x hx))
  have hgrad_q : spatialGrad (fun y ↦ totalPressure ((ρ t y) ^ γGas) (H t y)) x =
      (ρ t x * logSoundSpeedSq γGas (σ t x)) • spatialGrad (σ t) x +
        spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x := by
    ext i
    have htot : HasFDerivAt (fun y ↦ totalPressure ((ρ t y) ^ γGas) (H t y))
        ((ρ t x * logSoundSpeedSq γGas (σ t x)) • fderiv ℝ (σ t) x +
          fderiv ℝ (fun y ↦ ‖H t y‖ ^ 2 / 2) x) x :=
      hp_fderiv.add hnormH_diff.hasFDerivAt
    rw [spatialGrad_apply, htot.fderiv]
    simp
  have hcurl := spatialCurl_crossProd_eq (hux t ht x hx) (hHx t ht x hx)
  constructor
  · rintro ⟨_, hcont, hmom, hind, hdivH⟩
    have hcont' : deriv (fun s ↦ σ s x) t + directionalDeriv (u t x) (σ t) x +
        spatialDiv (u t) x = 0 := by
      rw [hcont_eq] at hcont; exact (mul_eq_zero.mp hcont).resolve_left hρne
    have hind' : deriv (fun s ↦ H s x) t + directionalDeriv (u t x) (H t) x +
        spatialDiv (u t) x • H t x - directionalDeriv (H t x) (u t) x = 0 := by
      rw [hcurl, hdivH, zero_smul, zero_add] at hind
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hind
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hi ⊢
      linarith
    have hmom' : deriv (fun s ↦ u s x) t + directionalDeriv (u t x) (u t) x -
        (ρ t x)⁻¹ • directionalDeriv (H t x) (H t) x +
        logSoundSpeedSq γGas (σ t x) • spatialGrad (σ t) x +
        (ρ t x)⁻¹ • spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x = 0 := by
      rw [hdt_ρu, hdiv_ρuu, hdiv_HH, hdivH, zero_smul, zero_add, hgrad_q] at hmom
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hmom
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      have hc0 : (deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x) *
          u t x i = 0 := by rw [hcont, zero_mul]
      have hmul : ρ t x * (deriv (fun s ↦ u s x) t i + directionalDeriv (u t x) (u t) x i -
          (ρ t x)⁻¹ * directionalDeriv (H t x) (H t) x i +
          logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
          (ρ t x)⁻¹ * spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) = 0 := by
        have hlin : ρ t x * (deriv (fun s ↦ u s x) t i + directionalDeriv (u t x) (u t) x i -
            (ρ t x)⁻¹ * directionalDeriv (H t x) (H t) x i +
            logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
            (ρ t x)⁻¹ * spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) =
          (ρ t x * deriv (fun s ↦ u s x) t i +
            ρ t x * directionalDeriv (u t x) (u t) x i -
            directionalDeriv (H t x) (H t) x i +
            ρ t x * logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
            spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) := by field_simp [hρne]
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hρne
    exact ⟨hcont', hmom', hind', hdivH⟩
  · rintro ⟨hcont', hmom', hind', hdivH⟩
    have hcont : deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x = 0 := by
      rw [hcont_eq, hcont', mul_zero]
    have hind : deriv (fun s ↦ H s x) t -
        spatialCurl (fun y ↦ crossProd (u t y) (H t y)) x = 0 := by
      rw [hcurl, hdivH, zero_smul, zero_add]
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hind'
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hi ⊢
      linarith
    have hmom : deriv (fun s ↦ ρ s x • u s x) t +
        tensorFluxDiv (fun y ↦ ρ t y • u t y) (u t) x -
        tensorFluxDiv (H t) (H t) x +
        spatialGrad (fun y ↦ totalPressure ((ρ t y) ^ γGas) (H t y)) x = 0 := by
      rw [hdt_ρu, hdiv_ρuu, hdiv_HH, hdivH, zero_smul, zero_add, hgrad_q]
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hmom'
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      have hc0 : (deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x) *
          u t x i = 0 := by rw [hcont, zero_mul]
      have hmul : ρ t x * (deriv (fun s ↦ u s x) t i + directionalDeriv (u t x) (u t) x i -
          (ρ t x)⁻¹ * directionalDeriv (H t x) (H t) x i +
          logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
          (ρ t x)⁻¹ * spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) = 0 := by
        rw [hi, mul_zero]
      have hlin : deriv (fun s ↦ ρ s x) t * u t x i + ρ t x * deriv (fun s ↦ u s x) t i +
          (spatialDiv (fun y ↦ ρ t y • u t y) x * u t x i +
            ρ t x * directionalDeriv (u t x) (u t) x i) -
          directionalDeriv (H t x) (H t) x i +
          (ρ t x * logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
            spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) =
        (deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x) * u t x i +
          ρ t x * (deriv (fun s ↦ u s x) t i + directionalDeriv (u t x) (u t) x i -
            (ρ t x)⁻¹ * directionalDeriv (H t x) (H t) x i +
            logSoundSpeedSq γGas (σ t x) * spatialGrad (σ t) x i +
            (ρ t x)⁻¹ * spatialGrad (fun y ↦ ‖H t y‖ ^ 2 / 2) x i) := by
        field_simp [hρne]; ring
      linarith
    exact ⟨hρpos, hcont, hmom, hind, hdivH⟩

/-- Tangential projection $(\langle V, \tau_1 \rangle, \langle V, \tau_2 \rangle) \in \mathbb{R}^2$
of a spatial field onto the moving interface $\Gamma(t)$. -/
def frontTangentialComponents (V : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 ⟪V, frontTangent1 f t x'⟫_ℝ ⟪V, frontTangent2 f t x'⟫_ℝ

lemma frontTangentialComponents_def (V : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    frontTangentialComponents V f t x' =
      vec2 ⟪V, frontTangent1 f t x'⟫_ℝ ⟪V, frontTangent2 f t x'⟫_ℝ := rfl
@[simp, grind =] lemma frontTangentialComponents_zero (V : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    frontTangentialComponents V f t x' 0 = ⟪V, frontTangent1 f t x'⟫_ℝ := rfl
@[simp, grind =] lemma frontTangentialComponents_one (V : EuclideanSpace ℝ (Fin 3))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (x' : EuclideanSpace ℝ (Fin 2)) :
    frontTangentialComponents V f t x' 1 = ⟪V, frontTangent2 f t x'⟫_ℝ := rfl

/-- Rankine–Hugoniot jump conditions across the moving discontinuity surface $\Gamma(t)$. -/
def SatisfiesRankineHugoniot (p : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ movingInterface f t,
    let x' := tangentialProj x
    let n := frontNormal f t x'
    let jPos := massFlux (ρPos t x) (uPos t x) f t x'
    let jNeg := massFlux (ρNeg t x) (uNeg t x) f t x'
    let qPos := totalPressure (p (ρPos t x)) (HPos t x)
    let qNeg := totalPressure (p (ρNeg t x)) (HNeg t x)
    let HnPos := ⟪HPos t x, n⟫_ℝ
    let HnNeg := ⟪HNeg t x, n⟫_ℝ
    let uTauPos := frontTangentialComponents (uPos t x) f t x'
    let uTauNeg := frontTangentialComponents (uNeg t x) f t x'
    let HTauPos := frontTangentialComponents (HPos t x) f t x'
    let HTauNeg := frontTangentialComponents (HNeg t x) f t x'
    interfaceJump jPos jNeg = 0 ∧
    jPos * interfaceJump ⟪uPos t x, n⟫_ℝ ⟪uNeg t x, n⟫_ℝ + interfaceJump qPos qNeg = 0 ∧
    jPos • interfaceJump uTauPos uTauNeg = HnPos • interfaceJump HTauPos HTauNeg ∧
    jPos • interfaceJump ((ρPos t x)⁻¹ • HTauPos) ((ρNeg t x)⁻¹ • HTauNeg) =
      HnPos • interfaceJump uTauPos uTauNeg ∧
    interfaceJump HnPos HnNeg = 0

lemma satisfiesRankineHugoniot_def (p : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesRankineHugoniot p f t ρPos ρNeg uPos uNeg HPos HNeg ↔
      ∀ x ∈ movingInterface f t,
        let x' := tangentialProj x
        let n := frontNormal f t x'
        let jPos := massFlux (ρPos t x) (uPos t x) f t x'
        let jNeg := massFlux (ρNeg t x) (uNeg t x) f t x'
        let qPos := totalPressure (p (ρPos t x)) (HPos t x)
        let qNeg := totalPressure (p (ρNeg t x)) (HNeg t x)
        let HnPos := ⟪HPos t x, n⟫_ℝ
        let HnNeg := ⟪HNeg t x, n⟫_ℝ
        let uTauPos := frontTangentialComponents (uPos t x) f t x'
        let uTauNeg := frontTangentialComponents (uNeg t x) f t x'
        let HTauPos := frontTangentialComponents (HPos t x) f t x'
        let HTauNeg := frontTangentialComponents (HNeg t x) f t x'
        interfaceJump jPos jNeg = 0 ∧
        jPos * interfaceJump ⟪uPos t x, n⟫_ℝ ⟪uNeg t x, n⟫_ℝ + interfaceJump qPos qNeg = 0 ∧
        jPos • interfaceJump uTauPos uTauNeg = HnPos • interfaceJump HTauPos HTauNeg ∧
        jPos • interfaceJump ((ρPos t x)⁻¹ • HTauPos) ((ρNeg t x)⁻¹ • HTauNeg) =
          HnPos • interfaceJump uTauPos uTauNeg ∧
        interfaceJump HnPos HnNeg = 0 := Iff.rfl

/-- Kelvin–Helmholtz tangential-discontinuity boundary conditions on $\Gamma(t)$. -/
def SatisfiesKHBoundary (p : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ movingInterface f t,
    let x' := tangentialProj x
    let n := frontNormal f t x'
    deriv (fun s ↦ f s x') t = ⟪uPos t x, n⟫_ℝ ∧
    ⟪uPos t x, n⟫_ℝ = ⟪uNeg t x, n⟫_ℝ ∧
    totalPressure (p (ρPos t x)) (HPos t x) = totalPressure (p (ρNeg t x)) (HNeg t x) ∧
    ⟪HPos t x, n⟫_ℝ = 0 ∧ ⟪HNeg t x, n⟫_ℝ = 0

lemma satisfiesKHBoundary_def (p : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesKHBoundary p f t ρPos ρNeg uPos uNeg HPos HNeg ↔
      ∀ x ∈ movingInterface f t,
        let x' := tangentialProj x
        let n := frontNormal f t x'
        deriv (fun s ↦ f s x') t = ⟪uPos t x, n⟫_ℝ ∧
        ⟪uPos t x, n⟫_ℝ = ⟪uNeg t x, n⟫_ℝ ∧
        totalPressure (p (ρPos t x)) (HPos t x) = totalPressure (p (ρNeg t x)) (HNeg t x) ∧
        ⟪HPos t x, n⟫_ℝ = 0 ∧ ⟪HNeg t x, n⟫_ℝ = 0 := Iff.rfl

/-- Log-density Kelvin–Helmholtz boundary conditions on $\Gamma(t)$ for $p(\rho) = \rho^\gamma$. -/
def SatisfiesLogKHBoundary (γGas : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (σPos σNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ movingInterface f t,
    let x' := tangentialProj x
    let n := frontNormal f t x'
    Real.exp (σPos t x * γGas) + ‖HPos t x‖ ^ 2 / 2 =
      Real.exp (σNeg t x * γGas) + ‖HNeg t x‖ ^ 2 / 2 ∧
    deriv (fun s ↦ f s x') t = ⟪uPos t x, n⟫_ℝ ∧
    ⟪uPos t x, n⟫_ℝ = ⟪uNeg t x, n⟫_ℝ ∧
    ⟪HPos t x, n⟫_ℝ = 0 ∧ ⟪HNeg t x, n⟫_ℝ = 0

lemma satisfiesLogKHBoundary_def (γGas : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (σPos σNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLogKHBoundary γGas f t σPos σNeg uPos uNeg HPos HNeg ↔
      ∀ x ∈ movingInterface f t,
        let x' := tangentialProj x
        let n := frontNormal f t x'
        Real.exp (σPos t x * γGas) + ‖HPos t x‖ ^ 2 / 2 =
          Real.exp (σNeg t x * γGas) + ‖HNeg t x‖ ^ 2 / 2 ∧
        deriv (fun s ↦ f s x') t = ⟪uPos t x, n⟫_ℝ ∧
        ⟪uPos t x, n⟫_ℝ = ⟪uNeg t x, n⟫_ℝ ∧
        ⟪HPos t x, n⟫_ℝ = 0 ∧ ⟪HNeg t x, n⟫_ℝ = 0 := Iff.rfl

/-- Algebraic derivation of the Kelvin–Helmholtz boundary system from the Rankine–Hugoniot
conditions and zero mass transfer $j^\pm = 0$ at a non-degenerate current-vortex sheet where
$[u_\tau] \ne 0$ or $[H_\tau] \ne 0$. -/
theorem satisfiesKHBoundary_of_rankineHugoniot_zero_massFlux
    {p : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hRH : SatisfiesRankineHugoniot p f t ρPos ρNeg uPos uNeg HPos HNeg)
    (hj : ∀ x ∈ movingInterface f t,
      massFlux (ρPos t x) (uPos t x) f t (tangentialProj x) = 0 ∧
      massFlux (ρNeg t x) (uNeg t x) f t (tangentialProj x) = 0)
    (hρ : ∀ x ∈ movingInterface f t, 0 < ρPos t x ∧ 0 < ρNeg t x)
    (hSheet : ∀ x ∈ movingInterface f t,
      interfaceJump (frontTangentialComponents (uPos t x) f t (tangentialProj x))
        (frontTangentialComponents (uNeg t x) f t (tangentialProj x)) ≠ 0 ∨
      interfaceJump (frontTangentialComponents (HPos t x) f t (tangentialProj x))
        (frontTangentialComponents (HNeg t x) f t (tangentialProj x)) ≠ 0) :
    SatisfiesKHBoundary p f t ρPos ρNeg uPos uNeg HPos HNeg := by
  intro x hx
  obtain ⟨_, hq, htau1, htau2, hHn⟩ := hRH x hx
  obtain ⟨hjPos, hjNeg⟩ := hj x hx
  obtain ⟨hρP, hρN⟩ := hρ x hx
  have huP : deriv (fun s ↦ f s (tangentialProj x)) t =
      ⟪uPos t x, frontNormal f t (tangentialProj x)⟫_ℝ := by
    rw [massFlux_def] at hjPos
    exact sub_eq_zero.mp ((mul_eq_zero.mp hjPos).resolve_left hρP.ne')
  have huN : deriv (fun s ↦ f s (tangentialProj x)) t =
      ⟪uNeg t x, frontNormal f t (tangentialProj x)⟫_ℝ := by
    rw [massFlux_def] at hjNeg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hjNeg).resolve_left hρN.ne')
  have hq_eq : totalPressure (p (ρPos t x)) (HPos t x) =
      totalPressure (p (ρNeg t x)) (HNeg t x) := by
    rw [hjPos, zero_mul, zero_add, interfaceJump_def] at hq
    exact sub_eq_zero.mp hq
  have hHnP : ⟪HPos t x, frontNormal f t (tangentialProj x)⟫_ℝ = 0 := by
    rw [hjPos, zero_smul] at htau1 htau2
    rcases hSheet x hx with hu_ne | hH_ne
    · exact (smul_eq_zero.mp htau2.symm).resolve_right hu_ne
    · exact (smul_eq_zero.mp htau1.symm).resolve_right hH_ne
  have hHnN : ⟪HNeg t x, frontNormal f t (tangentialProj x)⟫_ℝ = 0 := by
    rw [interfaceJump_def, hHnP, zero_sub, neg_eq_zero] at hHn; exact hHn
  exact ⟨huP, huP.symm.trans huN, hq_eq, hHnP, hHnN⟩

/-- Every solution of the Kelvin–Helmholtz boundary conditions satisfies the Rankine–Hugoniot
system together with zero mass transfer $j^+ = j^- = 0$. -/
theorem satisfiesRankineHugoniot_of_khBoundary
    {p : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ}
    {ρPos ρNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hKH : SatisfiesKHBoundary p f t ρPos ρNeg uPos uNeg HPos HNeg) :
    SatisfiesRankineHugoniot p f t ρPos ρNeg uPos uNeg HPos HNeg ∧
      ∀ x ∈ movingInterface f t,
        massFlux (ρPos t x) (uPos t x) f t (tangentialProj x) = 0 ∧
        massFlux (ρNeg t x) (uNeg t x) f t (tangentialProj x) = 0 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨huP, huPN, hq, hHP, hHN⟩ := hKH x hx
    dsimp only
    rw [hq]
    simp [huP, ← huPN, hHP, hHN]
  · obtain ⟨huP, huPN, _, _, _⟩ := hKH x hx
    exact ⟨by simp [huP], by simp [huP, ← huPN]⟩

/-- Equivalence of the physical and log-density Kelvin–Helmholtz boundary conditions under
$\rho^\pm = e^{\sigma^\pm}$ and $p(\rho) = \rho^\gamma$. -/
theorem satisfiesKHBoundary_iff_logKHBoundary (γGas : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (σPos σNeg : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (uPos uNeg HPos HNeg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesKHBoundary (fun r ↦ r ^ γGas) f t
        (fun s y ↦ Real.exp (σPos s y)) (fun s y ↦ Real.exp (σNeg s y)) uPos uNeg HPos HNeg ↔
      SatisfiesLogKHBoundary γGas f t σPos σNeg uPos uNeg HPos HNeg := by
  rw [satisfiesKHBoundary_def, satisfiesLogKHBoundary_def]
  refine forall₂_congr fun x _ ↦ ?_
  dsimp only [totalPressure]
  rw [← Real.exp_mul (σPos t x) γGas, ← Real.exp_mul (σNeg t x) γGas]
  tauto

/-! ### 3. Rectilinear Current-Vortex Sheet Configurations and Physical Remarks -/

/-- Stationary rectilinear background current-vortex sheet configuration with transverse magnetic
field across the flat interface $\{x_3 = 0\}$. -/
@[ext]
structure RectilinearConfig where
  /-- Constant positive background fluid density. -/
  ρ₀ : ℝ
  /-- Positivity of background fluid density. -/
  hρ₀ : 0 < ρ₀
  /-- Constant positive background acoustic sound speed. -/
  c : ℝ
  /-- Positivity of background sound speed. -/
  hc : 0 < c
  /-- Upper horizontal velocity component. -/
  v₁Pos : ℝ
  /-- Lower horizontal velocity component. -/
  v₁Neg : ℝ
  /-- Upper transverse magnetic field component. -/
  B₂Pos : ℝ
  /-- Lower transverse magnetic field component. -/
  B₂Neg : ℝ
  /-- Galilean-frame velocity anti-symmetry across the sheet. -/
  vel_sum_eq_zero : v₁Pos + v₁Neg = 0
  /-- Equal magnetic-field magnitude across the sheet. -/
  abs_mag_eq : |B₂Pos| = |B₂Neg|

namespace RectilinearConfig

/-- Lower velocity component equals the negative of the upper velocity component. -/
@[simp]
theorem v₁Neg_eq_neg (cfg : RectilinearConfig) : cfg.v₁Neg = -cfg.v₁Pos :=
  eq_neg_of_add_eq_zero_right cfg.vel_sum_eq_zero

/-- Squared magnetic field strength is continuous across the rectilinear sheet. -/
@[simp]
theorem B₂Neg_sq_eq (cfg : RectilinearConfig) : cfg.B₂Neg ^ 2 = cfg.B₂Pos ^ 2 := by
  rw [← sq_abs cfg.B₂Neg, ← cfg.abs_mag_eq, sq_abs]

/-- Squared Alfvén wave speed $\bar{c}_A^2 = (\dot{B}_2^+)^2 / \dot{\rho}$. -/
def alfvenSpeedSq (cfg : RectilinearConfig) : ℝ := cfg.B₂Pos ^ 2 / cfg.ρ₀

lemma alfvenSpeedSq_def (cfg : RectilinearConfig) :
    cfg.alfvenSpeedSq = cfg.B₂Pos ^ 2 / cfg.ρ₀ := rfl

theorem alfvenSpeedSq_nonneg (cfg : RectilinearConfig) : 0 ≤ cfg.alfvenSpeedSq :=
  div_nonneg (sq_nonneg cfg.B₂Pos) cfg.hρ₀.le

theorem alfvenSpeedSq_eq_B₂Neg (cfg : RectilinearConfig) :
    cfg.B₂Neg ^ 2 / cfg.ρ₀ = cfg.alfvenSpeedSq := by
  rw [cfg.B₂Neg_sq_eq, alfvenSpeedSq_def]

/-- Alfvén wave speed $\bar{c}_A = \sqrt{(\dot{B}_2^+)^2 / \dot{\rho}}$. -/
def alfvenSpeed (cfg : RectilinearConfig) : ℝ := Real.sqrt cfg.alfvenSpeedSq

lemma alfvenSpeed_def (cfg : RectilinearConfig) :
    cfg.alfvenSpeed = Real.sqrt cfg.alfvenSpeedSq := rfl

theorem alfvenSpeed_nonneg (cfg : RectilinearConfig) : 0 ≤ cfg.alfvenSpeed := Real.sqrt_nonneg _

@[simp]
theorem alfvenSpeed_sq (cfg : RectilinearConfig) : cfg.alfvenSpeed ^ 2 = cfg.alfvenSpeedSq :=
  Real.sq_sqrt cfg.alfvenSpeedSq_nonneg

/-- Squared magneto-acoustic speed $\bar{C}_B^2 = c^2 + \bar{c}_A^2$. -/
def magnetoAcousticSpeedSq (cfg : RectilinearConfig) : ℝ := cfg.c ^ 2 + cfg.alfvenSpeedSq

lemma magnetoAcousticSpeedSq_def (cfg : RectilinearConfig) :
    cfg.magnetoAcousticSpeedSq = cfg.c ^ 2 + cfg.alfvenSpeedSq := rfl

theorem magnetoAcousticSpeedSq_pos (cfg : RectilinearConfig) : 0 < cfg.magnetoAcousticSpeedSq :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos cfg.hc) cfg.alfvenSpeedSq_nonneg

/-- Magneto-acoustic speed $\bar{C}_B = \sqrt{c^2 + \bar{c}_A^2}$. -/
def magnetoAcousticSpeed (cfg : RectilinearConfig) : ℝ := Real.sqrt cfg.magnetoAcousticSpeedSq

lemma magnetoAcousticSpeed_def (cfg : RectilinearConfig) :
    cfg.magnetoAcousticSpeed = Real.sqrt cfg.magnetoAcousticSpeedSq := rfl

theorem magnetoAcousticSpeed_pos (cfg : RectilinearConfig) : 0 < cfg.magnetoAcousticSpeed :=
  Real.sqrt_pos.mpr cfg.magnetoAcousticSpeedSq_pos

@[simp]
theorem magnetoAcousticSpeed_sq (cfg : RectilinearConfig) :
    cfg.magnetoAcousticSpeed ^ 2 = cfg.magnetoAcousticSpeedSq :=
  Real.sq_sqrt cfg.magnetoAcousticSpeedSq_pos.le

/-- Magneto-acoustic Mach number $M_B = \dot{v}_1^+ / \bar{C}_B$. -/
def machNumberB (cfg : RectilinearConfig) : ℝ := cfg.v₁Pos / cfg.magnetoAcousticSpeed

lemma machNumberB_def (cfg : RectilinearConfig) :
    cfg.machNumberB = cfg.v₁Pos / cfg.magnetoAcousticSpeed := rfl

/-- Acoustic Euler Mach number $M = \dot{v}_1^+ / c$. -/
def eulerMachNumber (cfg : RectilinearConfig) : ℝ := cfg.v₁Pos / cfg.c

lemma eulerMachNumber_def (cfg : RectilinearConfig) :
    cfg.eulerMachNumber = cfg.v₁Pos / cfg.c := rfl

/-- Upper constant background velocity vector $(\dot{v}_1^+, 0, 0)$. -/
def upperVelVec (cfg : RectilinearConfig) : EuclideanSpace ℝ (Fin 3) := vec3 cfg.v₁Pos 0 0

lemma upperVelVec_def (cfg : RectilinearConfig) : cfg.upperVelVec = vec3 cfg.v₁Pos 0 0 := rfl
@[simp, grind =] lemma upperVelVec_zero (cfg : RectilinearConfig) :
    cfg.upperVelVec 0 = cfg.v₁Pos := rfl
@[simp, grind =] lemma upperVelVec_one (cfg : RectilinearConfig) : cfg.upperVelVec 1 = 0 := rfl
@[simp, grind =] lemma upperVelVec_two (cfg : RectilinearConfig) : cfg.upperVelVec 2 = 0 := rfl

/-- Lower constant background velocity vector $(\dot{v}_1^-, 0, 0)$. -/
def lowerVelVec (cfg : RectilinearConfig) : EuclideanSpace ℝ (Fin 3) := vec3 cfg.v₁Neg 0 0

lemma lowerVelVec_def (cfg : RectilinearConfig) : cfg.lowerVelVec = vec3 cfg.v₁Neg 0 0 := rfl
@[simp, grind =] lemma lowerVelVec_zero (cfg : RectilinearConfig) :
    cfg.lowerVelVec 0 = cfg.v₁Neg := rfl
@[simp, grind =] lemma lowerVelVec_one (cfg : RectilinearConfig) : cfg.lowerVelVec 1 = 0 := rfl
@[simp, grind =] lemma lowerVelVec_two (cfg : RectilinearConfig) : cfg.lowerVelVec 2 = 0 := rfl

/-- Upper constant transverse magnetic field vector $(0, \dot{B}_2^+, 0)$. -/
def upperMagVec (cfg : RectilinearConfig) : EuclideanSpace ℝ (Fin 3) := vec3 0 cfg.B₂Pos 0

lemma upperMagVec_def (cfg : RectilinearConfig) : cfg.upperMagVec = vec3 0 cfg.B₂Pos 0 := rfl
@[simp, grind =] lemma upperMagVec_zero (cfg : RectilinearConfig) : cfg.upperMagVec 0 = 0 := rfl
@[simp, grind =] lemma upperMagVec_one (cfg : RectilinearConfig) :
    cfg.upperMagVec 1 = cfg.B₂Pos := rfl
@[simp, grind =] lemma upperMagVec_two (cfg : RectilinearConfig) : cfg.upperMagVec 2 = 0 := rfl

/-- Lower constant transverse magnetic field vector $(0, \dot{B}_2^-, 0)$. -/
def lowerMagVec (cfg : RectilinearConfig) : EuclideanSpace ℝ (Fin 3) := vec3 0 cfg.B₂Neg 0

lemma lowerMagVec_def (cfg : RectilinearConfig) : cfg.lowerMagVec = vec3 0 cfg.B₂Neg 0 := rfl
@[simp, grind =] lemma lowerMagVec_zero (cfg : RectilinearConfig) : cfg.lowerMagVec 0 = 0 := rfl
@[simp, grind =] lemma lowerMagVec_one (cfg : RectilinearConfig) :
    cfg.lowerMagVec 1 = cfg.B₂Neg := rfl
@[simp, grind =] lemma lowerMagVec_two (cfg : RectilinearConfig) : cfg.lowerMagVec 2 = 0 := rfl

/-- Polytropic constructor building a `RectilinearConfig` from $\gamma \ge 1$, $\dot{\rho} > 0$,
velocity $\dot{v}_1^+$, and transverse magnetic components $|\dot{B}_2^+| = |\dot{B}_2^-|$. -/
def ofPolytropic (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ) (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀)
    (hB : |B₂Pos| = |B₂Neg|) : RectilinearConfig where
  ρ₀ := ρ₀
  hρ₀ := hρ₀
  c := soundSpeed (fun r ↦ r ^ γGas) ρ₀
  hc := soundSpeed_polytropic_pos hγ hρ₀
  v₁Pos := v₁Pos
  v₁Neg := -v₁Pos
  B₂Pos := B₂Pos
  B₂Neg := B₂Neg
  vel_sum_eq_zero := by exact add_neg_cancel v₁Pos
  abs_mag_eq := by exact hB

@[simp] lemma ofPolytropic_ρ₀ (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ) (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀)
    (hB : |B₂Pos| = |B₂Neg|) :
    (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).ρ₀ = ρ₀ := rfl
@[simp] lemma ofPolytropic_c (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ) (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀)
    (hB : |B₂Pos| = |B₂Neg|) :
    (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).c = soundSpeed (fun r ↦ r ^ γGas) ρ₀ := rfl
@[simp] lemma ofPolytropic_v₁Pos (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ) (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀)
    (hB : |B₂Pos| = |B₂Neg|) :
    (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).v₁Pos = v₁Pos := rfl
@[simp] lemma ofPolytropic_B₂Pos (γGas ρ₀ v₁Pos B₂Pos B₂Neg : ℝ) (hγ : 1 ≤ γGas) (hρ₀ : 0 < ρ₀)
    (hB : |B₂Pos| = |B₂Neg|) :
    (ofPolytropic γGas ρ₀ v₁Pos B₂Pos B₂Neg hγ hρ₀ hB).B₂Pos = B₂Pos := rfl

/-- The upper constant state of any `RectilinearConfig` is an exact stationary solution of the
compressible inviscid MHD system on $\Omega^+$. -/
theorem isClassicalMHDSolutionOn_upper (cfg : RectilinearConfig) (p : ℝ → ℝ) (I : Set ℝ) :
    IsClassicalMHDSolutionOn p I upperHalfSpace
      (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.upperMagVec) := by
  intro t _ x _
  refine ⟨cfg.hρ₀, by simp, ?_, ?_, by simp⟩
  · ext i; simp [tensorFluxDiv_def, spatialGrad_def]
  · ext i; fin_cases i <;> simp [spatialCurl_def]

/-- The lower constant state of any `RectilinearConfig` is an exact stationary solution of the
compressible inviscid MHD system on $\Omega^-$. -/
theorem isClassicalMHDSolutionOn_lower (cfg : RectilinearConfig) (p : ℝ → ℝ) (I : Set ℝ) :
    IsClassicalMHDSolutionOn p I lowerHalfSpace
      (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.lowerVelVec) (fun _ _ ↦ cfg.lowerMagVec) := by
  intro t _ x _
  refine ⟨cfg.hρ₀, by simp, ?_, ?_, by simp⟩
  · ext i; simp [tensorFluxDiv_def, spatialGrad_def]
  · ext i; fin_cases i <;> simp [spatialCurl_def]

/-- Every `RectilinearConfig` satisfies the Kelvin–Helmholtz jump conditions across $f = 0$. -/
theorem satisfiesKHBoundary (cfg : RectilinearConfig) (p : ℝ → ℝ) (t : ℝ) :
    SatisfiesKHBoundary p 0 t
      (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.ρ₀)
      (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.lowerVelVec)
      (fun _ _ ↦ cfg.upperMagVec) (fun _ _ ↦ cfg.lowerMagVec) := by
  intro x _
  have hnorm : ‖cfg.upperMagVec‖ ^ 2 = ‖cfg.lowerMagVec‖ ^ 2 := by
    rw [norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]; simp [cfg.B₂Neg_sq_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [frontNormal_zero, inner_eq_coord_sum]
  · simp [frontNormal_zero, inner_eq_coord_sum]
  · simp [hnorm]
  · simp [frontNormal_zero, inner_eq_coord_sum]
  · simp [frontNormal_zero, inner_eq_coord_sum]

/-- Nonzero transverse magnetic field strictly increases the magneto-acoustic wave speed above the
Euler sound speed: $c < \bar{C}_B$. -/
theorem c_lt_magnetoAcousticSpeed (cfg : RectilinearConfig) (hB : cfg.B₂Pos ≠ 0) :
    cfg.c < cfg.magnetoAcousticSpeed := by
  have hA : 0 < cfg.alfvenSpeedSq := div_pos (sq_pos_of_ne_zero hB) cfg.hρ₀
  rw [magnetoAcousticSpeed_def, ← Real.sqrt_sq cfg.hc.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hA)

/-- Nonzero transverse magnetic field strictly raises the supersonic stability velocity threshold
$\sqrt{2}\,c < \sqrt{2}\,\bar{C}_B$. -/
theorem sqrt_two_mul_c_lt_magnetoAcousticSpeed (cfg : RectilinearConfig) (hB : cfg.B₂Pos ≠ 0) :
    Real.sqrt 2 * cfg.c < Real.sqrt 2 * cfg.magnetoAcousticSpeed :=
  mul_lt_mul_of_pos_left (cfg.c_lt_magnetoAcousticSpeed hB) (Real.sqrt_pos.mpr zero_lt_two)

/-- Family of rectilinear configurations obtained by scaling the transverse magnetic field to $B_2$
while holding $(\dot{\rho}, c, \dot{v}_1^\pm)$ fixed. -/
def withMag (cfg : RectilinearConfig) (B₂ : ℝ) : RectilinearConfig where
  ρ₀ := cfg.ρ₀
  hρ₀ := by exact cfg.hρ₀
  c := cfg.c
  hc := by exact cfg.hc
  v₁Pos := cfg.v₁Pos
  v₁Neg := cfg.v₁Neg
  B₂Pos := B₂
  B₂Neg := B₂
  vel_sum_eq_zero := by exact cfg.vel_sum_eq_zero
  abs_mag_eq := by rfl

@[simp] lemma withMag_B₂Pos (cfg : RectilinearConfig) (B₂ : ℝ) : (cfg.withMag B₂).B₂Pos = B₂ := rfl

/-- Vanishing-magnetic-field limit $\bar{C}_B \to c$ as $\dot{B}_2 \to 0$. -/
theorem tendsto_magnetoAcousticSpeed_zero (cfg : RectilinearConfig) :
    Tendsto (fun B₂ : ℝ ↦ (cfg.withMag B₂).magnetoAcousticSpeed) (𝓝 0) (𝓝 cfg.c) := by
  have hcont : Continuous (fun B₂ : ℝ ↦ Real.sqrt (cfg.c ^ 2 + B₂ ^ 2 / cfg.ρ₀)) :=
    Real.continuous_sqrt.comp (continuous_const.add ((continuous_pow 2).div_const cfg.ρ₀))
  have h0 : Real.sqrt (cfg.c ^ 2 + (0 : ℝ) ^ 2 / cfg.ρ₀) = cfg.c := by
    simp [Real.sqrt_sq cfg.hc.le]
  have ht := hcont.continuousAt (x := (0 : ℝ)).tendsto
  rw [h0] at ht
  exact ht

/-- Vanishing-magnetic-field limit $M_B \to M$ as $\dot{B}_2 \to 0$. -/
theorem tendsto_machNumberB_zero (cfg : RectilinearConfig) :
    Tendsto (fun B₂ : ℝ ↦ (cfg.withMag B₂).machNumberB) (𝓝 0) (𝓝 cfg.eulerMachNumber) :=
  Tendsto.div tendsto_const_nhds cfg.tendsto_magnetoAcousticSpeed_zero cfg.hc.ne'

/-- When $\dot{B}_2^+ = 0$, the MHD stability threshold $M_B > \sqrt{2}$ coincides with the Euler
stability threshold $M > \sqrt{2}$. -/
theorem machNumberB_gt_sqrt_two_iff_of_B₂Pos_eq_zero (cfg : RectilinearConfig)
    (hB : cfg.B₂Pos = 0) :
    Real.sqrt 2 < cfg.machNumberB ↔ Real.sqrt 2 < cfg.eulerMachNumber := by
  have hspeed : cfg.magnetoAcousticSpeed = cfg.c := by
    simp [magnetoAcousticSpeed_def, magnetoAcousticSpeedSq_def, alfvenSpeedSq_def, hB,
      Real.sqrt_sq cfg.hc.le]
  rw [machNumberB_def, eulerMachNumber_def, hspeed]

/-- Orthogonality of upper background velocity and transverse magnetic field. -/
@[simp]
theorem inner_upperVelVec_upperMagVec (cfg : RectilinearConfig) :
    ⟪cfg.upperVelVec, cfg.upperMagVec⟫_ℝ = 0 := by
  rw [inner_eq_coord_sum]; simp

/-- Orthogonality of lower background velocity and transverse magnetic field. -/
@[simp]
theorem inner_lowerVelVec_lowerMagVec (cfg : RectilinearConfig) :
    ⟪cfg.lowerVelVec, cfg.lowerMagVec⟫_ℝ = 0 := by
  rw [inner_eq_coord_sum]; simp

/-- Both background velocities and magnetic fields have vanishing normal component and lie parallel
to the interface $\{x_3 = 0\}$. -/
theorem parallel_to_flatInterface (cfg : RectilinearConfig) :
    cfg.upperVelVec 2 = 0 ∧ cfg.lowerVelVec 2 = 0 ∧
      cfg.upperMagVec 2 = 0 ∧ cfg.lowerMagVec 2 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end RectilinearConfig

/-- Explicit polytropic rectilinear configuration that is Euler-supersonic ($M > \sqrt{2}$) yet
magneto-acoustically sub-critical ($M_B < \sqrt{2}$), confirming magnetic destabilization. -/
theorem exists_rectilinearConfig_eulerSupersonic_mhdSubsonic :
    ∃ cfg : RectilinearConfig,
      Real.sqrt 2 < cfg.eulerMachNumber ∧ cfg.machNumberB < Real.sqrt 2 := by
  let cfg := RectilinearConfig.ofPolytropic 1 1 2 (Real.sqrt 3) (Real.sqrt 3) le_rfl zero_lt_one rfl
  have hc1 : cfg.c = 1 := by simp [cfg, RectilinearConfig.ofPolytropic]
  refine ⟨cfg, ?_, ?_⟩
  · rw [RectilinearConfig.eulerMachNumber_def, hc1]
    have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hlt; simp [cfg, hlt]
  · have hcb : cfg.magnetoAcousticSpeed = 2 := by
      rw [RectilinearConfig.magnetoAcousticSpeed_def, RectilinearConfig.magnetoAcousticSpeedSq_def,
        RectilinearConfig.alfvenSpeedSq_def, hc1]
      simp only [cfg, RectilinearConfig.ofPolytropic_ρ₀, RectilinearConfig.ofPolytropic_B₂Pos,
        one_pow, div_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [RectilinearConfig.machNumberB_def, hcb]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp [cfg, h1]

/-! ### 4. Admissible Cutoff Function and Unconditional Existence -/

/-- Admissible smooth compactly supported cutoff function $\chi \in C_c^\infty(\mathbb{R})$
satisfying $0 \le \chi \le 1$, $\chi(s) = 1$ on $[-1, 1]$, $\chi(s) = 0$ for $|s| \ge 3$, and
$|\chi'(s)| \le 1$ everywhere. -/
def IsAdmissibleCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
    (∀ s, |s| ≤ 1 → χ s = 1) ∧ (∀ s, 3 ≤ |s| → χ s = 0) ∧ (∀ s, |deriv χ s| ≤ 1)

lemma isAdmissibleCutoff_def (χ : ℝ → ℝ) :
    IsAdmissibleCutoff χ ↔
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
        (∀ s, |s| ≤ 1 → χ s = 1) ∧ (∀ s, 3 ≤ |s| → χ s = 0) ∧ (∀ s, |deriv χ s| ≤ 1) := Iff.rfl

private lemma intervalIntegral_eq_zero_of_forall_eq_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ y ∈ Set.Icc a b, φ y = 0) : (∫ y in a..b, φ y) = 0 := by
  have heq : EqOn φ (fun _ ↦ (0 : ℝ)) (Set.uIcc a b) := by
    intro y hy; rw [Set.uIcc_of_le hab] at hy; exact hz y hy
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- Unconditional existence of an admissible smooth cutoff $\chi \in C_c^\infty(\mathbb{R})$
constructed by convolving a normalized `ContDiffBump` with the indicator of $[-2, 2]$. -/
theorem exists_isAdmissibleCutoff : ∃ χ : ℝ → ℝ, IsAdmissibleCutoff χ := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 5, 9 / 10, by norm_num, by norm_num⟩
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  have hb_cont : Continuous b := hb_smooth.continuous
  have hb_zero : ∀ y : ℝ, 1 ≤ |y| → b y = 0 := fun y hy ↦ by
    apply b.zero_of_le_dist; simp only [Real.dist_eq, sub_zero, b]; linarith
  let I : ℝ := ∫ y in (-1 : ℝ)..1, b y
  have hI_ge : 6 / 5 ≤ I := by
    have h1 : IntervalIntegrable b volume (-1) (-3 / 5) := hb_cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable b volume (-3 / 5) (3 / 5) := hb_cont.intervalIntegrable _ _
    have h3 : IntervalIntegrable b volume (3 / 5) 1 := hb_cont.intervalIntegrable _ _
    have hsplit : I = (∫ y in (-1 : ℝ)..(-3 / 5), b y) +
        (∫ y in (-3 / 5 : ℝ)..(3 / 5), b y) + (∫ y in (3 / 5 : ℝ)..1, b y) := by
      change (∫ y in (-1 : ℝ)..1, b y) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hp1 : 0 ≤ ∫ y in (-1 : ℝ)..(-3 / 5), b y :=
      intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ b.nonneg
    have hp3 : 0 ≤ ∫ y in (3 / 5 : ℝ)..1, b y :=
      intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ b.nonneg
    have hmid : (∫ y in (-3 / 5 : ℝ)..(3 / 5), b y) = 6 / 5 := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Set.uIcc (-3 / 5) (3 / 5)) := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (-3 / 5 : ℝ) ≤ 3 / 5)] at hy
        apply b.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨by dsimp [b]; linarith [hy.1], by dsimp [b]; linarith [hy.2]⟩
      rw [intervalIntegral.integral_congr heq]; norm_num
    linarith
  have hI_pos : 0 < I := by linarith
  let φ : ℝ → ℝ := fun y ↦ b y / I
  have hφ_smooth : ContDiff ℝ ∞ φ := hb_smooth.div_const I
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦ div_nonneg b.nonneg hI_pos.le
  have hφ_le_one : ∀ y, φ y ≤ 1 := fun y ↦ (div_le_one hI_pos).mpr (b.le_one.trans (by linarith))
  have hφ_zero : ∀ y, 1 ≤ |y| → φ y = 0 := fun y hy ↦ by simp [φ, hb_zero y hy]
  have hφ_int : (∫ y in (-1 : ℝ)..1, φ y) = 1 := by
    simp only [φ, div_eq_mul_inv, intervalIntegral.integral_mul_const]
    exact mul_inv_cancel₀ hI_pos.ne'
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, φ y
  have hF_deriv : ∀ x, HasDerivAt F (φ x) x :=
    fun x ↦ (hφ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hF_deriv x).differentiableAt, ?_⟩
    rwa [show deriv F = φ from funext fun x ↦ (hF_deriv x).deriv]
  let χ : ℝ → ℝ := fun s ↦ ∫ y in (s - 2)..(s + 2), φ y
  have hχ_eq_F : ∀ s, χ s = F (s + 2) - F (s - 2) := fun s ↦ by
    have h1 : IntervalIntegrable φ volume (s - 2) 0 := hφ_cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable φ volume 0 (s + 2) := hφ_cont.intervalIntegrable _ _
    have hadj := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    rw [intervalIntegral.integral_symm (0 : ℝ) (s - 2)] at hadj
    change (∫ y in (s - 2)..(s + 2), φ y) =
      (∫ y in (0 : ℝ)..(s + 2), φ y) - ∫ y in (0 : ℝ)..(s - 2), φ y
    linarith
  have hχ_smooth : ContDiff ℝ ∞ χ := by
    rw [show χ = fun s ↦ F (s + 2) - F (s - 2) from funext hχ_eq_F]
    exact (hF_smooth.comp (contDiff_id.add contDiff_const)).sub
      (hF_smooth.comp (contDiff_id.sub contDiff_const))
  have hχ_zero : ∀ s, 3 ≤ |s| → χ s = 0 := fun s hs ↦
    intervalIntegral_eq_zero_of_forall_eq_zero (by linarith) fun y hy ↦ hφ_zero y <| by
      rcases le_abs.mp hs with hs1 | hs2
      · exact le_abs.mpr (Or.inl (by linarith [hy.1]))
      · exact le_abs.mpr (Or.inr (by linarith [hy.2]))
  have hχ_one : ∀ s, |s| ≤ 1 → χ s = 1 := fun s hs ↦ by
    obtain ⟨hsL, hsR⟩ := abs_le.mp hs
    have h1 : IntervalIntegrable φ volume (s - 2) (-1) := hφ_cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable φ volume (-1) 1 := hφ_cont.intervalIntegrable _ _
    have h3 : IntervalIntegrable φ volume 1 (s + 2) := hφ_cont.intervalIntegrable _ _
    have hsp : χ s = (∫ y in (s - 2)..(-1), φ y) + (∫ y in (-1 : ℝ)..1, φ y) +
        (∫ y in (1 : ℝ)..(s + 2), φ y) := by
      change (∫ y in (s - 2)..(s + 2), φ y) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hzL : (∫ y in (s - 2)..(-1), φ y) = 0 :=
      intervalIntegral_eq_zero_of_forall_eq_zero (by linarith) fun y hy ↦
        hφ_zero y (le_abs.mpr (Or.inr (by linarith [hy.2])))
    have hzR : (∫ y in (1 : ℝ)..(s + 2), φ y) = 0 :=
      intervalIntegral_eq_zero_of_forall_eq_zero (by linarith) fun y hy ↦
        hφ_zero y (le_abs.mpr (Or.inl hy.1))
    rw [hsp, hzL, hzR, hφ_int]; ring
  have hχ_bounds : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s ↦ by
    refine ⟨intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ hφ_nonneg y, ?_⟩
    let A := min (s - 2) (-1); let B := max (s + 2) 1
    have hA1 : A ≤ -1 := min_le_right _ _; have h1B : 1 ≤ B := le_max_right _ _
    have hAs : A ≤ s - 2 := min_le_left _ _; have hsB : s + 2 ≤ B := le_max_left _ _
    have hint_AB : (∫ y in A..B, φ y) = 1 := by
      have hi1 : IntervalIntegrable φ volume A (-1) := hφ_cont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable φ volume (-1) 1 := hφ_cont.intervalIntegrable _ _
      have hi3 : IntervalIntegrable φ volume 1 B := hφ_cont.intervalIntegrable _ _
      have hz1 : (∫ y in A..(-1), φ y) = 0 :=
        intervalIntegral_eq_zero_of_forall_eq_zero hA1 fun y hy ↦
          hφ_zero y (le_abs.mpr (Or.inr (by linarith [hy.2])))
      have hz3 : (∫ y in (1 : ℝ)..B, φ y) = 0 :=
        intervalIntegral_eq_zero_of_forall_eq_zero h1B fun y hy ↦
          hφ_zero y (le_abs.mpr (Or.inl hy.1))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, hz3, hφ_int]; ring
    have hsp2 : (∫ y in A..B, φ y) = (∫ y in A..(s - 2), φ y) + χ s +
        (∫ y in (s + 2)..B, φ y) := by
      have hj1 : IntervalIntegrable φ volume A (s - 2) := hφ_cont.intervalIntegrable _ _
      have hj2 : IntervalIntegrable φ volume (s - 2) (s + 2) := hφ_cont.intervalIntegrable _ _
      have hj3 : IntervalIntegrable φ volume (s + 2) B := hφ_cont.intervalIntegrable _ _
      change (∫ y in A..B, φ y) = (∫ y in A..(s - 2), φ y) +
        (∫ y in (s - 2)..(s + 2), φ y) + (∫ y in (s + 2)..B, φ y)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hj1.trans hj2) hj3,
        ← intervalIntegral.integral_add_adjacent_intervals hj1 hj2]
    have hp1 : 0 ≤ ∫ y in A..(s - 2), φ y :=
      intervalIntegral.integral_nonneg hAs fun y _ ↦ hφ_nonneg y
    have hp3 : 0 ≤ ∫ y in (s + 2)..B, φ y :=
      intervalIntegral.integral_nonneg hsB fun y _ ↦ hφ_nonneg y
    linarith
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun s hs ↦ ?_
    apply hχ_zero s; by_contra hlt; push Not at hlt; exact hs (abs_le.mp hlt.le)
  have hχ_deriv : ∀ s, |deriv χ s| ≤ 1 := fun s ↦ by
    have hd : HasDerivAt χ (φ (s + 2) - φ (s - 2)) s := by
      rw [show χ = fun u ↦ F (u + 2) - F (u - 2) from funext hχ_eq_F]
      have hd1 : HasDerivAt (fun u : ℝ ↦ F (u + 2)) (φ (s + 2)) s := by
        simpa [Function.comp_def] using (hF_deriv (s + 2)).scomp s ((hasDerivAt_id s).add_const 2)
      have hd2 : HasDerivAt (fun u : ℝ ↦ F (u - 2)) (φ (s - 2)) s := by
        simpa [Function.comp_def] using (hF_deriv (s - 2)).scomp s ((hasDerivAt_id s).sub_const 2)
      exact hd1.sub hd2
    rw [hd.deriv, abs_le]
    exact ⟨by linarith [hφ_nonneg (s + 2), hφ_le_one (s - 2)],
      by linarith [hφ_le_one (s + 2), hφ_nonneg (s - 2)]⟩
  exact ⟨χ, hχ_smooth, hχ_supp, hχ_bounds, hχ_one, hχ_zero, hχ_deriv⟩

end Papers.arxiv_2504_18303
