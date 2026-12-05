module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Riemannian curvature of gaussian distribution in dual
   coordinate system", arXiv:2507.08141v1, https://arxiv.org/abs/2507.08141. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_08141/README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Gaussian Statistical Manifold, Coordinate Charts, and Score Basis

This module formalizes Section 2.1 and Section 2.2 of `arXiv:2507.08141`, establishing the
univariate Gaussian statistical model on canonical `Mathlib` probability measures
(`ProbabilityTheory.gaussianReal` and `ProbabilityTheory.gaussianPDFReal`), the natural parameter
domain `Θ = {(μ, σ) ∈ ℝ² | 0 < σ}` and dual expectation domain `Ξ = {(ξ₁, ξ₂) ∈ ℝ² | ξ₁² < ξ₂}`,
the smooth coordinate diffeomorphism `ξ(μ, σ) = (μ, μ² + σ²)`, its Jacobian and inverse Jacobian
matrices, the log-likelihood and natural score basis, the quadratic polynomial representation of
the score tangent space, zero-mean score and König--Huygens second-moment identities, and both the
repaired chain-rule formula and compiled literal refutation for the dual score basis.

## Main declarations

- `Papers.arxiv_2507_08141.thetaDomain`, `Papers.arxiv_2507_08141.dualDomain`: open parameter
  domains in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2507_08141.gaussianDensity`, `Papers.arxiv_2507_08141.gaussianMeasure`,
  `Papers.arxiv_2507_08141.gaussianModelSet`, `Papers.arxiv_2507_08141.thetaChartEquiv`:
  Gaussian probability family and natural coordinate bijection.
- `Papers.arxiv_2507_08141.thetaToDual`, `Papers.arxiv_2507_08141.dualToTheta`,
  `Papers.arxiv_2507_08141.dualCoordDiffeomorph`, `Papers.arxiv_2507_08141.dualChartEquiv`:
  smooth diffeomorphism between natural coordinates `(μ, σ)` and dual coordinates `(μ, μ² + σ²)`.
- `Papers.arxiv_2507_08141.jacobianThetaToDual`,
  `Papers.arxiv_2507_08141.invJacobianDualToTheta`,
  `Papers.arxiv_2507_08141.toMatrix_fderiv_thetaToDual`,
  `Papers.arxiv_2507_08141.toMatrix_fderiv_dualToTheta`: Fréchet Jacobian matrices and
  determinants.
- `Papers.arxiv_2507_08141.gaussianLogLikelihood`,
  `Papers.arxiv_2507_08141.partialThetaLogLikelihood`,
  `Papers.arxiv_2507_08141.scorePolynomial`: log-likelihood, natural score basis, and degree-at-
  most-two polynomial representation.
- `Papers.arxiv_2507_08141.integral_partialThetaLogLikelihood_eq_zero`,
  `Papers.arxiv_2507_08141.integral_sq_gaussianMeasure`,
  `Papers.arxiv_2507_08141.integral_quadratic_gaussianMeasure_eq_zero_iff`: expectation and
  König--Huygens variance identities.
- `Papers.arxiv_2507_08141.partialDualLogLikelihood`,
  `Papers.arxiv_2507_08141.partialDualLogLikelihood_zero`,
  `Papers.arxiv_2507_08141.partialDualLogLikelihood_one`,
  `Papers.arxiv_2507_08141.not_literal_dualScoreBasis`: dual score basis and refutation of the
  untransposed Jacobian expression in `Manuscript.tex` lines 468--475.

## Source correspondence

- `Manuscript.tex`, Definition 1 (lines 279--288), Eq. (1) (lines 303--313), Remark 1
  (lines 315--334), Section 2.2 polynomial representation (lines 348--372), Remark 2 Eq. (2) and
  Jacobian matrices (lines 374--452), and Theorem 1 (lines 468--513) of `arXiv:2507.08141v1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix NNReal Real Topology

namespace Papers.arxiv_2507_08141

/-! ### Two-dimensional Euclidean coordinate helpers and open parameter domains -/

/-- Coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin 2)` with codomain `ℝ`. -/
private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem coordCLM_apply (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i y = y i := by
  rfl

/-- Construct a vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)` from its two real coordinates. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (a b : ℝ) :
    vec2 a b = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := by
  rfl

@[simp]
theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by
  rfl

@[simp]
theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  rfl

@[simp]
theorem vec2_eta (v : EuclideanSpace ℝ (Fin 2)) : vec2 (v 0) (v 1) = v := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Addition of `vec2` pairs is coordinatewise. -/
theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 (a₁ + a₂) (b₁ + b₂) = vec2 a₁ b₁ + vec2 a₂ b₂ := by
  ext i
  fin_cases i
  · simp
  · simp

/-- Scalar multiplication of `vec2` pairs is coordinatewise. -/
theorem vec2_smul (c a b : ℝ) :
    vec2 (c * a) (c * b) = c • vec2 a b := by
  ext i
  fin_cases i
  · simp
  · simp

/-- Smoothness characterization of maps into `EuclideanSpace ℝ (Fin 2)` via `vec2`. -/
private theorem contDiffAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ vec2 (f y) (g y)) x := by
  have heq : (fun y ↦ vec2 (f y) (g y)) =
      fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y
    ext i
    fin_cases i
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single]
  rw [heq]
  exact (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

/-- Fréchet derivative of `y ↦ vec2 (f y) (g y)` from component `HasFDerivAt` hypotheses. -/
private theorem hasFDerivAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ vec2 (f y) (g y))
      (f'.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        g'.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
  have heq : (fun y ↦ vec2 (f y) (g y)) =
      fun y ↦ f y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y
    ext i
    fin_cases i
    · simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single]
  rw [heq]
  exact (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

/-- Natural Gaussian parameter open half-plane `Θ = {(μ, σ) ∈ ℝ² | 0 < σ}`. -/
def thetaDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 1},
    isOpen_lt continuous_const (coordCLM 1).continuous⟩

@[simp]
theorem mem_thetaDomain {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ thetaDomain ↔ 0 < θ 1 := by
  rfl

/-- Dual Gaussian expectation parameter open domain `Ξ = {(ξ₁, ξ₂) ∈ ℝ² | ξ₁² < ξ₂}`. -/
def dualDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{ξ : EuclideanSpace ℝ (Fin 2) | (ξ 0) ^ 2 < ξ 1},
    isOpen_lt ((coordCLM 0).continuous.pow 2) (coordCLM 1).continuous⟩

@[simp]
theorem mem_dualDomain {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ dualDomain ↔ (ξ 0) ^ 2 < ξ 1 := by
  rfl

/-- Standard normal parameter point `(0, 1)` in `thetaDomain`. -/
def standardGaussianTheta : thetaDomain :=
  ⟨vec2 0 1, by simp⟩

/-- Underlying vector `(0, 1)` of `standardGaussianTheta`. -/
@[simp]
theorem standardGaussianTheta_coe : standardGaussianTheta.1 = vec2 0 1 := by
  rfl

/-- Non-centered normal parameter point `(1, 1)` in `thetaDomain` with `μ = 1` and `σ = 1`. -/
def shiftedGaussianTheta : thetaDomain :=
  ⟨vec2 1 1, by simp⟩

/-- Underlying vector `(1, 1)` of `shiftedGaussianTheta`. -/
@[simp]
theorem shiftedGaussianTheta_coe : shiftedGaussianTheta.1 = vec2 1 1 := by
  rfl

/-- Standard normal dual parameter point `(0, 1)` in `dualDomain`. -/
def standardGaussianDual : dualDomain :=
  ⟨vec2 0 1, by norm_num [mem_dualDomain]⟩

/-- Underlying vector `(0, 1)` of `standardGaussianDual`. -/
@[simp]
theorem standardGaussianDual_coe : standardGaussianDual.1 = vec2 0 1 := by
  rfl

/-- Non-centered normal dual parameter point `(1, 2)` in `dualDomain` corresponding to `(1, 1)`. -/
def shiftedGaussianDual : dualDomain :=
  ⟨vec2 1 2, by norm_num [mem_dualDomain]⟩

/-- Underlying vector `(1, 2)` of `shiftedGaussianDual`. -/
@[simp]
theorem shiftedGaussianDual_coe : shiftedGaussianDual.1 = vec2 1 2 := by
  rfl

/-! ### Gaussian statistical family and coordinate bijections -/

/-- Nonnegative variance `σ² : ℝ≥0` associated with standard deviation parameter `σ : ℝ`. -/
def varNNReal (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
theorem coe_varNNReal (σ : ℝ) : (varNNReal σ : ℝ) = σ ^ 2 := by
  rfl

theorem varNNReal_ne_zero {σ : ℝ} (hσ : 0 < σ) : varNNReal σ ≠ 0 := by
  intro hv
  have hsq : σ ^ 2 = 0 := by
    simpa using congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) hv
  exact pow_ne_zero 2 hσ.ne' hsq

/-- Univariate Gaussian probability density function parameterized by mean `μ` and standard
deviation `σ`, built from `ProbabilityTheory.gaussianPDFReal`. -/
def gaussianDensity (μ σ x : ℝ) : ℝ :=
  gaussianPDFReal μ (varNNReal σ) x

/-- Definitional unfolding of `gaussianDensity`. -/
theorem gaussianDensity_def (μ σ x : ℝ) :
    gaussianDensity μ σ x = gaussianPDFReal μ (varNNReal σ) x := by
  rfl

/-- Explicit exponential density formula `(√(2π) σ)⁻¹ exp(-(x - μ)² / (2 σ²))` for `0 < σ`. -/
theorem gaussianDensity_eq {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianDensity μ σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianDensity_def, gaussianPDFReal]
  rw [coe_varNNReal]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul hpi (σ ^ 2), Real.sqrt_sq hσ.le]

/-- Strict positivity of `gaussianDensity μ σ x` for `0 < σ`. -/
theorem gaussianDensity_pos {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < gaussianDensity μ σ x := by
  rw [gaussianDensity_def]
  exact gaussianPDFReal_pos μ (varNNReal σ) x (varNNReal_ne_zero hσ)

/-- Univariate Gaussian probability measure on `ℝ` with mean `μ` and standard deviation `σ`,
built from `ProbabilityTheory.gaussianReal`. -/
def gaussianMeasure (μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (varNNReal σ)

/-- Definitional unfolding of `gaussianMeasure`. -/
theorem gaussianMeasure_def (μ σ : ℝ) :
    gaussianMeasure μ σ = gaussianReal μ (varNNReal σ) := by
  rfl

/-- Every `gaussianMeasure μ σ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussianMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (gaussianMeasure μ σ) := by
  rw [gaussianMeasure_def]
  infer_instance

/-- Injectivity of the Gaussian measure parametrization `(μ, σ) ↦ N(μ, σ²)` on `thetaDomain`. -/
theorem injOn_gaussianMeasure_thetaDomain :
    InjOn (fun θ : EuclideanSpace ℝ (Fin 2) ↦ gaussianMeasure (θ 0) (θ 1)) thetaDomain := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  dsimp only at heq
  rw [gaussianMeasure_def, gaussianMeasure_def, gaussianReal_ext_iff] at heq
  rcases heq with ⟨h0, hv⟩
  have hsq : (θ₁ 1) ^ 2 = (θ₂ 1) ^ 2 := by
    simpa using congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) hv
  have h1 : θ₁ 1 = θ₂ 1 := by
    have hpos₁ : 0 ≤ θ₁ 1 := (mem_thetaDomain.mp hθ₁).le
    have hpos₂ : 0 ≤ θ₂ 1 := (mem_thetaDomain.mp hθ₂).le
    rwa [sq_eq_sq₀ hpos₁ hpos₂] at hsq
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The Gaussian statistical model `S = {N(μ, σ²) | (μ, σ) ∈ Θ}` as a subset of `Measure ℝ`. -/
def gaussianModelSet : Set (Measure ℝ) :=
  (fun θ : EuclideanSpace ℝ (Fin 2) ↦ gaussianMeasure (θ 0) (θ 1)) '' thetaDomain

/-- Nonemptiness of `gaussianModelSet`, witnessed by the shifted normal law `N(1, 1)`. -/
theorem gaussianModelSet_nonempty : gaussianModelSet.Nonempty :=
  ⟨gaussianMeasure 1 1, vec2 1 1, shiftedGaussianTheta.2, rfl⟩

/-- Natural coordinate bijection `φ : S ≃ Θ` mapping each Gaussian probability measure in
`gaussianModelSet` to its unique `(μ, σ) ∈ thetaDomain`. -/
def thetaChartEquiv : ↥gaussianModelSet ≃ thetaDomain :=
  (Equiv.Set.imageOfInjOn
    (fun θ : EuclideanSpace ℝ (Fin 2) ↦ gaussianMeasure (θ 0) (θ 1))
    (thetaDomain : Set (EuclideanSpace ℝ (Fin 2)))
    injOn_gaussianMeasure_thetaDomain).symm

@[simp]
theorem thetaChartEquiv_symm_apply (θ : thetaDomain) :
    (thetaChartEquiv.symm θ : Measure ℝ) = gaussianMeasure (θ.1 0) (θ.1 1) := by
  rfl

/-! ### Dual coordinate diffeomorphism `ξ = (μ, μ² + σ²)` and Jacobian matrices -/

/-- Forward coordinate map `θ = (μ, σ) ↦ ξ = (μ, μ² + σ²)` on `EuclideanSpace ℝ (Fin 2)`. -/
def thetaToDual (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (θ 0) ((θ 0) ^ 2 + (θ 1) ^ 2)

/-- Definitional unfolding of `thetaToDual`. -/
theorem thetaToDual_def (θ : EuclideanSpace ℝ (Fin 2)) :
    thetaToDual θ = vec2 (θ 0) ((θ 0) ^ 2 + (θ 1) ^ 2) := by
  rfl

@[simp]
theorem thetaToDual_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    thetaToDual θ 0 = θ 0 := by
  rfl

@[simp]
theorem thetaToDual_one (θ : EuclideanSpace ℝ (Fin 2)) :
    thetaToDual θ 1 = (θ 0) ^ 2 + (θ 1) ^ 2 := by
  rfl

/-- Inverse coordinate map `ξ = (ξ₁, ξ₂) ↦ θ = (ξ₁, √(ξ₂ - ξ₁²))` on `EuclideanSpace ℝ (Fin 2)`. -/
def dualToTheta (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (ξ 0) (Real.sqrt (ξ 1 - (ξ 0) ^ 2))

/-- Definitional unfolding of `dualToTheta`. -/
theorem dualToTheta_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    dualToTheta ξ = vec2 (ξ 0) (Real.sqrt (ξ 1 - (ξ 0) ^ 2)) := by
  rfl

@[simp]
theorem dualToTheta_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    dualToTheta ξ 0 = ξ 0 := by
  rfl

@[simp]
theorem dualToTheta_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    dualToTheta ξ 1 = Real.sqrt (ξ 1 - (ξ 0) ^ 2) := by
  rfl

/-- `thetaToDual` maps `thetaDomain` into `dualDomain`. -/
theorem thetaToDual_mem_dualDomain {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaDomain) :
    thetaToDual θ ∈ dualDomain := by
  rw [mem_dualDomain, thetaToDual_zero, thetaToDual_one]
  have hpos : 0 < (θ 1) ^ 2 := sq_pos_of_pos (mem_thetaDomain.mp hθ)
  linarith

/-- `dualToTheta` maps `dualDomain` into `thetaDomain`. -/
theorem dualToTheta_mem_thetaDomain {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ dualDomain) :
    dualToTheta ξ ∈ thetaDomain := by
  rw [mem_thetaDomain, dualToTheta_one]
  apply Real.sqrt_pos.mpr
  have hlt : (ξ 0) ^ 2 < ξ 1 := mem_dualDomain.mp hξ
  linarith

/-- `dualToTheta` is a left inverse to `thetaToDual` on `thetaDomain`. -/
@[simp]
theorem dualToTheta_thetaToDual {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaDomain) :
    dualToTheta (thetaToDual θ) = θ := by
  have hσ : 0 ≤ θ 1 := (mem_thetaDomain.mp hθ).le
  ext i
  fin_cases i
  · change dualToTheta (thetaToDual θ) 0 = θ 0
    rw [dualToTheta_zero, thetaToDual_zero]
  · change dualToTheta (thetaToDual θ) 1 = θ 1
    rw [dualToTheta_one, thetaToDual_one, thetaToDual_zero, add_sub_cancel_left]
    exact Real.sqrt_sq hσ

/-- `thetaToDual` is a right inverse to `dualToTheta` on `dualDomain`. -/
@[simp]
theorem thetaToDual_dualToTheta {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ dualDomain) :
    thetaToDual (dualToTheta ξ) = ξ := by
  have hsub : 0 ≤ ξ 1 - (ξ 0) ^ 2 := sub_nonneg.mpr (mem_dualDomain.mp hξ).le
  ext i
  fin_cases i
  · change thetaToDual (dualToTheta ξ) 0 = ξ 0
    rw [thetaToDual_zero, dualToTheta_zero]
  · change thetaToDual (dualToTheta ξ) 1 = ξ 1
    rw [thetaToDual_one, dualToTheta_zero, dualToTheta_one, Real.sq_sqrt hsub]
    ring

/-- Global smoothness of `thetaToDual` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_thetaToDual : ContDiff ℝ ∞ thetaToDual := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  have h0 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) θ :=
    (coordCLM 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) θ :=
    (coordCLM 1).contDiff.contDiffAt
  exact contDiffAt_vec2 h0 ((h0.pow 2).add (h1.pow 2))

/-- Smoothness of `dualToTheta` on the open parabolic domain `dualDomain`. -/
theorem contDiffOn_dualToTheta : ContDiffOn ℝ ∞ dualToTheta dualDomain := by
  intro ξ hξ
  have hsub_ne : ξ 1 - (ξ 0) ^ 2 ≠ 0 := (sub_pos.mpr (mem_dualDomain.mp hξ)).ne'
  have h0 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ξ :=
    (coordCLM 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ξ :=
    (coordCLM 1).contDiff.contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (y 1 - (y 0) ^ 2)) ξ :=
    (Real.contDiffAt_sqrt hsub_ne).comp ξ (h1.sub (h0.pow 2))
  exact (contDiffAt_vec2 h0 hsqrt).contDiffWithinAt

/-- Smooth diffeomorphism `Θ ≃ₘ^∞ Ξ` between the natural Gaussian parameter manifold `thetaDomain`
and the dual expectation parameter manifold `dualDomain`. -/
def dualCoordDiffeomorph :
    thetaDomain ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ dualDomain where
  toFun θ := ⟨thetaToDual θ.1, thetaToDual_mem_dualDomain θ.2⟩
  invFun ξ := ⟨dualToTheta ξ.1, dualToTheta_mem_thetaDomain ξ.2⟩
  left_inv θ := Subtype.ext (dualToTheta_thetaToDual θ.2)
  right_inv ξ := Subtype.ext (thetaToDual_dualToTheta ξ.2)
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff dualDomain]
    exact contDiff_thetaToDual.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff thetaDomain]
    intro ξ
    have hcd : ContDiffAt ℝ ∞ dualToTheta ξ.1 :=
      contDiffOn_dualToTheta.contDiffAt (dualDomain.isOpen.mem_nhds ξ.2)
    exact hcd.contMDiffAt.comp ξ contMDiff_subtype_val.contMDiffAt

@[simp]
theorem dualCoordDiffeomorph_coe (θ : thetaDomain) :
    (dualCoordDiffeomorph θ : EuclideanSpace ℝ (Fin 2)) = thetaToDual θ.1 := by
  rfl

@[simp]
theorem dualCoordDiffeomorph_symm_coe (ξ : dualDomain) :
    (dualCoordDiffeomorph.symm ξ : EuclideanSpace ℝ (Fin 2)) = dualToTheta ξ.1 := by
  rfl

/-- Concrete evaluation of `dualCoordDiffeomorph` on the non-centered witness `(1, 1) ↦ (1, 2)`. -/
@[simp]
theorem dualCoordDiffeomorph_shiftedGaussianTheta :
    dualCoordDiffeomorph shiftedGaussianTheta = shiftedGaussianDual := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (dualCoordDiffeomorph shiftedGaussianTheta : EuclideanSpace ℝ (Fin 2)) 0 =
      (shiftedGaussianDual : EuclideanSpace ℝ (Fin 2)) 0
    rw [dualCoordDiffeomorph_coe]
    norm_num [shiftedGaussianTheta, shiftedGaussianDual, thetaToDual, vec2_zero]
  · change (dualCoordDiffeomorph shiftedGaussianTheta : EuclideanSpace ℝ (Fin 2)) 1 =
      (shiftedGaussianDual : EuclideanSpace ℝ (Fin 2)) 1
    rw [dualCoordDiffeomorph_coe]
    norm_num [shiftedGaussianTheta, shiftedGaussianDual, thetaToDual, vec2_zero, vec2_one]

/-- Dual coordinate bijection `ψ : S ≃ Ξ` on the Gaussian statistical family `gaussianModelSet`. -/
def dualChartEquiv : ↥gaussianModelSet ≃ dualDomain :=
  thetaChartEquiv.trans dualCoordDiffeomorph.toEquiv

/-- Coordinate transition formulas `ξ = (ψ ∘ φ⁻¹)(θ)` and `θ = (φ ∘ ψ⁻¹)(ξ)` between the natural
chart `thetaChartEquiv` and dual chart `dualChartEquiv`. -/
theorem dualChartEquiv_transition (θ : thetaDomain) (ξ : dualDomain) :
    dualChartEquiv (thetaChartEquiv.symm θ) = dualCoordDiffeomorph θ ∧
      thetaChartEquiv (dualChartEquiv.symm ξ) = dualCoordDiffeomorph.symm ξ := by
  constructor
  · simp [dualChartEquiv]
  · simp [dualChartEquiv]

/-- Partial homeomorphism realizing the coordinate transition `thetaToDual` from the open subset
`thetaDomain` onto `dualDomain` inside `EuclideanSpace ℝ (Fin 2)`. -/
def dualTransitionPartialHomeomorph :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun := thetaToDual
  invFun := dualToTheta
  source := thetaDomain
  target := dualDomain
  map_source' _ hθ := thetaToDual_mem_dualDomain hθ
  map_target' _ hξ := dualToTheta_mem_thetaDomain hξ
  left_inv' _ hθ := dualToTheta_thetaToDual hθ
  right_inv' _ hξ := thetaToDual_dualToTheta hξ
  open_source := thetaDomain.isOpen
  open_target := dualDomain.isOpen
  continuousOn_toFun := contDiff_thetaToDual.continuous.continuousOn
  continuousOn_invFun := contDiffOn_dualToTheta.continuousOn

/-- Jacobian matrix `J_M(μ, σ) = [[1, 0], [2μ, 2σ]]` of `thetaToDual` at `(μ, σ)`. -/
def jacobianThetaToDual (μ σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![2 * μ, 2 * σ]]

/-- Definitional unfolding of `jacobianThetaToDual`. -/
theorem jacobianThetaToDual_def (μ σ : ℝ) :
    jacobianThetaToDual μ σ = Matrix.of ![![1, 0], ![2 * μ, 2 * σ]] := by
  rfl

@[simp]
theorem jacobianThetaToDual_zero_zero (μ σ : ℝ) : jacobianThetaToDual μ σ 0 0 = 1 := by
  rfl

@[simp]
theorem jacobianThetaToDual_zero_one (μ σ : ℝ) : jacobianThetaToDual μ σ 0 1 = 0 := by
  rfl

@[simp]
theorem jacobianThetaToDual_one_zero (μ σ : ℝ) : jacobianThetaToDual μ σ 1 0 = 2 * μ := by
  rfl

@[simp]
theorem jacobianThetaToDual_one_one (μ σ : ℝ) : jacobianThetaToDual μ σ 1 1 = 2 * σ := by
  rfl

/-- The Jacobian determinant of `thetaToDual` at `(μ, σ)` equals `2 σ`. -/
@[simp]
theorem det_jacobianThetaToDual (μ σ : ℝ) :
    (jacobianThetaToDual μ σ).det = 2 * σ := by
  rw [Matrix.det_fin_two]
  simp

/-- Nonvanishing of `det (jacobianThetaToDual μ σ)` for `0 < σ`. -/
theorem det_jacobianThetaToDual_ne_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (jacobianThetaToDual μ σ).det ≠ 0 := by
  rw [det_jacobianThetaToDual]
  linarith

/-- Inverse Jacobian matrix `B̄ = J_M⁻¹ = [[1, 0], [-μ/σ, 1/(2σ)]]` of the dual-to-natural
coordinate transition. -/
def invJacobianDualToTheta (μ σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-μ / σ, 1 / (2 * σ)]]

/-- Definitional unfolding of `invJacobianDualToTheta`. -/
theorem invJacobianDualToTheta_def (μ σ : ℝ) :
    invJacobianDualToTheta μ σ = Matrix.of ![![1, 0], ![-μ / σ, 1 / (2 * σ)]] := by
  rfl

@[simp]
theorem invJacobianDualToTheta_zero_zero (μ σ : ℝ) : invJacobianDualToTheta μ σ 0 0 = 1 := by
  rfl

@[simp]
theorem invJacobianDualToTheta_zero_one (μ σ : ℝ) : invJacobianDualToTheta μ σ 0 1 = 0 := by
  rfl

@[simp]
theorem invJacobianDualToTheta_one_zero (μ σ : ℝ) :
    invJacobianDualToTheta μ σ 1 0 = -μ / σ := by
  rfl

@[simp]
theorem invJacobianDualToTheta_one_one (μ σ : ℝ) :
    invJacobianDualToTheta μ σ 1 1 = 1 / (2 * σ) := by
  rfl

/-- Right-inverse matrix identity `jacobianThetaToDual μ σ * invJacobianDualToTheta μ σ = 1`
for `0 < σ`. -/
theorem jacobianThetaToDual_mul_inv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    jacobianThetaToDual μ σ * invJacobianDualToTheta μ σ = 1 := by
  have hne : σ ≠ 0 := hσ.ne'
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne]

/-- Left-inverse matrix identity `invJacobianDualToTheta μ σ * jacobianThetaToDual μ σ = 1`
for `0 < σ`. -/
theorem inv_mul_jacobianThetaToDual (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    invJacobianDualToTheta μ σ * jacobianThetaToDual μ σ = 1 := by
  have hne : σ ≠ 0 := hσ.ne'
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hne]

/-- Exact nonsingular matrix inverse `(jacobianThetaToDual μ σ)⁻¹ = invJacobianDualToTheta μ σ`
for `0 < σ`. -/
theorem inv_jacobianThetaToDual (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (jacobianThetaToDual μ σ)⁻¹ = invJacobianDualToTheta μ σ :=
  Matrix.inv_eq_right_inv (jacobianThetaToDual_mul_inv μ hσ)

/-- Explicit Fréchet derivative of `thetaToDual` at `(μ, σ)`. -/
theorem hasFDerivAt_thetaToDual (μ σ : ℝ) :
    HasFDerivAt thetaToDual
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((2 * μ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (2 * σ) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (vec2 μ σ) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (coordCLM 0) (vec2 μ σ) :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (coordCLM 1) (vec2 μ σ) :=
    (coordCLM 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * μ) • coordCLM 0) (vec2 μ σ) := by
    have hd := (hasDerivAt_pow 2 μ).comp_hasFDerivAt (vec2 μ σ) h0
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul]
    ring
  have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      ((2 * σ) • coordCLM 1) (vec2 μ σ) := by
    have hd := (hasDerivAt_pow 2 σ).comp_hasFDerivAt (vec2 μ σ) h1
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul]
    ring
  exact hasFDerivAt_vec2 h0 (hsq0.add hsq1)

/-- In the standard basis of `EuclideanSpace ℝ (Fin 2)`, the Fréchet derivative of `thetaToDual`
at `(μ, σ)` has matrix `jacobianThetaToDual μ σ`. -/
theorem toMatrix_fderiv_thetaToDual (μ σ : ℝ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    LinearMap.toMatrix b b (fderiv ℝ thetaToDual (vec2 μ σ)).toLinearMap =
      jacobianThetaToDual μ σ := by
  intro b
  rw [(hasFDerivAt_thetaToDual μ σ).fderiv]
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i
  · fin_cases j
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · fin_cases j
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Explicit Fréchet derivative of `dualToTheta` at `thetaToDual (vec2 μ σ)` for `0 < σ`. -/
theorem hasFDerivAt_dualToTheta (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasFDerivAt dualToTheta
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((-μ / σ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (1 / (2 * σ)) •
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (thetaToDual (vec2 μ σ)) := by
  set ξ := thetaToDual (vec2 μ σ)
  have hξ0 : ξ 0 = μ := by
    simp [ξ]
  have hsub : ξ 1 - (ξ 0) ^ 2 = σ ^ 2 := by
    simp [ξ]
  have hsub_ne : ξ 1 - (ξ 0) ^ 2 ≠ 0 := by
    rw [hsub]
    exact pow_ne_zero 2 hσ.ne'
  have hsqrt_eq : Real.sqrt (ξ 1 - (ξ 0) ^ 2) = σ := by
    rw [hsub]
    exact Real.sqrt_sq hσ.le
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (coordCLM 0) ξ :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (coordCLM 1) ξ :=
    (coordCLM 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * μ) • coordCLM 0) ξ := by
    have hd := (hasDerivAt_pow 2 (ξ 0)).comp_hasFDerivAt ξ h0
    rw [hξ0] at hd
    refine hd.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul]
    ring
  have hdiff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - (y 0) ^ 2)
      (coordCLM 1 - (2 * μ) • coordCLM 0) ξ :=
    h1.sub hsq0
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (y 1 - (y 0) ^ 2))
      ((-μ / σ) • coordCLM 0 + (1 / (2 * σ)) • coordCLM 1) ξ := by
    have hcomp := (Real.hasDerivAt_sqrt hsub_ne).comp_hasFDerivAt ξ hdiff
    rw [hsqrt_eq] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply, add_apply,
      coordCLM_apply, smul_eq_mul]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp [hne]
    ring
  exact hasFDerivAt_vec2 h0 hsqrt

/-- In the standard basis of `EuclideanSpace ℝ (Fin 2)`, the Fréchet derivative of `dualToTheta`
at `thetaToDual (vec2 μ σ)` (`0 < σ`) has matrix `invJacobianDualToTheta μ σ`. -/
theorem toMatrix_fderiv_dualToTheta (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    LinearMap.toMatrix b b (fderiv ℝ dualToTheta (thetaToDual (vec2 μ σ))).toLinearMap =
      invJacobianDualToTheta μ σ := by
  intro b
  rw [(hasFDerivAt_dualToTheta μ hσ).fderiv]
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i
  · fin_cases j
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · fin_cases j
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-! ### Log-likelihood, natural score basis, and quadratic polynomial representation -/

/-- Gaussian log-likelihood `l(x, θ) = log p_θ(x)` for `θ = (μ, σ) ∈ ℝ²` and sample `x ∈ ℝ`. -/
def gaussianLogLikelihood (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  Real.log (gaussianDensity (θ 0) (θ 1) x)

/-- Definitional unfolding of `gaussianLogLikelihood`. -/
theorem gaussianLogLikelihood_def (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    gaussianLogLikelihood θ x = Real.log (gaussianDensity (θ 0) (θ 1) x) := by
  rfl

/-- Explicit Gaussian log-likelihood formula `-log(√(2π) σ) - (x - μ)² / (2 σ²)` for `0 < σ`. -/
theorem gaussianLogLikelihood_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianLogLikelihood (vec2 μ σ) x =
      -Real.log (Real.sqrt (2 * Real.pi) * σ) - (x - μ) ^ 2 / (2 * σ ^ 2) := by
  rw [gaussianLogLikelihood_def, vec2_zero, vec2_one, gaussianDensity_eq hσ]
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
  rw [Real.log_mul (inv_ne_zero hc_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  ring

/-- Fréchet derivative of `θ ↦ gaussianLogLikelihood θ x` at `(μ, σ)` for `0 < σ`. -/
theorem hasFDerivAt_gaussianLogLikelihood (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasFDerivAt (fun θ ↦ gaussianLogLikelihood θ x)
      (((x - μ) / σ ^ 2) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-1 / σ + (x - μ) ^ 2 / σ ^ 3) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      (vec2 μ σ) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦
    -Real.log (Real.sqrt (2 * Real.pi)) - Real.log (θ 1) -
      (x - θ 0) ^ 2 * ((2 : ℝ)⁻¹ * ((θ 1) ^ 2)⁻¹)
  have hev : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ gaussianLogLikelihood θ x) =ᶠ[𝓝 (vec2 μ σ)] g := by
    filter_upwards [thetaDomain.isOpen.mem_nhds (by simp [hσ] : vec2 μ σ ∈ thetaDomain)] with θ hθ
    have hθ1 : 0 < θ 1 := mem_thetaDomain.mp hθ
    have h1 := gaussianLogLikelihood_eq (θ 0) hθ1 x
    rw [vec2_eta] at h1
    dsimp only [g]
    rw [h1, Real.log_mul (by positivity) hθ1.ne']
    ring
  have h0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) (coordCLM 0) (vec2 μ σ) :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) (coordCLM 1) (vec2 μ σ) :=
    (coordCLM 1).hasFDerivAt
  have hlog : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (θ 1))
      (σ⁻¹ • coordCLM 1) (vec2 μ σ) := by
    have hdc := (Real.hasDerivAt_log hσ.ne').comp_hasFDerivAt (vec2 μ σ) h1
    refine hdc.congr_fderiv ?_
    ext v
    simp [coordCLM_apply]
  have hsubx : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (x - θ 0) ^ 2)
      ((-2 * (x - μ)) • coordCLM 0) (vec2 μ σ) := by
    have hd1 : HasDerivAt (fun m : ℝ ↦ x - m) (0 - 1) μ :=
      (hasDerivAt_const μ x).sub (hasDerivAt_id μ)
    have hd2 : HasDerivAt (fun m : ℝ ↦ (x - m) ^ 2) ((2 * (x - μ) ^ (2 - 1)) * (0 - 1)) μ := by
      have hc := (hasDerivAt_pow 2 (x - μ)).comp μ hd1
      exact hc
    have hdc := hd2.comp_hasFDerivAt (vec2 μ σ) h0
    refine hdc.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul]
    ring
  have hinv_sq : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)⁻¹ * ((θ 1) ^ 2)⁻¹)
      ((-(σ ^ 3)⁻¹) • coordCLM 1) (vec2 μ σ) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
      simpa using hasDerivAt_pow 2 σ
    have hinv : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * (s ^ 2)⁻¹)
        ((2 : ℝ)⁻¹ * (-(2 * σ) / (σ ^ 2) ^ 2)) σ :=
      (hsq.inv (pow_ne_zero 2 hσ.ne')).const_mul (2 : ℝ)⁻¹
    have hdc := hinv.comp_hasFDerivAt (vec2 μ σ) h1
    refine hdc.congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM_apply, smul_eq_mul]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp [hne]
  have hg : HasFDerivAt g
      (((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - σ⁻¹ • coordCLM 1) -
        ((x - (vec2 μ σ) 0) ^ 2 • (-(σ ^ 3)⁻¹) • coordCLM 1 +
          ((2 : ℝ)⁻¹ * (((vec2 μ σ) 1) ^ 2)⁻¹) • ((-2 * (x - μ)) • coordCLM 0)))
      (vec2 μ σ) :=
    ((hasFDerivAt_const (-Real.log (Real.sqrt (2 * Real.pi))) (vec2 μ σ)).sub hlog).sub
      (hsubx.mul hinv_sq)
  refine (hg.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, zero_apply, vec2_zero, vec2_one, coordCLM_apply,
    smul_eq_mul]
  change 0 - σ⁻¹ * v 1 -
      ((x - μ) ^ 2 * (-(σ ^ 3)⁻¹ * v 1) + 2⁻¹ * (σ ^ 2)⁻¹ * (-2 * (x - μ) * v 0)) =
    (x - μ) / σ ^ 2 * v 0 + (-1 / σ + (x - μ) ^ 2 / σ ^ 3) * v 1
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- `i`-th natural coordinate partial derivative `∂_{θ_i} l(x, θ)` of `gaussianLogLikelihood`. -/
def partialThetaLogLikelihood (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  fderiv ℝ (fun η ↦ gaussianLogLikelihood η x) θ (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `partialThetaLogLikelihood`. -/
theorem partialThetaLogLikelihood_def (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    partialThetaLogLikelihood i θ x =
      fderiv ℝ (fun η ↦ gaussianLogLikelihood η x) θ (EuclideanSpace.single i (1 : ℝ)) := by
  rfl

/-- First natural score basis function `∂_μ l(x, θ) = (x - μ) / σ²` for `0 < σ`. -/
@[simp]
theorem partialThetaLogLikelihood_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    partialThetaLogLikelihood 0 (vec2 μ σ) x = (x - μ) / σ ^ 2 := by
  rw [partialThetaLogLikelihood_def, (hasFDerivAt_gaussianLogLikelihood μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Second natural score basis function `∂_σ l(x, θ) = -1 / σ + (x - μ)² / σ³` for `0 < σ`. -/
@[simp]
theorem partialThetaLogLikelihood_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    partialThetaLogLikelihood 1 (vec2 μ σ) x = -1 / σ + (x - μ) ^ 2 / σ ^ 3 := by
  rw [partialThetaLogLikelihood_def, (hasFDerivAt_gaussianLogLikelihood μ hσ x).fderiv]
  simp [EuclideanSpace.single]

/-- Quadratic polynomial `a x² + b x + c` representing the `l`-representation tangent vector
`A¹ ∂_μ l(x, θ) + A² ∂_σ l(x, θ)` at `(μ, σ)`. -/
def scorePolynomial (μ σ a₁ a₂ : ℝ) : ℝ[X] :=
  C (a₂ * μ ^ 2 / σ ^ 3 - a₁ * μ / σ ^ 2 - a₂ / σ) +
    C (a₁ / σ ^ 2 - 2 * a₂ * μ / σ ^ 3) * X +
    C (a₂ / σ ^ 3) * X ^ 2

/-- Every `scorePolynomial μ σ a₁ a₂` belongs to `Polynomial.degreeLE ℝ 2`. -/
theorem scorePolynomial_mem_degreeLE (μ σ a₁ a₂ : ℝ) :
    scorePolynomial μ σ a₁ a₂ ∈ Polynomial.degreeLE ℝ 2 := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.degree_C_le.trans (by decide)
    · exact (Polynomial.degree_C_mul_X_le _).trans (by decide)
  · exact (Polynomial.degree_C_mul_X_pow_le 2 _).trans le_rfl

/-- Exact evaluation of `scorePolynomial μ σ a₁ a₂` as `A¹ ∂_μ l(x, θ) + A² ∂_σ l(x, θ)`
for `0 < σ`. -/
theorem eval_scorePolynomial (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (a₁ a₂ x : ℝ) :
    (scorePolynomial μ σ a₁ a₂).eval x =
      a₁ * partialThetaLogLikelihood 0 (vec2 μ σ) x +
        a₂ * partialThetaLogLikelihood 1 (vec2 μ σ) x := by
  rw [scorePolynomial, partialThetaLogLikelihood_zero μ hσ x, partialThetaLogLikelihood_one μ hσ x]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- When `A₁, A₂` are `C^∞` on `thetaDomain`, scaling the three coefficients of `scorePolynomial`
by `σ³` yields `C^∞` functions on `thetaDomain` (`T^l(θ) ⊆ σ⁻³ C^∞(S)[x]_≤2`). -/
theorem contMDiff_scaled_scorePolynomial_coeffs {A₁ A₂ : thetaDomain → ℝ}
    (hA₁ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ A₁) (hA₂ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ A₂) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        (fun θ : thetaDomain ↦
          (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 2) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        (fun θ : thetaDomain ↦
          (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 1) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞
        (fun θ : thetaDomain ↦
          (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 0) := by
  have hμ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun θ : thetaDomain ↦ θ.1 0) :=
    (coordCLM 0).contDiff.contMDiff.comp contMDiff_subtype_val
  have hσ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun θ : thetaDomain ↦ θ.1 1) :=
    (coordCLM 1).contDiff.contMDiff.comp contMDiff_subtype_val
  have hc2 : (fun θ : thetaDomain ↦
      (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 2) = A₂ := by
    funext θ
    have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
    simp only [scorePolynomial, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
    field_simp [hne]
  have hc1 : (fun θ : thetaDomain ↦
      (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 1) =
      fun θ ↦ A₁ θ * θ.1 1 - 2 * A₂ θ * θ.1 0 := by
    funext θ
    have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
    simp only [scorePolynomial, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
    field_simp [hne]
  have hc0 : (fun θ : thetaDomain ↦
      (θ.1 1) ^ 3 * (scorePolynomial (θ.1 0) (θ.1 1) (A₁ θ) (A₂ θ)).coeff 0) =
      fun θ ↦ A₂ θ * (θ.1 0) ^ 2 - A₁ θ * θ.1 0 * θ.1 1 - A₂ θ * (θ.1 1) ^ 2 := by
    funext θ
    have hne : θ.1 1 ≠ 0 := (mem_thetaDomain.mp θ.2).ne'
    simp only [scorePolynomial, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    norm_num
    field_simp [hne]
  refine ⟨?_, ?_, ?_⟩
  · rwa [hc2]
  · rw [hc1]
    exact (hA₁.mul hσ).sub (((contMDiff_const.mul hA₂)).mul hμ)
  · rw [hc0]
    exact ((hA₂.mul (hμ.pow 2)).sub ((hA₁.mul hμ).mul hσ)).sub (hA₂.mul (hσ.pow 2))

/-! ### Gaussian moments, zero-mean score identities, and König--Huygens variance relation -/

/-- Integrability of `x ↦ x` under `gaussianMeasure μ σ`. -/
theorem integrable_id_gaussianMeasure (μ σ : ℝ) :
    Integrable (fun x : ℝ ↦ x) (gaussianMeasure μ σ) := by
  rw [gaussianMeasure_def]
  exact (memLp_id_gaussianReal 1).integrable le_rfl

/-- Integrability of `x ↦ x²` under `gaussianMeasure μ σ`. -/
theorem integrable_sq_gaussianMeasure (μ σ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianMeasure μ σ) := by
  rw [gaussianMeasure_def]
  exact (memLp_id_gaussianReal 2).integrable_sq

/-- Integrability of `x ↦ (x - μ)²` under `gaussianMeasure μ σ`. -/
theorem integrable_sub_sq_gaussianMeasure (μ σ : ℝ) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianMeasure μ σ) := by
  have hexp : (fun x : ℝ ↦ (x - μ) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * μ * x) + μ ^ 2 := by
    funext x
    ring
  rw [hexp]
  exact ((integrable_sq_gaussianMeasure μ σ).sub
    ((integrable_id_gaussianMeasure μ σ).const_mul (2 * μ))).add (integrable_const (μ ^ 2))

/-- First moment `∫ x dN(μ, σ²) = μ` under `gaussianMeasure μ σ`. -/
@[simp]
theorem integral_id_gaussianMeasure (μ σ : ℝ) :
    ∫ x, x ∂(gaussianMeasure μ σ) = μ := by
  rw [gaussianMeasure_def]
  exact integral_id_gaussianReal

/-- Centered second moment `∫ (x - μ)² dN(μ, σ²) = σ²`. -/
theorem integral_sub_sq_gaussianMeasure (μ σ : ℝ) :
    ∫ x, (x - μ) ^ 2 ∂(gaussianMeasure μ σ) = σ ^ 2 := by
  rw [gaussianMeasure_def]
  have hvar := variance_fun_id_gaussianReal (μ := μ) (v := varNNReal σ)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    coe_varNNReal] at hvar
  exact hvar

/-- König--Huygens second-moment identity `E[X²] = σ² + μ²` under `N(μ, σ²)`. -/
theorem integral_sq_gaussianMeasure (μ σ : ℝ) :
    ∫ x, x ^ 2 ∂(gaussianMeasure μ σ) = σ ^ 2 + μ ^ 2 := by
  have hid := integrable_id_gaussianMeasure μ σ
  have hsq := integrable_sq_gaussianMeasure μ σ
  have hint := integral_sub_sq_gaussianMeasure μ σ
  have hexp : ∫ x, (x - μ) ^ 2 ∂(gaussianMeasure μ σ) =
      ∫ x, ((x ^ 2 - 2 * μ * x) + μ ^ 2) ∂(gaussianMeasure μ σ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hexp,
    integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * μ * x) (g := fun _ : ℝ ↦ μ ^ 2)
      (hsq.sub (hid.const_mul (2 * μ))) (integrable_const (μ ^ 2)),
    integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * μ * x)
      hsq (hid.const_mul (2 * μ)),
    integral_const_mul, integral_const, integral_id_gaussianMeasure] at hint
  simp only [probReal_univ, one_smul] at hint
  linarith

/-- Zero expectation of the natural score basis `E[∂_{θ_i} l(X, θ)] = 0` for `0 < σ`. -/
theorem integral_partialThetaLogLikelihood_eq_zero (i : Fin 2) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, partialThetaLogLikelihood i (vec2 μ σ) x ∂(gaussianMeasure μ σ) = 0 := by
  have hid := integrable_id_gaussianMeasure μ σ
  fin_cases i
  · simp only [Fin.zero_eta, partialThetaLogLikelihood_zero μ hσ, div_eq_mul_inv]
    rw [integral_mul_const,
      integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ μ) hid (integrable_const μ),
      integral_id_gaussianMeasure, integral_const]
    simp
  · simp only [Fin.mk_one, partialThetaLogLikelihood_one μ hσ]
    have hsub_sq := integrable_sub_sq_gaussianMeasure μ σ
    have hdiv : ∫ x, (-1 / σ + (x - μ) ^ 2 / σ ^ 3) ∂(gaussianMeasure μ σ) =
        ∫ x, ((-1 / σ) + (x - μ) ^ 2 * (σ ^ 3)⁻¹) ∂(gaussianMeasure μ σ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    rw [hdiv,
      integral_add (f := fun _ : ℝ ↦ -1 / σ) (g := fun x : ℝ ↦ (x - μ) ^ 2 * (σ ^ 3)⁻¹)
        (integrable_const (-1 / σ)) (hsub_sq.mul_const (σ ^ 3)⁻¹),
      integral_const, integral_mul_const, integral_sub_sq_gaussianMeasure]
    simp only [probReal_univ, one_smul]
    have hne : σ ≠ 0 := hσ.ne'
    field_simp [hne]
    ring

/-- Zero expectation of every tangent vector `A(X) = A¹ ∂_μ l + A² ∂_σ l` in the `l`-representation
for `0 < σ`. -/
theorem integral_scorePolynomial_eq_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (a₁ a₂ : ℝ) :
    ∫ x, (scorePolynomial μ σ a₁ a₂).eval x ∂(gaussianMeasure μ σ) = 0 := by
  have hid := integrable_id_gaussianMeasure μ σ
  have hp0 : Integrable (fun x : ℝ ↦ partialThetaLogLikelihood 0 (vec2 μ σ) x)
      (gaussianMeasure μ σ) := by
    simp only [partialThetaLogLikelihood_zero μ hσ, div_eq_mul_inv]
    exact (hid.sub (integrable_const μ)).mul_const _
  have hp1 : Integrable (fun x : ℝ ↦ partialThetaLogLikelihood 1 (vec2 μ σ) x)
      (gaussianMeasure μ σ) := by
    simp only [partialThetaLogLikelihood_one μ hσ]
    exact (integrable_const (-1 / σ)).add
      ((integrable_sub_sq_gaussianMeasure μ σ).div_const (σ ^ 3))
  simp_rw [eval_scorePolynomial μ hσ a₁ a₂]
  rw [integral_add (f := fun x : ℝ ↦ a₁ * partialThetaLogLikelihood 0 (vec2 μ σ) x)
      (g := fun x : ℝ ↦ a₂ * partialThetaLogLikelihood 1 (vec2 μ σ) x)
      (hp0.const_mul a₁) (hp1.const_mul a₂),
    integral_const_mul, integral_const_mul,
    integral_partialThetaLogLikelihood_eq_zero 0 μ hσ,
    integral_partialThetaLogLikelihood_eq_zero 1 μ hσ]
  ring

/-- A quadratic polynomial `a x² + b x + c` has zero expectation under `N(μ, σ²)` if and only if
`c = -a (μ² + σ²) - b μ`, motivating the dual parameters `ξ = (μ, μ² + σ²)`. -/
theorem integral_quadratic_gaussianMeasure_eq_zero_iff (μ σ a b c : ℝ) :
    ∫ x, (a * x ^ 2 + b * x + c) ∂(gaussianMeasure μ σ) = 0 ↔
      c = -a * (μ ^ 2 + σ ^ 2) - b * μ := by
  have hid := integrable_id_gaussianMeasure μ σ
  have hsq := integrable_sq_gaussianMeasure μ σ
  rw [integral_add (f := fun x : ℝ ↦ a * x ^ 2 + b * x) (g := fun _ : ℝ ↦ c)
      ((hsq.const_mul a).add (hid.const_mul b)) (integrable_const c),
    integral_add (f := fun x : ℝ ↦ a * x ^ 2) (g := fun x : ℝ ↦ b * x)
      (hsq.const_mul a) (hid.const_mul b),
    integral_const_mul, integral_const_mul, integral_const,
    integral_sq_gaussianMeasure, integral_id_gaussianMeasure]
  simp only [probReal_univ, one_smul]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-! ### Dual score basis: chain-rule evaluation and refutation of literal transpose typo -/

/-- Gaussian log-likelihood `l(x, θ(ξ))` expressed in the dual coordinate chart `ξ = (ξ₁, ξ₂)`. -/
def dualLogLikelihood (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  gaussianLogLikelihood (dualToTheta ξ) x

/-- Definitional unfolding of `dualLogLikelihood`. -/
theorem dualLogLikelihood_def (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    dualLogLikelihood ξ x = gaussianLogLikelihood (dualToTheta ξ) x := by
  rfl

/-- `α`-th dual coordinate partial derivative `∂_{ξ_α} l(x, ξ)` of `dualLogLikelihood`. -/
def partialDualLogLikelihood (α : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  fderiv ℝ (fun η ↦ dualLogLikelihood η x) ξ (EuclideanSpace.single α (1 : ℝ))

/-- Definitional unfolding of `partialDualLogLikelihood`. -/
theorem partialDualLogLikelihood_def (α : Fin 2) (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    partialDualLogLikelihood α ξ x =
      fderiv ℝ (fun η ↦ dualLogLikelihood η x) ξ (EuclideanSpace.single α (1 : ℝ)) := by
  rfl

/-- Chain-rule transformation `∂_{ξ_α} l = ∑_i B̄^i_α ∂_{θ_i} l` relating the dual and natural
score bases via the columns of `invJacobianDualToTheta μ σ` for `0 < σ`. -/
theorem partialDualLogLikelihood_eq_sum_invJacobian (α : Fin 2) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : ℝ) :
    partialDualLogLikelihood α (thetaToDual (vec2 μ σ)) x =
      ∑ i : Fin 2,
        invJacobianDualToTheta μ σ i α * partialThetaLogLikelihood i (vec2 μ σ) x := by
  have hθ : vec2 μ σ ∈ thetaDomain := by simp [hσ]
  have hinv_pt : dualToTheta (thetaToDual (vec2 μ σ)) = vec2 μ σ :=
    dualToTheta_thetaToDual hθ
  have hfd_theta := hasFDerivAt_gaussianLogLikelihood μ hσ x
  rw [← hinv_pt] at hfd_theta
  have hfd_comp := hfd_theta.comp (thetaToDual (vec2 μ σ)) (hasFDerivAt_dualToTheta μ hσ)
  change HasFDerivAt (fun η ↦ dualLogLikelihood η x) _ (thetaToDual (vec2 μ σ)) at hfd_comp
  rw [partialDualLogLikelihood_def, hfd_comp.fderiv, ContinuousLinearMap.comp_apply,
    Fin.sum_univ_two, partialThetaLogLikelihood_zero μ hσ x, partialThetaLogLikelihood_one μ hσ x]
  fin_cases α
  · simp only [Fin.zero_eta, add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_one_zero]
    ring
  · simp only [Fin.mk_one, add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      invJacobianDualToTheta_zero_one, invJacobianDualToTheta_one_one]
    ring

/-- First dual score basis function
`∂_{ξ₁} l(x, ξ) = (x - μ) / σ² + μ / σ² - μ (x - μ)² / σ⁴` for `0 < σ`. -/
@[simp]
theorem partialDualLogLikelihood_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    partialDualLogLikelihood 0 (thetaToDual (vec2 μ σ)) x =
      (x - μ) / σ ^ 2 + μ / σ ^ 2 - μ * (x - μ) ^ 2 / σ ^ 4 := by
  rw [partialDualLogLikelihood_eq_sum_invJacobian 0 μ hσ x, Fin.sum_univ_two,
    partialThetaLogLikelihood_zero μ hσ x, partialThetaLogLikelihood_one μ hσ x]
  simp only [invJacobianDualToTheta_zero_zero, invJacobianDualToTheta_one_zero]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Second dual score basis function
`∂_{ξ₂} l(x, ξ) = (x - μ)² / (2 σ⁴) - 1 / (2 σ²)` for `0 < σ`. -/
@[simp]
theorem partialDualLogLikelihood_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    partialDualLogLikelihood 1 (thetaToDual (vec2 μ σ)) x =
      (x - μ) ^ 2 / (2 * σ ^ 4) - 1 / (2 * σ ^ 2) := by
  rw [partialDualLogLikelihood_eq_sum_invJacobian 1 μ hσ x, Fin.sum_univ_two,
    partialThetaLogLikelihood_zero μ hσ x, partialThetaLogLikelihood_one μ hσ x]
  simp only [invJacobianDualToTheta_zero_one, invJacobianDualToTheta_one_one]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp [hne]
  ring

/-- Refutation of the literal dual score basis printed in `Manuscript.tex` lines 468--475: even as
an unordered pair of real values at a non-degenerate parameter `(μ, σ) ∈ Θ` (`μ = 1, σ = 1, x = 1`),
`{∂_{ξ₁} l(x, ξ), ∂_{ξ₂} l(x, ξ)}` differs from
`{(x - μ) / σ², (x - μ)² / (2 σ⁴) - μ (x - μ) / σ³ - 1 / (2 σ²)}`. -/
theorem not_literal_dualScoreBasis :
    ¬ ∀ (θ : thetaDomain) (x : ℝ),
      ({partialDualLogLikelihood 0 (thetaToDual θ.1) x,
          partialDualLogLikelihood 1 (thetaToDual θ.1) x} : Set ℝ) =
        {(x - θ.1 0) / (θ.1 1) ^ 2,
          (x - θ.1 0) ^ 2 / (2 * (θ.1 1) ^ 4) -
            θ.1 0 * (x - θ.1 0) / (θ.1 1) ^ 3 - 1 / (2 * (θ.1 1) ^ 2)} := by
  intro h
  have hspec := h shiftedGaussianTheta 1
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have heq : shiftedGaussianTheta.1 = vec2 1 1 := rfl
  rw [heq, partialDualLogLikelihood_zero 1 hσ 1, partialDualLogLikelihood_one 1 hσ 1] at hspec
  simp only [vec2_zero, vec2_one] at hspec
  have hmem : (1 : ℝ) ∈ ({(1 - 1) / (1 : ℝ) ^ 2,
      (1 - 1) ^ 2 / (2 * (1 : ℝ) ^ 4) - 1 * (1 - 1) / (1 : ℝ) ^ 3 - 1 / (2 * (1 : ℝ) ^ 2)} :
      Set ℝ) := by
    rw [← hspec]
    norm_num
  norm_num at hmem

end Papers.arxiv_2507_08141
