module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Problem Setup, Gaussian Mixture Chance Constraints, Assumptions, and Exact Reformulation

This module formalizes the mathematical setup of Dey, Mehrotra, and Subramanyam,
*On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`),
covering Section 1 (`eq:ccp`, `assmp:positive-definiteness`, `eq:cc_p_x_definition`,
`def: P_theta`, Remark on RHS/affine uncertainty, Remark `rem:positive-definiteness`),
Section 3 (`prop:reformulation0` / `eq:ccp_intermediate`), and Section 3.3
(`assmp:non-empty-interior`, `assmp:strict-strict-interior`, `assmp:LICQ`,
`def: uniform-compactness`, Definition of $\hat{\tau}$-feasibility / $\hat{\tau}$-optimality).

## Main declarations

- `Papers.arxiv_2511_16960.GmmChanceConstrainedProblem`,
  `Papers.arxiv_2511_16960.PolyhedralDomain`: problem data on `EuclideanSpace ℝ (Fin n)` with
  canonical `StdSimplex ℝ≥0 (Fin K)` mixture weights and `Matrix (Fin n) (Fin n) ℝ` covariances.
- `Papers.arxiv_2511_16960.quadForm`, `Papers.arxiv_2511_16960.quadStd`,
  `Papers.arxiv_2511_16960.gmmMeasure`, `Papers.arxiv_2511_16960.chanceProb`,
  `Papers.arxiv_2511_16960.compProb`, `Papers.arxiv_2511_16960.gmmProb`,
  `Papers.arxiv_2511_16960.feasibleSet`, `Papers.arxiv_2511_16960.optVal`: canonical
  probability measure and standardized closed-form chance-constraint probability.
- `Papers.arxiv_2511_16960.chanceProb_eq_gmmProb`: derivation of `p(x) = ∑ k, w_k p_k(x)`
  from `TauCeti.Probability.multivariateGaussianMixtureMeasure`.
- `Papers.arxiv_2511_16960.AssumptionPosDef`,
  `Papers.arxiv_2511_16960.AssumptionNonemptyInterior`,
  `Papers.arxiv_2511_16960.AssumptionZeroInfeasible`,
  `Papers.arxiv_2511_16960.AssumptionLICQ`,
  `Papers.arxiv_2511_16960.IsUniformlyCompactNear`,
  `Papers.arxiv_2511_16960.IsTauFeasible`,
  `Papers.arxiv_2511_16960.IsTauOptimal`: Section 1 and Section 3.3 assumptions and definitions.
- `Papers.arxiv_2511_16960.randomRhsAugProblem`,
  `Papers.arxiv_2511_16960.chanceProb_randomRhs_equiv`,
  `Papers.arxiv_2511_16960.optVal_randomRhs_equiv`,
  `Papers.arxiv_2511_16960.affineCoeffAugProblem`,
  `Papers.arxiv_2511_16960.chanceProb_affineCoeff_equiv`,
  `Papers.arxiv_2511_16960.optVal_affineCoeff_equiv`,
  `Papers.arxiv_2511_16960.posSemidef_quadStd_spectral_reduction`: Section 1 Remarks (random RHS,
  general affine random constraints, and spectral reduction of rank-deficient covariance matrices).
- `Papers.arxiv_2511_16960.IntermediateFeasible`,
  `Papers.arxiv_2511_16960.intermediate_feasible_iff`,
  `Papers.arxiv_2511_16960.optVal_eq_intermediate`: Proposition 1 (`prop:reformulation0`).

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- `eq:ccp`, `assmp:positive-definiteness`, `eq:cc_p_x_definition`, `def: P_theta` (L330–L380).
- Section 1 Remark (L345–L349) and Remark 1 `\label{rem:positive-definiteness}` (L381–L389).
- Proposition 1 `\label{prop:reformulation0}` / `eq:ccp_intermediate`
  (L539–L558, proof L1395–L1417).
- Assumptions `\label{assmp:non-empty-interior}`, Definition `\label{def: uniform-compactness}`, and
  Definition L1082–L1084.

## Formalization Notes

None for the definitions and Proposition 1 in this module.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2511_16960

/-! ### 1. Problem Data, Mixture Distribution, and Probability Function -/

/-- Explicit linear polyhedral specification `{x : ℝ^n | H x = h ∧ A x ≥ d}` of the deterministic
feasible domain `X`. -/
@[ext]
structure PolyhedralDomain (n mEq mIneq : ℕ) where
  /-- Equality constraint matrix `H ∈ ℝ^{mEq × n}`. -/
  H : Matrix (Fin mEq) (Fin n) ℝ
  /-- Equality constraint right-hand side `h ∈ ℝ^{mEq}`. -/
  h : Fin mEq → ℝ
  /-- Inequality constraint matrix `A ∈ ℝ^{mIneq × n}`. -/
  A : Matrix (Fin mIneq) (Fin n) ℝ
  /-- Inequality constraint lower bound `d ∈ ℝ^{mIneq}`. -/
  d : Fin mIneq → ℝ

/-- Feasibility predicate `H x = h` and `A x ≥ d` for a polyhedral domain `X`. -/
def PolyhedralDomain.mem {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin mEq, D.H.toEuclideanLin x i = D.h i) ∧
    (∀ j : Fin mIneq, D.d j ≤ D.A.toEuclideanLin x j)

theorem PolyhedralDomain.mem_def {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq)
    (x : EuclideanSpace ℝ (Fin n)) :
    D.mem x = ((∀ i : Fin mEq, D.H.toEuclideanLin x i = D.h i) ∧
      (∀ j : Fin mIneq, D.d j ≤ D.A.toEuclideanLin x j)) := by
  rfl

@[simp, grind =]
theorem PolyhedralDomain.mem_iff {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq)
    (x : EuclideanSpace ℝ (Fin n)) :
    D.mem x ↔ (∀ i : Fin mEq, D.H.toEuclideanLin x i = D.h i) ∧
      (∀ j : Fin mIneq, D.d j ≤ D.A.toEuclideanLin x j) := by
  rfl

/-- Underlying subset `{x ∈ ℝ^n | D.mem x}` of a polyhedral domain `D`. -/
def PolyhedralDomain.toSet {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | D.mem x}

theorem PolyhedralDomain.toSet_def {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq) :
    D.toSet = {x | D.mem x} := by
  rfl

@[simp, grind =]
theorem PolyhedralDomain.mem_toSet_iff {n mEq mIneq : ℕ} (D : PolyhedralDomain n mEq mIneq)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ D.toSet ↔ D.mem x := by
  rfl

/-- Problem data for a linear chance-constrained program with a `K`-component Gaussian mixture
random coefficient vector `ξ ~ ∑_{k=1}^K w_k N(μ_k, Σ_k)` on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure GmmChanceConstrainedProblem (n K : ℕ) where
  /-- Deterministic compact constraint set `X ⊆ ℝ^n`. -/
  X : Set (EuclideanSpace ℝ (Fin n))
  /-- Objective cost vector `c ∈ ℝ^n`. -/
  c : EuclideanSpace ℝ (Fin n)
  /-- Right-hand side scalar `b ∈ ℝ`. -/
  b : ℝ
  /-- Mixture weights `w ∈ ℝ_+^K` summing to `1`. -/
  weights : StdSimplex ℝ≥0 (Fin K)
  /-- Component mean vectors `μ_k ∈ ℝ^n`. -/
  mu : Fin K → EuclideanSpace ℝ (Fin n)
  /-- Component covariance matrices `Σ_k ∈ ℝ^{n × n}`. -/
  Sigma : Fin K → Matrix (Fin n) (Fin n) ℝ

/-- Quadratic form `xᵀ S x = ⟪x, S.toEuclideanLin x⟫` on `EuclideanSpace ℝ (Fin n)`. -/
def quadForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, S.toEuclideanLin x⟫_ℝ

theorem quadForm_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm S x = ⟪x, S.toEuclideanLin x⟫_ℝ := by
  rfl

@[simp]
theorem quadForm_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    quadForm S 0 = 0 := by
  simp [quadForm]

theorem quadForm_neg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm S (-x) = quadForm S x := by
  simp [quadForm]

theorem quadForm_nonneg_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadForm S x := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct]
  simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm] using
    hS.dotProduct_mulVec_nonneg x.ofLp

theorem quadForm_pos_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadForm S x := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct]
  have hx0 : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm] using
    hS.dotProduct_mulVec_pos hx0

/-- Standard deviation `√(xᵀ S x)` associated with covariance `S` at decision vector `x`. -/
def quadStd {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (quadForm S x)

theorem quadStd_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadStd S x = Real.sqrt (quadForm S x) := by
  rfl

@[simp]
theorem quadStd_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : quadStd S 0 = 0 := by
  simp [quadStd]

theorem quadStd_nonneg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadStd S x :=
  Real.sqrt_nonneg _

theorem quadStd_pos_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadStd S x :=
  Real.sqrt_pos.mpr (quadForm_pos_of_posDef hS hx)

theorem quadStd_sq_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    quadStd S x ^ 2 = quadForm S x :=
  Real.sq_sqrt (quadForm_nonneg_of_posSemidef hS x)

/-- Canonical `K`-component multivariate Gaussian mixture law on `EuclideanSpace ℝ (Fin n)`. -/
def gmmMeasure {n K : ℕ} (P : GmmChanceConstrainedProblem n K) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure P.weights P.mu P.Sigma

theorem gmmMeasure_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) :
    gmmMeasure P =
      TauCeti.Probability.multivariateGaussianMixtureMeasure P.weights P.mu P.Sigma := by
  rfl

/-- Chance-constraint probability `P[⟪ξ, x⟫ ≤ b]` under the canonical mixture law `gmmMeasure P`.
-/
def chanceProb {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (gmmMeasure P).real {ξ | ⟪ξ, x⟫_ℝ ≤ P.b}

theorem chanceProb_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) :
    chanceProb P x = (gmmMeasure P).real {ξ | ⟪ξ, x⟫_ℝ ≤ P.b} := by
  rfl

/-- Component standardized probability function `p_k(x)` of equation `(3d)`, equaling `1_{b ≥ 0}`
at `x = 0` and `Φ((b - ⟪μ_k, x⟫) / √(xᵀ S x))` for `x ≠ 0`. -/
def compProb (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then (if 0 ≤ b then 1 else 0)
  else cdf (gaussianReal 0 1) ((b - ⟪μ, x⟫_ℝ) / quadStd S x)

theorem compProb_def (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compProb b μ S x =
      if x = 0 then (if 0 ≤ b then 1 else 0)
      else cdf (gaussianReal 0 1) ((b - ⟪μ, x⟫_ℝ) / quadStd S x) := by
  rfl

@[simp]
theorem compProb_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    compProb b μ S 0 = if 0 ≤ b then 1 else 0 := by
  simp [compProb]

@[simp]
theorem compProb_of_ne_zero (b : ℝ) {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    compProb b μ S x = cdf (gaussianReal 0 1) ((b - ⟪μ, x⟫_ℝ) / quadStd S x) := by
  simp [compProb, hx]

/-- Weighted sum `p(x) = ∑ k, w_k * p_k(x)` of equation `(3c)`. -/
def gmmProb {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin K, (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) x

theorem gmmProb_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (x : EuclideanSpace ℝ (Fin n)) :
    gmmProb P x =
      ∑ k : Fin K, (P.weights.weights k : ℝ) * compProb P.b (P.mu k) (P.Sigma k) x := by
  rfl

/-- Positive-definiteness assumption: every component
covariance matrix `Σ_k` is positive definite (`xᵀ Σ_k x > 0` for all `x ≠ 0`). -/
def AssumptionPosDef {n K : ℕ} (P : GmmChanceConstrainedProblem n K) : Prop :=
  ∀ k : Fin K, (P.Sigma k).PosDef

theorem assumptionPosDef_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) :
    AssumptionPosDef P = (∀ k : Fin K, (P.Sigma k).PosDef) := by
  rfl

@[simp, grind =]
theorem assumptionPosDef_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) :
    AssumptionPosDef P ↔ ∀ k : Fin K, (P.Sigma k).PosDef := by
  rfl

private lemma measureReal_halfspace_gaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian μ S).real {ξ | ⟪ξ, x⟫_ℝ ≤ b} = compProb b μ S x := by
  have hmeas_inner : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ x).continuous.measurable
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian μ x hS.posSemidef
  have hset : {ξ : EuclideanSpace ℝ (Fin n) | ⟪ξ, x⟫_ℝ ≤ b} =
      (fun ξ ↦ ⟪x, ξ⟫_ℝ) ⁻¹' Set.Iic b := by
    ext ξ
    simp [Set.mem_preimage, Set.mem_Iic, real_inner_comm]
  rw [hset, measureReal_def, ← Measure.map_apply hmeas_inner measurableSet_Iic, hmap]
  have hcdf_eq : (gaussianReal ⟪x, μ⟫_ℝ (⟪x, S.toEuclideanLin x⟫_ℝ).toNNReal) (Set.Iic b) =
      ENNReal.ofReal (cdf (gaussianReal ⟪x, μ⟫_ℝ (⟪x, S.toEuclideanLin x⟫_ℝ).toNNReal) b) := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hcdf_eq, ENNReal.toReal_ofReal (cdf_nonneg _ _)]
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, map_zero, Real.toNNReal_zero,
      TauCeti.Probability.cdf_gaussianReal_zero, compProb_zero]
  · have hqpos : 0 < ⟪x, S.toEuclideanLin x⟫_ℝ := quadForm_pos_of_posDef hS hx
    have hvne : (⟪x, S.toEuclideanLin x⟫_ℝ).toNNReal ≠ 0 := by
      simp [Real.toNNReal_eq_zero, not_le.mpr hqpos]
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hvne b, compProb_of_ne_zero _ _ _ hx,
      Real.coe_toNNReal _ hqpos.le, real_inner_comm x μ]
    rfl

/-- Exact equality `chanceProb P x = gmmProb P x` connecting the GMM measure probability
`ℙ[⟪ξ, x⟫ ≤ b]` to the standardized sum `∑ k, w_k * p_k(x)` of equation `(3)` under
`AssumptionPosDef P`. -/
theorem chanceProb_eq_gmmProb {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) (x : EuclideanSpace ℝ (Fin n)) :
    chanceProb P x = gmmProb P x := by
  rw [chanceProb_def, gmmProb_def, gmmMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_def, measureReal_def,
    _root_.sum_apply]
  have hfin : ∀ k : Fin K, ((P.weights.weights k : ℝ≥0∞) •
      multivariateGaussian (P.mu k) (P.Sigma k)) {ξ | ⟪ξ, x⟫_ℝ ≤ P.b} ≠ ⊤ := fun k ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum (fun k _ ↦ hfin k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← measureReal_def, measureReal_halfspace_gaussian (P.mu k) (hpos k) P.b x]

/-- Feasible set `P(θ) = {x ∈ X | p(x) ≥ θ}` of the chance-constrained program `(1)`. -/
def feasibleSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.X | θ ≤ gmmProb P x}

theorem feasibleSet_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    feasibleSet P θ = {x ∈ P.X | θ ≤ gmmProb P x} := by
  rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet P θ ↔ x ∈ P.X ∧ θ ≤ gmmProb P x := by
  rfl

theorem feasibleSet_antitone {n K : ℕ} (P : GmmChanceConstrainedProblem n K) {θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) : feasibleSet P θ₂ ⊆ feasibleSet P θ₁ :=
  fun _ hx ↦ ⟨hx.1, hθ.trans hx.2⟩

/-- Optimal value function `Z*(θ) = inf {⟪c, x⟫ | x ∈ P(θ)}` of `(1)` (over bounded nonempty `P(θ)`,
this is the global minimum value). -/
def optVal {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) '' feasibleSet P θ)

theorem optVal_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    optVal P θ = sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪P.c, x⟫_ℝ) '' feasibleSet P θ) := by
  rfl

theorem optVal_monotone {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX_bdd : Bornology.IsBounded P.X) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (hne : (feasibleSet P θ₂).Nonempty) :
    optVal P θ₁ ≤ optVal P θ₂ := by
  have himg_ne : ((fun x ↦ ⟪P.c, x⟫_ℝ) '' feasibleSet P θ₂).Nonempty := hne.image _
  have hX_c_bdd : BddBelow ((fun x ↦ ⟪P.c, x⟫_ℝ) '' P.X) := by
    obtain ⟨R, hR⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨-‖P.c‖ * R, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcs := abs_real_inner_le_norm P.c x
    nlinarith [(abs_le.mp hcs).1, norm_nonneg P.c]
  have hbdd1 : BddBelow ((fun x ↦ ⟪P.c, x⟫_ℝ) '' feasibleSet P θ₁) :=
    hX_c_bdd.mono (Set.image_mono fun _ hx ↦ hx.1)
  exact csInf_le_csInf hbdd1 himg_ne (Set.image_mono (feasibleSet_antitone P hθ))

theorem optVal_le_of_mem {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX_bdd : Bornology.IsBounded P.X) {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ feasibleSet P θ) :
    optVal P θ ≤ ⟪P.c, x⟫_ℝ := by
  obtain ⟨R, hR⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hbdd : BddBelow ((fun y ↦ ⟪P.c, y⟫_ℝ) '' feasibleSet P θ) := by
    refine ⟨-‖P.c‖ * R, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy.1
    nlinarith [(abs_le.mp (abs_real_inner_le_norm P.c y)).1, norm_nonneg P.c]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-! ### 2. Additional Assumptions and Solution Definitions (Section 3.3) -/

/-- Assumption 2: there exists `ρ > 0` such that `P(θ')` is
nonempty for all `θ' ∈ [θ - ρ, θ + ρ]`. -/
def AssumptionNonemptyInterior {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ ρ : ℝ) :
    Prop :=
  0 < ρ ∧ ∀ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), (feasibleSet P θ').Nonempty

theorem assumptionNonemptyInterior_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ ρ : ℝ) :
    AssumptionNonemptyInterior P θ ρ =
      (0 < ρ ∧ ∀ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), (feasibleSet P θ').Nonempty) := by
  rfl

@[simp, grind =]
theorem assumptionNonemptyInterior_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ ρ : ℝ) :
    AssumptionNonemptyInterior P θ ρ ↔
      0 < ρ ∧ ∀ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), (feasibleSet P θ').Nonempty := by
  rfl

/-- Assumption 3: if `b = 0`, then there exists `δ̂ > 0`
such that `P(θ) ∩ {x | ‖x‖ ≤ δ̂} = ∅` (equivalently `0` is bounded away from `P(θ)` when
`b = 0`). -/
def AssumptionZeroInfeasible {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) : Prop :=
  P.b = 0 → ∃ δ > 0, feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ = ∅

theorem assumptionZeroInfeasible_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    AssumptionZeroInfeasible P θ =
      (P.b = 0 → ∃ δ > 0,
        feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ = ∅) := by
  rfl

@[simp, grind =]
theorem assumptionZeroInfeasible_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    AssumptionZeroInfeasible P θ ↔
      (P.b = 0 → ∃ δ > 0,
        feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ = ∅) := by
  rfl

/-- Clean Fréchet-derivative formulation of LICQ at `x` for the explicit polyhedral plus
chance-constraint system `(D, gmmProb P, θ)`. -/
def HasPolyhedralChanceLICQ {n K mEq mIneq : ℕ} (P : GmmChanceConstrainedProblem n K)
    (D : PolyhedralDomain n mEq mIneq) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ
    (Sum.elim
      (fun i : Fin mEq ↦ fderiv ℝ (fun y ↦ D.H.toEuclideanLin y i - D.h i) x)
      (Sum.elim
        (fun j : {j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ↦
          fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x)
        (fun _ : {_u : Unit // gmmProb P x - θ = 0} ↦
          fderiv ℝ (fun y ↦ gmmProb P y - θ) x)))

theorem hasPolyhedralChanceLICQ_def {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasPolyhedralChanceLICQ P D θ x =
      LinearIndependent ℝ
        (Sum.elim
          (fun i : Fin mEq ↦ fderiv ℝ (fun y ↦ D.H.toEuclideanLin y i - D.h i) x)
          (Sum.elim
            (fun j : {j : Fin mIneq // D.A.toEuclideanLin x j - D.d j = 0} ↦
              fderiv ℝ (fun y ↦ D.A.toEuclideanLin y j.1 - D.d j.1) x)
            (fun _ : {_u : Unit // gmmProb P x - θ = 0} ↦
              fderiv ℝ (fun y ↦ gmmProb P y - θ) x))) := by
  rfl

/-- Assumption 4: LICQ holds at every optimal solution of `(1)`. -/
def AssumptionLICQ {n K mEq mIneq : ℕ} (P : GmmChanceConstrainedProblem n K)
    (D : PolyhedralDomain n mEq mIneq) (θ : ℝ) : Prop :=
  P.X = D.toSet ∧
    ∀ x ∈ feasibleSet P θ, IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (feasibleSet P θ) x →
      HasPolyhedralChanceLICQ P D θ x

theorem assumptionLICQ_def {n K mEq mIneq : ℕ} (P : GmmChanceConstrainedProblem n K)
    (D : PolyhedralDomain n mEq mIneq) (θ : ℝ) :
    AssumptionLICQ P D θ =
      (P.X = D.toSet ∧
        ∀ x ∈ feasibleSet P θ, IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (feasibleSet P θ) x →
          HasPolyhedralChanceLICQ P D θ x) := by
  rfl

/-- Uniform compactness (`\label{def: uniform-compactness}`, Gauvin–Tolle Def. 1.3): there exists
`ρ > 0` such that the closure of `⋃ θ' ∈ [θ - ρ, θ + ρ], P(θ')` is compact. -/
def IsUniformlyCompactNear {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) : Prop :=
  ∃ ρ > 0, IsCompact (closure (⋃ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), feasibleSet P θ'))

theorem isUniformlyCompactNear_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    IsUniformlyCompactNear P θ =
      (∃ ρ > 0, IsCompact (closure (⋃ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), feasibleSet P θ'))) := by
  rfl

@[simp, grind =]
theorem isUniformlyCompactNear_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ) :
    IsUniformlyCompactNear P θ ↔
      ∃ ρ > 0, IsCompact (closure (⋃ θ' ∈ Set.Icc (θ - ρ) (θ + ρ), feasibleSet P θ')) := by
  rfl

/-- `τ̂`-feasibility (Definition L1082–1084): `x̂ ∈ X` satisfies `p(x̂) ≥ θ - τ̂`. -/
def IsTauFeasible {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  xHat ∈ P.X ∧ θ - τHat ≤ gmmProb P xHat

theorem isTauFeasible_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsTauFeasible P θ τHat xHat = (xHat ∈ P.X ∧ θ - τHat ≤ gmmProb P xHat) := by
  rfl

@[simp, grind =]
theorem isTauFeasible_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsTauFeasible P θ τHat xHat ↔ xHat ∈ P.X ∧ θ - τHat ≤ gmmProb P xHat := by
  rfl

/-- `τ̂`-optimality (Definition L1082–1084): `x̂` is `τ̂`-feasible and satisfies
`|⟪c, x*⟫ - ⟪c, x̂⟫| ≤ τ̂` relative to an optimal objective value `optVal P θ`. -/
def IsTauOptimal {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTauFeasible P θ τHat xHat ∧ |optVal P θ - ⟪P.c, xHat⟫_ℝ| ≤ τHat

theorem isTauOptimal_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsTauOptimal P θ τHat xHat =
      (IsTauFeasible P θ τHat xHat ∧ |optVal P θ - ⟪P.c, xHat⟫_ℝ| ≤ τHat) := by
  rfl

@[simp, grind =]
theorem isTauOptimal_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ τHat : ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    IsTauOptimal P θ τHat xHat ↔
      IsTauFeasible P θ τHat xHat ∧ |optVal P θ - ⟪P.c, xHat⟫_ℝ| ≤ τHat := by
  rfl

/-! ### 3. Section 1 Remarks: RHS Uncertainty, Affine Uncertainty, and Rank-Deficient Covariance -/

/-- Concatenate `x ∈ ℝ^n` and scalar `s ∈ ℝ` into `(x, s) ∈ EuclideanSpace ℝ (Fin (n + 1))`. -/
def snocVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp s)

theorem snocVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    snocVec x s = WithLp.toLp 2 (Fin.snoc x.ofLp s) := by
  rfl

@[simp]
theorem snocVec_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (i : Fin n) :
    snocVec x s i.castSucc = x i := by
  simp [snocVec]

@[simp]
theorem snocVec_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    snocVec x s (Fin.last n) = s := by
  simp [snocVec]

/-- Drop the last coordinate of `y ∈ ℝ^{n + 1}`, returning the first `n` coordinates in `ℝ^n`. -/
def initVec {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.init y.ofLp)

theorem initVec_def {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    initVec y = WithLp.toLp 2 (Fin.init y.ofLp) := by
  rfl

@[simp]
theorem initVec_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    initVec y i = y i.castSucc := by
  rfl

@[simp]
theorem initVec_snocVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    initVec (snocVec x s) = x := by
  ext i
  simp

@[simp]
theorem snocVec_initVec_last {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    snocVec (initVec y) (y (Fin.last n)) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

theorem inner_snocVec {n : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (s₁ s₂ : ℝ) :
    ⟪snocVec u₁ s₁, snocVec u₂ s₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + s₁ * s₂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, snocVec_castSucc, snocVec_last]
  congr 1
  exact mul_comm s₂ s₁

/-- Diagonal sign-flip matrix `diag(1, ..., 1, -1)` mapping `(ξ, b) ↦ (ξ, -b)`. -/
def randomRhsFlipMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (-1))

theorem randomRhsFlipMatrix_def (n : ℕ) :
    randomRhsFlipMatrix n = Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (-1)) := by
  rfl

private lemma randomRhsFlipMatrix_mul_self (n : ℕ) :
    randomRhsFlipMatrix n * randomRhsFlipMatrix n = 1 := by
  rw [randomRhsFlipMatrix, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma randomRhsFlipMatrix_toEuclideanLin (n : ℕ)
    (ξb : EuclideanSpace ℝ (Fin (n + 1))) :
    (randomRhsFlipMatrix n).toEuclideanLin ξb = snocVec (initVec ξb) (-(ξb (Fin.last n))) := by
  ext i
  change ((randomRhsFlipMatrix n).toLpLin 2 2 ξb).ofLp i = _
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, randomRhsFlipMatrix, Matrix.mulVec_diagonal]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma randomRhsFlipMatrix_conj_posDef {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) :
    (randomRhsFlipMatrix n * S * (randomRhsFlipMatrix n)ᵀ).PosDef := by
  have hinj : Function.Injective (randomRhsFlipMatrix n).vecMul := by
    intro x y hxy
    have hxy' : x ᵥ* randomRhsFlipMatrix n = y ᵥ* randomRhsFlipMatrix n := hxy
    have hDD := randomRhsFlipMatrix_mul_self n
    calc
      x = x ᵥ* (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := (Matrix.vecMul_one x).symm
      _ = x ᵥ* (randomRhsFlipMatrix n * randomRhsFlipMatrix n) := by rw [hDD]
      _ = (x ᵥ* randomRhsFlipMatrix n) ᵥ* randomRhsFlipMatrix n := by rw [Matrix.vecMul_vecMul]
      _ = (y ᵥ* randomRhsFlipMatrix n) ᵥ* randomRhsFlipMatrix n := by rw [hxy']
      _ = y ᵥ* (randomRhsFlipMatrix n * randomRhsFlipMatrix n) := by rw [← Matrix.vecMul_vecMul]
      _ = y := by rw [hDD, Matrix.vecMul_one]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same hinj

private lemma map_affine_multivariateGaussianMixtureMeasure {m n K : ℕ}
    (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin n))
    {S : Fin K → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ k, (S k).PosSemidef)
    (L : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    (TauCeti.Probability.multivariateGaussianMixtureMeasure w μ S).map
        (fun x ↦ L.toEuclideanLin x + c) =
      TauCeti.Probability.multivariateGaussianMixtureMeasure w
        (fun k ↦ L.toEuclideanLin (μ k) + c) (fun k ↦ L * S k * Lᵀ) := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ L.toEuclideanLin x + c
  have hf_meas : Measurable f :=
    (L.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  have hmap_sum : ∀ s : Finset (Fin K),
      (∑ k ∈ s, (w.weights k : ℝ≥0∞) • multivariateGaussian (μ k) (S k)).map f =
        ∑ k ∈ s, (w.weights k : ℝ≥0∞) •
          ((multivariateGaussian (μ k) (S k)).map f) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Measure.map_add _ _ hf_meas,
        Measure.map_smul, ih]
      exact hf_meas.aemeasurable
  rw [hmap_sum Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.map_affine_multivariateGaussian (μ k) (hS k) L c]

/-- Augmented `(n + 1)`-dimensional GMM chance-constrained problem for a random right-hand side
`(ξ, b_rand)` (`L345–L347`): decision variables `(x, x')` satisfy `x ∈ X` and `x' = 1`, objective
is `(c, 0)`, deterministic RHS is `0`, and `(ξ, -b_rand)` transforms via `randomRhsFlipMatrix n`.
-/
def randomRhsAugProblem {n K : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (w : StdSimplex ℝ≥0 (Fin K))
    (μJoint : Fin K → EuclideanSpace ℝ (Fin (n + 1)))
    (SJoint : Fin K → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    GmmChanceConstrainedProblem (n + 1) K where
  X := {y | initVec y ∈ X ∧ y (Fin.last n) = 1}
  c := snocVec c 0
  b := 0
  weights := w
  mu := fun k ↦ (randomRhsFlipMatrix n).toEuclideanLin (μJoint k)
  Sigma := fun k ↦ randomRhsFlipMatrix n * SJoint k * (randomRhsFlipMatrix n)ᵀ

/-- Section 1 Remark (`L345–L347`, random right-hand side, measure and `chanceProb` equivalence):
when `(ξ, b_rand)` has a `K`-component Gaussian mixture law on `EuclideanSpace ℝ (Fin (n + 1))`
with PSD component covariances, `gmmMeasure` of the augmented problem equals the linear pushforward
`(ξ, b_rand) ↦ (ξ, -b_rand)`, and `chanceProb` at `(x, 1)` equals `ℙ[⟪ξ, x⟫ ≤ b_rand]`. -/
theorem chanceProb_randomRhs_equiv {n K : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (w : StdSimplex ℝ≥0 (Fin K))
    (μJoint : Fin K → EuclideanSpace ℝ (Fin (n + 1)))
    {SJoint : Fin K → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : ∀ k, (SJoint k).PosSemidef) :
    let Paug := randomRhsAugProblem X c w μJoint SJoint
    let μJointMeasure := TauCeti.Probability.multivariateGaussianMixtureMeasure w μJoint SJoint
    gmmMeasure Paug = μJointMeasure.map (randomRhsFlipMatrix n).toEuclideanLin ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        chanceProb Paug (snocVec x 1) =
          μJointMeasure.real {ξb | ⟪initVec ξb, x⟫_ℝ ≤ ξb (Fin.last n)} := by
  intro Paug μJointMeasure
  have hmap : gmmMeasure Paug = μJointMeasure.map (randomRhsFlipMatrix n).toEuclideanLin := by
    have hm := map_affine_multivariateGaussianMixtureMeasure w μJoint hS
      (randomRhsFlipMatrix n) 0
    simp only [add_zero] at hm
    rw [gmmMeasure_def]
    dsimp only [Paug, randomRhsAugProblem]
    rw [← hm]
  refine ⟨hmap, fun x ↦ ?_⟩
  have hlin_meas : Measurable (randomRhsFlipMatrix n).toEuclideanLin :=
    (randomRhsFlipMatrix n).toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hset_meas : MeasurableSet
      {η : EuclideanSpace ℝ (Fin (n + 1)) | ⟪η, snocVec x 1⟫_ℝ ≤ (0 : ℝ)} :=
    measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const
  have hb0 : Paug.b = 0 := rfl
  rw [chanceProb_def, hmap, hb0, measureReal_def, Measure.map_apply hlin_meas hset_meas,
    ← measureReal_def]
  congr 1
  ext ξb
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, randomRhsFlipMatrix_toEuclideanLin,
    inner_snocVec, mul_one]
  constructor <;> intro h <;> linarith

/-- Section 1 Remark (`L345–L347`, random right-hand side, `feasibleSet` and `optVal` equivalence):
when `(ξ, b_rand)` has positive-definite component covariances, the augmented problem satisfies
`AssumptionPosDef`, preserves feasibility under `x ↦ (x, 1)`, and preserves `optVal`. -/
theorem optVal_randomRhs_equiv {n K : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (w : StdSimplex ℝ≥0 (Fin K))
    (μJoint : Fin K → EuclideanSpace ℝ (Fin (n + 1)))
    {SJoint : Fin K → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hpos : ∀ k, (SJoint k).PosDef) (θ : ℝ) :
    let Paug := randomRhsAugProblem X c w μJoint SJoint
    let μJointMeasure := TauCeti.Probability.multivariateGaussianMixtureMeasure w μJoint SJoint
    AssumptionPosDef Paug ∧
      (∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        y ∈ feasibleSet Paug θ ↔
          ∃ x ∈ X, y = snocVec x 1 ∧
            θ ≤ μJointMeasure.real {ξb | ⟪initVec ξb, x⟫_ℝ ≤ ξb (Fin.last n)}) ∧
      optVal Paug θ =
        sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪c, x⟫_ℝ) ''
          {x ∈ X | θ ≤ μJointMeasure.real {ξb | ⟪initVec ξb, x⟫_ℝ ≤ ξb (Fin.last n)}}) := by
  intro Paug μJointMeasure
  have hPaug_pos : AssumptionPosDef Paug := fun k ↦ randomRhsFlipMatrix_conj_posDef (hpos k)
  have hS : ∀ k, (SJoint k).PosSemidef := fun k ↦ (hpos k).posSemidef
  have hch := (chanceProb_randomRhs_equiv X c w μJoint hS).2
  have hfeas : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      y ∈ feasibleSet Paug θ ↔
        ∃ x ∈ X, y = snocVec x 1 ∧
          θ ≤ μJointMeasure.real {ξb | ⟪initVec ξb, x⟫_ℝ ≤ ξb (Fin.last n)} := by
    intro y
    rw [mem_feasibleSet_iff]
    constructor
    · rintro ⟨⟨hyX, hy1⟩, hyProb⟩
      refine ⟨initVec y, hyX, ?_, ?_⟩
      · conv_lhs => rw [← snocVec_initVec_last y, hy1]
      · have hy_eq : y = snocVec (initVec y) 1 := by
          conv_lhs => rw [← snocVec_initVec_last y, hy1]
        rw [hy_eq, ← chanceProb_eq_gmmProb Paug hPaug_pos, hch] at hyProb
        exact hyProb
    · rintro ⟨x, hxX, rfl, hxProb⟩
      refine ⟨⟨by simpa [Paug, randomRhsAugProblem] using hxX, by simp⟩, ?_⟩
      rw [← chanceProb_eq_gmmProb Paug hPaug_pos, hch]
      exact hxProb
  refine ⟨hPaug_pos, hfeas, ?_⟩
  rw [optVal_def]
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hxX, rfl, hxProb⟩ := (hfeas y).mp hy
    refine ⟨x, ⟨hxX, hxProb⟩, ?_⟩
    dsimp only [Paug, randomRhsAugProblem]
    rw [inner_snocVec, zero_mul, add_zero]
  · rintro ⟨x, ⟨hxX, hxProb⟩, rfl⟩
    refine ⟨snocVec x 1, (hfeas (snocVec x 1)).mpr ⟨x, hxX, rfl, hxProb⟩, ?_⟩
    dsimp only [Paug, randomRhsAugProblem]
    rw [inner_snocVec, zero_mul, add_zero]

/-- Concatenate `x ∈ ℝ^{m'}` and `x' ∈ ℝ^m` into `(x, x') ∈ EuclideanSpace ℝ (Fin (m' + m))`. -/
def appendVec {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m')) (x' : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m' + m)) :=
  WithLp.toLp 2 (Fin.append x.ofLp x'.ofLp)

theorem appendVec_def {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m'))
    (x' : EuclideanSpace ℝ (Fin m)) :
    appendVec x x' = WithLp.toLp 2 (Fin.append x.ofLp x'.ofLp) := by
  rfl

@[simp]
theorem appendVec_castAdd {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m'))
    (x' : EuclideanSpace ℝ (Fin m)) (i : Fin m') :
    appendVec x x' (Fin.castAdd m i) = x i := by
  simp [appendVec]

@[simp]
theorem appendVec_natAdd {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m'))
    (x' : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    appendVec x x' (Fin.natAdd m' j) = x' j := by
  simp [appendVec]

/-- First `m'` coordinates of `y ∈ EuclideanSpace ℝ (Fin (m' + m))`. -/
def fstVec {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) : EuclideanSpace ℝ (Fin m') :=
  WithLp.toLp 2 (fun i ↦ y (Fin.castAdd m i))

theorem fstVec_def {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) :
    fstVec y = WithLp.toLp 2 (fun i ↦ y (Fin.castAdd m i)) := by
  rfl

@[simp]
theorem fstVec_apply {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) (i : Fin m') :
    fstVec y i = y (Fin.castAdd m i) := by
  rfl

/-- Last `m` coordinates of `y ∈ EuclideanSpace ℝ (Fin (m' + m))`. -/
def sndVec {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ y (Fin.natAdd m' j))

theorem sndVec_def {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) :
    sndVec y = WithLp.toLp 2 (fun j ↦ y (Fin.natAdd m' j)) := by
  rfl

@[simp]
theorem sndVec_apply {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) (j : Fin m) :
    sndVec y j = y (Fin.natAdd m' j) := by
  rfl

@[simp]
theorem fstVec_appendVec {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m'))
    (x' : EuclideanSpace ℝ (Fin m)) :
    fstVec (appendVec x x') = x := by
  ext i
  simp

@[simp]
theorem sndVec_appendVec {m' m : ℕ} (x : EuclideanSpace ℝ (Fin m'))
    (x' : EuclideanSpace ℝ (Fin m)) :
    sndVec (appendVec x x') = x' := by
  ext j
  simp

@[simp]
theorem appendVec_fstVec_sndVec {m' m : ℕ} (y : EuclideanSpace ℝ (Fin (m' + m))) :
    appendVec (fstVec y) (sndVec y) = y := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

theorem inner_appendVec {m' m : ℕ} (u₁ v₁ : EuclideanSpace ℝ (Fin m'))
    (u₂ v₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪appendVec u₁ u₂, appendVec v₁ v₂⟫_ℝ = ⟪u₁, v₁⟫_ℝ + ⟪u₂, v₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, appendVec_castAdd, appendVec_natAdd]

/-- Block embedding matrix `[[0], [I_m]] ∈ ℝ^{(m' + m) × m}` mapping `ξ ↦ (0, ξ)`. -/
def embedRightMatrix (m' m : ℕ) : Matrix (Fin (m' + m)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = Fin.natAdd m' j then 1 else 0

theorem embedRightMatrix_def (m' m : ℕ) :
    embedRightMatrix m' m = Matrix.of (fun i j ↦ if i = Fin.natAdd m' j then 1 else 0) := by
  rfl

private lemma embedRightMatrix_toEuclideanLin {m' m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    (embedRightMatrix m' m).toEuclideanLin ξ = appendVec (0 : EuclideanSpace ℝ (Fin m')) ξ := by
  ext k
  change ((embedRightMatrix m' m).toLpLin 2 2 ξ).ofLp k = _
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Matrix.mulVec, dotProduct, embedRightMatrix, Matrix.of_apply,
      appendVec_castAdd, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : Fin.castAdd m i ≠ Fin.natAdd m' r := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [hne]
  · simp only [Matrix.mulVec, dotProduct, embedRightMatrix, Matrix.of_apply,
      appendVec_natAdd]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      have hne : Fin.natAdd m' j ≠ Fin.natAdd m' r := fun heq ↦ hr (by
        have hval := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at hval
        exact Fin.ext (by omega))
      simp [hne]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim

private lemma embedRightMatrix_transpose_mulVec {m' m : ℕ}
    (x : EuclideanSpace ℝ (Fin m')) (x' : EuclideanSpace ℝ (Fin m)) :
    (embedRightMatrix m' m)ᵀ *ᵥ (appendVec x x').ofLp = x'.ofLp := by
  ext j
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, embedRightMatrix,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.natAdd m' j)]
  · simp
  · intro i _ hi
    have hne : i ≠ Fin.natAdd m' j := hi
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

private lemma mul_transpose_posSemidef {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (L * S * Lᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L

/-- Augmented `(m' + m)`-dimensional GMM chance-constrained problem for a general affine random
constraint `⟪ξ, H x + h⟫ + ⟪a, x⟫ ≤ b` (`L348`): decision variables `(x, x') ∈ ℝ^{m'} × ℝ^m`
satisfy `x ∈ X` and `x' = H x + h`, objective is `(c, 0)`, RHS is `b`, and the augmented random
vector `(a, ξ)` has mean `(a, μ_k)` and block covariance `[[0, 0], [0, Σ_k]]`. -/
def affineCoeffAugProblem {m m' K : ℕ} (X : Set (EuclideanSpace ℝ (Fin m')))
    (c : EuclideanSpace ℝ (Fin m')) (H : Matrix (Fin m) (Fin m') ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m')) (b : ℝ)
    (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin m))
    (S : Fin K → Matrix (Fin m) (Fin m) ℝ) :
    GmmChanceConstrainedProblem (m' + m) K where
  X := {y | fstVec y ∈ X ∧ sndVec y = H.toEuclideanLin (fstVec y) + h}
  c := appendVec c 0
  b := b
  weights := w
  mu := fun k ↦ appendVec a (μ k)
  Sigma := fun k ↦ embedRightMatrix m' m * S k * (embedRightMatrix m' m)ᵀ

/-- Section 1 Remark (`L348`, general affine LHS uncertainty, measure and `chanceProb` reduction):
for any `K`-component GMM `ξ` on `ℝ^m` with PSD covariances, `affineCoeffAugProblem` has PSD
covariances with zero `m' × m'` top-left block (`quadForm (Paug.Sigma k) (appendVec x x') =
quadForm (S k) x'`, linking directly to Remark 1 `posSemidef_quadStd_spectral_reduction`),
`gmmMeasure` equals the affine pushforward `ξ ↦ (a, ξ)`, and `chanceProb` at `(x, H x + h)` equals
`ℙ[⟪ξ, H x + h⟫ + ⟪a, x⟫ ≤ b]`. -/
theorem chanceProb_affineCoeff_equiv {m m' K : ℕ} (X : Set (EuclideanSpace ℝ (Fin m')))
    (c : EuclideanSpace ℝ (Fin m')) (H : Matrix (Fin m) (Fin m') ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m')) (b : ℝ)
    (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin m))
    {S : Fin K → Matrix (Fin m) (Fin m) ℝ} (hS : ∀ k, (S k).PosSemidef) :
    let Paug := affineCoeffAugProblem X c H h a b w μ S
    let μΞ := TauCeti.Probability.multivariateGaussianMixtureMeasure w μ S
    (∀ k, (Paug.Sigma k).PosSemidef) ∧
      (∀ k (x : EuclideanSpace ℝ (Fin m')) (x' : EuclideanSpace ℝ (Fin m)),
        quadForm (Paug.Sigma k) (appendVec x x') = quadForm (S k) x') ∧
      gmmMeasure Paug = μΞ.map (fun ξ ↦ appendVec a ξ) ∧
      ∀ x : EuclideanSpace ℝ (Fin m'),
        chanceProb Paug (appendVec x (H.toEuclideanLin x + h)) =
          μΞ.real {ξ | ⟪ξ, H.toEuclideanLin x + h⟫_ℝ + ⟪a, x⟫_ℝ ≤ b} := by
  intro Paug μΞ
  have hPaug_psd : ∀ k, (Paug.Sigma k).PosSemidef := fun k ↦
    mul_transpose_posSemidef (embedRightMatrix m' m) (hS k)
  have hquad : ∀ k (x : EuclideanSpace ℝ (Fin m')) (x' : EuclideanSpace ℝ (Fin m)),
      quadForm (Paug.Sigma k) (appendVec x x') = quadForm (S k) x' := by
    intro k x x'
    let L := embedRightMatrix m' m
    rw [quadForm_def, quadForm_def, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    change ((L * S k * Lᵀ) *ᵥ (appendVec x x').ofLp) ⬝ᵥ star (appendVec x x').ofLp =
      (S k *ᵥ x'.ofLp) ⬝ᵥ star x'.ofLp
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [embedRightMatrix_transpose_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, embedRightMatrix_transpose_mulVec, dotProduct_comm]
  have hshift : ∀ v : EuclideanSpace ℝ (Fin m),
      (embedRightMatrix m' m).toEuclideanLin v + appendVec a 0 = appendVec a v := fun v ↦ by
    rw [embedRightMatrix_toEuclideanLin]
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  have hmap : gmmMeasure Paug = μΞ.map (fun ξ ↦ appendVec a ξ) := by
    have hm := map_affine_multivariateGaussianMixtureMeasure w μ hS
      (embedRightMatrix m' m) (appendVec a 0)
    have hfun : (fun ξ ↦ (embedRightMatrix m' m).toEuclideanLin ξ + appendVec a 0) =
        fun ξ ↦ appendVec a ξ := funext hshift
    have hmu : (fun k ↦ (embedRightMatrix m' m).toEuclideanLin (μ k) + appendVec a 0) =
        fun k ↦ appendVec a (μ k) := funext fun k ↦ hshift (μ k)
    rw [hfun, hmu] at hm
    rw [gmmMeasure_def]
    dsimp only [Paug, affineCoeffAugProblem]
    rw [← hm]
  refine ⟨hPaug_psd, hquad, hmap, fun x ↦ ?_⟩
  have hmap_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ appendVec a ξ) := by
    have hfun : (fun ξ ↦ appendVec a ξ) =
        fun ξ ↦ (embedRightMatrix m' m).toEuclideanLin ξ + appendVec a 0 :=
      (funext hshift).symm
    rw [hfun]
    exact ((embedRightMatrix m' m).toEuclideanLin.toContinuousLinearMap.continuous.add
      continuous_const).measurable
  have hset_meas : MeasurableSet {η : EuclideanSpace ℝ (Fin (m' + m)) |
      ⟪η, appendVec x (H.toEuclideanLin x + h)⟫_ℝ ≤ b} :=
    measurableSet_le (continuous_id.inner continuous_const).measurable measurable_const
  have hb : Paug.b = b := rfl
  rw [chanceProb_def, hmap, hb, measureReal_def, Measure.map_apply hmap_meas hset_meas,
    ← measureReal_def]
  congr 1
  ext ξ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, inner_appendVec]
  rw [add_comm]

/-- Section 1 Remark (`L348`, general affine LHS uncertainty, feasible set and `optVal` reduction):
the augmented chance-constrained feasible set and optimal objective value under `chanceProb Paug`
coincide with the original affine chance-constrained problem. -/
theorem optVal_affineCoeff_equiv {m m' K : ℕ} (X : Set (EuclideanSpace ℝ (Fin m')))
    (c : EuclideanSpace ℝ (Fin m')) (H : Matrix (Fin m) (Fin m') ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (a : EuclideanSpace ℝ (Fin m')) (b : ℝ)
    (w : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin m))
    {S : Fin K → Matrix (Fin m) (Fin m) ℝ} (hS : ∀ k, (S k).PosSemidef) (θ : ℝ) :
    let Paug := affineCoeffAugProblem X c H h a b w μ S
    let μΞ := TauCeti.Probability.multivariateGaussianMixtureMeasure w μ S
    (∀ y : EuclideanSpace ℝ (Fin (m' + m)),
      y ∈ Paug.X ∧ θ ≤ chanceProb Paug y ↔
        ∃ x ∈ X, y = appendVec x (H.toEuclideanLin x + h) ∧
          θ ≤ μΞ.real {ξ | ⟪ξ, H.toEuclideanLin x + h⟫_ℝ + ⟪a, x⟫_ℝ ≤ b}) ∧
      sInf ((fun y : EuclideanSpace ℝ (Fin (m' + m)) ↦ ⟪Paug.c, y⟫_ℝ) ''
          {y ∈ Paug.X | θ ≤ chanceProb Paug y}) =
        sInf ((fun x : EuclideanSpace ℝ (Fin m') ↦ ⟪c, x⟫_ℝ) ''
          {x ∈ X | θ ≤ μΞ.real {ξ | ⟪ξ, H.toEuclideanLin x + h⟫_ℝ + ⟪a, x⟫_ℝ ≤ b}}) := by
  intro Paug μΞ
  have hch := (chanceProb_affineCoeff_equiv X c H h a b w μ hS).2.2.2
  have hfeas : ∀ y : EuclideanSpace ℝ (Fin (m' + m)),
      y ∈ Paug.X ∧ θ ≤ chanceProb Paug y ↔
        ∃ x ∈ X, y = appendVec x (H.toEuclideanLin x + h) ∧
          θ ≤ μΞ.real {ξ | ⟪ξ, H.toEuclideanLin x + h⟫_ℝ + ⟪a, x⟫_ℝ ≤ b} := by
    intro y
    constructor
    · rintro ⟨⟨hyX, hyEq⟩, hyProb⟩
      refine ⟨fstVec y, hyX, ?_, ?_⟩
      · conv_lhs => rw [← appendVec_fstVec_sndVec y, hyEq]
      · have hy_eq : y = appendVec (fstVec y) (H.toEuclideanLin (fstVec y) + h) := by
          conv_lhs => rw [← appendVec_fstVec_sndVec y, hyEq]
        rw [hy_eq, hch] at hyProb
        exact hyProb
    · rintro ⟨x, hxX, rfl, hxProb⟩
      refine ⟨⟨by simpa [Paug, affineCoeffAugProblem] using hxX, by simp⟩, ?_⟩
      rw [hch]
      exact hxProb
  refine ⟨hfeas, ?_⟩
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hxX, rfl, hxProb⟩ := (hfeas y).mp hy
    refine ⟨x, ⟨hxX, hxProb⟩, ?_⟩
    dsimp only [Paug, affineCoeffAugProblem]
    rw [inner_appendVec, inner_zero_left, add_zero]
  · rintro ⟨x, ⟨hxX, hxProb⟩, rfl⟩
    refine ⟨appendVec x (H.toEuclideanLin x + h),
      (hfeas _).mpr ⟨x, hxX, rfl, hxProb⟩, ?_⟩
    dsimp only [Paug, affineCoeffAugProblem]
    rw [inner_appendVec, inner_zero_left, add_zero]


/-- Remark 1: any symmetric positive-semidefinite covariance
matrix `S` admits an orthonormal eigenbasis `Q` diagonalizing `S` with nonnegative eigenvalues
`λ_i`; letting `y = Qᵀ x` (coefficients in the eigenbasis), the quadratic form splits onto the
positive eigenvalue support `{i | 0 < λ_i}` so `xᵀ S x = ∑_{i : λ_i > 0} λ_i y_i^2`, which is
strictly positive whenever the active subvector `y'` is nonzero. -/
theorem posSemidef_quadStd_spectral_reduction {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    let hH : S.IsHermitian := hS.isHermitian
    let eBasis := hH.eigenvectorBasis
    let y : Fin n → ℝ := fun i ↦ ⟪eBasis i, x⟫_ℝ
    (∀ i, 0 ≤ hH.eigenvalues i) ∧
      quadForm S x = ∑ i with 0 < hH.eigenvalues i, hH.eigenvalues i * (y i) ^ 2 ∧
      ((∃ i, 0 < hH.eigenvalues i ∧ y i ≠ 0) →
        0 < ∑ i with 0 < hH.eigenvalues i, hH.eigenvalues i * (y i) ^ 2) := by
  classical
  intro hH eBasis y
  have heig_nn : ∀ i, 0 ≤ hH.eigenvalues i := hS.eigenvalues_nonneg
  have hdecomp : x = ∑ i, y i • eBasis i := by
    simpa [y] using (eBasis.sum_repr' x).symm
  have hinner : quadForm S x = ∑ i, hH.eigenvalues i * (y i) ^ 2 := by
    rw [quadForm]
    conv_lhs => rw [hdecomp]
    rw [show eBasis = hH.eigenvectorBasis from rfl,
      hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis y]
    simp [y, Real.norm_eq_abs, sq_abs]
  have hsum_pos : ∑ i, hH.eigenvalues i * (y i) ^ 2 =
      ∑ i with 0 < hH.eigenvalues i, hH.eigenvalues i * (y i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < hH.eigenvalues i)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < hH.eigenvalues i),
        hH.eigenvalues i * (y i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : hH.eigenvalues i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
      have heq : hH.eigenvalues i = 0 := le_antisymm hle (heig_nn i)
      simp [heq]
    rw [hzero, add_zero]
  refine ⟨heig_nn, hinner.trans hsum_pos, ?_⟩
  rintro ⟨i₀, hi₀_pos, hi₀_ne⟩
  have hterm_pos : 0 < hH.eigenvalues i₀ * (y i₀) ^ 2 := mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀_ne)
  have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ 0 < hH.eigenvalues i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_pos⟩
  exact hterm_pos.trans_le
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (heig_nn i) (sq_nonneg _)) hmem)

/-! ### 4. Proposition 1: Exact Mixed-Bilinear-Quadratic Reformulation -/

/-- Exact reformulation feasible predicate lifting `x ∈ P(θ)` to
`(x, z, ζ, λ)` with `x ∈ X`, `ζ ∈ [0, 1]^K`, `λ ∈ ℝ_+^K`, `∑ w_k ζ_k ≥ θ`, `Φ(z_k) ≥ ζ_k`,
`b - ⟪μ_k, x⟫ ≥ z_k λ_k`, and `xᵀ Σ_k x = λ_k^2`. -/
def IntermediateFeasible {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z ζ lam : Fin K → ℝ) : Prop :=
  x ∈ P.X ∧
    (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
    (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k : Fin K, 0 ≤ lam k) ∧
    (∀ k : Fin K, ζ k ≤ cdf (gaussianReal 0 1) (z k)) ∧
    (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
    (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)

theorem intermediateFeasible_def {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z ζ lam : Fin K → ℝ) :
    IntermediateFeasible P θ x z ζ lam =
      (x ∈ P.X ∧
        (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, ζ k ≤ cdf (gaussianReal 0 1) (z k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2)) := by
  rfl

@[simp, grind =]
theorem intermediateFeasible_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z ζ lam : Fin K → ℝ) :
    IntermediateFeasible P θ x z ζ lam ↔
      x ∈ P.X ∧
        (∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k) ≥ θ ∧
        (∀ k : Fin K, ζ k ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k : Fin K, 0 ≤ lam k) ∧
        (∀ k : Fin K, ζ k ≤ cdf (gaussianReal 0 1) (z k)) ∧
        (∀ k : Fin K, z k * lam k ≤ P.b - ⟪P.mu k, x⟫_ℝ) ∧
        (∀ k : Fin K, quadForm (P.Sigma k) x = (lam k) ^ 2) := by
  rfl

/-- **Proposition 1 (`\label{prop:reformulation0}`, projection equivalence)**: under
`AssumptionPosDef P` and `θ ∈ (0, 1)`, a decision vector `x` is feasible for `(1)` if and only if
there exist auxiliary variables `(z, ζ, λ)` making `(x, z, ζ, λ)` feasible for `(4)`. -/
theorem intermediate_feasible_iff {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ feasibleSet P θ ↔ ∃ z ζ lam : Fin K → ℝ, IntermediateFeasible P θ x z ζ lam := by
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  constructor
  · rintro ⟨hxX, hxP⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hb_nn : 0 ≤ P.b := by
        by_contra hb_neg
        have hzero : gmmProb P 0 = 0 := by
          simp [gmmProb_def, compProb_zero, not_le.mp hb_neg]
        linarith
      let qθ : ℝ := (gaussianReal 0 1).quantile θ
      have hcdf_q : cdf (gaussianReal 0 1) qθ = θ :=
        Measure.cdf_quantile (gaussianReal 0 1)
          (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
          hθ0 hθ1
      refine ⟨fun _ ↦ qθ, fun _ ↦ θ, fun _ ↦ 0, hxX, ?_,
        fun _ ↦ ⟨hθ0.le, hθ1.le⟩, fun _ ↦ le_rfl, fun _ ↦ hcdf_q.ge, ?_, ?_⟩
      · exact ge_of_eq <| calc
          ∑ k : Fin K, (P.weights.weights k : ℝ) * θ
            = (∑ k : Fin K, (P.weights.weights k : ℝ)) * θ := (Finset.sum_mul _ _ _).symm
          _ = 1 * θ := by rw [hw_sum]
          _ = θ := one_mul θ
      · intro k; simp [hb_nn]
      · intro k; simp
    · let z : Fin K → ℝ := fun k ↦ (P.b - ⟪P.mu k, x⟫_ℝ) / quadStd (P.Sigma k) x
      let ζ : Fin K → ℝ := fun k ↦ cdf (gaussianReal 0 1) (z k)
      let lam : Fin K → ℝ := fun k ↦ quadStd (P.Sigma k) x
      refine ⟨z, ζ, lam, hxX, ?_, ?_, fun k ↦ quadStd_nonneg _ _, fun _ ↦ le_rfl, ?_, ?_⟩
      · simpa [gmmProb_def, compProb_of_ne_zero _ _ _ hx0, z, ζ] using hxP
      · intro k; exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      · intro k
        have hlam_pos : 0 < lam k := quadStd_pos_of_posDef (hpos k) hx0
        simp only [z, lam, div_mul_cancel₀ _ hlam_pos.ne', le_rfl]
      · intro k
        exact (quadStd_sq_of_posSemidef (hpos k).posSemidef x).symm
  · rintro ⟨z, ζ, lam, hxX, hsum, hζ01, hlam_nn, hcdf, hbil, hquad⟩
    refine ⟨hxX, ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hK_ne : Nonempty (Fin K) := P.weights.nonempty
      have hlam0 : ∀ k, lam k = 0 := fun k ↦ by
        have hsq : (lam k) ^ 2 = 0 := by simpa using (hquad k).symm
        exact sq_eq_zero_iff.mp hsq
      have hb_nn : 0 ≤ P.b := by
        obtain ⟨k0⟩ := hK_ne
        simpa [hlam0 k0] using hbil k0
      have hp1 : gmmProb P 0 = 1 := by
        simp [gmmProb_def, compProb_zero, hb_nn, hw_sum]
      linarith
    · have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by
        have hqpos : 0 < quadForm (P.Sigma k) x := quadForm_pos_of_posDef (hpos k) hx0
        have hsq_pos : 0 < (lam k) ^ 2 := by linarith [hquad k]
        exact lt_of_le_of_ne (hlam_nn k) (fun h ↦ by simp [← h] at hsq_pos)
      have hlam_eq : ∀ k, lam k = quadStd (P.Sigma k) x := fun k ↦ by
        have hsq : (lam k) ^ 2 = (quadStd (P.Sigma k) x) ^ 2 := by
          rw [← hquad k, quadStd_sq_of_posSemidef (hpos k).posSemidef x]
        nlinarith [hlam_nn k, quadStd_nonneg (P.Sigma k) x]
      have hz_le : ∀ k, z k ≤ (P.b - ⟪P.mu k, x⟫_ℝ) / quadStd (P.Sigma k) x := fun k ↦ by
        rw [← hlam_eq k]
        exact (le_div_iff₀ (hlam_pos k)).mpr (hbil k)
      have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero |>.monotone
      calc θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k := hsum
        _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * cdf (gaussianReal 0 1) (z k) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcdf k)
              (P.weights.weights k).coe_nonneg
        _ ≤ gmmProb P x := by
            rw [gmmProb_def]
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
              (P.weights.weights k).coe_nonneg
            rw [compProb_of_ne_zero _ _ _ hx0]
            exact hmono (hz_le k)

/-- **Proposition 1 (`\label{prop:reformulation0}`, optimal-value equivalence)**: the optimal value
`optVal P θ` of `(1)` equals the infimum of `⟪c, x⟫` over all tuples `(x, z, ζ, λ)` satisfying
`IntermediateFeasible P θ x z ζ lam`. -/
theorem optVal_eq_intermediate {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hpos : AssumptionPosDef P) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    optVal P θ =
      sInf {v : ℝ | ∃ x z ζ lam, IntermediateFeasible P θ x z ζ lam ∧ v = ⟪P.c, x⟫_ℝ} := by
  rw [optVal_def]
  congr 1
  ext v
  simp only [Set.mem_image, mem_feasibleSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, ζ, lam, hfeas⟩ := (intermediate_feasible_iff P hpos hθ0 hθ1 x).mp hx
    exact ⟨x, z, ζ, lam, hfeas, rfl⟩
  · rintro ⟨x, z, ζ, lam, hfeas, rfl⟩
    exact ⟨x, (intermediate_feasible_iff P hpos hθ0 hθ1 x).mpr ⟨z, ζ, lam, hfeas⟩, rfl⟩

end Papers.arxiv_2511_16960
