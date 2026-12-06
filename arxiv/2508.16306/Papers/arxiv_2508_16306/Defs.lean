module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Core Definitions for KL-Convergence of Diffusion Models (`arXiv:2508.16306v1`)

This module defines the standing stochastic processes, Gaussian-smoothed densities, score
functions, differential operators, Probability Flow ODE maps, Algorithm 1 transition kernels and
marginal distributions, discretization grid predicates, and standing assumptions for
`arXiv:2508.16306v1` on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2508_16306.ouVariance`, `Papers.arxiv_2508_16306.rescaledVariance`:
  forward Ornstein–Uhlenbeck variance `1 - e^{-2t}` and rescaled variance `e^{2t} - 1`.
* `Papers.arxiv_2508_16306.forwardOUKernel`, `Papers.arxiv_2508_16306.ouMarginal`,
  `Papers.arxiv_2508_16306.ouDensity`: forward OU transition kernel, marginal law `p_t`, and
  Lebesgue density.
* `Papers.arxiv_2508_16306.rescaledOUKernel`, `Papers.arxiv_2508_16306.rescaledMarginal`,
  `Papers.arxiv_2508_16306.rescaledDensity`, `Papers.arxiv_2508_16306.posteriorMeasure`:
  rescaled forward process `z(t) = y + √(e^{2t} - 1) η`, marginal law `q_t`, Lebesgue density,
  and posterior measure `P_{Y | Z = z}`.
* `Papers.arxiv_2508_16306.score`, `Papers.arxiv_2508_16306.rescaledScore`,
  `Papers.arxiv_2508_16306.rescaledScoreJacobian`, `Papers.arxiv_2508_16306.scalarLaplacian`,
  `Papers.arxiv_2508_16306.vecLaplacian`: true score `s(t, x)`, rescaled score `s_r(t, z)`,
  spatial Jacobian `∇ s_r(t, z)`, and scalar/vector spatial Laplacians.
* `Papers.arxiv_2508_16306.pfODEField`, `Papers.arxiv_2508_16306.pfFlow`,
  `Papers.arxiv_2508_16306.rescaledPFODEField`, `Papers.arxiv_2508_16306.rescaledPFFlow`,
  `Papers.arxiv_2508_16306.rescaledScoreMaterialDeriv`: Probability Flow ODE vector fields,
  flow maps, and total derivative `s'_r(t, z)` along the rescaled Probability Flow ODE.
* `Papers.arxiv_2508_16306.stepSize`, `Papers.arxiv_2508_16306.IsValidGrid`,
  `Papers.arxiv_2508_16306.IsStepSchedule`: discretization grid `0 < δ = t_0 < ... < t_{K+1} = T`
  and step-size schedule `h_k = c min(1, t_k)`.
* `Papers.arxiv_2508_16306.trueMidpoint`, `Papers.arxiv_2508_16306.discretizedTrueMidpoint`,
  `Papers.arxiv_2508_16306.empiricalMidpoint`, `Papers.arxiv_2508_16306.rescaledTrueMidpoint`,
  `Papers.arxiv_2508_16306.rescaledDiscretizedMidpoint`: exact, discretized-true, and empirical
  two-step ODE midpoints at `t_{k-2}` in original and rescaled coordinates.
* `Papers.arxiv_2508_16306.noisingStepMeasure`, `Papers.arxiv_2508_16306.noisingStepKernel`,
  `Papers.arxiv_2508_16306.trueStepMeasure`, `Papers.arxiv_2508_16306.empiricalStepMeasure`,
  `Papers.arxiv_2508_16306.algMarginal`: forward-noising transition kernel and Algorithm 1
  reverse-generation marginal laws `p̂_{t_k}`.
* `Papers.arxiv_2508_16306.ScoreEstimationBound`, `Papers.arxiv_2508_16306.HasSecondMoment`,
  `Papers.arxiv_2508_16306.laplacianConstant`: Assumption 2.1, Assumption 2.2, and the dimension
  constant `C_d` from Lemma A.15.

## Source correspondence

* `main.tex`, Eq. (1) (lines 82–86), Eq. (3) (lines 94–97), Eq. (4) (lines 103–107).
* `main.tex`, Assumption 2.1 (lines 112–121) and Assumption 2.2 (lines 123–126).
* `main.tex`, Algorithm 1 (lines 143–160) and Figure 1 (lines 166–204).
* `main.tex`, Eq. (13) (lines 480–490), Eq. (14) (lines 491–494), Eq. (15) (lines 496–500),
  and Lemma A.15 (lines 841–848).

## Formalization Notes

* Algorithm 1 (`main.tex`, lines 143–160): the pseudocode initializes `p̂'_{t_K} = N(0, I_d)`
  (line 147) and loops `k = K, K - 1, ..., 1` (line 149, which at `k = 1` would reference `h_0`
  and produce `x̂'_0`), whereas the paper's setup (`main.tex`, line 140), output/joint-density
  lines (`main.tex`, lines 156, 158), Figure 1 (`main.tex`, line 190), and KL chain-rule proof
  (`main.tex`, lines 239–242, 1136–1143) initialize at `t_{K+1} = T` and iterate
  `k = K + 1, ..., 2` down to `x̂'_1` at `t_1`. `algMarginal` implements this consistent
  `k = K + 1, ..., 2` recursion.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Forward Ornstein–Uhlenbeck and Rescaled Variances -/

/-- Variance `1 - e^{-2t}` of the forward Ornstein–Uhlenbeck conditional Gaussian `x(t) | y`
(`Eq. (1)`). -/
def ouVariance (t : ℝ) : ℝ :=
  1 - Real.exp (-2 * t)

theorem ouVariance_def (t : ℝ) : ouVariance t = 1 - Real.exp (-2 * t) := by
  rfl

@[simp]
theorem ouVariance_zero : ouVariance 0 = 0 := by
  simp [ouVariance]

theorem ouVariance_pos {t : ℝ} (ht : 0 < t) : 0 < ouVariance t := by
  rw [ouVariance_def, sub_pos, Real.exp_lt_one_iff]
  linarith

theorem ouVariance_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ouVariance t := by
  rw [ouVariance_def, sub_nonneg, Real.exp_le_one_iff]
  linarith

theorem ouVariance_lt_one (t : ℝ) : ouVariance t < 1 := by
  rw [ouVariance_def]
  linarith [Real.exp_pos (-2 * t)]

/-- Variance `e^{2t} - 1` of the rescaled forward process `z(t) = e^t x(t) = y + √(e^{2t} - 1) η`
(`Eq. (13)`). -/
def rescaledVariance (t : ℝ) : ℝ :=
  Real.exp (2 * t) - 1

theorem rescaledVariance_def (t : ℝ) : rescaledVariance t = Real.exp (2 * t) - 1 := by
  rfl

@[simp]
theorem rescaledVariance_zero : rescaledVariance 0 = 0 := by
  simp [rescaledVariance]

theorem rescaledVariance_pos {t : ℝ} (ht : 0 < t) : 0 < rescaledVariance t := by
  rw [rescaledVariance_def, sub_pos, Real.one_lt_exp_iff]
  linarith

theorem rescaledVariance_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rescaledVariance t := by
  rw [rescaledVariance_def, sub_nonneg, Real.one_le_exp_iff]
  linarith

theorem rescaledVariance_eq_exp_mul_ouVariance (t : ℝ) :
    rescaledVariance t = Real.exp (2 * t) * ouVariance t := by
  rw [rescaledVariance_def, ouVariance_def, mul_sub, mul_one, ← Real.exp_add]
  have h : 2 * t + -2 * t = 0 := by ring
  rw [h, Real.exp_zero]

/-! ### Forward OU and Rescaled Kernels, Marginals, Densities, and Posterior -/

/-- Transition kernel `y ↦ N(e^{-t} y, (1 - e^{-2t}) I_d)` of the forward OU process at time `t`
(`Eq. (1)`). -/
def forwardOUKernel (d : ℕ) (t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun y := multivariateGaussian (Real.exp (-t) • y)
    (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by
    change Measurable (Function.uncurry (multivariateGaussian (ι := Fin d)) ∘
      fun y ↦ (Real.exp (-t) • y, ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)))
    exact (ProbabilityTheory.measurable_multivariateGaussian (ι := Fin d)).comp
      ((measurable_id.const_smul (Real.exp (-t))).prodMk measurable_const)

@[simp]
theorem forwardOUKernel_apply (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    forwardOUKernel d t y = multivariateGaussian (Real.exp (-t) • y)
      (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

instance instIsMarkovKernelForwardOUKernel (d : ℕ) (t : ℝ) :
    IsMarkovKernel (forwardOUKernel d t) :=
  ⟨fun y ↦ by rw [forwardOUKernel_apply]; infer_instance⟩

/-- Marginal distribution `p_t` of the forward OU process at time `t` initialized at `pData`
(`Eq. (1)`). -/
def ouMarginal {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  pData.bind (forwardOUKernel d t)

theorem ouMarginal_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ouMarginal pData t = pData.bind (forwardOUKernel d t) := by
  rfl

instance instIsProbabilityMeasureOUMarginal {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] (t : ℝ) :
    IsProbabilityMeasure (ouMarginal pData t) := by
  rw [ouMarginal_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (Kernel.measurable _).aemeasurable (.of_forall fun _ ↦ inferInstance)

/-- Lebesgue density `p_t(x) = ∫ N(x; e^{-t} y, (1 - e^{-2t}) I_d) dp_{data}(y)` of the forward
OU marginal `p_t` for `t > 0`. -/
def ouDensity {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, TauCeti.Probability.multivariateGaussianPDFReal (Real.exp (-t) • y)
    (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) x ∂pData

theorem ouDensity_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouDensity pData t x =
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal (Real.exp (-t) • y)
        (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) x ∂pData := by
  rfl

/-- Transition kernel `y ↦ N(y, (e^{2t} - 1) I_d)` of the rescaled forward process
`z(t) = y + √(e^{2t} - 1) η` (`Eq. (13)`). -/
def rescaledOUKernel (d : ℕ) (t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun y := multivariateGaussian y (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by
    change Measurable (Function.uncurry (multivariateGaussian (ι := Fin d)) ∘
      fun y ↦ (y, rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)))
    exact (ProbabilityTheory.measurable_multivariateGaussian (ι := Fin d)).comp
      (measurable_id.prodMk measurable_const)

@[simp]
theorem rescaledOUKernel_apply (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    rescaledOUKernel d t y =
      multivariateGaussian y (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

instance instIsMarkovKernelRescaledOUKernel (d : ℕ) (t : ℝ) :
    IsMarkovKernel (rescaledOUKernel d t) :=
  ⟨fun y ↦ by rw [rescaledOUKernel_apply]; infer_instance⟩

/-- Marginal distribution `q_t` of the rescaled forward process `z(t) = e^t x(t)` at time `t`
(`Eq. (13)`). -/
def rescaledMarginal {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  pData.bind (rescaledOUKernel d t)

theorem rescaledMarginal_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    rescaledMarginal pData t = pData.bind (rescaledOUKernel d t) := by
  rfl

instance instIsProbabilityMeasureRescaledMarginal {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] (t : ℝ) :
    IsProbabilityMeasure (rescaledMarginal pData t) := by
  rw [rescaledMarginal_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (Kernel.measurable _).aemeasurable (.of_forall fun _ ↦ inferInstance)

/-- Smooth Lebesgue density `q_t(z) = ∫ N(z; y, (e^{2t} - 1) I_d) dp_{data}(y)` of the rescaled
marginal `q_t` for `t > 0` (`main.tex`, line 558). -/
def rescaledDensity {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, TauCeti.Probability.multivariateGaussianPDFReal y
    (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z ∂pData

theorem rescaledDensity_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledDensity pData t z =
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z ∂pData := by
  rfl

/-- Posterior distribution `P(dy | z)` of `Y ~ pData` conditioned on `Z(t) = z` under the
rescaled Gaussian channel `Z(t) = Y + √(e^{2t} - 1) η` (`main.tex`, lines 565–577, 835–837). -/
def posteriorMeasure {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  pData.withDensity fun y ↦
    ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z / rescaledDensity pData t z)

theorem posteriorMeasure_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    posteriorMeasure pData t z =
      pData.withDensity fun y ↦
        ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal y
            (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z / rescaledDensity pData t z) :=
  by rfl

/-! ### Score Functions, Spatial Jacobian, and Spatial Laplacians -/

/-- True score function `s(t, x) = ∇_x log p_t(x)` of the forward OU process (`Eq. (3)`,
`main.tex`, line 98). -/
def score {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun w ↦ Real.log (ouDensity pData t w)) x

theorem score_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    score pData t x = gradient (fun w ↦ Real.log (ouDensity pData t w)) x := by
  rfl

/-- Rescaled score function `s_r(t, z) = ∇_z log q_t(z)` of the rescaled forward process
(`main.tex`, lines 489, 563). -/
def rescaledScore {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun w ↦ Real.log (rescaledDensity pData t w)) z

theorem rescaledScore_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScore pData t z = gradient (fun w ↦ Real.log (rescaledDensity pData t w)) z := by
  rfl

/-- Coordinate directional derivative `∂_i f(z)` along the `i`-th standard Euclidean basis vector
`e_i` (`main.tex`, line 133). -/
def coordDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (z : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

theorem coordDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → E) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i f z = fderiv ℝ f z (EuclideanSpace.single i 1) := by
  rfl

/-- Spatial Jacobian matrix `∇ s_r(t, z)` with `(i, j)`-entry `∂_j (s_r(t, z)_i)` (`main.tex`,
lines 133, 571, 895). Under `open scoped Matrix.Norms.Frobenius`, `‖rescaledScoreJacobian ...‖ ^ 2`
is the squared Frobenius norm `∑ i, ∑ j, (∂_j s_r(t, z)_i)^2`. -/
def rescaledScoreJacobian {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z

@[simp]
theorem rescaledScoreJacobian_apply {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rescaledScoreJacobian pData t z i j = coordDeriv j (fun w ↦ rescaledScore pData t w i) z := by
  rfl

theorem rescaledScoreJacobian_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScoreJacobian pData t z =
      Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z := by
  rfl

/-- Scalar spatial Laplacian `Δ f(z) = ∑_{i=1}^d ∂_i ∂_i f(z)` on `EuclideanSpace ℝ (Fin d)`
(`main.tex`, line 133). -/
def scalarLaplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, coordDeriv i (coordDeriv i f) z

theorem scalarLaplacian_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    scalarLaplacian f z = ∑ i : Fin d, coordDeriv i (coordDeriv i f) z := by
  rfl

/-- Vector spatial Laplacian `(Δ F(z))_i = Δ (F(·)_i)(z)` on `EuclideanSpace ℝ (Fin d)`
(`main.tex`, lines 706, 883). -/
def vecLaplacian {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ scalarLaplacian (fun w ↦ F w i) z

@[simp]
theorem vecLaplacian_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecLaplacian F z i = scalarLaplacian (fun w ↦ F w i) z := by
  rfl

theorem vecLaplacian_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    vecLaplacian F z = WithLp.toLp 2 fun i ↦ scalarLaplacian (fun w ↦ F w i) z := by
  rfl

/-! ### Probability Flow ODE Vector Fields, Flows, and Material Derivative -/

/-- Drift vector field `-x - s(t, x)` of the Probability Flow ODE `dx(t) = (-x(t) - s(t, x(t))) dt`
(`Eq. (3)`). -/
def pfODEField {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -x - score pData t x

@[simp]
theorem pfODEField_apply {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pfODEField pData t x = -x - score pData t x := by
  rfl

/-- Flow map `Φ_{t₀ → t₁}(x₀)` of the Probability Flow ODE from time `t₀` to time `t₁`
(`Eq. (3)`). -/
def pfFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ODE.nonautFlowGlobal (pfODEField pData) t₀ x₀ t₁

theorem pfFlow_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pfFlow pData t₀ t₁ x₀ = ODE.nonautFlowGlobal (pfODEField pData) t₀ x₀ t₁ := by
  rfl

@[simp]
theorem pfFlow_self {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    pfFlow pData t₀ t₀ x₀ = x₀ := by
  rw [pfFlow_def, ODE.nonautFlowGlobal_init]

/-- Drift vector field `-e^{2t} s_r(t, z)` of the rescaled Probability Flow ODE
`dz(t) = -e^{2t} s_r(t, z(t)) dt` (`Eq. (14)`). -/
def rescaledPFODEField {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -Real.exp (2 * t) • rescaledScore pData t z

@[simp]
theorem rescaledPFODEField_apply {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledPFODEField pData t z = -Real.exp (2 * t) • rescaledScore pData t z := by
  rfl

/-- Flow map `Ψ_{t₀ → t₁}(z₀)` of the rescaled Probability Flow ODE from time `t₀` to time `t₁`
(`Eq. (14)`). -/
def rescaledPFFlow {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ODE.nonautFlowGlobal (rescaledPFODEField pData) t₀ z₀ t₁

theorem rescaledPFFlow_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ t₁ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₀ t₁ z₀ = ODE.nonautFlowGlobal (rescaledPFODEField pData) t₀ z₀ t₁ := by
  rfl

@[simp]
theorem rescaledPFFlow_self {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    rescaledPFFlow pData t₀ t₀ z₀ = z₀ := by
  rw [rescaledPFFlow_def, ODE.nonautFlowGlobal_init]

/-- Total derivative `s'_r(t, z) = ∂_t s_r(t, z) + (∂_z s_r(t, z)) (-e^{2t} s_r(t, z))` of the
rescaled score along trajectories of the rescaled Probability Flow ODE (`Lemma A.4`,
`main.tex`, lines 511–514). -/
def rescaledScoreMaterialDeriv {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  deriv (fun τ ↦ rescaledScore pData τ z) t +
    fderiv ℝ (rescaledScore pData t) z (rescaledPFODEField pData t z)

theorem rescaledScoreMaterialDeriv_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScoreMaterialDeriv pData t z =
      deriv (fun τ ↦ rescaledScore pData τ z) t +
        fderiv ℝ (rescaledScore pData t) z (rescaledPFODEField pData t z) := by
  rfl

/-! ### Discretization Grid, Midpoints, and Algorithm 1 Kernels & Marginals -/

/-- Discretization step size `h_k = t_k - t_{k-1}` (`main.tex`, lines 119, 140). -/
def stepSize (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t k - t (k - 1)

@[simp]
theorem stepSize_apply (t : ℕ → ℝ) (k : ℕ) : stepSize t k = t k - t (k - 1) := by
  rfl

/-- A valid discretization grid `0 < δ = t_0 < t_1 < ... < t_{K+1} = T` (`main.tex`, lines 140,
208–209). -/
structure IsValidGrid (t : ℕ → ℝ) (K : ℕ) (δ T : ℝ) : Prop where
  delta_pos : 0 < δ
  t_zero : t 0 = δ
  t_last : t (K + 1) = T
  strict_mono : ∀ k, k ≤ K → t k < t (k + 1)

/-- The exponentially decaying / constant step-size schedule `h_k = t_k - t_{k-1} = c min(1, t_k)`
for `1 ≤ k ≤ K + 1` (`Theorem 3.1`, `main.tex`, line 209). -/
def IsStepSchedule (t : ℕ → ℝ) (K : ℕ) (c : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K + 1 → stepSize t k = c * min 1 (t k)

@[simp]
theorem isStepSchedule_iff (t : ℕ → ℝ) (K : ℕ) (c : ℝ) :
    IsStepSchedule t K c ↔ ∀ k, 1 ≤ k → k ≤ K + 1 → stepSize t k = c * min 1 (t k) := by
  rfl

/-- Exact two-step reverse Probability Flow ODE midpoint `x_{k-0.5} = Φ_{t_k → t_{k-2}}(x)`
(`main.tex`, lines 132, 396). -/
def trueMidpoint {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pfFlow pData (t k) (t (k - 2)) x

theorem trueMidpoint_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    trueMidpoint pData t k x = pfFlow pData (t k) (t (k - 2)) x := by
  rfl

/-- Discretized true Exponential Integrator midpoint
`x̃_{k-0.5} = e^{h_k + h_{k-1}} x + (e^{h_k + h_{k-1}} - 1) s(t_k, x)` (`main.tex`, Eq. (9),
lines 429–432). -/
def discretizedTrueMidpoint {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let h' := stepSize t k + stepSize t (k - 1)
  Real.exp h' • x + (Real.exp h' - 1) • score pData (t k) x

theorem discretizedTrueMidpoint_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    discretizedTrueMidpoint pData t k x =
      Real.exp (stepSize t k + stepSize t (k - 1)) • x +
        (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) • score pData (t k) x := by
  rfl

/-- Empirical Exponential Integrator midpoint
`x̂_{k-0.5} = e^{h_k + h_{k-1}} x + (e^{h_k + h_{k-1}} - 1) ŝ(t_k, x)` used in Step 4 of
Algorithm 1 (`main.tex`, lines 150–152, 246–249). -/
def empiricalMidpoint {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let h' := stepSize t k + stepSize t (k - 1)
  Real.exp h' • x + (Real.exp h' - 1) • sHat (t k) x

@[simp]
theorem empiricalMidpoint_apply {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalMidpoint sHat t k x =
      Real.exp (stepSize t k + stepSize t (k - 1)) • x +
        (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) • sHat (t k) x := by
  rfl

/-- Exact rescaled two-step reverse Probability Flow ODE midpoint `z_{k-0.5} = Ψ_{t_k → t_{k-2}}(z)`
(`main.tex`, lines 504–508). -/
def rescaledTrueMidpoint {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  rescaledPFFlow pData (t k) (t (k - 2)) z

theorem rescaledTrueMidpoint_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledTrueMidpoint pData t k z = rescaledPFFlow pData (t k) (t (k - 2)) z := by
  rfl

/-- Discretized rescaled Exponential Integrator midpoint
`z̃_{k-0.5} = z + (1 / 2) e^{2 t_{k-2}} (e^{2(h_k + h_{k-1})} - 1) s_r(t_k, z)`
(`Eq. (15)`, `main.tex`, lines 496–500). -/
def rescaledDiscretizedMidpoint {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z + (2⁻¹ * Real.exp (2 * t (k - 2)) *
    (Real.exp (2 * (stepSize t k + stepSize t (k - 1))) - 1)) • rescaledScore pData (t k) z

theorem rescaledDiscretizedMidpoint_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℕ → ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledDiscretizedMidpoint pData t k z =
      z + (2⁻¹ * Real.exp (2 * t (k - 2)) *
        (Real.exp (2 * (stepSize t k + stepSize t (k - 1))) - 1)) • rescaledScore pData (t k) z :=
  by rfl

/-- Conditional Gaussian distribution `N(e^{-h} w, (1 - e^{-2h}) I_d)` of the forward-noising step
in Step 6 of Algorithm 1 (`main.tex`, line 154). -/
def noisingStepMeasure {d : ℕ} (h : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (Real.exp (-h) • w) (ouVariance h • (1 : Matrix (Fin d) (Fin d) ℝ))

@[simp]
theorem noisingStepMeasure_apply {d : ℕ} (h : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    noisingStepMeasure h w =
      multivariateGaussian (Real.exp (-h) • w) (ouVariance h • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  by rfl

/-- Markov kernel `w ↦ N(e^{-h} w, (1 - e^{-2h}) I_d)` of the forward-noising step (identical to
`forwardOUKernel d h`). -/
def noisingStepKernel (d : ℕ) (h : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  forwardOUKernel d h

@[simp]
theorem noisingStepKernel_apply (d : ℕ) (h : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    noisingStepKernel d h w = noisingStepMeasure h w := by
  rfl

instance instIsMarkovKernelNoisingStepKernel (d : ℕ) (h : ℝ) :
    IsMarkovKernel (noisingStepKernel d h) :=
  instIsMarkovKernelForwardOUKernel d h

/-- Reference reverse-step conditional distribution `p_{t_{k-1} | t_k}(· | x)` starting at `x` at
time `t_k`, flowing via the exact Probability Flow ODE to `t_{k-2}`, and adding forward OU noise of
step `h_{k-1}` (`Lemma A.1` & `Lemma A.2`, `main.tex`, lines 395–405). -/
def trueStepMeasure {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  noisingStepMeasure (stepSize t (k - 1)) (trueMidpoint pData t k x)

theorem trueStepMeasure_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    trueStepMeasure pData t k x =
      noisingStepMeasure (stepSize t (k - 1)) (trueMidpoint pData t k x) := by
  rfl

/-- Empirical reverse-step conditional distribution `p̂_{t_{k-1} | t_k}(· | x)` of Algorithm 1
at step `k` (`main.tex`, lines 150–154, 246–253). -/
def empiricalStepMeasure {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  noisingStepMeasure (stepSize t (k - 1)) (empiricalMidpoint sHat t k x)

@[simp]
theorem empiricalStepMeasure_apply {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    empiricalStepMeasure sHat t k x =
      noisingStepMeasure (stepSize t (k - 1)) (empiricalMidpoint sHat t k x) := by
  rfl

/-- Auxiliary upward-indexed recursion executing `n` reverse-generation transitions of Algorithm 1
from `t_{K+1}` (`n = 0`) down to `t_{K+1-n}`. -/
private def algMarginalAux {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (K : ℕ) :
    ℕ → Measure (EuclideanSpace ℝ (Fin d))
  | 0 => stdGaussian (EuclideanSpace ℝ (Fin d))
  | n + 1 => (algMarginalAux sHat t K n).bind (empiricalStepMeasure sHat t (K + 1 - n))

/-- Marginal distribution `p̂_{t_j}` generated by Algorithm 1 at grid index `j`
(`1 ≤ j ≤ K + 1`), initialized at `p̂_{t_{K+1}} = N(0, I_d)` and iterating for
`k = K + 1, K, ..., 2` down to output `p̂_{t_1}` (`j = 1`), matching `main.tex` lines 140, 156,
158, 190, 239–242, and 1136–1143 (aligning the off-by-one pseudocode loop `k = K, ..., 1` at
lines 147, 149). -/
def algMarginal {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (K : ℕ)
    (j : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  algMarginalAux sHat t K (K + 1 - j)

@[simp]
theorem algMarginal_init {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (K : ℕ) :
    algMarginal sHat t K (K + 1) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [algMarginal, algMarginalAux]

theorem algMarginal_step {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (K : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    algMarginal sHat t K (k - 1) =
      (algMarginal sHat t K k).bind (empiricalStepMeasure sHat t k) := by
  have hsub : K + 1 - (k - 1) = (K + 1 - k) + 1 := by omega
  have hidx : K + 1 - (K + 1 - k) = k := by omega
  rw [algMarginal, algMarginal, hsub, algMarginalAux, hidx]

/-! ### Standing Assumptions and Dimension Constant -/

/-- Assumption 2.1 (`main.tex`, lines 112–121): average
time-weighted `L^2` score estimation error bound
`(1 / T) ∑_{k=1}^{K+1} h_k E_{x ~ p_{t_k}}[‖ŝ(t_k, x) - s(t_k, x)‖^2] ≤ ε_score^2`, bundled with
Borel measurability and square-integrability of the score error at the grid times. -/
structure ScoreEstimationBound {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ → ℝ) (K : ℕ) (T εScore : ℝ) : Prop where
  measurable_sHat : ∀ k, 1 ≤ k → k ≤ K + 1 → Measurable (sHat (t k))
  integrable_err : ∀ k, 1 ≤ k → k ≤ K + 1 →
    Integrable (fun x ↦ ‖sHat (t k) x - score pData (t k) x‖ ^ 2) (ouMarginal pData (t k))
  bound :
    T⁻¹ * (∑ k ∈ Finset.Icc 1 (K + 1),
      stepSize t k * ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k)) ≤
      εScore ^ 2

/-- Assumption 2.2 (`main.tex`, lines 123–126): the data distribution
`pData` has finite second moment `E_{x₀ ~ pData}[‖x₀‖_2^2] = m₂ < ∞`. -/
structure HasSecondMoment {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m₂ : ℝ) :
    Prop where
  memLp_two : MemLp id 2 pData
  second_moment_eq : ∫ x₀, ‖x₀‖ ^ 2 ∂pData = m₂

/-- Dimension constant `C_d = (1 + 2 (log d) / d + 6 / d)^{log d + 3} / (1 + log d)` from
Lemma A.15 (`main.tex`, line 847). -/
def laplacianConstant (d : ℕ) : ℝ :=
  (1 + 2 * Real.log d / d + 6 / (d : ℝ)) ^ (Real.log d + 3) / (1 + Real.log d)

theorem laplacianConstant_def (d : ℕ) :
    laplacianConstant d =
      (1 + 2 * Real.log d / d + 6 / (d : ℝ)) ^ (Real.log d + 3) / (1 + Real.log d) := by
  rfl

theorem laplacianConstant_pos {d : ℕ} (hd : 1 ≤ d) : 0 < laplacianConstant d := by
  rw [laplacianConstant_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.mpr hd)
  refine div_pos (Real.rpow_pos_of_pos ?_ _) (by linarith)
  positivity

end Papers.arxiv_2508_16306
