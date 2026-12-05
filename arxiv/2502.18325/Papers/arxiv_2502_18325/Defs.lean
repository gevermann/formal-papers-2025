module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Jacob Benesty, Eduardo
   Vinicius Kuhn, "A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters",
   arXiv:2502.18325 (v1), https://arxiv.org/abs/2502.18325v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Bayesian Conventional and Robust Adaptive Filters

Defines the linear state-space transition and likelihood densities, Gaussian prediction covariance,
unnormalized posterior and log-posterior objectives, quadratic minorizers and surrogates, the
approximate Kalman filter (AKF) recursion and its iterative gain-multiplier refinement, the
covariance-constrained algorithms (`vKF`, `sKF`, `fKF`, `NLMS`, and `SG`), generalized Gaussian
noise densities and curvatures, and acoustic system-identification evaluation metrics.

## Main declarations

- `gaussianTransitionPDFReal`, `predictedCovMatrix`, `unnormPosterior`, `logPosteriorObj`,
  `quadMinorizer`, `quadSurrogateObj`: Bayesian filtering densities, objectives, and quadratic
  surrogates (`\eqref{pdf.theta.t.theta.t1}`, `\eqref{ov.matV}`, `\eqref{phi(theta_t)}`,
  `\eqref{w_t=argmax}`, `\eqref{ell(z).approx.quadratic}`, `\eqref{w_t=argmax.approx}`).
- `predError`, `prelimKalmanGain`, `predSecondMoment`, `gainMultiplier`, `akfWeightUpdate`,
  `akfCovUpdate`, `iterAKFWeight`, `iterAKFMultiplier`: single-step and iterative approximate
  Kalman filter equations (`\eqref{partial.Kalman.gain.full}`–`\eqref{V_t.update}`,
  `\eqref{w_t.0}`–`\eqref{w_t.I+1}`).
- `vkfPredVar`, `vkfPrelimGain`, `vkfWeightUpdate`, `vkfVarUpdate`, `skfPredVar`,
  `skfPrelimGain`, `skfSecondMoment`, `skfWeightUpdate`, `skfVarUpdate`, `fkfWeightUpdate`,
  `nlmsWeightUpdate`, `sgWeightUpdate`: diagonal, scalar, fixed-variance, NLMS, and stochastic
  gradient updates (`\eqref{variance.update}`–`\eqref{SG.algoritm.2}`).
- `ggdScaleRatio`, `ggdPDFReal`, `ggdLogLik`, `ggdCurvature`, `ggdRegParam`: generalized
  Gaussian noise density, log-likelihood, minorization curvature, and regularization parameter
  (`\eqref{h_t.Gen.Gaussian}`, `\eqref{fixed.variance.Gen.Gaussian.tau}`).
- `outputSNRdB`, `misalignment`, `asymptoticCoordVar`: output SNR, normalized misalignment, and
  asymptotic coordinate variance (`\eqref{SNR.definition}`, `\eqref{Misalignement.def}`).

## Source correspondence

- `\label{Sec:Bayesian.inference}` (`main.tex`,
  `arXiv:2502.18325v1`): state-space model and posterior factorization
  (`\eqref{pdf.theta.t.theta.t1}`, `\eqref{pdf.y_t.generalized.linear}`).
- `\label{Sec:Gaussian.approximation}`,
  `\label{Sec:Simplification.covariance}`: Gaussian prediction, quadratic surrogate, AKF,
  iterative gain multiplier, and simplified adaptive filters
  (`\eqref{ov.matV}`–`\eqref{SG.algoritm.2}`).
- `\label{Sec:Generalized.Gaussian}`: generalized Gaussian PDF and curvature
  (`\eqref{h_t.Gen.Gaussian}`, `\eqref{fixed.variance.Gen.Gaussian.tau}`).
- `\label{Sec:Numerical.examples}`: output SNR and misalignment metrics
  (`\eqref{SNR.definition}`, `\eqref{Misalignement.def}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_18325

open Real
open scoped RealInnerProductSpace

section StateSpaceAndSurrogates

/-- Gaussian state-transition density $f(\theta_t \mid \theta_{t-1}) =
\mathcal{N}(\theta_t; \theta_{t-1}, \varepsilon I)$ (`\eqref{pdf.theta.t.theta.t1}`). -/
def gaussianTransitionPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (θ_prev θ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ_prev (ε • (1 : Matrix ι ι ℝ)) θ

/-- Definitional unfolding of `gaussianTransitionPDFReal`. -/
lemma gaussianTransitionPDFReal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ)
    (θ_prev θ : EuclideanSpace ℝ ι) :
    gaussianTransitionPDFReal ε θ_prev θ =
      TauCeti.Probability.multivariateGaussianPDFReal θ_prev (ε • (1 : Matrix ι ι ℝ)) θ := rfl

/-- Predicted state covariance matrix $\overline{V}_t = V_{t-1} + \varepsilon I$
(`\eqref{ov.matV}`). -/
def predictedCovMatrix {ι : Type*} [DecidableEq ι] (V_prev : Matrix ι ι ℝ) (ε : ℝ) :
    Matrix ι ι ℝ :=
  V_prev + ε • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `predictedCovMatrix`. -/
lemma predictedCovMatrix_def {ι : Type*} [DecidableEq ι] (V_prev : Matrix ι ι ℝ) (ε : ℝ) :
    predictedCovMatrix V_prev ε = V_prev + ε • (1 : Matrix ι ι ℝ) := rfl

/-- Entrywise evaluation of `predictedCovMatrix`. -/
@[simp, grind =]
lemma predictedCovMatrix_apply {ι : Type*} [DecidableEq ι] (V_prev : Matrix ι ι ℝ) (ε : ℝ)
    (i j : ι) :
    predictedCovMatrix V_prev ε i j = (V_prev + ε • (1 : Matrix ι ι ℝ)) i j := rfl

/-- Unnormalized posterior $\phi(\theta_t \mid y_{1:t}) =
f_{\eta_t}(y_t - x_t^\top \theta_t)\,\mathcal{N}(\theta_t; w_{t-1}, \overline{V}_t)$
(`\eqref{phi(theta_t)}`). -/
def unnormPosterior {ι : Type*} [Fintype ι] [DecidableEq ι] (lik : ℝ → ℝ) (y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  lik (y - ⟪x, θ⟫) * TauCeti.Probability.multivariateGaussianPDFReal w_prev V_bar θ

/-- Definitional unfolding of `unnormPosterior`. -/
lemma unnormPosterior_def {ι : Type*} [Fintype ι] [DecidableEq ι] (lik : ℝ → ℝ) (y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    unnormPosterior lik y x w_prev V_bar θ =
      lik (y - ⟪x, θ⟫) * TauCeti.Probability.multivariateGaussianPDFReal w_prev V_bar θ := rfl

/-- Log-posterior maximization objective up to additive constants independent of $\theta$:
$\ell(y_t - x_t^\top \theta) - \frac{1}{2}\langle \theta - w_{t-1},
\overline{V}_t^{-1}(\theta - w_{t-1})\rangle$ (`\eqref{w_t=argmax}`). -/
def logPosteriorObj {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℝ → ℝ) (y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ℓ (y - ⟪x, θ⟫) - (1 / 2) * ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫

/-- Definitional unfolding of `logPosteriorObj`. -/
lemma logPosteriorObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℝ → ℝ) (y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    logPosteriorObj ℓ y x w_prev V_bar θ =
      ℓ (y - ⟪x, θ⟫) - (1 / 2) * ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ := rfl

/-- Concave quadratic minorizer $q(e) = -\frac{1}{2} h_t e^2 + C_q$
(`\eqref{ell(z).approx.quadratic}`). -/
def quadMinorizer (h_t C_q e : ℝ) : ℝ :=
  -(1 / 2) * h_t * e ^ 2 + C_q

/-- Definitional unfolding of `quadMinorizer`. -/
lemma quadMinorizer_def (h_t C_q e : ℝ) :
    quadMinorizer h_t C_q e = -(1 / 2) * h_t * e ^ 2 + C_q := rfl

/-- Quadratic surrogate objective $q(y_t - x_t^\top \theta) -
\frac{1}{2}\langle \theta - w_{t-1}, \overline{V}_t^{-1}(\theta - w_{t-1})\rangle$
(`\eqref{w_t=argmax.approx}`). -/
def quadSurrogateObj {ι : Type*} [Fintype ι] [DecidableEq ι] (h_t C_q y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  quadMinorizer h_t C_q (y - ⟪x, θ⟫) -
    (1 / 2) * ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫

/-- Definitional unfolding of `quadSurrogateObj`. -/
lemma quadSurrogateObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] (h_t C_q y : ℝ)
    (x w_prev : EuclideanSpace ℝ ι) (V_bar : Matrix ι ι ℝ) (θ : EuclideanSpace ℝ ι) :
    quadSurrogateObj h_t C_q y x w_prev V_bar θ =
      quadMinorizer h_t C_q (y - ⟪x, θ⟫) -
        (1 / 2) * ⟪θ - w_prev, V_bar⁻¹.toEuclideanLin (θ - w_prev)⟫ := rfl

end StateSpaceAndSurrogates

section ApproximateKalman

/-- Prior prediction error $e_t = y_t - x_t^\top w_{t-1}$ (`\eqref{e_t.definition}`). -/
def predError {ι : Type*} [Fintype ι] (y : ℝ) (x w_prev : EuclideanSpace ℝ ι) : ℝ :=
  y - ⟪x, w_prev⟫

/-- Definitional unfolding of `predError`. -/
lemma predError_def {ι : Type*} [Fintype ι] (y : ℝ) (x w_prev : EuclideanSpace ℝ ι) :
    predError y x w_prev = y - ⟪x, w_prev⟫ := rfl

/-- Preliminary Kalman gain vector $\kappa_t = \overline{V}_t x_t$
(`\eqref{partial.Kalman.gain.full}`). -/
def prelimKalmanGain {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  V_bar.toEuclideanLin x

/-- Definitional unfolding of `prelimKalmanGain`. -/
lemma prelimKalmanGain_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    prelimKalmanGain V_bar x = V_bar.toEuclideanLin x := rfl

/-- Coordinate `i` of `prelimKalmanGain`. -/
@[simp, grind =]
lemma prelimKalmanGain_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    prelimKalmanGain V_bar x i = ∑ j, V_bar i j * x j := by
  simp [prelimKalmanGain, Matrix.mulVec, dotProduct]

/-- Conditional predictor second moment $s_t = x_t^\top \kappa_t$
(`\eqref{omega_t.definition}`). -/
def predSecondMoment {ι : Type*} [Fintype ι] (x κ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, κ⟫

/-- Definitional unfolding of `predSecondMoment`. -/
lemma predSecondMoment_def {ι : Type*} [Fintype ι] (x κ : EuclideanSpace ℝ ι) :
    predSecondMoment x κ = ⟪x, κ⟫ := rfl

/-- Kalman gain multiplier $\alpha_t = \frac{h_t}{1 + h_t s_t}$ (`\eqref{a_t.definition}`). -/
def gainMultiplier (h_t s_t : ℝ) : ℝ :=
  h_t / (1 + h_t * s_t)

/-- Definitional unfolding of `gainMultiplier`. -/
lemma gainMultiplier_def (h_t s_t : ℝ) :
    gainMultiplier h_t s_t = h_t / (1 + h_t * s_t) := rfl

/-- Approximate Kalman filter weight update $w_t = w_{t-1} + \kappa_t \alpha_t e_t$
(`\eqref{w_t.update}`). -/
def akfWeightUpdate {ι : Type*} (w_prev κ : EuclideanSpace ℝ ι) (α_t e_t : ℝ) :
    EuclideanSpace ℝ ι :=
  w_prev + (α_t * e_t) • κ

/-- Definitional unfolding of `akfWeightUpdate`. -/
lemma akfWeightUpdate_def {ι : Type*} (w_prev κ : EuclideanSpace ℝ ι) (α_t e_t : ℝ) :
    akfWeightUpdate w_prev κ α_t e_t = w_prev + (α_t * e_t) • κ := rfl

/-- Coordinate `i` of `akfWeightUpdate`. -/
@[simp, grind =]
lemma akfWeightUpdate_apply {ι : Type*} (w_prev κ : EuclideanSpace ℝ ι) (α_t e_t : ℝ) (i : ι) :
    akfWeightUpdate w_prev κ α_t e_t i = w_prev i + α_t * e_t * κ i := by
  simp [akfWeightUpdate, mul_assoc]

/-- Approximate Kalman filter covariance update
$V_t = \overline{V}_t (I - x_t \kappa_t^\top \alpha_t)$ (`\eqref{V_t.update}`). -/
def akfCovUpdate {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x κ : EuclideanSpace ℝ ι) (α_t : ℝ) : Matrix ι ι ℝ :=
  V_bar * ((1 : Matrix ι ι ℝ) - α_t • Matrix.vecMulVec x.ofLp κ.ofLp)

/-- Definitional unfolding of `akfCovUpdate`. -/
lemma akfCovUpdate_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x κ : EuclideanSpace ℝ ι) (α_t : ℝ) :
    akfCovUpdate V_bar x κ α_t =
      V_bar * ((1 : Matrix ι ι ℝ) - α_t • Matrix.vecMulVec x.ofLp κ.ofLp) := rfl

/-- Entry `(i, j)` of `akfCovUpdate`. -/
@[simp, grind =]
lemma akfCovUpdate_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (V_bar : Matrix ι ι ℝ)
    (x κ : EuclideanSpace ℝ ι) (α_t : ℝ) (i j : ι) :
    akfCovUpdate V_bar x κ α_t i j =
      (V_bar * ((1 : Matrix ι ι ℝ) - α_t • Matrix.vecMulVec x.ofLp κ.ofLp)) i j := rfl

/-- Iterative weight trajectory $w_{t, i}$ in `\eqref{w_t.0}`–`\eqref{w_t.update.iterations}`:
$w_{t, 0} = w_{t-1}$ and $w_{t, i+1} = w_{t-1} + \kappa_t \alpha_{t, i} e_{t, 0}$ where
$\alpha_{t, i} = \mathrm{gainMultiplier}(h(y_t - x_t^\top w_{t, i}), s_t)$. -/
def iterAKFWeight {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ) (x w_prev κ : EuclideanSpace ℝ ι)
    (s_t : ℝ) : ℕ → EuclideanSpace ℝ ι
  | 0 => w_prev
  | i + 1 =>
      let w_i := iterAKFWeight h y x w_prev κ s_t i
      let α_i := gainMultiplier (h (predError y x w_i)) s_t
      akfWeightUpdate w_prev κ α_i (predError y x w_prev)

/-- Base case $w_{t, 0} = w_{t-1}$ of `iterAKFWeight`. -/
@[simp]
lemma iterAKFWeight_zero {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) :
    iterAKFWeight h y x w_prev κ s_t 0 = w_prev := rfl

/-- Step equation $w_{t, i+1} = w_{t-1} + \kappa_t \alpha_{t, i} e_{t, 0}$ of `iterAKFWeight`. -/
@[simp]
lemma iterAKFWeight_succ {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) (i : ℕ) :
    iterAKFWeight h y x w_prev κ s_t (i + 1) =
      akfWeightUpdate w_prev κ
        (gainMultiplier (h (predError y x (iterAKFWeight h y x w_prev κ s_t i))) s_t)
        (predError y x w_prev) := rfl

/-- Iterative gain multiplier $\alpha_{t, i} = \frac{h(e_{t, i})}{1 + h(e_{t, i}) s_t}$
(`\eqref{w_t.update.iterations}`). -/
def iterAKFMultiplier {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) (i : ℕ) : ℝ :=
  gainMultiplier (h (predError y x (iterAKFWeight h y x w_prev κ s_t i))) s_t

/-- Definitional unfolding of `iterAKFMultiplier`. -/
lemma iterAKFMultiplier_def {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (y : ℝ)
    (x w_prev κ : EuclideanSpace ℝ ι) (s_t : ℝ) (i : ℕ) :
    iterAKFMultiplier h y x w_prev κ s_t i =
      gainMultiplier (h (predError y x (iterAKFWeight h y x w_prev κ s_t i))) s_t := rfl

end ApproximateKalman

section SimplifiedFilters

/-- Vector-variance Kalman filter (`vKF`) predicted variance vector
$\overline{v}_t = v_{t-1} + \varepsilon \mathbf{1}$ (`\eqref{variance.update}`). -/
def vkfPredVar {ι : Type*} (v_prev : ι → ℝ) (ε : ℝ) : ι → ℝ :=
  fun i ↦ v_prev i + ε

/-- Coordinate `i` of `vkfPredVar`. -/
@[simp, grind =]
lemma vkfPredVar_apply {ι : Type*} (v_prev : ι → ℝ) (ε : ℝ) (i : ι) :
    vkfPredVar v_prev ε i = v_prev i + ε := rfl

/-- Vector-variance Kalman filter (`vKF`) preliminary gain
$\kappa_t = \overline{v}_t \odot x_t$ (`\eqref{variance.update}`). -/
def vkfPrelimGain {ι : Type*} (v_bar : ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ v_bar i * x i

/-- Coordinate `i` of `vkfPrelimGain`. -/
@[simp, grind =]
lemma vkfPrelimGain_apply {ι : Type*} (v_bar : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    vkfPrelimGain v_bar x i = v_bar i * x i := rfl

/-- Vector-variance Kalman filter (`vKF`) variance update
$v_t = \overline{v}_t \odot (\mathbf{1} - \kappa_t \odot x_t \alpha_t)$
(`\eqref{variance.update}`). -/
def vkfVarUpdate {ι : Type*} (v_bar : ι → ℝ) (x κ : EuclideanSpace ℝ ι) (α_t : ℝ) : ι → ℝ :=
  fun i ↦ v_bar i * (1 - κ i * x i * α_t)

/-- Coordinate `i` of `vkfVarUpdate`. -/
@[simp, grind =]
lemma vkfVarUpdate_apply {ι : Type*} (v_bar : ι → ℝ) (x κ : EuclideanSpace ℝ ι) (α_t : ℝ)
    (i : ι) :
    vkfVarUpdate v_bar x κ α_t i = v_bar i * (1 - κ i * x i * α_t) := rfl

/-- Scalar-variance Kalman filter (`sKF`) predicted variance
$\overline{v}_t = v_{t-1} + \varepsilon$ (`\eqref{variance.update}`). -/
def skfPredVar (v_prev ε : ℝ) : ℝ :=
  v_prev + ε

/-- Definitional unfolding of `skfPredVar`. -/
lemma skfPredVar_def (v_prev ε : ℝ) : skfPredVar v_prev ε = v_prev + ε := rfl

/-- Scalar-variance Kalman filter (`sKF`) preliminary gain $\kappa_t = \overline{v}_t x_t$
(`\eqref{variance.update}`). -/
def skfPrelimGain {ι : Type*} (v_bar : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  v_bar • x

/-- Coordinate `i` of `skfPrelimGain`. -/
@[simp, grind =]
lemma skfPrelimGain_apply {ι : Type*} (v_bar : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    skfPrelimGain v_bar x i = v_bar * x i := rfl

/-- Scalar-variance Kalman filter (`sKF`) second moment $s_t = \overline{v}_t \|x_t\|^2$
(`\eqref{variance.update}`). -/
def skfSecondMoment {ι : Type*} [Fintype ι] (v_bar : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  v_bar * ‖x‖ ^ 2

/-- Definitional unfolding of `skfSecondMoment`. -/
lemma skfSecondMoment_def {ι : Type*} [Fintype ι] (v_bar : ℝ) (x : EuclideanSpace ℝ ι) :
    skfSecondMoment v_bar x = v_bar * ‖x‖ ^ 2 := rfl

/-- Scalar-variance Kalman filter (`sKF`) variance update
$v_t = \overline{v}_t (1 - s_t \alpha_t / M)$ (`\eqref{variance.update}`). -/
def skfVarUpdate (v_bar s_t α_t : ℝ) (M : ℕ) : ℝ :=
  v_bar * (1 - s_t * α_t / M)

/-- Definitional unfolding of `skfVarUpdate`. -/
lemma skfVarUpdate_def (v_bar s_t α_t : ℝ) (M : ℕ) :
    skfVarUpdate v_bar s_t α_t M = v_bar * (1 - s_t * α_t / M) := rfl

/-- Fixed-variance Kalman filter (`fKF`) weight update
$w_t = w_{t-1} + x_t \frac{\overline{v} h_t e_t}{1 + \overline{v} h_t \|x_t\|^2}$
(`\eqref{fixed.variance}`). -/
def fkfWeightUpdate {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    (v_bar h_t e_t : ℝ) : EuclideanSpace ℝ ι :=
  w_prev + (v_bar * h_t * e_t / (1 + v_bar * h_t * ‖x‖ ^ 2)) • x

/-- Definitional unfolding of `fkfWeightUpdate`. -/
lemma fkfWeightUpdate_def {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    (v_bar h_t e_t : ℝ) :
    fkfWeightUpdate w_prev x v_bar h_t e_t =
      w_prev + (v_bar * h_t * e_t / (1 + v_bar * h_t * ‖x‖ ^ 2)) • x := rfl

/-- Normalized least-mean-square (`NLMS`) weight update
$w_t = w_{t-1} + x_t \frac{e_t}{\|x_t\|^2}$ (`\eqref{fixed.variance.large.v}`). -/
def nlmsWeightUpdate {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι) (e_t : ℝ) :
    EuclideanSpace ℝ ι :=
  w_prev + (e_t / ‖x‖ ^ 2) • x

/-- Definitional unfolding of `nlmsWeightUpdate`. -/
lemma nlmsWeightUpdate_def {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι) (e_t : ℝ) :
    nlmsWeightUpdate w_prev x e_t = w_prev + (e_t / ‖x‖ ^ 2) • x := rfl

/-- Stochastic-gradient (`SG`) weight update
$w_t = w_{t-1} + \overline{v} x_t h_t e_t$ (`\eqref{SG.algoritm}`). -/
def sgWeightUpdate {ι : Type*} (w_prev x : EuclideanSpace ℝ ι) (v_bar h_t e_t : ℝ) :
    EuclideanSpace ℝ ι :=
  w_prev + (v_bar * h_t * e_t) • x

/-- Definitional unfolding of `sgWeightUpdate`. -/
lemma sgWeightUpdate_def {ι : Type*} (w_prev x : EuclideanSpace ℝ ι) (v_bar h_t e_t : ℝ) :
    sgWeightUpdate w_prev x v_bar h_t e_t = w_prev + (v_bar * h_t * e_t) • x := rfl

end SimplifiedFilters

section GeneralizedGaussianAndMetrics

/-- Generalized Gaussian scale ratio $\kappa(\beta) = \sqrt{\Gamma(1/\beta) / \Gamma(3/\beta)}$. -/
def ggdScaleRatio (β : ℝ) : ℝ :=
  Real.sqrt (Real.Gamma (1 / β) / Real.Gamma (3 / β))

/-- Definitional unfolding of `ggdScaleRatio`. -/
lemma ggdScaleRatio_def (β : ℝ) :
    ggdScaleRatio β = Real.sqrt (Real.Gamma (1 / β) / Real.Gamma (3 / β)) := rfl

/-- Generalized Gaussian probability density function
$f_{\eta_t}(e) = \frac{\beta}{2 c \Gamma(1/\beta)} \exp(-(|e|/c)^\beta)$. -/
def ggdPDFReal (β c e : ℝ) : ℝ :=
  β / (2 * c * Real.Gamma (1 / β)) * Real.exp (-(|e| / c) ^ β)

/-- Definitional unfolding of `ggdPDFReal`. -/
lemma ggdPDFReal_def (β c e : ℝ) :
    ggdPDFReal β c e = β / (2 * c * Real.Gamma (1 / β)) * Real.exp (-(|e| / c) ^ β) := rfl

/-- Normalized generalized Gaussian log-likelihood $\ell(e) = -(|e|/c)^\beta$
(`\eqref{ell.Gen.Gaussian}`). -/
def ggdLogLik (β c e : ℝ) : ℝ :=
  -(|e| / c) ^ β

/-- Definitional unfolding of `ggdLogLik`. -/
lemma ggdLogLik_def (β c e : ℝ) : ggdLogLik β c e = -(|e| / c) ^ β := rfl

/-- Generalized Gaussian minorization curvature $h(e_t) = \frac{\beta}{c^\beta} |e_t|^{\beta - 2}$
(`\eqref{h_t.Gen.Gaussian}`). -/
def ggdCurvature (β c e_t : ℝ) : ℝ :=
  (β / c ^ β) * |e_t| ^ (β - 2)

/-- Definitional unfolding of `ggdCurvature`. -/
lemma ggdCurvature_def (β c e_t : ℝ) :
    ggdCurvature β c e_t = (β / c ^ β) * |e_t| ^ (β - 2) := rfl

/-- Generalized Gaussian regularization parameter
$\tau = \frac{(\sigma_\eta \kappa(\beta))^\beta}{\beta}$
(`\eqref{fixed.variance.Gen.Gaussian.tau}`). -/
def ggdRegParam (σ_η β : ℝ) : ℝ :=
  (σ_η * ggdScaleRatio β) ^ β / β

/-- Definitional unfolding of `ggdRegParam`. -/
lemma ggdRegParam_def (σ_η β : ℝ) :
    ggdRegParam σ_η β = (σ_η * ggdScaleRatio β) ^ β / β := rfl

/-- Output signal-to-noise ratio in decibels
$\mathrm{SNR} = 10 \log_{10}(P_{\mathrm{sig}} / v^*_\eta)$ (`\eqref{SNR.definition}`). -/
def outputSNRdB (signalPower noiseVar : ℝ) : ℝ :=
  10 * Real.logb 10 (signalPower / noiseVar)

/-- Definitional unfolding of `outputSNRdB`. -/
lemma outputSNRdB_def (signalPower noiseVar : ℝ) :
    outputSNRdB signalPower noiseVar = 10 * Real.logb 10 (signalPower / noiseVar) := rfl

/-- Normalized filter misalignment $\mathfrak{m}_t = \|w_t - h\|_2^2 / \|h\|_2^2$
(`\eqref{Misalignement.def}`). -/
def misalignment {ι : Type*} [Fintype ι] (w h : EuclideanSpace ℝ ι) : ℝ :=
  ‖w - h‖ ^ 2 / ‖h‖ ^ 2

/-- Definitional unfolding of `misalignment`. -/
lemma misalignment_def {ι : Type*} [Fintype ι] (w h : EuclideanSpace ℝ ι) :
    misalignment w h = ‖w - h‖ ^ 2 / ‖h‖ ^ 2 := rfl

/-- Asymptotic per-coordinate parameter variance
$\overline{v}_\infty = \overline{\mathfrak{m}}_\infty \|h\|^2 / M$
from Footnote 2 (`\eqref{Avg.Misalignement.def}`). -/
def asymptoticCoordVar {ι : Type*} [Fintype ι] (m_inf : ℝ) (h : EuclideanSpace ℝ ι) (M : ℕ) :
    ℝ :=
  m_inf * ‖h‖ ^ 2 / M

/-- Definitional unfolding of `asymptoticCoordVar`. -/
lemma asymptoticCoordVar_def {ι : Type*} [Fintype ι] (m_inf : ℝ) (h : EuclideanSpace ℝ ι)
    (M : ℕ) :
    asymptoticCoordVar m_inf h M = m_inf * ‖h‖ ^ 2 / M := rfl

end GeneralizedGaussianAndMetrics

end Papers.arxiv_2502_18325
