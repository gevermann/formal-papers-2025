module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Why Smooth Stability
   Assumptions Fail for ReLU Learning", arXiv:2512.22055 (v1), https://arxiv.org/abs/2512.22055.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Basic

/-!
# Definitions and Setup for ReLU Learning Smoothness Analysis

This module formalizes the setup, notation, ReLU parameterizations, squared-error loss, and global
$L$-smoothness proxy from Sections 2 and 3.1 of Ronald Katende, *Why Smooth Stability Assumptions
Fail for ReLU Learning* (`arXiv:2512.22055v1`), under standard Lean axioms.

The scalar ReLU activation is wired directly to the canonical shared carrier `Real.relu`
(`PaperLib.Analysis.Approximation.BarronRidge`) via a transparent abbreviation.

## Main declarations

* `Papers.«arxiv-2512.22055».relu`: Transparent abbreviation for `Real.relu`, the scalar ReLU
  activation $\sigma(u) = \max(0, u)$.
* `Papers.«arxiv-2512.22055».vecRelu`: Coordinatewise ReLU on $\mathbb{R}^m$.
* `Papers.«arxiv-2512.22055».twoLayerReluModel`: Two-layer parameterized ReLU network
  $f(x; \theta) = W_2 \sigma(W_1 x)$.
* `Papers.«arxiv-2512.22055».gradientUpdateMap` and `gradientTrajectory`: Gradient descent update
  operator $T(\theta) = \theta - \eta \nabla \mathcal{L}(\theta)$ and trajectory recursion
  $\theta_{t+1} = \theta_t - \eta \nabla \mathcal{L}(\theta_t)$.
* `Papers.«arxiv-2512.22055».param2D`, `featureVec`, `preActivation`, `activationBoundary`,
  `activeRegion`, and `inactiveRegion`: Parameter vectors $\theta = (w, b) \in \mathbb{R}^2$,
  augmented feature vector $(x, 1)$, affine pre-activation $s(\theta) = w x + b$, and the three
  activation regimes $\{s = 0\}$, $\{s > 0\}$, $\{s < 0\}$.
* `Papers.«arxiv-2512.22055».oneNeuronModel` and `reluLoss`: The one-neuron ReLU model
  $f(x; \theta) = \sigma(w x + b)$ and squared loss
  $\mathcal{L}(\theta) = \frac{1}{2}(f(x; \theta) - y)^2$.
* `Papers.«arxiv-2512.22055».IsGloballyGradLipschitzWith`: Global $L$-smoothness proxy
  $\|\nabla \mathcal{L}(\theta) - \nabla \mathcal{L}(\theta')\| \le L \|\theta - \theta'\|$.

## Source correspondence

* Section 2 (Setup and Notation, lines 145–163): `relu`, `vecRelu`, `twoLayerReluModel`,
  `gradientUpdateMap`, `gradientTrajectory`.
* Section 3.1 (`\label{subsec:setting}`, lines 167–193):
  - Equation (3.1) (`\label{eq:model-1d}`): `oneNeuronModel`.
  - Equation (3.2) (`\label{eq:loss}`): `reluLoss`.
  - Equation (3.3) (`\label{eq:L-smooth}`): `IsGloballyGradLipschitzWith`.
-/

public section

open Filter InnerProductSpace Matrix Metric Real Set
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Section 2: Setup and Notation -/

/-- The scalar rectified linear unit (ReLU) activation $\sigma(u) = \max(0, u)$, wired to the
canonical carrier `Real.relu`. -/
abbrev relu : ℝ → ℝ := Real.relu

/-- For strictly positive inputs, the ReLU activation is the identity. -/
theorem relu_of_pos {u : ℝ} (hu : 0 < u) : relu u = u :=
  Real.relu_of_nonneg hu.le

/-- For strictly negative inputs, the ReLU activation vanishes. -/
theorem relu_of_neg {u : ℝ} (hu : u < 0) : relu u = 0 :=
  Real.relu_of_nonpos hu.le

/-- At any strictly positive point $u > 0$, the ReLU activation has derivative $1$. -/
theorem hasDerivAt_relu_of_pos {u : ℝ} (hu : 0 < u) : HasDerivAt relu 1 u := by
  have h_eq : relu =ᶠ[𝓝 u] id := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact relu_of_pos hv
  exact (hasDerivAt_id u).congr_of_eventuallyEq h_eq

/-- At any strictly negative point $u < 0$, the ReLU activation has derivative $0$. -/
theorem hasDerivAt_relu_of_neg {u : ℝ} (hu : u < 0) : HasDerivAt relu 0 u := by
  have h_eq : relu =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
    exact relu_of_neg hv
  exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq h_eq

/-- The right-hand derivative of ReLU at the origin along $[0, \infty)$ is $1$. -/
theorem hasDerivWithinAt_relu_Ici_zero : HasDerivWithinAt relu 1 (Ici 0) 0 := by
  refine (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr ?_ Real.relu_zero
  intro u hu
  exact Real.relu_of_nonneg hu

/-- The left-hand derivative of ReLU at the origin along $(-\infty, 0]$ is $0$. -/
theorem hasDerivWithinAt_relu_Iic_zero : HasDerivWithinAt relu 0 (Iic 0) 0 := by
  refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ Real.relu_zero
  intro u hu
  exact Real.relu_of_nonpos hu

/-- The ReLU activation is not differentiable at the kink $u = 0$. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  intro h
  have hd_right : deriv relu 0 = 1 := by
    have h1 := (h.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    have h2 := hasDerivWithinAt_relu_Ici_zero.derivWithin (uniqueDiffWithinAt_Ici 0)
    exact h1.symm.trans h2
  have hd_left : deriv relu 0 = 0 := by
    have h1 := (h.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)
    have h2 := hasDerivWithinAt_relu_Iic_zero.derivWithin (uniqueDiffWithinAt_Iic 0)
    exact h1.symm.trans h2
  linarith

/-- Coordinatewise ReLU activation $\sigma(z)_i = \max(0, z_i)$ on $\mathbb{R}^m$. -/
def vecRelu {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ relu (z i))

/-- Unfolding lemma for `vecRelu`. -/
theorem vecRelu_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    vecRelu z = WithLp.toLp 2 (fun i ↦ relu (z i)) := by rfl

/-- Coordinate evaluation of `vecRelu`. -/
@[simp, grind =]
theorem vecRelu_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecRelu z i = relu (z i) := by rfl

/-- `vecRelu` maps the zero vector to the zero vector. -/
@[simp, grind =]
theorem vecRelu_zero {m : ℕ} : vecRelu (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i
  simp [Real.relu_zero]

/-- Coordinatewise ReLU is non-expansive with respect to the Euclidean norm. -/
theorem norm_vecRelu_sub_vecRelu_le {m : ℕ} (z w : EuclideanSpace ℝ (Fin m)) :
    ‖vecRelu z - vecRelu w‖ ≤ ‖z - w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h := Real.abs_relu_sub_relu_le (z i) (w i)
  have h0 : 0 ≤ |relu (z i) - relu (w i)| := abs_nonneg _
  simpa [Real.norm_eq_abs, sq_abs, sq] using mul_self_le_mul_self h0 h

/-- Coordinatewise ReLU on $\mathbb{R}^m$ is $1$-Lipschitz. -/
theorem lipschitzWith_vecRelu (m : ℕ) : LipschitzWith 1 (vecRelu (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  simpa [dist_eq_norm] using norm_vecRelu_sub_vecRelu_le z w

/-- Coordinatewise ReLU on $\mathbb{R}^m$ is continuous. -/
theorem continuous_vecRelu (m : ℕ) : Continuous (vecRelu (m := m)) :=
  (lipschitzWith_vecRelu m).continuous

/-- Two-layer ReLU network $f(x; \theta) = W_2 \sigma(W_1 x)$ with input dimension $n$,
hidden width $m$, and output dimension $k$. -/
def twoLayerReluModel {n m k : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (W₂ *ᵥ (vecRelu (WithLp.toLp 2 (W₁ *ᵥ x.ofLp))).ofLp)

/-- Unfolding lemma for `twoLayerReluModel`. -/
theorem twoLayerReluModel_def {n m k : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    twoLayerReluModel W₁ W₂ x =
      WithLp.toLp 2 (W₂ *ᵥ (vecRelu (WithLp.toLp 2 (W₁ *ᵥ x.ofLp))).ofLp) := by rfl

/-- Coordinate evaluation of `twoLayerReluModel`. -/
@[simp, grind =]
theorem twoLayerReluModel_apply {n m k : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    twoLayerReluModel W₁ W₂ x i =
      (W₂ *ᵥ (vecRelu (WithLp.toLp 2 (W₁ *ᵥ x.ofLp))).ofLp) i := by rfl

/-- A two-layer homogeneous ReLU network maps the zero input vector to zero. -/
@[simp, grind =]
theorem twoLayerReluModel_zero {n m k : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) :
    twoLayerReluModel W₁ W₂ 0 = 0 := by
  ext i
  simp [twoLayerReluModel]

/-- One-step gradient descent update map $T(\theta) = \theta - \eta \nabla \mathcal{L}(\theta)$
on a real Hilbert space $E$ with step size $\eta \in \mathbb{R}$. -/
noncomputable def gradientUpdateMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ : E) : E :=
  θ - η • gradient loss θ

/-- Unfolding lemma for `gradientUpdateMap`. -/
theorem gradientUpdateMap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) :
    gradientUpdateMap loss η = fun θ ↦ θ - η • gradient loss θ := by rfl

/-- Pointwise evaluation of `gradientUpdateMap`. -/
@[simp, grind =]
theorem gradientUpdateMap_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ : E) :
    gradientUpdateMap loss η θ = θ - η • gradient loss θ := by rfl

/-- Discrete-time gradient descent trajectory $\theta_t = T^t(\theta_0)$ generated by
iterating $\theta_{t+1} = \theta_t - \eta \nabla \mathcal{L}(\theta_t)$ from initialization
$\theta_0$. -/
noncomputable def gradientTrajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ₀ : E) (t : ℕ) : E :=
  (gradientUpdateMap loss η)^[t] θ₀

/-- Unfolding lemma for `gradientTrajectory`. -/
theorem gradientTrajectory_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ₀ : E) (t : ℕ) :
    gradientTrajectory loss η θ₀ t = (gradientUpdateMap loss η)^[t] θ₀ := by rfl

/-- At step $t = 0$, the gradient descent trajectory equals the initialization $\theta_0$. -/
@[simp, grind =]
theorem gradientTrajectory_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ₀ : E) :
    gradientTrajectory loss η θ₀ 0 = θ₀ := by rfl

/-- One-step recursion $\theta_{t+1} = T(\theta_t)$ for the gradient descent trajectory. -/
@[simp, grind =]
theorem gradientTrajectory_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ₀ : E) (t : ℕ) :
    gradientTrajectory loss η θ₀ (t + 1) =
      gradientUpdateMap loss η (gradientTrajectory loss η θ₀ t) :=
  Function.iterate_succ_apply' (gradientUpdateMap loss η) t θ₀

/-- Explicit gradient update recursion
$\theta_{t+1} = \theta_t - \eta \nabla \mathcal{L}(\theta_t)$. -/
theorem gradientTrajectory_succ_eq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : E → ℝ) (η : ℝ) (θ₀ : E) (t : ℕ) :
    gradientTrajectory loss η θ₀ (t + 1) =
      gradientTrajectory loss η θ₀ t - η • gradient loss (gradientTrajectory loss η θ₀ t) := by
  rw [gradientTrajectory_succ, gradientUpdateMap_apply]

/-! ### Section 3.1: Setting and Smoothness Proxy Under Test -/

/-- Constructor for a two-dimensional parameter vector $\theta = (w, b) \in \mathbb{R}^2$. -/
def param2D (w b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w, b]

/-- Unfolding lemma for `param2D`. -/
theorem param2D_def (w b : ℝ) : param2D w b = WithLp.toLp 2 ![w, b] := by rfl

/-- First coordinate (weight $w$) of `param2D w b`. -/
@[simp, grind =]
theorem param2D_zero (w b : ℝ) : param2D w b 0 = w := by rfl

/-- Second coordinate (bias $b$) of `param2D w b`. -/
@[simp, grind =]
theorem param2D_one (w b : ℝ) : param2D w b 1 = b := by rfl

/-- The parameter vector `(0, 0)` is the zero vector of $\mathbb{R}^2$. -/
@[simp, grind =]
theorem param2D_zero_zero : param2D 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Addition of two-dimensional parameter vectors. -/
@[simp, grind =]
theorem param2D_add (w₁ b₁ w₂ b₂ : ℝ) :
    param2D (w₁ + w₂) (b₁ + b₂) = param2D w₁ b₁ + param2D w₂ b₂ := by
  ext i
  fin_cases i <;> rfl

/-- Subtraction of two-dimensional parameter vectors. -/
@[simp, grind =]
theorem param2D_sub (w₁ b₁ w₂ b₂ : ℝ) :
    param2D (w₁ - w₂) (b₁ - b₂) = param2D w₁ b₁ - param2D w₂ b₂ := by
  ext i
  fin_cases i <;> rfl

/-- Scalar multiplication of a two-dimensional parameter vector. -/
@[simp, grind =]
theorem param2D_smul (c w b : ℝ) :
    param2D (c * w) (c * b) = c • param2D w b := by
  ext i
  fin_cases i <;> rfl

/-- Reconstructing any vector $\theta \in \mathbb{R}^2$ from its two coordinates. -/
@[simp, grind =]
theorem param2D_eta (θ : EuclideanSpace ℝ (Fin 2)) : param2D (θ 0) (θ 1) = θ := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean inner product of two vectors in $\mathbb{R}^2$ in terms of their coordinates. -/
private theorem inner_euclideanSpace_fin_two (θ θ' : EuclideanSpace ℝ (Fin 2)) :
    ⟪θ, θ'⟫ = θ 0 * θ' 0 + θ 1 * θ' 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Euclidean inner product of `param2D w₁ b₁` and `param2D w₂ b₂`. -/
theorem inner_param2D (w₁ b₁ w₂ b₂ : ℝ) :
    ⟪param2D w₁ b₁, param2D w₂ b₂⟫ = w₁ * w₂ + b₁ * b₂ := by
  rw [inner_euclideanSpace_fin_two, param2D_zero, param2D_zero, param2D_one, param2D_one]

/-- Squared Euclidean norm of `param2D w b`. -/
theorem norm_param2D_sq (w b : ℝ) : ‖param2D w b‖ ^ 2 = w ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_param2D, sq, sq]

/-- Euclidean norm of `param2D w b`. -/
theorem norm_param2D (w b : ℝ) : ‖param2D w b‖ = √(w ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_param2D_sq]

/-- The augmented feature vector $(x, 1) \in \mathbb{R}^2$ for input $x \in \mathbb{R}$. -/
def featureVec (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  param2D x 1

/-- Unfolding lemma for `featureVec`. -/
theorem featureVec_def (x : ℝ) : featureVec x = param2D x 1 := by rfl

/-- First coordinate of `featureVec x`. -/
@[simp, grind =]
theorem featureVec_zero (x : ℝ) : featureVec x 0 = x := by rfl

/-- Second coordinate of `featureVec x`. -/
@[simp, grind =]
theorem featureVec_one (x : ℝ) : featureVec x 1 = 1 := by rfl

/-- Squared Euclidean norm $\|(x, 1)\|^2 = x^2 + 1$. -/
theorem norm_featureVec_sq (x : ℝ) : ‖featureVec x‖ ^ 2 = x ^ 2 + 1 := by
  simpa [featureVec] using norm_param2D_sq x 1

/-- Euclidean norm $\|(x, 1)\| = \sqrt{x^2 + 1}$. -/
theorem norm_featureVec (x : ℝ) : ‖featureVec x‖ = √(x ^ 2 + 1) := by
  simpa [featureVec] using norm_param2D x 1

/-- The squared norm $\|(x, 1)\|^2 = x^2 + 1$ is strictly positive for every $x \in \mathbb{R}$. -/
theorem norm_featureVec_sq_pos (x : ℝ) : 0 < ‖featureVec x‖ ^ 2 := by
  rw [norm_featureVec_sq]
  positivity

/-- The norm $\|(x, 1)\|$ is strictly positive for every $x \in \mathbb{R}$. -/
theorem norm_featureVec_pos (x : ℝ) : 0 < ‖featureVec x‖ := by
  have hsq := norm_featureVec_sq_pos x
  nlinarith [norm_nonneg (featureVec x)]

/-- The norm $\|(x, 1)\|$ is nonzero for every $x \in \mathbb{R}$. -/
theorem norm_featureVec_ne_zero (x : ℝ) : ‖featureVec x‖ ≠ 0 :=
  (norm_featureVec_pos x).ne'

/-- The feature vector $(x, 1)$ is never the zero vector. -/
theorem featureVec_ne_zero (x : ℝ) : featureVec x ≠ 0 :=
  norm_ne_zero_iff.mp (norm_featureVec_ne_zero x)

/-- The affine pre-activation $s(\theta) = w x + b$ for $\theta = (w, b) \in \mathbb{R}^2$. -/
def preActivation (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  θ 0 * x + θ 1

/-- Unfolding lemma for `preActivation`. -/
theorem preActivation_def (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x θ = θ 0 * x + θ 1 := by rfl

/-- The pre-activation $s(\theta) = \langle \theta, (x, 1) \rangle$ as an inner product. -/
theorem preActivation_eq_inner (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x θ = ⟪θ, featureVec x⟫ := by
  rw [inner_euclideanSpace_fin_two, featureVec_zero, featureVec_one, mul_one, preActivation_def]

/-- Symmetric inner-product representation $s(\theta) = \langle (x, 1), \theta \rangle$. -/
theorem preActivation_eq_inner_left (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x θ = ⟪featureVec x, θ⟫ := by
  rw [real_inner_comm, preActivation_eq_inner]

/-- Evaluation of `preActivation` on `param2D w b`. -/
@[simp, grind =]
theorem preActivation_param2D (x w b : ℝ) :
    preActivation x (param2D w b) = w * x + b := by rfl

/-- The pre-activation vanishes at the origin $\theta = 0$. -/
@[simp, grind =]
theorem preActivation_zero (x : ℝ) : preActivation x 0 = 0 := by
  simp [preActivation]

/-- Linearity of `preActivation` with respect to parameter addition. -/
theorem preActivation_add (x : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x (θ₁ + θ₂) = preActivation x θ₁ + preActivation x θ₂ := by
  simp only [preActivation_eq_inner, inner_add_left]

/-- Linearity of `preActivation` with respect to parameter subtraction. -/
theorem preActivation_sub (x : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x (θ₁ - θ₂) = preActivation x θ₁ - preActivation x θ₂ := by
  simp only [preActivation_eq_inner, inner_sub_left]

/-- Homogeneity of `preActivation` with respect to scalar multiplication. -/
theorem preActivation_smul (x c : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    preActivation x (c • θ) = c * preActivation x θ := by
  simp only [preActivation_eq_inner, real_inner_smul_left]

/-- Evaluating `preActivation x` on the feature vector $(x, 1)$ gives $\|(x, 1)\|^2$. -/
theorem preActivation_featureVec (x : ℝ) :
    preActivation x (featureVec x) = ‖featureVec x‖ ^ 2 := by
  rw [preActivation_eq_inner, real_inner_self_eq_norm_sq]

/-- The pre-activation map $\theta \mapsto s(\theta)$ has Fréchet derivative
$\langle (x, 1), \cdot \rangle$. -/
theorem hasFDerivAt_preActivation (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (preActivation x)
      (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)) θ := by
  have h_eq : preActivation x =
      ⇑(toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)) := by
    ext v
    rw [preActivation_eq_inner_left, toDual_apply_apply]
  rw [h_eq]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)).hasFDerivAt

/-- The pre-activation map $\theta \mapsto w x + b$ has constant gradient $(x, 1)$. -/
theorem hasGradientAt_preActivation (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (preActivation x) (featureVec x) θ :=
  hasFDerivAt_preActivation x θ

/-- The gradient of `preActivation x` at any parameter $\theta$ is `featureVec x`. -/
@[simp, grind =]
theorem gradient_preActivation (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (preActivation x) θ = featureVec x :=
  (hasGradientAt_preActivation x θ).gradient

/-- The pre-activation map $\theta \mapsto w x + b$ is continuous. -/
theorem continuous_preActivation (x : ℝ) : Continuous (preActivation x) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasGradientAt_preActivation x θ).continuousAt

/-- The activation boundary hyperplane $\{\theta \in \mathbb{R}^2 \mid w x + b = 0\}$. -/
def activationBoundary (x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | preActivation x θ = 0}

/-- Unfolding lemma for `activationBoundary`. -/
theorem activationBoundary_def (x : ℝ) :
    activationBoundary x = {θ | preActivation x θ = 0} := by rfl

/-- Membership characterization for `activationBoundary`. -/
@[simp, grind =]
theorem mem_activationBoundary_iff {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ activationBoundary x ↔ preActivation x θ = 0 := Iff.rfl

/-- The active half-space $\{\theta \in \mathbb{R}^2 \mid w x + b > 0\}$. -/
def activeRegion (x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | 0 < preActivation x θ}

/-- Unfolding lemma for `activeRegion`. -/
theorem activeRegion_def (x : ℝ) :
    activeRegion x = {θ | 0 < preActivation x θ} := by rfl

/-- Membership characterization for `activeRegion`. -/
@[simp, grind =]
theorem mem_activeRegion_iff {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ activeRegion x ↔ 0 < preActivation x θ := Iff.rfl

/-- The inactive half-space $\{\theta \in \mathbb{R}^2 \mid w x + b < 0\}$. -/
def inactiveRegion (x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | preActivation x θ < 0}

/-- Unfolding lemma for `inactiveRegion`. -/
theorem inactiveRegion_def (x : ℝ) :
    inactiveRegion x = {θ | preActivation x θ < 0} := by rfl

/-- Membership characterization for `inactiveRegion`. -/
@[simp, grind =]
theorem mem_inactiveRegion_iff {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ inactiveRegion x ↔ preActivation x θ < 0 := Iff.rfl

/-- The activation boundary $\{w x + b = 0\}$ is a closed set in $\mathbb{R}^2$. -/
theorem isClosed_activationBoundary (x : ℝ) : IsClosed (activationBoundary x) :=
  isClosed_eq (continuous_preActivation x) continuous_const

/-- The active region $\{w x + b > 0\}$ is an open half-space in $\mathbb{R}^2$. -/
theorem isOpen_activeRegion (x : ℝ) : IsOpen (activeRegion x) :=
  isOpen_lt continuous_const (continuous_preActivation x)

/-- The inactive region $\{w x + b < 0\}$ is an open half-space in $\mathbb{R}^2$. -/
theorem isOpen_inactiveRegion (x : ℝ) : IsOpen (inactiveRegion x) :=
  isOpen_lt (continuous_preActivation x) continuous_const

/-- The activation boundary $\{w x + b = 0\}$ is convex. -/
theorem convex_activationBoundary (x : ℝ) : Convex ℝ (activationBoundary x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b _ _ _
  simp only [mem_activationBoundary_iff] at hθ₁ hθ₂ ⊢
  rw [preActivation_add, preActivation_smul, preActivation_smul, hθ₁, hθ₂]
  ring

/-- The active half-space $\{w x + b > 0\}$ is convex. -/
theorem convex_activeRegion (x : ℝ) : Convex ℝ (activeRegion x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  simp only [mem_activeRegion_iff] at hθ₁ hθ₂ ⊢
  rw [preActivation_add, preActivation_smul, preActivation_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    linarith
  · have h1 : 0 < a * preActivation x θ₁ := mul_pos ha' hθ₁
    have h2 : 0 ≤ b * preActivation x θ₂ := mul_nonneg hb hθ₂.le
    linarith

/-- The inactive half-space $\{w x + b < 0\}$ is convex. -/
theorem convex_inactiveRegion (x : ℝ) : Convex ℝ (inactiveRegion x) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  simp only [mem_inactiveRegion_iff] at hθ₁ hθ₂ ⊢
  rw [preActivation_add, preActivation_smul, preActivation_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    linarith
  · have h1 : a * preActivation x θ₁ < 0 := mul_neg_of_pos_of_neg ha' hθ₁
    have h2 : b * preActivation x θ₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hθ₂.le
    linarith

/-- The active and inactive half-spaces are disjoint. -/
theorem disjoint_activeRegion_inactiveRegion (x : ℝ) :
    Disjoint (activeRegion x) (inactiveRegion x) := by
  rw [Set.disjoint_iff]
  intro θ ⟨h₁, h₂⟩
  simp only [mem_activeRegion_iff, mem_inactiveRegion_iff] at h₁ h₂
  linarith

/-- The origin $\theta = (0, 0)$ lies on the activation boundary for every input $x$. -/
theorem zero_mem_activationBoundary (x : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ activationBoundary x := by
  simp [activationBoundary]

/-- For any nonzero input $x \neq 0$ and bias $b \in \mathbb{R}$, the parameter pair
$(-b / x, b)$ lies on the activation boundary $w x + b = 0$. -/
theorem param2D_neg_div_mem_activationBoundary {x : ℝ} (hx : x ≠ 0) (b : ℝ) :
    param2D (-b / x) b ∈ activationBoundary x := by
  rw [mem_activationBoundary_iff, preActivation_param2D, div_mul_cancel₀ (-b) hx, neg_add_cancel]

/-- The one-neuron ReLU model $f(x; \theta) = \sigma(w x + b)$ on $\mathbb{R}^2$. -/
def oneNeuronModel (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  relu (preActivation x θ)

/-- Unfolding lemma for `oneNeuronModel`. -/
theorem oneNeuronModel_def (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    oneNeuronModel x θ = relu (preActivation x θ) := by rfl

/-- Evaluation of `oneNeuronModel` on `param2D w b`. -/
@[simp, grind =]
theorem oneNeuronModel_param2D (x w b : ℝ) :
    oneNeuronModel x (param2D w b) = relu (w * x + b) := by rfl

/-- On the active region $\{w x + b > 0\}$, the one-neuron ReLU model equals the affine
pre-activation $s(\theta) = w x + b$. -/
theorem oneNeuronModel_of_mem_activeRegion {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ activeRegion x) : oneNeuronModel x θ = preActivation x θ :=
  relu_of_pos hθ

/-- On the inactive region $\{w x + b < 0\}$, the one-neuron ReLU model vanishes identically. -/
theorem oneNeuronModel_of_mem_inactiveRegion {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ inactiveRegion x) : oneNeuronModel x θ = 0 :=
  relu_of_neg hθ

/-- On the activation boundary $\{w x + b = 0\}$, the one-neuron ReLU model evaluates to $0$. -/
theorem oneNeuronModel_of_mem_activationBoundary {x : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ activationBoundary x) : oneNeuronModel x θ = 0 := by
  rw [oneNeuronModel_def, mem_activationBoundary_iff.mp hθ]
  exact Real.relu_zero

/-- The one-neuron ReLU model $\theta \mapsto \sigma(w x + b)$ is continuous on $\mathbb{R}^2$. -/
theorem continuous_oneNeuronModel (x : ℝ) : Continuous (oneNeuronModel x) :=
  Real.continuous_relu.comp (continuous_preActivation x)

/-- The single-datum squared-error ReLU loss
$\mathcal{L}(\theta) = \frac{1}{2}(f(x; \theta) - y)^2$. -/
noncomputable def reluLoss (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (oneNeuronModel x θ - y) ^ 2

/-- Unfolding lemma for `reluLoss`. -/
theorem reluLoss_def (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reluLoss x y θ = (1 / 2 : ℝ) * (oneNeuronModel x θ - y) ^ 2 := by rfl

/-- On the active region $\{w x + b > 0\}$, the ReLU loss equals the quadratic
$\frac{1}{2}(s(\theta) - y)^2$. -/
theorem reluLoss_of_mem_activeRegion {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ activeRegion x) :
    reluLoss x y θ = (1 / 2 : ℝ) * (preActivation x θ - y) ^ 2 := by
  rw [reluLoss_def, oneNeuronModel_of_mem_activeRegion hθ]

/-- On the inactive region $\{w x + b < 0\}$, the ReLU loss is the constant $\frac{1}{2} y^2$. -/
theorem reluLoss_of_mem_inactiveRegion {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ inactiveRegion x) :
    reluLoss x y θ = (1 / 2 : ℝ) * y ^ 2 := by
  rw [reluLoss_def, oneNeuronModel_of_mem_inactiveRegion hθ, zero_sub, neg_sq]

/-- On the activation boundary $\{w x + b = 0\}$, the ReLU loss evaluates to $\frac{1}{2} y^2$. -/
theorem reluLoss_of_mem_activationBoundary {x y : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ activationBoundary x) :
    reluLoss x y θ = (1 / 2 : ℝ) * y ^ 2 := by
  rw [reluLoss_def, oneNeuronModel_of_mem_activationBoundary hθ, zero_sub, neg_sq]

/-- The squared-error ReLU loss is non-negative everywhere. -/
theorem reluLoss_nonneg (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ reluLoss x y θ := by
  rw [reluLoss_def]
  positivity

/-- The ReLU loss $\theta \mapsto \frac{1}{2}(\sigma(w x + b) - y)^2$ is continuous on
$\mathbb{R}^2$. -/
theorem continuous_reluLoss (x y : ℝ) : Continuous (reluLoss x y) :=
  continuous_const.mul (((continuous_oneNeuronModel x).sub continuous_const).pow 2)

/-- Global $L$-smoothness (gradient Lipschitzness with constant $L \in \mathbb{R}$) of a loss
functional $\mathcal{L} : E \to \mathbb{R}$ on a real Hilbert space $E$:
$\|\nabla \mathcal{L}(\theta) - \nabla \mathcal{L}(\theta')\| \le L \|\theta - \theta'\|$
for all $\theta, \theta' \in E$. -/
def IsGloballyGradLipschitzWith {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (loss : E → ℝ) : Prop :=
  ∀ θ θ' : E, ‖gradient loss θ - gradient loss θ'‖ ≤ L * ‖θ - θ'‖

/-- Unfolding lemma for `IsGloballyGradLipschitzWith`. -/
theorem isGloballyGradLipschitzWith_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (loss : E → ℝ) :
    IsGloballyGradLipschitzWith L loss =
      (∀ θ θ' : E, ‖gradient loss θ - gradient loss θ'‖ ≤ L * ‖θ - θ'‖) := by rfl

/-- Characterization of `IsGloballyGradLipschitzWith`. -/
@[simp, grind =]
theorem isGloballyGradLipschitzWith_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {loss : E → ℝ} :
    IsGloballyGradLipschitzWith L loss ↔
      ∀ θ θ' : E, ‖gradient loss θ - gradient loss θ'‖ ≤ L * ‖θ - θ'‖ := Iff.rfl

/-- For a non-negative constant $K \in \mathbb{R}_{\ge 0}$, global $K$-smoothness is equivalent to
`LipschitzWith K (gradient loss)`. -/
theorem isGloballyGradLipschitzWith_iff_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ℝ≥0) (loss : E → ℝ) :
    IsGloballyGradLipschitzWith (K : ℝ) loss ↔ LipschitzWith K (gradient loss) := by
  simp only [IsGloballyGradLipschitzWith, lipschitzWith_iff_dist_le_mul, dist_eq_norm]

end Papers.arxiv_2512_22055
