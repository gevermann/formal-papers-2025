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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2512_22055.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Divergence of Smooth Surrogate Lipschitz Constants in the ReLU Limit

This module formalizes Section 3.3 ("Why smooth surrogates do not transfer uniformly to ReLU") of
Ronald Katende, *Why Smooth Stability Assumptions Fail for ReLU Learning* (`arXiv:2512.22055v1`),
under standard Lean axioms.

The rank-one outer product $(x, 1)(x, 1)^\top$ is represented using Mathlib's canonical operator
`InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x)`
(`Mathlib.Analysis.InnerProductSpace.LinearMap`).
Concrete softplus instantiation, global $L_\beta$-smoothness non-vacuity, and the Equation (3.4)
counterexample live in `Papers.«arxiv-2512.22055».SoftplusSurrogate`.

## Main declarations

* `Papers.«arxiv-2512.22055».surrogateModel` and `surrogateLoss`: Smooth surrogate one-neuron model
  $f_\beta(x; \theta) = \sigma_\beta(w x + b)$ and squared-error loss
  $\mathcal{L}_\beta(\theta) = \frac{1}{2}(f_\beta(x; \theta) - y)^2$, together with pointwise
  convergence to `oneNeuronModel` and `reluLoss`.
* `Papers.«arxiv-2512.22055».hasGradientAt_surrogateLoss` and `gradient_surrogateLoss`: Exact
  surrogate gradient $\nabla \mathcal{L}_\beta(\theta) = (\sigma_\beta(s(\theta)) - y)
  \sigma_\beta'(s(\theta)) (x, 1)$.
* `Papers.«arxiv-2512.22055».norm_rankOne_featureVec`, `surrogateHessianCoeff`,
  `hasFDerivAt_gradient_surrogateLoss`, `fderiv_gradient_surrogateLoss`, and
  `norm_fderiv_gradient_surrogateLoss`: Exact Fréchet derivative of $\nabla \mathcal{L}_\beta$
  via `InnerProductSpace.rankOne` and its operator norm
  $\|\nabla^2 \mathcal{L}_\beta(\theta)\| = |(\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)
  \sigma_\beta''(s)| \, \|(x, 1)\|^2$.
* `Papers.«arxiv-2512.22055».hessian_norm_lower_bound_of_nonneg` and
  `hessian_norm_lower_bound_of_abs_deriv_le_one`: Lower bounds on
  $\|\nabla^2 \mathcal{L}_\beta(\theta)\|$ in terms of $|(\sigma_\beta(s) - y)\sigma_\beta''(s)|$.
* `Papers.«arxiv-2512.22055».norm_fderiv_gradient_surrogateLoss_le`: Classical smooth calculus
  bound $\|\nabla^2 \mathcal{L}_\beta(\theta)\| \le L_\beta$ whenever $\nabla \mathcal{L}_\beta$ is
  globally $L_\beta$-Lipschitz.
* `Papers.«arxiv-2512.22055».exists_abs_second_deriv_ge_second_diff`,
  `eventually_exists_second_deriv_ge_of_tendsto_relu`, and
  `exists_tendsto_zero_and_second_deriv_atTop`: Quantitative second-difference mean-value bound and
  curvature concentration $\sup_{|u| < r} |\sigma_\beta''(u)| \to \infty$ near the kink $u = 0$.
* `Papers.«arxiv-2512.22055».tendsto_surrogate_lipschitz_atTop_nat`,
  `tendsto_surrogate_lipschitz_atTop_real`, and
  `tendsto_surrogate_lipschitz_atTop_of_tendsto`: Proposition 1 (`\label{prop:surrogate-diverges}`),
  proving $L_\beta \to +\infty$ for smooth surrogates converging pointwise to ReLU.

## Source correspondence

* Section 3.3 (`\label{subsec:surrogates}`, lines 276–319):
  - Surrogate model and loss (line 283): `surrogateModel`, `surrogateLoss`,
    `tendsto_surrogateModel`, `tendsto_surrogateLoss`.
  - Surrogate gradient and Hessian formulas (lines 287–298): `hasGradientAt_surrogateLoss`,
    `gradient_surrogateLoss`, `surrogateHessianCoeff`, `hasFDerivAt_gradient_surrogateLoss`,
    `fderiv_gradient_surrogateLoss`, `norm_fderiv_gradient_surrogateLoss`.
  - Operator norm of $(x, 1)(x, 1)^\top$ (line 307): `norm_rankOne_featureVec`,
    `norm_rankOne_featureVec_eq`.
  - Equation (3.4) (`\label{eq:hess-lower}`, lines 301–306):
    `hessian_norm_lower_bound_of_nonneg`, `hessian_norm_lower_bound_of_abs_deriv_le_one`.
  - Curvature concentration near $u = 0$ and Hessian blow-up (lines 309–317):
    `exists_abs_second_deriv_ge_second_diff`,
    `eventually_exists_second_deriv_ge_of_tendsto_relu`,
    `exists_tendsto_zero_and_second_deriv_atTop`,
    `tendsto_surrogate_at_seq_zero`, `tendsto_hessian_norm_atTop_seq`.
  - Classical Hessian bound under global $L_\beta$-smoothness (line 318):
    `norm_fderiv_gradient_surrogateLoss_le`.
  - Proposition 1 (`\label{prop:surrogate-diverges}`, lines 281–284):
    `tendsto_surrogate_lipschitz_atTop_nat`, `tendsto_surrogate_lipschitz_atTop_real`,
    `tendsto_surrogate_lipschitz_atTop_of_tendsto`.
-/

public section

open Filter InnerProductSpace Metric Real Set
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Smooth Surrogate Model and Squared-Error Loss -/

/-- The one-neuron smooth surrogate model $f_\beta(x; \theta) = \sigma_\beta(w x + b)$ on
$\mathbb{R}^2$ associated with a scalar surrogate activation $\sigma_\beta : \mathbb{R} \to
\mathbb{R}$. -/
def surrogateModel (σ_β : ℝ → ℝ) (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ_β (preActivation x θ)

/-- Unfolding lemma for `surrogateModel`. -/
theorem surrogateModel_def (σ_β : ℝ → ℝ) (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    surrogateModel σ_β x θ = σ_β (preActivation x θ) := by rfl

/-- Evaluation of `surrogateModel` at parameter $\theta$. -/
@[simp, grind =]
theorem surrogateModel_apply (σ_β : ℝ → ℝ) (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    surrogateModel σ_β x θ = σ_β (preActivation x θ) := by rfl

/-- When the activation is `relu`, the surrogate model reduces to `oneNeuronModel`. -/
theorem surrogateModel_relu (x : ℝ) : surrogateModel relu x = oneNeuronModel x := by
  ext θ
  rw [surrogateModel_def, oneNeuronModel_def]

/-- The single-datum squared-error surrogate loss
$\mathcal{L}_\beta(\theta) = \frac{1}{2}(f_\beta(x; \theta) - y)^2$. -/
noncomputable def surrogateLoss (σ_β : ℝ → ℝ) (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (surrogateModel σ_β x θ - y) ^ 2

/-- Unfolding lemma for `surrogateLoss`. -/
theorem surrogateLoss_def (σ_β : ℝ → ℝ) (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    surrogateLoss σ_β x y θ = (1 / 2 : ℝ) * (surrogateModel σ_β x θ - y) ^ 2 := by rfl

/-- Pointwise evaluation of `surrogateLoss` in terms of `preActivation`. -/
@[simp, grind =]
theorem surrogateLoss_apply (σ_β : ℝ → ℝ) (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    surrogateLoss σ_β x y θ = (1 / 2 : ℝ) * (σ_β (preActivation x θ) - y) ^ 2 := by rfl

/-- When the activation is `relu`, the surrogate loss reduces to `reluLoss`. -/
theorem surrogateLoss_relu (x y : ℝ) : surrogateLoss relu x y = reluLoss x y := by
  ext θ
  rw [surrogateLoss_def, reluLoss_def, surrogateModel_relu]

/-- The squared-error surrogate loss is non-negative for all parameters $\theta \in \mathbb{R}^2$.
-/
theorem surrogateLoss_nonneg (σ_β : ℝ → ℝ) (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ surrogateLoss σ_β x y θ := by
  rw [surrogateLoss_apply]
  positivity

/-- If a family of activations $\sigma_\beta$ converges pointwise to `relu` along a filter `l`,
then the surrogate model $f_\beta(x; \theta)$ converges pointwise to `oneNeuronModel x θ`. -/
theorem tendsto_surrogateModel {ι : Type*} {l : Filter ι} {σ_β : ι → ℝ → ℝ}
    (h : ∀ u : ℝ, Tendsto (fun β ↦ σ_β β u) l (𝓝 (relu u))) (x : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun β ↦ surrogateModel (σ_β β) x θ) l (𝓝 (oneNeuronModel x θ)) := by
  rw [oneNeuronModel_def]
  exact h (preActivation x θ)

/-- If a family of activations $\sigma_\beta$ converges pointwise to `relu` along a filter `l`,
then the surrogate loss $\mathcal{L}_\beta(\theta)$ converges pointwise to `reluLoss x y θ`. -/
theorem tendsto_surrogateLoss {ι : Type*} {l : Filter ι} {σ_β : ι → ℝ → ℝ}
    (h : ∀ u : ℝ, Tendsto (fun β ↦ σ_β β u) l (𝓝 (relu u))) (x y : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun β ↦ surrogateLoss (σ_β β) x y θ) l (𝓝 (reluLoss x y θ)) := by
  have h_eq : (fun β ↦ surrogateLoss (σ_β β) x y θ) =
      fun β ↦ (1 / 2 : ℝ) * (surrogateModel (σ_β β) x θ - y) ^ 2 := rfl
  rw [h_eq, reluLoss_def]
  exact (((tendsto_surrogateModel h x θ).sub tendsto_const_nhds).pow 2).const_mul (1 / 2 : ℝ)

/-! ### Exact Surrogate Gradient and Hessian Operator via Canonical `rankOne` -/

/-- Auxiliary derivative of the 1D composite loss $u \mapsto \frac{1}{2}(\sigma_\beta(u) - y)^2$. -/
private theorem hasDerivAt_surrogate_quad {σ_β : ℝ → ℝ} {u : ℝ} (y : ℝ)
    (hσ : DifferentiableAt ℝ σ_β u) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (σ_β s - y) ^ 2)
      ((σ_β u - y) * deriv σ_β u) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ σ_β s - y) (deriv σ_β u) u :=
    hσ.hasDerivAt.sub_const y
  have h2 : HasDerivAt (fun s : ℝ ↦ (σ_β s - y) * (σ_β s - y))
      (deriv σ_β u * (σ_β u - y) + (σ_β u - y) * deriv σ_β u) u :=
    h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (σ_β s - y) ^ 2)
      (2 * (σ_β u - y) * deriv σ_β u) u := by
    convert h2 using 1
    · ext s; ring
    · ring
  have h4 := h3.const_mul (1 / 2 : ℝ)
  convert h4 using 1
  ring

/-- Whenever $\sigma_\beta$ is differentiable at $s(\theta) = w x + b$, the surrogate loss
$\mathcal{L}_\beta$ has Fréchet derivative
$(\sigma_\beta(s(\theta)) - y)\sigma_\beta'(s(\theta)) \langle (x, 1), \cdot \rangle$ at
$\theta$. -/
theorem hasFDerivAt_surrogateLoss {σ_β : ℝ → ℝ} {x : ℝ} (y : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hσ : DifferentiableAt ℝ σ_β (preActivation x θ)) :
    HasFDerivAt (surrogateLoss σ_β x y)
      (((σ_β (preActivation x θ) - y) * deriv σ_β (preActivation x θ)) •
        toDual ℝ (EuclideanSpace ℝ (Fin 2)) (featureVec x)) θ := by
  have hf := hasFDerivAt_preActivation x θ
  have hg := hasDerivAt_surrogate_quad y hσ
  exact hg.comp_hasFDerivAt θ hf

/-- Whenever $\sigma_\beta$ is differentiable at $s(\theta) = w x + b$, the surrogate loss
$\mathcal{L}_\beta$ has Fréchet gradient
$\nabla \mathcal{L}_\beta(\theta) = (\sigma_\beta(s(\theta)) - y)\sigma_\beta'(s(\theta))
(x, 1)$. -/
theorem hasGradientAt_surrogateLoss {σ_β : ℝ → ℝ} {x : ℝ} (y : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hσ : DifferentiableAt ℝ σ_β (preActivation x θ)) :
    HasGradientAt (surrogateLoss σ_β x y)
      (((σ_β (preActivation x θ) - y) * deriv σ_β (preActivation x θ)) • featureVec x) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hasFDerivAt_surrogateLoss y hσ

/-- Explicit formula for the gradient of `surrogateLoss` at $\theta$ when $\sigma_\beta$ is
differentiable at $s(\theta)$. -/
theorem gradient_surrogateLoss {σ_β : ℝ → ℝ} {x : ℝ} (y : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hσ : DifferentiableAt ℝ σ_β (preActivation x θ)) :
    gradient (surrogateLoss σ_β x y) θ =
      ((σ_β (preActivation x θ) - y) * deriv σ_β (preActivation x θ)) • featureVec x :=
  (hasGradientAt_surrogateLoss y hσ).gradient

/-- The rank-one operator $(x, 1)(x, 1)^\top = \mathrm{rankOne}\,\mathbb{R}\,(x, 1)\,(x, 1)$ has
operator norm $\|(x, 1)\|^2$. -/
theorem norm_rankOne_featureVec (x : ℝ) :
    ‖InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x)‖ = ‖featureVec x‖ ^ 2 := by
  rw [InnerProductSpace.norm_rankOne, sq]

/-- Explicit formula $\|(x, 1)(x, 1)^\top\| = x^2 + 1$ for the operator norm of the rank-one
feature outer product. -/
theorem norm_rankOne_featureVec_eq (x : ℝ) :
    ‖InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x)‖ = x ^ 2 + 1 := by
  rw [norm_rankOne_featureVec, norm_featureVec_sq]

/-- Scalar coefficient $(\sigma_\beta'(s))^2 + (\sigma_\beta(s) - y)\sigma_\beta''(s)$ appearing in
the surrogate Hessian $\nabla^2 \mathcal{L}_\beta(\theta)$. -/
noncomputable def surrogateHessianCoeff (σ_β : ℝ → ℝ) (y s : ℝ) : ℝ :=
  (deriv σ_β s) ^ 2 + (σ_β s - y) * deriv (deriv σ_β) s

/-- Unfolding lemma for `surrogateHessianCoeff`. -/
theorem surrogateHessianCoeff_def (σ_β : ℝ → ℝ) (y s : ℝ) :
    surrogateHessianCoeff σ_β y s =
      (deriv σ_β s) ^ 2 + (σ_β s - y) * deriv (deriv σ_β) s := by rfl

/-- Helper: a $C^2$ function $g : \mathbb{R} \to \mathbb{R}$ is differentiable and has a
differentiable first derivative. -/
private theorem differentiable_and_deriv_of_contDiff_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) := by
  have hg1 : ContDiff ℝ ((1 : ℕ) + 1) g := hg
  rw [contDiff_succ_iff_deriv] at hg1
  exact ⟨hg1.1, hg1.2.2.differentiable one_ne_zero⟩

/-- Helper: the derivative of $s \mapsto (\sigma_\beta(s) - y)\sigma_\beta'(s)$ at $s$ is
`surrogateHessianCoeff σ_β y s`. -/
private theorem hasDerivAt_surrogateGradScalar {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (y s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (σ_β u - y) * deriv σ_β u)
      (surrogateHessianCoeff σ_β y s) s := by
  obtain ⟨hd1, hd2⟩ := differentiable_and_deriv_of_contDiff_two hσ
  have h1 : HasDerivAt (fun u : ℝ ↦ σ_β u - y) (deriv σ_β s) s :=
    (hd1 s).hasDerivAt.sub_const y
  have h2 : HasDerivAt (deriv σ_β) (deriv (deriv σ_β) s) s :=
    (hd2 s).hasDerivAt
  have h3 := h1.mul h2
  convert h3 using 1
  rw [surrogateHessianCoeff_def, sq]

/-- For a $C^2$ surrogate activation $\sigma_\beta$, the gradient map
$\theta \mapsto \nabla \mathcal{L}_\beta(\theta)$ is Fréchet differentiable at every
$\theta \in \mathbb{R}^2$ with Hessian operator
$\nabla^2 \mathcal{L}_\beta(\theta) = \big((\sigma_\beta'(s))^2 +
(\sigma_\beta(s) - y)\sigma_\beta''(s)\big) (x, 1)(x, 1)^\top$, where $s = s(\theta)$. -/
theorem hasFDerivAt_gradient_surrogateLoss {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient (surrogateLoss σ_β x y))
      (surrogateHessianCoeff σ_β y (preActivation x θ) •
        InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x)) θ := by
  obtain ⟨hd1, _⟩ := differentiable_and_deriv_of_contDiff_two hσ
  have h_grad_eq : gradient (surrogateLoss σ_β x y) =
      fun θ' ↦ ((σ_β (preActivation x θ') - y) * deriv σ_β (preActivation x θ')) •
        featureVec x := by
    ext θ' i
    rw [gradient_surrogateLoss y (hd1 (preActivation x θ'))]
  rw [h_grad_eq]
  have hf : HasFDerivAt (preActivation x) (innerSL ℝ (featureVec x)) θ :=
    hasFDerivAt_preActivation x θ
  have hg : HasDerivAt (fun u : ℝ ↦ (σ_β u - y) * deriv σ_β u)
      (surrogateHessianCoeff σ_β y (preActivation x θ)) (preActivation x θ) :=
    hasDerivAt_surrogateGradScalar hσ y (preActivation x θ)
  have hscalar : HasFDerivAt
      (fun θ' ↦ (σ_β (preActivation x θ') - y) * deriv σ_β (preActivation x θ'))
      (surrogateHessianCoeff σ_β y (preActivation x θ) • innerSL ℝ (featureVec x)) θ :=
    hg.comp_hasFDerivAt θ hf
  have hvec := hscalar.smul_const (featureVec x)
  convert hvec using 1
  ext u i
  simp [InnerProductSpace.rankOne_apply, mul_smul]

/-- Explicit formula for the Fréchet derivative (Hessian operator) of the surrogate gradient map
$\nabla \mathcal{L}_\beta$ at $\theta$. -/
theorem fderiv_gradient_surrogateLoss {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient (surrogateLoss σ_β x y)) θ =
      surrogateHessianCoeff σ_β y (preActivation x θ) •
        InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x) :=
  (hasFDerivAt_gradient_surrogateLoss hσ x y θ).fderiv

/-- Exact operator norm of the surrogate Hessian $\nabla^2 \mathcal{L}_\beta(\theta)$:
$\|\nabla^2 \mathcal{L}_\beta(\theta)\| = \big|(\sigma_\beta'(s(\theta)))^2 +
(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))\big| \, \|(x, 1)\|^2$. -/
theorem norm_fderiv_gradient_surrogateLoss {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradient (surrogateLoss σ_β x y)) θ‖ =
      |surrogateHessianCoeff σ_β y (preActivation x θ)| * ‖featureVec x‖ ^ 2 := by
  rw [fderiv_gradient_surrogateLoss hσ x y θ, norm_smul, Real.norm_eq_abs,
    norm_rankOne_featureVec]

/-- When the residual-curvature product $(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))$ is
non-negative (so it has the same sign as $(\sigma_\beta'(s(\theta)))^2 \ge 0$), the surrogate
Hessian norm satisfies the direct lower bound
$\|\nabla^2 \mathcal{L}_\beta(\theta)\| \ge
|(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))| \, \|(x, 1)\|^2$. -/
theorem hessian_norm_lower_bound_of_nonneg {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (hnonneg : 0 ≤ (σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ)) :
    |(σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ)| *
        ‖featureVec x‖ ^ 2 ≤
      ‖fderiv ℝ (gradient (surrogateLoss σ_β x y)) θ‖ := by
  rw [norm_fderiv_gradient_surrogateLoss hσ x y θ, surrogateHessianCoeff_def]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : 0 ≤ (deriv σ_β (preActivation x θ)) ^ 2 := sq_nonneg _
  rw [abs_of_nonneg hnonneg, abs_of_nonneg (add_nonneg hsq hnonneg)]
  linarith

/-- Unconditional reverse-triangle lower bound on the surrogate Hessian operator norm under the
uniform derivative bound $|\sigma_\beta'(s(\theta))| \le 1$:
$\|\nabla^2 \mathcal{L}_\beta(\theta)\| \ge
\big(|(\sigma_\beta(s(\theta)) - y)\sigma_\beta''(s(\theta))| - 1\big) \|(x, 1)\|^2$. -/
theorem hessian_norm_lower_bound_of_abs_deriv_le_one {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    (x y : ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (hderiv : |deriv σ_β (preActivation x θ)| ≤ 1) :
    (|(σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ)| - 1) *
        ‖featureVec x‖ ^ 2 ≤
      ‖fderiv ℝ (gradient (surrogateLoss σ_β x y)) θ‖ := by
  rw [norm_fderiv_gradient_surrogateLoss hσ x y θ, surrogateHessianCoeff_def]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq_le : (deriv σ_β (preActivation x θ)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv σ_β (preActivation x θ))]
  have hsq_nonneg : 0 ≤ (deriv σ_β (preActivation x θ)) ^ 2 := sq_nonneg _
  have htri :
      |(σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ)| -
        |(deriv σ_β (preActivation x θ)) ^ 2| ≤
      |(deriv σ_β (preActivation x θ)) ^ 2 +
        (σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ)| := by
    have h := abs_sub_abs_le_abs_sub
      ((σ_β (preActivation x θ) - y) * deriv (deriv σ_β) (preActivation x θ))
      (-(deriv σ_β (preActivation x θ)) ^ 2)
    simpa [sub_neg_eq_add, add_comm] using h
  rw [abs_of_nonneg hsq_nonneg] at htri
  linarith

/-- Classical smooth calculus bound: if a loss function has a globally $L$-Lipschitz gradient and
its gradient map is Fréchet differentiable at $\theta$ with derivative $H$, then $\|H\| \le L$. -/
theorem opNorm_le_of_isGloballyGradLipschitzWith {L : ℝ}
    {loss : EuclideanSpace ℝ (Fin 2) → ℝ}
    {H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {θ : EuclideanSpace ℝ (Fin 2)}
    (hL : IsGloballyGradLipschitzWith L loss)
    (hH : HasFDerivAt (gradient loss) H θ) :
    ‖H‖ ≤ L := by
  have hL' := isGloballyGradLipschitzWith_iff.mp hL
  have hL_nonneg : 0 ≤ L := by
    have h0 := hL' (θ + featureVec 0) θ
    rw [add_sub_cancel_left] at h0
    have h_pos : 0 < ‖featureVec 0‖ := norm_featureVec_pos 0
    have h_nonneg : 0 ≤ L * ‖featureVec 0‖ :=
      (norm_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left h_nonneg h_pos
  refine ContinuousLinearMap.opNorm_le_bound H hL_nonneg fun v ↦ ?_
  have h_ray : HasDerivAt (fun t : ℝ ↦ gradient loss (θ + t • v)) (H v) 0 := by
    have h_aff : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have h_at : HasFDerivAt (gradient loss) H (θ + (0 : ℝ) • v) := by
      simpa using hH
    exact h_at.comp_hasDerivAt 0 h_aff
  have h_tendsto : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient loss (θ + t • v) - gradient loss θ)‖)
      (𝓝[≠] 0) (𝓝 ‖H v‖) := by
    have h_slope := h_ray.tendsto_slope_zero
    simpa [slope_def_module] using h_slope.norm
  have h_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • (gradient loss (θ + t • v) - gradient loss θ)‖ ≤ L * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_le_iff₀ ht_pos]
    have h_lip := hL' (θ + t • v) θ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h_lip
    linarith
  have h_tendsto_pos :
      Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient loss (θ + t • v) - gradient loss θ)‖)
        (𝓝[>] 0) (𝓝 ‖H v‖) :=
    h_tendsto.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  exact le_of_tendsto h_tendsto_pos h_le

/-- If the surrogate loss $\mathcal{L}_\beta$ has a globally $L_\beta$-Lipschitz gradient and
$\sigma_\beta$ is $C^2$, then $\|\nabla^2 \mathcal{L}_\beta(\theta)\| \le L_\beta$ at every
$\theta \in \mathbb{R}^2$. -/
theorem norm_fderiv_gradient_surrogateLoss_le {σ_β : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ_β)
    {x y L_β : ℝ} (hL : IsGloballyGradLipschitzWith L_β (surrogateLoss σ_β x y))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradient (surrogateLoss σ_β x y)) θ‖ ≤ L_β := by
  rw [fderiv_gradient_surrogateLoss hσ x y θ]
  exact opNorm_le_of_isGloballyGradLipschitzWith hL (hasFDerivAt_gradient_surrogateLoss hσ x y θ)

/-! ### Curvature Concentration of $C^2$ Surrogates Near the ReLU Kink -/

/-- Quantitative second-difference mean-value theorem: for any $C^2$ function
$g : \mathbb{R} \to \mathbb{R}$ and any radius $r > 0$, there exists $u \in (-r, r)$ such that
$|g''(u)| \ge \frac{|g(r) - 2 g(0) + g(-r)|}{2 r^2}$. -/
theorem exists_abs_second_deriv_ge_second_diff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ Ioo (-r) r,
      |g r - 2 * g 0 + g (-r)| / (2 * r ^ 2) ≤ |deriv (deriv g) u| := by
  obtain ⟨hd1, hd2⟩ := differentiable_and_deriv_of_contDiff_two hg
  have h_mvt_pos : ∃ t₂ ∈ Ioo 0 r, deriv g t₂ = (g r - g 0) / (r - 0) :=
    exists_hasDerivAt_eq_slope g (deriv g) hr hd1.continuous.continuousOn
      fun t _ ↦ (hd1 t).hasDerivAt
  have h_mvt_neg : ∃ t₁ ∈ Ioo (-r) 0, deriv g t₁ = (g 0 - g (-r)) / (0 - -r) :=
    exists_hasDerivAt_eq_slope g (deriv g) (neg_lt_zero.mpr hr) hd1.continuous.continuousOn
      fun t _ ↦ (hd1 t).hasDerivAt
  rcases h_mvt_pos with ⟨t₂, ht₂, h_eq₂⟩
  rcases h_mvt_neg with ⟨t₁, ht₁, h_eq₁⟩
  have ht₁_lt_t₂ : t₁ < t₂ := ht₁.2.trans ht₂.1
  have h_mvt_second :
      ∃ u ∈ Ioo t₁ t₂, deriv (deriv g) u = (deriv g t₂ - deriv g t₁) / (t₂ - t₁) :=
    exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) ht₁_lt_t₂
      hd2.continuous.continuousOn fun t _ ↦ (hd2 t).hasDerivAt
  rcases h_mvt_second with ⟨u, hu, h_eq_u⟩
  refine ⟨u, ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩, ?_⟩
  have h_diff_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁_lt_t₂
  have h_diff_lt : t₂ - t₁ < 2 * r := by linarith [ht₁.1, ht₂.2]
  have h_num : deriv g t₂ - deriv g t₁ = (g r - 2 * g 0 + g (-r)) / r := by
    rw [h_eq₂, h_eq₁]
    ring
  have h_prod : (g r - 2 * g 0 + g (-r)) / r = (t₂ - t₁) * deriv (deriv g) u := by
    rw [h_eq_u, h_num, mul_div_cancel₀ _ h_diff_pos.ne']
  have h_abs : |g r - 2 * g 0 + g (-r)| / r = (t₂ - t₁) * |deriv (deriv g) u| := by
    have h := congr_arg abs h_prod
    rwa [abs_div, abs_of_pos hr, abs_mul, abs_of_pos h_diff_pos] at h
  have h_bound : |g r - 2 * g 0 + g (-r)| / r ≤ (2 * r) * |deriv (deriv g) u| := by
    rw [h_abs]
    exact mul_le_mul_of_nonneg_right h_diff_lt.le (abs_nonneg _)
  have h2r_pos : 0 < 2 * r := by linarith
  have h2r2_pos : 0 < 2 * r ^ 2 := by positivity
  rw [div_le_iff₀ h2r2_pos]
  rw [div_le_iff₀ hr] at h_bound
  nlinarith

/-- If a family of activations $\sigma_\beta$ converges pointwise to `relu` along `l` and is
eventually $C^2$, then for every radius $r > 0$, eventually along `l` there exists $u \in (-r, r)$
such that $|\sigma_\beta''(u)| \ge \frac{1}{4 r}$. -/
theorem eventually_exists_second_deriv_ge_of_tendsto_relu {ι : Type*} {l : Filter ι}
    {σ_β : ι → ℝ → ℝ} (hC2 : ∀ᶠ β in l, ContDiff ℝ 2 (σ_β β))
    (htendsto : ∀ u : ℝ, Tendsto (fun β ↦ σ_β β u) l (𝓝 (relu u)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ β in l, ∃ u ∈ Ioo (-r) r, 1 / (4 * r) ≤ |deriv (deriv (σ_β β)) u| := by
  have h_diff_tendsto :
      Tendsto (fun β ↦ |σ_β β r - 2 * σ_β β 0 + σ_β β (-r)|) l (𝓝 r) := by
    have h1 := ((htendsto r).sub ((htendsto 0).const_mul 2)).add (htendsto (-r))
    have h2 : relu r - 2 * relu 0 + relu (-r) = r := by
      rw [relu_of_pos hr, show relu 0 = 0 from Real.relu_zero,
        relu_of_neg (neg_lt_zero.mpr hr)]
      ring
    rw [h2] at h1
    simpa [abs_of_pos hr] using h1.abs
  have h_ev_diff : ∀ᶠ β in l, r / 2 ≤ |σ_β β r - 2 * σ_β β 0 + σ_β β (-r)| := by
    have h_open : {v : ℝ | r / 2 < v} ∈ 𝓝 r :=
      isOpen_Ioi.mem_nhds (half_lt_self hr)
    filter_upwards [h_diff_tendsto h_open] with β hβ
    exact le_of_lt hβ
  filter_upwards [hC2, h_ev_diff] with β hβ_C2 hβ_diff
  rcases exists_abs_second_deriv_ge_second_diff hβ_C2 hr with ⟨u, hu_mem, hu_le⟩
  refine ⟨u, hu_mem, ?_⟩
  have h2r2_pos : 0 < 2 * r ^ 2 := by positivity
  have h_div : (r / 2) / (2 * r ^ 2) ≤ |σ_β β r - 2 * σ_β β 0 + σ_β β (-r)| / (2 * r ^ 2) :=
    div_le_div_of_nonneg_right hβ_diff h2r2_pos.le
  have h_eq : (r / 2) / (2 * r ^ 2) = 1 / (4 * r) := by
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hr_ne]
    ring
  rw [← h_eq]
  exact h_div.trans hu_le

/-- For any sequence $\{\sigma_n\}_{n \in \mathbb{N}}$ of $C^2$ activations converging pointwise to
`relu`, there exists a sequence of points $u_n \to 0$ such that
$|\sigma_n''(u_n)| \to +\infty$ as $n \to \infty$. -/
theorem exists_tendsto_zero_and_second_deriv_atTop {σ_β : ℕ → ℝ → ℝ}
    (hC2 : ∀ n, ContDiff ℝ 2 (σ_β n))
    (htendsto : ∀ u : ℝ, Tendsto (fun n ↦ σ_β n u) atTop (𝓝 (relu u))) :
    ∃ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |deriv (deriv (σ_β n)) (u n)|) atTop atTop := by
  classical
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp [r]
    positivity
  let P : ℕ → ℕ → Prop := fun n k ↦
    ∃ u ∈ Ioo (-r k) (r k), ((k : ℝ) + 1) / 4 ≤ |deriv (deriv (σ_β n)) u|
  have hP_ev : ∀ k : ℕ, ∀ᶠ n in atTop, P n k := by
    intro k
    filter_upwards [eventually_exists_second_deriv_ge_of_tendsto_relu
      (Eventually.of_forall hC2) htendsto (hr_pos k)] with n hn
    rcases hn with ⟨u, hu_mem, hu_le⟩
    refine ⟨u, hu_mem, ?_⟩
    have h_eq : 1 / (4 * r k) = ((k : ℝ) + 1) / 4 := by
      dsimp [r]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne]
    rwa [h_eq] at hu_le
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun k ↦ P n k)
  let u : ℕ → ℝ := fun n ↦
    if hS : (S n).Nonempty then
      Classical.choose ((Finset.mem_filter.mp ((S n).max'_mem hS)).2)
    else 0
  have hu_spec : ∀ n (hS : (S n).Nonempty),
      |u n| < r ((S n).max' hS) ∧
        (((S n).max' hS : ℝ) + 1) / 4 ≤ |deriv (deriv (σ_β n)) (u n)| := by
    intro n hS
    have hP : P n ((S n).max' hS) := (Finset.mem_filter.mp ((S n).max'_mem hS)).2
    have h_choose := Classical.choose_spec hP
    have hu_eq : u n = Classical.choose ((Finset.mem_filter.mp ((S n).max'_mem hS)).2) := by
      dsimp only [u]
      split_ifs
      rfl
    rw [hu_eq]
    exact ⟨abs_lt.mpr h_choose.1, h_choose.2⟩
  have hK_mem : ∀ K : ℕ, ∀ᶠ n in atTop, K ∈ S n := by
    intro K
    filter_upwards [eventually_ge_atTop K, hP_ev K] with n hn_ge hn_P
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_ge), hn_P⟩
  refine ⟨u, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hK_bound : r K < ε := by
      dsimp [r]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      linarith
    filter_upwards [hK_mem K] with n hnK
    have hS : (S n).Nonempty := ⟨K, hnK⟩
    have hK_le : K ≤ (S n).max' hS := Finset.le_max' (S n) K hnK
    have hr_le : r ((S n).max' hS) ≤ r K := by
      dsimp [r]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hK_le 1
    rw [Real.dist_eq, sub_zero]
    exact ((hu_spec n hS).1.trans_le hr_le).trans hK_bound
  · rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * max B 0)
    filter_upwards [hK_mem K] with n hnK
    have hS : (S n).Nonempty := ⟨K, hnK⟩
    have hK_le : (K : ℝ) ≤ ((S n).max' hS : ℝ) := by
      exact_mod_cast Finset.le_max' (S n) K hnK
    have h_lower := (hu_spec n hS).2
    have hB_le : B ≤ max B 0 := le_max_left B 0
    linarith

/-- Helper: if a differentiable function $g : \mathbb{R} \to \mathbb{R}$ satisfies $|g'(t)| \le 1$
for all $t \in \mathbb{R}$, then $|g(u) - g(0)| \le |u|$ for all $u \in \mathbb{R}$. -/
private theorem abs_sub_zero_le_abs_of_abs_deriv_le_one {g : ℝ → ℝ}
    (hd : Differentiable ℝ g) (hbound : ∀ t : ℝ, |deriv g t| ≤ 1) (u : ℝ) :
    |g u - g 0| ≤ |u| := by
  have hlip : LipschitzWith 1 g :=
    lipschitzWith_of_nnNorm_deriv_le hd fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact hbound t
  simpa [Real.dist_eq] using hlip.dist_le_mul u 0

/-- Under the uniform derivative bound $|\sigma_n'(t)| \le 1$, any sequence $u_n \to 0$ satisfies
$\sigma_n(u_n) \to \sigma(0) = 0$ when $\sigma_n \to \mathrm{relu}$ pointwise. -/
theorem tendsto_surrogate_at_seq_zero {σ_β : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hC2 : ∀ n, ContDiff ℝ 2 (σ_β n))
    (htendsto : ∀ t : ℝ, Tendsto (fun n ↦ σ_β n t) atTop (𝓝 (relu t)))
    (hderiv : ∀ n t, |deriv (σ_β n) t| ≤ 1)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ σ_β n (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : Tendsto (fun n ↦ σ_β n 0) atTop (𝓝 0) := by
    have h0' : Tendsto (fun n ↦ σ_β n 0) atTop (𝓝 (Real.relu 0)) := htendsto 0
    rwa [Real.relu_zero] at h0'
  rw [Metric.tendsto_nhds] at h0 hu
  filter_upwards [h0 (ε / 2) (half_pos hε), hu (ε / 2) (half_pos hε)] with n hn0 hnu
  rw [Real.dist_eq, sub_zero] at hn0 hnu ⊢
  obtain ⟨hd1, _⟩ := differentiable_and_deriv_of_contDiff_two (hC2 n)
  have h_lip : |σ_β n (u n) - σ_β n 0| ≤ |u n| :=
    abs_sub_zero_le_abs_of_abs_deriv_le_one hd1 (hderiv n) (u n)
  have h_tri : |σ_β n (u n)| ≤ |σ_β n (u n) - σ_β n 0| + |σ_β n 0| := by
    simpa using abs_add_le (σ_β n (u n) - σ_β n 0) (σ_β n 0)
  linarith

/-- Along the parameter sequence $\theta_n = (u_n / x, 0)$ with $s(\theta_n) = u_n$, where
$u_n \to 0$ and $|\sigma_n''(u_n)| \to +\infty$, the surrogate Hessian operator norm
$\|\nabla^2 \mathcal{L}_n(\theta_n)\|$ diverges to $+\infty$ whenever $x \neq 0$ and $y \neq 0$. -/
theorem tendsto_hessian_norm_atTop_seq {σ_β : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hC2 : ∀ n, ContDiff ℝ 2 (σ_β n))
    (htendsto : ∀ t : ℝ, Tendsto (fun n ↦ σ_β n t) atTop (𝓝 (relu t)))
    (hderiv : ∀ n t, |deriv (σ_β n) t| ≤ 1)
    (hu_zero : Tendsto u atTop (𝓝 0))
    (hu_curv : Tendsto (fun n ↦ |deriv (deriv (σ_β n)) (u n)|) atTop atTop)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Tendsto (fun n ↦
      ‖fderiv ℝ (gradient (surrogateLoss (σ_β n) x y)) (param2D (u n / x) 0)‖)
      atTop atTop := by
  have h_res_tendsto : Tendsto (fun n ↦ |σ_β n (u n) - y|) atTop (𝓝 |y|) := by
    have h1 := (tendsto_surrogate_at_seq_zero hC2 htendsto hderiv hu_zero).sub
      (tendsto_const_nhds (x := y))
    simpa using h1.abs
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have h_ev_res : ∀ᶠ n in atTop, |y| / 2 ≤ |σ_β n (u n) - y| := by
    have h_open : {v : ℝ | |y| / 2 < v} ∈ 𝓝 |y| :=
      isOpen_Ioi.mem_nhds (half_lt_self hy_pos)
    filter_upwards [h_res_tendsto h_open] with n hn
    exact le_of_lt hn
  have h_lower_div :
      Tendsto (fun n ↦ ((|y| / 2) * |deriv (deriv (σ_β n)) (u n)| - 1) * ‖featureVec x‖ ^ 2)
        atTop atTop := by
    have h1 : Tendsto (fun n ↦ (|y| / 2) * |deriv (deriv (σ_β n)) (u n)|) atTop atTop :=
      hu_curv.const_mul_atTop (half_pos hy_pos)
    have h2 : Tendsto (fun n ↦ (|y| / 2) * |deriv (deriv (σ_β n)) (u n)| - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) h1
    exact h2.atTop_mul_const (norm_featureVec_sq_pos x)
  refine tendsto_atTop_mono' atTop ?_ h_lower_div
  filter_upwards [h_ev_res] with n hn_res
  have hs : preActivation x (param2D (u n / x) 0) = u n := by
    rw [preActivation_param2D, div_mul_cancel₀ (u n) hx, add_zero]
  have h_hess := hessian_norm_lower_bound_of_abs_deriv_le_one (hC2 n) x y
    (param2D (u n / x) 0) (by rw [hs]; exact hderiv n (u n))
  rw [hs, abs_mul] at h_hess
  have h_mul :
      (|y| / 2) * |deriv (deriv (σ_β n)) (u n)| ≤
        |σ_β n (u n) - y| * |deriv (deriv (σ_β n)) (u n)| :=
    mul_le_mul_of_nonneg_right hn_res (abs_nonneg _)
  have h_sub :
      ((|y| / 2) * |deriv (deriv (σ_β n)) (u n)| - 1) * ‖featureVec x‖ ^ 2 ≤
        (|σ_β n (u n) - y| * |deriv (deriv (σ_β n)) (u n)| - 1) * ‖featureVec x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right h_mul 1) (sq_nonneg _)
  exact h_sub.trans h_hess

/-! ### Proposition 1: Divergence of Surrogate Gradient Lipschitz Constants -/

/-- **Surrogate smoothness constants must diverge (sequential form)**: let $\{\sigma_n\}_{n \in
\mathbb{N}}$ be $C^2$ activations converging pointwise to `relu` with $\sup_u |\sigma_n'(u)| \le 1$,
and fix $x \neq 0$ and $y \neq 0$. If $\nabla \mathcal{L}_n$ is globally Lipschitz with constant
$L_n$, then $L_n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_surrogate_lipschitz_atTop_nat {σ_β : ℕ → ℝ → ℝ} {L_β : ℕ → ℝ}
    (hC2 : ∀ n, ContDiff ℝ 2 (σ_β n))
    (htendsto : ∀ u : ℝ, Tendsto (fun n ↦ σ_β n u) atTop (𝓝 (relu u)))
    (hderiv : ∀ n u, |deriv (σ_β n) u| ≤ 1)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hLip : ∀ n, IsGloballyGradLipschitzWith (L_β n) (surrogateLoss (σ_β n) x y)) :
    Tendsto L_β atTop atTop := by
  rcases exists_tendsto_zero_and_second_deriv_atTop hC2 htendsto with ⟨u, hu_zero, hu_curv⟩
  have h_hess_div :=
    tendsto_hessian_norm_atTop_seq hC2 htendsto hderiv hu_zero hu_curv hx hy
  refine tendsto_atTop_mono (fun n ↦ ?_) h_hess_div
  exact norm_fderiv_gradient_surrogateLoss_le (hC2 n) (hLip n) (param2D (u n / x) 0)

/-- **Surrogate smoothness constants must diverge (real-parameter family form)**: let
$\{\sigma_\beta\}_{\beta \ge 1}$ be $C^2$ activations converging pointwise to `relu` as
$\beta \to \infty$ with $\sup_u |\sigma_\beta'(u)| \le 1$ for all $\beta \ge 1$, and fix
$x \neq 0$ and $y \neq 0$. If $\nabla \mathcal{L}_\beta$ is globally Lipschitz with constant
$L_\beta$ for each $\beta \ge 1$, then $L_\beta \to +\infty$ as $\beta \to \infty$. -/
theorem tendsto_surrogate_lipschitz_atTop_real {σ_β : ℝ → ℝ → ℝ} {L_β : ℝ → ℝ}
    (hC2 : ∀ β ≥ (1 : ℝ), ContDiff ℝ 2 (σ_β β))
    (htendsto : ∀ u : ℝ, Tendsto (fun β ↦ σ_β β u) atTop (𝓝 (relu u)))
    (hderiv : ∀ β ≥ (1 : ℝ), ∀ u : ℝ, |deriv (σ_β β) u| ≤ 1)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hLip : ∀ β ≥ (1 : ℝ), IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (σ_β β) x y)) :
    Tendsto L_β atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hfv_pos : 0 < ‖featureVec x‖ ^ 2 := norm_featureVec_sq_pos x
  let M : ℝ := max B 0 / ‖featureVec x‖ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := min (|y| / 4) (|y| / (8 * M))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_y4 : r ≤ |y| / 4 := min_le_left _ _
  have hr_le_M : r ≤ |y| / (8 * M) := min_le_right _ _
  have hC2_ev : ∀ᶠ β in atTop, ContDiff ℝ 2 (σ_β β) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ using hC2 β hβ
  have h0_ev : ∀ᶠ β in atTop, |σ_β β 0| ≤ |y| / 4 := by
    have h0_tendsto : Tendsto (fun β ↦ |σ_β β 0|) atTop (𝓝 0) := by
      have h0' : Tendsto (fun β ↦ |σ_β β 0|) atTop (𝓝 |Real.relu 0|) := (htendsto 0).abs
      rwa [Real.relu_zero, abs_zero] at h0'
    have h_open : {v : ℝ | v < |y| / 4} ∈ 𝓝 (0 : ℝ) :=
      isOpen_Iio.mem_nhds (show (0 : ℝ) < |y| / 4 by linarith)
    filter_upwards [h0_tendsto h_open] with β hβ using le_of_lt hβ
  have hcurv_ev :=
    eventually_exists_second_deriv_ge_of_tendsto_relu hC2_ev htendsto hr_pos
  filter_upwards [eventually_ge_atTop (1 : ℝ), h0_ev, hcurv_ev] with β hβ1 hβ0 hβcurv
  rcases hβcurv with ⟨u, hu_mem, hu_curv⟩
  obtain ⟨hd1, _⟩ := differentiable_and_deriv_of_contDiff_two (hC2 β hβ1)
  have hu_abs : |u| < r := abs_lt.mpr hu_mem
  have h_lip_u : |σ_β β u - σ_β β 0| ≤ |u| :=
    abs_sub_zero_le_abs_of_abs_deriv_le_one hd1 (hderiv β hβ1) u
  have h_u_bound : |σ_β β u| ≤ |y| / 2 := by
    have h_tri : |σ_β β u| ≤ |σ_β β u - σ_β β 0| + |σ_β β 0| := by
      simpa using abs_add_le (σ_β β u - σ_β β 0) (σ_β β 0)
    linarith
  have h_res_lower : |y| / 2 ≤ |σ_β β u - y| := by
    have h_tri : |y| ≤ |σ_β β u - y| + |σ_β β u| := by
      have h := abs_add_le (y - σ_β β u) (σ_β β u)
      simpa [abs_sub_comm] using h
    linarith
  let θ_β : EuclideanSpace ℝ (Fin 2) := param2D (u / x) 0
  have hs : preActivation x θ_β = u := by
    dsimp [θ_β]
    rw [preActivation_param2D, div_mul_cancel₀ u hx, add_zero]
  have h_hess_le_L :
      ‖fderiv ℝ (gradient (surrogateLoss (σ_β β) x y)) θ_β‖ ≤ L_β β :=
    norm_fderiv_gradient_surrogateLoss_le (hC2 β hβ1) (hLip β hβ1) θ_β
  have h_hess_lower :=
    hessian_norm_lower_bound_of_abs_deriv_le_one (hC2 β hβ1) x y θ_β
      (by rw [hs]; exact hderiv β hβ1 u)
  rw [hs, abs_mul] at h_hess_lower
  have h_prod_ge : M ≤ |σ_β β u - y| * |deriv (deriv (σ_β β)) u| := by
    have h1 : (|y| / 2) * (1 / (4 * r)) ≤ |σ_β β u - y| * |deriv (deriv (σ_β β)) u| :=
      mul_le_mul h_res_lower hu_curv (by positivity) (abs_nonneg _)
    have h2 : M ≤ (|y| / 2) * (1 / (4 * r)) := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have h3 : 4 * r ≤ |y| / (2 * M) := by
        calc
          4 * r ≤ 4 * (|y| / (8 * M)) := by linarith
          _ = |y| / (2 * M) := by field_simp [hM_ne]; ring
      have h4 : M * (4 * r) ≤ |y| / 2 := by
        calc
          M * (4 * r) ≤ M * (|y| / (2 * M)) :=
            mul_le_mul_of_nonneg_left h3 hM_pos.le
          _ = |y| / 2 := by field_simp [hM_ne]
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      exact h4
    exact h2.trans h1
  have h_B_le : B ≤ (M - 1) * ‖featureVec x‖ ^ 2 := by
    dsimp [M]
    rw [add_sub_cancel_right, div_mul_cancel₀ _ hfv_pos.ne']
    exact le_max_left B 0
  have h_M_sub :
      (M - 1) * ‖featureVec x‖ ^ 2 ≤
        (|σ_β β u - y| * |deriv (deriv (σ_β β)) u| - 1) * ‖featureVec x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right h_prod_ge 1) (sq_nonneg _)
  exact h_B_le.trans (h_M_sub.trans (h_hess_lower.trans h_hess_le_L))

/-- Generalized filter-level divergence of surrogate gradient Lipschitz constants: for any filter
`l`, any family of $C^2$ activations $\sigma_\beta \to \mathrm{relu}$ pointwise along `l`, any
input $x \in \mathbb{R}$, and any nonzero target $y \neq 0$, if $\nabla \mathcal{L}_\beta$ is
eventually globally $L_\beta$-Lipschitz, then $L_\beta \to +\infty$ along `l` (without requiring
$x \neq 0$ or a uniform bound on $|\sigma_\beta'|$). -/
theorem tendsto_surrogate_lipschitz_atTop_of_tendsto {ι : Type*} {l : Filter ι}
    {σ_β : ι → ℝ → ℝ} {L_β : ι → ℝ}
    (hC2 : ∀ᶠ β in l, ContDiff ℝ 2 (σ_β β))
    (htendsto : ∀ u : ℝ, Tendsto (fun β ↦ σ_β β u) l (𝓝 (relu u)))
    (x : ℝ) {y : ℝ} (hy : y ≠ 0)
    (hLip : ∀ᶠ β in l, IsGloballyGradLipschitzWith (L_β β) (surrogateLoss (σ_β β) x y)) :
    Tendsto L_β l atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hfv_pos : 0 < ‖featureVec x‖ ^ 2 := norm_featureVec_sq_pos x
  let M : ℝ := max B 1 / ‖featureVec x‖ ^ 2
  have hM_pos : 0 < M := by positivity
  let r : ℝ := min |y| (|y| / (8 * M))
  have hr_pos : 0 < r := lt_min hy_pos (by positivity)
  have hr_le_y : r ≤ |y| := min_le_left _ _
  have hr_le_M : r ≤ |y| / (8 * M) := min_le_right _ _
  let h : ι → ℝ → ℝ := fun β u ↦ (1 / 2 : ℝ) * (σ_β β u - y) ^ 2
  have hh_tendsto : ∀ u : ℝ, Tendsto (fun β ↦ h β u) l (𝓝 ((1 / 2 : ℝ) * (relu u - y) ^ 2)) :=
    fun u ↦ (((htendsto u).sub tendsto_const_nhds).pow 2).const_mul (1 / 2 : ℝ)
  have h_second_diff_lim :
      Tendsto (fun β ↦ |h β r - 2 * h β 0 + h β (-r)|) l
        (𝓝 |(1 / 2 : ℝ) * r ^ 2 - y * r|) := by
    have h1 := (((hh_tendsto r).sub ((hh_tendsto 0).const_mul 2)).add (hh_tendsto (-r))).abs
    have h_val :
        (1 / 2 : ℝ) * (relu r - y) ^ 2 - 2 * ((1 / 2 : ℝ) * (relu 0 - y) ^ 2) +
          (1 / 2 : ℝ) * (relu (-r) - y) ^ 2 = (1 / 2 : ℝ) * r ^ 2 - y * r := by
      rw [relu_of_pos hr_pos, show relu 0 = 0 from Real.relu_zero,
        relu_of_neg (neg_lt_zero.mpr hr_pos)]
      ring
    rwa [h_val] at h1
  have h_lim_lower : |y| * r / 2 ≤ |(1 / 2 : ℝ) * r ^ 2 - y * r| := by
    have h_tri : |y * r| ≤ |(1 / 2 : ℝ) * r ^ 2 - y * r| + |(1 / 2 : ℝ) * r ^ 2| := by
      have h0 := abs_add_le (y * r - (1 / 2 : ℝ) * r ^ 2) ((1 / 2 : ℝ) * r ^ 2)
      simpa [abs_sub_comm] using h0
    rw [abs_mul, abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * r ^ 2)] at h_tri
    nlinarith
  have h_ev_diff : ∀ᶠ β in l, |y| * r / 4 ≤ |h β r - 2 * h β 0 + h β (-r)| := by
    have h_yr_pos : 0 < |y| * r := mul_pos hy_pos hr_pos
    have h_open : {v : ℝ | |y| * r / 4 < v} ∈ 𝓝 |(1 / 2 : ℝ) * r ^ 2 - y * r| :=
      isOpen_Ioi.mem_nhds (show |y| * r / 4 < |(1 / 2 : ℝ) * r ^ 2 - y * r| by linarith)
    filter_upwards [h_second_diff_lim h_open] with β hβ using le_of_lt hβ
  filter_upwards [hC2, hLip, h_ev_diff] with β hβ_C2 hβ_Lip hβ_diff
  have hh_C2 : ContDiff ℝ 2 (h β) :=
    contDiff_const.mul ((hβ_C2.sub contDiff_const).pow 2)
  have hh_deriv2 : ∀ u : ℝ, deriv (deriv (h β)) u = surrogateHessianCoeff (σ_β β) y u := by
    intro u
    obtain ⟨hd1, _⟩ := differentiable_and_deriv_of_contDiff_two hβ_C2
    have hd_first : deriv (h β) = fun s ↦ (σ_β β s - y) * deriv (σ_β β) s := by
      ext s
      exact (hasDerivAt_surrogate_quad y (hd1 s)).deriv
    rw [hd_first]
    exact (hasDerivAt_surrogateGradScalar hβ_C2 y u).deriv
  rcases exists_abs_second_deriv_ge_second_diff hh_C2 hr_pos with ⟨u, _, hu_le⟩
  rw [hh_deriv2 u] at hu_le
  have h_coeff_ge : M ≤ |surrogateHessianCoeff (σ_β β) y u| := by
    have h2r2_pos : 0 < 2 * r ^ 2 := by positivity
    have h1 : (|y| * r / 4) / (2 * r ^ 2) ≤ |h β r - 2 * h β 0 + h β (-r)| / (2 * r ^ 2) :=
      div_le_div_of_nonneg_right hβ_diff h2r2_pos.le
    have h2 : M ≤ (|y| * r / 4) / (2 * r ^ 2) := by
      have h_eq : (|y| * r / 4) / (2 * r ^ 2) = |y| / (8 * r) := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hr_ne]
        ring
      rw [h_eq, le_div_iff₀ (by linarith)]
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have h3 : 8 * r ≤ |y| / M := by
        calc
          8 * r ≤ 8 * (|y| / (8 * M)) := by linarith
          _ = |y| / M := by field_simp [hM_ne]
      calc
        M * (8 * r) ≤ M * (|y| / M) := mul_le_mul_of_nonneg_left h3 hM_pos.le
        _ = |y| := mul_div_cancel₀ |y| hM_ne
    exact (h2.trans h1).trans hu_le
  let θ_β : EuclideanSpace ℝ (Fin 2) := param2D 0 u
  have hs : preActivation x θ_β = u := by
    simp [θ_β]
  have h_hess_le_L :=
    norm_fderiv_gradient_surrogateLoss_le hβ_C2 hβ_Lip θ_β
  rw [norm_fderiv_gradient_surrogateLoss hβ_C2 x y θ_β, hs] at h_hess_le_L
  have h_B_le : B ≤ M * ‖featureVec x‖ ^ 2 := by
    dsimp [M]
    rw [div_mul_cancel₀ _ hfv_pos.ne']
    exact le_max_left B 1
  have h_M_le : M * ‖featureVec x‖ ^ 2 ≤
      |surrogateHessianCoeff (σ_β β) y u| * ‖featureVec x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h_coeff_ge (sq_nonneg _)
  exact h_B_le.trans (h_M_le.trans h_hess_le_L)

end Papers.arxiv_2512_22055
