module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Esmzad, Farnaz Adib Yaghmaie,
   Hamidreza Modares, "Natural Gradient Descent for Control", arXiv:2503.06070 (v1),
   https://arxiv.org/abs/2503.06070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Stochastic LTI State-Space Models, Natural Gradient Descent, and Gaussian Fisher Information

This module formalizes Sections 1, 2, 3, and 4.1 of *Natural Gradient Descent for Control*
(`arXiv:2503.06070v1`):

1. **Stochastic LTI discrete-time dynamics and Gaussian state propagation** (Section 2,
   Eqs. (3)–(6)): state evolution $x_{k+1} = A x_k + B u_k + w_k$ under linear state-feedback
   control $u_k = K x_k$, closed-loop mean recursion $\mu_{k+1} = (A + B K) \mu_k$, closed-loop
   covariance recursion $\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$, preservation of
   symmetry and positive (semi)definiteness, stationary covariance fixed points, and the exact
   pushforward law of `ProbabilityTheory.multivariateGaussian` under independent additive
   Gaussian noise.
2. **Standard, preconditioned, and state-space natural gradient descent** (Sections 1, 2.2, 2.3,
   and 3, Eqs. (1)–(2) and (7)–(12)): Euclidean gradient descent, preconditioned gradient descent
   with positive-definite matrix $\Gamma$, parameter-space natural gradient descent preconditioned
   by the inverse Fisher Information Matrix $G(\theta)^{-1}$, state-space natural gradient descent
   on the expected Lyapunov cost $\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[V(x_k)]$, and
   explicit evaluation of the expected quadratic cost
   $\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[x_k^\top P x_k] =
   \mu_k^\top P \mu_k + \mathrm{tr}(P \Sigma_k)$ and its gradient $2 P \mu_k$.
3. **Fisher Information Matrix of the Gaussian state distribution** (Section 4.1, Eqs. (9) and
   (13)–(16)): explicit log-likelihood of `TauCeti.Probability.multivariateGaussianPDFReal`,
   exact score vector $\nabla_{\mu_k} \log p(x_k) = \Sigma_k^{-1}(x_k - \mu_k)$, and derivation of
   the Fisher Information Matrix
   $G(\mu_k) = \Sigma_k^{-1} \mathbb{E}[(x_k - \mu_k)(x_k - \mu_k)^\top] \Sigma_k^{-1} =
   \Sigma_k^{-1} \Sigma_k \Sigma_k^{-1} = \Sigma_k^{-1}$.

## Main declarations

- `Papers.arxiv_2503_06070.ltiStep`, `Papers.arxiv_2503_06070.linearControlPolicy`,
  `Papers.arxiv_2503_06070.closedLoopMatrix`, `Papers.arxiv_2503_06070.closedLoopStep`,
  `Papers.arxiv_2503_06070.stochasticControlTrajectory`.
- `Papers.arxiv_2503_06070.closedLoopMeanStep`,
  `Papers.arxiv_2503_06070.closedLoopMeanTrajectory`,
  `Papers.arxiv_2503_06070.closedLoopCovStep`,
  `Papers.arxiv_2503_06070.closedLoopCovTrajectory`,
  `Papers.arxiv_2503_06070.IsStationaryClosedLoopCov`,
  `Papers.arxiv_2503_06070.map_closedLoopStep_multivariateGaussian`.
- `Papers.arxiv_2503_06070.gdStep`, `Papers.arxiv_2503_06070.preconditionedGdStep`,
  `Papers.arxiv_2503_06070.naturalGdStep`, `Papers.arxiv_2503_06070.expectedCost`,
  `Papers.arxiv_2503_06070.stateSpaceNaturalGdStep`,
  `Papers.arxiv_2503_06070.quadraticLyapunovCost`,
  `Papers.arxiv_2503_06070.expectedCost_quadraticLyapunovCost`,
  `Papers.arxiv_2503_06070.gradient_expectedCost_quadraticLyapunovCost`,
  `Papers.arxiv_2503_06070.stateSpaceNaturalGdStep_quadraticLyapunovCost`,
  `Papers.arxiv_2503_06070.stateSpaceNaturalGdStep_quadraticLyapunovCost_with_fisherInfoMatrix`.
- `Papers.arxiv_2503_06070.fisherInfoMatrix`,
  `Papers.arxiv_2503_06070.log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2503_06070.hasGradientAt_log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2503_06070.gradient_log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2503_06070.fisherInfoMatrix_multivariateGaussian`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2503.06070v1`):
  - Section 1, Eqs. (1)–(2) (lines 79–85): `quadraticLyapunovCost`, `preconditionedGdStep`,
    `preconditionedGdStep_quadraticLyapunovCost`, `closedLoop_eq_preconditionedGdStep`.
  - Section 2, Eq. (3), Eq. (4), Eqs. (5)–(6) (lines 107–125): `ltiStep`, `linearControlPolicy`,
    `closedLoopMatrix`, `closedLoopStep`, `stochasticControlTrajectory`, `closedLoopMeanStep`,
    `closedLoopMeanTrajectory`, `closedLoopCovStep`, `closedLoopCovTrajectory`,
    `map_closedLoopStep_multivariateGaussian`.
  - Section 2.2, Eq. (7) and Section 2.3, Eqs. (8)–(9) (`\label{eq:FIM}`, lines 140–156):
    `gdStep`, `naturalGdStep`, `fisherInfoMatrix`.
  - Section 3, Eqs. (10)–(12) (`\label{eq:ngd_ss}`, lines 178–196):
    `expectedCost`, `stateSpaceNaturalGdStep`, `expectedCost_quadraticLyapunovCost`,
    `gradient_expectedCost_quadraticLyapunovCost`,
    `stateSpaceNaturalGdStep_quadraticLyapunovCost`,
    `stateSpaceNaturalGdStep_quadraticLyapunovCost_with_fisherInfoMatrix`.
  - Section 4.1, Eqs. (13)–(16) (`\label{eq:nabla_log_px}`, lines 199–225):
    `log_multivariateGaussianPDFReal`,
    `hasGradientAt_log_multivariateGaussianPDFReal`, `gradient_log_multivariateGaussianPDFReal`,
    `gaussianScore_vecMulVec`,
    `fisherInfoMatrix_multivariateGaussian_eq_inv_mul_covMatrix_mul_inv`,
    `fisherInfoMatrix_multivariateGaussian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06070

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace Matrix
open scoped Gradient RealInnerProductSpace MatrixOrder ENNReal

/-! ### Section 2: Stochastic LTI System Model, Linear Control Policy, and Gaussian Propagation -/

section SystemModel

variable {n m : Type*}

/-- Linear state-feedback control policy $u_k = K x_k$. -/
def linearControlPolicy [Fintype n] (K : Matrix m n ℝ) (x : n → ℝ) : m → ℝ :=
  K *ᵥ x

/-- Definitional unfolding of `linearControlPolicy`. -/
theorem linearControlPolicy_def [Fintype n] (K : Matrix m n ℝ) (x : n → ℝ) :
    linearControlPolicy K x = K *ᵥ x := by rfl

/-- Closed-loop state transition matrix $A_{\mathrm{cl}} = A + B K$. -/
def closedLoopMatrix [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    Matrix n n ℝ :=
  A + B * K

/-- Definitional unfolding of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) :
    closedLoopMatrix A B K = A + B * K := by rfl

variable [Fintype n] [Fintype m]

/-- One-step state transition of the linear time-invariant stochastic discrete-time system
$x_{k+1} = A x_k + B u_k + w_k$. -/
def ltiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) (w : n → ℝ) :
    n → ℝ :=
  A *ᵥ x + B *ᵥ u + w

/-- Definitional unfolding of `ltiStep`. -/
theorem ltiStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ)
    (w : n → ℝ) :
    ltiStep A B x u w = A *ᵥ x + B *ᵥ u + w := by rfl

/-- One-step closed-loop stochastic state transition $x_{k+1} = (A + B K) x_k + w_k$ under the
linear feedback control policy $u_k = K x_k$. -/
def closedLoopStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (x w : n → ℝ) :
    n → ℝ :=
  (A + B * K) *ᵥ x + w

/-- Definitional unfolding of `closedLoopStep`. -/
theorem closedLoopStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x w : n → ℝ) :
    closedLoopStep A B K x w = (A + B * K) *ᵥ x + w := by rfl

/-- Substituting the linear control policy $u_k = K x_k$ into $x_{k+1} = A x_k + B u_k + w_k$
yields the closed-loop state update $x_{k+1} = (A + B K) x_k + w_k$. -/
@[simp, grind =]
theorem ltiStep_linearControlPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x w : n → ℝ) :
    ltiStep A B x (linearControlPolicy K x) w = closedLoopStep A B K x w := by
  simp [ltiStep, linearControlPolicy, closedLoopStep, add_mulVec, mulVec_mulVec]

/-- Multi-step stochastic LTI trajectory $x_k$ generated recursively by $x_0$ and
$x_{k+1} = A x_k + B u_k + w_k$. -/
def stochasticControlTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => ltiStep A B (stochasticControlTrajectory A B x₀ u w k) (u k) (w k)

/-- At step `0`, `stochasticControlTrajectory` equals the initial state `x₀`. -/
@[simp, grind =]
lemma stochasticControlTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    stochasticControlTrajectory A B x₀ u w 0 = x₀ := by rfl

/-- One-step recursion for `stochasticControlTrajectory`. -/
@[simp, grind =]
lemma stochasticControlTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    stochasticControlTrajectory A B x₀ u w (k + 1) =
      ltiStep A B (stochasticControlTrajectory A B x₀ u w k) (u k) (w k) := by rfl

/-- When the disturbance sequence `w` is identically zero, `stochasticControlTrajectory` reduces to
the canonical deterministic trajectory `Matrix.controlTrajectory`. -/
@[simp]
theorem stochasticControlTrajectory_zero_noise (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    stochasticControlTrajectory A B x₀ u 0 = Matrix.controlTrajectory A B x₀ u := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [ltiStep, ih]

/-- One-step closed-loop mean update $\mu_{k+1} = (A + B K) \mu_k$ (Section 2, Eq. (5)). -/
def closedLoopMeanStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ : n → ℝ) : n → ℝ :=
  (A + B * K) *ᵥ μ

/-- Definitional unfolding of `closedLoopMeanStep`. -/
theorem closedLoopMeanStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ : n → ℝ) :
    closedLoopMeanStep A B K μ = (A + B * K) *ᵥ μ := by rfl

/-- Multi-step closed-loop mean trajectory $\mu_k$ governed by $\mu_{k+1} = (A + B K) \mu_k$. -/
def closedLoopMeanTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => μ₀
  | k + 1 => closedLoopMeanStep A B K (closedLoopMeanTrajectory A B K μ₀ k)

/-- At step `0`, `closedLoopMeanTrajectory` equals `μ₀`. -/
@[simp, grind =]
lemma closedLoopMeanTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ₀ : n → ℝ) :
    closedLoopMeanTrajectory A B K μ₀ 0 = μ₀ := by rfl

/-- One-step recursion for `closedLoopMeanTrajectory`. -/
@[simp, grind =]
lemma closedLoopMeanTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ₀ : n → ℝ) (k : ℕ) :
    closedLoopMeanTrajectory A B K μ₀ (k + 1) =
      closedLoopMeanStep A B K (closedLoopMeanTrajectory A B K μ₀ k) := by rfl

/-- Explicit matrix-power formula $\mu_k = (A + B K)^k \mu_0$ for the closed-loop mean trajectory
at step $k$. -/
theorem closedLoopMeanTrajectory_eq_pow_mulVec [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (μ₀ : n → ℝ) (k : ℕ) :
    closedLoopMeanTrajectory A B K μ₀ k = ((A + B * K) ^ k) *ᵥ μ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [closedLoopMeanTrajectory_succ, closedLoopMeanStep_def, ih, pow_succ', mulVec_mulVec]

/-- One-step closed-loop covariance update
$\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$ (Section 2, Eq. (6)). -/
def closedLoopCovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig : Matrix n n ℝ) : Matrix n n ℝ :=
  (A + B * K) * Sig * (A + B * K)ᵀ + W

/-- Definitional unfolding of `closedLoopCovStep`. -/
theorem closedLoopCovStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig : Matrix n n ℝ) :
    closedLoopCovStep A B K W Sig = (A + B * K) * Sig * (A + B * K)ᵀ + W := by rfl

/-- Multi-step closed-loop covariance trajectory $\Sigma_k$ governed by
$\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$. -/
def closedLoopCovTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Sig₀
  | k + 1 => closedLoopCovStep A B K W (closedLoopCovTrajectory A B K W Sig₀ k)

/-- At step `0`, `closedLoopCovTrajectory` equals `Sig₀`. -/
@[simp, grind =]
lemma closedLoopCovTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig₀ : Matrix n n ℝ) :
    closedLoopCovTrajectory A B K W Sig₀ 0 = Sig₀ := by rfl

/-- One-step recursion for `closedLoopCovTrajectory`. -/
@[simp, grind =]
lemma closedLoopCovTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig₀ : Matrix n n ℝ) (k : ℕ) :
    closedLoopCovTrajectory A B K W Sig₀ (k + 1) =
      closedLoopCovStep A B K W (closedLoopCovTrajectory A B K W Sig₀ k) := by rfl

/-- Symmetry preservation under the closed-loop covariance update
$\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$. -/
theorem isSymm_closedLoopCovStep {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {W Sig : Matrix n n ℝ} (hSig : Sig.IsSymm) (hW : W.IsSymm) :
    (closedLoopCovStep A B K W Sig).IsSymm := by
  rw [closedLoopCovStep_def, Matrix.IsSymm, transpose_add, transpose_mul, transpose_transpose,
    transpose_mul, hSig.eq, hW.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness preservation under the closed-loop covariance update
$\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$. -/
theorem posSemidef_closedLoopCovStep {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {W Sig : Matrix n n ℝ} (hSig : Sig.PosSemidef) (hW : W.PosSemidef) :
    (closedLoopCovStep A B K W Sig).PosSemidef := by
  have h1 : ((A + B * K) * Sig * (A + B * K)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSig.mul_mul_conjTranspose_same (A + B * K)
  exact h1.add hW

/-- Strict positive definiteness of the closed-loop covariance update
$\Sigma_{k+1} = (A + B K) \Sigma_k (A + B K)^\top + W$ whenever $\Sigma_k \succeq 0$ and the noise
covariance satisfies $W \succ 0$. -/
theorem posDef_closedLoopCovStep {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {W Sig : Matrix n n ℝ} (hSig : Sig.PosSemidef) (hW : W.PosDef) :
    (closedLoopCovStep A B K W Sig).PosDef := by
  have h1 : ((A + B * K) * Sig * (A + B * K)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSig.mul_mul_conjTranspose_same (A + B * K)
  exact Matrix.PosDef.posSemidef_add h1 hW

/-- Stationary closed-loop covariance fixed-point condition
$\Sigma = (A + B K) \Sigma (A + B K)^\top + W$ (Section 4.2, Eq. (21)). -/
def IsStationaryClosedLoopCov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig : Matrix n n ℝ) : Prop :=
  Sig = (A + B * K) * Sig * (A + B * K)ᵀ + W

/-- Definitional unfolding of `IsStationaryClosedLoopCov`. -/
theorem isStationaryClosedLoopCov_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W Sig : Matrix n n ℝ) :
    IsStationaryClosedLoopCov A B K W Sig = (Sig = (A + B * K) * Sig * (A + B * K)ᵀ + W) := by rfl

/-- Characterization of `IsStationaryClosedLoopCov` as a fixed point of `closedLoopCovStep`. -/
@[simp, grind =]
theorem isStationaryClosedLoopCov_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {W Sig : Matrix n n ℝ} :
    IsStationaryClosedLoopCov A B K W Sig ↔ closedLoopCovStep A B K W Sig = Sig := by
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Convolution of two multivariate Gaussian laws on `EuclideanSpace ℝ n` with positive
semidefinite covariance matrices is the multivariate Gaussian law whose mean and covariance are the
sums of the individual means and covariances. -/
theorem multivariateGaussian_conv_multivariateGaussian [DecidableEq n]
    (μ₁ μ₂ : EuclideanSpace ℝ n) {Sig₁ Sig₂ : Matrix n n ℝ}
    (hSig₁ : Sig₁.PosSemidef) (hSig₂ : Sig₂.PosSemidef) :
    (multivariateGaussian μ₁ Sig₁) ∗ (multivariateGaussian μ₂ Sig₂) =
      multivariateGaussian (μ₁ + μ₂) (Sig₁ + Sig₂) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hSig₁, charFun_multivariateGaussian hSig₂,
    charFun_multivariateGaussian (hSig₁.add hSig₂), ← Complex.exp_add]
  congr 1
  simp only [inner_add_right, add_mulVec, dotProduct_add, Complex.ofReal_add]
  ring

/-- **Measure-theoretic Gaussian state propagation** (Section 2, Eqs. (3)–(6)): if the current
state $x_k \sim \mathcal{N}(\mu_k, \Sigma_k)$ (`Sig.PosSemidef`) and the additive disturbance
$w_k \sim \mathcal{N}(0, W)$ (`W.PosSemidef`) are independent, then the next state
$x_{k+1} = (A + B K) x_k + w_k$ is distributed as
$\mathcal{N}((A + B K)\mu_k, (A + B K)\Sigma_k(A + B K)^\top + W)$. -/
theorem map_closedLoopStep_multivariateGaussian [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (μ : EuclideanSpace ℝ n) {Sig W : Matrix n n ℝ}
    (hSig : Sig.PosSemidef) (hW : W.PosSemidef) :
    ((multivariateGaussian μ Sig).prod (multivariateGaussian 0 W)).map
        (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
          (A + B * K).toEuclideanLin p.1 + p.2) =
      multivariateGaussian ((A + B * K).toEuclideanLin μ) (closedLoopCovStep A B K W Sig) := by
  let f : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun x ↦ (A + B * K).toEuclideanLin x + 0
  have hf : Measurable f := by fun_prop
  have h1 :
      ((multivariateGaussian μ Sig).prod (multivariateGaussian 0 W)).map
        (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
          (A + B * K).toEuclideanLin p.1 + p.2) =
      (((multivariateGaussian μ Sig).map f) ∗ (multivariateGaussian 0 W)) := by
    rw [Measure.conv]
    conv_rhs =>
      rw [← Measure.map_id (μ := multivariateGaussian 0 W),
        Measure.map_prod_map (multivariateGaussian μ Sig) (multivariateGaussian 0 W) hf
          measurable_id,
        Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
    congr 1
    funext p
    simp [f]
  rw [h1, TauCeti.Probability.map_affine_multivariateGaussian μ hSig (A + B * K) 0, add_zero]
  have hAclSig : ((A + B * K) * Sig * (A + B * K)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hSig.mul_mul_conjTranspose_same (A + B * K)
  rw [multivariateGaussian_conv_multivariateGaussian _ _ hAclSig hW, add_zero,
    closedLoopCovStep_def]

end SystemModel

/-! ### Sections 1, 2.2, 2.3 & 3: Standard, Preconditioned, and Natural Gradient Descent -/

section GradientDescent

variable {n m : Type*} [Fintype n]

/-- Standard Euclidean gradient descent update $\theta_{k+1} = \theta_k - \alpha \nabla J(\theta_k)$
(Section 2.2, Eq. (7) and Section 3.1, Eq. (10)). -/
def gdStep (α : ℝ) (J : EuclideanSpace ℝ n → ℝ) (θ : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  θ - α • ∇ J θ

/-- Definitional unfolding of `gdStep`. -/
theorem gdStep_def (α : ℝ) (J : EuclideanSpace ℝ n → ℝ) (θ : EuclideanSpace ℝ n) :
    gdStep α J θ = θ - α • ∇ J θ := by rfl

variable [DecidableEq n]

/-- Preconditioned gradient descent update $x_{k+1} = x_k - \Gamma \nabla V(x_k)$ with
preconditioning matrix $\Gamma \in \mathbb{R}^{n \times n}$ (Section 1, Eq. (2) and Section 3.2,
Eq. (11)). -/
def preconditionedGdStep (Γ : Matrix n n ℝ) (V : EuclideanSpace ℝ n → ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x - Γ.toEuclideanLin (∇ V x)

/-- Definitional unfolding of `preconditionedGdStep`. -/
theorem preconditionedGdStep_def (Γ : Matrix n n ℝ)
    (V : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    preconditionedGdStep Γ V x = x - Γ.toEuclideanLin (∇ V x) := by rfl

/-- Natural gradient descent update
$\theta_{k+1} = \theta_k - \alpha G(\theta_k)^{-1} \nabla J(\theta_k)$ in parameter space,
preconditioned by the inverse Fisher Information Matrix $G(\theta_k)^{-1}$
(Section 2.3, Eq. (8)). -/
def naturalGdStep (α : ℝ) (G : EuclideanSpace ℝ n → Matrix n n ℝ)
    (J : EuclideanSpace ℝ n → ℝ) (θ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  θ - α • (G θ)⁻¹.toEuclideanLin (∇ J θ)

/-- Definitional unfolding of `naturalGdStep`. -/
theorem naturalGdStep_def (α : ℝ) (G : EuclideanSpace ℝ n → Matrix n n ℝ)
    (J : EuclideanSpace ℝ n → ℝ) (θ : EuclideanSpace ℝ n) :
    naturalGdStep α G J θ = θ - α • (G θ)⁻¹.toEuclideanLin (∇ J θ) := by rfl

/-- Expected cost $\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[V(x_k)]$ of a state cost
function $V$ under the Gaussian state distribution $\mathcal{N}(\mu_k, \Sigma_k)$ (Section 3.3,
Eq. (12)). -/
def expectedCost (Sig : Matrix n n ℝ) (V : EuclideanSpace ℝ n → ℝ)
    (μ : EuclideanSpace ℝ n) : ℝ :=
  ∫ x, V x ∂(multivariateGaussian μ Sig)

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def (Sig : Matrix n n ℝ) (V : EuclideanSpace ℝ n → ℝ)
    (μ : EuclideanSpace ℝ n) :
    expectedCost Sig V μ = ∫ x, V x ∂(multivariateGaussian μ Sig) := by rfl

/-- State-space natural gradient descent update for the mean state vector:
$\mu_{k+1} = \mu_k - \alpha G(\mu_k)^{-1} \nabla_{\mu_k}
\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[V(x_k)]$
(Section 3.3, Eq. (12)). -/
def stateSpaceNaturalGdStep (α : ℝ)
    (G : EuclideanSpace ℝ n → Matrix n n ℝ) (Sig : Matrix n n ℝ)
    (V : EuclideanSpace ℝ n → ℝ) (μ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  naturalGdStep α G (expectedCost Sig V) μ

/-- Definitional unfolding of `stateSpaceNaturalGdStep`. -/
theorem stateSpaceNaturalGdStep_def (α : ℝ)
    (G : EuclideanSpace ℝ n → Matrix n n ℝ) (Sig : Matrix n n ℝ)
    (V : EuclideanSpace ℝ n → ℝ) (μ : EuclideanSpace ℝ n) :
    stateSpaceNaturalGdStep α G Sig V μ =
      μ - α • (G μ)⁻¹.toEuclideanLin (∇ (expectedCost Sig V) μ) := by rfl

/-- Quadratic Lyapunov state cost function $V(x) = x^\top P x = \langle x, P x \rangle$
(Section 1, line 82 and Section 4.2, line 295). -/
def quadraticLyapunovCost (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ⟪x, P.toEuclideanLin x⟫

/-- Definitional unfolding of `quadraticLyapunovCost`. -/
theorem quadraticLyapunovCost_def (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadraticLyapunovCost P x = ⟪x, P.toEuclideanLin x⟫ := by rfl

/-- Coordinate dot-product representation $x^\top P x = x \cdot (P x)$ of
`quadraticLyapunovCost P x`. -/
theorem quadraticLyapunovCost_eq_dotProduct (P : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    quadraticLyapunovCost P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  simp only [quadraticLyapunovCost, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x y : EuclideanSpace ℝ n) :
    ⟪x, P.toEuclideanLin y⟫ = ⟪P.toEuclideanLin x, y⟫ := by
  have hH : P.IsHermitian := by rwa [isHermitian_iff_isSymm]
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]

/-- For any symmetric matrix $P \in \mathbb{R}^{n \times n}$, the quadratic Lyapunov function
$V(x) = x^\top P x$ has gradient $\nabla_x V(x) = 2 P x$. -/
theorem hasGradientAt_quadraticLyapunovCost {P : Matrix n n ℝ}
    (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    HasGradientAt (quadraticLyapunovCost P) ((2 : ℝ) • P.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := toEuclideanCLM (𝕜 := ℝ) P
  have hId : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) x := hasFDerivAt_id x
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ P.toEuclideanLin y) L x := by
    have hfun : (fun y : EuclideanSpace ℝ n ↦ P.toEuclideanLin y) = L := by
      funext y
      exact (toEuclideanCLM_apply P y).symm
    rw [hfun]
    exact L.hasFDerivAt
  refine (hId.inner ℝ hL).congr_fderiv ?_
  ext v
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, toDual_apply_apply, L,
    toEuclideanCLM_apply, inner_smul_left, RCLike.conj_to_real]
  rw [inner_toEuclideanLin_symm hP x v, real_inner_comm v (P.toEuclideanLin x)]
  ring

/-- Gradient formula $\nabla_x (x^\top P x) = 2 P x$ for symmetric $P$. -/
@[simp]
theorem gradient_quadraticLyapunovCost {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    ∇ (quadraticLyapunovCost P) x = (2 : ℝ) • P.toEuclideanLin x :=
  (hasGradientAt_quadraticLyapunovCost hP x).gradient

/-- For a symmetric Lyapunov matrix $P$, the preconditioned gradient descent step
$x_{k+1} = x_k - \Gamma \nabla V(x_k)$ evaluates to $(I - 2 \Gamma P) x_k$
(Section 1, Eqs. (1)–(2)). -/
theorem preconditionedGdStep_quadraticLyapunovCost (Γ : Matrix n n ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ n) :
    preconditionedGdStep Γ (quadraticLyapunovCost P) x =
      (1 - (2 : ℝ) • (Γ * P)).toEuclideanLin x := by
  rw [preconditionedGdStep_def, gradient_quadraticLyapunovCost hP]
  conv_rhs =>
    rw [← toEuclideanCLM_apply (𝕜 := ℝ), map_sub, map_one, map_smul, map_mul]
  simp

/-- Under the preconditioned GD closed-loop parameterization $A + B K = I - 2 \Gamma P$
(Section 1, Eq. (1)), the noise-free closed-loop state update $x_{k+1} = (A + B K) x_k$ coincides
with the preconditioned gradient descent update $x_{k+1} = x_k - \Gamma \nabla_{x_k} V(x_k)$
for $V(x_k) = x_k^\top P x_k$ (Section 1, Eq. (2)). -/
theorem closedLoop_eq_preconditionedGdStep [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {K : Matrix m n ℝ} {Γ P : Matrix n n ℝ} (hP : P.IsSymm)
    (hparam : A + B * K = 1 - (2 : ℝ) • (Γ * P)) (x : EuclideanSpace ℝ n) :
    (A + B * K).toEuclideanLin x = preconditionedGdStep Γ (quadraticLyapunovCost P) x := by
  rw [hparam, preconditionedGdStep_quadraticLyapunovCost Γ hP]

/-- **Expected quadratic Lyapunov cost under a multivariate Gaussian state distribution**:
for $x_k \sim \mathcal{N}(\mu_k, \Sigma_k)$ with $\Sigma_k \succeq 0$ and symmetric $P$,
$\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[x_k^\top P x_k] =
\mu_k^\top P \mu_k + \mathrm{tr}(P \Sigma_k)$. -/
theorem expectedCost_quadraticLyapunovCost {Sig P : Matrix n n ℝ}
    (hSig : Sig.PosSemidef) (hP : P.IsSymm) (μ : EuclideanSpace ℝ n) :
    expectedCost Sig (quadraticLyapunovCost P) μ =
      quadraticLyapunovCost P μ + (P * Sig).trace := by
  let ν := multivariateGaussian μ Sig
  have hmem : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hc : MemLp (fun x : EuclideanSpace ℝ n ↦ x - μ) 2 ν := hmem.sub (memLp_const μ)
  have hcoord (i : n) : MemLp (fun x : EuclideanSpace ℝ n ↦ x i) 2 ν := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hint_cent :
      Integrable (fun x : EuclideanSpace ℝ n ↦ ⟪P.toEuclideanLin (x - μ), x - μ⟫) ν := by
    have hpt (x : EuclideanSpace ℝ n) :
        ⟪P.toEuclideanLin (x - μ), x - μ⟫ =
          ∑ j, ∑ k, P j k * ((x k - μ k) * (x j - μ j)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, PiLp.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (((hcoord k).sub (memLp_const _)).integrable_mul
        ((hcoord j).sub (memLp_const _))).const_mul _
  have hint_lin : Integrable (fun x : EuclideanSpace ℝ n ↦ 2 * ⟪x - μ, P.toEuclideanLin μ⟫) ν :=
    ((hc.integrable one_le_two).inner_const (P.toEuclideanLin μ)).const_mul 2
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ n ↦ ⟪μ, P.toEuclideanLin μ⟫) ν :=
    integrable_const _
  have hexpand :
      quadraticLyapunovCost P =
        fun x ↦ ⟪P.toEuclideanLin (x - μ), x - μ⟫ + 2 * ⟪x - μ, P.toEuclideanLin μ⟫ +
          ⟪μ, P.toEuclideanLin μ⟫ := by
    funext x
    have hsub : x = (x - μ) + μ := (sub_add_cancel x μ).symm
    conv_lhs => rw [quadraticLyapunovCost, hsub]
    simp only [map_add, inner_add_left, inner_add_right]
    rw [inner_toEuclideanLin_symm hP (x - μ) μ,
      real_inner_comm (P.toEuclideanLin (x - μ)) (x - μ),
      real_inner_comm μ (P.toEuclideanLin (x - μ))]
    ring
  rw [expectedCost_def]
  conv_lhs => rw [hexpand]
  dsimp only
  have hint_cent_lin :
      Integrable (fun x : EuclideanSpace ℝ n ↦
        ⟪P.toEuclideanLin (x - μ), x - μ⟫ + 2 * ⟪x - μ, P.toEuclideanLin μ⟫) ν :=
    hint_cent.add hint_lin
  rw [integral_add hint_cent_lin hint_const, integral_add hint_cent hint_lin]
  have hmean : ∫ y, y ∂ν = μ := integral_id_multivariateGaussian
  have htrace :=
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix ν hmem P
  rw [hmean, TauCeti.Probability.covMatrix_multivariateGaussian μ hSig] at htrace
  have hlin0 : ∫ x : EuclideanSpace ℝ n, 2 * ⟪x - μ, P.toEuclideanLin μ⟫ ∂ν = 0 := by
    simp_rw [real_inner_comm (P.toEuclideanLin μ)]
    rw [integral_const_mul, integral_inner (hc.integrable one_le_two),
      integral_sub (f := fun x ↦ x) (hmem.integrable one_le_two) (integrable_const μ), hmean,
      integral_const, probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
  rw [htrace, hlin0, integral_const, probReal_univ, one_smul, quadraticLyapunovCost_def]
  ring

/-- The gradient of the expected quadratic Lyapunov cost
$\mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[x_k^\top P x_k]$ with respect to the mean
$\mu_k$ is $2 P \mu_k$. -/
theorem hasGradientAt_expectedCost_quadraticLyapunovCost
    {Sig P : Matrix n n ℝ} (hSig : Sig.PosSemidef) (hP : P.IsSymm)
    (μ : EuclideanSpace ℝ n) :
    HasGradientAt (expectedCost Sig (quadraticLyapunovCost P))
      ((2 : ℝ) • P.toEuclideanLin μ) μ := by
  have heq : expectedCost Sig (quadraticLyapunovCost P) =
      fun m ↦ quadraticLyapunovCost P m + (P * Sig).trace := by
    funext m
    exact expectedCost_quadraticLyapunovCost hSig hP m
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadraticLyapunovCost hP μ)
  exact h1.add_const (P * Sig).trace

/-- Gradient formula
$\nabla_{\mu_k} \mathbb{E}_{x_k \sim \mathcal{N}(\mu_k, \Sigma_k)}[x_k^\top P x_k] = 2 P \mu_k$. -/
@[simp]
theorem gradient_expectedCost_quadraticLyapunovCost {Sig P : Matrix n n ℝ}
    (hSig : Sig.PosSemidef) (hP : P.IsSymm) (μ : EuclideanSpace ℝ n) :
    ∇ (expectedCost Sig (quadraticLyapunovCost P)) μ = (2 : ℝ) • P.toEuclideanLin μ :=
  (hasGradientAt_expectedCost_quadraticLyapunovCost hSig hP μ).gradient

/-- **State-space natural gradient descent update for quadratic Lyapunov cost** (Section 4.2,
Eqs. (18)–(19), lines 295–300): with quadratic cost $V(x_k) = x_k^\top P x_k$ (`P.IsSymm`) and
Fisher Information Matrix $G(\mu_k) = \Sigma^{-1}$ (`Sig.PosDef`), the state-space natural gradient
descent update \eqref{eq:ngd_ss} evaluates to
$\mu_{k+1} = \mu_k - 2 \alpha \Sigma P \mu_k = (I - 2 \alpha \Sigma P) \mu_k$. -/
theorem stateSpaceNaturalGdStep_quadraticLyapunovCost (α : ℝ)
    {Sig Sig_k P : Matrix n n ℝ} (hSig : Sig.PosDef) (hSigk : Sig_k.PosSemidef)
    (hP : P.IsSymm) (μ : EuclideanSpace ℝ n) :
    stateSpaceNaturalGdStep α (fun _ ↦ Sig⁻¹) Sig_k (quadraticLyapunovCost P) μ =
      μ - ((2 * α) • (Sig * P)).toEuclideanLin μ := by
  let _ := hSig.isUnit.invertible
  rw [stateSpaceNaturalGdStep_def, gradient_expectedCost_quadraticLyapunovCost hSigk hP,
    Matrix.inv_inv_of_invertible Sig]
  conv_rhs =>
    rw [← toEuclideanCLM_apply (𝕜 := ℝ), map_smul, map_mul]
  simp [smul_smul, mul_comm α 2]

/-- Matrix-operator form of `stateSpaceNaturalGdStep_quadraticLyapunovCost`:
$\mu_{k+1} = (I - 2 \alpha \Sigma P) \mu_k$. -/
theorem stateSpaceNaturalGdStep_quadraticLyapunovCost_eq_one_sub (α : ℝ)
    {Sig Sig_k P : Matrix n n ℝ} (hSig : Sig.PosDef) (hSigk : Sig_k.PosSemidef)
    (hP : P.IsSymm) (μ : EuclideanSpace ℝ n) :
    stateSpaceNaturalGdStep α (fun _ ↦ Sig⁻¹) Sig_k (quadraticLyapunovCost P) μ =
      (1 - (2 * α) • (Sig * P)).toEuclideanLin μ := by
  rw [stateSpaceNaturalGdStep_quadraticLyapunovCost α hSig hSigk hP μ,
    ← toEuclideanCLM_apply, ← toEuclideanCLM_apply, map_sub, map_one]
  rfl

end GradientDescent

/-! ### Section 4.1: Computing the Fisher Information Matrix of the Gaussian State Distribution -/

section FisherInformation

variable {n : Type*} [Fintype n]

/-- **Fisher Information Matrix (FIM)** $G(\theta) = \mathbb{E}_{z \sim p_\theta}
[\nabla_\theta \log p_\theta(z) \nabla_\theta \log p_\theta(z)^\top]$ of a parameterized
probability density $p_\theta(z)$ with respect to Lebesgue measure on `EuclideanSpace ℝ n`
(Section 2.3, Eq. (9)). -/
def fisherInfoMatrix (p : EuclideanSpace ℝ n → EuclideanSpace ℝ n → ℝ)
    (θ : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    ∫ z, (∇ (fun θ' ↦ Real.log (p θ' z)) θ).ofLp i *
      (∇ (fun θ' ↦ Real.log (p θ' z)) θ).ofLp j
        ∂(volume.withDensity fun z ↦ ENNReal.ofReal (p θ z))

/-- Entrywise evaluation of `fisherInfoMatrix`. -/
@[simp, grind =]
lemma fisherInfoMatrix_apply (p : EuclideanSpace ℝ n → EuclideanSpace ℝ n → ℝ)
    (θ : EuclideanSpace ℝ n) (i j : n) :
    fisherInfoMatrix p θ i j =
      ∫ z, (∇ (fun θ' ↦ Real.log (p θ' z)) θ).ofLp i *
        (∇ (fun θ' ↦ Real.log (p θ' z)) θ).ofLp j
          ∂(volume.withDensity fun z ↦ ENNReal.ofReal (p θ z)) := by rfl

/-- The Fisher Information Matrix `fisherInfoMatrix p θ` is symmetric. -/
theorem isSymm_fisherInfoMatrix (p : EuclideanSpace ℝ n → EuclideanSpace ℝ n → ℝ)
    (θ : EuclideanSpace ℝ n) :
    (fisherInfoMatrix p θ).IsSymm := by
  ext i j
  simp only [transpose_apply, fisherInfoMatrix_apply]
  congr 1 with z
  ring

variable [DecidableEq n]

/-- **Gaussian log-likelihood formula** (Section 4.1, Eqs. (13)–(14), lines 203–210):
for $x_k \sim \mathcal{N}(\mu_k, \Sigma_k)$ with $\Sigma_k \succ 0$, the log-likelihood of the
multivariate Gaussian PDF `TauCeti.Probability.multivariateGaussianPDFReal` is
$\log p(x_k) = -\frac{1}{2} (x_k - \mu_k)^\top \Sigma_k^{-1} (x_k - \mu_k) -
\frac{1}{2} (\log |\Sigma_k| + n \log (2\pi))$. -/
theorem log_multivariateGaussianPDFReal {Sig : Matrix n n ℝ} (hSig : Sig.PosDef)
    (μ x : EuclideanSpace ℝ n) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ Sig x) =
      -(1 / 2 : ℝ) * ⟪x - μ, Sig⁻¹.toEuclideanLin (x - μ)⟫ -
        (1 / 2 : ℝ) * (Real.log Sig.det + (Fintype.card n : ℝ) * Real.log (2 * π)) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hdet : 0 < Sig.det := hSig.det_pos
  have hr1 : (2 * π) ^ (-(Fintype.card n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hr2 : Sig.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
  have hexp : Real.exp (-⟪x - μ, Sig⁻¹.toEuclideanLin (x - μ)⟫ / 2) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hdef := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def μ Sig) x
  rw [hdef,
    Real.log_mul (mul_ne_zero hr1 hr2) hexp,
    Real.log_mul hr1 hr2,
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp]
  ring

/-- **Gradient of the Gaussian log-likelihood with respect to the mean** (Section 4.1, Eq.
(15)): for $\Sigma \succ 0$,
$\nabla_{\mu} \log p(x) = \Sigma^{-1} (x - \mu)$. -/
theorem hasGradientAt_log_multivariateGaussianPDFReal {Sig : Matrix n n ℝ}
    (hSig : Sig.PosDef) (x μ : EuclideanSpace ℝ n) :
    HasGradientAt (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m Sig x))
      (Sig⁻¹.toEuclideanLin (x - μ)) μ := by
  have hsymm : Sig⁻¹.IsSymm := by
    rw [← isHermitian_iff_isSymm]
    exact hSig.inv.isHermitian
  have hlog :
      (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m Sig x)) =
      fun m ↦ -(1 / 2 : ℝ) * quadraticLyapunovCost Sig⁻¹ (x - m) -
        (1 / 2 : ℝ) * (Real.log Sig.det + (Fintype.card n : ℝ) * Real.log (2 * π)) := by
    funext m
    rw [log_multivariateGaussianPDFReal hSig m x, quadraticLyapunovCost_def]
  rw [hlog]
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq : HasFDerivAt (quadraticLyapunovCost Sig⁻¹)
      (toDual ℝ (EuclideanSpace ℝ n) ((2 : ℝ) • Sig⁻¹.toEuclideanLin (x - μ))) (x - μ) :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadraticLyapunovCost hsymm (x - μ))
  have hsub : HasFDerivAt (fun m : EuclideanSpace ℝ n ↦ x - m)
      (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) μ :=
    (hasFDerivAt_const x μ).sub (hasFDerivAt_id μ)
  have hcomp : HasFDerivAt (fun m ↦ quadraticLyapunovCost Sig⁻¹ (x - m))
      ((toDual ℝ (EuclideanSpace ℝ n) ((2 : ℝ) • Sig⁻¹.toEuclideanLin (x - μ))).comp
        (0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))) μ :=
    hq.comp μ hsub
  refine ((hcomp.const_mul (-(1 / 2 : ℝ))).sub_const
    ((1 / 2 : ℝ) * (Real.log Sig.det + (Fintype.card n : ℝ) * Real.log (2 * π)))).congr_fderiv ?_
  ext v
  simp

/-- **Score vector of the Gaussian state distribution** (Section 4.1, Eq. (15)):
$\nabla_{\mu} \log p(x) = \Sigma^{-1} (x - \mu)$. -/
@[simp]
theorem gradient_log_multivariateGaussianPDFReal {Sig : Matrix n n ℝ} (hSig : Sig.PosDef)
    (x μ : EuclideanSpace ℝ n) :
    ∇ (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m Sig x)) μ =
      Sig⁻¹.toEuclideanLin (x - μ) :=
  (hasGradientAt_log_multivariateGaussianPDFReal hSig x μ).gradient

/-- Outer-product expansion of the Gaussian score vector (first line of Eq. (16), Section 4.1):
$(\nabla_\mu \log p(x)) (\nabla_\mu \log p(x))^\top =
\Sigma^{-1} (x - \mu)(x - \mu)^\top \Sigma^{-1}$. -/
theorem gaussianScore_vecMulVec {Sig : Matrix n n ℝ} (hSig : Sig.PosDef)
    (μ x : EuclideanSpace ℝ n) :
    vecMulVec
      (∇ (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m Sig x)) μ).ofLp
      (∇ (fun m ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal m Sig x)) μ).ofLp =
      Sig⁻¹ * vecMulVec (x - μ).ofLp (x - μ).ofLp * Sig⁻¹ := by
  have hsymm : (Sig⁻¹)ᵀ = Sig⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hSig.inv.isHermitian.eq
  rw [gradient_log_multivariateGaussianPDFReal hSig x μ]
  ext i j
  simp only [vecMulVec_apply, toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have haj : Sig⁻¹ a j = Sig⁻¹ j a := by
    simpa using congr_fun (congr_fun hsymm j) a
  rw [haj]
  ring

/-- Factorization of the Gaussian Fisher Information Matrix integral through the covariance matrix
(second line of Eq. (16), Section 4.1, lines 217–218):
$G(\mu) = \Sigma^{-1} \mathrm{Cov}_{\mathcal{N}(\mu, \Sigma)}(x) \Sigma^{-1}$. -/
theorem fisherInfoMatrix_multivariateGaussian_eq_inv_mul_covMatrix_mul_inv
    {Sig : Matrix n n ℝ} (hSig : Sig.PosDef) (μ : EuclideanSpace ℝ n) :
    fisherInfoMatrix (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x) μ =
      Sig⁻¹ * TauCeti.covMatrix (multivariateGaussian μ Sig) * Sig⁻¹ := by
  let ν := multivariateGaussian μ Sig
  have hν :
      (volume.withDensity fun z ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ Sig z)) = ν := by
    simpa [ν, TauCeti.Probability.multivariateGaussianPDF_def] using
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hSig μ).symm
  have hmem : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hcoord (i : n) : MemLp (fun x : EuclideanSpace ℝ n ↦ x i) 2 ν := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean (i : n) : ∫ x : EuclideanSpace ℝ n, x i ∂ν = μ i :=
    TauCeti.Probability.integral_eval_multivariateGaussian μ Sig i
  have hint (b a : n) :
      Integrable (fun x : EuclideanSpace ℝ n ↦ (x b - μ b) * (x a - μ a)) ν :=
    ((hcoord b).sub (memLp_const _)).integrable_mul ((hcoord a).sub (memLp_const _))
  ext i j
  rw [fisherInfoMatrix_apply, hν]
  have hpt (z : EuclideanSpace ℝ n) :
      (∇ (fun θ' ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal θ' Sig z)) μ).ofLp i *
        (∇ (fun θ' ↦
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal θ' Sig z)) μ).ofLp j =
      ∑ a, ∑ b, Sig⁻¹ i b * ((z b - μ b) * (z a - μ a)) * Sig⁻¹ a j := by
    have hentry := congr_fun (congr_fun (gaussianScore_vecMulVec hSig μ z) i) j
    simpa only [vecMulVec_apply, Matrix.mul_apply, PiLp.sub_apply, Finset.sum_mul,
      Finset.mul_sum] using hentry
  simp_rw [hpt]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    ((hint b a).const_mul _).mul_const _]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ ((hint b a).const_mul _).mul_const _]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, TauCeti.covMatrix_apply, covariance, hmean b, hmean a]

/-- **Fisher Information Matrix of the Gaussian state law** (Section 4.1, Eq. (16), lines 216–220):
for $x_k \sim \mathcal{N}(\mu_k, \Sigma_k)$ with $\Sigma_k \succ 0$,
$G(\mu_k) = \Sigma_k^{-1} \Sigma_k \Sigma_k^{-1} = \Sigma_k^{-1}$. -/
theorem fisherInfoMatrix_multivariateGaussian {Sig : Matrix n n ℝ} (hSig : Sig.PosDef)
    (μ : EuclideanSpace ℝ n) :
    fisherInfoMatrix (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x) μ =
      Sig⁻¹ := by
  let _ := hSig.isUnit.invertible
  rw [fisherInfoMatrix_multivariateGaussian_eq_inv_mul_covMatrix_mul_inv hSig μ,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hSig.posSemidef,
    Matrix.inv_mul_of_invertible Sig, Matrix.one_mul]

/-- **State-space natural gradient descent update using the Gaussian Fisher Information Matrix**
(Section 3.3, Eq. (12) `\label{eq:ngd_ss}` combined with Section 4.1, Eq. (16) `\label{eq:G_cov}`):
substituting the computed Gaussian Fisher Information Matrix $G(\mu) = \Sigma^{-1}$ into the
state-space natural gradient descent update on $V(x) = x^\top P x$ yields
$\mu_{k+1} = (I - 2 \alpha \Sigma P) \mu_k$. -/
theorem stateSpaceNaturalGdStep_quadraticLyapunovCost_with_fisherInfoMatrix (α : ℝ)
    {Sig Sig_k P : Matrix n n ℝ} (hSig : Sig.PosDef) (hSigk : Sig_k.PosSemidef)
    (hP : P.IsSymm) (μ : EuclideanSpace ℝ n) :
    stateSpaceNaturalGdStep α
        (fisherInfoMatrix (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x))
        Sig_k (quadraticLyapunovCost P) μ =
      (1 - (2 * α) • (Sig * P)).toEuclideanLin μ := by
  have hG :
      fisherInfoMatrix (fun m x ↦ TauCeti.Probability.multivariateGaussianPDFReal m Sig x) =
        fun _ ↦ Sig⁻¹ := by
    funext m
    exact fisherInfoMatrix_multivariateGaussian hSig m
  rw [hG, stateSpaceNaturalGdStep_quadraticLyapunovCost_eq_one_sub α hSig hSigk hP μ]

end FisherInformation

end

end Papers.arxiv_2503_06070
