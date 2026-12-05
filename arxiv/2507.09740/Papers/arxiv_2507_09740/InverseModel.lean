module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ridwan Olabiyi, Han Hu, and Ashif Iquebal, "Discovering Governing Equations in the Presence of
Uncertainty", arXiv:2507.09740 (v1), https://arxiv.org/abs/2507.09740. Original paper copyright
(c) 2025 Ridwan Olabiyi, Han Hu, and Ashif Iquebal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_09740/README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.HalfStudentT.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Stochastic Inverse Physics Discovery Model and Sparsity-Promoting Priors

This module formalizes Section 2 and Section 2.1 of Ridwan Olabiyi, Han Hu, and Ashif Iquebal,
*Discovering Governing Equations in the Presence of Uncertainty* (`arXiv:2507.09740v1`).

We formalize:
* Continuous-time dynamical system trajectories $\dot{\bm{x}}(t) = f(\bm{x}(t), \boldsymbol{\xi})$
  on $\mathbb{R}^p$, together with the symbolic regression vector field
  $\underline{\bm{\lambda}}\,\Theta(\bm{x})$, multi-step time-series matrix evaluation
  $\dot{\bm{X}} = \underline{\bm{\lambda}}\,\Theta(\bm{X})$, active physics library support, and
  canonical polynomial and trigonometric candidate basis terms.
* The noisy integral data-generating process
  $\bm{Y}(t) = \bm{x}(t_0) + \int_{t_0}^t \underline{\bm{\lambda}}\,\Theta(\bm{x}(s))\,ds +
  \bm{\epsilon}$, recovering $\bm{x}(t) + \bm{\epsilon}$ along solutions via the Fundamental
  Theorem of Calculus, together with the additive zero-mean Gaussian noise law
  $\mathcal{N}(0, \sigma^2)$.
* The push-forward Kullback--Leibler divergence objective
  $D_{\mathrm{KL}}(\mu_{\widehat{\bm{Y}}} \,\|\, \mu_{\bm{Y}})$ and its exact characterization:
  by Converse Gibbs' inequality, any coefficient distribution whose push-forward matches the data
  distribution achieves zero Kullback--Leibler divergence and is a global minimizer.
* The stochastic inverse posterior update density ratio
  $\pi_{\bm{\Lambda}}(\underline{\bm{\lambda}} \mid \underline{\bm{Y}}) =
  \pi_{\bm{\Lambda}}(\underline{\bm{\lambda}})
  \frac{\pi_{\mathcal{Y}}(\widehat{Q(\underline{\bm{\lambda}})} \mid \underline{\bm{Y}})}
  {\pi_Q(\widehat{Q(\underline{\bm{\lambda}})})}$, Scott's bandwidth scaling
  $h = c\,r^{-1/(n+4)}$, and the Gaussian trajectory kernel density estimator.
* The spike-and-slab prior $\beta_{jk}\mathcal{N}(0, c^2) + (1 - \beta_{jk})\delta_0$ constructed
  as an atom mixture measure, its endpoint specializations at $\beta_{jk} \in \{0, 1\}$, its
  exact atom mass $1 - \beta_{jk}$ at zero for $c \neq 0$, mean $0$, and variance
  $\beta_{jk} c^2$.
* The regularized horseshoe prior $\lambda_{jk} \mid \tilde{\beta}_{jk}, \tau \sim
  \mathcal{N}(0, \tilde{\beta}_{jk}^2 \tau^2)$ with shrinkage scale
  $\tilde{\beta}_{jk} = \frac{\beta_{jk} c}{\sqrt{c^2 + \tau^2 \beta_{jk}^2}}$, its half-Cauchy
  and inverse-Gamma hyperpriors, the harmonic precision decomposition
  $(\tilde{\beta}_{jk}^2 \tau^2)^{-1} = c^{-2} + (\tau^2 \beta_{jk}^2)^{-1}$, and the slab variance
  bound $\tilde{\beta}_{jk}^2 \tau^2 \le c^2$.

## Main declarations

* `Papers.arxiv_2507_09740.IsDynamicalTrajectory`: continuous-time trajectory
  satisfying $\dot{\bm{x}}(t) = f(\bm{x}(t), \boldsymbol{\xi})$.
* `Papers.arxiv_2507_09740.symbolicVectorField`: symbolic regression vector field
  $\underline{\bm{\lambda}}\,\Theta(\bm{x})$.
* `Papers.arxiv_2507_09740.symbolicTimeMatrix`: multi-time-step symbolic evaluation
  matrix $\underline{\bm{\lambda}}\,\Theta(\bm{X})$.
* `Papers.arxiv_2507_09740.activeTermSupport`: support of active physics library terms
  $\{k \mid \lambda_{jk} \neq 0\}$ for the $j$-th state variable.
* `Papers.arxiv_2507_09740.noisyIntegralTrajectory`: integrated noisy state observation
  $\bm{x}_0 + \int_{t_0}^t \underline{\bm{\lambda}}\,\Theta(\bm{x}(s))\,ds + \bm{\epsilon}$.
* `Papers.arxiv_2507_09740.pushforwardKLDiv`: push-forward Kullback--Leibler divergence
  $D_{\mathrm{KL}}(Q_* \mu_{\bm{\Lambda}} \,\|\, \mu_{\bm{Y}})$.
* `Papers.arxiv_2507_09740.posteriorUpdateDensity`: stochastic inverse posterior density
  update $\pi_{\bm{\Lambda}}(\lambda) \cdot (\pi_{\mathcal{Y}}(Q(\lambda)) / \pi_Q(Q(\lambda)))$.
* `Papers.arxiv_2507_09740.scottBandwidth` and
  `Papers.arxiv_2507_09740.gaussianTrajectoryKDE`: Scott's rule bandwidth and Gaussian
  trajectory kernel density estimator.
* `Papers.arxiv_2507_09740.spikeAndSlabPrior`: spike-and-slab prior measure
  $(1 - \beta)\delta_0 + \beta\mathcal{N}(0, c^2)$.
* `Papers.arxiv_2507_09740.regularizedHorseshoeScale`,
  `Papers.arxiv_2507_09740.regularizedHorseshoeCondLaw`,
  `Papers.arxiv_2507_09740.halfCauchyLaw`, and
  `Papers.arxiv_2507_09740.slabInverseGammaLaw`: regularized horseshoe shrinkage factor,
  conditional Gaussian prior law, and half-Cauchy and inverse-Gamma hyperpriors.

## Source correspondence

* Section 2 (`\label{Dyn-systm}`), Eq. (1) (`\label{dyn-sys}`):
  `IsDynamicalTrajectory`, `isDynamicalTrajectory_iff`.
* Section 2, Eq. (2) (`\label{symb_regress}`):
  `symbolicVectorField`, `symbolicTimeMatrix`, `symbolicTimeMatrix_eq_mul`, `activeTermSupport`,
  `symbolicVectorField_eq_sum_activeTermSupport`.
* Section 2, Eq. (3) (`\label{lib-eqn}`):
  `constBasisTerm`, `linearBasisTerm`, `sqBasisTerm`, `sinBasisTerm`, `cosBasisTerm`.
* Section 2, Eq. (4) (`\label{real-dyn-eq}`):
  `noisyIntegralTrajectory`, `noisyIntegralTrajectory_eq_add_of_isDynamicalTrajectory`,
  `gaussianNoiseLaw`, `integral_id_gaussianNoiseLaw`, `variance_id_gaussianNoiseLaw`.
* Section 2, Eq. (5) (`\label{eq:KL-objective}`):
  `pushforwardKLDiv`, `pushforwardKLDiv_eq_zero_iff`, `isMinOn_pushforwardKLDiv_of_map_eq`.
* Section 2.1 (`\label{ss:Input_var}`), Eq. (6) (`\label{eq:push-forward}`):
  `posteriorUpdateDensity`, `posteriorUpdateDensity_nonneg`,
  `posteriorUpdateDensity_eq_prior_of_eq`.
* Section 2.1, unnumbered KDE display (lines 287--296):
  `scottBandwidth`, `scottBandwidth_pos`, `tendsto_scottBandwidth_atTop`,
  `gaussianTrajectoryKDE`, `gaussianTrajectoryKDE_nonneg`, `gaussianTrajectoryKDE_pos`,
  `gaussianTrajectoryKDE_le_one`, `gaussianTrajectoryKDE_const_self`, `multistepGaussianKDE`.
* Section 2.1, Eq. (7) (line 307):
  `spikeAndSlabPrior`, `spikeAndSlabPrior_eq_smul_add`, `isProbabilityMeasure_spikeAndSlabPrior`,
  `spikeAndSlabPrior_zero`, `spikeAndSlabPrior_one`, `spikeAndSlabPrior_singleton_zero`,
  `integral_id_spikeAndSlabPrior`, `variance_id_spikeAndSlabPrior`.
* Section 2.1, Eq. (8) (lines 314--317):
  `regularizedHorseshoeScale`, `regularizedHorseshoeCondLaw`, `halfCauchyLaw`,
  `slabInverseGammaLaw`, `regularizedHorseshoeScale_sq`, `regularizedHorseshoeEffVar_eq`,
  `inv_regularizedHorseshoeEffVar`, `regularizedHorseshoeEffVar_le_slab`,
  `regularizedHorseshoeScale_sq_le_sq`, `variance_id_regularizedHorseshoeCondLaw`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_09740

/-! ### Section 2: Dynamical Systems and Symbolic Regression (Equations 1--3) -/

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^p$ is a solution of the continuous-time dynamical
system $\dot{\bm{x}}(t) = f(\bm{x}(t), \boldsymbol{\xi})$ if each coordinate $j \in \mathrm{Fin}\,p$
has time derivative $f(x(t), \xi)_j$ at every $t \in \mathbb{R}$. -/
def IsDynamicalTrajectory {p : ℕ} {ξ_ty : Type*}
    (f : (Fin p → ℝ) → ξ_ty → (Fin p → ℝ)) (ξ : ξ_ty) (x : ℝ → (Fin p → ℝ)) : Prop :=
  ∀ t j, HasDerivAt (fun s ↦ x s j) (f (x t) ξ j) t

/-- Definitional expansion of `IsDynamicalTrajectory`. -/
theorem isDynamicalTrajectory_def {p : ℕ} {ξ_ty : Type*}
    (f : (Fin p → ℝ) → ξ_ty → (Fin p → ℝ)) (ξ : ξ_ty) (x : ℝ → (Fin p → ℝ)) :
    IsDynamicalTrajectory f ξ x = ∀ t j, HasDerivAt (fun s ↦ x s j) (f (x t) ξ j) t :=
  rfl

@[simp, grind =]
theorem isDynamicalTrajectory_iff {p : ℕ} {ξ_ty : Type*}
    {f : (Fin p → ℝ) → ξ_ty → (Fin p → ℝ)} {ξ : ξ_ty} {x : ℝ → (Fin p → ℝ)} :
    IsDynamicalTrajectory f ξ x ↔ ∀ t j, HasDerivAt (fun s ↦ x s j) (f (x t) ξ j) t :=
  Iff.rfl

/-- The symbolic regression governing vector field $\underline{\bm{\lambda}}\,\Theta(\bm{x})$,
mapping a state vector $x \in \mathbb{R}^p$ to $\Lambda\,\Theta(x) \in \mathbb{R}^p$ for a
coefficient matrix $\Lambda \in \mathbb{R}^{p \times m}$ and candidate physics library
$\Theta : \mathbb{R}^p \to \mathbb{R}^m$. -/
def symbolicVectorField {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : Fin p → ℝ) : Fin p → ℝ :=
  Λ.mulVec (Θ x)

/-- Definitional expansion of `symbolicVectorField`. -/
theorem symbolicVectorField_def {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ)) (x : Fin p → ℝ) :
    symbolicVectorField Λ Θ x = Λ.mulVec (Θ x) :=
  rfl

@[simp, grind =]
theorem symbolicVectorField_apply {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : Fin p → ℝ) (j : Fin p) :
    symbolicVectorField Λ Θ x j = ∑ k : Fin m, Λ j k * Θ x k :=
  rfl

/-- The symbolic vector field is additive in the coefficient matrix $\Lambda$. -/
theorem symbolicVectorField_add_left {p m : ℕ}
    (Λ₁ Λ₂ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ)) (x : Fin p → ℝ) :
    symbolicVectorField (Λ₁ + Λ₂) Θ x =
      symbolicVectorField Λ₁ Θ x + symbolicVectorField Λ₂ Θ x := by
  simp [symbolicVectorField_def, Matrix.add_mulVec]

/-- The symbolic vector field is homogeneous in the coefficient matrix $\Lambda$. -/
theorem symbolicVectorField_smul_left {p m : ℕ}
    (a : ℝ) (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ)) (x : Fin p → ℝ) :
    symbolicVectorField (a • Λ) Θ x = a • symbolicVectorField Λ Θ x := by
  simp [symbolicVectorField_def, Matrix.smul_mulVec]

@[simp]
theorem symbolicVectorField_zero_left {p m : ℕ}
    (Θ : (Fin p → ℝ) → (Fin m → ℝ)) (x : Fin p → ℝ) :
    symbolicVectorField (0 : Matrix (Fin p) (Fin m) ℝ) Θ x = 0 := by
  simp [symbolicVectorField_def]

/-- The multi-time-step symbolic derivative matrix $\dot{\bm{X}} = \underline{\bm{\lambda}}\,
\Theta(\bm{X}) \in \mathbb{R}^{p \times n}$ whose $(j, i)$-entry evaluates the $j$-th state
component of the symbolic vector field at the $i$-th observed state $X_i \in \mathbb{R}^p$. -/
def symbolicTimeMatrix {p m n : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (X : Fin n → (Fin p → ℝ)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun j i ↦ symbolicVectorField Λ Θ (X i) j

/-- Definitional expansion of `symbolicTimeMatrix`. -/
theorem symbolicTimeMatrix_def {p m n : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (X : Fin n → (Fin p → ℝ)) :
    symbolicTimeMatrix Λ Θ X = Matrix.of fun j i ↦ symbolicVectorField Λ Θ (X i) j :=
  rfl

@[simp, grind =]
theorem symbolicTimeMatrix_apply {p m n : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (X : Fin n → (Fin p → ℝ)) (j : Fin p) (i : Fin n) :
    symbolicTimeMatrix Λ Θ X j i = ∑ k : Fin m, Λ j k * Θ (X i) k :=
  rfl

/-- Matrix factorization $\dot{\bm{X}} = \underline{\bm{\lambda}}\,\Theta(\bm{X})$ across $n$
observation times: the multi-step symbolic derivative matrix equals the matrix product of
$\Lambda \in \mathbb{R}^{p \times m}$ with the $m \times n$ library evaluation matrix
$(k, i) \mapsto \Theta(X_i)_k$. -/
theorem symbolicTimeMatrix_eq_mul {p m n : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (X : Fin n → (Fin p → ℝ)) :
    symbolicTimeMatrix Λ Θ X = Λ * Matrix.of (fun k i ↦ Θ (X i) k) := by
  ext j i
  simp [Matrix.mul_apply]

/-- The support $\{k \in \mathrm{Fin}\,m \mid \Lambda_{j, k} \neq 0\}$ of active physics library
terms in the governing equation for the $j$-th state variable. -/
def activeTermSupport {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (j : Fin p) : Finset (Fin m) :=
  Finset.univ.filter (fun k ↦ Λ j k ≠ 0)

/-- Definitional expansion of `activeTermSupport`. -/
theorem activeTermSupport_def {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (j : Fin p) :
    activeTermSupport Λ j = Finset.univ.filter (fun k ↦ Λ j k ≠ 0) :=
  rfl

@[simp, grind =]
theorem mem_activeTermSupport_iff {p m : ℕ}
    {Λ : Matrix (Fin p) (Fin m) ℝ} {j : Fin p} {k : Fin m} :
    k ∈ activeTermSupport Λ j ↔ Λ j k ≠ 0 := by
  simp [activeTermSupport]

/-- Inactive physics library terms ($\Lambda_{j, k} = 0$) drop out of the governing dynamics: the
$j$-th component of `symbolicVectorField` is the sum over `activeTermSupport Λ j`. -/
theorem symbolicVectorField_eq_sum_activeTermSupport {p m : ℕ}
    (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : Fin p → ℝ) (j : Fin p) :
    symbolicVectorField Λ Θ x j =
      ∑ k ∈ activeTermSupport Λ j, Λ j k * Θ x k := by
  rw [symbolicVectorField_apply, activeTermSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rfl
  · push Not at hk
    simp [hk]

/-- The constant candidate basis term $\bm{1}(x) = 1$ in the physics library $\Theta(\bm{X})$. -/
def constBasisTerm {p : ℕ} (_x : Fin p → ℝ) : ℝ := 1

/-- Definitional expansion of `constBasisTerm`. -/
theorem constBasisTerm_def {p : ℕ} (x : Fin p → ℝ) : constBasisTerm x = 1 := rfl

@[simp, grind =]
theorem constBasisTerm_apply {p : ℕ} (x : Fin p → ℝ) : constBasisTerm x = 1 := rfl

/-- The $j$-th linear coordinate basis term $x \mapsto x_j$ in the physics library
$\Theta(\bm{X})$. -/
def linearBasisTerm {p : ℕ} (j : Fin p) (x : Fin p → ℝ) : ℝ := x j

/-- Definitional expansion of `linearBasisTerm`. -/
theorem linearBasisTerm_def {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    linearBasisTerm j x = x j :=
  rfl

@[simp, grind =]
theorem linearBasisTerm_apply {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    linearBasisTerm j x = x j :=
  rfl

/-- The $j$-th quadratic coordinate basis term $x \mapsto x_j^2$ in the physics library
$\Theta(\bm{X})$. -/
def sqBasisTerm {p : ℕ} (j : Fin p) (x : Fin p → ℝ) : ℝ := (x j) ^ 2

/-- Definitional expansion of `sqBasisTerm`. -/
theorem sqBasisTerm_def {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    sqBasisTerm j x = (x j) ^ 2 :=
  rfl

@[simp, grind =]
theorem sqBasisTerm_apply {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    sqBasisTerm j x = (x j) ^ 2 :=
  rfl

/-- The $j$-th sine trigonometric basis term $x \mapsto \sin(x_j)$ in the physics library
$\Theta(\bm{X})$. -/
def sinBasisTerm {p : ℕ} (j : Fin p) (x : Fin p → ℝ) : ℝ := Real.sin (x j)

/-- Definitional expansion of `sinBasisTerm`. -/
theorem sinBasisTerm_def {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    sinBasisTerm j x = Real.sin (x j) :=
  rfl

@[simp, grind =]
theorem sinBasisTerm_apply {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    sinBasisTerm j x = Real.sin (x j) :=
  rfl

/-- The $j$-th cosine trigonometric basis term $x \mapsto \cos(x_j)$ in the physics library
$\Theta(\bm{X})$. -/
def cosBasisTerm {p : ℕ} (j : Fin p) (x : Fin p → ℝ) : ℝ := Real.cos (x j)

/-- Definitional expansion of `cosBasisTerm`. -/
theorem cosBasisTerm_def {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    cosBasisTerm j x = Real.cos (x j) :=
  rfl

@[simp, grind =]
theorem cosBasisTerm_apply {p : ℕ} (j : Fin p) (x : Fin p → ℝ) :
    cosBasisTerm j x = Real.cos (x j) :=
  rfl

/-! ### Section 2: Noisy Integral Data-Generating Process and KL Objective (Equations 4--5) -/

/-- The integrated noisy data-generating process
$Y_j(t) = x_{0, j} + \int_{t_0}^t (\underline{\bm{\lambda}}\,\Theta(\bm{x}(s)))_j\,ds +
\epsilon_j$ with initial state $x_0 \in \mathbb{R}^p$ at time $t_0$ and additive measurement noise
$\epsilon \in \mathbb{R}^p$. -/
def noisyIntegralTrajectory {p m : ℕ}
    (x₀ : Fin p → ℝ) (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : ℝ → (Fin p → ℝ)) (t₀ t : ℝ) (ε : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ x₀ j + (∫ s in t₀..t, symbolicVectorField Λ Θ (x s) j) + ε j

/-- Definitional expansion of `noisyIntegralTrajectory`. -/
theorem noisyIntegralTrajectory_def {p m : ℕ}
    (x₀ : Fin p → ℝ) (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : ℝ → (Fin p → ℝ)) (t₀ t : ℝ) (ε : Fin p → ℝ) :
    noisyIntegralTrajectory x₀ Λ Θ x t₀ t ε =
      fun j ↦ x₀ j + (∫ s in t₀..t, symbolicVectorField Λ Θ (x s) j) + ε j :=
  rfl

@[simp, grind =]
theorem noisyIntegralTrajectory_apply {p m : ℕ}
    (x₀ : Fin p → ℝ) (Λ : Matrix (Fin p) (Fin m) ℝ) (Θ : (Fin p → ℝ) → (Fin m → ℝ))
    (x : ℝ → (Fin p → ℝ)) (t₀ t : ℝ) (ε : Fin p → ℝ) (j : Fin p) :
    noisyIntegralTrajectory x₀ Λ Θ x t₀ t ε j =
      x₀ j + (∫ s in t₀..t, symbolicVectorField Λ Θ (x s) j) + ε j :=
  rfl

/-- Along any solution $x$ of the symbolic dynamical system
$\dot{\bm{x}}(s) = \underline{\bm{\lambda}}\,\Theta(\bm{x}(s))$ with initial condition
$x(t_0) = x_0$ and continuous symbolic vector field along $x$, the integrated noisy data-generating
process evaluates to the state plus noise $x(t) + \epsilon$ by the Fundamental Theorem of
Calculus. -/
theorem noisyIntegralTrajectory_eq_add_of_isDynamicalTrajectory {p m : ℕ}
    {x₀ : Fin p → ℝ} {Λ : Matrix (Fin p) (Fin m) ℝ} {Θ : (Fin p → ℝ) → (Fin m → ℝ)}
    {x : ℝ → (Fin p → ℝ)} {t₀ : ℝ} (t : ℝ) (ε : Fin p → ℝ)
    (hx : IsDynamicalTrajectory (fun u Λ' ↦ symbolicVectorField Λ' Θ u) Λ x)
    (hx₀ : x t₀ = x₀)
    (hcont : ∀ j, Continuous (fun s ↦ symbolicVectorField Λ Θ (x s) j)) :
    noisyIntegralTrajectory x₀ Λ Θ x t₀ t ε = x t + ε := by
  ext j
  rw [noisyIntegralTrajectory_apply, Pi.add_apply]
  have hint : IntervalIntegrable (fun s ↦ symbolicVectorField Λ Θ (x s) j) volume t₀ t :=
    (hcont j).intervalIntegrable t₀ t
  have hftc : ∫ s in t₀..t, symbolicVectorField Λ Θ (x s) j = x t j - x t₀ j :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx s j) hint
  rw [hftc, hx₀]
  ring

/-- The univariate additive zero-mean Gaussian measurement noise distribution
$\mathcal{N}(0, \sigma^2)$ with standard deviation parameter $\sigma \in \mathbb{R}$. -/
def gaussianNoiseLaw (σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ))

/-- Definitional expansion of `gaussianNoiseLaw`. -/
theorem gaussianNoiseLaw_def (σ : ℝ) :
    gaussianNoiseLaw σ = ProbabilityTheory.gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)) :=
  rfl

/-- The Gaussian measurement noise law $\mathcal{N}(0, \sigma^2)$ is a probability measure. -/
instance isProbabilityMeasure_gaussianNoiseLaw (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseLaw σ) := by
  rw [gaussianNoiseLaw_def]
  infer_instance

/-- The Gaussian measurement noise law $\mathcal{N}(0, \sigma^2)$ has zero mean. -/
@[simp]
theorem integral_id_gaussianNoiseLaw (σ : ℝ) :
    ∫ x, x ∂(gaussianNoiseLaw σ) = 0 := by
  simp [gaussianNoiseLaw_def]

/-- The Gaussian measurement noise law $\mathcal{N}(0, \sigma^2)$ has variance $\sigma^2$. -/
@[simp]
theorem variance_id_gaussianNoiseLaw (σ : ℝ) :
    ProbabilityTheory.variance id (gaussianNoiseLaw σ) = σ ^ 2 := by
  simp [gaussianNoiseLaw_def]

/-- The Kullback--Leibler divergence objective
$D_{\mathrm{KL}}(\mu_{\widehat{\bm{Y}}} \,\|\, \mu_{\bm{Y}}) =
D_{\mathrm{KL}}(Q_* \mu_{\bm{\Lambda}} \,\|\, \mu_{\bm{Y}})$ between the push-forward
$\mu_{\widehat{\bm{Y}}} = \mu_{\bm{\Lambda}}.\mathrm{map}\,Q$ of a candidate coefficient measure
$\mu_{\bm{\Lambda}}$ through the forward data-generating map $Q$ and the observed data measure
$\mu_{\bm{Y}}$. -/
def pushforwardKLDiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : α → β) (μ_Y : Measure β) (μ_Λ : Measure α) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ_Λ.map Q) μ_Y

/-- Definitional expansion of `pushforwardKLDiv`. -/
theorem pushforwardKLDiv_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : α → β) (μ_Y : Measure β) (μ_Λ : Measure α) :
    pushforwardKLDiv Q μ_Y μ_Λ = InformationTheory.klDiv (μ_Λ.map Q) μ_Y :=
  rfl

@[simp, grind =]
theorem pushforwardKLDiv_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : α → β) (μ_Y : Measure β) (μ_Λ : Measure α) :
    pushforwardKLDiv Q μ_Y μ_Λ = InformationTheory.klDiv (μ_Λ.map Q) μ_Y :=
  rfl

/-- By Converse Gibbs' inequality, for finite measures $\mu_{\bm{\Lambda}}$ and $\mu_{\bm{Y}}$,
the push-forward Kullback--Leibler divergence vanishes if and only if the push-forward measure
$\mu_{\bm{\Lambda}}.\mathrm{map}\,Q$ matches the observed data distribution $\mu_{\bm{Y}}$. -/
theorem pushforwardKLDiv_eq_zero_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Q : α → β} {μ_Y : Measure β} {μ_Λ : Measure α}
    [IsFiniteMeasure μ_Λ] [IsFiniteMeasure μ_Y] :
    pushforwardKLDiv Q μ_Y μ_Λ = 0 ↔ μ_Λ.map Q = μ_Y := by
  let _ : IsFiniteMeasure (μ_Λ.map Q) := Measure.isFiniteMeasure_map μ_Λ Q
  rw [pushforwardKLDiv_def, InformationTheory.klDiv_eq_zero_iff]

/-- Any coefficient measure $\mu_{\bm{\Lambda}}^*$ whose push-forward matches a $\sigma$-finite data
distribution $\mu_{\bm{Y}}$ achieves zero Kullback--Leibler divergence and is a global minimizer of
`pushforwardKLDiv Q μ_Y` over all measures on $\alpha$. -/
theorem isMinOn_pushforwardKLDiv_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Q : α → β} {μ_Y : Measure β} {μ_Λ : Measure α} [SigmaFinite μ_Y]
    (hmap : μ_Λ.map Q = μ_Y) :
    IsMinOn (pushforwardKLDiv Q μ_Y) Set.univ μ_Λ := by
  intro ν _
  simp [hmap]

/-! ### Section 2.1: Stochastic Inverse Posterior Density and Gaussian Trajectory KDE -/

/-- The stochastic inverse posterior density update formula (after Butler et al.):
$\pi_{\bm{\Lambda}}(\lambda \mid \underline{\bm{Y}}) =
\pi_{\bm{\Lambda}}(\lambda) \cdot \frac{\pi_{\mathcal{Y}}(Q(\lambda))}{\pi_Q(Q(\lambda))}$,
reweighting the prior density $\pi_{\bm{\Lambda}}$ by the ratio of the observed data likelihood
density $\pi_{\mathcal{Y}}$ to the prior push-forward density $\pi_Q$ at $Q(\lambda)$. -/
def posteriorUpdateDensity {α β : Type*}
    (Q : α → β) (π_Λ : α → ℝ) (π_Y π_Q : β → ℝ) (lam : α) : ℝ :=
  π_Λ lam * (π_Y (Q lam) / π_Q (Q lam))

/-- Definitional expansion of `posteriorUpdateDensity`. -/
theorem posteriorUpdateDensity_def {α β : Type*}
    (Q : α → β) (π_Λ : α → ℝ) (π_Y π_Q : β → ℝ) (lam : α) :
    posteriorUpdateDensity Q π_Λ π_Y π_Q lam = π_Λ lam * (π_Y (Q lam) / π_Q (Q lam)) :=
  rfl

@[simp, grind =]
theorem posteriorUpdateDensity_apply {α β : Type*}
    (Q : α → β) (π_Λ : α → ℝ) (π_Y π_Q : β → ℝ) (lam : α) :
    posteriorUpdateDensity Q π_Λ π_Y π_Q lam = π_Λ lam * (π_Y (Q lam) / π_Q (Q lam)) :=
  rfl

/-- The stochastic inverse posterior update density is nonnegative whenever the prior, data
likelihood, and push-forward densities are nonnegative at $\lambda$ and $Q(\lambda)$. -/
theorem posteriorUpdateDensity_nonneg {α β : Type*}
    {Q : α → β} {π_Λ : α → ℝ} {π_Y π_Q : β → ℝ} {lam : α}
    (hΛ : 0 ≤ π_Λ lam) (hY : 0 ≤ π_Y (Q lam)) (hQ : 0 ≤ π_Q (Q lam)) :
    0 ≤ posteriorUpdateDensity Q π_Λ π_Y π_Q lam := by
  rw [posteriorUpdateDensity_def]
  positivity

/-- When the prior push-forward density at $Q(\lambda)$ already matches the observed data
likelihood density ($\pi_{\mathcal{Y}}(Q(\lambda)) = \pi_Q(Q(\lambda)) \neq 0$), the posterior
density at $\lambda$ equals the prior density $\pi_{\bm{\Lambda}}(\lambda)$. -/
theorem posteriorUpdateDensity_eq_prior_of_eq {α β : Type*}
    {Q : α → β} {π_Λ : α → ℝ} {π_Y π_Q : β → ℝ} {lam : α}
    (heq : π_Y (Q lam) = π_Q (Q lam)) (hne : π_Q (Q lam) ≠ 0) :
    posteriorUpdateDensity Q π_Λ π_Y π_Q lam = π_Λ lam := by
  rw [posteriorUpdateDensity_def, heq, div_self hne, mul_one]

/-- Scott's rule-of-thumb bandwidth $h = c\,r^{-1/(n+4)}$ for a sample of $r$ trajectories observed
at $n$ time points with positive proportionality scale $c$. -/
def scottBandwidth (c : ℝ) (r n : ℕ) : ℝ :=
  c * (r : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) + 4))

/-- Definitional expansion of `scottBandwidth`. -/
theorem scottBandwidth_def (c : ℝ) (r n : ℕ) :
    scottBandwidth c r n = c * (r : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) + 4)) :=
  rfl

@[simp, grind =]
theorem scottBandwidth_apply (c : ℝ) (r n : ℕ) :
    scottBandwidth c r n = c * (r : ℝ) ^ (-(1 : ℝ) / ((n : ℝ) + 4)) :=
  rfl

/-- Scott's rule-of-thumb bandwidth is strictly positive for $c > 0$ and a positive number of sample
paths $r > 0$. -/
theorem scottBandwidth_pos {c : ℝ} {r : ℕ} (n : ℕ) (hc : 0 < c) (hr : 0 < r) :
    0 < scottBandwidth c r n := by
  rw [scottBandwidth_def]
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  positivity

/-- As the number of sample paths $r \to \infty$, Scott's rule-of-thumb bandwidth
$h = c\,r^{-1/(n+4)}$ converges to $0$. -/
theorem tendsto_scottBandwidth_atTop (c : ℝ) (n : ℕ) :
    Tendsto (fun r : ℕ ↦ scottBandwidth c r n) atTop (𝓝 0) := by
  rw [← mul_zero c]
  refine Tendsto.const_mul c ?_
  have hexp : -(1 : ℝ) / ((n : ℝ) + 4) < 0 :=
    div_neg_of_neg_of_pos neg_one_lt_zero (by positivity)
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop |>.congr
    fun r ↦ by simp

/-- The unnormalized Gaussian kernel density estimator
$\widehat{\pi}_{\mathcal{Y}}(\hat{y} \mid Y) = \frac{1}{r}\sum_{i=1}^r
\exp\!\left(-\frac{(Y_i - \hat{y})^2}{2h}\right)$ for a state variable across $r$ sample paths with
bandwidth parameter $h$. -/
def gaussianTrajectoryKDE {r : ℕ} (h : ℝ) (Y : Fin r → ℝ) (y_hat : ℝ) : ℝ :=
  ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-((Y i - y_hat) ^ 2) / (2 * h))

/-- Definitional expansion of `gaussianTrajectoryKDE`. -/
theorem gaussianTrajectoryKDE_def {r : ℕ} (h : ℝ) (Y : Fin r → ℝ) (y_hat : ℝ) :
    gaussianTrajectoryKDE h Y y_hat =
      ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-((Y i - y_hat) ^ 2) / (2 * h)) :=
  rfl

/-- The Gaussian trajectory kernel density estimator is always nonnegative. -/
theorem gaussianTrajectoryKDE_nonneg {r : ℕ} (h : ℝ) (Y : Fin r → ℝ) (y_hat : ℝ) :
    0 ≤ gaussianTrajectoryKDE h Y y_hat := by
  rw [gaussianTrajectoryKDE_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)

/-- For a nonempty ensemble of sample paths ($r > 0$), the Gaussian trajectory kernel density
estimator is strictly positive. -/
theorem gaussianTrajectoryKDE_pos {r : ℕ} (hr : 0 < r) (h : ℝ) (Y : Fin r → ℝ) (y_hat : ℝ) :
    0 < gaussianTrajectoryKDE h Y y_hat := by
  rw [gaussianTrajectoryKDE_def]
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hr)) ?_
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- For positive bandwidth $h > 0$, the unnormalized Gaussian trajectory kernel density estimator
is bounded above by $1$. -/
theorem gaussianTrajectoryKDE_le_one {r : ℕ} {h : ℝ} (hh : 0 < h) (Y : Fin r → ℝ) (y_hat : ℝ) :
    gaussianTrajectoryKDE h Y y_hat ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gaussianTrajectoryKDE_def]
  · rw [gaussianTrajectoryKDE_def]
    have hsum : ∑ i : Fin r, Real.exp (-((Y i - y_hat) ^ 2) / (2 * h)) ≤ ∑ _i : Fin r, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    calc
      ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-((Y i - y_hat) ^ 2) / (2 * h))
        ≤ ((r : ℝ))⁻¹ * ∑ _i : Fin r, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by simp [hr0]

/-- When all $r > 0$ sample paths coincide with the candidate value $\hat{y}$, the unnormalized
Gaussian trajectory kernel density estimator attains its maximum value $1$. -/
theorem gaussianTrajectoryKDE_const_self {r : ℕ} (hr : 0 < r) (h : ℝ)
    {Y : Fin r → ℝ} {y_hat : ℝ} (hY : ∀ i, Y i = y_hat) :
    gaussianTrajectoryKDE h Y y_hat = 1 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [gaussianTrajectoryKDE_def]
  simp [hY, hr0]

/-- The multi-step Gaussian trajectory kernel density estimator
$\frac{1}{r}\sum_{i=1}^r \exp\!\left(-\frac{\sum_{k=1}^n (Y_{i, k} - \hat{y}_k)^2}{2h}\right)$
for $n$-step sample trajectories $Y_i \in \mathbb{R}^n$. -/
def multistepGaussianKDE {r n : ℕ} (h : ℝ) (Y : Fin r → Fin n → ℝ) (y_hat : Fin n → ℝ) : ℝ :=
  ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-(∑ k : Fin n, (Y i k - y_hat k) ^ 2) / (2 * h))

/-- Definitional expansion of `multistepGaussianKDE`. -/
theorem multistepGaussianKDE_def {r n : ℕ}
    (h : ℝ) (Y : Fin r → Fin n → ℝ) (y_hat : Fin n → ℝ) :
    multistepGaussianKDE h Y y_hat =
      ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-(∑ k : Fin n, (Y i k - y_hat k) ^ 2) / (2 * h)) :=
  rfl

/-- The multi-step Gaussian trajectory kernel density estimator is always nonnegative. -/
theorem multistepGaussianKDE_nonneg {r n : ℕ}
    (h : ℝ) (Y : Fin r → Fin n → ℝ) (y_hat : Fin n → ℝ) :
    0 ≤ multistepGaussianKDE h Y y_hat := by
  rw [multistepGaussianKDE_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)

/-- For positive bandwidth $h > 0$, the multi-step Gaussian trajectory kernel density estimator is
bounded above by $1$. -/
theorem multistepGaussianKDE_le_one {r n : ℕ} {h : ℝ} (hh : 0 < h)
    (Y : Fin r → Fin n → ℝ) (y_hat : Fin n → ℝ) :
    multistepGaussianKDE h Y y_hat ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [multistepGaussianKDE_def]
  · rw [multistepGaussianKDE_def]
    have hsum :
        ∑ i : Fin r, Real.exp (-(∑ k : Fin n, (Y i k - y_hat k) ^ 2) / (2 * h)) ≤
          ∑ _i : Fin r, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.exp_le_one_iff]
      have hsq : 0 ≤ ∑ k : Fin n, (Y i k - y_hat k) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) (by positivity)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    calc
      ((r : ℝ))⁻¹ * ∑ i : Fin r, Real.exp (-(∑ k : Fin n, (Y i k - y_hat k) ^ 2) / (2 * h))
        ≤ ((r : ℝ))⁻¹ * ∑ _i : Fin r, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by simp [hr0]

/-- When all $r > 0$ multi-step sample trajectories coincide with $\hat{y}$, the multi-step
Gaussian trajectory kernel density estimator equals $1$. -/
theorem multistepGaussianKDE_const_self {r n : ℕ} (hr : 0 < r) (h : ℝ)
    {Y : Fin r → Fin n → ℝ} {y_hat : Fin n → ℝ} (hY : ∀ i, Y i = y_hat) :
    multistepGaussianKDE h Y y_hat = 1 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [multistepGaussianKDE_def]
  simp [hY, hr0]

/-! ### Section 2.1: Spike-and-Slab Sparsity Prior (Equation 7) -/

/-- The spike-and-slab sparsity-promoting prior law
$\beta\,\mathcal{N}(0, c^2) + (1 - \beta)\,\delta_0$ on a physics coefficient $\lambda_{jk}$,
constructed as the atom mixture of the centered Gaussian slab $\mathcal{N}(0, c^2)$ with a Dirac
spike at $0$ of weight $1 - \beta$ (so that $\beta \in [0, 1]$ is the slab inclusion weight). -/
def spikeAndSlabPrior (c : ℝ) (β : unitInterval) : Measure ℝ :=
  (ProbabilityTheory.gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c))).atomMixture 0
    (unitInterval.symm β)

/-- Definitional expansion of `spikeAndSlabPrior`. -/
theorem spikeAndSlabPrior_def (c : ℝ) (β : unitInterval) :
    spikeAndSlabPrior c β =
      (ProbabilityTheory.gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c))).atomMixture 0
        (unitInterval.symm β) :=
  rfl

/-- Explicit measure decomposition of the spike-and-slab prior as the convex combination
$(1 - \beta)\,\delta_0 + \beta\,\mathcal{N}(0, c^2)$. -/
theorem spikeAndSlabPrior_eq_smul_add (c : ℝ) (β : unitInterval) :
    spikeAndSlabPrior c β =
      ENNReal.ofReal (1 - (β : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal (β : ℝ) •
          ProbabilityTheory.gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c)) := by
  rw [spikeAndSlabPrior_def, Measure.atomMixture_def]
  simp [unitInterval.coe_symm_eq]

/-- The spike-and-slab prior is a probability measure for every slab scale $c \in \mathbb{R}$ and
inclusion weight $\beta \in [0, 1]$. -/
instance isProbabilityMeasure_spikeAndSlabPrior (c : ℝ) (β : unitInterval) :
    IsProbabilityMeasure (spikeAndSlabPrior c β) := by
  rw [spikeAndSlabPrior_def]
  infer_instance

/-- When the indicator weight is $\beta = 0$, the spike-and-slab prior collapses to the pure Dirac
spike $\delta_0$ at zero. -/
@[simp]
theorem spikeAndSlabPrior_zero (c : ℝ) :
    spikeAndSlabPrior c 0 = Measure.dirac 0 := by
  simp [spikeAndSlabPrior_def]

/-- When the indicator weight is $\beta = 1$, the spike-and-slab prior is the pure Gaussian slab
$\mathcal{N}(0, c^2)$. -/
@[simp]
theorem spikeAndSlabPrior_one (c : ℝ) :
    spikeAndSlabPrior c 1 = ProbabilityTheory.gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c)) := by
  simp [spikeAndSlabPrior_def]

/-- For a non-degenerate Gaussian slab ($c \neq 0$), the real probability mass assigned by the
spike-and-slab prior to the singleton $\{0\}$ is the exact spike weight $1 - \beta$. -/
theorem spikeAndSlabPrior_singleton_zero {c : ℝ} (hc : c ≠ 0) (β : unitInterval) :
    (spikeAndSlabPrior c β).real {0} = 1 - (β : ℝ) := by
  rw [spikeAndSlabPrior_def, Measure.atomMixture_real_singleton]
  have hv : (NNReal.mk (c ^ 2) (sq_nonneg c)) ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact pow_ne_zero 2 hc
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c))) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  simp [unitInterval.coe_symm_eq, measureReal_def]

/-- The spike-and-slab prior has zero mean for every slab scale $c$ and inclusion weight
$\beta \in [0, 1]$. -/
@[simp]
theorem integral_id_spikeAndSlabPrior (c : ℝ) (β : unitInterval) :
    ∫ x, x ∂(spikeAndSlabPrior c β) = 0 := by
  rw [spikeAndSlabPrior_def,
    Measure.integral_id_atomMixture _ _ _
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)]
  simp

/-- The variance of a coefficient drawn from the spike-and-slab prior
$\beta\,\mathcal{N}(0, c^2) + (1 - \beta)\,\delta_0$ equals $\beta\,c^2$. -/
@[simp]
theorem variance_id_spikeAndSlabPrior (c : ℝ) (β : unitInterval) :
    ProbabilityTheory.variance id (spikeAndSlabPrior c β) = (β : ℝ) * c ^ 2 := by
  rw [spikeAndSlabPrior_def,
    Measure.variance_id_atomMixture _ _ _ (ProbabilityTheory.memLp_id_gaussianReal 2)]
  simp [unitInterval.coe_symm_eq]

/-! ### Section 2.1: Regularized Horseshoe Sparsity Prior (Equation 8) -/

/-- The regularized local shrinkage scale
$\tilde{\beta}_{jk} = \frac{\beta_{jk}\,c}{\sqrt{c^2 + \tau^2 \beta_{jk}^2}}$ of the regularized
horseshoe prior, with slab scale $c$, global shrinkage parameter $\tau$, and local shrinkage
parameter $\beta$. -/
def regularizedHorseshoeScale (c τ β : ℝ) : ℝ :=
  (β * c) / √(c ^ 2 + τ ^ 2 * β ^ 2)

/-- Definitional expansion of `regularizedHorseshoeScale`. -/
theorem regularizedHorseshoeScale_def (c τ β : ℝ) :
    regularizedHorseshoeScale c τ β = (β * c) / √(c ^ 2 + τ ^ 2 * β ^ 2) :=
  rfl

/-- The conditional Gaussian law
$\lambda_{jk} \mid \tilde{\beta}_{jk}, \tau \sim \mathcal{N}(0, \tilde{\beta}_{jk}^2 \tau^2)$
of a physics coefficient under the regularized horseshoe prior. -/
def regularizedHorseshoeCondLaw (c τ β : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0
    (.mk ((regularizedHorseshoeScale c τ β * τ) ^ 2) (sq_nonneg _))

/-- Definitional expansion of `regularizedHorseshoeCondLaw`. -/
theorem regularizedHorseshoeCondLaw_def (c τ β : ℝ) :
    regularizedHorseshoeCondLaw c τ β =
      ProbabilityTheory.gaussianReal 0
        (.mk ((regularizedHorseshoeScale c τ β * τ) ^ 2) (sq_nonneg _)) :=
  rfl

/-- The conditional Gaussian prior law of the regularized horseshoe is a probability measure. -/
instance isProbabilityMeasure_regularizedHorseshoeCondLaw (c τ β : ℝ) :
    IsProbabilityMeasure (regularizedHorseshoeCondLaw c τ β) := by
  rw [regularizedHorseshoeCondLaw_def]
  infer_instance

/-- The half-Cauchy hyperprior $\mathrm{C}^+(0, s)$ on the positive half-line with scale parameter
$s$, governing the local shrinkage parameters $\beta_{jk} \sim \mathrm{C}^+(0, 1)$ and the global
shrinkage parameter $\tau \sim \mathrm{C}^+(0, \tau_0)$ in the regularized horseshoe prior. -/
def halfCauchyLaw (s : ℝ) : Measure ℝ :=
  TauCeti.Probability.halfStudentTMeasure 1 s

/-- Definitional expansion of `halfCauchyLaw`. -/
theorem halfCauchyLaw_def (s : ℝ) :
    halfCauchyLaw s = TauCeti.Probability.halfStudentTMeasure 1 s :=
  rfl

/-- For positive scale $s > 0$, the half-Cauchy hyperprior $\mathrm{C}^+(0, s)$ is a probability
measure. -/
theorem isProbabilityMeasure_halfCauchyLaw {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (halfCauchyLaw s) := by
  rw [halfCauchyLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_halfStudentTMeasure zero_lt_one hs

/-- The inverse-Gamma slab variance hyperprior
$c^2 \sim \mathrm{Inv\text{-}Gamma}(\nu / 2, \nu s^2 / 2)$ with degrees of freedom $\nu$ and scale
parameter $s$ in the regularized horseshoe prior. -/
def slabInverseGammaLaw (ν s : ℝ) : Measure ℝ :=
  TauCeti.Probability.inverseGammaMeasure (ν / 2) (ν * s ^ 2 / 2)

/-- Definitional expansion of `slabInverseGammaLaw`. -/
theorem slabInverseGammaLaw_def (ν s : ℝ) :
    slabInverseGammaLaw ν s = TauCeti.Probability.inverseGammaMeasure (ν / 2) (ν * s ^ 2 / 2) :=
  rfl

/-- For positive shape and scale parameters $\nu > 0$ and $s > 0$, the slab inverse-Gamma hyperprior
$\mathrm{Inv\text{-}Gamma}(\nu / 2, \nu s^2 / 2)$ is a probability measure. -/
theorem isProbabilityMeasure_slabInverseGammaLaw {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    IsProbabilityMeasure (slabInverseGammaLaw ν s) := by
  rw [slabInverseGammaLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure
    (half_pos hν) (by positivity)

/-- When the local shrinkage parameter vanishes ($\beta = 0$), the regularized horseshoe scale
$\tilde{\beta}$ vanishes. -/
@[simp]
theorem regularizedHorseshoeScale_zero_right (c τ : ℝ) :
    regularizedHorseshoeScale c τ 0 = 0 := by
  simp [regularizedHorseshoeScale_def]

/-- When the slab scale vanishes ($c = 0$), the regularized horseshoe scale $\tilde{\beta}$
vanishes. -/
@[simp]
theorem regularizedHorseshoeScale_zero_left (τ β : ℝ) :
    regularizedHorseshoeScale 0 τ β = 0 := by
  simp [regularizedHorseshoeScale_def]

/-- The squared regularized horseshoe scale equals
$\tilde{\beta}_{jk}^2 = \frac{(\beta_{jk} c)^2}{c^2 + \tau^2 \beta_{jk}^2}$. -/
theorem regularizedHorseshoeScale_sq (c τ β : ℝ) :
    (regularizedHorseshoeScale c τ β) ^ 2 = (β * c) ^ 2 / (c ^ 2 + τ ^ 2 * β ^ 2) := by
  rw [regularizedHorseshoeScale_def, div_pow, Real.sq_sqrt (by positivity)]

/-- The effective conditional prior variance $\tilde{\beta}_{jk}^2 \tau^2$ of the regularized
horseshoe prior equals $\frac{c^2 \tau^2 \beta_{jk}^2}{c^2 + \tau^2 \beta_{jk}^2}$. -/
theorem regularizedHorseshoeEffVar_eq (c τ β : ℝ) :
    (regularizedHorseshoeScale c τ β * τ) ^ 2 =
      (c ^ 2 * τ ^ 2 * β ^ 2) / (c ^ 2 + τ ^ 2 * β ^ 2) := by
  rw [mul_pow, regularizedHorseshoeScale_sq]
  ring

/-- Harmonic precision decomposition of the regularized horseshoe effective variance: for nonzero
$c, \tau, \beta$, the inverse effective variance satisfies
$(\tilde{\beta}_{jk}^2 \tau^2)^{-1} = (c^2)^{-1} + (\tau^2 \beta_{jk}^2)^{-1}$. -/
theorem inv_regularizedHorseshoeEffVar {c τ β : ℝ}
    (hc : c ≠ 0) (hτ : τ ≠ 0) (hβ : β ≠ 0) :
    ((regularizedHorseshoeScale c τ β * τ) ^ 2)⁻¹ = (c ^ 2)⁻¹ + (τ ^ 2 * β ^ 2)⁻¹ := by
  rw [regularizedHorseshoeEffVar_eq, inv_div]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hτβ2 : τ ^ 2 * β ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ) (pow_ne_zero 2 hβ)
  field_simp
  ring

/-- Slab regularization bound: the effective prior variance $\tilde{\beta}_{jk}^2 \tau^2$ of the
regularized horseshoe never exceeds the slab variance $c^2$. -/
theorem regularizedHorseshoeEffVar_le_slab (c τ β : ℝ) :
    (regularizedHorseshoeScale c τ β * τ) ^ 2 ≤ c ^ 2 := by
  rw [regularizedHorseshoeEffVar_eq]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ c ^ 2 + τ ^ 2 * β ^ 2) with hden | hden
  · have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg (τ * β)]
    simp [hc2]
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg c]

/-- Shrinkage bound: the squared regularized local scale $\tilde{\beta}_{jk}^2$ never exceeds the
unregularized squared local scale $\beta_{jk}^2$. -/
theorem regularizedHorseshoeScale_sq_le_sq (c τ β : ℝ) :
    (regularizedHorseshoeScale c τ β) ^ 2 ≤ β ^ 2 := by
  rw [regularizedHorseshoeScale_sq]
  rcases eq_or_lt_of_le (by positivity : 0 ≤ c ^ 2 + τ ^ 2 * β ^ 2) with hden | hden
  · have hsum : c ^ 2 + τ ^ 2 * β ^ 2 = 0 := hden.symm
    simp [hsum, sq_nonneg β]
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (τ * β ^ 2)]

/-- The conditional Gaussian law of the regularized horseshoe prior has mean zero. -/
@[simp]
theorem integral_id_regularizedHorseshoeCondLaw (c τ β : ℝ) :
    ∫ x, x ∂(regularizedHorseshoeCondLaw c τ β) = 0 := by
  simp [regularizedHorseshoeCondLaw_def]

/-- The variance of a physics coefficient under the conditional regularized horseshoe law
$\mathcal{N}(0, \tilde{\beta}_{jk}^2 \tau^2)$ equals
$\frac{c^2 \tau^2 \beta_{jk}^2}{c^2 + \tau^2 \beta_{jk}^2}$. -/
theorem variance_id_regularizedHorseshoeCondLaw (c τ β : ℝ) :
    ProbabilityTheory.variance id (regularizedHorseshoeCondLaw c τ β) =
      (c ^ 2 * τ ^ 2 * β ^ 2) / (c ^ 2 + τ ^ 2 * β ^ 2) := by
  rw [regularizedHorseshoeCondLaw_def, ProbabilityTheory.variance_id_gaussianReal]
  exact regularizedHorseshoeEffVar_eq c τ β

end Papers.arxiv_2507_09740
