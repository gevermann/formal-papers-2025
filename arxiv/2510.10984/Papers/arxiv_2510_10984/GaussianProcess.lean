module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Nai-Yuan Chiang, Tucker
   Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra, "A Constrained Multi-Fidelity
   Bayesian Optimization Method", arXiv:2510.10984, https://arxiv.org/abs/2510.10984. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Gaussian Process Surrogate Models and Squared Exponential Kernel

This module formalizes under standard Lean axioms the zero-mean Gaussian process (GP) surrogate
model, posterior mean and covariance conditioning formulas under additive homoscedastic Gaussian
observation noise, exact identification with regular conditional multivariate Gaussian
distributions, and the squared exponential (SE) covariance kernel on finite-dimensional Euclidean
spaces:

1. **Symmetric positive-semidefinite kernels and Gram matrices** (`kernelGram`, `kernelCrossVec`,
   `IsPosSemidefKernel`): finite-sample Gram positive semidefiniteness over arbitrary `Finite`
   index sets via `Fintype.equivFin`, diagonal nonnegativity $0 \le k(x, x)$, and the kernel
   Cauchy–Schwarz inequality $k(x, x')^2 \le k(x, x) k(x', x')$.
2. **GP posterior mean, covariance kernel, variance, and standard deviation** (`gpNoisyCov`,
   `gpPosteriorMean`, `gpPosteriorCov`, `gpPosteriorVar`, `gpPosteriorStd`): symmetry and positive
   definiteness of the noisy observation covariance $K(x_{1:t}, x_{1:t}) + \sigma^2 I$, linearity of
   the posterior mean in observations, empty-sample reductions, Schur-complement preservation of
   `IsPosSemidefKernel` by the posterior covariance kernel $k_t(x, x')$, predictive variance
   nonnegativity and conditioning reduction $\sigma_t^2(x) \le k(x, x)$, strict variance positivity
   under nonzero observation noise when $k(x, x) > 0$, and noiseless training-site interpolation
   $\mu_t(x_i) = y_i$, $\sigma_t^2(x_i) = 0$ when $K(x_{1:t}, x_{1:t})$ is positive definite.
3. **Exact conditional multivariate Gaussian identification** (`gpJointNoisyCov`): block-covariance
   representation of $(f(q), f(x_{1:t}) + \epsilon)$, exact matching of
   `EuclideanSpace.gaussianCondMean`, `Matrix.gaussianCondCov`, and
   `EuclideanSpace.gaussianCondKernel` with `gpPosteriorMean` and `gpPosteriorCov`, and regular
   conditional distribution identification via
   `TauCeti.Probability.condDistrib_multivariateGaussian`.
4. **Squared exponential kernel** (`seKernel`): symmetry, unit diagonal, strict positivity, upper
   bound by $1$, continuity, positive semidefiniteness for every $\theta \neq 0$ on
   `EuclideanSpace ℝ (Fin n)`, continuity of GP posterior mean, covariance, variance, and standard
   deviation, and a concrete two-point two-dimensional benchmark witness satisfying
   $0 < \sigma_t^2(x) < 1$.

## Main declarations

* `Papers.arxiv_2510_10984.kernelGram`, `Papers.arxiv_2510_10984.kernelCrossVec`,
  `Papers.arxiv_2510_10984.IsPosSemidefKernel`: sample Gram matrix, sample-to-query
  cross-covariance vector, and symmetric positive-semidefinite kernel predicate.
* `Papers.arxiv_2510_10984.gpNoisyCov`, `Papers.arxiv_2510_10984.gpPosteriorMean`,
  `Papers.arxiv_2510_10984.gpPosteriorCov`, `Papers.arxiv_2510_10984.gpPosteriorVar`,
  `Papers.arxiv_2510_10984.gpPosteriorStd`: noisy sample covariance matrix and GP posterior mean,
  covariance kernel, predictive variance, and predictive standard deviation.
* `Papers.arxiv_2510_10984.gpJointNoisyCov`: joint covariance matrix of latent query evaluations
  and noisy training observations on `κ ⊕ ι`.
* `Papers.arxiv_2510_10984.seKernel`: squared exponential kernel
  $k_{\mathrm{SE}}(x, x'; \theta) = \exp(-\|x - x'\|_2^2 / (2\theta^2))$ on
  `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* `\label{se:cbo-bayesian}` in `Sections_journal/Bayesian.tex`:
  zero-mean Gaussian process model $\mathrm{GP}(0, k)$ with observation model
  $y_i = f(x_i) + \epsilon_i$, $\epsilon_i \sim \mathcal{N}(0, \sigma^2)$.
* `\label{eqn:GP-post}` and inline posterior covariance $k_t(x, x')$ in
  `Sections_journal/Bayesian.tex`: `gpNoisyCov`, `gpPosteriorMean`,
  `gpPosteriorMean_eq_row_dotProduct`, `gpPosteriorCov`, `gpPosteriorVar`, `gpPosteriorStd`,
  `isPosSemidefKernel_gpPosteriorCov`, `gpPosteriorVar_nonneg`, `gpPosteriorVar_le_self`,
  `condDistrib_gpJointNoisyCov`.
* `\label{def:se}` in `Sections_journal/Bayesian.tex`: `seKernel`,
  `isPosSemidefKernel_seKernel`, `continuous_gpPosteriorMean_seKernel`,
  `continuous_gpPosteriorVar_seKernel`, `continuous_gpPosteriorStd_seKernel`,
  `seKernel_fin_two_posteriorVar_strict_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10984

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace BigOperators

/-! ### Symmetric positive-semidefinite kernels and Gram matrices -/

section KernelGram

variable {X ι κ : Type*}

/-- Finite-sample Gram matrix $K(x_{1:t}, x_{1:t})_{i, j} = k(x_i, x_j)$ of a kernel
$k : X \to X \to \mathbb{R}$ evaluated at a family of points $\mathrm{pts} : \iota \to X$. -/
def kernelGram (k : X → X → ℝ) (pts : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (pts i) (pts j)

/-- Unfolding equation for `kernelGram`. -/
lemma kernelGram_def (k : X → X → ℝ) (pts : ι → X) :
    kernelGram k pts = Matrix.of fun i j ↦ k (pts i) (pts j) := rfl

/-- Entrywise evaluation of `kernelGram`. -/
@[simp, grind =]
lemma kernelGram_apply (k : X → X → ℝ) (pts : ι → X) (i j : ι) :
    kernelGram k pts i j = k (pts i) (pts j) := rfl

/-- Reindexing a Gram matrix symmetrically along `f : κ → ι` yields the Gram matrix of `pts ∘ f`. -/
@[simp]
lemma kernelGram_submatrix (k : X → X → ℝ) (pts : ι → X) (f : κ → ι) :
    (kernelGram k pts).submatrix f f = kernelGram k (pts ∘ f) := by
  ext i j
  rfl

/-- Sample-to-query cross-covariance vector $k(x_{1:t}, x)_i = k(x_i, x)$. -/
def kernelCrossVec (k : X → X → ℝ) (pts : ι → X) (x : X) : ι → ℝ :=
  fun i ↦ k (pts i) x

/-- Unfolding equation for `kernelCrossVec`. -/
lemma kernelCrossVec_def (k : X → X → ℝ) (pts : ι → X) (x : X) :
    kernelCrossVec k pts x = fun i ↦ k (pts i) x := rfl

/-- Coordinatewise evaluation of `kernelCrossVec`. -/
@[simp, grind =]
lemma kernelCrossVec_apply (k : X → X → ℝ) (pts : ι → X) (x : X) (i : ι) :
    kernelCrossVec k pts x i = k (pts i) x := rfl

/-- At a sample point `pts i`, the cross-covariance vector equals the `i`-th column of the sample
Gram matrix. -/
@[simp]
lemma kernelCrossVec_pts_eq_col (k : X → X → ℝ) (pts : ι → X) (i : ι) :
    kernelCrossVec k pts (pts i) = (kernelGram k pts).col i := rfl

/-- Symmetry of a kernel implies symmetry of all its Gram matrices. -/
theorem isSymm_kernelGram {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x) (pts : ι → X) :
    (kernelGram k pts).IsSymm := by
  ext i j
  exact hk (pts j) (pts i)

/-- Symmetry of a kernel implies Hermitianness of all its real Gram matrices. -/
theorem isHermitian_kernelGram {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x) (pts : ι → X) :
    (kernelGram k pts).IsHermitian := by
  ext i j
  simpa using hk (pts j) (pts i)

/-- A real-valued covariance kernel $k : X \to X \to \mathbb{R}$ is symmetric positive
semidefinite when $k(x, x') = k(x', x)$ for all $x, x' \in X$ and the Gram matrix
`kernelGram k pts` is positive semidefinite for every finite tuple `pts : Fin n → X`. -/
def IsPosSemidefKernel (k : X → X → ℝ) : Prop :=
  (∀ x x' : X, k x x' = k x' x) ∧
    ∀ (n : ℕ) (pts : Fin n → X), (kernelGram k pts).PosSemidef

/-- Unfolding equation for `IsPosSemidefKernel`. -/
lemma isPosSemidefKernel_def (k : X → X → ℝ) :
    IsPosSemidefKernel k =
      ((∀ x x' : X, k x x' = k x' x) ∧
        ∀ (n : ℕ) (pts : Fin n → X), (kernelGram k pts).PosSemidef) := rfl

/-- Equivalence characterization of `IsPosSemidefKernel`. -/
@[grind =]
theorem isPosSemidefKernel_iff (k : X → X → ℝ) :
    IsPosSemidefKernel k ↔
      (∀ x x' : X, k x x' = k x' x) ∧
        ∀ (n : ℕ) (pts : Fin n → X), (kernelGram k pts).PosSemidef := Iff.rfl

/-- Symmetry of a positive-semidefinite kernel. -/
theorem IsPosSemidefKernel.symm {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (x x' : X) :
    k x x' = k x' x :=
  hk.1 x x'

/-- Finite-tuple Gram positive semidefiniteness over `Fin n`. -/
theorem IsPosSemidefKernel.posSemidef_fin {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (n : ℕ) (pts : Fin n → X) : (kernelGram k pts).PosSemidef :=
  hk.2 n pts

/-- Gram matrix symmetry for a positive-semidefinite kernel. -/
theorem IsPosSemidefKernel.isSymm_kernelGram {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (pts : ι → X) : (kernelGram k pts).IsSymm :=
  Papers.arxiv_2510_10984.isSymm_kernelGram hk.symm pts

/-- Every finite-index Gram matrix of a positive-semidefinite kernel is positive semidefinite, for
arbitrary finite index types `ι`. -/
theorem IsPosSemidefKernel.posSemidef_kernelGram [Finite ι] {k : X → X → ℝ}
    (hk : IsPosSemidefKernel k) (pts : ι → X) :
    (kernelGram k pts).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hsub : kernelGram k pts = (kernelGram k (pts ∘ e.symm)).submatrix e e := by
    ext i j
    simp [kernelGram_apply]
  rw [hsub]
  exact (hk.posSemidef_fin (Fintype.card ι) (pts ∘ e.symm)).submatrix e

/-- Diagonal nonnegativity $0 \le k(x, x)$ for any positive-semidefinite kernel. -/
theorem IsPosSemidefKernel.apply_self_nonneg {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (x : X) : 0 ≤ k x x := by
  have h := (hk.posSemidef_fin 1 (fun _ ↦ x)).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  simpa [Matrix.mulVec, dotProduct] using h

/-- Cauchy–Schwarz inequality $k(x, x')^2 \le k(x, x) k(x', x')$ for any positive-semidefinite
kernel. -/
theorem IsPosSemidefKernel.sq_apply_le_mul_self {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (x x' : X) : (k x x') ^ 2 ≤ k x x * k x' x' := by
  let pts : Fin 2 → X := ![x, x']
  have hpsd := hk.posSemidef_fin 2 pts
  have hsymm : k x' x = k x x' := hk.symm x' x
  have hquad (a b : ℝ) : 0 ≤ a ^ 2 * k x x + 2 * a * b * k x x' + b ^ 2 * k x' x' := by
    have h := hpsd.dotProduct_mulVec_nonneg ![a, b]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, kernelGram_apply, pts,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at h
    linarith
  have hdiag : 0 ≤ k x x := hk.apply_self_nonneg x
  rcases eq_or_lt_of_le hdiag with hzero | hpos
  · have hlin (t : ℝ) : 0 ≤ 2 * t * k x x' + k x' x' := by
      have ht := hquad t 1
      rw [← hzero] at ht
      linarith
    have hk0 : k x x' = 0 := by
      by_contra hne
      have ht := hlin (-(k x' x' + 1) / (2 * k x x'))
      have h2 : 2 * k x x' ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 2 * (-(k x' x' + 1) / (2 * k x x')) * k x x' + k x' x' = -1 := by
        field_simp [h2]
        ring
      linarith
    rw [hk0, ← hzero]
    simp
  · have ht := hquad (k x x') (-k x x)
    have hfactor :
        (k x x') ^ 2 * k x x + 2 * k x x' * (-k x x) * k x x' + (-k x x) ^ 2 * k x' x' =
          k x x * (k x x * k x' x' - (k x x') ^ 2) := by
      ring
    rw [hfactor] at ht
    have hnonneg : 0 ≤ k x x * k x' x' - (k x x') ^ 2 :=
      nonneg_of_mul_nonneg_right ht hpos
    linarith

/-- Square-root Cauchy–Schwarz bound $|k(x, x')| \le \sqrt{k(x, x)} \sqrt{k(x', x')}$ for a
positive-semidefinite kernel. -/
theorem IsPosSemidefKernel.abs_apply_le_sqrt_mul_self {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (x x' : X) : |k x x'| ≤ Real.sqrt (k x x) * Real.sqrt (k x' x') := by
  rw [← Real.sqrt_mul (hk.apply_self_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hk.sq_apply_le_mul_self x x')

end KernelGram

/-! ### GP posterior mean, covariance, variance, and conditional Gaussian identification -/

section GPPosterior

variable {X ι κ : Type*}

/-- Noisy GP observation covariance matrix
$K_\sigma(x_{1:t}) = K(x_{1:t}, x_{1:t}) + \sigma^2 I$ defined via
`ProbabilityTheory.nuggetMatrix`. -/
def gpNoisyCov [DecidableEq ι] (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.nuggetMatrix (kernelGram k pts) (σ ^ 2)

/-- Unfolding equation for `gpNoisyCov`. -/
lemma gpNoisyCov_def [DecidableEq ι] (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) :
    gpNoisyCov k pts σ = ProbabilityTheory.nuggetMatrix (kernelGram k pts) (σ ^ 2) := rfl

/-- Entrywise evaluation of `gpNoisyCov`. -/
@[simp, grind =]
lemma gpNoisyCov_apply [DecidableEq ι] (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (i j : ι) :
    gpNoisyCov k pts σ i j = k (pts i) (pts j) + σ ^ 2 * (1 : Matrix ι ι ℝ) i j := rfl

/-- At zero observation noise $\sigma = 0$, `gpNoisyCov` reduces to `kernelGram`. -/
@[simp, grind =]
theorem gpNoisyCov_zero [DecidableEq ι] (k : X → X → ℝ) (pts : ι → X) :
    gpNoisyCov k pts 0 = kernelGram k pts := by
  simp [gpNoisyCov_def]

/-- Sign invariance $\sigma \mapsto -\sigma$ of `gpNoisyCov`. -/
@[simp]
lemma gpNoisyCov_neg [DecidableEq ι] (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) :
    gpNoisyCov k pts (-σ) = gpNoisyCov k pts σ := by
  simp [gpNoisyCov_def]

/-- Symmetry of `gpNoisyCov` for any symmetric kernel. -/
theorem isSymm_gpNoisyCov [DecidableEq ι] {k : X → X → ℝ}
    (hk : ∀ x x' : X, k x x' = k x' x) (pts : ι → X) (σ : ℝ) :
    (gpNoisyCov k pts σ).IsSymm :=
  ProbabilityTheory.isSymm_nuggetMatrix (isSymm_kernelGram hk pts) (σ ^ 2)

/-- Symmetry of `gpNoisyCov` for a positive-semidefinite kernel. -/
theorem IsPosSemidefKernel.isSymm_gpNoisyCov [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsPosSemidefKernel k) (pts : ι → X) (σ : ℝ) :
    (gpNoisyCov k pts σ).IsSymm :=
  Papers.arxiv_2510_10984.isSymm_gpNoisyCov hk.symm pts σ

/-- Positive definiteness of `gpNoisyCov` whenever `k` is positive semidefinite and $\sigma \neq 0$.
-/
theorem posDef_gpNoisyCov_of_ne_zero [Finite ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    (gpNoisyCov k pts σ).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (hk.posSemidef_kernelGram pts)
    (sq_pos_of_ne_zero hσ)

/-- Invertibility (`IsUnit`) of `gpNoisyCov` whenever `k` is positive semidefinite and
$\sigma \neq 0$. -/
theorem isUnit_gpNoisyCov_of_ne_zero [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (gpNoisyCov k pts σ) :=
  (posDef_gpNoisyCov_of_ne_zero hk pts hσ).isUnit

/-- Positive definiteness of `gpNoisyCov` for every $\sigma \in \mathbb{R}$ (including the
noiseless regime $\sigma = 0$) when the sample Gram matrix `kernelGram k pts` is positive definite.
-/
theorem posDef_gpNoisyCov_of_posDef [DecidableEq ι] {k : X → X → ℝ} {pts : ι → X}
    (hK : (kernelGram k pts).PosDef) (σ : ℝ) :
    (gpNoisyCov k pts σ).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posDef hK (sq_nonneg σ)

/-- At $\sigma = 0$, positive definiteness of `kernelGram k pts` makes `gpNoisyCov k pts 0`
positive definite. -/
theorem posDef_gpNoisyCov_zero_of_posDef [DecidableEq ι] {k : X → X → ℝ} {pts : ι → X}
    (hK : (kernelGram k pts).PosDef) :
    (gpNoisyCov k pts 0).PosDef := by
  simpa using posDef_gpNoisyCov_of_posDef hK 0

/-- GP posterior mean function
$\mu_t(x) = k(x_{1:t}, x)^\top (K(x_{1:t}, x_{1:t}) + \sigma^2 I)^{-1} y_{1:t}$. -/
noncomputable def gpPosteriorMean [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) : ℝ :=
  dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ y)

/-- Unfolding equation for `gpPosteriorMean`. -/
lemma gpPosteriorMean_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ y x =
      dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ y) := rfl

/-- Symmetric row-vector identity
$k(x, x_{1:t}) (K(x_{1:t}, x_{1:t}) + \sigma^2 I)^{-1} y_{1:t} = \mu_t(x)$ when $k$ is symmetric. -/
theorem gpPosteriorMean_eq_row_dotProduct [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    dotProduct (fun i ↦ k x (pts i)) ((gpNoisyCov k pts σ)⁻¹ *ᵥ y) =
      gpPosteriorMean k pts σ y x := by
  have hrow : (fun i ↦ k x (pts i)) = kernelCrossVec k pts x := by
    ext i
    exact hk x (pts i)
  rw [hrow, gpPosteriorMean_def]

/-- GP posterior covariance kernel
$k_t(x, x') = k(x, x') - k(x_{1:t}, x)^\top (K(x_{1:t}, x_{1:t}) + \sigma^2 I)^{-1} k(x_{1:t}, x')$.
-/
noncomputable def gpPosteriorCov [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x x' : X) : ℝ :=
  k x x' - dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x')

/-- Unfolding equation for `gpPosteriorCov`. -/
lemma gpPosteriorCov_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x x' : X) :
    gpPosteriorCov k pts σ x x' =
      k x x' -
        dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x') :=
  rfl

/-- GP posterior variance $\sigma_t^2(x) = k_t(x, x)$. -/
noncomputable def gpPosteriorVar [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) : ℝ :=
  gpPosteriorCov k pts σ x x

/-- Unfolding equation for `gpPosteriorVar`. -/
lemma gpPosteriorVar_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorVar k pts σ x = gpPosteriorCov k pts σ x x := rfl

/-- Explicit quadratic-form expansion of `gpPosteriorVar`. -/
lemma gpPosteriorVar_eq [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorVar k pts σ x =
      k x x -
        dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x) :=
  rfl

/-- GP posterior standard deviation $\sigma_t(x) = \sqrt{\sigma_t^2(x)}$. -/
noncomputable def gpPosteriorStd [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) : ℝ :=
  Real.sqrt (gpPosteriorVar k pts σ x)

/-- Unfolding equation for `gpPosteriorStd`. -/
lemma gpPosteriorStd_def [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorStd k pts σ x = Real.sqrt (gpPosteriorVar k pts σ x) := rfl

/-- Nonnegativity of `gpPosteriorStd`. -/
theorem gpPosteriorStd_nonneg [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    0 ≤ gpPosteriorStd k pts σ x :=
  Real.sqrt_nonneg _

/-- Empty-sample reduction: with zero observations, `gpPosteriorMean` vanishes identically
(matching the zero prior mean). -/
@[simp, grind =]
theorem gpPosteriorMean_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ y x = 0 := by
  simp [gpPosteriorMean_def]

/-- Empty-sample reduction: with zero observations, `gpPosteriorCov` equals the prior kernel `k`. -/
@[simp, grind =]
theorem gpPosteriorCov_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x x' : X) :
    gpPosteriorCov k pts σ x x' = k x x' := by
  simp [gpPosteriorCov_def]

/-- Empty-sample reduction: with zero observations, `gpPosteriorVar` equals the prior variance
`k x x`. -/
@[simp, grind =]
theorem gpPosteriorVar_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorVar k pts σ x = k x x := by
  simp [gpPosteriorVar_def]

/-- Empty-sample reduction: with zero observations, `gpPosteriorStd` equals $\sqrt{k(x, x)}$. -/
@[simp, grind =]
theorem gpPosteriorStd_of_isEmpty [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorStd k pts σ x = Real.sqrt (k x x) := by
  simp [gpPosteriorStd_def]

/-- At zero observation vector $y = 0$, `gpPosteriorMean` vanishes. -/
@[simp, grind =]
theorem gpPosteriorMean_zero [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorMean k pts σ 0 x = 0 := by
  simp [gpPosteriorMean_def]

/-- Additivity of `gpPosteriorMean` in the observation vector `y`. -/
theorem gpPosteriorMean_add [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y₁ y₂ : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ (y₁ + y₂) x =
      gpPosteriorMean k pts σ y₁ x + gpPosteriorMean k pts σ y₂ x := by
  simp [gpPosteriorMean_def, Matrix.mulVec_add, dotProduct_add]

/-- Scalar homogeneity of `gpPosteriorMean` in the observation vector `y`. -/
theorem gpPosteriorMean_smul [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ c : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ (c • y) x = c * gpPosteriorMean k pts σ y x := by
  simp [gpPosteriorMean_def, Matrix.mulVec_smul, dotProduct_smul]

/-- Negation equivariance of `gpPosteriorMean` in the observation vector `y`. -/
theorem gpPosteriorMean_neg [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ (-y) x = -gpPosteriorMean k pts σ y x := by
  simp [gpPosteriorMean_def, Matrix.mulVec_neg, dotProduct_neg]

/-- Subtraction linearity of `gpPosteriorMean` in the observation vector `y`. -/
theorem gpPosteriorMean_sub [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y₁ y₂ : ι → ℝ) (x : X) :
    gpPosteriorMean k pts σ (y₁ - y₂) x =
      gpPosteriorMean k pts σ y₁ x - gpPosteriorMean k pts σ y₂ x := by
  rw [sub_eq_add_neg, gpPosteriorMean_add, gpPosteriorMean_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear map $y \mapsto \mu_t(\cdot)$ taking observation vectors `ι → ℝ` to posterior
mean functions `X → ℝ`. -/
noncomputable def gpPosteriorMeanLinearMap [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) : (ι → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun y x := gpPosteriorMean k pts σ y x
  map_add' y₁ y₂ := funext fun x ↦ gpPosteriorMean_add k pts σ y₁ y₂ x
  map_smul' c y := funext fun x ↦ gpPosteriorMean_smul k pts σ c y x

/-- Evaluation of `gpPosteriorMeanLinearMap`. -/
@[simp, grind =]
lemma gpPosteriorMeanLinearMap_apply [Fintype ι] [DecidableEq ι]
    (k : X → X → ℝ) (pts : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMeanLinearMap k pts σ y x = gpPosteriorMean k pts σ y x := rfl

/-- Symmetry of the posterior covariance kernel `gpPosteriorCov` whenever the prior kernel `k` is
symmetric. -/
theorem gpPosteriorCov_symm [Fintype ι] [DecidableEq ι] {k : X → X → ℝ}
    (hk : ∀ x x' : X, k x x' = k x' x) (pts : ι → X) (σ : ℝ) (x x' : X) :
    gpPosteriorCov k pts σ x x' = gpPosteriorCov k pts σ x' x := by
  have hinv_symm : (gpNoisyCov k pts σ)⁻¹ᵀ = (gpNoisyCov k pts σ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_gpNoisyCov hk pts σ).eq]
  have hquad :
      dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x') =
        dotProduct (kernelCrossVec k pts x')
          ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x) := by
    calc
      dotProduct (kernelCrossVec k pts x) ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x') =
          dotProduct (kernelCrossVec k pts x ᵥ* (gpNoisyCov k pts σ)⁻¹)
            (kernelCrossVec k pts x') := by
        rw [Matrix.dotProduct_mulVec]
      _ = dotProduct ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x)
            (kernelCrossVec k pts x') := by
        rw [← Matrix.mulVec_transpose, hinv_symm]
      _ = dotProduct (kernelCrossVec k pts x')
            ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x) :=
        dotProduct_comm _ _
  rw [gpPosteriorCov_def, gpPosteriorCov_def, hk x x', hquad]

/-- Joint covariance matrix of latent query evaluations $f(q) \in \mathbb{R}^\kappa$ and noisy
sample observations $y = f(\mathrm{pts}) + \epsilon \in \mathbb{R}^\iota$ with independent noise
$\epsilon \sim \mathcal{N}(0, \sigma^2 I_\iota)$. -/
def gpJointNoisyCov [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  kernelGram k (Sum.elim q pts) + Matrix.fromBlocks 0 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))

/-- Unfolding equation for `gpJointNoisyCov`. -/
lemma gpJointNoisyCov_def [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    gpJointNoisyCov k q pts σ =
      kernelGram k (Sum.elim q pts) + Matrix.fromBlocks 0 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)) := rfl

/-- Upper-left query block of `gpJointNoisyCov`. -/
@[simp, grind =]
lemma gpJointNoisyCov_submatrix_inl_inl [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    (gpJointNoisyCov k q pts σ).submatrix Sum.inl Sum.inl = kernelGram k q := by
  ext a b
  simp [gpJointNoisyCov_def]

/-- Upper-right query-to-sample cross-covariance block of `gpJointNoisyCov`. -/
@[simp, grind =]
lemma gpJointNoisyCov_submatrix_inl_inr [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    (gpJointNoisyCov k q pts σ).submatrix Sum.inl Sum.inr =
      Matrix.of fun a i ↦ k (q a) (pts i) := by
  ext a i
  simp [gpJointNoisyCov_def]

/-- Lower-left sample-to-query cross-covariance block of `gpJointNoisyCov`. -/
@[simp, grind =]
lemma gpJointNoisyCov_submatrix_inr_inl [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    (gpJointNoisyCov k q pts σ).submatrix Sum.inr Sum.inl =
      Matrix.of fun i b ↦ kernelCrossVec k pts (q b) i := by
  ext i b
  simp [gpJointNoisyCov_def]

/-- Lower-right noisy observation covariance block of `gpJointNoisyCov`. -/
@[simp, grind =]
lemma gpJointNoisyCov_submatrix_inr_inr [DecidableEq ι]
    (k : X → X → ℝ) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    (gpJointNoisyCov k q pts σ).submatrix Sum.inr Sum.inr = gpNoisyCov k pts σ := by
  ext i j
  simp [gpJointNoisyCov_def, gpNoisyCov_apply]

/-- Positive semidefiniteness of `gpJointNoisyCov` for any positive-semidefinite kernel `k`. -/
theorem posSemidef_gpJointNoisyCov [Finite κ] [Finite ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (q : κ → X) (pts : ι → X) (σ : ℝ) :
    (gpJointNoisyCov k q pts σ).PosSemidef := by
  classical
  rw [gpJointNoisyCov_def]
  have hdiag_eq :
      (Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) =
        Matrix.diagonal (Sum.elim (fun _ : κ ↦ (0 : ℝ)) (fun _ : ι ↦ σ ^ 2)) := by
    ext (a | i) (b | j)
    · by_cases hab : a = b <;> simp [hab]
    · simp
    · simp
    · by_cases hij : i = j <;> simp [hij]
  rw [hdiag_eq]
  refine (hk.posSemidef_kernelGram (Sum.elim q pts)).add (.diagonal ?_)
  rintro (a | i)
  · simp
  · exact sq_nonneg σ

/-- When `gpNoisyCov k pts σ` is positive definite and `k` is symmetric, the conditional covariance
matrix `Matrix.gaussianCondCov` of `gpJointNoisyCov k q pts σ` equals the posterior Gram matrix
`kernelGram (gpPosteriorCov k pts σ) q`. -/
theorem gaussianCondCov_gpJointNoisyCov_eq_kernelGram [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x) (q : κ → X) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) :
    (gpJointNoisyCov k q pts σ).gaussianCondCov = kernelGram (gpPosteriorCov k pts σ) q := by
  have hS₂₂ : ((gpJointNoisyCov k q pts σ).submatrix Sum.inr Sum.inr).PosDef := by
    simpa using hNoisy
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, gpJointNoisyCov_submatrix_inl_inl,
    gpJointNoisyCov_submatrix_inl_inr, gpJointNoisyCov_submatrix_inr_inl,
    gpJointNoisyCov_submatrix_inr_inr]
  ext a b
  simp only [Matrix.sub_apply, kernelGram_apply, gpPosteriorCov_def, Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, kernelCrossVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hk (q a) (pts i)]

/-- Entrywise evaluation of `Matrix.gaussianCondCov` on `gpJointNoisyCov` in terms of
`gpPosteriorCov`. -/
theorem gaussianCondCov_gpJointNoisyCov_apply [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x) (q : κ → X) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (a b : κ) :
    (gpJointNoisyCov k q pts σ).gaussianCondCov a b = gpPosteriorCov k pts σ (q a) (q b) := by
  rw [gaussianCondCov_gpJointNoisyCov_eq_kernelGram hk q hNoisy, kernelGram_apply]

/-- When `gpNoisyCov k pts σ` is positive definite and `k` is symmetric, the conditional mean
`EuclideanSpace.gaussianCondMean` of `gpJointNoisyCov` evaluates coordinatewise to
`gpPosteriorMean`. -/
theorem gaussianCondMean_gpJointNoisyCov_apply [Fintype κ] [Fintype ι]
    [DecidableEq ι] {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    (q : κ → X) {pts : ι → X} {σ : ℝ} (hNoisy : (gpNoisyCov k pts σ).PosDef)
    (y : EuclideanSpace ℝ ι) (a : κ) :
    (EuclideanSpace.gaussianCondMean 0 (gpJointNoisyCov k q pts σ) y).ofLp a =
      gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a) := by
  have hS₂₂ : ((gpJointNoisyCov k q pts σ).submatrix Sum.inr Sum.inr).PosDef := by
    simpa using hNoisy
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂ y, map_zero, Prod.fst_zero, Prod.snd_zero,
    sub_zero, zero_add, gpJointNoisyCov_submatrix_inl_inr, gpJointNoisyCov_submatrix_inr_inr]
  let A : Matrix κ ι ℝ := (Matrix.of fun b i ↦ k (q b) (pts i)) * (gpNoisyCov k pts σ)⁻¹
  have hlin : (A.toEuclideanLin y).ofLp = A *ᵥ y.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A y
  change (A.toEuclideanLin y).ofLp a = gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a)
  rw [hlin, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, Matrix.of_apply]
  exact gpPosteriorMean_eq_row_dotProduct hk pts σ (fun i ↦ y.ofLp i) (q a)

/-- Full vector equality identifying `EuclideanSpace.gaussianCondMean` on `gpJointNoisyCov` with
the Euclidean tuple of `gpPosteriorMean` evaluations. -/
theorem gaussianCondMean_gpJointNoisyCov [Fintype κ] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    (q : κ → X) {pts : ι → X} {σ : ℝ} (hNoisy : (gpNoisyCov k pts σ).PosDef)
    (y : EuclideanSpace ℝ ι) :
    EuclideanSpace.gaussianCondMean 0 (gpJointNoisyCov k q pts σ) y =
      WithLp.toLp 2 (fun a ↦ gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a)) := by
  ext a
  exact gaussianCondMean_gpJointNoisyCov_apply hk q hNoisy y a

/-- Pointwise evaluation of the conditional Gaussian Markov kernel `gaussianCondKernel` on
`gpJointNoisyCov`: conditioning on noisy observations $y$ produces the multivariate Gaussian with
mean vector `gpPosteriorMean` and covariance matrix `kernelGram (gpPosteriorCov k pts σ) q`. -/
theorem gaussianCondKernel_gpJointNoisyCov_apply [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x)
    (q : κ → X) {pts : ι → X} {σ : ℝ} (hNoisy : (gpNoisyCov k pts σ).PosDef)
    (y : EuclideanSpace ℝ ι) :
    (0 : EuclideanSpace ℝ (κ ⊕ ι)).gaussianCondKernel (gpJointNoisyCov k q pts σ) y =
      multivariateGaussian
        (WithLp.toLp 2 (fun a ↦ gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a)))
        (kernelGram (gpPosteriorCov k pts σ) q) := by
  rw [EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_gpJointNoisyCov hk q hNoisy y,
    gaussianCondCov_gpJointNoisyCov_eq_kernelGram hk q hNoisy]

/-- Regular conditional distribution theorem for zero-mean Gaussian process regression: for any
random vector $Z$ on $(\Omega, P)$ with joint Gaussian law
`multivariateGaussian 0 (gpJointNoisyCov k q pts σ)`, the regular conditional distribution
`condDistrib` of the query block $Z_1 = f(q)$ given the noisy sample block
$Z_2 = f(\mathrm{pts}) + \epsilon$ agrees almost everywhere under the marginal law of $Z_2$ with the
Gaussian Markov kernel having mean `gpPosteriorMean` and covariance `gpPosteriorCov`. -/
theorem condDistrib_gpJointNoisyCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (q : κ → X) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef)
    (Z : Ω → EuclideanSpace ℝ (κ ⊕ ι))
    (hZ : HasLaw Z (multivariateGaussian 0 (gpJointNoisyCov k q pts σ)) P) :
    ∀ᵐ y ∂P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2),
      condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
          (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P y =
        multivariateGaussian
          (WithLp.toLp 2 (fun a ↦ gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a)))
          (kernelGram (gpPosteriorCov k pts σ) q) := by
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z 0 hZ
    (posSemidef_gpJointNoisyCov hk q pts σ)
  filter_upwards [hcond] with y hy
  rw [hy, gaussianCondKernel_gpJointNoisyCov_apply hk.symm q hNoisy y]

/-- Canonical probability-space instantiation of `condDistrib_gpJointNoisyCov` directly on the joint
Gaussian measure `multivariateGaussian 0 (gpJointNoisyCov k q pts σ)`. -/
theorem condDistrib_gpJointNoisyCov_canonical [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (q : κ → X) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) :
    ∀ᵐ y ∂(multivariateGaussian (0 : EuclideanSpace ℝ (κ ⊕ ι))
        (gpJointNoisyCov k q pts σ)).map (fun z ↦ (EuclideanSpace.sumEquivProd z).2),
      condDistrib (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
          (multivariateGaussian 0 (gpJointNoisyCov k q pts σ)) y =
        multivariateGaussian
          (WithLp.toLp 2 (fun a ↦ gpPosteriorMean k pts σ (fun i ↦ y.ofLp i) (q a)))
          (kernelGram (gpPosteriorCov k pts σ) q) :=
  condDistrib_gpJointNoisyCov hk q hNoisy id HasLaw.id

/-- Schur-complement closure: if `k` is a positive-semidefinite kernel and `gpNoisyCov k pts σ` is
positive definite, then the posterior covariance kernel `gpPosteriorCov k pts σ` is itself a
symmetric positive-semidefinite kernel. -/
theorem isPosSemidefKernel_gpPosteriorCov_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) :
    IsPosSemidefKernel (gpPosteriorCov k pts σ) := by
  refine ⟨gpPosteriorCov_symm hk.symm pts σ, fun n q ↦ ?_⟩
  rw [← gaussianCondCov_gpJointNoisyCov_eq_kernelGram hk.symm q hNoisy]
  exact (posSemidef_gpJointNoisyCov hk q pts σ).gaussianCondCov

/-- For any positive-semidefinite kernel `k` and nonzero noise $\sigma \neq 0$, the posterior
covariance kernel `gpPosteriorCov k pts σ` is a symmetric positive-semidefinite kernel. -/
theorem isPosSemidefKernel_gpPosteriorCov [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    IsPosSemidefKernel (gpPosteriorCov k pts σ) :=
  isPosSemidefKernel_gpPosteriorCov_of_posDef hk (posDef_gpNoisyCov_of_ne_zero hk pts hσ)

/-- Predictive variance nonnegativity $0 \le \sigma_t^2(x)$ when `k` is positive semidefinite and
`gpNoisyCov k pts σ` is positive definite. -/
theorem gpPosteriorVar_nonneg_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (x : X) :
    0 ≤ gpPosteriorVar k pts σ x :=
  (isPosSemidefKernel_gpPosteriorCov_of_posDef hk hNoisy).apply_self_nonneg x

/-- Predictive variance nonnegativity $0 \le \sigma_t^2(x)$ for any positive-semidefinite kernel `k`
and nonzero noise $\sigma \neq 0$. -/
theorem gpPosteriorVar_nonneg [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    0 ≤ gpPosteriorVar k pts σ x :=
  gpPosteriorVar_nonneg_of_posDef hk (posDef_gpNoisyCov_of_ne_zero hk pts hσ) x

/-- Conditioning reduces variance: $\sigma_t^2(x) \le k(x, x)$ whenever `gpNoisyCov k pts σ` is
positive definite. -/
theorem gpPosteriorVar_le_self_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (x : X) :
    gpPosteriorVar k pts σ x ≤ k x x := by
  rw [gpPosteriorVar_eq]
  have hquad :
      0 ≤ dotProduct (kernelCrossVec k pts x)
        ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x) := by
    simpa using hNoisy.inv.posSemidef.dotProduct_mulVec_nonneg (kernelCrossVec k pts x)
  linarith

/-- Conditioning reduces variance: $\sigma_t^2(x) \le k(x, x)$ for any positive-semidefinite kernel
`k` and nonzero noise $\sigma \neq 0$. -/
theorem gpPosteriorVar_le_self [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    gpPosteriorVar k pts σ x ≤ k x x :=
  gpPosteriorVar_le_self_of_posDef (posDef_gpNoisyCov_of_ne_zero hk pts hσ) x

/-- Squaring `gpPosteriorStd` recovers `gpPosteriorVar` whenever `k` is positive semidefinite and
`gpNoisyCov k pts σ` is positive definite. -/
@[simp]
theorem sq_gpPosteriorStd_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (x : X) :
    (gpPosteriorStd k pts σ x) ^ 2 = gpPosteriorVar k pts σ x :=
  Real.sq_sqrt (gpPosteriorVar_nonneg_of_posDef hk hNoisy x)

/-- Squaring `gpPosteriorStd` recovers `gpPosteriorVar` for any positive-semidefinite kernel `k`
and nonzero noise $\sigma \neq 0$. -/
theorem sq_gpPosteriorStd [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    (gpPosteriorStd k pts σ x) ^ 2 = gpPosteriorVar k pts σ x :=
  sq_gpPosteriorStd_of_posDef hk (posDef_gpNoisyCov_of_ne_zero hk pts hσ) x

/-- Noise floor lower bound on predictive variance: for any positive-semidefinite kernel `k`,
$\sigma^2 \|K_\sigma^{-1} k(x_{1:t}, x)\|_2^2 \le \sigma_t^2(x)$ whenever `gpNoisyCov k pts σ` is
positive definite. -/
theorem mul_norm_sq_le_gpPosteriorVar_of_posDef [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) {pts : ι → X} {σ : ℝ}
    (hNoisy : (gpNoisyCov k pts σ).PosDef) (x : X) :
    σ ^ 2 * dotProduct ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x)
        ((gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x) ≤
      gpPosteriorVar k pts σ x := by
  let v : ι → ℝ := kernelCrossVec k pts x
  let M : Matrix ι ι ℝ := gpNoisyCov k pts σ
  let u : ι → ℝ := M⁻¹ *ᵥ v
  let p : Fin 1 ⊕ ι → X := Sum.elim (fun _ ↦ x) pts
  let z : Fin 1 ⊕ ι → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (-u)
  have hz : 0 ≤ star z ⬝ᵥ (kernelGram k p *ᵥ z) :=
    (hk.posSemidef_kernelGram p).dotProduct_mulVec_nonneg z
  have hMu : M *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNoisy.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hKu : kernelGram k pts *ᵥ u = v - σ ^ 2 • u := by
    have hsplit : M *ᵥ u = kernelGram k pts *ᵥ u + σ ^ 2 • u := by
      simp [M, gpNoisyCov_def, ProbabilityTheory.nuggetMatrix_def, Matrix.add_mulVec,
        Matrix.smul_mulVec]
    rw [hMu] at hsplit
    exact eq_sub_of_add_eq hsplit.symm
  have hwinl : (kernelGram k p *ᵥ z) (Sum.inl 0) = k x x - dotProduct v u := by
    simp only [p, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, kernelGram_apply, Pi.neg_apply, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    have hrow : ∑ j : ι, k x (pts j) * u j = ∑ j : ι, v j * u j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hk.symm x (pts j)]; rfl
    rw [hrow, sub_eq_add_neg]
  have hwinr (i : ι) :
      (kernelGram k p *ᵥ z) (Sum.inr i) = v i - (kernelGram k pts *ᵥ u) i := by
    simp only [p, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, kernelGram_apply, Pi.neg_apply, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    rfl
  have hblock :
      star z ⬝ᵥ (kernelGram k p *ᵥ z) =
        k x x - 2 * dotProduct v u + dotProduct u (kernelGram k pts *ᵥ u) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, z,
      Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, one_mul, neg_mul, Finset.sum_neg_distrib,
      hwinl, hwinr]
    have hsub_sum :
        (∑ i : ι, u i * (v i - (kernelGram k pts *ᵥ u) i)) =
          dotProduct u v - dotProduct u (kernelGram k pts *ᵥ u) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hsub_sum, dotProduct_comm u v]
    dsimp only [dotProduct]
    ring
  have huKu : dotProduct u (kernelGram k pts *ᵥ u) = dotProduct v u - σ ^ 2 * dotProduct u u := by
    rw [hKu, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]
  rw [hblock, huKu] at hz
  change σ ^ 2 * dotProduct u u ≤ k x x - dotProduct v u
  linarith

/-- Strict positivity of predictive variance $0 < \sigma_t^2(x)$ under nonzero observation noise
$\sigma \neq 0$ whenever $k$ is positive semidefinite and $0 < k(x, x)$. -/
theorem gpPosteriorVar_pos [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (pts : ι → X) {σ : ℝ} (hσ : σ ≠ 0)
    {x : X} (hxx : 0 < k x x) :
    0 < gpPosteriorVar k pts σ x := by
  have hNoisy := posDef_gpNoisyCov_of_ne_zero hk pts hσ
  let u : ι → ℝ := (gpNoisyCov k pts σ)⁻¹ *ᵥ kernelCrossVec k pts x
  by_cases hu : u = 0
  · rw [gpPosteriorVar_eq]
    change 0 < k x x - dotProduct (kernelCrossVec k pts x) u
    rw [hu, dotProduct_zero, sub_zero]
    exact hxx
  · have hfloor := mul_norm_sq_le_gpPosteriorVar_of_posDef hk hNoisy x
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    have hu_pos : 0 < dotProduct u u :=
      lt_of_lt_of_le (mul_self_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ i₀))
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hσ) hu_pos) hfloor

/-- Exact noiseless interpolation of the GP posterior mean at every training site:
when $\sigma = 0$ and `kernelGram k pts` is positive definite, $\mu_t(x_i) = y_i$. -/
theorem gpPosteriorMean_pts_zero_noise [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} {pts : ι → X} (hK : (kernelGram k pts).PosDef) (y : ι → ℝ) (i : ι) :
    gpPosteriorMean k pts 0 y (pts i) = y i := by
  rw [gpPosteriorMean_def, gpNoisyCov_zero, kernelCrossVec_pts_eq_col, Matrix.dotProduct_mulVec]
  have hvec : (kernelGram k pts).col i ᵥ* (kernelGram k pts)⁻¹ = Pi.single i 1 := by
    rw [← Matrix.mulVec_transpose, (hK.inv.isHermitian.isSymm.eq : (kernelGram k pts)⁻¹ᵀ = _),
      ProbabilityTheory.inv_mulVec_col_eq_single hK i]
  rw [hvec, single_dotProduct, one_mul]

/-- Exact noiseless vanishing of the posterior covariance at any training site on the right when
$k$ is symmetric and `kernelGram k pts` is positive definite. -/
theorem gpPosteriorCov_pts_right_zero_noise [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : ∀ x x' : X, k x x' = k x' x) {pts : ι → X}
    (hK : (kernelGram k pts).PosDef) (x : X) (i : ι) :
    gpPosteriorCov k pts 0 x (pts i) = 0 := by
  rw [gpPosteriorCov_def, gpNoisyCov_zero, kernelCrossVec_pts_eq_col,
    ProbabilityTheory.inv_mulVec_col_eq_single hK i, dotProduct_single, mul_one,
    kernelCrossVec_apply, hk x (pts i), sub_self]

/-- Exact noiseless vanishing of the GP posterior variance at every training site:
when $\sigma = 0$ and `kernelGram k pts` is positive definite, $\sigma_t^2(x_i) = 0$. -/
theorem gpPosteriorVar_pts_zero_noise [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} {pts : ι → X} (hK : (kernelGram k pts).PosDef) (i : ι) :
    gpPosteriorVar k pts 0 (pts i) = 0 := by
  rw [gpPosteriorVar_eq, gpNoisyCov_zero, kernelCrossVec_pts_eq_col,
    ProbabilityTheory.inv_mulVec_col_eq_single hK i, dotProduct_single, mul_one,
    Matrix.col_apply, kernelGram_apply, sub_self]

/-- Exact noiseless vanishing of the GP posterior standard deviation at every training site when
$\sigma = 0$ and `kernelGram k pts` is positive definite. -/
theorem gpPosteriorStd_pts_zero_noise [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} {pts : ι → X} (hK : (kernelGram k pts).PosDef) (i : ι) :
    gpPosteriorStd k pts 0 (pts i) = 0 := by
  rw [gpPosteriorStd_def, gpPosteriorVar_pts_zero_noise hK i, Real.sqrt_zero]

/-! ### Continuity transfer from kernel to GP posterior functionals -/

/-- If a kernel $k : X \to X \to \mathbb{R}$ is continuous on $X \times X$, then `gpPosteriorMean`
is continuous on $X$. -/
theorem continuous_gpPosteriorMean [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (pts : ι → X) (σ : ℝ) (y : ι → ℝ) :
    Continuous (gpPosteriorMean k pts σ y) := by
  let fk : X × X → ℝ := fun p ↦ k p.1 p.2
  have hfk : Continuous fk := hk
  change Continuous fun x ↦ ∑ i : ι, fk (pts i, x) * ((gpNoisyCov k pts σ)⁻¹ *ᵥ y) i
  fun_prop

/-- If a kernel $k : X \to X \to \mathbb{R}$ is continuous on $X \times X$, then `gpPosteriorCov`
is jointly continuous on $X \times X$. -/
theorem continuous_gpPosteriorCov [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (pts : ι → X) (σ : ℝ) :
    Continuous (fun p : X × X ↦ gpPosteriorCov k pts σ p.1 p.2) := by
  let fk : X × X → ℝ := fun p ↦ k p.1 p.2
  have hfk : Continuous fk := hk
  change Continuous fun p : X × X ↦
    fk p - ∑ i : ι, fk (pts i, p.1) * ∑ j : ι, (gpNoisyCov k pts σ)⁻¹ i j * fk (pts j, p.2)
  fun_prop

/-- If a kernel $k : X \to X \to \mathbb{R}$ is continuous on $X \times X$, then `gpPosteriorVar`
is continuous on $X$. -/
theorem continuous_gpPosteriorVar [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (pts : ι → X) (σ : ℝ) :
    Continuous (gpPosteriorVar k pts σ) :=
  (continuous_gpPosteriorCov hk pts σ).comp (continuous_id.prodMk continuous_id)

/-- If a kernel $k : X \to X \to \mathbb{R}$ is continuous on $X \times X$, then `gpPosteriorStd`
is continuous on $X$. -/
theorem continuous_gpPosteriorStd [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {k : X → X → ℝ} (hk : Continuous fun p : X × X ↦ k p.1 p.2)
    (pts : ι → X) (σ : ℝ) :
    Continuous (gpPosteriorStd k pts σ) :=
  Real.continuous_sqrt.comp (continuous_gpPosteriorVar hk pts σ)

end GPPosterior

/-! ### Squared exponential (SE) kernel on `EuclideanSpace ℝ (Fin n)` -/

section SquaredExponentialKernel

/-- Squared exponential (Gaussian radial basis) covariance kernel
$k_{\mathrm{SE}}(x, x'; \theta) = \exp(-\|x - x'\|_2^2 / (2\theta^2))$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def seKernel {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖x - x'‖ ^ 2 / (2 * θ ^ 2))

/-- Unfolding equation for `seKernel`. -/
lemma seKernel_def {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    seKernel θ x x' = Real.exp (-‖x - x'‖ ^ 2 / (2 * θ ^ 2)) := rfl

/-- Symmetry of `seKernel`: $k_{\mathrm{SE}}(x, x'; \theta) = k_{\mathrm{SE}}(x', x; \theta)$. -/
theorem seKernel_symm {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    seKernel θ x x' = seKernel θ x' x := by
  rw [seKernel_def, seKernel_def, norm_sub_rev]

/-- Unit diagonal of `seKernel`: $k_{\mathrm{SE}}(x, x; \theta) = 1$. -/
@[simp, grind =]
theorem seKernel_self {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    seKernel θ x x = 1 := by
  simp [seKernel_def]

/-- Strict positivity $0 < k_{\mathrm{SE}}(x, x'; \theta)$ everywhere. -/
theorem seKernel_pos {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    0 < seKernel θ x x' :=
  Real.exp_pos _

/-- Nonnegativity $0 \le k_{\mathrm{SE}}(x, x'; \theta)$ everywhere. -/
theorem seKernel_nonneg {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    0 ≤ seKernel θ x x' :=
  (seKernel_pos θ x x').le

/-- Upper bound $k_{\mathrm{SE}}(x, x'; \theta) \le 1$ everywhere. -/
theorem seKernel_le_one {n : ℕ} (θ : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    seKernel θ x x' ≤ 1 := by
  rw [seKernel_def, Real.exp_le_one_iff]
  have hnum : 0 ≤ ‖x - x'‖ ^ 2 := sq_nonneg _
  have hden : 0 ≤ 2 * θ ^ 2 := by positivity
  have hdiv : 0 ≤ ‖x - x'‖ ^ 2 / (2 * θ ^ 2) := div_nonneg hnum hden
  linarith [neg_div (2 * θ ^ 2) (‖x - x'‖ ^ 2)]

/-- Strict inequality $k_{\mathrm{SE}}(x, x'; \theta) < 1$ for distinct points $x \neq x'$ when
$\theta \neq 0$. -/
theorem seKernel_lt_one_of_ne {n : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    {x x' : EuclideanSpace ℝ (Fin n)} (hne : x ≠ x') :
    seKernel θ x x' < 1 := by
  rw [seKernel_def, Real.exp_lt_one_iff, neg_div, neg_lt_zero]
  have hnorm : 0 < ‖x - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < 2 * θ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hθ)
  exact div_pos (sq_pos_of_pos hnorm) hden

/-- Characterization $k_{\mathrm{SE}}(x, x'; \theta) = 1 \iff x = x'$ when $\theta \neq 0$. -/
theorem seKernel_eq_one_iff {n : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    seKernel θ x x' = 1 ↔ x = x' := by
  constructor
  · intro heq
    by_contra hne
    exact (seKernel_lt_one_of_ne hθ hne).ne heq
  · rintro rfl
    exact seKernel_self θ x

/-- Joint continuity of `seKernel θ` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_seKernel {n : ℕ} (θ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      seKernel θ p.1 p.2) := by
  unfold seKernel
  fun_prop

/-- Polynomial inner-product kernel nonnegativity: for every degree $m \in \mathbb{N}$ and finite
point configuration `pts : Fin k → EuclideanSpace ℝ (Fin n)`, the quadratic form
$\sum_{i, j} w_i w_j \langle \mathrm{pts}_i, \mathrm{pts}_j \rangle^m$ is nonnegative. -/
private lemma sum_mul_inner_pow_nonneg {n k : ℕ}
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∀ (m : ℕ) (w : Fin k → ℝ),
      0 ≤ ∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪pts i, pts j⟫ ^ m
  | 0, w => by
      have hsq :
          (∑ i : Fin k, ∑ j : Fin k, w i * w j * (1 : ℝ)) = (∑ i : Fin k, w i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simpa only [pow_zero] using hsq ▸ sq_nonneg (∑ i : Fin k, w i)
  | m + 1, w => by
      have hinner (i j : Fin k) :
          ⟪pts i, pts j⟫ = ∑ r : Fin n, (pts i).ofLp r * (pts j).ofLp r := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [mul_comm]
      have hstep :
          (∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪pts i, pts j⟫ ^ (m + 1)) =
            ∑ r : Fin n, ∑ i : Fin k, ∑ j : Fin k,
              (w i * (pts i).ofLp r) * (w j * (pts j).ofLp r) * ⟪pts i, pts j⟫ ^ m := by
        calc
          (∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪pts i, pts j⟫ ^ (m + 1)) =
              ∑ i : Fin k, ∑ j : Fin k,
                ∑ r : Fin n, (w i * (pts i).ofLp r) * (w j * (pts j).ofLp r) *
                  ⟪pts i, pts j⟫ ^ m := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_succ, hinner i j, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
          _ = ∑ i : Fin k, ∑ r : Fin n, ∑ j : Fin k,
                (w i * (pts i).ofLp r) * (w j * (pts j).ofLp r) * ⟪pts i, pts j⟫ ^ m := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ r : Fin n, ∑ i : Fin k, ∑ j : Fin k,
                (w i * (pts i).ofLp r) * (w j * (pts j).ofLp r) * ⟪pts i, pts j⟫ ^ m :=
            Finset.sum_comm
      rw [hstep]
      exact Finset.sum_nonneg fun r _ ↦
        sum_mul_inner_pow_nonneg pts m (fun i ↦ w i * (pts i).ofLp r)

/-- Positive semidefiniteness of the squared exponential kernel `seKernel θ` on
`EuclideanSpace ℝ (Fin n)` for every nonzero length scale $\theta \neq 0$. -/
theorem isPosSemidefKernel_seKernel {n : ℕ} {θ : ℝ} (hθ : θ ≠ 0) :
    IsPosSemidefKernel (seKernel (n := n) θ) := by
  refine ⟨seKernel_symm θ, fun k pts ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_kernelGram (seKernel_symm θ) pts, fun c ↦ ?_⟩
  have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  have h2θ2 : 2 * θ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hθ2
  let w : Fin k → ℝ := fun i ↦ c i * Real.exp (-‖pts i‖ ^ 2 / (2 * θ ^ 2))
  have hfact (i j : Fin k) :
      c i * (seKernel θ (pts i) (pts j) * c j) =
        w i * w j * Real.exp (⟪pts i, pts j⟫ / θ ^ 2) := by
    have hexp_arg :
        -‖pts i - pts j‖ ^ 2 / (2 * θ ^ 2) =
          (-‖pts i‖ ^ 2 / (2 * θ ^ 2) + -‖pts j‖ ^ 2 / (2 * θ ^ 2)) +
            ⟪pts i, pts j⟫ / θ ^ 2 := by
      rw [norm_sub_sq_real]
      field_simp [hθ2, h2θ2]
      ring
    rw [seKernel_def, hexp_arg, Real.exp_add, Real.exp_add]
    simp only [w]
    ring
  have hquad_eq :
      star c ⬝ᵥ (kernelGram (seKernel θ) pts *ᵥ c) =
        ∑ p ∈ Finset.univ ×ˢ Finset.univ,
          w p.1 * w p.2 * Real.exp (⟪pts p.1, pts p.2⟫ / θ ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGram_apply, Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ hfact p.1 p.2
  rw [hquad_eq]
  let term : Fin k × Fin k → ℕ → ℝ := fun p m ↦
    w p.1 * w p.2 * ((⟪pts p.1, pts p.2⟫ / θ ^ 2) ^ m / (m.factorial : ℝ))
  have hsum_term (p : Fin k × Fin k) : Summable (term p) :=
    (Real.summable_pow_div_factorial (⟪pts p.1, pts p.2⟫ / θ ^ 2)).mul_left (w p.1 * w p.2)
  have htsum_term (p : Fin k × Fin k) :
      (∑' m : ℕ, term p m) = w p.1 * w p.2 * Real.exp (⟪pts p.1, pts p.2⟫ / θ ^ 2) := by
    simpa only [term, NormedSpace.exp_eq_tsum_div, Real.exp_eq_exp_ℝ] using
      (tsum_mul_left (a := w p.1 * w p.2)
        (f := fun m : ℕ ↦ (⟪pts p.1, pts p.2⟫ / θ ^ 2) ^ m / (m.factorial : ℝ)))
  have hrewrite :
      (∑ p ∈ Finset.univ ×ˢ Finset.univ,
          w p.1 * w p.2 * Real.exp (⟪pts p.1, pts p.2⟫ / θ ^ 2)) =
        ∑' m : ℕ, ∑ p ∈ Finset.univ ×ˢ Finset.univ, term p m := by
    calc
      (∑ p ∈ Finset.univ ×ˢ Finset.univ,
          w p.1 * w p.2 * Real.exp (⟪pts p.1, pts p.2⟫ / θ ^ 2)) =
          ∑ p ∈ Finset.univ ×ˢ Finset.univ, ∑' m : ℕ, term p m := by
        refine Finset.sum_congr rfl fun p _ ↦ (htsum_term p).symm
      _ = ∑' m : ℕ, ∑ p ∈ Finset.univ ×ˢ Finset.univ, term p m :=
        (Summable.tsum_finsetSum fun p _ ↦ hsum_term p).symm
  rw [hrewrite]
  refine tsum_nonneg fun m ↦ ?_
  have hm_eq :
      (∑ p ∈ Finset.univ ×ˢ Finset.univ, term p m) =
        ((θ ^ 2) ^ m * (m.factorial : ℝ))⁻¹ *
          ∑ i : Fin k, ∑ j : Fin k, w i * w j * ⟪pts i, pts j⟫ ^ m := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [term, div_eq_mul_inv, mul_inv]
    ring
  rw [hm_eq]
  have hcoef : 0 ≤ ((θ ^ 2) ^ m * (m.factorial : ℝ))⁻¹ := by
    positivity
  exact mul_nonneg hcoef (sum_mul_inner_pow_nonneg pts m w)

/-- Continuity of `gpPosteriorMean (seKernel θ) pts σ y` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_gpPosteriorMean_seKernel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (pts : ι → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (y : ι → ℝ) :
    Continuous (gpPosteriorMean (seKernel θ) pts σ y) :=
  continuous_gpPosteriorMean (continuous_seKernel θ) pts σ y

/-- Joint continuity of `gpPosteriorCov (seKernel θ) pts σ` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_gpPosteriorCov_seKernel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (pts : ι → EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gpPosteriorCov (seKernel θ) pts σ p.1 p.2) :=
  continuous_gpPosteriorCov (continuous_seKernel θ) pts σ

/-- Continuity of `gpPosteriorVar (seKernel θ) pts σ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_gpPosteriorVar_seKernel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (pts : ι → EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Continuous (gpPosteriorVar (seKernel θ) pts σ) :=
  continuous_gpPosteriorVar (continuous_seKernel θ) pts σ

/-- Continuity of `gpPosteriorStd (seKernel θ) pts σ` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_gpPosteriorStd_seKernel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℝ) (pts : ι → EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Continuous (gpPosteriorStd (seKernel θ) pts σ) :=
  continuous_gpPosteriorStd (continuous_seKernel θ) pts σ

/-- For any nonempty sample index set `ι`, nonzero length scale $\theta \neq 0$, and nonzero noise
$\sigma \neq 0$, the posterior variance of `seKernel θ` satisfies the strict interior bounds
$0 < \sigma_t^2(x) < 1$ at every query point $x \in \mathbb{R}^n$. -/
theorem gpPosteriorVar_seKernel_strict_bounds {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {θ : ℝ} (hθ : θ ≠ 0) (pts : ι → EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gpPosteriorVar (seKernel θ) pts σ x ∧ gpPosteriorVar (seKernel θ) pts σ x < 1 := by
  have hk := isPosSemidefKernel_seKernel (n := n) hθ
  refine ⟨gpPosteriorVar_pos hk pts hσ (by simp), ?_⟩
  have hNoisy := posDef_gpNoisyCov_of_ne_zero hk pts hσ
  have hv_ne : kernelCrossVec (seKernel θ) pts x ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h0
    have hi₀ := congrFun h0 i₀
    simp only [kernelCrossVec_apply, Pi.zero_apply] at hi₀
    exact (seKernel_pos θ (pts i₀) x).ne' hi₀
  have hquad_pos :
      0 < star (kernelCrossVec (seKernel θ) pts x) ⬝ᵥ
        ((gpNoisyCov (seKernel θ) pts σ)⁻¹ *ᵥ kernelCrossVec (seKernel θ) pts x) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hNoisy.inv).2 hv_ne
  simp only [star_trivial] at hquad_pos
  rw [gpPosteriorVar_eq, seKernel_self]
  linarith

/-! ### Two-dimensional benchmark witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Two distinct benchmark training sites in `EuclideanSpace ℝ (Fin 2)`: the origin $(0, 0)$ and
the first standard basis vector $(1, 0)$. -/
noncomputable def seBenchmarkPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1]

/-- Benchmark query site $(0, 1) \in \mathbb{R}^2$ distinct from both training sites in
`seBenchmarkPts`. -/
noncomputable def seBenchmarkQuery : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

/-- Positive definiteness of the two-site noiseless Gram matrix
`kernelGram (seKernel θ) seBenchmarkPts` on `EuclideanSpace ℝ (Fin 2)` for every $\theta \neq 0$. -/
theorem posDef_kernelGram_seBenchmarkPts {θ : ℝ} (hθ : θ ≠ 0) :
    (kernelGram (seKernel θ) seBenchmarkPts).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_kernelGram (seKernel_symm θ) seBenchmarkPts, fun v hv ↦ ?_⟩
  have hpts_ne : seBenchmarkPts 0 ≠ seBenchmarkPts 1 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    simp [seBenchmarkPts] at h0
  let r : ℝ := seKernel θ (seBenchmarkPts 0) (seBenchmarkPts 1)
  have hr_pos : 0 < r := seKernel_pos θ _ _
  have hr_lt : r < 1 := seKernel_lt_one_of_ne hθ hpts_ne
  have hr_sq_lt : r ^ 2 < 1 := by nlinarith
  have hsymm : seKernel θ (seBenchmarkPts 1) (seBenchmarkPts 0) = r :=
    seKernel_symm θ _ _
  have hquad :
      star v ⬝ᵥ (kernelGram (seKernel θ) seBenchmarkPts *ᵥ v) =
        (v 0 + r * v 1) ^ 2 + (1 - r ^ 2) * v 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, kernelGram_apply,
      seKernel_self, hsymm]
    change v 0 * (1 * v 0 + r * v 1) + v 1 * (r * v 0 + 1 * v 1) =
      (v 0 + r * v 1) ^ 2 + (1 - r ^ 2) * v 1 ^ 2
    ring
  rw [hquad]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro hv0
      apply hv
      ext i
      fin_cases i <;> assumption
    rw [hv1]
    simpa using sq_pos_of_ne_zero hv0
  · have hterm2 : 0 < (1 - r ^ 2) * v 1 ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero hv1)
    nlinarith [sq_nonneg (v 0 + r * v 1)]

/-- Concrete non-vacuity check on `EuclideanSpace ℝ (Fin 2)` with `seKernel 1`, two distinct
training points `seBenchmarkPts`, unit noise $\sigma = 1$, and query point `seBenchmarkQuery`:
the posterior variance satisfies $0 < \sigma_t^2(x) < 1$ (and simultaneously noiseless
interpolation holds on the same points). -/
theorem seKernel_fin_two_posteriorVar_strict_bounds :
    0 < gpPosteriorVar (seKernel 1) seBenchmarkPts 1 seBenchmarkQuery ∧
      gpPosteriorVar (seKernel 1) seBenchmarkPts 1 seBenchmarkQuery < 1 ∧
      (∀ (y : Fin 2 → ℝ) (i : Fin 2),
        gpPosteriorMean (seKernel 1) seBenchmarkPts 0 y (seBenchmarkPts i) = y i) ∧
      (∀ i : Fin 2, gpPosteriorVar (seKernel 1) seBenchmarkPts 0 (seBenchmarkPts i) = 0) := by
  have hbounds := gpPosteriorVar_seKernel_strict_bounds one_ne_zero seBenchmarkPts one_ne_zero
    seBenchmarkQuery
  have hK := posDef_kernelGram_seBenchmarkPts one_ne_zero
  exact ⟨hbounds.1, hbounds.2, fun y i ↦ gpPosteriorMean_pts_zero_noise hK y i,
    fun i ↦ gpPosteriorVar_pts_zero_noise hK i⟩

end SquaredExponentialKernel

end Papers.arxiv_2510_10984
