module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, "Hierarchical Gaussian Random
   Fields for Multilevel Markov Chain Monte Carlo: Coupling Stochastic Partial Differential
   Equation and The Karhunen-Loève Decomposition", arXiv:2503.13830 (v1),
   https://arxiv.org/abs/2503.13830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Single-Level Karhunen–Loève and SPDE Gaussian Random Field Samplers

This module formalizes Section 2 of Sohail Reddy's paper (`formulation.tex`, lines 1–125):

* Covariance square-root sampling $\theta = \mathcal{C}^{1/2}\xi$,
* Continuous and discrete Karhunen–Loève (KL) expansions (`mercerKernel`, `klContinuousSample`,
  `spectralCovMatrix`, `klDiscreteSample`) and their mean/covariance identities,
* The SPDE normalizing constant $g$, Matérn covariance kernel $\mathcal{C}_M$, and its exact
  $\nu = 1/2$ specialization to the decaying exponential kernel $\sigma^2 \exp(-\kappa\|x - y\|)$
  (together with a counterexample documenting the sign discrepancy in `Eq:expcov`),
* The discrete finite-element SPDE sampler
  $\theta_h = -g \mathcal{A}_h^{-1}\mathcal{M}_h^{1/2}\xi_h$
  and its distributional equivalence to the discrete KL sampler.

## Main declarations

* `Papers.arxiv_2503_13830.hasLaw_stdCovSample`: distributional law of $\mathcal{C}^{1/2}\xi$.
* `Papers.arxiv_2503_13830.integral_mercerKernel_mul_eigenfun`: integral eigenvalue identity for
  finite Mercer kernels.
* `Papers.arxiv_2503_13830.hasLaw_klDiscreteSample`: Gaussian law of the discrete KL expansion.
* `Papers.arxiv_2503_13830.maternCov_half`: exact reduction of the Matérn covariance kernel at
  $\nu = 1/2$ to $\sigma^2 \exp(-\kappa \|x - y\|)$.
* `Papers.arxiv_2503_13830.hasLaw_spdeDiscreteSample` and
  `Papers.arxiv_2503_13830.spde_kl_cov_eq`: Gaussian law of the discrete SPDE sampler and its
  covariance equivalence with the discrete KL sampler.

## Source correspondence

* `formulation.tex`, Section 2 (`sec:grfs`, lines 4–9): Eq. `Eq:StdSampling`.
* `formulation.tex`, Section 2.1 (`subsec:samptech:KLE`, lines 14–63): Eqs. `Eq:cov:kernel-decomp`,
  `Eq:KL:mean`, `Eq:KL:cov`, `Eq:KL:kernel-integral`, `Eq:KL:continuous`, `Eq:cov:spec-decomp`,
  `Eq:KL:discrete`.
* `formulation.tex`, Section 2.2 (`subsec:samptech:SPDE`, lines 68–125): Eqs. `Eq:cov:operator`,
  `Eq:spde:g`, `Eq:matern`, `Eq:expcov`, Problem 1 (`Eq:SPDE:H1`), Eqs. `Eq:cov:discrete`,
  `Eq:cov:discrete:std`.

## Formalization Notes

* `formulation.tex`, Eq. `Eq:expcov` (line 84): states $\mathcal{C}_E(x,y) \propto \sigma^2
  \exp(\kappa \|x - y\|)$ with a positive exponent; evaluating Eq. `Eq:matern` at $\nu = 1/2$
  yields $\sigma^2 \exp(-\kappa \|x - y\|)$ (`maternCov_half`), and the positive-sign expression
  fails positive semidefiniteness (`expCov_positive_sign_not_posSemidef`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2503_13830

private lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

section StdSampling

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Sampling a centered Gaussian random vector via a square-root factor $\mathcal{C}^{1/2}$:
$\theta = \mathcal{C}^{1/2}\xi$. -/
def stdCovSample (C_sqrt : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  C_sqrt.toEuclideanLin ξ

/-- If $\xi \sim \mathcal{N}(0, I)$ and $\mathcal{C}^{1/2} (\mathcal{C}^{1/2})^T = \mathcal{C}$,
then $\mathcal{C}^{1/2} \xi \sim \mathcal{N}(0, \mathcal{C})$. -/
theorem hasLaw_stdCovSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C_sqrt C : Matrix ι ι ℝ} (hξ : HasLaw ξ (multivariateGaussian 0 1) P)
    (hfac : C_sqrt * C_sqrtᵀ = C) :
    HasLaw (fun ω ↦ stdCovSample C_sqrt (ξ ω)) (multivariateGaussian 0 C) P where
  aemeasurable :=
    C_sqrt.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable hξ.aemeasurable
  map_eq := by
    have hcomp : (fun ω ↦ stdCovSample C_sqrt (ξ ω)) =
        (⇑C_sqrt.toEuclideanLin.toContinuousLinearMap) ∘ ξ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      C_sqrt.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hξ.aemeasurable,
      hξ.map_eq]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one C_sqrt 0
    simpa only [map_zero, add_zero, Matrix.mul_one, hfac,
      LinearMap.coe_toContinuousLinearMap'] using haff

/-- Specializing `hasLaw_stdCovSample` to the continuous-functional-calculus square root
`CFC.sqrt C` of a positive-semidefinite covariance matrix `C`. -/
theorem hasLaw_cfcSqrt_sample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hξ : HasLaw ξ (multivariateGaussian 0 1) P) (hC : C.PosSemidef) :
    HasLaw (fun ω ↦ stdCovSample (CFC.sqrt C) (ξ ω)) (multivariateGaussian 0 C) P :=
  hasLaw_stdCovSample hξ hC.sqrt_mul_transpose_sqrt

end StdSampling

section ContinuousKL

variable {X : Type*} [MeasurableSpace X] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Finite/truncated Mercer kernel expansion $\mathcal{C}(x, y) = \sum_{k} \lambda_k \psi_k(x)
\psi_k(y)$. -/
def mercerKernel (lam : κ → ℝ) (ψ : κ → X → ℝ) (x y : X) : ℝ :=
  ∑ k : κ, lam k * ψ k x * ψ k y

/-- The Karhunen–Loève coefficient $\zeta = \int_X \theta(x)\psi(x)\,d\mu(x)$ obtained by
projecting a centered random field $\theta$ onto an eigenfunction $\psi$. -/
def klCoeff (μ : Measure X) (θ ψ : X → ℝ) : ℝ :=
  ∫ x, θ x * ψ x ∂μ

/-- Integral eigenvalue relation $\int_X \mathcal{C}(x, y)\psi_i(x)\,d\mu(x) = \lambda_i \psi_i(y)$
for $L^2(\mu)$-orthonormal eigenfunctions $\{\psi_k\}$. -/
theorem integral_mercerKernel_mul_eigenfun {μ : Measure X} {lam : κ → ℝ} {ψ : κ → X → ℝ}
    {y : X} (hint : ∀ k i : κ, Integrable (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) μ)
    (hortho : ∀ k i : κ, ∫ x, ψ k x * ψ i x ∂μ = if k = i then 1 else 0)
    (i : κ) :
    ∫ x, mercerKernel lam ψ x y * ψ i x ∂μ = lam i * ψ i y := by
  have hsum : (fun x ↦ mercerKernel lam ψ x y * ψ i x) =
      fun x ↦ ∑ k : κ, lam k * ψ k x * ψ k y * ψ i x := by
    ext x
    simp only [mercerKernel, Finset.sum_mul]
  rw [hsum, integral_finset_sum_real _ _ (fun k _ ↦ hint k i)]
  have hterm : ∀ k : κ,
      ∫ x, lam k * ψ k x * ψ k y * ψ i x ∂μ = (lam k * ψ k y) * (if k = i then 1 else 0) := by
    intro k
    have hrew : (fun x ↦ lam k * ψ k x * ψ k y * ψ i x) =
        fun x ↦ (lam k * ψ k y) * (ψ k x * ψ i x) := by
      ext x
      ring
    rw [hrew, integral_const_mul, hortho k i]
  simp_rw [hterm]
  simp

/-- A truncated continuous Karhunen–Loève field $\theta(x) = \sum_i \xi_i \sqrt{\lambda_i}
\psi_i(x)$. -/
def klContinuousSample (lam : κ → ℝ) (ψ : κ → X → ℝ) (ξ : κ → ℝ) (x : X) : ℝ :=
  ∑ i : κ, ξ i * Real.sqrt (lam i) * ψ i x

omit [MeasurableSpace X] in
/-- Second-moment covariance identity for `klContinuousSample`: when $\xi$ has centered
uncorrelated unit-variance coordinates and $\lambda_i \ge 0$, the covariance of $\theta(x)$ and
$\theta(y)$ equals the Mercer kernel $\mathcal{C}(x, y)$. -/
theorem klContinuousSample_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (ψ : κ → X → ℝ) {ξ : Ω → κ → ℝ}
    (hint : ∀ i j : κ, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hcov : ∀ i j : κ, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0)
    (x y : X) :
    ∫ ω, klContinuousSample lam ψ (ξ ω) x * klContinuousSample lam ψ (ξ ω) y ∂P =
      mercerKernel lam ψ x y := by
  have hexp : ∀ ω, klContinuousSample lam ψ (ξ ω) x * klContinuousSample lam ψ (ξ ω) y =
      ∑ i : κ, ∑ j : κ,
        (Real.sqrt (lam i) * Real.sqrt (lam j) * ψ i x * ψ j y) * (ξ ω i * ξ ω j) := by
    intro ω
    simp only [klContinuousSample, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finset_sum_real]
  · simp_rw [integral_finset_sum_real _ _ (fun j _ ↦ (hint _ j).const_mul _),
      integral_const_mul]
    simp_rw [hcov]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      Real.sqrt (lam i) * Real.sqrt (lam i) * ψ i x * ψ i y
          = (Real.sqrt (lam i) * Real.sqrt (lam i)) * ψ i x * ψ i y := by ring
      _ = lam i * ψ i x * ψ i y := by rw [Real.mul_self_sqrt (hlam i)]
  · intro i _
    exact integrable_finset_sum_real _ _ fun j _ ↦ (hint i j).const_mul _

end ContinuousKL

section DiscreteKL

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Discrete spectral covariance matrix $\mathcal{C}_h = \sum_{i=1}^m \lambda_i \hat{\psi}_i
\hat{\psi}_i^T = \hat{\Psi} \mathrm{diag}(\lambda) \hat{\Psi}^T$. -/
def spectralCovMatrix (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Psi * Matrix.diagonal lam * Psiᵀ

/-- Discrete spectral covariance square root $\mathcal{C}_h^{1/2} = \sum_{i=1}^m \sqrt{\lambda_i}
\hat{\psi}_i \hat{\psi}_i^T = \hat{\Psi} \mathrm{diag}(\sqrt{\lambda}) \hat{\Psi}^T$. -/
def spectralCovSqrt (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise expansion of `spectralCovMatrix` as a sum of rank-one outer products
$\sum_i \lambda_i \hat{\psi}_i \hat{\psi}_i^T$. -/
theorem spectralCovMatrix_apply (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) (r s : ι) :
    spectralCovMatrix lam Psi r s = ∑ i : κ, lam i * Psi r i * Psi s i := by
  simp only [spectralCovMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [DecidableEq ι] in
/-- When $\hat{\Psi}$ has orthonormal columns ($\hat{\Psi}^T \hat{\Psi} = I$) and $\lambda_i \ge 0$,
`spectralCovSqrt` squares to `spectralCovMatrix`. -/
theorem spectralCovSqrt_mul_transpose_self {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {Psi : Matrix ι κ ℝ} (hPsi : Psiᵀ * Psi = 1) :
    spectralCovSqrt lam Psi * (spectralCovSqrt lam Psi)ᵀ = spectralCovMatrix lam Psi := by
  unfold spectralCovSqrt spectralCovMatrix
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hlam i)]
    · simp [hij]
  calc
    (Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ) *
        (Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ)ᵀ
        = Psi * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * (Psiᵀ * Psi) *
            Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) * Psiᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = Psi * (Matrix.diagonal (fun i ↦ Real.sqrt (lam i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (lam i))) * Psiᵀ := by
          rw [hPsi, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Psi * Matrix.diagonal lam * Psiᵀ := by rw [hdiag]

omit [Fintype ι] [DecidableEq ι] in
/-- `spectralCovMatrix` is positive semidefinite whenever $\lambda_i \ge 0$. -/
theorem spectralCovMatrix_posSemidef [Finite ι] {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Psi : Matrix ι κ ℝ) : (spectralCovMatrix lam Psi).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have hdiag : (Matrix.diagonal lam).PosSemidef := Matrix.PosSemidef.diagonal hlam
  simpa only [spectralCovMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same Psi

/-- Discrete Karhunen–Loève realization $\theta_h = \sum_{i} \sqrt{\lambda_i}\langle\hat{\psi}_i,
\xi\rangle \hat{\psi}_i = \mathcal{C}_h^{1/2}\xi$. -/
def klDiscreteSample (lam : κ → ℝ) (Psi : Matrix ι κ ℝ) (ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (spectralCovSqrt lam Psi).toEuclideanLin ξ

/-- Coordinate expansion $\theta_h(r) = \sum_i \sqrt{\lambda_i} (\sum_s \hat{\psi}_{s,i} \xi_s)
\hat{\psi}_{r,i}$. -/
theorem klDiscreteSample_apply (lam : κ → ℝ) (Psi : Matrix ι κ ℝ)
    (ξ : EuclideanSpace ℝ ι) (r : ι) :
    klDiscreteSample lam Psi ξ r =
      ∑ i : κ, Real.sqrt (lam i) * (∑ s : ι, Psi s i * ξ s) * Psi r i := by
  change ((spectralCovSqrt lam Psi) *ᵥ ξ.ofLp) r = _
  simp only [Matrix.mulVec, dotProduct, spectralCovSqrt, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  calc
    (∑ x : ι, ∑ i : κ, Psi r i * Real.sqrt (lam i) * Psi x i * ξ.ofLp x)
        = ∑ i : κ, ∑ x : ι, Psi r i * Real.sqrt (lam i) * Psi x i * ξ.ofLp x :=
      Finset.sum_comm
    _ = ∑ i : κ, Real.sqrt (lam i) * (∑ s : ι, Psi s i * ξ s) * Psi r i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring

/-- The discrete Karhunen–Loève sampler has exact law $\mathcal{N}(0, \mathcal{C}_h)$ when
$\xi \sim \mathcal{N}(0, I)$ and $\hat{\Psi}^T \hat{\Psi} = I$. -/
theorem hasLaw_klDiscreteSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Psi : Matrix ι κ ℝ} (hPsi : Psiᵀ * Psi = 1)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ klDiscreteSample lam Psi (ξ ω))
      (multivariateGaussian 0 (spectralCovMatrix lam Psi)) P :=
  hasLaw_stdCovSample hξ (spectralCovSqrt_mul_transpose_self hlam hPsi)

/-- Under a bilinear form matrix $\mathcal{M}$, the modal inner product
$(\hat{\psi}, \xi)_{\mathcal{M}} = \hat{\psi}^T \mathcal{M} \xi$ for $\xi \sim \mathcal{N}(0, I)$
has scalar normal law $\mathcal{N}(0, \|\mathcal{M}\hat{\psi}\|^2)$. -/
theorem hasLaw_modalBilinearInner {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    (M : Matrix ι ι ℝ)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) (ψ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪M.toEuclideanLin ψ, ξ ω⟫)
      (gaussianReal 0 (⟪M.toEuclideanLin ψ, M.toEuclideanLin ψ⟫).toNNReal) P where
  aemeasurable := (innerSL ℝ (M.toEuclideanLin ψ)).measurable.comp_aemeasurable hξ.aemeasurable
  map_eq := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (M.toEuclideanLin ψ)
    have hcomp : (fun ω ↦ ⟪M.toEuclideanLin ψ, ξ ω⟫) = L ∘ ξ := rfl
    have hfn : (⇑L : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ⟪M.toEuclideanLin ψ, x⟫ := by
      ext x
      simp [L]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hξ.aemeasurable,
      hξ.map_eq, hfn]
    have h1 : (1 : Matrix ι ι ℝ).toEuclideanLin (M.toEuclideanLin ψ) = M.toEuclideanLin ψ := by
      simp [Matrix.toEuclideanLin]
    have hmap := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (M.toEuclideanLin ψ) Matrix.PosSemidef.one
    simpa only [inner_zero_right, h1] using hmap

end DiscreteKL

section MaternAndSPDE

/-- The SPDE normalizing constant $g = (4\pi)^{d/4}\kappa^\nu\sqrt{\Gamma(\nu+d/2)/\Gamma(\nu)}$
imposing unit marginal variance (`Eq:spde:g`). -/
def spdeNormConst (d : ℕ) (κ ν : ℝ) : ℝ :=
  (4 * Real.pi) ^ ((d : ℝ) / 4) * κ ^ ν *
    Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν)

/-- For $\kappa > 0$ and $\nu > 0$, the SPDE normalizing constant $g$ is strictly positive. -/
theorem spdeNormConst_pos (d : ℕ) {κ ν : ℝ} (hκ : 0 < κ) (hν : 0 < ν) :
    0 < spdeNormConst d κ ν := by
  unfold spdeNormConst
  have h1 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < κ ^ ν := Real.rpow_pos_of_pos hκ _
  have h3 : 0 < Real.Gamma (ν + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h4 : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have h5 : 0 < Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν) :=
    Real.sqrt_pos.mpr (div_pos h3 h4)
  exact mul_pos (mul_pos h1 h2) h5

/-- Integral representation of the modified Bessel function of the second kind $K_\nu(z) =
\int_0^\infty e^{-z \cosh t} \cosh(\nu t)\,dt$ for $z > 0$. -/
def besselK (ν z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)

/-- Closed-form evaluation $K_{1/2}(z) = \sqrt{\frac{\pi}{2z}} e^{-z}$ for $z > 0$ (and totalized
to `0` on both sides for $z \le 0$), via the substitution $u = \sinh(t/2)$ and the half-line
Gaussian integral $\int_0^\infty e^{-2zu^2}\,du$. -/
theorem besselK_half (z : ℝ) :
    besselK (1 / 2) z = Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by
  unfold besselK
  let f : ℝ → ℝ := fun t ↦ Real.sinh (t / 2)
  let f' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.cosh (t / 2)
  let g : ℝ → ℝ := fun u ↦ 2 * Real.exp (-z) * Real.exp (-(2 * z) * u ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ioi 0) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (Real.sinh ∘ fun s : ℝ ↦ s / 2)
        (Real.cosh (t / 2) * (1 / 2 : ℝ)) t :=
      (Real.hasDerivAt_sinh (t / 2)).comp t h1
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioi 0) := fun a _ b _ hab ↦ by
    have h : a / 2 = b / 2 := Real.sinh_injective hab
    linarith
  have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← Real.sinh_zero]
      exact Real.sinh_strictMono (by linarith)
    · intro hu
      refine ⟨2 * Real.arsinh u, ?_, by simp [Real.sinh_arsinh]⟩
      have hpos : 0 < Real.arsinh u := by
        rw [← Real.arsinh_zero]
        exact Real.arsinh_strictMono hu
      linarith
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g
  rw [himg] at hsubst
  have hrewrite :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t)) =
      ∫ t in Set.Ioi (0 : ℝ), |f' t| • g (f t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hfpos : 0 < f' t := by
      have : 0 < Real.cosh (t / 2) := Real.cosh_pos _
      positivity
    have hcosh : Real.cosh t = 1 + 2 * (Real.sinh (t / 2)) ^ 2 := by
      have h2 := Real.cosh_two_mul (t / 2)
      have hsq : Real.cosh (t / 2) ^ 2 = 1 + Real.sinh (t / 2) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
      have hmul : 2 * (t / 2) = t := by ring
      rw [hmul] at h2
      linarith
    have hhalf : (1 / 2 : ℝ) * t = t / 2 := by ring
    have harg : -z * (1 + 2 * Real.sinh (t / 2) ^ 2) =
        -z + -(2 * z) * Real.sinh (t / 2) ^ 2 := by ring
    simp only [smul_eq_mul, abs_of_pos hfpos, f', g, f]
    rw [hcosh, hhalf, harg, Real.exp_add]
    ring
  rw [hrewrite, ← hsubst]
  have hgauss : ∫ u in Set.Ioi (0 : ℝ), g u =
      2 * Real.exp (-z) * (Real.sqrt (Real.pi / (2 * z)) / 2) := by
    simp only [g, integral_const_mul, integral_gaussian_Ioi (2 * z)]
  rw [hgauss]
  ring

/-- The Matérn covariance kernel $\mathcal{C}_M(x, y)$ with marginal variance $\sigma^2$,
inverse correlation length $\kappa > 0$, and smoothness $\nu > 0$ (`Eq:matern`). -/
def maternCov {d : ℕ} (σSq κ ν : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = y then σSq
  else (σSq / (2 ^ (ν - 1) * Real.Gamma ν)) * (κ * ‖x - y‖) ^ ν * besselK ν (κ * ‖x - y‖)

/-- At $\nu = 1/2$, the Matérn covariance kernel reduces identically to the decaying
exponential kernel $\sigma^2 \exp(-\kappa \|x - y\|)$. -/
theorem maternCov_half {d : ℕ} (σSq : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    maternCov σSq κ (1 / 2) x y = σSq * Real.exp (-κ * ‖x - y‖) := by
  unfold maternCov
  split_ifs with hxy
  · simp [hxy]
  · have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hz : 0 < κ * ‖x - y‖ := mul_pos hκ hdist
    rw [besselK_half (κ * ‖x - y‖)]
    have hgam : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    have hpow : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt 2)⁻¹ := by
      have harg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
      rw [harg, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hrpow : (κ * ‖x - y‖) ^ (1 / 2 : ℝ) = Real.sqrt (κ * ‖x - y‖) :=
      (Real.sqrt_eq_rpow _).symm
    rw [hgam, hpow, hrpow, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hne3 : Real.sqrt (κ * ‖x - y‖) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have hneg : -(κ * ‖x - y‖) = -κ * ‖x - y‖ := by ring
    rw [hneg]
    field_simp [hne1, hne2, hne3]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring

/-- Source erratum witness (`formulation.tex`, Eq. `Eq:expcov`, line 84): for $\sigma^2 > 0$,
$\kappa > 0$, and $x \neq y$, the $\nu = 1/2$ specialization $\sigma^2 \exp(-\kappa\|x - y\|)$ of
the Matérn kernel strictly disagrees with the source's positive-sign expression
$\sigma^2 \exp(\kappa \|x - y\|)$. -/
theorem maternCov_half_ne_source_expCov {d : ℕ} {σSq κ : ℝ} (hσ : 0 < σSq) (hκ : 0 < κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    maternCov σSq κ (1 / 2) x y ≠ σSq * Real.exp (κ * ‖x - y‖) := by
  rw [maternCov_half σSq hκ]
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlt : -κ * ‖x - y‖ < κ * ‖x - y‖ := by nlinarith
  exact ne_of_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) hσ)

/-- Two-point Gram matrix failure of positive semidefiniteness for the positive-sign exponential
formula $K_{\text{bad}}(x, y) = \sigma^2 \exp(\kappa \|x - y\|)$ when $\sigma^2 > 0$, $\kappa > 0$,
and $x \neq y$: evaluating the quadratic form at $(1, -1)$ yields $2\sigma^2(1 - e^{\kappa\|x-y\|})
< 0$. -/
theorem expCov_positive_sign_not_posSemidef {d : ℕ} {σSq κ : ℝ} (hσ : 0 < σSq) (hκ : 0 < κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ¬ (Matrix.of fun i j : Fin 2 ↦
        σSq * Real.exp (κ * ‖(![x, y] i) - (![x, y] j)‖)).PosSemidef := by
  intro hpsd
  have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero, mul_zero,
    Real.exp_zero, norm_sub_rev, star_trivial] at hnonneg
  have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : 1 < Real.exp (κ * ‖x - y‖) := Real.one_lt_exp_iff.mpr (mul_pos hκ hdist)
  nlinarith

section DiscreteSPDE

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Discrete SPDE right-hand side forcing vector $\zeta_h = \mathcal{M}_h^{1/2} \xi_h$. -/
def spdeForcing (M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (CFC.sqrt M).toEuclideanLin ξ

/-- Discrete SPDE spatial white noise $\mathcal{W}_h = \mathcal{M}_h^{-1} \zeta_h =
\mathcal{M}_h^{-1/2} \xi_h$. -/
def spdeWhiteNoise (M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (M⁻¹ * CFC.sqrt M).toEuclideanLin ξ

/-- Discrete SPDE GRF realization $\theta_h = -g \mathcal{A}_h^{-1} \mathcal{M}_h^{1/2} \xi_h$
(`Eq:cov:discrete:std`). -/
def spdeDiscreteSample (g : ℝ) (A M : Matrix ι ι ℝ) (ξ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ((-g) • (A⁻¹ * CFC.sqrt M)).toEuclideanLin ξ

/-- For $\mathcal{M}_h \succeq 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete forcing satisfies
$\zeta_h \sim \mathcal{N}(0, \mathcal{M}_h)$. -/
theorem hasLaw_spdeForcing {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeForcing M (ξ ω)) (multivariateGaussian 0 M) P :=
  hasLaw_cfcSqrt_sample hξ hM

/-- For $\mathcal{M}_h \succ 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete white noise
satisfies $\mathcal{W}_h \sim \mathcal{N}(0, \mathcal{M}_h^{-1})$ (`formulation.tex`, line 118). -/
theorem hasLaw_spdeWhiteNoise {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeWhiteNoise M (ξ ω)) (multivariateGaussian 0 M⁻¹) P := by
  refine hasLaw_stdCovSample hξ ?_
  have hsq : CFC.sqrt M * (CFC.sqrt M)ᵀ = M := hM.posSemidef.sqrt_mul_transpose_sqrt
  have hsymm : M⁻¹ᵀ = M⁻¹ := Matrix.IsSymm.inv hM.posSemidef.isHermitian
  have hunit : IsUnit M := hM.isUnit
  calc
    (M⁻¹ * CFC.sqrt M) * (M⁻¹ * CFC.sqrt M)ᵀ
        = M⁻¹ * (CFC.sqrt M * (CFC.sqrt M)ᵀ) * M⁻¹ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M⁻¹ * M * M⁻¹ := by rw [hsq, hsymm]
    _ = M⁻¹ := by
          rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
            Matrix.one_mul]

/-- For $\mathcal{M}_h \succeq 0$ and $\xi_h \sim \mathcal{N}(0, I)$, the discrete SPDE sample
$\theta_h = -g\mathcal{A}_h^{-1}\mathcal{M}_h^{1/2}\xi_h$ has Gaussian law
$\mathcal{N}(0, g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T})$. -/
theorem hasLaw_spdeDiscreteSample {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {g : ℝ} {A M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ spdeDiscreteSample g A M (ξ ω))
      (multivariateGaussian 0 (g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ))) P := by
  refine hasLaw_stdCovSample hξ ?_
  have hsq : CFC.sqrt M * (CFC.sqrt M)ᵀ = M := hM.sqrt_mul_transpose_sqrt
  calc
    ((-g) • (A⁻¹ * CFC.sqrt M)) * ((-g) • (A⁻¹ * CFC.sqrt M))ᵀ
        = ((-g) * (-g)) • (A⁻¹ * (CFC.sqrt M * (CFC.sqrt M)ᵀ) * A⁻¹ᵀ) := by
          simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = g ^ 2 • (A⁻¹ * M * A⁻¹ᵀ) := by
          rw [hsq]
          ring_nf

/-- Equivalence between discrete SPDE and discrete KL covariance laws (`formulation.tex`,
line 124): when $\mathcal{A}_h = \hat{\Psi} \mathrm{diag}(\mu) \hat{\Psi}^T$ with
orthogonal $\hat{\Psi}$ and $\mu_i \neq 0$, and $\mathcal{M}_h = I$, the SPDE covariance
$g^2 \mathcal{A}_h^{-1} \mathcal{M}_h \mathcal{A}_h^{-T}$ equals the KL covariance
$\sum_i (g / \mu_i)^2 \hat{\psi}_i \hat{\psi}_i^T$. -/
theorem spde_kl_cov_eq {g : ℝ} {μ : ι → ℝ} (hμ : ∀ i, μ i ≠ 0)
    {Psi : Matrix ι ι ℝ} (hPsiL : Psiᵀ * Psi = 1) (hPsiR : Psi * Psiᵀ = 1)
    {A : Matrix ι ι ℝ} (hA : A = Psi * Matrix.diagonal μ * Psiᵀ) :
    g ^ 2 • (A⁻¹ * (1 : Matrix ι ι ℝ) * A⁻¹ᵀ) =
      spectralCovMatrix (fun i ↦ (g / μ i) ^ 2) Psi := by
  have hAinv : A⁻¹ = Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hA]
    have hdiag_inv : Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hμ i]
      · simp [hij]
    calc
      (Psi * Matrix.diagonal μ * Psiᵀ) * (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)
          = Psi * Matrix.diagonal μ * (Psiᵀ * Psi) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Psi * (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) * Psiᵀ := by
            rw [hPsiL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hPsiR]
  have hdiag : Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) =
      Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sq]
    · simp [hij]
  rw [Matrix.mul_one, hAinv]
  unfold spectralCovMatrix
  calc
    g ^ 2 • ((Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) *
        (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ)ᵀ)
        = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹) * (Psiᵀ * Psi) *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹) * Psiᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
    _ = g ^ 2 • (Psi * Matrix.diagonal (fun i ↦ (μ i)⁻¹ ^ 2) * Psiᵀ) := by
          rw [hPsiL, Matrix.mul_one]
          simp only [Matrix.mul_assoc, hdiag]
    _ = Psi * Matrix.diagonal (fun i ↦ (g / μ i) ^ 2) * Psiᵀ := by
          ext r s
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [div_eq_mul_inv]
          ring

end DiscreteSPDE

end MaternAndSPDE

end Papers.arxiv_2503_13830
