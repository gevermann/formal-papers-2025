module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Geometric Gaussian Approximations: Definitions and Basic Properties

This module formalizes Section 2 ("Geometric Gaussian Approximations") of Nathaël Da Costa,
Bálint Mucsányi, and Philipp Hennig, *Geometric Gaussian Approximations of Probability
Distributions* (`arXiv:2507.00616v1`):

* **Definition 1 (`\label{def:ga}`, `main.tex:71-73`)**: Gaussian Approximations on $\mathbb{R}^d$
  (`gaussianApprox`, `IsGaussianApprox`, `IsNondegenerateGaussianApprox`), together with the
  Laplace approximation (`laplaceApprox`, `negLogGaussianPDF`) and its exactness when the target
  posterior is Gaussian (`negLogGaussianPDF_eq_quadratic_add_const`,
  `negLogGaussianPDF_min_at_mean`, `laplaceApprox_gaussian_exact`, `main.tex:80-85`).
* **Definition 2 (`main.tex:87-89`)**: Reparametrised Gaussian Approximations (`reparamGA`,
  `IsReparamGA`), defined as pushforwards $\boldsymbol{\varphi}_* \mathcal{N}(\boldsymbol{\mu},
  \boldsymbol{\Sigma})$ by smooth diffeomorphisms $\boldsymbol{\varphi}\colon \mathbb{R}^d \to
  \mathbb{R}^d$.
* **Definition 3 (`main.tex:97-99`)**: Riemannian Gaussian Approximations (`riemannGA`,
  `IsRiemannGA`), defined as pushforwards
  $\boldsymbol{\exp}_{\boldsymbol{\mu}*} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ by the
  exponential map $\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon T_{\boldsymbol{\mu}}\mathbb{R}^d \to
  \mathbb{R}^d$ under a smooth Riemannian metric $g$ on $\mathbb{R}^d$, represented cleanly on
  `TauCeti.WithMetric g`.
-/

public section

namespace Papers.arxiv_2507_00616

open Bundle CovariantDerivative Manifold MeasureTheory Matrix ProbabilityTheory Real TauCeti
open scoped ContDiff ENNReal Manifold MatrixOrder RealInnerProductSpace

noncomputable section

/-! ### Canonical Euclidean and Manifold Carriers on $\mathbb{R}^d$ -/

/-- Canonical carrier for $\mathbb{R}^d$ equipped with the standard Euclidean inner product. -/
abbrev EuclideanSpaceD (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The boundaryless model with corners `𝓘(ℝ, ℝ^d)` on `EuclideanSpace ℝ (Fin d)`. -/
abbrev EuclideanModel (d : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin d))

/-- A smooth ($C^\infty$) diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$.
-/
abbrev EuclideanDiffeomorph (d : ℕ) : Type :=
  Diffeomorph (EuclideanModel d) (EuclideanModel d) (EuclideanSpaceD d) (EuclideanSpaceD d) ∞

/-- A smooth ($C^\infty$) Riemannian metric $g$ on $\mathbb{R}^d$. -/
abbrev EuclideanRiemannianMetric (d : ℕ) : Type :=
  Bundle.ContMDiffRiemannianMetric (EuclideanModel d) ∞ (EuclideanSpaceD d)
    (fun x : EuclideanSpaceD d ↦ TangentSpace (EuclideanModel d) x)

/-- The standard Euclidean Riemannian metric $g_e$ on $\mathbb{R}^d$ viewed as a $C^\infty$
Riemannian metric (`main.tex:107`). -/
def euclideanMetric (d : ℕ) : EuclideanRiemannianMetric d where
  inner := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).inner
  symm := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).symm
  pos := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).pos
  isVonNBounded := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).isVonNBounded
  contMDiff x :=
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).contMDiff x).of_le
      (by decide : (∞ : ℕ∞ω) ≤ ω)

/-- The fiberwise inner product of `euclideanMetric d` is the standard Euclidean inner product. -/
@[simp]
theorem euclideanMetric_inner {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (euclideanMetric d).inner x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  rfl

/-- The identity map from `WithMetric (euclideanMetric d)` to `EuclideanSpaceD d` is a Riemannian
isometry. -/
def withMetricEuclideanIsometry (d : ℕ) :
    TauCeti.RiemannianIsometry (EuclideanModel d) (EuclideanModel d)
      (TauCeti.WithMetric (euclideanMetric d)) (EuclideanSpaceD d) where
  toDiffeomorph := TauCeti.WithMetric.diffeomorph (euclideanMetric d) ∞
  inner_mfderiv' x v w := by
    rw [TauCeti.WithMetric.inner_def]
    have hcoe : (⇑(TauCeti.WithMetric.diffeomorph (euclideanMetric d) ∞) :
        TauCeti.WithMetric (euclideanMetric d) → EuclideanSpaceD d) = WithMetric.ofWithMetric :=
      TauCeti.WithMetric.coe_diffeomorph (g := euclideanMetric d) ∞
    rw [hcoe]
    change inner ℝ (mfderiv (EuclideanModel d) (EuclideanModel d) WithMetric.ofWithMetric x v)
        (mfderiv (EuclideanModel d) (EuclideanModel d) WithMetric.ofWithMetric x w) =
      (euclideanMetric d).inner x.ofWithMetric
        (mfderiv (EuclideanModel d) (EuclideanModel d) WithMetric.ofWithMetric x v)
        (mfderiv (EuclideanModel d) (EuclideanModel d) WithMetric.ofWithMetric x w)
    rw [euclideanMetric_inner]
    rfl

/-- `withMetricEuclideanIsometry` acts as `WithMetric.ofWithMetric`. -/
@[simp]
theorem withMetricEuclideanIsometry_apply {d : ℕ} (x : TauCeti.WithMetric (euclideanMetric d)) :
    withMetricEuclideanIsometry d x = x.ofWithMetric := by
  rw [← TauCeti.RiemannianIsometry.coe_toDiffeomorph]
  exact congrFun (TauCeti.WithMetric.coe_diffeomorph (g := euclideanMetric d) ∞) x

/-- The inverse of `withMetricEuclideanIsometry` acts as `WithMetric.toWithMetric`. -/
@[simp]
theorem withMetricEuclideanIsometry_symm_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (withMetricEuclideanIsometry d).symm x =
      TauCeti.WithMetric.toWithMetric (euclideanMetric d) x := by
  rw [TauCeti.RiemannianIsometry.coe_symm]
  exact congrFun (TauCeti.WithMetric.coe_diffeomorph_symm (g := euclideanMetric d) ∞) x

/-- A smooth Riemannian metric $g$ on $\mathbb{R}^d$ is **flat** if its Levi-Civita connection has
constant sectional curvature $0$ everywhere (`main.tex:111, 132`). -/
def IsFlatMetric {d : ℕ} (g : EuclideanRiemannianMetric d) : Prop :=
  let _ : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  (CovariantDerivative.leviCivitaConnection (EuclideanModel d)
    (TauCeti.WithMetric g)).HasConstantSectionalCurvature
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel d)) 0

/-- Unfolding lemma for `IsFlatMetric`. -/
theorem isFlatMetric_def {d : ℕ} (g : EuclideanRiemannianMetric d) :
    IsFlatMetric g =
      (let _ : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
      (CovariantDerivative.leviCivitaConnection (EuclideanModel d)
        (TauCeti.WithMetric g)).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (EuclideanModel d)) 0) := by
  rfl

/-- A smooth Riemannian metric $g$ on $\mathbb{R}^d$ is **geodesically complete** if the exponential
map $\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon T_{\boldsymbol{\mu}}\mathbb{R}^d \to \mathbb{R}^d$
is defined on all of $T_{\boldsymbol{\mu}}\mathbb{R}^d$ at every point $\boldsymbol{\mu} \in
\mathbb{R}^d$. -/
def IsGeodesicallyCompleteMetric {d : ℕ} (g : EuclideanRiemannianMetric d) : Prop :=
  ∀ μ : EuclideanSpace ℝ (Fin d),
    TauCeti.Manifold.IsGeodesicallyCompleteAt (EuclideanModel d) (TauCeti.WithMetric g)
      (TauCeti.WithMetric.toWithMetric g μ)

/-- Unfolding lemma for `IsGeodesicallyCompleteMetric`. -/
theorem isGeodesicallyCompleteMetric_def {d : ℕ} (g : EuclideanRiemannianMetric d) :
    IsGeodesicallyCompleteMetric g =
      (∀ μ : EuclideanSpace ℝ (Fin d),
        TauCeti.Manifold.IsGeodesicallyCompleteAt (EuclideanModel d) (TauCeti.WithMetric g)
          (TauCeti.WithMetric.toWithMetric g μ)) := by
  rfl

/-! ### Section 2, Definition 1: Gaussian Approximations and Laplace Approximation -/

/-- **Definition 1 (`\label{def:ga}`, `main.tex:71-73`)**: A Gaussian Approximation on
$\mathbb{R}^d$ with mean $\boldsymbol{\mu} \in \mathbb{R}^d$ and covariance matrix
$\boldsymbol{\Sigma} \in \mathbb{R}^{d \times d}$ is the multivariate Gaussian distribution
$\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
def gaussianApprox {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian μ S

/-- Unfolding lemma for `gaussianApprox`. -/
theorem gaussianApprox_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianApprox μ S = ProbabilityTheory.multivariateGaussian μ S := by
  rfl

/-- Predicate stating that a measure $q$ on $\mathbb{R}^d$ is a Gaussian Approximation
$\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with positive-semidefinite covariance
$\boldsymbol{\Sigma}$ (`\label{def:ga}`, `main.tex:71-73`). -/
def IsGaussianApprox {d : ℕ} (q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
    S.PosSemidef ∧ q = gaussianApprox μ S

/-- Unfolding characterization of `IsGaussianApprox`. -/
theorem isGaussianApprox_iff {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsGaussianApprox q ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
        S.PosSemidef ∧ q = gaussianApprox μ S := by
  rfl

/-- Predicate stating that a measure $q$ on $\mathbb{R}^d$ is a nondegenerate Gaussian
Approximation $\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with positive-definite
covariance $\boldsymbol{\Sigma}$. -/
def IsNondegenerateGaussianApprox {d : ℕ} (q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
    S.PosDef ∧ q = gaussianApprox μ S

/-- Unfolding characterization of `IsNondegenerateGaussianApprox`. -/
theorem isNondegenerateGaussianApprox_iff {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsNondegenerateGaussianApprox q ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
        S.PosDef ∧ q = gaussianApprox μ S := by
  rfl

/-- Every `gaussianApprox μ S` is a probability measure on $\mathbb{R}^d$. -/
instance isProbabilityMeasure_gaussianApprox {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (gaussianApprox μ S) := by
  rw [gaussianApprox_def]
  infer_instance

/-- Every `gaussianApprox μ S` is a Gaussian measure. -/
instance isGaussian_gaussianApprox {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : IsGaussian (gaussianApprox μ S) := by
  rw [gaussianApprox_def]
  infer_instance

/-- The mean of `gaussianApprox μ S` is `μ`. -/
@[simp]
theorem integral_id_gaussianApprox {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, x ∂gaussianApprox μ S = μ := by
  rw [gaussianApprox_def, integral_id_multivariateGaussian]

/-- The standard Gaussian $\mathcal{N}(\boldsymbol{0}, \boldsymbol{I})$ on $\mathbb{R}^d$ is
`stdGaussian`. -/
@[simp]
theorem gaussianApprox_zero_one (d : ℕ) :
    gaussianApprox (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [gaussianApprox_def, multivariateGaussian_zero_one]

/-- When $\boldsymbol{\Sigma}$ is positive definite, `gaussianApprox μ S` is Lebesgue measure
weighted by `TauCeti.Probability.multivariateGaussianPDF μ S`. -/
theorem gaussianApprox_eq_withDensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    gaussianApprox μ S =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ

/-- Every nondegenerate Gaussian Approximation is a Gaussian Approximation. -/
theorem IsNondegenerateGaussianApprox.isGaussianApprox {d : ℕ}
    {q : Measure (EuclideanSpace ℝ (Fin d))} (hq : IsNondegenerateGaussianApprox q) :
    IsGaussianApprox q := by
  rcases hq with ⟨μ, S, hS, rfl⟩
  exact ⟨μ, S, hS.posSemidef, rfl⟩

/-- The affine pushforward of a Gaussian Approximation $\mathcal{N}(\boldsymbol{\mu},
\boldsymbol{\Sigma})$ by $\boldsymbol{x} \mapsto \boldsymbol{L}\boldsymbol{x} + \boldsymbol{c}$ is
$\mathcal{N}(\boldsymbol{L}\boldsymbol{\mu} + \boldsymbol{c},
\boldsymbol{L}\boldsymbol{\Sigma}\boldsymbol{L}^\top)$ (`main.tex:121-129`). -/
theorem map_affine_gaussianApprox {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (L : Matrix (Fin d) (Fin d) ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (gaussianApprox μ S).map (fun x ↦ L.toEuclideanLin x + c) =
      gaussianApprox (L.toEuclideanLin μ + c) (L * S * L.transpose) :=
  TauCeti.Probability.map_affine_multivariateGaussian μ hS L c

/-- The Laplace approximation $\mathcal{N}(\boldsymbol{\theta}^*, \boldsymbol{H}^{-1})$ around a
maximum a posteriori estimator $\boldsymbol{\theta}^* \in \mathbb{R}^d$ with negative log-density
Hessian $\boldsymbol{H} \in \mathbb{R}^{d \times d}$ (`main.tex:80-85`). -/
def laplaceApprox {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  gaussianApprox θStar H⁻¹

/-- Unfolding lemma for `laplaceApprox`. -/
@[simp]
theorem laplaceApprox_def {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    laplaceApprox θStar H = gaussianApprox θStar H⁻¹ := by
  rfl

/-- The negative logarithm of the density of a nondegenerate Gaussian distribution
$\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ on $\mathbb{R}^d$ (`main.tex:82`). -/
def negLogGaussianPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S θ)

/-- For a nondegenerate Gaussian density $p = \mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$,
the negative log-density satisfies the exact quadratic expansion
$-\log p(\boldsymbol{\theta}) = \frac{1}{2}\langle \boldsymbol{\theta} - \boldsymbol{\mu},
\boldsymbol{\Sigma}^{-1}(\boldsymbol{\theta} - \boldsymbol{\mu})\rangle - \log p(\boldsymbol{\mu})$
around the mode $\boldsymbol{\theta}^* = \boldsymbol{\mu}$ with precision matrix
$\boldsymbol{H} = \boldsymbol{\Sigma}^{-1}$ (`main.tex:82-85`). -/
theorem negLogGaussianPDF_eq_quadratic_add_const {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (θ : EuclideanSpace ℝ (Fin d)) :
    negLogGaussianPDF μ S θ =
      (1 / 2 : ℝ) * ⟪θ - μ, S⁻¹.toEuclideanLin (θ - μ)⟫ + negLogGaussianPDF μ S μ := by
  have hdet : 0 < S.det := hS.det_pos
  have hconst_pos : 0 < (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    positivity
  have hμ : TauCeti.Probability.multivariateGaussianPDFReal μ S μ =
      (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp
  have hθ : TauCeti.Probability.multivariateGaussianPDFReal μ S θ =
      TauCeti.Probability.multivariateGaussianPDFReal μ S μ *
        Real.exp (-⟪θ - μ, S⁻¹.toEuclideanLin (θ - μ)⟫ / 2) := by
    rw [hμ, TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [negLogGaussianPDF, negLogGaussianPDF, hθ,
    Real.log_mul (hμ ▸ hconst_pos.ne') (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The negative log-density of $\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ achieves its
global minimum at the mode $\boldsymbol{\theta}^* = \boldsymbol{\mu}$ (`main.tex:82-85`). -/
theorem negLogGaussianPDF_min_at_mean {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (θ : EuclideanSpace ℝ (Fin d)) :
    negLogGaussianPDF μ S μ ≤ negLogGaussianPDF μ S θ := by
  rw [negLogGaussianPDF_eq_quadratic_add_const μ hS θ]
  have hquad : 0 ≤ ⟪θ - μ, S⁻¹.toEuclideanLin (θ - μ)⟫ := by
    have hinv : S⁻¹.PosSemidef := hS.inv.posSemidef
    have hdot : 0 ≤ (θ - μ).ofLp ⬝ᵥ (S⁻¹ *ᵥ (θ - μ).ofLp) :=
      hinv.dotProduct_mulVec_nonneg (θ - μ).ofLp
    have hinner : ⟪θ - μ, S⁻¹.toEuclideanLin (θ - μ)⟫ =
        (θ - μ).ofLp ⬝ᵥ (S⁻¹ *ᵥ (θ - μ).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hvec : (S⁻¹.toEuclideanLin (θ - μ)).ofLp = S⁻¹ *ᵥ (θ - μ).ofLp := by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [hvec, star_trivial, dotProduct_comm]
    linarith
  linarith

/-- When the target posterior distribution is Gaussian $\mathcal{N}(\boldsymbol{\mu},
\boldsymbol{\Sigma})$ with positive-definite covariance $\boldsymbol{\Sigma}$, the Laplace
approximation $\mathcal{N}(\boldsymbol{\theta}^*, \boldsymbol{H}^{-1})$ at the mode
$\boldsymbol{\theta}^* = \boldsymbol{\mu}$ with Hessian $\boldsymbol{H} = \boldsymbol{\Sigma}^{-1}$
is exact (`main.tex:84-85`). -/
theorem laplaceApprox_gaussian_exact {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    laplaceApprox μ S⁻¹ = gaussianApprox μ S := by
  rw [laplaceApprox_def, Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]

/-! ### Section 2, Definition 2: Reparametrised Gaussian Approximations (ReparamGA) -/

/-- **Definition 2 (`main.tex:87-89`)**: A Reparametrised Gaussian Approximation (ReparamGA) on
$\mathbb{R}^d$ is the pushforward $\boldsymbol{\varphi}_* \mathcal{N}(\boldsymbol{\mu},
\boldsymbol{\Sigma})$ of a Gaussian distribution $\mathcal{N}(\boldsymbol{\mu},
\boldsymbol{\Sigma})$ by a smooth diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to
\mathbb{R}^d$. -/
def reparamGA {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (gaussianApprox μ S).map φ

/-- Unfolding lemma for `reparamGA`. -/
theorem reparamGA_def {d : ℕ} (φ : EuclideanDiffeomorph d) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    reparamGA φ μ S = (gaussianApprox μ S).map φ := by
  rfl

/-- Predicate stating that a measure $q$ on $\mathbb{R}^d$ is a Reparametrised Gaussian
Approximation (`main.tex:87-89`). -/
def IsReparamGA {d : ℕ} (q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (φ : EuclideanDiffeomorph d) (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
    S.PosSemidef ∧ q = reparamGA φ μ S

/-- Unfolding characterization of `IsReparamGA`. -/
theorem isReparamGA_iff {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsReparamGA q ↔
      ∃ (φ : EuclideanDiffeomorph d) (μ : EuclideanSpace ℝ (Fin d))
        (S : Matrix (Fin d) (Fin d) ℝ), S.PosSemidef ∧ q = reparamGA φ μ S := by
  rfl

/-- Every `reparamGA φ μ S` is a probability measure on $\mathbb{R}^d$. -/
instance isProbabilityMeasure_reparamGA {d : ℕ} (φ : EuclideanDiffeomorph d)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (reparamGA φ μ S) := by
  rw [reparamGA_def, Measure.isProbabilityMeasure_map_iff φ.continuous.measurable.aemeasurable]
  infer_instance

/-- The ReparamGA associated to the identity diffeomorphism is the standard Gaussian
Approximation. -/
@[simp]
theorem reparamGA_refl {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    reparamGA (Diffeomorph.refl (EuclideanModel d) (EuclideanSpaceD d) ∞) μ S =
      gaussianApprox μ S := by
  rw [reparamGA_def, Diffeomorph.coe_refl, Measure.map_id]

/-- Composing a ReparamGA with a second diffeomorphism $\boldsymbol{\psi}$ yields a ReparamGA
under the composite diffeomorphism $\boldsymbol{\varphi}.\mathrm{trans}\;\boldsymbol{\psi}$. -/
theorem map_diffeomorph_reparamGA {d : ℕ} (φ ψ : EuclideanDiffeomorph d)
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    (reparamGA φ μ S).map ψ = reparamGA (φ.trans ψ) μ S := by
  rw [reparamGA_def, reparamGA_def,
    Measure.map_map ψ.continuous.measurable φ.continuous.measurable]
  rfl

/-- Every Gaussian Approximation is a Reparametrised Gaussian Approximation (via the identity
diffeomorphism). -/
theorem IsGaussianApprox.isReparamGA {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))}
    (hq : IsGaussianApprox q) : IsReparamGA q := by
  rcases hq with ⟨μ, S, hS, rfl⟩
  exact ⟨Diffeomorph.refl (EuclideanModel d) (EuclideanSpaceD d) ∞, μ, S, hS,
    (reparamGA_refl μ S).symm⟩

/-! ### Section 2, Definition 3: Riemannian Gaussian Approximations (RiemannGA) -/

/-- The Riemannian exponential map $\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon
T_{\boldsymbol{\mu}}\mathbb{R}^d \to \mathbb{R}^d$ at basepoint $\boldsymbol{\mu} \in \mathbb{R}^d$
under a smooth Riemannian metric $g$ on $\mathbb{R}^d$, expressed in standard Euclidean
coordinates on $T_{\boldsymbol{\mu}}\mathbb{R}^d \cong \mathbb{R}^d$ (`main.tex:97-99, 126`). -/
def riemannianExpAt {d : ℕ} (g : EuclideanRiemannianMetric d)
    (μ v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g)
    (TauCeti.WithMetric.toWithMetric g μ)
    (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) μ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v))).ofWithMetric

/-- Unfolding lemma for `riemannianExpAt`. -/
theorem riemannianExpAt_def {d : ℕ} (g : EuclideanRiemannianMetric d)
    (μ v : EuclideanSpace ℝ (Fin d)) :
    riemannianExpAt g μ v =
      (TauCeti.Manifold.riemannianExp (EuclideanModel d) (TauCeti.WithMetric g)
        (TauCeti.WithMetric.toWithMetric g μ)
        (mfderiv (EuclideanModel d) (EuclideanModel d) (TauCeti.WithMetric.toWithMetric g) μ
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v))).ofWithMetric := by
  rfl

/-- At the origin $\boldsymbol{0} \in T_{\boldsymbol{\mu}}\mathbb{R}^d$, the Riemannian exponential
map evaluates to the basepoint $\boldsymbol{\mu}$:
$\boldsymbol{\exp}_{\boldsymbol{\mu}}(\boldsymbol{0}) = \boldsymbol{\mu}$. -/
@[simp]
theorem riemannianExpAt_zero {d : ℕ} (g : EuclideanRiemannianMetric d)
    (μ : EuclideanSpace ℝ (Fin d)) :
    riemannianExpAt g μ 0 = μ := by
  have : T2Space (TauCeti.WithMetric g) := (TauCeti.WithMetric.homeomorph g).symm.t2Space
  rw [riemannianExpAt_def, map_zero, map_zero, TauCeti.Manifold.riemannianExp_zero,
    TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Under the standard Euclidean metric $g_e$, the Riemannian exponential map at $\boldsymbol{\mu}$
is translation by $\boldsymbol{\mu}$: $\boldsymbol{\exp}_{\boldsymbol{\mu}}^{g_e}(\boldsymbol{v}) =
\boldsymbol{\mu} + \boldsymbol{v}$. -/
@[simp]
theorem riemannianExpAt_euclideanMetric {d : ℕ} (μ v : EuclideanSpace ℝ (Fin d)) :
    riemannianExpAt (euclideanMetric d) μ v = μ + v := by
  have : T2Space (TauCeti.WithMetric (euclideanMetric d)) :=
    (TauCeti.WithMetric.homeomorph (euclideanMetric d)).symm.t2Space
  rw [riemannianExpAt_def]
  set w : TangentSpace (EuclideanModel d) (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ) :=
    mfderiv (EuclideanModel d) (EuclideanModel d)
      (TauCeti.WithMetric.toWithMetric (euclideanMetric d)) μ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v)
  have h := (withMetricEuclideanIsometry d).riemannianExp_mfderiv
    (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ) w
  have hcoe : (⇑(withMetricEuclideanIsometry d) :
      TauCeti.WithMetric (euclideanMetric d) → EuclideanSpaceD d) = WithMetric.ofWithMetric := by
    funext y
    exact withMetricEuclideanIsometry_apply y
  have hmf : mfderiv (EuclideanModel d) (EuclideanModel d) (withMetricEuclideanIsometry d)
      (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ) w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v := by
    rw [hcoe]
    exact TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric μ _
  have hpt : withMetricEuclideanIsometry d
      (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ) = μ := by
    rw [withMetricEuclideanIsometry_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have h1 : (TauCeti.Manifold.riemannianExp (EuclideanModel d)
        (TauCeti.WithMetric (euclideanMetric d))
        (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ) w).ofWithMetric =
      TauCeti.Manifold.riemannianExp (EuclideanModel d) (EuclideanSpaceD d) μ
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm v) := by
    rw [← withMetricEuclideanIsometry_apply, ← h, hmf, hpt]
  rw [h1, TauCeti.Manifold.riemannianExp_model_space, ContinuousLinearEquiv.apply_symm_apply]

/-- **Definition 3 (`main.tex:97-99`)**: A Riemannian Gaussian Approximation (RiemannGA) on
$\mathbb{R}^d$ under a smooth Riemannian metric $g$ is the pushforward
$\boldsymbol{\exp}_{\boldsymbol{\mu}*} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ of a
centered Gaussian distribution $\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ on
$T_{\boldsymbol{\mu}}\mathbb{R}^d$ by the Riemannian exponential map
$\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon T_{\boldsymbol{\mu}}\mathbb{R}^d \to \mathbb{R}^d$. -/
def riemannGA {d : ℕ} (g : EuclideanRiemannianMetric d) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (gaussianApprox 0 S).map (riemannianExpAt g μ)

/-- Unfolding lemma for `riemannGA`. -/
theorem riemannGA_def {d : ℕ} (g : EuclideanRiemannianMetric d) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    riemannGA g μ S = (gaussianApprox 0 S).map (riemannianExpAt g μ) := by
  rfl

/-- The standard Euclidean metric $g_e$ on $\mathbb{R}^d$ is geodesically complete. -/
theorem isGeodesicallyCompleteMetric_euclideanMetric (d : ℕ) :
    IsGeodesicallyCompleteMetric (euclideanMetric d) := by
  have : T2Space (TauCeti.WithMetric (euclideanMetric d)) :=
    (TauCeti.WithMetric.homeomorph (euclideanMetric d)).symm.t2Space
  rw [isGeodesicallyCompleteMetric_def]
  intro μ
  rw [(withMetricEuclideanIsometry d).isGeodesicallyCompleteAt_iff
    (TauCeti.WithMetric.toWithMetric (euclideanMetric d) μ)]
  exact TauCeti.Manifold.isGeodesicallyCompleteAt_model_space _

/-- Predicate stating that a measure $q$ on $\mathbb{R}^d$ is a Riemannian Gaussian Approximation
(`main.tex:97-99`), where the Riemannian metric $g$ is geodesically complete so that the
exponential map $\boldsymbol{\exp}_{\boldsymbol{\mu}}\colon T_{\boldsymbol{\mu}}\mathbb{R}^d \to
\mathbb{R}^d$ is globally defined on the full tangent space. -/
def IsRiemannGA {d : ℕ} (q : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (g : EuclideanRiemannianMetric d) (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ),
    IsGeodesicallyCompleteMetric g ∧ S.PosSemidef ∧ q = riemannGA g μ S

/-- Unfolding characterization of `IsRiemannGA`. -/
theorem isRiemannGA_iff {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))} :
    IsRiemannGA q ↔
      ∃ (g : EuclideanRiemannianMetric d) (μ : EuclideanSpace ℝ (Fin d))
        (S : Matrix (Fin d) (Fin d) ℝ),
        IsGeodesicallyCompleteMetric g ∧ S.PosSemidef ∧ q = riemannGA g μ S := by
  rfl

/-- Under the standard Euclidean metric $g_e$, the RiemannGA
$\boldsymbol{\exp}_{\boldsymbol{\mu}*}^{g_e} \mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma})$ is
the Gaussian Approximation $\mathcal{N}(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
@[simp]
theorem riemannGA_euclideanMetric {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    riemannGA (euclideanMetric d) μ S = gaussianApprox μ S := by
  rw [riemannGA_def]
  have hexp : riemannianExpAt (euclideanMetric d) μ =
      fun v ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v + μ := by
    ext v i
    simp [riemannianExpAt_euclideanMetric, add_comm]
  rw [hexp, map_affine_gaussianApprox 0 hS 1 μ]
  simp

/-- Every Gaussian Approximation is a Riemannian Gaussian Approximation under the standard
Euclidean metric $g_e$. -/
theorem IsGaussianApprox.isRiemannGA {d : ℕ} {q : Measure (EuclideanSpace ℝ (Fin d))}
    (hq : IsGaussianApprox q) : IsRiemannGA q := by
  rcases hq with ⟨μ, S, hS, rfl⟩
  exact ⟨euclideanMetric d, μ, S, isGeodesicallyCompleteMetric_euclideanMetric d, hS,
    (riemannGA_euclideanMetric μ hS).symm⟩

end

end Papers.arxiv_2507_00616
