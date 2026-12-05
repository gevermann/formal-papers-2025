module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derik T. Boonstra, Rakheon Kim, Dean M.
   Young, "Subspace Ordering for Maximum Response Preservation in Sufficient Dimension
   Reduction", arXiv:2510.27593 (v2), https://arxiv.org/abs/2510.27593. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Multivariate.SlicedInverseRegression
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Subspace Ordering in Sufficient Dimension Reduction

Formalizes the foundational objects and subspace ordering criteria from Boonstra, Kim, and Young
(`arXiv:2510.27593v2`):

- Dimension reduction subspaces (DRS), the central subspace (`centralSubspace`,
  `condCentralSubspace`), discriminant subspaces, and the central discriminant subspace
  (`centralDiscriminantSubspace`), delegating `bayesPosterior`/`bayesOptimalClasses` to
  `ProbabilityTheory.bayesPosterior`/`ProbabilityTheory.IsMAPClass` and
  `IsCondIndepDRS`/`condCentralSubspace` to `ProbabilityTheory.IsLinearDRS` and
  `ProbabilityTheory.centralSubspace`.
- Quadratic and linear discriminant analysis (QDA and LDA) subspaces (`qdaLinearSubspace`,
  `qdaQuadSubspace`, `ldaSubspace`, `pooledCov`).
- Global LDA Bayes optimal error rate (`ldaGlobalOER`) and one-dimensional Bayes optimal error
  rate (`oneDimBayesOER`).
- Population and sample projected signal-to-noise ratios (`projectedSNR`, `sampleProjectedT`),
  the rank-order operator (`rankOrder`), multiclass/sliced population and sample F-criteria
  (`projectedF`, `sampleProjectedF`), and the Frobenius subspace distance (`subspaceDistance`) via
  the orthogonal projection matrix `orthProjMatrix` (delegating to
  `Submodule.starProjectionMatrix`).
- Population asymptotic model Conditions (C1)–(C3) (`PopulationModelC123`,
  `PopulationModelC123.obs`).

## Main declarations

- `Papers.arxiv_2510_27593.bayesPosterior`, `Papers.arxiv_2510_27593.bayesOptimalClasses`,
  `Papers.arxiv_2510_27593.IsDensityDRS`, `Papers.arxiv_2510_27593.centralSubspace`,
  `Papers.arxiv_2510_27593.IsDiscriminantSubspace`,
  `Papers.arxiv_2510_27593.centralDiscriminantSubspace`,
  `Papers.arxiv_2510_27593.IsCondIndepDRS`, `Papers.arxiv_2510_27593.condCentralSubspace`.
- `Papers.arxiv_2510_27593.qdaLinearSubspace`, `Papers.arxiv_2510_27593.qdaQuadSubspace`,
  `Papers.arxiv_2510_27593.ldaSubspace`, `Papers.arxiv_2510_27593.pooledCov`.
- `Papers.arxiv_2510_27593.stdNormCDF`, `Papers.arxiv_2510_27593.oneDimBayesOERHet`,
  `Papers.arxiv_2510_27593.oneDimBayesOER`, `Papers.arxiv_2510_27593.ldaGlobalOER`.
- `Papers.arxiv_2510_27593.projectedSNR`, `Papers.arxiv_2510_27593.sampleProjectedMean`,
  `Papers.arxiv_2510_27593.sampleProjectedVar`, `Papers.arxiv_2510_27593.sampleProjectedT`.
- `Papers.arxiv_2510_27593.rankOrderEntry`, `Papers.arxiv_2510_27593.rankOrder`.
- `Papers.arxiv_2510_27593.projectedF`, `Papers.arxiv_2510_27593.sampleProjectedF`.
- `Papers.arxiv_2510_27593.orthProjMatrix`, `Papers.arxiv_2510_27593.subspaceDistance`.
- `Papers.arxiv_2510_27593.PopulationModelC123`,
  `Papers.arxiv_2510_27593.PopulationModelC123.obs`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27593v2`), Sections 1–4:
- Section 1: `IsDensityDRS`, `centralSubspace`, `IsDiscriminantSubspace`,
  `centralDiscriminantSubspace`, `IsCondIndepDRS`, `condCentralSubspace`.
- Section 2.2 (`\eqref{eq:qda_L}`, `\eqref{eq:qda_Q}`, `\eqref{eq:lda_B}`, `\eqref{eq:lda_oer}`,
  `\eqref{eq:1D_oer}`): `qdaLinearSubspace`, `qdaQuadSubspace`, `ldaSubspace`, `pooledCov`,
  `ldaGlobalOER`, `oneDimBayesOER`.
- Section 3 (`\eqref{eq:Delta_j}`, `\eqref{eq:T_j}`, `\eqref{eq:R}`): `projectedSNR`,
  `sampleProjectedMean`, `sampleProjectedVar`, `sampleProjectedT`, `rankOrder`,
  `PopulationModelC123`.
- Section 4 (`\eqref{eq:F_j}`, `\eqref{eq:Psi_j}`, `\eqref{eq:D}`): `sampleProjectedF`,
  `projectedF`, `subspaceDistance`.

## Source notes

Counterexamples for sign and subscript discrepancies in intermediate QDA/OER expressions
(`\eqref{eq:qda_og}`, `\eqref{eq:qda}`, `\eqref{eq:1D_oer}`), the missing equal-variance
hypothesis under population 1 in Theorem 2(2), the non-dominance condition in heteroscedastic CDS
results, and the score-separation condition in Theorems 3 and 5 are documented in
`Papers/arxiv_2510_27593/README.md` under `## Formalization Notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27593

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

section BayesDefinitions

variable {ι : Type*}

/-- Posterior class probability $\Pr(Y = h \mid \mathbf{X} = x)$ under priors `pi` and conditional
densities `f`. -/
abbrev bayesPosterior {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (h : Fin H) (x : EuclideanSpace ℝ ι) : ℝ :=
  ProbabilityTheory.bayesPosterior pi f h x

lemma bayesPosterior_def {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    bayesPosterior pi f = fun h x ↦ (pi h * f h x) / ∑ k : Fin H, pi k * f k x :=
  rfl

lemma bayesPosterior_apply {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (h : Fin H) (x : EuclideanSpace ℝ ι) :
    bayesPosterior pi f h x = (pi h * f h x) / ∑ k : Fin H, pi k * f k x :=
  rfl

/-- Set of Bayes-optimal classes $\arg\max_{h} \Pr(Y = h \mid \mathbf{X} = x)$. -/
abbrev bayesOptimalClasses {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Set (Fin H) :=
  {h : Fin H | ProbabilityTheory.IsMAPClass pi f x h}

lemma mem_bayesOptimalClasses_iff {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (h : Fin H) :
    h ∈ bayesOptimalClasses pi f x ↔
      ∀ k : Fin H, bayesPosterior pi f k x ≤ bayesPosterior pi f h x :=
  ProbabilityTheory.isMAPClass_iff pi f x h

end BayesDefinitions

section SubspaceDefinitions

variable {ι : Type*} [Fintype ι]

/-- A subspace `S` is a dimension reduction subspace (DRS) for the mixture model `(pi, f)` if
`Y | X = x` has the same conditional distribution as `Y | P_S X = P_S x` for all `x`. -/
@[expose] def IsDensityDRS {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (h : Fin H) (x : EuclideanSpace ℝ ι),
    bayesPosterior pi f h x = bayesPosterior pi f h (S.starProjection x)

lemma isDensityDRS_def {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsDensityDRS pi f S ↔
      ∀ (h : Fin H) (x : EuclideanSpace ℝ ι),
        bayesPosterior pi f h x = bayesPosterior pi f h (S.starProjection x) :=
  Iff.rfl

/-- The central subspace $\mathcal{S}_{Y \mid \mathbf{X}}$, defined as the intersection of all
dimension reduction subspaces. -/
@[expose] def centralSubspace {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsDensityDRS pi f S}

lemma centralSubspace_def {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    centralSubspace pi f =
      sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsDensityDRS pi f S} :=
  rfl

/-- A subspace `S` is a discriminant subspace if projecting predictors onto `S` preserves the
Bayes optimal decision rule $\phi_{\mathcal{S}}(x) = \phi(x)$ for all `x`. -/
@[expose] def IsDiscriminantSubspace {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ∀ x : EuclideanSpace ℝ ι,
    bayesOptimalClasses pi f x = bayesOptimalClasses pi f (S.starProjection x)

lemma isDiscriminantSubspace_def {H : ℕ} (pi : Fin H → ℝ) (f : Fin H → EuclideanSpace ℝ ι → ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    IsDiscriminantSubspace pi f S ↔
      ∀ x : EuclideanSpace ℝ ι,
        bayesOptimalClasses pi f x = bayesOptimalClasses pi f (S.starProjection x) :=
  Iff.rfl

/-- The central discriminant subspace $\mathcal{S}_{D(Y \mid \mathbf{X})}$, defined as the
intersection of all discriminant subspaces. -/
@[expose] def centralDiscriminantSubspace {H : ℕ} (pi : Fin H → ℝ)
    (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsDiscriminantSubspace pi f S}

lemma centralDiscriminantSubspace_def {H : ℕ} (pi : Fin H → ℝ)
    (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    centralDiscriminantSubspace pi f =
      sInf {S : Submodule ℝ (EuclideanSpace ℝ ι) | IsDiscriminantSubspace pi f S} :=
  rfl

/-- Every dimension reduction subspace is a discriminant subspace. -/
lemma IsDensityDRS.isDiscriminantSubspace {H : ℕ} {pi : Fin H → ℝ}
    {f : Fin H → EuclideanSpace ℝ ι → ℝ} {S : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hS : IsDensityDRS pi f S) : IsDiscriminantSubspace pi f S := by
  intro x
  ext h
  simp only [mem_bayesOptimalClasses_iff, ← hS _ x]

/-- The central discriminant subspace is contained in the central subspace:
$\mathcal{S}_{D(Y \mid \mathbf{X})} \subseteq \mathcal{S}_{Y \mid \mathbf{X}}$. -/
theorem centralDiscriminantSubspace_le_centralSubspace {H : ℕ} (pi : Fin H → ℝ)
    (f : Fin H → EuclideanSpace ℝ ι → ℝ) :
    centralDiscriminantSubspace pi f ≤ centralSubspace pi f :=
  sInf_le_sInf fun _ hS ↦ hS.isDiscriminantSubspace

/-- Conditional-independence dimension reduction subspace: $Y \perp\!\!\!\perp \mathbf{X} \mid
\mathbf{P}_{\mathcal{S}} \mathbf{X}$ on a probability space `(Ω, P)`. -/
abbrev IsCondIndepDRS {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ ι) (hX : Measurable X) (Y : Ω → β)
    (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  ProbabilityTheory.IsLinearDRS P X hX Y S

/-- Conditional-independence central subspace $\mathcal{S}_{Y \mid \mathbf{X}}$ for general
responses `Y`. -/
abbrev condCentralSubspace {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ ι) (hX : Measurable X) (Y : Ω → β) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.centralSubspace P X hX Y

end SubspaceDefinitions

section DiscriminantSubspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate Gaussian conditional densities $f_h(x) = \mathcal{N}(x; \boldsymbol{\mu}_h,
\boldsymbol{\Sigma}_h)$ for the normal population model. -/
@[expose] def normalPopDensities {H : ℕ} (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ)
    (h : Fin H) (x : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (μ h) (Sigma h) x

lemma normalPopDensities_apply {H : ℕ} (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) (h : Fin H) (x : EuclideanSpace ℝ ι) :
    normalPopDensities μ Sigma h x =
      TauCeti.Probability.multivariateGaussianPDFReal (μ h) (Sigma h) x :=
  rfl

/-- The linear component $\mathcal{L} = \mathrm{span}\{\boldsymbol{\Sigma}_h^{-1}
\boldsymbol{\mu}_h - \boldsymbol{\Sigma}_1^{-1} \boldsymbol{\mu}_1 \mid h = 2, \ldots, H\}$
of the QDA discriminant subspace. -/
@[expose] def qdaLinearSubspace {H : ℕ} [NeZero H] (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ
    (Set.range fun h : Fin H ↦ (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0))

lemma qdaLinearSubspace_def {H : ℕ} [NeZero H] (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) :
    qdaLinearSubspace μ Sigma =
      Submodule.span ℝ
        (Set.range fun h : Fin H ↦
          (Sigma h)⁻¹.toEuclideanLin (μ h) - (Sigma 0)⁻¹.toEuclideanLin (μ 0)) :=
  rfl

/-- The quadratic component $\mathcal{Q} = \mathrm{span}\{\boldsymbol{\Sigma}_h^{-1} -
\boldsymbol{\Sigma}_1^{-1} \mid h = 2, \ldots, H\}$ (column span) of the QDA discriminant
subspace. -/
@[expose] def qdaQuadSubspace {H : ℕ} [NeZero H] (Sigma : Fin H → Matrix ι ι ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  ⨆ h : Fin H, LinearMap.range ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin

lemma qdaQuadSubspace_def {H : ℕ} [NeZero H] (Sigma : Fin H → Matrix ι ι ℝ) :
    qdaQuadSubspace Sigma =
      ⨆ h : Fin H, LinearMap.range ((Sigma h)⁻¹ - (Sigma 0)⁻¹).toEuclideanLin :=
  rfl

/-- The LDA discriminant subspace $\mathcal{B} = \mathrm{span}\{\boldsymbol{\Sigma}^{-1}
(\boldsymbol{\mu}_h - \boldsymbol{\mu}_1) \mid h = 2, \ldots, H\}$. -/
@[expose] def ldaSubspace {H : ℕ} [NeZero H] (Sigma : Matrix ι ι ℝ)
    (μ : Fin H → EuclideanSpace ℝ ι) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (Set.range fun h : Fin H ↦ Sigma⁻¹.toEuclideanLin (μ h - μ 0))

lemma ldaSubspace_def {H : ℕ} [NeZero H] (Sigma : Matrix ι ι ℝ) (μ : Fin H → EuclideanSpace ℝ ι) :
    ldaSubspace Sigma μ =
      Submodule.span ℝ (Set.range fun h : Fin H ↦ Sigma⁻¹.toEuclideanLin (μ h - μ 0)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The pooled within-class covariance matrix $\boldsymbol{\Sigma} = \sum_{h=1}^H \pi_h
\boldsymbol{\Sigma}_h$. -/
@[expose] def pooledCov {H : ℕ} (pi : Fin H → ℝ) (Sigma : Fin H → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ h : Fin H, pi h • Sigma h

omit [Fintype ι] [DecidableEq ι] in
lemma pooledCov_def {H : ℕ} (pi : Fin H → ℝ) (Sigma : Fin H → Matrix ι ι ℝ) :
    pooledCov pi Sigma = ∑ h : Fin H, pi h • Sigma h :=
  rfl

end DiscriminantSubspaces

section OneDimBayesOER

/-- Cumulative distribution function $\Phi(z)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
@[expose] def stdNormCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

lemma stdNormCDF_def :
    stdNormCDF = fun z ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z :=
  rfl

@[simp, grind =]
lemma stdNormCDF_apply (z : ℝ) :
    stdNormCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z :=
  rfl

/-- Heteroscedastic 1D Bayes optimal error rate for $v_1 < v_2$ with equal class priors:
$$
\frac{1}{2} + \frac{1}{2}\Phi\left(\frac{\sigma_1(m_2 - m_1) - \sigma_2 \tau}{v_2 - v_1}\right)
- \frac{1}{2}\Phi\left(\frac{\sigma_1(m_2 - m_1) + \sigma_2 \tau}{v_2 - v_1}\right)
+ \frac{1}{2}\Phi\left(\frac{\sigma_2(m_2 - m_1) + \sigma_1 \tau}{v_2 - v_1}\right)
- \frac{1}{2}\Phi\left(\frac{\sigma_2(m_2 - m_1) - \sigma_1 \tau}{v_2 - v_1}\right),
$$
where $\sigma_h = \sqrt{v_h}$ and $\tau = \sqrt{(m_2 - m_1)^2 + (v_2 - v_1)\log(v_2 / v_1)}$. -/
@[expose] def oneDimBayesOERHet (m₁ m₂ v₁ v₂ : ℝ) : ℝ :=
  let s₁ := Real.sqrt v₁
  let s₂ := Real.sqrt v₂
  let d := v₂ - v₁
  let τ := Real.sqrt ((m₂ - m₁) ^ 2 + d * Real.log (v₂ / v₁))
  (1 / 2 : ℝ) +
    (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m₂ - m₁) - s₂ * τ) / d) -
    (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m₂ - m₁) + s₂ * τ) / d) +
    (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m₂ - m₁) + s₁ * τ) / d) -
    (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m₂ - m₁) - s₁ * τ) / d)

lemma oneDimBayesOERHet_def (m₁ m₂ v₁ v₂ : ℝ) :
    oneDimBayesOERHet m₁ m₂ v₁ v₂ =
      let s₁ := Real.sqrt v₁
      let s₂ := Real.sqrt v₂
      let d := v₂ - v₁
      let τ := Real.sqrt ((m₂ - m₁) ^ 2 + d * Real.log (v₂ / v₁))
      (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m₂ - m₁) - s₂ * τ) / d) -
        (1 / 2 : ℝ) * stdNormCDF ((s₁ * (m₂ - m₁) + s₂ * τ) / d) +
        (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m₂ - m₁) + s₁ * τ) / d) -
        (1 / 2 : ℝ) * stdNormCDF ((s₂ * (m₂ - m₁) - s₁ * τ) / d) :=
  rfl

/-- One-dimensional Bayes optimal error rate $\varphi_j$ for two normal populations
$\mathcal{N}(m_1, v_1)$ and $\mathcal{N}(m_2, v_2)$ with equal priors $\pi_1 = \pi_2 = 1/2$. -/
@[expose] def oneDimBayesOER (m₁ m₂ v₁ v₂ : ℝ) : ℝ :=
  if v₁ = v₂ then
    stdNormCDF (-(1 / 2 : ℝ) * (|m₂ - m₁| / Real.sqrt v₁))
  else if v₁ < v₂ then
    oneDimBayesOERHet m₁ m₂ v₁ v₂
  else
    oneDimBayesOERHet m₂ m₁ v₂ v₁

lemma oneDimBayesOER_of_eq {m₁ m₂ v : ℝ} :
    oneDimBayesOER m₁ m₂ v v = stdNormCDF (-(1 / 2 : ℝ) * (|m₂ - m₁| / Real.sqrt v)) := by
  simp [oneDimBayesOER]

lemma oneDimBayesOER_of_lt {m₁ m₂ v₁ v₂ : ℝ} (h : v₁ < v₂) :
    oneDimBayesOER m₁ m₂ v₁ v₂ = oneDimBayesOERHet m₁ m₂ v₁ v₂ := by
  simp [oneDimBayesOER, h.ne, h]

lemma oneDimBayesOER_of_gt {m₁ m₂ v₁ v₂ : ℝ} (h : v₂ < v₁) :
    oneDimBayesOER m₁ m₂ v₁ v₂ = oneDimBayesOERHet m₂ m₁ v₂ v₁ := by
  simp [oneDimBayesOER, h.ne', not_lt_of_gt h]

/-- Global Bayes optimal error rate under the homoscedastic two-class LDA model
(`arXiv:2510.27593v2`, Section 2.2, `\eqref{eq:lda_oer}`):
$$
\Phi\left(-\frac{1}{2}\sqrt{(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)^\top
\boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)}\right).
$$ -/
@[expose] def ldaGlobalOER {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) : ℝ :=
  stdNormCDF (-(1 / 2 : ℝ) * ProbabilityTheory.mahalanobisDist Sigma μ₁ μ₂)

lemma ldaGlobalOER_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) :
    ldaGlobalOER μ₁ μ₂ Sigma =
      stdNormCDF (-(1 / 2 : ℝ) * Real.sqrt ⟪μ₂ - μ₁, Sigma⁻¹.toEuclideanLin (μ₂ - μ₁)⟫) := by
  rw [ldaGlobalOER, ProbabilityTheory.mahalanobisDist_eq_sqrt_mahalanobisSq,
    ProbabilityTheory.mahalanobisSq_def]

end OneDimBayesOER

section CriteriaAndRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Population projected signal-to-noise ratio $\Delta_j$ for a binary response:
$$
\Delta_j = \frac{|\mathbf{v}_j^\top (\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)|}
{\sqrt{\pi_2 \mathbf{v}_j^\top \boldsymbol{\Sigma}_2 \mathbf{v}_j +
       \pi_1 \mathbf{v}_j^\top \boldsymbol{\Sigma}_1 \mathbf{v}_j}}.
$$ -/
@[expose] def projectedSNR (pi : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ ι)
    (Sigma : Fin 2 → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  |⟪v, μ 1 - μ 0⟫| /
    Real.sqrt (pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ + pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫)

lemma projectedSNR_def (pi : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ ι)
    (Sigma : Fin 2 → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectedSNR pi μ Sigma v =
      |⟪v, μ 1 - μ 0⟫| /
        Real.sqrt (pi 1 * ⟪v, (Sigma 1).toEuclideanLin v⟫ +
          pi 0 * ⟪v, (Sigma 0).toEuclideanLin v⟫) :=
  rfl

lemma projectedSNR_nonneg (pi : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ ι)
    (Sigma : Fin 2 → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    0 ≤ projectedSNR pi μ Sigma v :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

omit [DecidableEq ι] in
/-- Projected sample mean $\bar{x}_{hj}^* = \frac{1}{n_h}\sum_{i=1}^{n_h} \mathbf{v}^\top
\mathbf{x}_{hi}$. -/
@[expose] def sampleProjectedMean {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ ⟪v, x i⟫)

omit [DecidableEq ι] in
lemma sampleProjectedMean_def {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    sampleProjectedMean x v = ProbabilityTheory.sampleMean (fun i ↦ ⟪v, x i⟫) :=
  rfl

omit [DecidableEq ι] in
/-- Projected sample variance $s_{hj}^{2*} = \frac{1}{n_h - 1}\sum_{i=1}^{n_h}
(\mathbf{v}^\top \mathbf{x}_{hi} - \bar{x}_{hj}^*)^2$. -/
@[expose] def sampleProjectedVar {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  ProbabilityTheory.sampleSumSqDev (fun i ↦ ⟪v, x i⟫) / ((Fintype.card κ : ℝ) - 1)

omit [DecidableEq ι] in
lemma sampleProjectedVar_def {κ : Type*} [Fintype κ] (x : κ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    sampleProjectedVar x v =
      ProbabilityTheory.sampleSumSqDev (fun i ↦ ⟪v, x i⟫) / ((Fintype.card κ : ℝ) - 1) :=
  rfl

omit [DecidableEq ι] in
/-- Sample two-sample projected criterion $T_j$:
$$
T_j = \frac{|\bar{x}_{2j}^* - \bar{x}_{1j}^*|}
{\sqrt{\widehat{\pi}_2 s_{2j}^{2*} + \widehat{\pi}_1 s_{1j}^{2*}}}, \quad
\widehat{\pi}_h = \frac{n_h}{n_1 + n_2}.
$$ -/
@[expose] def sampleProjectedT {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (x₁ : κ₁ → EuclideanSpace ℝ ι) (x₂ : κ₂ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  let n₁ : ℝ := Fintype.card κ₁
  let n₂ : ℝ := Fintype.card κ₂
  let pi₁ := n₁ / (n₁ + n₂)
  let pi₂ := n₂ / (n₁ + n₂)
  |sampleProjectedMean x₂ v - sampleProjectedMean x₁ v| /
    Real.sqrt (pi₂ * sampleProjectedVar x₂ v + pi₁ * sampleProjectedVar x₁ v)

omit [DecidableEq ι] in
lemma sampleProjectedT_def {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (x₁ : κ₁ → EuclideanSpace ℝ ι) (x₂ : κ₂ → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    sampleProjectedT x₁ x₂ v =
      let n₁ : ℝ := Fintype.card κ₁
      let n₂ : ℝ := Fintype.card κ₂
      let pi₁ := n₁ / (n₁ + n₂)
      let pi₂ := n₂ / (n₁ + n₂)
      |sampleProjectedMean x₂ v - sampleProjectedMean x₁ v| /
        Real.sqrt (pi₂ * sampleProjectedVar x₂ v + pi₁ * sampleProjectedVar x₁ v) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Relative rank-order $r_j(\boldsymbol{\theta}) = \sum_{i=1}^p \mathbf{1}\{\theta_i > \theta_j\}
+ 1$, assigning `1` to the largest entry. -/
@[expose] def rankOrderEntry {α : Type*} [Fintype α] (θ : α → ℝ) (j : α) : ℕ :=
  (Finset.univ.filter fun i : α ↦ θ j < θ i).card + 1

omit [Fintype ι] [DecidableEq ι] in
lemma rankOrderEntry_def {α : Type*} [Fintype α] (θ : α → ℝ) (j : α) :
    rankOrderEntry θ j = (Finset.univ.filter fun i : α ↦ θ j < θ i).card + 1 :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Rank-order vector $\mathcal{R}(\boldsymbol{\theta}) = (r_1(\boldsymbol{\theta}), \ldots,
r_p(\boldsymbol{\theta}))^\top$. -/
@[expose] def rankOrder {α : Type*} [Fintype α] (θ : α → ℝ) : α → ℕ :=
  fun j ↦ rankOrderEntry θ j

omit [Fintype ι] [DecidableEq ι] in
lemma rankOrder_apply {α : Type*} [Fintype α] (θ : α → ℝ) (j : α) :
    rankOrder θ j = (Finset.univ.filter fun i : α ↦ θ j < θ i).card + 1 :=
  rfl

/-- Population multiclass/sliced F-criterion $\Psi_j$:
$$
\Psi_j = \frac{\sum_{h=1}^H \pi_h (\mathbf{v}_j^\top \boldsymbol{\mu}_h -
  \sum_{i=1}^H \pi_i \mathbf{v}_j^\top \boldsymbol{\mu}_i)^2}
{\sum_{h=1}^H \pi_h \mathbf{v}_j^\top \boldsymbol{\Sigma}_h \mathbf{v}_j}.
$$ -/
@[expose] def projectedF {H : ℕ} (pi : Fin H → ℝ) (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  let mBar := ∑ i : Fin H, pi i * ⟪v, μ i⟫
  (∑ h : Fin H, pi h * (⟪v, μ h⟫ - mBar) ^ 2) /
    (∑ h : Fin H, pi h * ⟪v, (Sigma h).toEuclideanLin v⟫)

lemma projectedF_def {H : ℕ} (pi : Fin H → ℝ) (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    projectedF pi μ Sigma v =
      (∑ h : Fin H, pi h * (⟪v, μ h⟫ - ∑ i : Fin H, pi i * ⟪v, μ i⟫) ^ 2) /
        (∑ h : Fin H, pi h * ⟪v, (Sigma h).toEuclideanLin v⟫) :=
  rfl

omit [DecidableEq ι] in
/-- Sample multiclass/sliced F-criterion $F_j$:
$$
F_j = \frac{\sum_{h=1}^H \widehat{\pi}_h (\bar{x}_{hj}^* -
  \sum_{i=1}^H \widehat{\pi}_i \bar{x}_{ij}^*)^2}
{\sum_{h=1}^H \widehat{\pi}_h s_{hj}^{2*}}.
$$ -/
@[expose] def sampleProjectedF {H : ℕ} {κ : Fin H → Type*} [∀ h, Fintype (κ h)]
    (x : ∀ h : Fin H, κ h → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) : ℝ :=
  let totalN : ℝ := ∑ h : Fin H, (Fintype.card (κ h) : ℝ)
  let piHat : Fin H → ℝ := fun h ↦ (Fintype.card (κ h) : ℝ) / totalN
  let xBar : Fin H → ℝ := fun h ↦ sampleProjectedMean (x h) v
  let xBarAll : ℝ := ∑ i : Fin H, piHat i * xBar i
  (∑ h : Fin H, piHat h * (xBar h - xBarAll) ^ 2) /
    (∑ h : Fin H, piHat h * sampleProjectedVar (x h) v)

omit [DecidableEq ι] in
lemma sampleProjectedF_def {H : ℕ} {κ : Fin H → Type*} [∀ h, Fintype (κ h)]
    (x : ∀ h : Fin H, κ h → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    sampleProjectedF x v =
      let totalN : ℝ := ∑ h : Fin H, (Fintype.card (κ h) : ℝ)
      let piHat : Fin H → ℝ := fun h ↦ (Fintype.card (κ h) : ℝ) / totalN
      let xBar : Fin H → ℝ := fun h ↦ sampleProjectedMean (x h) v
      let xBarAll : ℝ := ∑ i : Fin H, piHat i * xBar i
      (∑ h : Fin H, piHat h * (xBar h - xBarAll) ^ 2) /
        (∑ h : Fin H, piHat h * sampleProjectedVar (x h) v) :=
  rfl

/-- Orthogonal projection matrix $\mathbf{P}_{\mathcal{S}} \in \mathbb{R}^{p \times p}$ in the
standard Euclidean basis, delegating to `Submodule.starProjectionMatrix`. -/
abbrev orthProjMatrix (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  S.starProjectionMatrix

lemma orthProjMatrix_def (S : Submodule ℝ (EuclideanSpace ℝ ι)) :
    orthProjMatrix S = Matrix.toEuclideanLin.symm S.starProjection.toLinearMap :=
  Submodule.starProjectionMatrix_def S

/-- Coordinate-free Frobenius subspace distance
$\mathcal{D}(\mathcal{S}_1, \mathcal{S}_2) = \|\mathbf{P}_{\mathcal{S}_1} -
\mathbf{P}_{\mathcal{S}_2}\|_F / \sqrt{2d}$. -/
@[expose] def subspaceDistance (d : ℕ) (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)) : ℝ :=
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  ‖orthProjMatrix S₁ - orthProjMatrix S₂‖ / Real.sqrt (2 * (d : ℝ))

lemma subspaceDistance_def (d : ℕ) (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceDistance d S₁ S₂ =
      let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
      ‖orthProjMatrix S₁ - orthProjMatrix S₂‖ / Real.sqrt (2 * (d : ℝ)) :=
  rfl

end CriteriaAndRank

section PopulationModel

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Model Conditions (C1)–(C3) for $H$ populations with growing class sample sizes $n_h(n)$:
- (C1) $\mathbf{X}_{hi} = \boldsymbol{\mu}_h + \boldsymbol{\varepsilon}_{hi}$,
- (C2) within each class $h$, $(\boldsymbol{\varepsilon}_{hi})_{i \in \mathbb{N}}$ are i.i.d.
  with mean $\mathbf{0}$ and covariance $\boldsymbol{\Sigma}_h \in \mathbb{S}^p_+$, and the noise
  processes $(\boldsymbol{\varepsilon}_{h\cdot})$ are independent across populations $h$,
- (C3) each coordinate $\varepsilon_{hi,a}$ has finite second moment (`MemLp · 2 P`). -/
structure PopulationModelC123 (H : ℕ) (P : Measure Ω)
    (pi : Fin H → ℝ) (μ : Fin H → EuclideanSpace ℝ ι)
    (Sigma : Fin H → Matrix ι ι ℝ) where
  /-- Noise process $\boldsymbol{\varepsilon}_{hi}$ for population $h$ and sample index $i$. -/
  eps : Fin H → ℕ → Ω → EuclideanSpace ℝ ι
  /-- Class sample sizes $n_h(n)$ at sample stage $n$. -/
  sampleSize : Fin H → ℕ → ℕ
  /-- Measurability of each noise vector. -/
  meas_eps : ∀ h i, Measurable (eps h i)
  /-- Within-class independence (Condition C2). -/
  indep_eps : ∀ h, iIndepFun (eps h) P
  /-- Across-population independence of the processes $\boldsymbol{\varepsilon}_{h\cdot}$
  (Condition C2). -/
  indep_pops : iIndepFun (fun h ω i ↦ eps h i ω) P
  /-- Within-class identical distribution (Condition C2). -/
  ident_eps : ∀ h i, IdentDistrib (eps h i) (eps h 0) P P
  /-- Finite second moment of each coordinate (Condition C3). -/
  memLp_two : ∀ h a, MemLp (fun ω ↦ (eps h 0 ω).ofLp a) 2 P
  /-- Zero mean vector $\mathbb{E}[\boldsymbol{\varepsilon}_{h0}] = \mathbf{0}$ (Condition C2). -/
  mean_zero : ∀ h a, ∫ ω, (eps h 0 ω).ofLp a ∂P = 0
  /-- Covariance matrix $\mathrm{Cov}(\boldsymbol{\varepsilon}_{h0}) = \boldsymbol{\Sigma}_h$
  (Condition C2). -/
  cov_eq : ∀ h a b, ∫ ω, (eps h 0 ω).ofLp a * (eps h 0 ω).ofLp b ∂P = Sigma h a b
  /-- Positive-definite population covariances $\boldsymbol{\Sigma}_h \in \mathbb{S}^p_+$. -/
  posDef_cov : ∀ h, (Sigma h).PosDef
  /-- Positive limiting class proportions $\pi_h > 0$. -/
  pos_pi : ∀ h, 0 < pi h
  /-- Class sample sizes diverge: $n_h(n) \to \infty$. -/
  tendsto_sampleSize : ∀ h, Tendsto (sampleSize h) atTop atTop
  /-- Sample proportions converge: $\widehat{\pi}_h(n) \to \pi_h$. -/
  tendsto_prop : ∀ h,
    Tendsto (fun n ↦ (sampleSize h n : ℝ) / ∑ k : Fin H, (sampleSize k n : ℝ))
      atTop (𝓝 (pi h))

/-- Observations $\mathbf{X}_{hi} = \boldsymbol{\mu}_h + \boldsymbol{\varepsilon}_{hi}$
(Condition C1) indexed over `Fin (M.sampleSize h n)`. -/
@[expose] def PopulationModelC123.obs {P : Measure Ω} {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma)
    (h : Fin H) (n : ℕ) (i : Fin (M.sampleSize h n)) (ω : Ω) : EuclideanSpace ℝ ι :=
  μ h + M.eps h i.1 ω

lemma PopulationModelC123.obs_def {P : Measure Ω} {H : ℕ} {pi : Fin H → ℝ}
    {μ : Fin H → EuclideanSpace ℝ ι} {Sigma : Fin H → Matrix ι ι ℝ}
    (M : PopulationModelC123 H P pi μ Sigma)
    (h : Fin H) (n : ℕ) (i : Fin (M.sampleSize h n)) (ω : Ω) :
    M.obs h n i ω = μ h + M.eps h i.1 ω :=
  rfl

end PopulationModel

end Papers.arxiv_2510_27593
