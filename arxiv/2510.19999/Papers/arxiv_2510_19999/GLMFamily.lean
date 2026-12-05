module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixiao Wang, Zishan Shao, Ting Jiang,
   Aditya Devarakonda, "Enhanced Cyclic Coordinate Descent Methods for Elastic Net Penalized
   Linear Models", arXiv:2510.19999 (v1), https://arxiv.org/abs/2510.19999. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Exponential-Family Canonical Generalized Linear Models

This module formalizes the exponential-family density representation, canonical-form Generalized
Linear Model (GLM) cumulant structure, regularity and curvature conditions, and all four canonical
GLM families (`Gaussian`, `Bernoulli`, `Poisson`, and `Gamma`) from Section 3.1 and Table 1 of
Wang, Shao, Jiang, and Devarakonda (`arXiv:2510.19999v1`), together with the higher-order
derivative bounds used in the Taylor-expanded coordinate descent analysis of Appendix A.3.

## Main declarations

- `Papers.arxiv_2510_19999.expFamilyDensity`,
  `Papers.arxiv_2510_19999.CanonicalGLM`,
  `Papers.arxiv_2510_19999.expFamilyCanonicalDensity`,
  `Papers.arxiv_2510_19999.expFamilyCanonicalDensity_eq_expFamilyDensity`,
  `Papers.arxiv_2510_19999.log_expFamilyCanonicalDensity`: general and canonical-form
  univariate exponential-family densities and log-density decomposition.
- `Papers.arxiv_2510_19999.CanonicalGLM.IsTwiceDiff`,
  `Papers.arxiv_2510_19999.CanonicalGLM.IsTwiceDiffOn`,
  `Papers.arxiv_2510_19999.CanonicalGLM.IsThriceDiff`,
  `Papers.arxiv_2510_19999.CanonicalGLM.IsThriceDiffOn`,
  `Papers.arxiv_2510_19999.CanonicalGLM.HasBoundedDerivs`,
  `Papers.arxiv_2510_19999.CanonicalGLM.HasBoundedDerivsOn`,
  `Papers.arxiv_2510_19999.CanonicalGLM.IsStrictlyConvex`,
  `Papers.arxiv_2510_19999.CanonicalGLM.IsStrictlyConvexOn`,
  `Papers.arxiv_2510_19999.CanonicalGLM.HasLink`,
  `Papers.arxiv_2510_19999.CanonicalGLM.HasLinkOn`: differentiability, derivative bounds,
  strict convexity, monotonicity, and canonical link invertibility predicates.
- `Papers.arxiv_2510_19999.gaussianGLM`: Gaussian GLM $\mathcal{N}(\mu, \sigma^2)$ with
  identity link, exact derivatives, global derivative bounds, and strict convexity.
- `Papers.arxiv_2510_19999.bernoulliGLM`, `Papers.arxiv_2510_19999.logitLink`,
  `Papers.arxiv_2510_19999.bernoulliThirdDeriv`: Bernoulli logistic GLM with sigmoid mean and
  variance identities, global variance bound $1 / 4$, third-derivative bound, and logit link
  bijection on $(0, 1)$.
- `Papers.arxiv_2510_19999.poissonGLM`: Poisson GLM with exponential cumulant, global strict
  convexity, local derivative bounds on $[-B, B]$, and logarithmic link bijection on $(0, \infty)$.
- `Papers.arxiv_2510_19999.gammaGLM`, `Papers.arxiv_2510_19999.gammaTableGLM`,
  `Papers.arxiv_2510_19999.invNegLink`, `Papers.arxiv_2510_19999.gammaThirdDeriv`: Gamma GLM
  on the canonical negative domain $(-\infty, 0)$ with positive mean $(0, \infty)$, local
  derivative bounds away from zero, and the literal Table 1 parameterization on $(0, \infty)$.

## Source correspondence

Anchored to `arXiv:2510.19999v1`:

- Section 3.1, Equation (1) (`text/preliminary.tex`):
  `expFamilyDensity`.
- Section 3.1, canonical form and Equation (2) (`text/preliminary.tex`):
  `CanonicalGLM`, `expFamilyCanonicalDensity`, `expFamilyCanonicalDensity_eq_expFamilyDensity`,
  `log_expFamilyCanonicalDensity`, `CanonicalGLM.IsTwiceDiff`, `CanonicalGLM.IsTwiceDiffOn`,
  `CanonicalGLM.IsStrictlyConvex`, `CanonicalGLM.IsStrictlyConvexOn`, `CanonicalGLM.HasLink`,
  `CanonicalGLM.HasLinkOn`.
- Table 1 (`\label{tab:glm-types}`, `tables/glm_family.tex`):
  `gaussianGLM`, `bernoulliGLM`, `logitLink`, `poissonGLM`, `gammaGLM`, `gammaTableGLM`,
  `invNegLink`, and their derivative, convexity, and link-invertibility theorems.
- Appendix A.3 (`\label{prf:taylor-bound}`, `text/appendix_theory.tex`):
  `CanonicalGLM.IsThriceDiff`, `CanonicalGLM.IsThriceDiffOn`, `CanonicalGLM.HasBoundedDerivs`,
  `CanonicalGLM.HasBoundedDerivsOn`, `gaussianGLM_hasBoundedDerivs`, `bernoulliThirdDeriv`,
  `bernoulliGLM_hasBoundedDerivs`, `poissonGLM_hasLocalBoundedDerivs`,
  `gammaGLM_hasBoundedDerivsOn`.
-/

@[expose] public section

namespace Papers.arxiv_2510_19999

/-! ### Exponential family and canonical GLM structure -/

section ExponentialFamily

/-- Univariate exponential-family probability mass or density function
`f_Y(y | θ, τ) = c(y, τ) * exp((b(θ) * T(y) - F(θ)) / d(τ))` with base measure `base = c`,
natural parameter `natParam = b`, sufficient statistic `suffStat = T`, cumulant function
`cumulant = F`, and dispersion function `disp = d`. -/
noncomputable def expFamilyDensity (base : ℝ → ℝ → ℝ)
    (natParam suffStat cumulant disp : ℝ → ℝ) (y θ τ : ℝ) : ℝ :=
  base y τ * Real.exp ((natParam θ * suffStat y - cumulant θ) / disp τ)

/-- Definitional expansion of `expFamilyDensity`. -/
theorem expFamilyDensity_def (base : ℝ → ℝ → ℝ)
    (natParam suffStat cumulant disp : ℝ → ℝ) (y θ τ : ℝ) :
    expFamilyDensity base natParam suffStat cumulant disp y θ τ =
      base y τ * Real.exp ((natParam θ * suffStat y - cumulant θ) / disp τ) :=
  rfl

/-- Data specification of a canonical-form Generalized Linear Model (GLM), consisting of the
cumulant function `cumulant`, mean function `meanFn`, variance function `varFn`, and scalar
dispersion parameter `dispersion`. -/
@[ext]
structure CanonicalGLM where
  /-- Cumulant-generating function `F(θ)`. -/
  cumulant : ℝ → ℝ
  /-- Mean function `F'(θ)` giving the conditional expectation `E[Y | θ]`. -/
  meanFn : ℝ → ℝ
  /-- Variance function `F''(θ)` giving `Var(Y | θ) / d(τ)`. -/
  varFn : ℝ → ℝ
  /-- Dispersion parameter `d(τ)`. -/
  dispersion : ℝ

/-- Canonical-form exponential-family density
`f_Y(y | θ, τ) = c(y, τ) * exp((y * θ - M.cumulant θ) / M.dispersion)` associated with `M`. -/
noncomputable def expFamilyCanonicalDensity (M : CanonicalGLM) (base : ℝ → ℝ → ℝ)
    (y θ τ : ℝ) : ℝ :=
  base y τ * Real.exp ((y * θ - M.cumulant θ) / M.dispersion)

/-- Definitional expansion of `expFamilyCanonicalDensity`. -/
theorem expFamilyCanonicalDensity_def (M : CanonicalGLM) (base : ℝ → ℝ → ℝ) (y θ τ : ℝ) :
    expFamilyCanonicalDensity M base y θ τ =
      base y τ * Real.exp ((y * θ - M.cumulant θ) / M.dispersion) :=
  rfl

/-- The canonical-form density `expFamilyCanonicalDensity M base y θ τ` coincides with
`expFamilyDensity` when `natParam = id`, `suffStat = id`, and `disp = fun _ ↦ M.dispersion`. -/
theorem expFamilyCanonicalDensity_eq_expFamilyDensity (M : CanonicalGLM)
    (base : ℝ → ℝ → ℝ) (y θ τ : ℝ) :
    expFamilyCanonicalDensity M base y θ τ =
      expFamilyDensity base id id M.cumulant (fun _ ↦ M.dispersion) y θ τ := by
  rw [expFamilyCanonicalDensity_def, expFamilyDensity_def, id_eq, id_eq, mul_comm y θ]

/-- For a strictly positive base factor `0 < base y τ`, the logarithm of a canonical-form
exponential-family density equals `(y * θ - M.cumulant θ) / M.dispersion + log (base y τ)`. -/
theorem log_expFamilyCanonicalDensity {M : CanonicalGLM} {base : ℝ → ℝ → ℝ} {y θ τ : ℝ}
    (hbase : 0 < base y τ) :
    Real.log (expFamilyCanonicalDensity M base y θ τ) =
      (y * θ - M.cumulant θ) / M.dispersion + Real.log (base y τ) := by
  rw [expFamilyCanonicalDensity_def, Real.log_mul hbase.ne' (Real.exp_ne_zero _),
    Real.log_exp, add_comm]

/-- Response variance `Var(Y | θ) = M.varFn θ * M.dispersion` of a canonical GLM. -/
def CanonicalGLM.variance (M : CanonicalGLM) (θ : ℝ) : ℝ :=
  M.varFn θ * M.dispersion

/-- Definitional expansion of `CanonicalGLM.variance`. -/
theorem CanonicalGLM.variance_def (M : CanonicalGLM) (θ : ℝ) :
    M.variance θ = M.varFn θ * M.dispersion :=
  rfl

/-- The response variance `M.variance θ` is strictly positive whenever `0 < M.varFn θ` and
`0 < M.dispersion`. -/
theorem CanonicalGLM.variance_pos {M : CanonicalGLM} {θ : ℝ}
    (hv : 0 < M.varFn θ) (hd : 0 < M.dispersion) :
    0 < M.variance θ :=
  mul_pos hv hd

end ExponentialFamily

/-! ### Regularity, curvature, and link predicates -/

section Predicates

/-- Global twice-differentiability and positive dispersion of a canonical GLM: `M.cumulant` has
derivative `M.meanFn`, `M.meanFn` has derivative `M.varFn` across `ℝ`, and `0 < M.dispersion`. -/
def CanonicalGLM.IsTwiceDiff (M : CanonicalGLM) : Prop :=
  (∀ θ : ℝ, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
  (∀ θ : ℝ, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
  0 < M.dispersion

/-- Definitional equality for `CanonicalGLM.IsTwiceDiff`. -/
theorem CanonicalGLM.isTwiceDiff_def (M : CanonicalGLM) :
    M.IsTwiceDiff =
      ((∀ θ : ℝ, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
       (∀ θ : ℝ, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
       0 < M.dispersion) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsTwiceDiff`. -/
theorem CanonicalGLM.isTwiceDiff_iff (M : CanonicalGLM) :
    M.IsTwiceDiff ↔
      (∀ θ : ℝ, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
      0 < M.dispersion :=
  Iff.rfl

/-- Domain-restricted twice-differentiability and positive dispersion of a canonical GLM on
`D ⊆ ℝ`. -/
def CanonicalGLM.IsTwiceDiffOn (M : CanonicalGLM) (D : Set ℝ) : Prop :=
  (∀ θ ∈ D, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
  (∀ θ ∈ D, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
  0 < M.dispersion

/-- Definitional equality for `CanonicalGLM.IsTwiceDiffOn`. -/
theorem CanonicalGLM.isTwiceDiffOn_def (M : CanonicalGLM) (D : Set ℝ) :
    M.IsTwiceDiffOn D =
      ((∀ θ ∈ D, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
       (∀ θ ∈ D, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
       0 < M.dispersion) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsTwiceDiffOn`. -/
theorem CanonicalGLM.isTwiceDiffOn_iff (M : CanonicalGLM) (D : Set ℝ) :
    M.IsTwiceDiffOn D ↔
      (∀ θ ∈ D, HasDerivAt M.cumulant (M.meanFn θ) θ) ∧
      (∀ θ ∈ D, HasDerivAt M.meanFn (M.varFn θ) θ) ∧
      0 < M.dispersion :=
  Iff.rfl

/-- Global thrice-differentiability of a canonical GLM with third cumulant derivative `d3`. -/
def CanonicalGLM.IsThriceDiff (M : CanonicalGLM) (d3 : ℝ → ℝ) : Prop :=
  M.IsTwiceDiff ∧ (∀ θ : ℝ, HasDerivAt M.varFn (d3 θ) θ)

/-- Definitional equality for `CanonicalGLM.IsThriceDiff`. -/
theorem CanonicalGLM.isThriceDiff_def (M : CanonicalGLM) (d3 : ℝ → ℝ) :
    M.IsThriceDiff d3 = (M.IsTwiceDiff ∧ (∀ θ : ℝ, HasDerivAt M.varFn (d3 θ) θ)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsThriceDiff`. -/
theorem CanonicalGLM.isThriceDiff_iff (M : CanonicalGLM) (d3 : ℝ → ℝ) :
    M.IsThriceDiff d3 ↔ M.IsTwiceDiff ∧ (∀ θ : ℝ, HasDerivAt M.varFn (d3 θ) θ) :=
  Iff.rfl

/-- Domain-restricted thrice-differentiability of a canonical GLM on `D ⊆ ℝ` with third
cumulant derivative `d3`. -/
def CanonicalGLM.IsThriceDiffOn (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ) : Prop :=
  M.IsTwiceDiffOn D ∧ (∀ θ ∈ D, HasDerivAt M.varFn (d3 θ) θ)

/-- Definitional equality for `CanonicalGLM.IsThriceDiffOn`. -/
theorem CanonicalGLM.isThriceDiffOn_def (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ) :
    M.IsThriceDiffOn d3 D = (M.IsTwiceDiffOn D ∧ (∀ θ ∈ D, HasDerivAt M.varFn (d3 θ) θ)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsThriceDiffOn`. -/
theorem CanonicalGLM.isThriceDiffOn_iff (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ) :
    M.IsThriceDiffOn d3 D ↔ M.IsTwiceDiffOn D ∧ (∀ θ ∈ D, HasDerivAt M.varFn (d3 θ) θ) :=
  Iff.rfl

/-- Global second- and third-derivative bounds `|F''(θ)| ≤ M₂` and `|F'''(θ)| ≤ M₃` for a
thrice-differentiable canonical GLM. -/
def CanonicalGLM.HasBoundedDerivs (M : CanonicalGLM) (d3 : ℝ → ℝ) (M₂ M₃ : ℝ) : Prop :=
  M.IsThriceDiff d3 ∧ (∀ θ : ℝ, |M.varFn θ| ≤ M₂) ∧ (∀ θ : ℝ, |d3 θ| ≤ M₃)

/-- Definitional equality for `CanonicalGLM.HasBoundedDerivs`. -/
theorem CanonicalGLM.hasBoundedDerivs_def (M : CanonicalGLM) (d3 : ℝ → ℝ) (M₂ M₃ : ℝ) :
    M.HasBoundedDerivs d3 M₂ M₃ =
      (M.IsThriceDiff d3 ∧ (∀ θ : ℝ, |M.varFn θ| ≤ M₂) ∧ (∀ θ : ℝ, |d3 θ| ≤ M₃)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.HasBoundedDerivs`. -/
theorem CanonicalGLM.hasBoundedDerivs_iff (M : CanonicalGLM) (d3 : ℝ → ℝ) (M₂ M₃ : ℝ) :
    M.HasBoundedDerivs d3 M₂ M₃ ↔
      M.IsThriceDiff d3 ∧ (∀ θ : ℝ, |M.varFn θ| ≤ M₂) ∧ (∀ θ : ℝ, |d3 θ| ≤ M₃) :=
  Iff.rfl

/-- Domain-restricted second- and third-derivative bounds `|F''(θ)| ≤ M₂` and `|F'''(θ)| ≤ M₃`
on `D ⊆ ℝ`. -/
def CanonicalGLM.HasBoundedDerivsOn (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ)
    (M₂ M₃ : ℝ) : Prop :=
  M.IsThriceDiffOn d3 D ∧ (∀ θ ∈ D, |M.varFn θ| ≤ M₂) ∧ (∀ θ ∈ D, |d3 θ| ≤ M₃)

/-- Definitional equality for `CanonicalGLM.HasBoundedDerivsOn`. -/
theorem CanonicalGLM.hasBoundedDerivsOn_def (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ)
    (M₂ M₃ : ℝ) :
    M.HasBoundedDerivsOn d3 D M₂ M₃ =
      (M.IsThriceDiffOn d3 D ∧ (∀ θ ∈ D, |M.varFn θ| ≤ M₂) ∧ (∀ θ ∈ D, |d3 θ| ≤ M₃)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.HasBoundedDerivsOn`. -/
theorem CanonicalGLM.hasBoundedDerivsOn_iff (M : CanonicalGLM) (d3 : ℝ → ℝ) (D : Set ℝ)
    (M₂ M₃ : ℝ) :
    M.HasBoundedDerivsOn d3 D M₂ M₃ ↔
      M.IsThriceDiffOn d3 D ∧ (∀ θ ∈ D, |M.varFn θ| ≤ M₂) ∧ (∀ θ ∈ D, |d3 θ| ≤ M₃) :=
  Iff.rfl

/-- Global strict convexity condition `0 < M.varFn θ` for all `θ ∈ ℝ`. -/
def CanonicalGLM.IsStrictlyConvex (M : CanonicalGLM) : Prop :=
  ∀ θ : ℝ, 0 < M.varFn θ

/-- Definitional equality for `CanonicalGLM.IsStrictlyConvex`. -/
theorem CanonicalGLM.isStrictlyConvex_def (M : CanonicalGLM) :
    M.IsStrictlyConvex = (∀ θ : ℝ, 0 < M.varFn θ) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsStrictlyConvex`. -/
theorem CanonicalGLM.isStrictlyConvex_iff (M : CanonicalGLM) :
    M.IsStrictlyConvex ↔ ∀ θ : ℝ, 0 < M.varFn θ :=
  Iff.rfl

/-- Domain-restricted strict convexity condition `0 < M.varFn θ` for all `θ ∈ D`. -/
def CanonicalGLM.IsStrictlyConvexOn (M : CanonicalGLM) (D : Set ℝ) : Prop :=
  ∀ θ ∈ D, 0 < M.varFn θ

/-- Definitional equality for `CanonicalGLM.IsStrictlyConvexOn`. -/
theorem CanonicalGLM.isStrictlyConvexOn_def (M : CanonicalGLM) (D : Set ℝ) :
    M.IsStrictlyConvexOn D = (∀ θ ∈ D, 0 < M.varFn θ) :=
  rfl

/-- Logical characterization of `CanonicalGLM.IsStrictlyConvexOn`. -/
theorem CanonicalGLM.isStrictlyConvexOn_iff (M : CanonicalGLM) (D : Set ℝ) :
    M.IsStrictlyConvexOn D ↔ ∀ θ ∈ D, 0 < M.varFn θ :=
  Iff.rfl

/-- Global canonical link invertibility: `M.meanFn` maps `ℝ` into `meanDom` with two-sided
inverse `link` on `meanDom`. -/
def CanonicalGLM.HasLink (M : CanonicalGLM) (link : ℝ → ℝ) (meanDom : Set ℝ) : Prop :=
  (∀ θ : ℝ, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
  (∀ μ ∈ meanDom, M.meanFn (link μ) = μ)

/-- Definitional equality for `CanonicalGLM.HasLink`. -/
theorem CanonicalGLM.hasLink_def (M : CanonicalGLM) (link : ℝ → ℝ) (meanDom : Set ℝ) :
    M.HasLink link meanDom =
      ((∀ θ : ℝ, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
       (∀ μ ∈ meanDom, M.meanFn (link μ) = μ)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.HasLink`. -/
theorem CanonicalGLM.hasLink_iff (M : CanonicalGLM) (link : ℝ → ℝ) (meanDom : Set ℝ) :
    M.HasLink link meanDom ↔
      (∀ θ : ℝ, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
      (∀ μ ∈ meanDom, M.meanFn (link μ) = μ) :=
  Iff.rfl

/-- Domain-restricted canonical link invertibility: `M.meanFn` and `link` form mutually inverse
bijections between the canonical parameter domain `paramDom` and the mean domain `meanDom`. -/
def CanonicalGLM.HasLinkOn (M : CanonicalGLM) (link : ℝ → ℝ)
    (paramDom meanDom : Set ℝ) : Prop :=
  (∀ θ ∈ paramDom, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
  (∀ μ ∈ meanDom, link μ ∈ paramDom ∧ M.meanFn (link μ) = μ)

/-- Definitional equality for `CanonicalGLM.HasLinkOn`. -/
theorem CanonicalGLM.hasLinkOn_def (M : CanonicalGLM) (link : ℝ → ℝ)
    (paramDom meanDom : Set ℝ) :
    M.HasLinkOn link paramDom meanDom =
      ((∀ θ ∈ paramDom, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
       (∀ μ ∈ meanDom, link μ ∈ paramDom ∧ M.meanFn (link μ) = μ)) :=
  rfl

/-- Logical characterization of `CanonicalGLM.HasLinkOn`. -/
theorem CanonicalGLM.hasLinkOn_iff (M : CanonicalGLM) (link : ℝ → ℝ)
    (paramDom meanDom : Set ℝ) :
    M.HasLinkOn link paramDom meanDom ↔
      (∀ θ ∈ paramDom, M.meanFn θ ∈ meanDom ∧ link (M.meanFn θ) = θ) ∧
      (∀ μ ∈ meanDom, link μ ∈ paramDom ∧ M.meanFn (link μ) = μ) :=
  Iff.rfl

/-- Global twice-differentiability is equivalent to twice-differentiability on `Set.univ`. -/
theorem CanonicalGLM.isTwiceDiff_iff_isTwiceDiffOn_univ (M : CanonicalGLM) :
    M.IsTwiceDiff ↔ M.IsTwiceDiffOn Set.univ := by
  rw [M.isTwiceDiff_iff, M.isTwiceDiffOn_iff]
  simp only [Set.mem_univ, forall_true_left]

/-- Global thrice-differentiability is equivalent to thrice-differentiability on `Set.univ`. -/
theorem CanonicalGLM.isThriceDiff_iff_isThriceDiffOn_univ (M : CanonicalGLM) (d3 : ℝ → ℝ) :
    M.IsThriceDiff d3 ↔ M.IsThriceDiffOn d3 Set.univ := by
  rw [M.isThriceDiff_iff, M.isThriceDiffOn_iff, M.isTwiceDiff_iff_isTwiceDiffOn_univ]
  simp only [Set.mem_univ, forall_true_left]

/-- Global derivative boundedness is equivalent to derivative boundedness on `Set.univ`. -/
theorem CanonicalGLM.hasBoundedDerivs_iff_hasBoundedDerivsOn_univ (M : CanonicalGLM)
    (d3 : ℝ → ℝ) (M₂ M₃ : ℝ) :
    M.HasBoundedDerivs d3 M₂ M₃ ↔ M.HasBoundedDerivsOn d3 Set.univ M₂ M₃ := by
  rw [M.hasBoundedDerivs_iff, M.hasBoundedDerivsOn_iff,
    M.isThriceDiff_iff_isThriceDiffOn_univ]
  simp only [Set.mem_univ, forall_true_left]

/-- Global strict convexity is equivalent to strict convexity on `Set.univ`. -/
theorem CanonicalGLM.isStrictlyConvex_iff_isStrictlyConvexOn_univ (M : CanonicalGLM) :
    M.IsStrictlyConvex ↔ M.IsStrictlyConvexOn Set.univ := by
  rw [M.isStrictlyConvex_iff, M.isStrictlyConvexOn_iff]
  simp only [Set.mem_univ, forall_true_left]

/-- Global link invertibility is equivalent to link invertibility on `Set.univ`. -/
theorem CanonicalGLM.hasLink_iff_hasLinkOn_univ (M : CanonicalGLM) (link : ℝ → ℝ)
    (meanDom : Set ℝ) :
    M.HasLink link meanDom ↔ M.HasLinkOn link Set.univ meanDom := by
  rw [M.hasLink_iff, M.hasLinkOn_iff]
  simp only [Set.mem_univ, forall_true_left, true_and]

/-- Restricting `CanonicalGLM.IsTwiceDiff` to any subset `D ⊆ ℝ`. -/
theorem CanonicalGLM.IsTwiceDiff.isTwiceDiffOn {M : CanonicalGLM} (hM : M.IsTwiceDiff)
    (D : Set ℝ) :
    M.IsTwiceDiffOn D :=
  ⟨fun θ _ ↦ hM.1 θ, fun θ _ ↦ hM.2.1 θ, hM.2.2⟩

/-- Restricting `CanonicalGLM.IsThriceDiff` to any subset `D ⊆ ℝ`. -/
theorem CanonicalGLM.IsThriceDiff.isThriceDiffOn {M : CanonicalGLM} {d3 : ℝ → ℝ}
    (hM : M.IsThriceDiff d3) (D : Set ℝ) :
    M.IsThriceDiffOn d3 D :=
  ⟨hM.1.isTwiceDiffOn D, fun θ _ ↦ hM.2 θ⟩

/-- Restricting `CanonicalGLM.HasBoundedDerivs` to any subset `D ⊆ ℝ`. -/
theorem CanonicalGLM.HasBoundedDerivs.hasBoundedDerivsOn {M : CanonicalGLM} {d3 : ℝ → ℝ}
    {M₂ M₃ : ℝ} (hM : M.HasBoundedDerivs d3 M₂ M₃) (D : Set ℝ) :
    M.HasBoundedDerivsOn d3 D M₂ M₃ :=
  ⟨hM.1.isThriceDiffOn D, fun θ _ ↦ hM.2.1 θ, fun θ _ ↦ hM.2.2 θ⟩

/-- Restricting `CanonicalGLM.IsStrictlyConvex` to any subset `D ⊆ ℝ`. -/
theorem CanonicalGLM.IsStrictlyConvex.isStrictlyConvexOn {M : CanonicalGLM}
    (hM : M.IsStrictlyConvex) (D : Set ℝ) :
    M.IsStrictlyConvexOn D :=
  fun θ _ ↦ hM θ

/-- Restricting `CanonicalGLM.HasLink` to any subset `paramDom ⊆ ℝ`. -/
theorem CanonicalGLM.HasLink.hasLinkOn {M : CanonicalGLM} {link : ℝ → ℝ} {meanDom : Set ℝ}
    (hM : M.HasLink link meanDom) (paramDom : Set ℝ) (hsub : ∀ μ ∈ meanDom, link μ ∈ paramDom) :
    M.HasLinkOn link paramDom meanDom :=
  ⟨fun θ _ ↦ hM.1 θ, fun μ hμ ↦ ⟨hsub μ hμ, hM.2 μ hμ⟩⟩

/-- Under global twice-differentiability and strict convexity, `M.meanFn` is strictly monotone
on `ℝ`. -/
theorem CanonicalGLM.IsTwiceDiff.strictMono_meanFn {M : CanonicalGLM}
    (hM : M.IsTwiceDiff) (hcvx : M.IsStrictlyConvex) :
    StrictMono M.meanFn :=
  strictMono_of_hasDerivAt_pos hM.2.1 hcvx

/-- Under global twice-differentiability and strict convexity, `M.cumulant` is strictly convex
on `ℝ`. -/
theorem CanonicalGLM.IsTwiceDiff.strictConvexOn_cumulant {M : CanonicalGLM}
    (hM : M.IsTwiceDiff) (hcvx : M.IsStrictlyConvex) :
    StrictConvexOn ℝ Set.univ M.cumulant := by
  have hcont : Continuous M.cumulant :=
    Differentiable.continuous fun θ ↦ (hM.1 θ).differentiableAt
  have hderiv : deriv M.cumulant = M.meanFn := funext fun θ ↦ (hM.1 θ).deriv
  refine strictConvexOn_univ_of_deriv2_pos hcont fun θ ↦ ?_
  change 0 < deriv (deriv M.cumulant) θ
  rw [hderiv, (hM.2.1 θ).deriv]
  exact hcvx θ

/-- Under global twice-differentiability and strict convexity, `M.cumulant` is convex on `ℝ`. -/
theorem CanonicalGLM.IsTwiceDiff.convexOn_cumulant {M : CanonicalGLM}
    (hM : M.IsTwiceDiff) (hcvx : M.IsStrictlyConvex) :
    ConvexOn ℝ Set.univ M.cumulant :=
  (hM.strictConvexOn_cumulant hcvx).convexOn

/-- On any open convex domain `D ⊆ ℝ`, twice-differentiability and strict convexity imply strict
convexity of `M.cumulant` on `D`. -/
theorem CanonicalGLM.IsTwiceDiffOn.strictConvexOn_cumulant {M : CanonicalGLM} {D : Set ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hM : M.IsTwiceDiffOn D) (hcvx : M.IsStrictlyConvexOn D) :
    StrictConvexOn ℝ D M.cumulant := by
  have hcont : ContinuousOn M.cumulant D := fun θ hθ ↦
    (hM.1 θ hθ).differentiableAt.continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos hD_conv hcont fun θ hθ ↦ ?_
  have hθD : θ ∈ D := interior_subset hθ
  have heq : deriv M.cumulant =ᶠ[nhds θ] M.meanFn := by
    filter_upwards [hD_open.mem_nhds hθD] with x hx
    exact (hM.1 x hx).deriv
  change 0 < deriv (deriv M.cumulant) θ
  rw [heq.deriv_eq, (hM.2.1 θ hθD).deriv]
  exact hcvx θ hθD

end Predicates

/-! ### Gaussian GLM -/

section Gaussian

/-- Canonical Gaussian GLM `N(μ, σ^2)` with cumulant `F(θ) = (1 / 2) * θ^2`, mean function
`F'(θ) = θ`, variance function `F''(θ) = 1`, and dispersion `d(τ) = σ^2`. -/
noncomputable def gaussianGLM (σ : ℝ) : CanonicalGLM where
  cumulant θ := 1 / 2 * θ ^ 2
  meanFn θ := θ
  varFn _ := 1
  dispersion := σ ^ 2

/-- Definitional expansion of `gaussianGLM`. -/
theorem gaussianGLM_def (σ : ℝ) :
    gaussianGLM σ =
      { cumulant := fun θ ↦ 1 / 2 * θ ^ 2
        meanFn := fun θ ↦ θ
        varFn := fun _ ↦ 1
        dispersion := σ ^ 2 } :=
  rfl

@[simp]
theorem gaussianGLM_cumulant (σ θ : ℝ) : (gaussianGLM σ).cumulant θ = 1 / 2 * θ ^ 2 :=
  rfl

@[simp]
theorem gaussianGLM_meanFn (σ θ : ℝ) : (gaussianGLM σ).meanFn θ = θ :=
  rfl

@[simp]
theorem gaussianGLM_varFn (σ θ : ℝ) : (gaussianGLM σ).varFn θ = 1 :=
  rfl

@[simp]
theorem gaussianGLM_dispersion (σ : ℝ) : (gaussianGLM σ).dispersion = σ ^ 2 :=
  rfl

/-- For any nonzero scale `σ ≠ 0`, `gaussianGLM σ` is twice differentiable on `ℝ`. -/
theorem gaussianGLM_isTwiceDiff {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianGLM σ).IsTwiceDiff := by
  refine ⟨fun θ ↦ ?_, fun θ ↦ hasDerivAt_id θ, sq_pos_of_ne_zero hσ⟩
  have h := (hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)
  have hd : 1 / 2 * ((2 : ℕ) * θ ^ (2 - 1)) = (gaussianGLM σ).meanFn θ := by
    simp only [gaussianGLM_meanFn, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith
  rwa [hd] at h

/-- For any nonzero scale `σ ≠ 0`, `gaussianGLM σ` is thrice differentiable with zero third
cumulant derivative. -/
theorem gaussianGLM_isThriceDiff {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianGLM σ).IsThriceDiff (fun _ ↦ 0) :=
  ⟨gaussianGLM_isTwiceDiff hσ, fun θ ↦ hasDerivAt_const θ (1 : ℝ)⟩

/-- For any nonzero scale `σ ≠ 0`, `gaussianGLM σ` has globally bounded second and third
derivatives with `M₂ = 1` and `M₃ = 0`. -/
theorem gaussianGLM_hasBoundedDerivs {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianGLM σ).HasBoundedDerivs (fun _ ↦ 0) 1 0 :=
  ⟨gaussianGLM_isThriceDiff hσ, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- `gaussianGLM σ` is globally strictly convex on `ℝ`. -/
theorem gaussianGLM_isStrictlyConvex (σ : ℝ) :
    (gaussianGLM σ).IsStrictlyConvex :=
  fun _ ↦ zero_lt_one

/-- `gaussianGLM σ` has global identity link on `Set.univ`. -/
theorem gaussianGLM_hasLink (σ : ℝ) :
    (gaussianGLM σ).HasLink id Set.univ :=
  ⟨fun _ ↦ ⟨Set.mem_univ _, rfl⟩, fun _ _ ↦ rfl⟩

end Gaussian

/-! ### Bernoulli (logistic) GLM -/

section Bernoulli

/-- Canonical Bernoulli (logistic) GLM with cumulant `F(θ) = log (1 + exp θ)`, mean function
`F'(θ) = exp θ / (1 + exp θ)`, variance function `F''(θ) = exp θ / (1 + exp θ)^2`, and
dispersion `d(τ) = 1`. -/
noncomputable def bernoulliGLM : CanonicalGLM where
  cumulant θ := Real.log (1 + Real.exp θ)
  meanFn θ := Real.exp θ / (1 + Real.exp θ)
  varFn θ := Real.exp θ / (1 + Real.exp θ) ^ 2
  dispersion := 1

/-- Definitional expansion of `bernoulliGLM`. -/
theorem bernoulliGLM_def :
    bernoulliGLM =
      { cumulant := fun θ ↦ Real.log (1 + Real.exp θ)
        meanFn := fun θ ↦ Real.exp θ / (1 + Real.exp θ)
        varFn := fun θ ↦ Real.exp θ / (1 + Real.exp θ) ^ 2
        dispersion := 1 } :=
  rfl

@[simp]
theorem bernoulliGLM_cumulant (θ : ℝ) :
    bernoulliGLM.cumulant θ = Real.log (1 + Real.exp θ) :=
  rfl

@[simp]
theorem bernoulliGLM_meanFn (θ : ℝ) :
    bernoulliGLM.meanFn θ = Real.exp θ / (1 + Real.exp θ) :=
  rfl

@[simp]
theorem bernoulliGLM_varFn (θ : ℝ) :
    bernoulliGLM.varFn θ = Real.exp θ / (1 + Real.exp θ) ^ 2 :=
  rfl

@[simp]
theorem bernoulliGLM_dispersion :
    bernoulliGLM.dispersion = 1 :=
  rfl

/-- Canonical logit link function `p ↦ log (p / (1 - p))` on `(0, 1)`. -/
noncomputable def logitLink (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- Definitional expansion of `logitLink`. -/
theorem logitLink_def (p : ℝ) : logitLink p = Real.log (p / (1 - p)) :=
  rfl

/-- Third derivative of the Bernoulli cumulant function:
`F'''(θ) = exp θ * (1 - exp θ) / (1 + exp θ)^3`. -/
noncomputable def bernoulliThirdDeriv (θ : ℝ) : ℝ :=
  Real.exp θ * (1 - Real.exp θ) / (1 + Real.exp θ) ^ 3

/-- Definitional expansion of `bernoulliThirdDeriv`. -/
theorem bernoulliThirdDeriv_def (θ : ℝ) :
    bernoulliThirdDeriv θ = Real.exp θ * (1 - Real.exp θ) / (1 + Real.exp θ) ^ 3 :=
  rfl

/-- Equivalence of `bernoulliGLM.meanFn θ` with the standard logistic sigmoid `Real.sigmoid θ`. -/
theorem bernoulliGLM_meanFn_eq_sigmoid (θ : ℝ) :
    bernoulliGLM.meanFn θ = Real.sigmoid θ := by
  rw [bernoulliGLM_meanFn, Real.sigmoid_def, Real.exp_neg]
  have hexp : Real.exp θ ≠ 0 := Real.exp_ne_zero θ
  field_simp
  ring

/-- Equivalence of `bernoulliGLM.varFn θ` with `Real.sigmoid θ * (1 - Real.sigmoid θ)`. -/
theorem bernoulliGLM_varFn_eq_sigmoid (θ : ℝ) :
    bernoulliGLM.varFn θ = Real.sigmoid θ * (1 - Real.sigmoid θ) := by
  rw [bernoulliGLM_varFn, ← bernoulliGLM_meanFn_eq_sigmoid, bernoulliGLM_meanFn]
  have hpos : 1 + Real.exp θ ≠ 0 := by positivity
  field_simp
  ring

/-- Representation of `bernoulliThirdDeriv θ` in terms of `Real.sigmoid θ`. -/
theorem bernoulliThirdDeriv_eq_sigmoid (θ : ℝ) :
    bernoulliThirdDeriv θ =
      Real.sigmoid θ * (1 - Real.sigmoid θ) * (1 - 2 * Real.sigmoid θ) := by
  rw [bernoulliThirdDeriv_def, ← bernoulliGLM_meanFn_eq_sigmoid, bernoulliGLM_meanFn]
  have hpos : 1 + Real.exp θ ≠ 0 := by positivity
  field_simp
  ring

/-- `logitLink` is a left inverse of `Real.sigmoid` on `ℝ`. -/
@[simp]
theorem logitLink_sigmoid (θ : ℝ) : logitLink (Real.sigmoid θ) = θ := by
  rw [logitLink_def, Real.log_sigmoid_div_one_sub]

/-- `logitLink` is a right inverse of `Real.sigmoid` on `Set.Ioo 0 1`. -/
theorem sigmoid_logitLink {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sigmoid (logitLink p) = p := by
  rw [logitLink_def, Real.sigmoid_log_div_one_sub hp0 hp1]

/-- `bernoulliGLM` is globally twice differentiable on `ℝ`. -/
theorem bernoulliGLM_isTwiceDiff : bernoulliGLM.IsTwiceDiff := by
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_, zero_lt_one⟩
  · rw [bernoulliGLM_meanFn_eq_sigmoid]
    exact Real.hasDerivAt_log_one_add_exp θ
  · have hfn : bernoulliGLM.meanFn = Real.sigmoid := funext bernoulliGLM_meanFn_eq_sigmoid
    rw [hfn, bernoulliGLM_varFn_eq_sigmoid]
    exact Real.hasDerivAt_sigmoid θ

/-- `bernoulliGLM` is globally thrice differentiable with third derivative `bernoulliThirdDeriv`. -/
theorem bernoulliGLM_isThriceDiff : bernoulliGLM.IsThriceDiff bernoulliThirdDeriv := by
  refine ⟨bernoulliGLM_isTwiceDiff, fun θ ↦ ?_⟩
  have hfn : bernoulliGLM.varFn = fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) :=
    funext bernoulliGLM_varFn_eq_sigmoid
  rw [hfn, bernoulliThirdDeriv_eq_sigmoid]
  have hs := Real.hasDerivAt_sigmoid θ
  have h1ms : HasDerivAt (fun x ↦ 1 - Real.sigmoid x)
      (0 - Real.sigmoid θ * (1 - Real.sigmoid θ)) θ :=
    (hasDerivAt_const θ (1 : ℝ)).sub hs
  convert hs.mul h1ms using 1
  ring

/-- `bernoulliGLM` is globally strictly convex on `ℝ`. -/
theorem bernoulliGLM_isStrictlyConvex : bernoulliGLM.IsStrictlyConvex := by
  intro θ
  rw [bernoulliGLM_varFn]
  positivity

/-- The Bernoulli variance function is bounded above by `1 / 4` everywhere on `ℝ`. -/
theorem bernoulliGLM_varFn_le_quarter (θ : ℝ) : bernoulliGLM.varFn θ ≤ 1 / 4 := by
  rw [bernoulliGLM_varFn_eq_sigmoid]
  nlinarith [sq_nonneg (Real.sigmoid θ - 1 / 2)]

/-- The third derivative of the Bernoulli cumulant is bounded in magnitude by `1 / 4` everywhere
on `ℝ`. -/
theorem abs_bernoulliThirdDeriv_le_quarter (θ : ℝ) : |bernoulliThirdDeriv θ| ≤ 1 / 4 := by
  rw [bernoulliThirdDeriv_eq_sigmoid, abs_mul]
  have hs0 : 0 ≤ Real.sigmoid θ := Real.sigmoid_nonneg θ
  have hs1 : Real.sigmoid θ ≤ 1 := Real.sigmoid_le_one θ
  have hvar_nn : 0 ≤ Real.sigmoid θ * (1 - Real.sigmoid θ) :=
    mul_nonneg hs0 (sub_nonneg.mpr hs1)
  have hvar_le : Real.sigmoid θ * (1 - Real.sigmoid θ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.sigmoid θ - 1 / 2)]
  have hmid : |1 - 2 * Real.sigmoid θ| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg hvar_nn]
  calc
    Real.sigmoid θ * (1 - Real.sigmoid θ) * |1 - 2 * Real.sigmoid θ|
      ≤ (1 / 4) * 1 := mul_le_mul hvar_le hmid (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := mul_one _

/-- The third derivative of the Bernoulli cumulant is bounded in magnitude by `1` everywhere
on `ℝ`. -/
theorem abs_bernoulliThirdDeriv_le_one (θ : ℝ) : |bernoulliThirdDeriv θ| ≤ 1 := by
  linarith [abs_bernoulliThirdDeriv_le_quarter θ]

/-- `bernoulliGLM` has globally bounded second and third derivatives with `M₂ = 1 / 4` and
`M₃ = 1 / 4`. -/
theorem bernoulliGLM_hasBoundedDerivs :
    bernoulliGLM.HasBoundedDerivs bernoulliThirdDeriv (1 / 4) (1 / 4) := by
  refine ⟨bernoulliGLM_isThriceDiff, fun θ ↦ ?_, abs_bernoulliThirdDeriv_le_quarter⟩
  rw [abs_of_pos (bernoulliGLM_isStrictlyConvex θ)]
  exact bernoulliGLM_varFn_le_quarter θ

/-- `bernoulliGLM` has globally bounded second and third derivatives with `M₂ = 1 / 4` and
`M₃ = 1`. -/
theorem bernoulliGLM_hasBoundedDerivs_one :
    bernoulliGLM.HasBoundedDerivs bernoulliThirdDeriv (1 / 4) 1 :=
  ⟨bernoulliGLM_isThriceDiff, bernoulliGLM_hasBoundedDerivs.2.1, abs_bernoulliThirdDeriv_le_one⟩

/-- `logitLink` is the canonical link inverse for `bernoulliGLM` on the open unit interval
`Set.Ioo 0 1`. -/
theorem bernoulliGLM_hasLink :
    bernoulliGLM.HasLink logitLink (Set.Ioo 0 1) := by
  refine ⟨fun θ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [bernoulliGLM_meanFn_eq_sigmoid]
    exact ⟨⟨Real.sigmoid_pos θ, Real.sigmoid_lt_one θ⟩, logitLink_sigmoid θ⟩
  · rw [bernoulliGLM_meanFn_eq_sigmoid]
    exact sigmoid_logitLink hμ.1 hμ.2

end Bernoulli

/-! ### Poisson GLM -/

section Poisson

/-- Canonical Poisson GLM with cumulant `F(θ) = exp θ`, mean function `F'(θ) = exp θ`,
variance function `F''(θ) = exp θ`, and dispersion `d(τ) = 1`. -/
noncomputable def poissonGLM : CanonicalGLM where
  cumulant := Real.exp
  meanFn := Real.exp
  varFn := Real.exp
  dispersion := 1

/-- Definitional expansion of `poissonGLM`. -/
theorem poissonGLM_def :
    poissonGLM =
      { cumulant := Real.exp
        meanFn := Real.exp
        varFn := Real.exp
        dispersion := 1 } :=
  rfl

@[simp]
theorem poissonGLM_cumulant (θ : ℝ) : poissonGLM.cumulant θ = Real.exp θ :=
  rfl

@[simp]
theorem poissonGLM_meanFn (θ : ℝ) : poissonGLM.meanFn θ = Real.exp θ :=
  rfl

@[simp]
theorem poissonGLM_varFn (θ : ℝ) : poissonGLM.varFn θ = Real.exp θ :=
  rfl

@[simp]
theorem poissonGLM_dispersion : poissonGLM.dispersion = 1 :=
  rfl

/-- `poissonGLM` is globally twice differentiable on `ℝ`. -/
theorem poissonGLM_isTwiceDiff : poissonGLM.IsTwiceDiff :=
  ⟨fun θ ↦ Real.hasDerivAt_exp θ, fun θ ↦ Real.hasDerivAt_exp θ, zero_lt_one⟩

/-- `poissonGLM` is globally thrice differentiable with third derivative `Real.exp`. -/
theorem poissonGLM_isThriceDiff : poissonGLM.IsThriceDiff Real.exp :=
  ⟨poissonGLM_isTwiceDiff, fun θ ↦ Real.hasDerivAt_exp θ⟩

/-- `poissonGLM` is globally strictly convex on `ℝ`. -/
theorem poissonGLM_isStrictlyConvex : poissonGLM.IsStrictlyConvex :=
  fun θ ↦ Real.exp_pos θ

/-- On any symmetric compact interval `Set.Icc (-B) B`, the second and third derivatives of
`poissonGLM` are bounded in magnitude by `Real.exp B`. -/
theorem poissonGLM_hasLocalBoundedDerivs (B : ℝ) :
    ∀ θ ∈ Set.Icc (-B) B,
      |poissonGLM.varFn θ| ≤ Real.exp B ∧ |Real.exp θ| ≤ Real.exp B := by
  intro θ hθ
  have hexp : |Real.exp θ| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos θ)]
    exact Real.exp_le_exp.mpr hθ.2
  exact ⟨hexp, hexp⟩

/-- For `0 ≤ B`, `Set.Icc (-B) B` is nonempty and both `|poissonGLM.varFn θ|` and `|Real.exp θ|`
are bounded by `Real.exp B` on `Set.Icc (-B) B`. -/
theorem poissonGLM_hasLocalBoundedDerivs_nonempty {B : ℝ} (hB : 0 ≤ B) :
    (Set.Icc (-B) B).Nonempty ∧
      ∀ θ ∈ Set.Icc (-B) B, |poissonGLM.varFn θ| ≤ Real.exp B ∧ |Real.exp θ| ≤ Real.exp B :=
  ⟨⟨0, by linarith, hB⟩, poissonGLM_hasLocalBoundedDerivs B⟩

/-- `poissonGLM` has bounded second and third derivatives on `Set.Icc (-B) B` with bounds
`M₂ = Real.exp B` and `M₃ = Real.exp B`. -/
theorem poissonGLM_hasBoundedDerivsOn (B : ℝ) :
    poissonGLM.HasBoundedDerivsOn Real.exp (Set.Icc (-B) B) (Real.exp B) (Real.exp B) :=
  ⟨poissonGLM_isThriceDiff.isThriceDiffOn _,
   fun θ hθ ↦ (poissonGLM_hasLocalBoundedDerivs B θ hθ).1,
   fun θ hθ ↦ (poissonGLM_hasLocalBoundedDerivs B θ hθ).2⟩

/-- `Real.log` is the canonical link inverse for `poissonGLM` on `Set.Ioi 0`. -/
theorem poissonGLM_hasLink : poissonGLM.HasLink Real.log (Set.Ioi 0) :=
  ⟨fun θ ↦ ⟨Real.exp_pos θ, Real.log_exp θ⟩, fun _ hμ ↦ Real.exp_log hμ⟩

end Poisson

/-! ### Gamma GLM -/

section Gamma

/-- Canonical negative-inverse link function `μ ↦ -1 / μ` for the Gamma GLM. -/
noncomputable def invNegLink (μ : ℝ) : ℝ :=
  -1 / μ

/-- Definitional expansion of `invNegLink`. -/
theorem invNegLink_def (μ : ℝ) : invNegLink μ = -1 / μ :=
  rfl

/-- Third derivative `θ ↦ -2 / θ^3` of the Gamma cumulant function away from `0`. -/
noncomputable def gammaThirdDeriv (θ : ℝ) : ℝ :=
  -2 / θ ^ 3

/-- Definitional expansion of `gammaThirdDeriv`. -/
theorem gammaThirdDeriv_def (θ : ℝ) : gammaThirdDeriv θ = -2 / θ ^ 3 :=
  rfl

/-- Canonical Gamma GLM on the natural negative parameter domain `Set.Iio 0`, with cumulant
`F(θ) = -log (-θ)`, positive mean `F'(θ) = -1 / θ`, variance function `F''(θ) = 1 / θ^2`, and
dispersion `d(τ) = α`. -/
noncomputable def gammaGLM (α : ℝ) : CanonicalGLM where
  cumulant θ := -Real.log (-θ)
  meanFn θ := -1 / θ
  varFn θ := 1 / θ ^ 2
  dispersion := α

/-- Definitional expansion of `gammaGLM`. -/
theorem gammaGLM_def (α : ℝ) :
    gammaGLM α =
      { cumulant := fun θ ↦ -Real.log (-θ)
        meanFn := fun θ ↦ -1 / θ
        varFn := fun θ ↦ 1 / θ ^ 2
        dispersion := α } :=
  rfl

@[simp]
theorem gammaGLM_cumulant (α θ : ℝ) : (gammaGLM α).cumulant θ = -Real.log (-θ) :=
  rfl

@[simp]
theorem gammaGLM_meanFn (α θ : ℝ) : (gammaGLM α).meanFn θ = -1 / θ :=
  rfl

@[simp]
theorem gammaGLM_varFn (α θ : ℝ) : (gammaGLM α).varFn θ = 1 / θ ^ 2 :=
  rfl

@[simp]
theorem gammaGLM_dispersion (α : ℝ) : (gammaGLM α).dispersion = α :=
  rfl

/-- Literal Table 1 Gamma GLM parameterization with cumulant `F(θ) = -log θ`, mean function
`F'(θ) = -1 / θ`, variance function `F''(θ) = 1 / θ^2`, and dispersion `d(τ) = α` on `Set.Ioi 0`. -/
noncomputable def gammaTableGLM (α : ℝ) : CanonicalGLM where
  cumulant θ := -Real.log θ
  meanFn θ := -1 / θ
  varFn θ := 1 / θ ^ 2
  dispersion := α

/-- Definitional expansion of `gammaTableGLM`. -/
theorem gammaTableGLM_def (α : ℝ) :
    gammaTableGLM α =
      { cumulant := fun θ ↦ -Real.log θ
        meanFn := fun θ ↦ -1 / θ
        varFn := fun θ ↦ 1 / θ ^ 2
        dispersion := α } :=
  rfl

@[simp]
theorem gammaTableGLM_cumulant (α θ : ℝ) : (gammaTableGLM α).cumulant θ = -Real.log θ :=
  rfl

@[simp]
theorem gammaTableGLM_meanFn (α θ : ℝ) : (gammaTableGLM α).meanFn θ = -1 / θ :=
  rfl

@[simp]
theorem gammaTableGLM_varFn (α θ : ℝ) : (gammaTableGLM α).varFn θ = 1 / θ ^ 2 :=
  rfl

@[simp]
theorem gammaTableGLM_dispersion (α : ℝ) : (gammaTableGLM α).dispersion = α :=
  rfl

private theorem hasDerivAt_neg_div_self {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / θ ^ 2) θ := by
  have heq : (fun x : ℝ ↦ -1 / x) = fun x : ℝ ↦ (-1 : ℝ) * x⁻¹ := by
    funext x
    rw [neg_div, one_div, neg_one_mul]
  rw [heq]
  convert (hasDerivAt_inv hθ).const_mul (-1 : ℝ) using 1
  ring

private theorem hasDerivAt_one_div_sq {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (gammaThirdDeriv θ) θ := by
  have heq : (fun x : ℝ ↦ 1 / x ^ 2) = fun x : ℝ ↦ (x ^ 2)⁻¹ := by
    funext x
    exact one_div (x ^ 2)
  rw [heq, gammaThirdDeriv_def]
  convert (hasDerivAt_pow 2 θ).inv (pow_ne_zero 2 hθ) using 1
  field_simp
  ring

/-- For `0 < α`, `gammaGLM α` is twice differentiable on the canonical negative domain
`Set.Iio 0`. -/
theorem gammaGLM_isTwiceDiffOn {α : ℝ} (hα : 0 < α) :
    (gammaGLM α).IsTwiceDiffOn (Set.Iio 0) := by
  refine ⟨fun θ hθ ↦ ?_, fun _ hθ ↦ hasDerivAt_neg_div_self hθ.ne, hα⟩
  have hneg : -θ ≠ 0 := neg_ne_zero.mpr hθ.ne
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log (-x)) (-((-θ)⁻¹ * (-1))) θ :=
    ((Real.hasDerivAt_log hneg).comp θ (hasDerivAt_id θ).neg).neg
  have h2 : -((-θ)⁻¹ * (-1)) = (gammaGLM α).meanFn θ := by
    rw [gammaGLM_meanFn, inv_neg]
    ring
  rwa [h2] at h1

/-- For `0 < α`, `gammaGLM α` is thrice differentiable on `Set.Iio 0` with third derivative
`gammaThirdDeriv`. -/
theorem gammaGLM_isThriceDiffOn {α : ℝ} (hα : 0 < α) :
    (gammaGLM α).IsThriceDiffOn gammaThirdDeriv (Set.Iio 0) :=
  ⟨gammaGLM_isTwiceDiffOn hα, fun _ hθ ↦ hasDerivAt_one_div_sq hθ.ne⟩

/-- `gammaGLM α` is strictly convex on `Set.Iio 0`. -/
theorem gammaGLM_isStrictlyConvexOn (α : ℝ) :
    (gammaGLM α).IsStrictlyConvexOn (Set.Iio 0) :=
  fun _ hθ ↦ div_pos zero_lt_one (sq_pos_of_ne_zero hθ.ne)

/-- `invNegLink` is the canonical link inverse for `gammaGLM α`, mapping `Set.Iio 0` bijectively
onto `Set.Ioi 0`. -/
theorem gammaGLM_hasLinkOn (α : ℝ) :
    (gammaGLM α).HasLinkOn invNegLink (Set.Iio 0) (Set.Ioi 0) := by
  refine ⟨fun θ hθ ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hmean_pos : 0 < (gammaGLM α).meanFn θ := by
      rw [gammaGLM_meanFn]
      have hpos : 0 < -θ := neg_pos.mpr hθ
      have heq : -1 / θ = 1 / (-θ) := by rw [neg_div, div_neg]
      rw [heq]
      exact div_pos zero_lt_one hpos
    refine ⟨hmean_pos, ?_⟩
    rw [gammaGLM_meanFn, invNegLink_def]
    field_simp
  · have hlink_neg : invNegLink μ < 0 := by
      rw [invNegLink_def, neg_div, one_div]
      exact neg_lt_zero.mpr (inv_pos.mpr hμ)
    refine ⟨hlink_neg, ?_⟩
    rw [gammaGLM_meanFn, invNegLink_def]
    field_simp

/-- On any compact interval `Set.Icc (-B) (-ε)` with `0 < ε` inside `(-∞, 0)`, `gammaGLM α`
(for `0 < α`) has bounded second and third derivatives with bounds `1 / ε^2` and `2 / ε^3`. -/
theorem gammaGLM_hasBoundedDerivsOn {α B ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    (gammaGLM α).HasBoundedDerivsOn gammaThirdDeriv (Set.Icc (-B) (-ε))
      (1 / ε ^ 2) (2 / ε ^ 3) := by
  have hsub : ∀ θ ∈ Set.Icc (-B) (-ε), θ ∈ Set.Iio (0 : ℝ) :=
    fun _ hθ ↦ Set.mem_Iio.mpr (by linarith [hθ.2])
  refine ⟨⟨⟨fun θ hθ ↦ (gammaGLM_isTwiceDiffOn hα).1 θ (hsub θ hθ),
      fun θ hθ ↦ (gammaGLM_isTwiceDiffOn hα).2.1 θ (hsub θ hθ), hα⟩,
      fun θ hθ ↦ (gammaGLM_isThriceDiffOn hα).2 θ (hsub θ hθ)⟩,
    fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hθ_neg : θ < 0 := hsub θ hθ
    have hε_le : ε ≤ -θ := by linarith [hθ.2]
    have hsq : ε ^ 2 ≤ θ ^ 2 := by
      have hsq' : ε ^ 2 ≤ (-θ) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
      simpa only [neg_sq] using hsq'
    rw [gammaGLM_varFn, abs_of_pos (div_pos zero_lt_one (sq_pos_of_ne_zero hθ_neg.ne))]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hε) hsq
  · have hθ_neg : θ < 0 := hsub θ hθ
    have hε_le : ε ≤ |θ| := by
      rw [abs_of_neg hθ_neg]
      linarith [hθ.2]
    have hcube : ε ^ 3 ≤ |θ| ^ 3 := pow_le_pow_left₀ hε.le hε_le 3
    rw [gammaThirdDeriv_def, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hε 3) hcube

/-- For `0 < α`, `gammaTableGLM α` (matching the literal Table 1 formula `F(θ) = -log θ`) is
twice differentiable on `Set.Ioi 0`. -/
theorem gammaTableGLM_isTwiceDiffOn {α : ℝ} (hα : 0 < α) :
    (gammaTableGLM α).IsTwiceDiffOn (Set.Ioi 0) := by
  refine ⟨fun θ hθ ↦ ?_, fun _ hθ ↦ hasDerivAt_neg_div_self hθ.ne', hα⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-θ⁻¹) θ :=
    (Real.hasDerivAt_log hθ.ne').neg
  have h2 : -θ⁻¹ = (gammaTableGLM α).meanFn θ := by
    rw [gammaTableGLM_meanFn]
    ring
  rwa [h2] at h1

/-- For `0 < α`, `gammaTableGLM α` is thrice differentiable on `Set.Ioi 0` with third
derivative `gammaThirdDeriv`. -/
theorem gammaTableGLM_isThriceDiffOn {α : ℝ} (hα : 0 < α) :
    (gammaTableGLM α).IsThriceDiffOn gammaThirdDeriv (Set.Ioi 0) :=
  ⟨gammaTableGLM_isTwiceDiffOn hα, fun _ hθ ↦ hasDerivAt_one_div_sq hθ.ne'⟩

/-- `gammaTableGLM α` is strictly convex on `Set.Ioi 0`. -/
theorem gammaTableGLM_isStrictlyConvexOn (α : ℝ) :
    (gammaTableGLM α).IsStrictlyConvexOn (Set.Ioi 0) :=
  fun _ hθ ↦ div_pos zero_lt_one (sq_pos_of_ne_zero hθ.ne')

/-- `invNegLink` maps `Set.Ioi 0` bijectively onto `Set.Iio 0` as the link inverse of
`gammaTableGLM α`. -/
theorem gammaTableGLM_hasLinkOn (α : ℝ) :
    (gammaTableGLM α).HasLinkOn invNegLink (Set.Ioi 0) (Set.Iio 0) := by
  refine ⟨fun θ hθ ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hmean_neg : (gammaTableGLM α).meanFn θ < 0 := by
      rw [gammaTableGLM_meanFn, neg_div]
      exact neg_lt_zero.mpr (div_pos zero_lt_one hθ)
    refine ⟨hmean_neg, ?_⟩
    rw [gammaTableGLM_meanFn, invNegLink_def]
    field_simp
  · have hlink_pos : 0 < invNegLink μ := by
      rw [invNegLink_def, neg_div, one_div]
      exact neg_pos.mpr (inv_lt_zero.mpr hμ)
    refine ⟨hlink_pos, ?_⟩
    rw [gammaTableGLM_meanFn, invNegLink_def]
    field_simp

end Gamma

end Papers.arxiv_2510_19999
