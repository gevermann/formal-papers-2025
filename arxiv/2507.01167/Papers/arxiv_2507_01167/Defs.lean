/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SpectralPartition.Basic
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import PaperLib.Probability.Tightness
public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Definitions, Test Statistics, and Regularity Conditions for Subset CUE-AR Inference

Foundational definitions for the subset Continuous Updating Estimator Anderson–Rubin (`AR_C`)
statistic, heteroskedasticity and autocorrelation consistent (HAC) long-run covariance estimators,
truncated singular value decomposition (TSVD) regularization, orthogonalized Jacobian projectors,
and high-level asymptotic regularity conditions.

## Main declarations

* `IsAdmissibleKernel`, `IsStandardHACKernel`: kernel class `\mathscr{K}` (`Defn`, L331–338) and
  repaired standard `k(0) = 1` HAC kernel class.
* `empiricalMoment`, `popLongRunVar`, `hacLongRunVar`, `hacCrossLongRunVar`, `cueCriterion`,
  `subsetARStat`, `arConfidenceRegion`, `asymptoticSize`: CUE criterion, subset `AR_C` test
  statistic, AR confidence region, and asymptotic size (`eq:gn_hat`–`eq:AsySz`).
* `pseudoResidual`, `empiricalMomentJac`, `piGamma`, `jacResidual`, `lambdaHatOne`,
  `lambdaHatTwo`, `lambdaHatZ`, `lambdaHatV`, `orthJacMatrix`, `colSpaceProj`,
  `orthAnnihilator`, `tsvdGram`, `perturbedGamma`: orthogonalized CUE first-order objects and
  TSVD perturbation (`eq:epsilon_nt_h`–`eq:gamma_til_TSVD`).
* `IsAsympTightSequence`, `HoldsNullMomentCond`, `HoldsOmegaConv`, `HoldsJacConv`,
  `HoldsLambdaConv`, `HoldsJointCLT`, `HoldsLinearIVMoment`: high-level regularity assumptions
  (`assu:Asy_Tightness`–`assu:CLT`, `assu:Mom_W`).

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex`:
  * `Defn` (L331–338): `IsAdmissibleKernel`, `IsStandardHACKernel`.
  * `eq:gn_hat` (L284), `eq:Omega_hat` (L341), `eq:CUAR` (L352), `CI` (L373), `eq:AsySz` (L680):
    `empiricalMoment`, `popLongRunVar`, `hacLongRunVar`, `cueCriterion`, `subsetARStat`,
    `arConfidenceRegion`, `asymptoticSize`.
  * `assu:Asy_Tightness` (L429), `assu:H0` (L483), `assu:Omega_Conv` (L514), `assu:g_gamma` (L582),
    `assu:Lambda` (L631), `assu:CLT` (L652), `assu:Mom_W` (L996): `IsAsympTightSequence`,
    `HoldsNullMomentCond`, `HoldsOmegaConv`, `HoldsJacConv`, `HoldsLambdaConv`, `HoldsJointCLT`,
    `HoldsLinearIVMoment`.
  * `eq:epsilon_nt_h`–`eq:gamma_til_TSVD` (L558–848): `pseudoResidual`, `empiricalMomentJac`,
    `piGamma`, `jacResidual`, `lambdaHatOne`, `lambdaHatTwo`, `lambdaHatZ`, `lambdaHatV`,
    `orthJacMatrix`, `colSpaceProj`, `orthAnnihilator`, `tsvdGram`, `perturbedGamma`.

## Formalization notes

* `Defn` (L334) states `k(0) = 0` instead of `k(0) = 1`; both `IsAdmissibleKernel` (verbatim) and
  `IsStandardHACKernel` (`k(0) = 1`) are defined here so `ErrataIdentities` exhibits the degeneracy
  at `a_n = 1` while the main asymptotic results use `IsStandardHACKernel`.
* `eq:Lambda_hat` (L618) defines
  `\hat{\Lambda}_n(\gamma) = \partial \vec\hat{\Omega}_n / \partial \gamma'`,
  which equals `lambdaHatOne + lambdaHatTwo`, whereas `eq:Def_A_hat` (L756), `L1835`, and `L2135`
  require the single-sided cross-derivative `lambdaHatTwo`.
* `eq:Lambda_hat_V` (L627) and `assu:Lambda` (L634) index `V_{n,t} \otimes \varepsilon_{n,t}`
  instead of `V_{n,s} \otimes \varepsilon_{n,t}` (`L1855`, `L1892`).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Kernel Functions and HAC Covariance Estimators (`Defn`, `eq:gn_hat`, `eq:Omega_hat`) -/

section Kernels

/-- Verbatim kernel class `\mathscr{K}` from `Defn` (L331–338), which writes `k(0) = 0`, evenness
`k(x) = k(-x)`, `L¹` integrability, and non-negative Fourier transform `\psi(\xi) \ge 0`. -/
def IsAdmissibleKernel (k : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, k x ∈ Set.Icc (-1 : ℝ) 1) ∧
    k 0 = 0 ∧
    (∀ x : ℝ, k x = k (-x)) ∧
    Integrable k volume ∧
    ∀ ξ : ℝ, 0 ≤ (∫ x : ℝ, (k x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).re

/-- Repaired standard HAC kernel class (De Jong and Davidson 2000; Andrews 1991) with `k(0) = 1`,
bounded range `[-1, 1]`, symmetry, `L¹` integrability, and non-negative spectral density. -/
def IsStandardHACKernel (k : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, k x ∈ Set.Icc (-1 : ℝ) 1) ∧
    k 0 = 1 ∧
    (∀ x : ℝ, k x = k (-x)) ∧
    Integrable k volume ∧
    ∀ ξ : ℝ, 0 ≤ (∫ x : ℝ, (k x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).re

theorem isAdmissibleKernel_def (k : ℝ → ℝ) :
    IsAdmissibleKernel k =
      ((∀ x : ℝ, k x ∈ Set.Icc (-1 : ℝ) 1) ∧ k 0 = 0 ∧ (∀ x : ℝ, k x = k (-x)) ∧
        Integrable k volume ∧
        ∀ ξ : ℝ, 0 ≤ (∫ x : ℝ, (k x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).re) :=
  rfl

theorem isStandardHACKernel_def (k : ℝ → ℝ) :
    IsStandardHACKernel k =
      ((∀ x : ℝ, k x ∈ Set.Icc (-1 : ℝ) 1) ∧ k 0 = 1 ∧ (∀ x : ℝ, k x = k (-x)) ∧
        Integrable k volume ∧
        ∀ ξ : ℝ, 0 ≤ (∫ x : ℝ, (k x : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))).re) :=
  rfl

theorem isStandardHACKernel_zero {k : ℝ → ℝ} (hk : IsStandardHACKernel k) : k 0 = 1 :=
  hk.2.1

theorem isAdmissibleKernel_zero {k : ℝ → ℝ} (hk : IsAdmissibleKernel k) : k 0 = 0 :=
  hk.2.1

end Kernels

/-! ### 2. Empirical Moments, HAC Matrices, CUE Criterion, and Subset `AR_C` Statistic -/

section TestStatistics

variable {Ω : Type*} {d d_β d_γ : ℕ}

/-- Empirical moment vector `\hat{g}_n(\beta, \gamma) = n^{-1} \sum_{t=1}^n g_{n,t}(\beta, \gamma)`
(`eq:gn_hat`, L284), indexed over `t ∈ Finset.Icc 1 n`. -/
def empiricalMoment (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) : Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, g n t β γ ω

theorem empiricalMoment_def (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    empiricalMoment g n β γ ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, g n t β γ ω :=
  rfl

@[simp]
theorem empiricalMoment_apply (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) (i : Fin d) :
    empiricalMoment g n β γ ω i = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, g n t β γ ω i := by
  simp [empiricalMoment]

/-- Population long-run second-moment matrix `\Omega_n(\beta, \gamma) = n^{-1} \sum_{t=1}^n
\sum_{s=1}^n E[g_{n,t}(\beta, \gamma) g_{n,s}(\beta, \gamma)']` (L313, L516). -/
def popLongRunVar [MeasurableSpace Ω] (P : Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      ∫ ω, g n t β γ ω i * g n s β γ ω j ∂P

theorem popLongRunVar_def [MeasurableSpace Ω] (P : Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) :
    popLongRunVar P g n β γ = Matrix.of fun i j ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        ∫ ω, g n t β γ ω i * g n s β γ ω j ∂P :=
  rfl

@[simp]
theorem popLongRunVar_apply [MeasurableSpace Ω] (P : Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (i j : Fin d) :
    popLongRunVar P g n β γ i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        ∫ ω, g n t β γ ω i * g n s β γ ω j ∂P :=
  rfl

/-- Cross-parameter HAC covariance matrix `\hat{\Omega}_n(\theta_1, \theta_2)` (L1422). -/
def hacCrossLongRunVar (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β₁ : Fin d_β → ℝ) (γ₁ : Fin d_γ → ℝ)
    (β₂ : Fin d_β → ℝ) (γ₂ : Fin d_γ → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) * g n t β₁ γ₁ ω i * g n s β₂ γ₂ ω j

theorem hacCrossLongRunVar_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β₁ : Fin d_β → ℝ) (γ₁ : Fin d_γ → ℝ)
    (β₂ : Fin d_β → ℝ) (γ₂ : Fin d_γ → ℝ) (ω : Ω) :
    hacCrossLongRunVar k a g n β₁ γ₁ β₂ γ₂ ω = Matrix.of fun i j ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * g n t β₁ γ₁ ω i * g n s β₂ γ₂ ω j :=
  rfl

@[simp]
theorem hacCrossLongRunVar_apply (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β₁ : Fin d_β → ℝ) (γ₁ : Fin d_γ → ℝ)
    (β₂ : Fin d_β → ℝ) (γ₂ : Fin d_γ → ℝ) (ω : Ω) (i j : Fin d) :
    hacCrossLongRunVar k a g n β₁ γ₁ β₂ γ₂ ω i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * g n t β₁ γ₁ ω i * g n s β₂ γ₂ ω j :=
  rfl

/-- HAC long-run covariance estimator `\hat{\Omega}_n(\beta, \gamma)` (`eq:Omega_hat`, L341). -/
def hacLongRunVar (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  hacCrossLongRunVar k a g n β γ β γ ω

theorem hacLongRunVar_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    hacLongRunVar k a g n β γ ω = hacCrossLongRunVar k a g n β γ β γ ω :=
  rfl

@[simp]
theorem hacLongRunVar_apply (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) (i j : Fin d) :
    hacLongRunVar k a g n β γ ω i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) * g n t β γ ω i * g n s β γ ω j :=
  rfl

/-- Continuous Updating Estimator (CUE) objective function
`Q_n(\beta, \gamma) = n \hat{g}_n(\beta, \gamma)' \hat{\Omega}_n(\beta, \gamma)^{-1}
\hat{g}_n(\beta, \gamma)` (L348). -/
def cueCriterion (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) : ℝ :=
  let ghat := empiricalMoment g n β γ ω
  let omInv := (hacLongRunVar k a g n β γ ω)⁻¹
  (n : ℝ) * (ghat ⬝ᵥ (omInv *ᵥ ghat))

theorem cueCriterion_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    cueCriterion k a g n β γ ω =
      (n : ℝ) * (empiricalMoment g n β γ ω ⬝ᵥ
        ((hacLongRunVar k a g n β γ ω)⁻¹ *ᵥ empiricalMoment g n β γ ω)) :=
  rfl

/-- Subset Anderson–Rubin statistic `\mathrm{AR}_C(\beta) =
\inf_{\gamma : (\beta, \gamma) \in \Theta} Q_n(\beta, \gamma)` (`eq:CUAR`, L352). -/
def subsetARStat (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (ω : Ω) : ℝ :=
  sInf ((fun γ : Fin d_γ → ℝ ↦ cueCriterion k a g n β γ ω) '' {γ | (β, γ) ∈ Θ})

theorem subsetARStat_def (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (β : Fin d_β → ℝ) (ω : Ω) :
    subsetARStat Θ k a g n β ω =
      sInf ((fun γ : Fin d_γ → ℝ ↦ cueCriterion k a g n β γ ω) '' {γ | (β, γ) ∈ Θ}) :=
  rfl

/-- Nominal level-`(1 - \alpha)` subset Anderson–Rubin confidence region
`\mathrm{CI} = \{\beta \in \Pi_\beta(\Theta) \mid \mathrm{AR}_C(\beta) \le c_{1-\alpha}\}`
(L373), explicitly restricting to parameters `\beta` with a nonempty parameter slice
`\{\gamma \mid (\beta, \gamma) \in \Theta\}` so `Real.sInf ∅ = 0` cannot leak outside `\Theta`. -/
def arConfidenceRegion (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (ω : Ω) : Set (Fin d_β → ℝ) :=
  {β : Fin d_β → ℝ |
    (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
    subsetARStat Θ k a g n β ω ≤
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α)}

theorem arConfidenceRegion_def (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (n : ℕ) (α : ℝ) (ω : Ω) :
    arConfidenceRegion Θ k a g n α ω =
      {β : Fin d_β → ℝ |
        (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
        subsetARStat Θ k a g n β ω ≤
          (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α)} :=
  rfl

@[simp]
theorem mem_arConfidenceRegion_iff {Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))}
    {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {n : ℕ} {α : ℝ} {ω : Ω} {β : Fin d_β → ℝ} :
    β ∈ arConfidenceRegion Θ k a g n α ω ↔
      (∃ γ : Fin d_γ → ℝ, (β, γ) ∈ Θ) ∧
      subsetARStat Θ k a g n β ω ≤
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α) :=
  Iff.rfl

/-- Asymptotic size `\mathrm{AsySz}_\alpha = \limsup_{n\to\infty} \sup_{\chi \in \mathscr{X}}
P_{\chi, n}(\mathrm{AR}_C(\beta_{\chi, n, 0}) > c_{1-\alpha, \chi^2_{d-d_\gamma}})`
(`eq:AsySz`, L680), evaluated on a single fixed moment function `g₀(\chi_{n,t}; \beta, \gamma)`
and double arrays `\chi_n = \{\chi_{n,t}\}_{t \ge 1}`
(`\chi : \iota \to \mathbb{N} \to \mathbb{N} \to \Omega \to \mathbb{R}^{d_\chi}`). -/
def asymptoticSize {ι : Type*} [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω)
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (α : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ ⨆ χ : ι, (P χ n).real {ω : Ω |
    (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α) <
      subsetARStat Θ k a (g χ) n (β₀ χ n) ω}) atTop

theorem asymptoticSize_def {ι : Type*} [MeasurableSpace Ω] (P : ι → ℕ → Measure Ω)
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ι → ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ι → ℕ → Fin d_β → ℝ) (α : ℝ) :
    asymptoticSize P Θ k a g β₀ α =
      limsup (fun n : ℕ ↦ ⨆ χ : ι, (P χ n).real {ω : Ω |
        (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))).quantile (1 - α) <
          subsetARStat Θ k a (g χ) n (β₀ χ n) ω}) atTop :=
  rfl

end TestStatistics

/-! ### 3. Orthogonalized First-Order Objects, Projectors, and TSVD Perturbation -/

section OrthogonalizedObjects

variable {Ω : Type*} {d d_β d_γ : ℕ}

/-- Pseudo-residual `\varepsilon_{n,t} = g_{n,t}(\beta_{n,0}, \gamma_{n,0})`
(`eq:epsilon_nt_h`, L558). -/
def pseudoResidual (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) : Fin d → ℝ :=
  g n t (β₀ n) (γ₀ n) ω

theorem pseudoResidual_def (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) :
    pseudoResidual g β₀ γ₀ n t ω = g n t (β₀ n) (γ₀ n) ω :=
  rfl

/-- Sample Jacobian average `\hat{g}_{n,\gamma}(\gamma) =
n^{-1} \sum_{t=1}^n g_{n,t}^\gamma(\beta_{n,0}, \gamma)` (`eq:g_gamma(gamma)_hat`, L566). -/
def empiricalMomentJac
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d_γ) ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t (β₀ n) γ ω

theorem empiricalMomentJac_def
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    empiricalMomentJac gJac β₀ n γ ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, gJac n t (β₀ n) γ ω :=
  rfl

@[simp]
theorem empiricalMomentJac_apply
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) (i : Fin d) (j : Fin d_γ) :
    empiricalMomentJac gJac β₀ n γ ω i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, gJac n t (β₀ n) γ ω i j := by
  simp [empiricalMomentJac, Matrix.sum_apply]

/-- Mean Jacobian matrix `\Pi_{n,\gamma} =
n^{-1} \sum_{t=1}^n E[g_{n,t}^\gamma(\beta_{n,0}, \gamma_{n,0})]` (L597, L1839). -/
def piGamma [MeasurableSpace Ω] (P : Measure Ω)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) : Matrix (Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun i j ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∫ ω, gJac n t (β₀ n) (γ₀ n) ω i j ∂P

theorem piGamma_def [MeasurableSpace Ω] (P : Measure Ω)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) :
    piGamma P gJac β₀ γ₀ n = Matrix.of fun i j ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∫ ω, gJac n t (β₀ n) (γ₀ n) ω i j ∂P :=
  rfl

/-- Centered Jacobian pseudo-residual
`V_{n,t} = g_{n,t}^\gamma(\beta_{n,0}, \gamma_{n,0}) - \Pi_{n,\gamma}` (`eq:Vnt`, L602). -/
def jacResidual [MeasurableSpace Ω] (P : Measure Ω)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d_γ) ℝ :=
  gJac n t (β₀ n) (γ₀ n) ω - piGamma P gJac β₀ γ₀ n

theorem jacResidual_def [MeasurableSpace Ω] (P : Measure Ω)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n t : ℕ) (ω : Ω) :
    jacResidual P gJac β₀ γ₀ n t ω = gJac n t (β₀ n) (γ₀ n) ω - piGamma P gJac β₀ γ₀ n :=
  rfl

/-- Column matrix representation `Matrix.of fun i (_ : Unit) ↦ v i` of a vector `v : Fin d → ℝ`. -/
def colVecMat (v : Fin d → ℝ) : Matrix (Fin d) Unit ℝ :=
  Matrix.of fun i (_ : Unit) ↦ v i

theorem colVecMat_def (v : Fin d → ℝ) :
    colVecMat v = Matrix.of fun i (_ : Unit) ↦ v i :=
  rfl

@[simp]
theorem colVecMat_apply (v : Fin d → ℝ) (i : Fin d) (u : Unit) :
    colVecMat v i u = v i :=
  rfl

/-- Row matrix representation `Matrix.of fun (_ : Unit) j ↦ v j` of a vector `v : Fin d → ℝ`. -/
def rowVecMat (v : Fin d → ℝ) : Matrix Unit (Fin d) ℝ :=
  Matrix.of fun (_ : Unit) j ↦ v j

theorem rowVecMat_def (v : Fin d → ℝ) :
    rowVecMat v = Matrix.of fun (_ : Unit) j ↦ v j :=
  rfl

@[simp]
theorem rowVecMat_apply (v : Fin d → ℝ) (u : Unit) (j : Fin d) :
    rowVecMat v u j = v j :=
  rfl

/-- First Kronecker-vec HAC derivative summand `\hat{\Lambda}_n^1(\gamma)` (L2118–2119):
`n^{-1} \sum_{t,s} k((t-s)/a_n) (g_{n,s}(\beta_{n,0}, \gamma) \otimes I_d)
g_{n,t}^\gamma(\beta_{n,0}, \gamma)`. -/
def lambdaHatOne (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    Matrix (Fin d × Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) * g n s (β₀ n) γ ω pq.1 * gJac n t (β₀ n) γ ω pq.2 j

/-- Second Kronecker-vec HAC derivative summand `\hat{\Lambda}_n^2(\gamma)` (L1835, L2118–2119):
`n^{-1} \sum_{t,s} k((t-s)/a_n) (g_{n,s}^\gamma(\beta_{n,0}, \gamma) \otimes
g_{n,t}(\beta_{n,0}, \gamma))`. -/
def lambdaHatTwo (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    Matrix (Fin d × Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω pq.1 j * g n t (β₀ n) γ ω pq.2

theorem lambdaHatOne_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    lambdaHatOne k a g gJac β₀ n γ ω =
      Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * g n s (β₀ n) γ ω pq.1 * gJac n t (β₀ n) γ ω pq.2 j :=
  rfl

theorem lambdaHatTwo_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ : Fin d_γ → ℝ) (ω : Ω) :
    lambdaHatTwo k a g gJac β₀ n γ ω =
      Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) * gJac n s (β₀ n) γ ω pq.1 j * g n t (β₀ n) γ ω pq.2 :=
  rfl

/-- Mean-Jacobian HAC component `\hat{\Lambda}_{z,n,0} = n^{-1} \sum_{t,s} k((t-s)/a_n)
(I_d \otimes \varepsilon_{n,t})` (`eq:Lambda_hat_z`, L623). -/
def lambdaHatZ (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin d × Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
    k (((t : ℝ) - (s : ℝ)) / a n) •
      Matrix.of fun (pq : Fin d × Fin d) (j : Fin d) ↦
        (1 : Matrix (Fin d) (Fin d) ℝ) pq.1 j * pseudoResidual g β₀ γ₀ n t ω pq.2

/-- Residual-Jacobian HAC component `\hat{\Lambda}_{V,n,0} = n^{-1} \sum_{t,s} k((t-s)/a_n)
(V_{n,s} \otimes \varepsilon_{n,t})` (L1855; repairing the `V_{n,t}` index typo in
`eq:Lambda_hat_V`). -/
def lambdaHatV [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin d × Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      k (((t : ℝ) - (s : ℝ)) / a n) *
        jacResidual P gJac β₀ γ₀ n s ω pq.1 j * pseudoResidual g β₀ γ₀ n t ω pq.2

theorem lambdaHatZ_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    lambdaHatZ k a g β₀ γ₀ n ω =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        k (((t : ℝ) - (s : ℝ)) / a n) •
          Matrix.of fun (pq : Fin d × Fin d) (j : Fin d) ↦
            (1 : Matrix (Fin d) (Fin d) ℝ) pq.1 j * pseudoResidual g β₀ γ₀ n t ω pq.2 :=
  rfl

theorem lambdaHatV_def [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    lambdaHatV P k a g gJac β₀ γ₀ n ω =
      Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
        (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          k (((t : ℝ) - (s : ℝ)) / a n) *
            jacResidual P gJac β₀ γ₀ n s ω pq.1 j * pseudoResidual g β₀ γ₀ n t ω pq.2 :=
  rfl

/-- Kronecker contraction `(I_d \otimes u') \Lambda` mapping a `(d^2 \times d_\gamma)` matrix
`\Lambda` and a `d`-vector `u` to the `(d \times d_\gamma)` matrix with `(i, j)` entry
`\sum_q u_q \Lambda_{(i, q), j}` (`eq:Def_A_hat`, L756). -/
def kronRowContract (u : Fin d → ℝ) (Λ : Matrix (Fin d × Fin d) (Fin d_γ) ℝ) :
    Matrix (Fin d) (Fin d_γ) ℝ :=
  Matrix.of fun i j ↦ ∑ q : Fin d, u q * Λ (i, q) j

theorem kronRowContract_def (u : Fin d → ℝ) (Λ : Matrix (Fin d × Fin d) (Fin d_γ) ℝ) :
    kronRowContract u Λ = Matrix.of fun i j ↦ ∑ q : Fin d, u q * Λ (i, q) j :=
  rfl

@[simp]
theorem kronRowContract_apply (u : Fin d → ℝ) (Λ : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (i : Fin d) (j : Fin d_γ) :
    kronRowContract u Λ i j = ∑ q : Fin d, u q * Λ (i, q) j :=
  rfl

/-- Orthogonalized Jacobian matrix `\hat{A}_n = \hat{\Omega}_{n,0}^{-1/2}
(\hat{g}_{n,\gamma}(\gamma_{n,0}) - (I_d \otimes \hat{g}_{n,0}' \hat{\Omega}_{n,0}^{-1})
\hat{\Lambda}_n^2(\gamma_{n,0}))` (`eq:Def_A_hat`, L756). -/
def orthJacMatrix (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d_γ) ℝ :=
  let om0 := hacLongRunVar k a g n (β₀ n) (γ₀ n) ω
  let om0HalfInv := (CFC.sqrt om0)⁻¹
  let g0 := empiricalMoment g n (β₀ n) (γ₀ n) ω
  let u := om0⁻¹ *ᵥ g0
  om0HalfInv *
    (empiricalMomentJac gJac β₀ n (γ₀ n) ω -
      kronRowContract u (lambdaHatTwo k a g gJac β₀ n (γ₀ n) ω))

theorem orthJacMatrix_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    orthJacMatrix k a g gJac β₀ γ₀ n ω =
      (CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹ *
        (empiricalMomentJac gJac β₀ n (γ₀ n) ω -
          kronRowContract ((hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹ *ᵥ
            empiricalMoment g n (β₀ n) (γ₀ n) ω)
            (lambdaHatTwo k a g gJac β₀ n (γ₀ n) ω)) :=
  rfl

/-- Orthogonal column-space projector `P_A = A (A' A)^+ A'` built from canonical
`Matrix.hermitianPseudoInverse`. -/
def colSpaceProj (A : Matrix (Fin d) (Fin d_γ) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * (Aᵀ * A).hermitianPseudoInverse * Aᵀ

/-- Orthogonal complement projector `M_A = I_d - P_A` (L886). -/
def orthAnnihilator (A : Matrix (Fin d) (Fin d_γ) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - colSpaceProj A

theorem colSpaceProj_def (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    colSpaceProj A = A * (Aᵀ * A).hermitianPseudoInverse * Aᵀ :=
  rfl

theorem orthAnnihilator_def (A : Matrix (Fin d) (Fin d_γ) ℝ) :
    orthAnnihilator A = 1 - colSpaceProj A :=
  rfl

/-- Truncated singular value decomposition (TSVD) eigenvalue-thresholded Gram matrix
`\mathring{\Gamma} = \hat{R} \mathring{\Delta} \hat{R}'` (`eq:Gamma_dot`, L826–833), keeping
eigenvalues strictly exceeding `ε`. -/
def tsvdGram (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ) (ε : ℝ) : Matrix (Fin d_γ) (Fin d_γ) ℝ :=
  cfc (fun x : ℝ ↦ if ε < x then x else 0) Γhat

theorem tsvdGram_def (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ) (ε : ℝ) :
    tsvdGram Γhat ε = cfc (fun x : ℝ ↦ if ε < x then x else 0) Γhat :=
  rfl

/-- Regularized CUE-FOC perturbation `\tilde{\gamma}_{n,0} = \gamma_{n,0} - \mathring{\Gamma}_n^+
\hat{A}_n' \hat{\Omega}_{n,0}^{-1/2} \hat{g}_{n,0}` (`eq:gamma_til_TSVD`, L848). -/
def perturbedGamma (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) : Fin d_γ → ℝ :=
  let om0 := hacLongRunVar k a g n (β₀ n) (γ₀ n) ω
  let om0HalfInv := (CFC.sqrt om0)⁻¹
  let ghatJac := empiricalMomentJac gJac β₀ n (γ₀ n) ω
  let Γhat := ghatJacᵀ * om0⁻¹ * ghatJac
  let ΓringPlus := (tsvdGram Γhat ε).hermitianPseudoInverse
  let Ahat := orthJacMatrix k a g gJac β₀ γ₀ n ω
  let g0 := empiricalMoment g n (β₀ n) (γ₀ n) ω
  γ₀ n - ΓringPlus *ᵥ (Ahatᵀ *ᵥ (om0HalfInv *ᵥ g0))

theorem perturbedGamma_def (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) :
    perturbedGamma k a g gJac β₀ γ₀ ε n ω =
      γ₀ n - (tsvdGram
        ((empiricalMomentJac gJac β₀ n (γ₀ n) ω)ᵀ *
          (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹ *
          empiricalMomentJac gJac β₀ n (γ₀ n) ω) ε).hermitianPseudoInverse *ᵥ
        ((orthJacMatrix k a g gJac β₀ γ₀ n ω)ᵀ *ᵥ
          ((CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹ *ᵥ
            empiricalMoment g n (β₀ n) (γ₀ n) ω)) :=
  rfl

end OrthogonalizedObjects

/-! ### 4. High-Level Regularity Conditions (`assu:Asy_Tightness`–`assu:CLT`, `assu:Mom_W`) -/

section Assumptions

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

/-- Assumption 1 (`assu:Asy_Tightness`, L429–438): measurability and asymptotic tightness of the
sequence of laws of `X_n : Ω → E` in a topological space `E` (in particular `E = ℕ → Fin d_χ → ℝ`
with the product topology for `\mathbb{R}^\infty`). -/
def IsAsympTightSequence {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) : Prop :=
  (∀ n : ℕ, Measurable (X n)) ∧ IsTightMeasureSet {((P n).map (X n)) | n : ℕ}

/-- Assumption 2 (`assu:H0`, L483–497): compact parameter space `\Theta`, `C^2` differentiability in
`\gamma` with Jacobian `gJac`, interior pseudo-true sequence `\theta_{n,0} = (\beta_{n,0},
\gamma_{n,0}) \in \mathrm{int}\,\Theta`, null moment condition `n^{-1/2} \sum_{t=1}^n
E[g_{n,t}(\theta_{n,0})] = 0`, and subsequential limit `\theta_0 \in \mathrm{int}\,\Theta`. -/
def HoldsNullMomentCond (P : ℕ → Measure Ω)
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ) : Prop :=
  IsCompact Θ ∧
    (∀ n t ω β, ContDiff ℝ 2 (fun γ ↦ g n t β γ ω)) ∧
    (∀ n t ω β γ i j,
      fderiv ℝ (fun γ' ↦ g n t β γ' ω i) γ (Pi.single j 1) = gJac n t β γ ω i j) ∧
    (∀ n : ℕ, (β₀ n, γ₀ n) ∈ interior Θ) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ i : Fin d,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ∫ ω, g n t (β₀ n) (γ₀ n) ω i ∂P n = 0) ∧
    StrictMono subseq ∧
    Tendsto (fun k ↦ (β₀ (subseq k), γ₀ (subseq k))) atTop (𝓝 (βLim, γLim)) ∧
    (βLim, γLim) ∈ interior Θ

/-- Assumption 3 (`assu:Omega_Conv`, L514–527): continuous symmetric limit matrix `\Omega(\theta)`
with uniform lower eigenvalue bound `\lambda_{\min}(\Omega(\theta)) \ge K_\Omega > 0` on `\Theta`,
and convergence of `\Omega_{n_k}(\theta_{n_k,0})`, `\hat{\Omega}_{n_k}(\theta_{n_k,0})`, and
`\hat{\Omega}_{n_k}(\hat{\theta}_{n_k})` to `\Omega(\theta_0)` along converging subsequences. -/
def HoldsOmegaConv [NeZero d] (P : ℕ → Measure Ω)
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ K_Ω : ℝ, 0 < K_Ω ∧
    Continuous ΩLim.uncurry ∧
    (∀ θ ∈ Θ, ∃ hΩ : (ΩLim θ.1 θ.2).IsHermitian, K_Ω ≤ hΩ.minEigenvalue) ∧
    Tendsto (fun m ↦ popLongRunVar (P (subseq m)) g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)))
      atTop (𝓝 (ΩLim βLim γLim)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
      ‖hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω - ΩLim βLim γLim‖})
      atTop (𝓝 0)) ∧
    (∀ (βHat : ℕ → Ω → Fin d_β → ℝ) (γHat : ℕ → Ω → Fin d_γ → ℝ),
      (∀ δ : ℝ, 0 < δ → Tendsto (fun m ↦ (P (subseq m)).real {ω | δ ≤
        ‖(βHat (subseq m) ω, γHat (subseq m) ω) - (βLim, γLim)‖}) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
        ‖hacLongRunVar k a g (subseq m) (βHat (subseq m) ω) (γHat (subseq m) ω) ω -
          ΩLim βLim γLim‖}) atTop (𝓝 0))

/-- Assumption 4 (`assu:g_gamma`, L582–589): convergence of mean Jacobian
`g_{n_k,\gamma} \to g_\gamma`, sample Jacobian `\hat{g}_{n_k,\gamma} - g_{n_k,\gamma} \to_p 0`,
and local equicontinuity `\hat{g}_{n_k,\gamma}(\check{\gamma}_{n_k}) - g_{n_k,\gamma} \to_p 0`
on `O_p(n_k^{-1/2})` neighborhoods of `\gamma_{n_k,0}`. -/
def HoldsJacConv (P : ℕ → Measure Ω)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ) : Prop :=
  Tendsto (fun m ↦ piGamma (P (subseq m)) gJac β₀ γ₀ (subseq m)) atTop (𝓝 gGammaLim) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
      ‖empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω -
        piGamma (P (subseq m)) gJac β₀ γ₀ (subseq m)‖}) atTop (𝓝 0)) ∧
    (∀ γCheck : ℕ → Ω → Fin d_γ → ℝ,
      (∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop,
        (P (subseq m)).real {ω | M ≤ ((subseq m : ℝ) ^ (1 / 2 : ℝ)) *
          ‖γCheck (subseq m) ω - γ₀ (subseq m)‖} ≤ η) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
        ‖empiricalMomentJac gJac β₀ (subseq m) (γCheck (subseq m) ω) ω -
          piGamma (P (subseq m)) gJac β₀ γ₀ (subseq m)‖}) atTop (𝓝 0))

/-- Assumption 5 (`assu:Lambda`, L631–640, with consistent `V_{n,s} \otimes \varepsilon_{n,t}`
centering as in L1855/L1892): convergence in probability of `\hat{\Lambda}_{z,n_k,0} \to_p 0` and
`\hat{\Lambda}_{V,n_k,0} \to_p \Lambda_{V,0}`. -/
def HoldsLambdaConv (P : ℕ → Measure Ω)
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
    ‖lambdaHatZ k a g β₀ γ₀ (subseq m) ω‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
      ‖lambdaHatV (P (subseq m)) k a g gJac β₀ γ₀ (subseq m) ω - ΛVLim‖}) atTop (𝓝 0)) ∧
    Tendsto (fun m ↦ Matrix.of fun (pq : Fin d × Fin d) (j : Fin d_γ) ↦
      ((subseq m : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
        ∫ ω, jacResidual (P (subseq m)) gJac β₀ γ₀ (subseq m) s ω pq.1 j *
          pseudoResidual g β₀ γ₀ (subseq m) t ω pq.2 ∂P (subseq m))
      atTop (𝓝 ΛVLim)

/-- Stacked normalized score/Jacobian sum `S_n = n^{-1/2} \sum_{t=1}^n (\varepsilon_{n,t}',
\mathrm{vec}(V_{n,t})')'` (L643–646). -/
def stackedScoreSum (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) :=
  WithLp.toLp 2 fun idx ↦
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n,
      match idx with
      | Sum.inl i => pseudoResidual g β₀ γ₀ n t ω i
      | Sum.inr ji => jacResidual (P n) gJac β₀ γ₀ n t ω ji.2 ji.1

theorem stackedScoreSum_def (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) :
    stackedScoreSum P g gJac β₀ γ₀ n ω =
      WithLp.toLp 2 fun idx ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n,
          match idx with
          | Sum.inl i => pseudoResidual g β₀ γ₀ n t ω i
          | Sum.inr ji => jacResidual (P n) gJac β₀ γ₀ n t ω ji.2 ji.1 :=
  rfl

@[simp]
theorem stackedScoreSum_apply_inl (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) (i : Fin d) :
    stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inl i) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n t ω i :=
  rfl

@[simp]
theorem stackedScoreSum_apply_inr (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ) (n : ℕ) (ω : Ω) (ji : Fin d_γ × Fin d) :
    stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inr ji) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ t ∈ Finset.Icc 1 n, jacResidual (P n) gJac β₀ γ₀ n t ω ji.2 ji.1 :=
  rfl

/-- Assumption 6 (`assu:CLT`, L652–661): uniform positive definiteness of `\Sigma_n = E[S_n S_n']`,
convergence `\Sigma_{n_k} \to \Sigma > 0`, and asymptotic normality `\Sigma_{n_k}^{-1/2} S_{n_k}
\to_d N(0, I)`. -/
def HoldsJointCLT [NeZero d] (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ) : Prop :=
  ∃ bSigma : ℝ, 0 < bSigma ∧
    (∀ n : ℕ, 1 ≤ n → ∃ hS : (SigmaSeq n).IsHermitian,
      bSigma ≤ hS.minEigenvalue ∧
      ∀ idx₁ idx₂, SigmaSeq n idx₁ idx₂ =
        ∫ ω, stackedScoreSum P g gJac β₀ γ₀ n ω idx₁ *
          stackedScoreSum P g gJac β₀ γ₀ n ω idx₂ ∂P n) ∧
    SigmaLim.PosDef ∧
    Tendsto (fun m ↦ SigmaSeq (subseq m)) atTop (𝓝 SigmaLim) ∧
    TendstoInDistribution
      (fun m ω ↦ (CFC.sqrt (SigmaSeq (subseq m)))⁻¹.toEuclideanLin
        (stackedScoreSum P g gJac β₀ γ₀ (subseq m) ω))
      atTop id (fun m ↦ P (subseq m)) (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))))

/-- Assumption 7 (`assu:Mom_W`, L996–1003): finite second moments and weak law of large numbers
for the second-moment matrix `\hat{W}_{n_k, \eta\eta} = n_k^{-1} \sum_{t=1}^{n_k} \eta_{n_k,t}
\eta_{n_k,t}'` converging in probability to a positive-definite matrix `W_{\eta\eta}`. -/
def HoldsLinearIVMoment {d_η : ℕ} (P : ℕ → Measure Ω)
    (η : ℕ → ℕ → Ω → Fin d_η → ℝ) (subseq : ℕ → ℕ)
    (WLim : Matrix (Fin d_η) (Fin d_η) ℝ) : Prop :=
  WLim.PosDef ∧
    (∀ n t : ℕ, 1 ≤ n → 1 ≤ t → Integrable (fun ω ↦ ‖WithLp.toLp 2 (η n t ω)‖ ^ 2) (P n)) ∧
    Tendsto (fun m ↦ Matrix.of fun i j : Fin d_η ↦
      ((subseq m : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (subseq m),
        ∫ ω, η (subseq m) t ω i * η (subseq m) t ω j ∂P (subseq m))
      atTop (𝓝 WLim) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (subseq m)).real {ω | ε ≤
      ‖(Matrix.of fun i j : Fin d_η ↦
          ((subseq m : ℝ))⁻¹ *
            ∑ t ∈ Finset.Icc 1 (subseq m), η (subseq m) t ω i * η (subseq m) t ω j) -
        WLim‖}) atTop (𝓝 0))

end Assumptions

end Papers.arxiv_2507_01167
