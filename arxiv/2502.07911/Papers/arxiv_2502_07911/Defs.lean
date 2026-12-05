module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Cut-Off and Mixing of Multivariate General Linear Processes

This module defines the shared mathematical objects and predicates for the formalization of
`arXiv:2502.07911v1` under standard Lean axioms, built directly on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`EuclideanSpace ℝ (Fin m)`, `ProbabilityTheory.probTvDist`,
`TauCeti.wassersteinEDist`, `ProbabilityTheory.gaussianReal`, `Matrix.IsHurwitzStable`, and
`NormedSpace.exp`).

## Main declarations

- **Random-vector total variation and Wasserstein distances**: `rvTvDist`, `wassersteinDist`,
  `rvWassersteinEDist`, `rvWassersteinDist`.
- **Abstract profile cut-off**: `HasProfileCutoff`.
- **Linear drift flow, oscillatory modes, and $\omega$-limit sets**: `linearDriftFlow`,
  `oscillatoryModeSum`, `realModeTrajectory`, `omegaLimitSet`.
- **Cut-off time scales and scale regularity**: `baseCutoffTime`, `cutoffTime`,
  `HasFixedShiftRatioOne`, `IsAsymptoticCutoffScale`, `HasLinearProcessLaw`.
- **Univariate fractional Ornstein–Uhlenbeck objects**: `fouMean`, `fouStationaryVar`,
  `fouAutocovariance`, `fouVariance`, `fouPathwiseConv`, `fouProcess`, `fouLimitLaw`,
  `fouTvDiscrepancy`, `fouWpDiscrepancy`, `fouTvCutoffCurve`, `fouWpCutoffCurve`.
- **Multivariate pathwise stochastic convolution**: `pathwiseStochasticConv`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Section 1 (`\label{e:cutoff}`, lines 90–101): `HasProfileCutoff`.
- Section 2 (`\label{modelo}`, lines
  170–348): `fouMean`, `fouStationaryVar`, `fouAutocovariance`, `fouVariance`, `fouPathwiseConv`,
  `fouProcess`, `fouLimitLaw`, `baseCutoffTime`, `fouTvDiscrepancy`, `fouWpDiscrepancy`,
  `fouTvCutoffCurve`, `fouWpCutoffCurve`.
- Section 3 (`\label{d:X}`, lines
  410–514): `linearDriftFlow`, `HasLinearProcessLaw`, `oscillatoryModeSum`,
  `realModeTrajectory`, `omegaLimitSet`, `cutoffTime`, `HasFixedShiftRatioOne`,
  `IsAsymptoticCutoffScale`.
- Subsection 4.1 (`\label{eq:scov}`, lines 642–650): `pathwiseStochasticConv`.
- Appendices B and C (`\label{ap:tv}`, lines 1123–1204): `rvTvDist`,
  `wassersteinDist`, `rvWassersteinEDist`, `rvWassersteinDist`.

## Formalization Notes

- In Lemma 2.1 (`foup_arxiv.tex` line 226), the variance of $X^{\varepsilon,H}_\infty$ is written
  $\mathcal{R}_{U^H}(0)$ rather than $\varepsilon^2 \mathcal{R}_{U^H}(0)$ (used in lines 306 and
  385); `fouLimitLaw` uses the variance $\varepsilon^2 \mathcal{R}_{U^H}(0)$.
- In Subsection 4.1 (`foup_arxiv.tex` line 649) and Proposition 4.5 (line 792), integration by
  parts for $\int_0^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$ is written with a $+$ sign before
  $\int_0^t \Lambda e^{-\Lambda(t-s)} D_s\,\mathrm{d}s$ instead of $-$; `pathwiseStochasticConv`
  uses the $-$ sign matching the linear differential equation.
- In Theorems 3.2 and 3.5 (`foup_arxiv.tex` lines 513, 582, 1035), fixed-shift ratio convergence
  (`HasFixedShiftRatioOne`) is strengthened to asymptotic equivalence under $o(t)$ perturbations
  (`IsAsymptoticCutoffScale`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Law-level Total Variation and Wasserstein Distances -/

section Distances

/-- Total variation distance $\mathrm{d}_{\mathrm{TV}}(X_1, X_2) \in [0, 1]$ between the laws of two
measurable maps $X_1 : \Omega_1 \to E$ and $X_2 : \Omega_2 \to E$ under `P₁` and `P₂`. -/
def rvTvDist {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → E) (P₂ : Measure Ω₂) (X₂ : Ω₂ → E) : ℝ :=
  probTvDist (P₁.map X₁) (P₂.map X₂)

theorem rvTvDist_def {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] (P₁ : Measure Ω₁) (X₁ : Ω₁ → E) (P₂ : Measure Ω₂) (X₂ : Ω₂ → E) :
    rvTvDist P₁ X₁ P₂ X₂ = probTvDist (P₁.map X₁) (P₂.map X₂) := by rfl

@[simp, grind =]
theorem rvTvDist_self {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) : rvTvDist P X P X = 0 :=
  probTvDist_self _

theorem rvTvDist_comm {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] (P₁ : Measure Ω₁) (X₁ : Ω₁ → E) (P₂ : Measure Ω₂) (X₂ : Ω₂ → E) :
    rvTvDist P₁ X₁ P₂ X₂ = rvTvDist P₂ X₂ P₁ X₁ :=
  probTvDist_comm _ _

theorem rvTvDist_nonneg {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] (P₁ : Measure Ω₁) (X₁ : Ω₁ → E) (P₂ : Measure Ω₂) (X₂ : Ω₂ → E) :
    0 ≤ rvTvDist P₁ X₁ P₂ X₂ :=
  probTvDist_nonneg _ _

theorem rvTvDist_le_one {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] {X₁ : Ω₁ → E}
    (hX₁ : AEMeasurable X₁ P₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] {X₂ : Ω₂ → E}
    (hX₂ : AEMeasurable X₂ P₂) :
    rvTvDist P₁ X₁ P₂ X₂ ≤ 1 := by
  have : IsProbabilityMeasure (P₁.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁).mpr inferInstance
  have : IsProbabilityMeasure (P₂.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂).mpr inferInstance
  exact probTvDist_le_one _ _

theorem rvTvDist_triangle {Ω₁ Ω₂ Ω₃ E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] [MeasurableSpace E]
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → E) (P₂ : Measure Ω₂) [IsFiniteMeasure P₂] (X₂ : Ω₂ → E)
    (P₃ : Measure Ω₃) (X₃ : Ω₃ → E) :
    rvTvDist P₁ X₁ P₃ X₃ ≤ rvTvDist P₁ X₁ P₂ X₂ + rvTvDist P₂ X₂ P₃ X₃ := by
  have : IsFiniteMeasure (P₂.map X₂) := Measure.isFiniteMeasure_map P₂ X₂
  exact probTvDist_triangle _ _ _

theorem rvTvDist_congr_law {Ω₁ Ω₂ Ω₁' Ω₂' E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] [MeasurableSpace E]
    {P₁ : Measure Ω₁} {X₁ : Ω₁ → E} {P₂ : Measure Ω₂} {X₂ : Ω₂ → E}
    {P₁' : Measure Ω₁'} {X₁' : Ω₁' → E} {P₂' : Measure Ω₂'} {X₂' : Ω₂' → E}
    (h₁ : P₁.map X₁ = P₁'.map X₁') (h₂ : P₂.map X₂ = P₂'.map X₂') :
    rvTvDist P₁ X₁ P₂ X₂ = rvTvDist P₁' X₁' P₂' X₂' := by
  simp [rvTvDist, h₁, h₂]

/-- Real-valued Wasserstein distance of order $p$ between two measures on `X`, obtained as
`(TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal` (always paired with finite-$p$-moment
hypotheses so `wassersteinEDist ≠ ∞`). -/
def wassersteinDist {X : Type*} [MeasurableSpace X] [EDist X] (p : ℝ) (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal

theorem wassersteinDist_def {X : Type*} [MeasurableSpace X] [EDist X] (p : ℝ)
    (μ ν : Measure X) :
    wassersteinDist p μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal := by rfl

@[simp, grind =]
theorem wassersteinDist_self {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] [MeasurableEq X] (p : ℝ) (μ : Measure X) :
    wassersteinDist p μ μ = 0 := by
  simp [wassersteinDist]

theorem wassersteinDist_nonneg {X : Type*} [MeasurableSpace X] [EDist X] (p : ℝ)
    (μ ν : Measure X) : 0 ≤ wassersteinDist p μ ν :=
  ENNReal.toReal_nonneg

/-- Extended-real Wasserstein distance $\mathcal{W}_p(X_1, X_2) \in [0, \infty]$ between the laws
of two random variables $X_1 : \Omega_1 \to X$ and $X_2 : \Omega_2 \to X$. -/
def rvWassersteinEDist {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X₁) (P₂.map X₂)

theorem rvWassersteinEDist_def {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    rvWassersteinEDist p P₁ X₁ P₂ X₂ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X₁) (P₂.map X₂) := by rfl

/-- Real-valued Wasserstein distance $\mathcal{W}_p(X_1, X_2)$ between the laws of $X_1$ and
$X_2$ (used under finite $p$-th moment assumptions ensuring `rvWassersteinEDist ≠ ∞`). -/
def rvWassersteinDist {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) : ℝ :=
  wassersteinDist p (P₁.map X₁) (P₂.map X₂)

theorem rvWassersteinDist_def {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    rvWassersteinDist p P₁ X₁ P₂ X₂ = wassersteinDist p (P₁.map X₁) (P₂.map X₂) := by rfl

@[simp, grind =]
theorem rvWassersteinDist_eq_toReal {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    (rvWassersteinEDist p P₁ X₁ P₂ X₂).toReal = rvWassersteinDist p P₁ X₁ P₂ X₂ := by rfl

@[simp, grind =]
theorem rvWassersteinEDist_self {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableEq X]
    (p : ℝ) (P : Measure Ω) (X₁ : Ω → X) :
    rvWassersteinEDist p P X₁ P X₁ = 0 := by
  simp [rvWassersteinEDist]

@[simp, grind =]
theorem rvWassersteinDist_self {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] [MeasurableEq X]
    (p : ℝ) (P : Measure Ω) (X₁ : Ω → X) :
    rvWassersteinDist p P X₁ P X₁ = 0 := by
  simp [rvWassersteinDist]

theorem rvWassersteinDist_nonneg {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] [EDist X]
    (p : ℝ) (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    0 ≤ rvWassersteinDist p P₁ X₁ P₂ X₂ :=
  ENNReal.toReal_nonneg

theorem rvWassersteinEDist_congr_law {Ω₁ Ω₂ Ω₁' Ω₂' X : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] [MeasurableSpace X] [EDist X]
    {p : ℝ} {P₁ : Measure Ω₁} {X₁ : Ω₁ → X} {P₂ : Measure Ω₂} {X₂ : Ω₂ → X}
    {P₁' : Measure Ω₁'} {X₁' : Ω₁' → X} {P₂' : Measure Ω₂'} {X₂' : Ω₂' → X}
    (h₁ : P₁.map X₁ = P₁'.map X₁') (h₂ : P₂.map X₂ = P₂'.map X₂') :
    rvWassersteinEDist p P₁ X₁ P₂ X₂ = rvWassersteinEDist p P₁' X₁' P₂' X₂' := by
  simp [rvWassersteinEDist, h₁, h₂]

theorem rvWassersteinDist_congr_law {Ω₁ Ω₂ Ω₁' Ω₂' X : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] [MeasurableSpace X] [EDist X]
    {p : ℝ} {P₁ : Measure Ω₁} {X₁ : Ω₁ → X} {P₂ : Measure Ω₂} {X₂ : Ω₂ → X}
    {P₁' : Measure Ω₁'} {X₁' : Ω₁' → X} {P₂' : Measure Ω₂'} {X₂' : Ω₂' → X}
    (h₁ : P₁.map X₁ = P₁'.map X₁') (h₂ : P₂.map X₂ = P₂'.map X₂') :
    rvWassersteinDist p P₁ X₁ P₂ X₂ = rvWassersteinDist p P₁' X₁' P₂' X₂' := by
  simp [rvWassersteinDist, h₁, h₂]

end Distances

/-! ### 2. Abstract Profile Cut-Off Phenomenon (Section 1) -/

section AbstractCutoff

/-- Abstract profile cut-off phenomenon along $\varepsilon \to 0^+$ (`foup_arxiv.tex`, equations
(1.1)–(1.2)): for discrepancy family `D ε t`, cut-off time scale `tCut ε → +∞`, positive window
`w ε = o(tCut ε)`, continuous positive curve `P : ℝ → ℝ`, and asymptotic diameter `diam ∈ ℝ≥0∞`,
`D ε (tCut ε + r * w ε) → P r` for all `r : ℝ`, `P ρ → 0` as `ρ → +∞`, `(P r : ℝ≥0∞) ≤ diam`,
and `(P ρ : ℝ≥0∞) → diam` as `ρ → -∞`. -/
def HasProfileCutoff (D : ℝ → ℝ → ℝ) (tCut w P : ℝ → ℝ) (diam : ℝ≥0∞) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w ε) ∧
  Tendsto tCut (𝓝[>] (0 : ℝ)) atTop ∧
  Tendsto (fun ε ↦ w ε / tCut ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
  Continuous P ∧
  (∀ r : ℝ, 0 < P r) ∧
  (∀ r : ℝ, ENNReal.ofReal (P r) ≤ diam) ∧
  (∀ r : ℝ, Tendsto (fun ε ↦ D ε (tCut ε + r * w ε)) (𝓝[>] (0 : ℝ)) (𝓝 (P r))) ∧
  Tendsto P atTop (𝓝 0) ∧
  Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (P ρ)) atBot (𝓝 diam) ∧
  0 < diam

theorem hasProfileCutoff_def (D : ℝ → ℝ → ℝ) (tCut w P : ℝ → ℝ) (diam : ℝ≥0∞) :
    HasProfileCutoff D tCut w P diam =
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w ε) ∧
       Tendsto tCut (𝓝[>] (0 : ℝ)) atTop ∧
       Tendsto (fun ε ↦ w ε / tCut ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
       Continuous P ∧
       (∀ r : ℝ, 0 < P r) ∧
       (∀ r : ℝ, ENNReal.ofReal (P r) ≤ diam) ∧
       (∀ r : ℝ, Tendsto (fun ε ↦ D ε (tCut ε + r * w ε)) (𝓝[>] (0 : ℝ)) (𝓝 (P r))) ∧
       Tendsto P atTop (𝓝 0) ∧
       Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (P ρ)) atBot (𝓝 diam) ∧
       0 < diam) := by rfl

@[simp]
theorem hasProfileCutoff_iff {D : ℝ → ℝ → ℝ} {tCut w P : ℝ → ℝ} {diam : ℝ≥0∞} :
    HasProfileCutoff D tCut w P diam ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w ε) ∧
      Tendsto tCut (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (fun ε ↦ w ε / tCut ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Continuous P ∧
      (∀ r : ℝ, 0 < P r) ∧
      (∀ r : ℝ, ENNReal.ofReal (P r) ≤ diam) ∧
      (∀ r : ℝ, Tendsto (fun ε ↦ D ε (tCut ε + r * w ε)) (𝓝[>] (0 : ℝ)) (𝓝 (P r))) ∧
      Tendsto P atTop (𝓝 0) ∧
      Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (P ρ)) atBot (𝓝 diam) ∧
      0 < diam := by rfl

end AbstractCutoff

/-! ### 3. Multivariate Linear Flow, Oscillatory Modes, Cut-Off Scales (Section 3) -/

section MultivariateLinear

/-- Deterministic linear drift flow $e^{-\Lambda t} x$ on `EuclideanSpace ℝ (Fin m)`. -/
def linearDriftFlow {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ) x

theorem linearDriftFlow_def {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ t x =
      NormedSpace.exp (-t • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ) x := by rfl

@[simp, grind =]
theorem linearDriftFlow_zero_time {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ 0 x = x := by
  simp [linearDriftFlow]

@[simp, grind =]
theorem linearDriftFlow_zero_vec {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    linearDriftFlow Λ t 0 = 0 := by
  simp [linearDriftFlow]

theorem linearDriftFlow_add_vec {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ t (x + y) = linearDriftFlow Λ t x + linearDriftFlow Λ t y := by
  simp [linearDriftFlow]

theorem linearDriftFlow_smul_vec {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow Λ t (c • x) = c • linearDriftFlow Λ t x := by
  simp [linearDriftFlow]

theorem ofLp_linearDriftFlow {m : ℕ} (Λ : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    WithLp.ofLp (linearDriftFlow Λ t x) = NormedSpace.exp (-t • Λ) *ᵥ WithLp.ofLp x := by
  let φ := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hcont : Continuous φ.symm := Matrix.continuous_toEuclideanCLM_symm (ι := Fin m) (𝕜 := ℝ)
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (-t • φ Λ) ^ k)
      (NormedSpace.exp (-t • φ Λ)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (-t • φ Λ)).hasSum
  have hexp_symm : NormedSpace.exp (-t • Λ) = φ.symm (NormedSpace.exp (-t • φ Λ)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hmap := hsum.map φ.symm hcont
    refine (hmap.congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [Function.comp_def]
    symm
    rw [map_smul, map_pow, ← map_smul φ (-t) Λ, StarAlgEquiv.symm_apply_apply]
  have hexp : NormedSpace.exp (-t • φ Λ) = φ (NormedSpace.exp (-t • Λ)) := by
    rw [hexp_symm, StarAlgEquiv.apply_symm_apply]
  rw [linearDriftFlow, hexp, Matrix.ofLp_toEuclideanCLM]

/-- Equality in law $X^\varepsilon_t(x) \stackrel{\mathrm{Law}}{=} e^{-\Lambda t} x
+ \varepsilon S_t$ for all $t \ge 0$ (`foup_arxiv.tex`, equation `\label{d:X}`). -/
def HasLinearProcessLaw {m : ℕ} {ΩX ΩS : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS]
    (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (PX : Measure ΩX) (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PS : Measure ΩS) (S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ε > 0, ∀ t ≥ 0,
    PX.map (X ε t) = PS.map (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω)

theorem hasLinearProcessLaw_def {m : ℕ} {ΩX ΩS : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS]
    (Λ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (PX : Measure ΩX) (X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m))
    (PS : Measure ΩS) (S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)) :
    HasLinearProcessLaw Λ x PX X PS S =
      (∀ ε > 0, ∀ t ≥ 0,
        PX.map (X ε t) = PS.map (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω)) := by rfl

@[simp]
theorem hasLinearProcessLaw_iff {m : ℕ} {ΩX ΩS : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩS]
    {Λ : Matrix (Fin m) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)}
    {PX : Measure ΩX} {X : ℝ → ℝ → ΩX → EuclideanSpace ℝ (Fin m)}
    {PS : Measure ΩS} {S : ℝ → ΩS → EuclideanSpace ℝ (Fin m)} :
    HasLinearProcessLaw Λ x PX X PS S ↔
      ∀ ε > 0, ∀ t ≥ 0,
        PX.map (X ε t) = PS.map (fun ω ↦ linearDriftFlow Λ t x + ε • S t ω) := by rfl

/-- Complex oscillatory mode sum $v(t; x) = \sum_{j=1}^{m_*} e^{\mathrm{i} \theta_j t} v_j$ in
$\mathbb{C}^m$ (`foup_arxiv.tex`, equation `\label{ec:vdef}`). -/
def oscillatoryModeSum {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) : Fin m → ℂ :=
  ∑ j : Fin mStar, Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ)) • v j

theorem oscillatoryModeSum_def {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) :
    oscillatoryModeSum θ v t =
      ∑ j : Fin mStar, Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ)) • v j := by rfl

@[simp, grind =]
theorem oscillatoryModeSum_apply {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) (i : Fin m) :
    oscillatoryModeSum θ v t i =
      ∑ j : Fin mStar, Complex.exp (Complex.I * (θ j : ℂ) * (t : ℂ)) * v j i := by
  simp [oscillatoryModeSum]

/-- Real Euclidean projection of `oscillatoryModeSum θ v t` in `EuclideanSpace ℝ (Fin m)` (when
conjugate modes pair so that all imaginary parts vanish, this equals `oscillatoryModeSum` viewed
in $\mathbb{C}^m$). -/
def realModeTrajectory {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (oscillatoryModeSum θ v t i).re

theorem realModeTrajectory_def {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) :
    realModeTrajectory θ v t = WithLp.toLp 2 fun i ↦ (oscillatoryModeSum θ v t i).re := by rfl

@[simp, grind =]
theorem realModeTrajectory_apply {m mStar : ℕ} (θ : Fin mStar → ℝ) (v : Fin mStar → Fin m → ℂ)
    (t : ℝ) (i : Fin m) :
    realModeTrajectory θ v t i = (oscillatoryModeSum θ v t i).re := by rfl

/-- Continuous-time $\omega$-limit set of a trajectory `u : ℝ → E` as $t \to +\infty$, i.e. the
set of cluster points of `u` along `Filter.atTop` (`foup_arxiv.tex`). -/
def omegaLimitSet {E : Type*} [TopologicalSpace E] (u : ℝ → E) : Set E :=
  {w : E | MapClusterPt w atTop u}

theorem omegaLimitSet_def {E : Type*} [TopologicalSpace E] (u : ℝ → E) :
    omegaLimitSet u = {w : E | MapClusterPt w atTop u} := by rfl

@[simp, grind =]
theorem mem_omegaLimitSet_iff {E : Type*} [TopologicalSpace E] {u : ℝ → E} {w : E} :
    w ∈ omegaLimitSet u ↔ MapClusterPt w atTop u := by rfl

/-- Leading small-noise time scale $t^*_\varepsilon = \frac{1}{\lambda} \ln(1 / \varepsilon)$
(`foup_arxiv.tex`, equations `\label{e:cutofftimescale}` and `\label{e:cutti}`). -/
def baseCutoffTime (lam ε : ℝ) : ℝ :=
  lam⁻¹ * Real.log ε⁻¹

theorem baseCutoffTime_def (lam ε : ℝ) :
    baseCutoffTime lam ε = lam⁻¹ * Real.log ε⁻¹ := by rfl

/-- Multivariate cut-off time scale
$t^{\mathsf{cut}}_\varepsilon = t^*_\varepsilon
+ \frac{\ell - 1}{\lambda} \ln(\lambda t^*_\varepsilon)
- \frac{1}{\lambda} \ln(\sigma_{t^*_\varepsilon})$
(`foup_arxiv.tex`, equation `\label{e:cutti}`). -/
def cutoffTime (lam : ℝ) (ℓ : ℕ) (σ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  baseCutoffTime lam ε +
    (((ℓ : ℝ) - 1) / lam) * Real.log (lam * baseCutoffTime lam ε) -
    lam⁻¹ * Real.log (σ (baseCutoffTime lam ε))

theorem cutoffTime_def (lam : ℝ) (ℓ : ℕ) (σ : ℝ → ℝ) (ε : ℝ) :
    cutoffTime lam ℓ σ ε =
      baseCutoffTime lam ε +
        (((ℓ : ℝ) - 1) / lam) * Real.log (lam * baseCutoffTime lam ε) -
        lam⁻¹ * Real.log (σ (baseCutoffTime lam ε)) := by rfl

@[simp, grind =]
theorem cutoffTime_one_const_one (lam ε : ℝ) :
    cutoffTime lam 1 (fun _ ↦ 1) ε = baseCutoffTime lam ε := by
  simp [cutoffTime]

/-- Fixed-shift asymptotic ratio condition $\lim_{t \to \infty} \frac{\sigma_t}{\sigma_{t+r}} = 1$
for every $r > 0$ (`foup_arxiv.tex`, lines 513, 538–546, 582). -/
def HasFixedShiftRatioOne (σ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < σ t) ∧
  ∀ r > 0, Tendsto (fun t ↦ σ t / σ (t + r)) atTop (𝓝 1)

theorem hasFixedShiftRatioOne_def (σ : ℝ → ℝ) :
    HasFixedShiftRatioOne σ =
      ((∀ t > 0, 0 < σ t) ∧
       ∀ r > 0, Tendsto (fun t ↦ σ t / σ (t + r)) atTop (𝓝 1)) := by rfl

@[simp]
theorem hasFixedShiftRatioOne_iff {σ : ℝ → ℝ} :
    HasFixedShiftRatioOne σ ↔
      (∀ t > 0, 0 < σ t) ∧
      ∀ r > 0, Tendsto (fun t ↦ σ t / σ (t + r)) atTop (𝓝 1) := by rfl

/-- Asymptotic cut-off scale regularity: $\sigma : (0, \infty) \to (0, \infty)$ satisfies
$\lim_{t \to \infty, s/t \to 1} \frac{\sigma_t}{\sigma_s} = 1$. This holds for every measurable
regularly varying scale (`IsRegularlyVarying σ ρ`, including $\sigma_t = c > 0$,
$\sigma_t = \sqrt{t}$, and $\sigma_t = t^{1/\alpha}$) and ensures equation (A.11). -/
def IsAsymptoticCutoffScale (σ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < σ t) ∧
  ∀ η > 0, ∃ δ > 0, ∃ T > 0, ∀ t ≥ T, ∀ s : ℝ, |s / t - 1| < δ → |σ t / σ s - 1| < η

theorem isAsymptoticCutoffScale_def (σ : ℝ → ℝ) :
    IsAsymptoticCutoffScale σ =
      ((∀ t > 0, 0 < σ t) ∧
       ∀ η > 0, ∃ δ > 0, ∃ T > 0, ∀ t ≥ T, ∀ s : ℝ, |s / t - 1| < δ → |σ t / σ s - 1| < η) := by
  rfl

@[simp]
theorem isAsymptoticCutoffScale_iff {σ : ℝ → ℝ} :
    IsAsymptoticCutoffScale σ ↔
      (∀ t > 0, 0 < σ t) ∧
      ∀ η > 0, ∃ δ > 0, ∃ T > 0, ∀ t ≥ T, ∀ s : ℝ, |s / t - 1| < δ → |σ t / σ s - 1| < η := by
  rfl

/-- Multivariate pathwise stochastic convolution defined via integration by parts for continuous
drivers (`foup_arxiv.tex`, Subsection 4.1, with repaired $-$ sign on the drift integral):
$S_t(\omega) = D_t(\omega) - e^{-\Lambda t} D_0(\omega)
  - \int_0^t \Lambda e^{-\Lambda(t-s)} D_s(\omega)\,\mathrm{d}s$. -/
def pathwiseStochasticConv {m : ℕ} {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  D t ω - linearDriftFlow Λ t (D 0 ω) -
    ∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
      (linearDriftFlow Λ (t - s) (D s ω))

theorem pathwiseStochasticConv_def {m : ℕ} {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (t : ℝ) (ω : Ω) :
    pathwiseStochasticConv Λ D t ω =
      D t ω - linearDriftFlow Λ t (D 0 ω) -
        ∫ s in (0 : ℝ)..t, Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) Λ
          (linearDriftFlow Λ (t - s) (D s ω)) := by rfl

@[simp, grind =]
theorem pathwiseStochasticConv_zero {m : ℕ} {Ω : Type*} (Λ : Matrix (Fin m) (Fin m) ℝ)
    (D : ℝ → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    pathwiseStochasticConv Λ D 0 ω = 0 := by
  simp [pathwiseStochasticConv]

end MultivariateLinear

/-! ### 4. Univariate Fractional Ornstein–Uhlenbeck Process (Section 2) -/

section UnivariateFractionalOU

/-- Mean $m_t(x) = e^{-\lambda t} x$ of the univariate fractional Ornstein–Uhlenbeck process
(`foup_arxiv.tex`, Lemma 2.1). -/
def fouMean (lam t x : ℝ) : ℝ :=
  Real.exp (-lam * t) * x

theorem fouMean_def (lam t x : ℝ) : fouMean lam t x = Real.exp (-lam * t) * x := by rfl

@[simp, grind =]
theorem fouMean_zero_time (lam x : ℝ) : fouMean lam 0 x = x := by
  simp [fouMean]

@[simp, grind =]
theorem fouMean_zero_state (lam t : ℝ) : fouMean lam t 0 = 0 := by
  simp [fouMean]

/-- Stationary variance $\mathcal{R}_{U^H}(0) = \frac{\lambda^{-2H} \Gamma(2H + 1)}{2}$ of the
univariate fractional Ornstein–Uhlenbeck process (`foup_arxiv.tex`, equation
`\label{e:Gammavariance}`). -/
def fouStationaryVar (lam H : ℝ) : ℝ :=
  lam ^ (-2 * H) * Real.Gamma (2 * H + 1) / 2

theorem fouStationaryVar_def (lam H : ℝ) :
    fouStationaryVar lam H = lam ^ (-2 * H) * Real.Gamma (2 * H + 1) / 2 := by rfl

/-- Stationary autocovariance function
$\mathcal{R}_{U^H}(t) = \frac{\lambda}{4} \int_0^\infty e^{-\lambda w}
\left(|t + w|^{2H} + |t - w|^{2H} - 2 |t|^{2H}\right)\,\mathrm{d}w$
of the stationary fractional Ornstein–Uhlenbeck process $U^H$ (`foup_arxiv.tex`, line 195 and
Lemma 2.1). -/
def fouAutocovariance (lam H t : ℝ) : ℝ :=
  (lam / 4) * ∫ w in Ioi (0 : ℝ),
    Real.exp (-lam * w) * (|t + w| ^ (2 * H) + |t - w| ^ (2 * H) - 2 * |t| ^ (2 * H))

theorem fouAutocovariance_def (lam H t : ℝ) :
    fouAutocovariance lam H t =
      (lam / 4) * ∫ w in Ioi (0 : ℝ),
        Real.exp (-lam * w) * (|t + w| ^ (2 * H) + |t - w| ^ (2 * H) - 2 * |t| ^ (2 * H)) := by
  rfl

/-- Finite-time variance
$\sigma^2(t; \varepsilon, H) = \varepsilon^2 \left(\mathcal{R}_{U^H}(0)
+ e^{-2\lambda t} \mathcal{R}_{U^H}(0) - 2 e^{-\lambda t} \mathcal{R}_{U^H}(t)\right)$
of $X^{\varepsilon, H}_t(x)$ (`foup_arxiv.tex`, line 218). -/
def fouVariance (lam ε H t : ℝ) : ℝ :=
  ε ^ 2 * (fouStationaryVar lam H + Real.exp (-2 * lam * t) * fouStationaryVar lam H -
    2 * Real.exp (-lam * t) * fouAutocovariance lam H t)

theorem fouVariance_def (lam ε H t : ℝ) :
    fouVariance lam ε H t =
      ε ^ 2 * (fouStationaryVar lam H + Real.exp (-2 * lam * t) * fouStationaryVar lam H -
        2 * Real.exp (-lam * t) * fouAutocovariance lam H t) := by rfl

/-- Pathwise stochastic convolution $e^{-\lambda t} \int_0^t e^{\lambda s}\,\mathrm{d}B^H_s
= B^H_t - \lambda \int_0^t e^{-\lambda(t-s)} B^H_s\,\mathrm{d}s$ for a fractional Brownian motion
$B^H$ on $\mathbb{R}_{\ge 0}$ starting at $0$. -/
def fouPathwiseConv {Ω : Type*} (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  B (Real.toNNReal t) ω -
    lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B (Real.toNNReal s) ω

theorem fouPathwiseConv_def {Ω : Type*} (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    fouPathwiseConv lam B t ω =
      B (Real.toNNReal t) ω -
        lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B (Real.toNNReal s) ω := by rfl

@[simp, grind =]
theorem fouPathwiseConv_zero {Ω : Type*} (lam : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fouPathwiseConv lam B 0 ω = B 0 ω := by
  simp [fouPathwiseConv]

/-- Pathwise solution $X^{\varepsilon,H}_t(x) = e^{-\lambda t} x + \varepsilon e^{-\lambda t}
\int_0^t e^{\lambda s}\,\mathrm{d}B^H_s$ of the scalar fractional Ornstein–Uhlenbeck equation
(`foup_arxiv.tex`, equation `\label{modelo}`). -/
def fouProcess {Ω : Type*} (lam ε : ℝ) (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) (ω : Ω) : ℝ :=
  fouMean lam t x + ε * fouPathwiseConv lam B t ω

theorem fouProcess_def {Ω : Type*} (lam ε : ℝ) (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) (ω : Ω) :
    fouProcess lam ε B x t ω = fouMean lam t x + ε * fouPathwiseConv lam B t ω := by rfl

/-- Limiting normal distribution $\mathcal{N}(0, \varepsilon^2 \mathcal{R}_{U^H}(0))$ of
$X^{\varepsilon,H}_t(x)$ as $t \to \infty$ (`foup_arxiv.tex`, lines 306 and 385). -/
def fouLimitLaw (lam ε H : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (ε ^ 2 * fouStationaryVar lam H))

theorem fouLimitLaw_def (lam ε H : ℝ) :
    fouLimitLaw lam ε H = gaussianReal 0 (Real.toNNReal (ε ^ 2 * fouStationaryVar lam H)) := by rfl

/-- Total variation discrepancy $\mathrm{d}^{\varepsilon,H}_{\mathrm{TV}}(t; x)
= \mathrm{d}_{\mathrm{TV}}(\mathrm{Law}(X^{\varepsilon,H}_t(x)), \mathcal{N}(0, \varepsilon^2
\mathcal{R}_{U^H}(0)))$ (`foup_arxiv.tex`, line 238). -/
def fouTvDiscrepancy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam ε H : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) : ℝ :=
  probTvDist (P.map (fouProcess lam ε B x t)) (fouLimitLaw lam ε H)

theorem fouTvDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (lam ε H : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) :
    fouTvDiscrepancy P lam ε H B x t =
      probTvDist (P.map (fouProcess lam ε B x t)) (fouLimitLaw lam ε H) := by rfl

/-- Renormalized Wasserstein-$p$ discrepancy $\mathrm{d}^{\varepsilon,H}_{\mathcal{W}_p}(t; x)
= \frac{1}{\varepsilon} \mathcal{W}_p(\mathrm{Law}(X^{\varepsilon,H}_t(x)),
\mathcal{N}(0, \varepsilon^2 \mathcal{R}_{U^H}(0)))$ (`foup_arxiv.tex`, line 320). -/
def fouWpDiscrepancy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p lam ε H : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) : ℝ :=
  ε⁻¹ * wassersteinDist p (P.map (fouProcess lam ε B x t)) (fouLimitLaw lam ε H)

theorem fouWpDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p lam ε H : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (x t : ℝ) :
    fouWpDiscrepancy P p lam ε H B x t =
      ε⁻¹ * wassersteinDist p (P.map (fouProcess lam ε B x t)) (fouLimitLaw lam ε H) := by rfl

/-- Total variation cut-off curve $\mathcal{P}^H_{\mathrm{TV}}(r)
= \mathrm{d}_{\mathrm{TV}}(\mathcal{N}(e^{-\lambda r w} x, \mathcal{R}_{U^H}(0)),
\mathcal{N}(0, \mathcal{R}_{U^H}(0)))$ (`foup_arxiv.tex`, lines 261–265). -/
def fouTvCutoffCurve (lam H w x r : ℝ) : ℝ :=
  probTvDist
    (gaussianReal (Real.exp (-lam * r * w) * x) (Real.toNNReal (fouStationaryVar lam H)))
    (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H)))

theorem fouTvCutoffCurve_def (lam H w x r : ℝ) :
    fouTvCutoffCurve lam H w x r =
      probTvDist
        (gaussianReal (Real.exp (-lam * r * w) * x) (Real.toNNReal (fouStationaryVar lam H)))
        (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H))) := by rfl

/-- Wasserstein-$p$ cut-off curve $\mathcal{P}^H_{\mathcal{W}_p}(r)
= \mathcal{W}_p(\mathcal{N}(e^{-\lambda r w} x, \mathcal{R}_{U^H}(0)),
\mathcal{N}(0, \mathcal{R}_{U^H}(0)))$ (`foup_arxiv.tex`, lines 343–347). -/
def fouWpCutoffCurve (p lam H w x r : ℝ) : ℝ :=
  wassersteinDist p
    (gaussianReal (Real.exp (-lam * r * w) * x) (Real.toNNReal (fouStationaryVar lam H)))
    (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H)))

theorem fouWpCutoffCurve_def (p lam H w x r : ℝ) :
    fouWpCutoffCurve p lam H w x r =
      wassersteinDist p
        (gaussianReal (Real.exp (-lam * r * w) * x) (Real.toNNReal (fouStationaryVar lam H)))
        (gaussianReal 0 (Real.toNNReal (fouStationaryVar lam H))) := by rfl

end UnivariateFractionalOU

end Papers.arxiv_2502_07911

end
