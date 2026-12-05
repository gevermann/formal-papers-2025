module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Rishindra Melanathuru,
   "Decoherence from universal tomographic measurements", arXiv:2511.07369 (v1),
   https://arxiv.org/abs/2511.07369v1, DOI: https://doi.org/10.1103/19m2-bq8x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.Matrix.GellMann
public import PaperLib.MeasureTheory.Geometric.FubiniStudyMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Universal Tomographic Decoherence (`arXiv:2511.07369v1`)

This module defines the quantum-mechanical objects analyzed by Dorje C. Brody and Rishindra
Melanathuru in *Decoherence from universal tomographic measurements* (`arXiv:2511.07369v1`,
*Phys. Rev. Research* **8**, L012042 (2026)) on an $(n + 1)$-dimensional Hilbert space
$\mathbb{C}^{n+1}$ ($N = n + 1$) with projective state space
`TauCeti.ComplexProjectiveSpace n`:

* `maximallyMixedState`: the maximally mixed density matrix $\frac{1}{N}\mathds{1}$.
* `husimiQ`: the pure-state expectation / Husimi density
  $Q(\psi) = \langle\psi|\hat{\rho}|\psi\rangle$.
* `tomographicEffect` and `tomographicOutcomeProb`: the universal tomographic POVM effect operator
  $\int_A |\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi$ and outcome probability
  $\mathbb{P}(\psi \in A) = \int_A Q(\psi)\,\mathrm{d}\mu_\psi$.
* `tomographicUpdate` and `tomographicIter`: the nonselective single-shot update $\hat{\rho}^{(1)}$
  (`eq:1x`) and $k$-fold iterated tomographic state $\hat{\rho}^{(k)}$ (`eq:5`).
* `blochCoord`: the generalized $\mathfrak{su}(N)$ Bloch vector coefficients
  $r_a = \mathrm{tr}(\hat{\rho}\hat{\lambda}_a)$ (`eq:2`).
* `swKernel`, `swQuasiprobability`, `swDiscreteIter`, and `discreteClassicalityThreshold`: the
  $\sigma$-parametrized Stratonovich–Weyl kernel $\hat{w}^{(\sigma)}(\psi)$ (`eq:6`),
  quasiprobability distribution $W_0^{(\sigma)}(\psi)$ (`eq:7`), discrete iterate
  $W_k^{(\sigma)}(\psi)$, and discrete positivity threshold $k^*(\sigma)$ (`eq:nstar`).
* `lindbladGenerator`, `lindbladEvolution`, `interpolationTime`, and `swTimeEvolution`: the
  isotropic $\mathfrak{su}(N)$ Lindblad generator $\mathcal{L}$ (`eq:17`), time-evolved state
  $\hat{\rho}(t)$ (`eq:23`), discrete interpolation times $t_k$, and time-dependent
  quasiprobability distribution $W_t^{(\sigma)}(\psi)$ (`eq:27`).
* `swMinValue`, `decoherenceTimescale`, and `effectiveOrder`: the sharp universal minimum
  $W_{\min}^{(\sigma)}$ (`eq:32`), physical time-to-classicality $t^*(\sigma)$ (`eq:tstar`), and
  linearly shifted effective order parameter $\sigma_{\mathrm{eff}}(t)$ (`eq:33`).

## Source correspondence

Corresponds to `Tomography_5_Nov.tex` (`arXiv:2511.07369v1`):
* Lines 130–156: `husimiQ`, `tomographicEffect`, `tomographicOutcomeProb`,
  `tomographicUpdate`.
* Lines 161–215: `blochCoord`, `tomographicIter`,
  `maximallyMixedState`.
* Lines 229–315: `swKernel`,
  `swQuasiprobability`, `swDiscreteIter`, `discreteClassicalityThreshold`.
* Lines 321–396: `lindbladGenerator`,
  `lindbladEvolution`, `interpolationTime`, `swTimeEvolution`.
* Lines 398–490: `decoherenceTimescale`,
  `swMinValue`, `effectiveOrder`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_07369

open MeasureTheory TauCeti
open scoped ENNReal Matrix Matrix.Norms.L2Operator MeasureTheory TauCeti.ComplexProjectiveSpace

/-! ### 1. State Space, Husimi Density, and Universal Tomographic POVM -/

/-- The maximally mixed quantum state $\frac{1}{N}\mathds{1}$ on $\mathbb{C}^{n+1}$
($N = n + 1$). -/
def maximallyMixedState (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- Definitional equality for `maximallyMixedState`. -/
theorem maximallyMixedState_def (n : ℕ) :
    maximallyMixedState n =
      ((n + 1 : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  rfl

/-- The pure-state expectation / Husimi density $Q(\psi) = \langle\psi|\hat{\rho}|\psi\rangle =
\mathrm{Re}\,\mathrm{tr}(\hat{\rho}\,|\psi\rangle\langle\psi|)$ on projective Hilbert space
`ComplexProjectiveSpace n`. -/
def husimiQ {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ψ : ComplexProjectiveSpace n) : ℝ :=
  RCLike.re (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace

/-- Definitional function equality for `husimiQ`. -/
theorem husimiQ_def {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    husimiQ ρ = fun ψ ↦ RCLike.re (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace := by
  rfl

@[simp]
theorem husimiQ_apply {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ψ : ComplexProjectiveSpace n) :
    husimiQ ρ ψ = RCLike.re (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace := by
  rfl

/-- The universal tomographic POVM effect operator
$\hat{E}(A) = \int_A |\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi$ associated with a subset
`A : Set (ComplexProjectiveSpace n)` under the scaled Fubini–Study measure. -/
def tomographicEffect {n : ℕ} (A : Set (ComplexProjectiveSpace n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∫ ψ in A, ComplexProjectiveSpace.pureStateMatrix ψ ∂fubiniStudyMeasure n

/-- Definitional equality for `tomographicEffect`. -/
theorem tomographicEffect_def {n : ℕ} (A : Set (ComplexProjectiveSpace n)) :
    tomographicEffect A =
      ∫ ψ in A, ComplexProjectiveSpace.pureStateMatrix ψ ∂fubiniStudyMeasure n := by
  rfl

/-- The tomographic detection probability
$\mathbb{P}(\psi \in A) = \int_A Q(\psi)\,\mathrm{d}\mu_\psi$ of finding the state in region `A`
under a universal tomographic measurement. -/
def tomographicOutcomeProb {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Set (ComplexProjectiveSpace n)) : ℝ :=
  ∫ ψ in A, husimiQ ρ ψ ∂fubiniStudyMeasure n

/-- Definitional equality for `tomographicOutcomeProb`. -/
theorem tomographicOutcomeProb_def {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A : Set (ComplexProjectiveSpace n)) :
    tomographicOutcomeProb ρ A = ∫ ψ in A, husimiQ ρ ψ ∂fubiniStudyMeasure n := by
  rfl

/-- The nonselective universal tomographic state update (`eq:1x`):
$\hat{\rho}^{(1)} = \int_{\mathcal{PH}} \mathrm{tr}(\hat{\rho}\,|\psi\rangle\langle\psi|)\,
|\psi\rangle\langle\psi|\,\mathrm{d}\mu_\psi$. -/
def tomographicUpdate {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∫ ψ, (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace •
    ComplexProjectiveSpace.pureStateMatrix ψ ∂fubiniStudyMeasure n

/-- Definitional equality for `tomographicUpdate`. -/
theorem tomographicUpdate_def {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicUpdate ρ =
      ∫ ψ, (ρ * ComplexProjectiveSpace.pureStateMatrix ψ).trace •
        ComplexProjectiveSpace.pureStateMatrix ψ ∂fubiniStudyMeasure n := by
  rfl

/-- The $k$-fold iterated universal tomographic state $\hat{\rho}^{(k)}$ (`eq:5`). -/
def tomographicIter (n : ℕ) (k : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (tomographicUpdate (n := n))^[k] ρ

/-- Definitional equality for `tomographicIter`. -/
theorem tomographicIter_def (n : ℕ) (k : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicIter n k ρ = (tomographicUpdate (n := n))^[k] ρ := by
  rfl

@[simp]
theorem tomographicIter_zero (n : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicIter n 0 ρ = ρ := by
  rfl

@[simp]
theorem tomographicIter_one (n : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicIter n 1 ρ = tomographicUpdate ρ := by
  rfl

/-- Step relation `tomographicIter n (k + 1) ρ = tomographicUpdate (tomographicIter n k ρ)`. -/
theorem tomographicIter_succ_apply (n : ℕ) (k : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    tomographicIter n (k + 1) ρ = tomographicUpdate (tomographicIter n k ρ) := by
  exact Function.iterate_succ_apply' _ k ρ

/-! ### 2. Generalized Bloch Coordinates and Stratonovich–Weyl Quasidistributions -/

/-- The real Bloch coordinate $r_a = \mathrm{Re}\,\mathrm{tr}(\hat{\rho}\,\hat{\lambda}_a)$ of a
matrix `ρ` with respect to generator `T a` (`eq:2`). -/
def blochCoord {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) (ρ : Matrix m m ℂ) (a : ι) :
    ℝ :=
  (ρ * T a).trace.re

/-- Definitional function equality for `blochCoord`. -/
theorem blochCoord_def {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    blochCoord T ρ = fun a ↦ (ρ * T a).trace.re := by
  rfl

@[simp]
theorem blochCoord_apply {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) (ρ : Matrix m m ℂ)
    (a : ι) :
    blochCoord T ρ a = (ρ * T a).trace.re := by
  rfl

/-- The $\sigma$-parametrized Stratonovich–Weyl kernel (`eq:6`) on `ComplexProjectiveSpace n`:
$\hat{w}^{(\sigma)}(\psi) = \frac{1}{N}\mathds{1} + \frac{1}{2}(N + 1)^{\frac{1 + \sigma}{2}}
\sum_a \langle\psi|\hat{\lambda}_a|\psi\rangle\,\hat{\lambda}_a$, where $N = n + 1$. -/
def swKernel {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  maximallyMixedState n +
    ((2⁻¹ : ℝ) * ((n + 2 : ℝ) ^ ((1 + σ) / 2))) • ∑ a : ι, husimiQ (T a) ψ • T a

/-- Definitional equality for `swKernel`. -/
theorem swKernel_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ) (ψ : ComplexProjectiveSpace n) :
    swKernel T σ ψ =
      maximallyMixedState n +
        ((2⁻¹ : ℝ) * ((n + 2 : ℝ) ^ ((1 + σ) / 2))) • ∑ a : ι, husimiQ (T a) ψ • T a := by
  rfl

/-- The Stratonovich–Weyl quasiprobability distribution (`eq:7`) of order `σ`:
$W_0^{(\sigma)}(\psi) =
\mathrm{Re}\,\mathrm{tr}\bigl(\hat{\rho}\,\hat{w}^{(\sigma)}(\psi)\bigr)$. -/
def swQuasiprobability {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) : ℝ :=
  RCLike.re (ρ * swKernel T σ ψ).trace

/-- Definitional function equality for `swQuasiprobability`. -/
theorem swQuasiprobability_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swQuasiprobability T σ ρ = fun ψ ↦ RCLike.re (ρ * swKernel T σ ψ).trace := by
  rfl

@[simp]
theorem swQuasiprobability_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) :
    swQuasiprobability T σ ρ ψ = RCLike.re (ρ * swKernel T σ ψ).trace := by
  rfl

/-- The Stratonovich–Weyl quasiprobability distribution $W_k^{(\sigma)}(\psi)$ associated with the
$k$-fold iterated tomographic state $\hat{\rho}^{(k)}$. -/
def swDiscreteIter {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ) (k : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) : ℝ :=
  swQuasiprobability T σ (tomographicIter n k ρ) ψ

/-- Definitional equality for `swDiscreteIter`. -/
theorem swDiscreteIter_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ) (k : ℕ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ k ρ ψ = swQuasiprobability T σ (tomographicIter n k ρ) ψ := by
  rfl

@[simp]
theorem swDiscreteIter_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ : ℝ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) :
    swDiscreteIter T σ 0 ρ ψ = swQuasiprobability T σ ρ ψ := by
  rfl

/-- The minimal discrete iteration count
$k^*(\sigma) = \max\bigl\{0, \lceil\frac{\sigma + 1}{2}\rceil\bigr\}$ (`eq:nstar`) guaranteeing
nonnegativity of the Stratonovich–Weyl quasiprobability distribution of order `σ`. -/
def discreteClassicalityThreshold (σ : ℝ) : ℕ :=
  Int.toNat ⌈(σ + 1) / 2⌉

/-- Definitional equality for `discreteClassicalityThreshold`. -/
theorem discreteClassicalityThreshold_def (σ : ℝ) :
    discreteClassicalityThreshold σ = Int.toNat ⌈(σ + 1) / 2⌉ := by
  rfl

/-! ### 3. Continuous-Time Isotropic Lindblad Dynamics and Classicality Timescale -/

/-- The isotropic $\mathfrak{su}(N)$ Lindblad generator (`eq:17`):
$\mathcal{L}(\hat{\rho}) = \gamma \sum_i \bigl(\hat{\lambda}_i \hat{\rho} \hat{\lambda}_i -
\frac{1}{2}\{\hat{\lambda}_i^2, \hat{\rho}\}\bigr)$. -/
def lindbladGenerator {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ)
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  γ • ∑ i : ι, (T i * ρ * T i - (2⁻¹ : ℝ) • (T i ^ 2 * ρ + ρ * T i ^ 2))

/-- Definitional equality for `lindbladGenerator`. -/
theorem lindbladGenerator_def {n : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ)
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    lindbladGenerator γ T ρ =
      γ • ∑ i : ι, (T i * ρ * T i - (2⁻¹ : ℝ) • (T i ^ 2 * ρ + ρ * T i ^ 2)) := by
  rfl

/-- The continuous-time state trajectory (`eq:23`):
$\hat{\rho}(t) = \frac{1}{N}\mathds{1} +
e^{-2\gamma N t}\bigl(\hat{\rho}(0) - \frac{1}{N}\mathds{1}\bigr)$, where $N = n + 1$. -/
def lindbladEvolution (n : ℕ) (γ : ℝ) (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  maximallyMixedState n +
    Real.exp (-2 * γ * (n + 1 : ℝ) * t) • (ρ₀ - maximallyMixedState n)

/-- Definitional equality for `lindbladEvolution`. -/
theorem lindbladEvolution_def (n : ℕ) (γ : ℝ) (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (t : ℝ) :
    lindbladEvolution n γ ρ₀ t =
      maximallyMixedState n +
        Real.exp (-2 * γ * (n + 1 : ℝ) * t) • (ρ₀ - maximallyMixedState n) := by
  rfl

@[simp]
theorem lindbladEvolution_zero (n : ℕ) (γ : ℝ) (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    lindbladEvolution n γ ρ₀ 0 = ρ₀ := by
  simp [lindbladEvolution]

/-- The discrete interpolation time $t_k = \frac{\ln(N + 1)}{2\gamma N}\,k$ ($N = n + 1$) at which
the Lindblad trajectory matches the $k$-th universal tomographic iterate. -/
def interpolationTime (n : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  Real.log (n + 2 : ℝ) / (2 * γ * (n + 1 : ℝ)) * (k : ℝ)

/-- Definitional equality for `interpolationTime`. -/
theorem interpolationTime_def (n : ℕ) (γ : ℝ) (k : ℕ) :
    interpolationTime n γ k = Real.log (n + 2 : ℝ) / (2 * γ * (n + 1 : ℝ)) * (k : ℝ) := by
  rfl

/-- The time-dependent Stratonovich–Weyl quasiprobability distribution $W_t^{(\sigma)}(\psi)$
associated with $\hat{\rho}(t)$ (`eq:27`). -/
def swTimeEvolution {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (γ σ : ℝ)
    (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) (ψ : ComplexProjectiveSpace n) : ℝ :=
  swQuasiprobability T σ (lindbladEvolution n γ ρ₀ t) ψ

/-- Definitional equality for `swTimeEvolution`. -/
theorem swTimeEvolution_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (γ σ : ℝ)
    (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℝ) (ψ : ComplexProjectiveSpace n) :
    swTimeEvolution T γ σ ρ₀ t ψ = swQuasiprobability T σ (lindbladEvolution n γ ρ₀ t) ψ := by
  rfl

@[simp]
theorem swTimeEvolution_zero {n : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (γ σ : ℝ)
    (ρ₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (ψ : ComplexProjectiveSpace n) :
    swTimeEvolution T γ σ ρ₀ 0 ψ = swQuasiprobability T σ ρ₀ ψ := by
  simp [swTimeEvolution]

/-- The sharp universal state-space minimum (`eq:32`) of the Stratonovich–Weyl quasiprobability
distribution of order `σ` in dimension $N = n + 1$:
$W_{\min}^{(\sigma)} = \frac{1 - (N + 1)^{(\sigma + 1)/2}}{N}$. -/
def swMinValue (n : ℕ) (σ : ℝ) : ℝ :=
  (1 - (n + 2 : ℝ) ^ ((σ + 1) / 2)) / (n + 1 : ℝ)

/-- Definitional equality for `swMinValue`. -/
theorem swMinValue_def (n : ℕ) (σ : ℝ) :
    swMinValue n σ = (1 - (n + 2 : ℝ) ^ ((σ + 1) / 2)) / (n + 1 : ℝ) := by
  rfl

/-- The physical decoherence timescale / time-to-classicality (`eq:tstar`):
$t^*(\sigma) = \frac{(\sigma + 1)\,\ln(N + 1)}{4N\,\gamma}$, where $N = n + 1$. -/
def decoherenceTimescale (n : ℕ) (γ σ : ℝ) : ℝ :=
  (σ + 1) * Real.log (n + 2 : ℝ) / (4 * (n + 1 : ℝ) * γ)

/-- Definitional equality for `decoherenceTimescale`. -/
theorem decoherenceTimescale_def (n : ℕ) (γ σ : ℝ) :
    decoherenceTimescale n γ σ = (σ + 1) * Real.log (n + 2 : ℝ) / (4 * (n + 1 : ℝ) * γ) := by
  rfl

/-- The linearly shifted effective order parameter (`eq:33`):
$\sigma_{\mathrm{eff}}(t) = \sigma - \frac{4\gamma N t}{\ln(N + 1)}$, where $N = n + 1$. -/
def effectiveOrder (n : ℕ) (γ σ t : ℝ) : ℝ :=
  σ - 4 * γ * (n + 1 : ℝ) * t / Real.log (n + 2 : ℝ)

/-- Definitional equality for `effectiveOrder`. -/
theorem effectiveOrder_def (n : ℕ) (γ σ t : ℝ) :
    effectiveOrder n γ σ t = σ - 4 * γ * (n + 1 : ℝ) * t / Real.log (n + 2 : ℝ) := by
  rfl

end Papers.arxiv_2511_07369
