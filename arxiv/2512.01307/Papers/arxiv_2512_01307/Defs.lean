module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Definitions for Inversions of Stochastic Processes from Ergodic Measures

This module formalizes the foundational objects of Section 2 (`\label{sec2}`) and Section 4
(`\label{sec4}`) of Hongyu Liu and Zhihui Liu, *Inversions of stochastic processes from ergodic
measures of Nonlinear SDEs* (`arXiv:2512.01307`):

* Markov semigroups, invariant probability measures (`\eqref{df-im}`), and `L^2`-ergodicity
  (`\eqref{df-erg}`).
* Diffusion tensors `D = (1/2) σ σᵀ` (`\eqref{df-D}`) and stationary Fokker–Planck equations
  in one dimension (`\eqref{eq-den}`), general `d` dimensions (`\eqref{eq-Fokker-Planck}`),
  and additive-noise / Langevin form (`\eqref{eq-Fokker-Planck-d}`, `\eqref{Fokker-Planck-add}`).
* Speed/Gibbs stationary probability densities and integrability conditions in one dimension
  (`\eqref{con-1}`, `\eqref{inv}`), `d`-dimensional Langevin dynamics (`\eqref{con-d}`,
  `\eqref{lan-d}`), and infinite-dimensional Hilbert space SPDEs (`\eqref{con-spde}`,
  `\eqref{lan-spde}`).
* Structural monotonicity, coercivity, polynomial growth, and nondegeneracy conditions from
  Example 3.1 (`\label{ex1}`, `\eqref{mon-}`–`\eqref{non}`) and Example 4.1 (`\label{ex2}`,
  `\eqref{mon}`–`\eqref{grow}`).

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307v1`), Section 2
(lines 183–302), Example 3.1 (lines 710–727), and Section 4
(lines 736–846). See `README.md#formalization-notes` for formalization notes.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_2512_01307

/-! ### Canonical Euclidean measure and coordinate derivatives -/

private def lpEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv

/-- Canonical Lebesgue measure on `EuclideanSpace ℝ (Fin d)` pushed forward from `Fin d → ℝ`. -/
def euclideanMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (lpEquiv d).symm volume

/-- Coordinate partial derivative `∂_{e_i} u(x)` along the `i`-th standard Euclidean basis
vector `EuclideanSpace.single i 1`. -/
def euclidPartial {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Euclidean Laplacian `Δ u(x) = ∑ i, ∂_{e_i}^2 u(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def euclidLaplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, euclidPartial (euclidPartial u i) i x

theorem euclideanMeasure_def (d : ℕ) :
    euclideanMeasure d = Measure.map (WithLp.toLp 2) volume := by
  unfold euclideanMeasure
  congr 1

theorem euclidPartial_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartial u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  simp [euclidPartial]

theorem euclidLaplacian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidLaplacian u x = ∑ i : Fin d, euclidPartial (euclidPartial u i) i x := by
  simp [euclidLaplacian]

instance (d : ℕ) : Measure.IsOpenPosMeasure (euclideanMeasure d) :=
  (lpEquiv d).symm.continuous.isOpenPosMeasure_map (lpEquiv d).symm.surjective

instance (d : ℕ) : SigmaFinite (euclideanMeasure d) :=
  (lpEquiv d).symm.toHomeomorph.measurableEmbedding.sigmaFinite_map

/-! ### Markov semigroups, invariant measures, and ergodicity -/

/-- A measure `μ` on `E` is **invariant** for a Markov transition semigroup `(P_t)_{t ≥ 0}` if
`∫ x, P t φ x ∂μ = ∫ x, φ x ∂μ` for every bounded measurable function `φ : E → ℝ` and every
`t ≥ 0` (`\eqref{df-im}`). -/
def IsInvariantMeasure {E : Type*} [MeasurableSpace E]
    (P : ℝ → (E → ℝ) → E → ℝ) (μ : Measure E) : Prop :=
  ∀ (φ : E → ℝ), Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
    ∀ t : ℝ, 0 ≤ t → ∫ x, P t φ x ∂μ = ∫ x, φ x ∂μ

/-- A measure `μ` on `E` is **ergodic** for `(P_t)_{t ≥ 0}` if it is an invariant probability
measure whose time averages `(1 / T) ∫_0^T P_t φ dt` converge to `∫ φ dμ` in `L^2(E; μ)` as
`T → ∞` for every `φ ∈ L^2(E; μ)` (`\eqref{df-erg}`). -/
def IsErgodicMeasure {E : Type*} [MeasurableSpace E]
    (P : ℝ → (E → ℝ) → E → ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ IsInvariantMeasure P μ ∧
    ∀ (φ : E → ℝ), MemLp φ 2 μ →
      Tendsto
        (fun T : ℝ ↦ ∫ x, ((T⁻¹ * ∫ t in (0 : ℝ)..T, P t φ x) - ∫ y, φ y ∂μ) ^ 2 ∂μ)
        atTop (nhds 0)

/-! ### Diffusion tensors and stationary Fokker–Planck equations -/

/-- The diffusion tensor `D(x) = (1 / 2) σ(x) σ(x)ᵀ ∈ ℝ^(d × d)` associated to a diffusion
matrix field `σ : ℝ^d → ℝ^(d × m)` (`\eqref{df-D}`). -/
def diffusionTensorOfSigma {d m : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (σ x * (σ x)ᵀ)

/-- One-dimensional diffusion coefficient `D(x) = (1 / 2) σ(x)^2` (`\eqref{df-D}`, `d = m = 1`). -/
def diffusionTensorOfSigma1D (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σ x) ^ 2

@[simp]
theorem diffusionTensorOfSigma_apply {d m : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    diffusionTensorOfSigma σ x i j = (1 / 2 : ℝ) * ∑ l : Fin m, σ x i l * σ x j l := by
  simp [diffusionTensorOfSigma, Matrix.mul_apply]

@[simp]
theorem diffusionTensorOfSigma1D_apply (σ : ℝ → ℝ) (x : ℝ) :
    diffusionTensorOfSigma1D σ x = (1 / 2 : ℝ) * (σ x) ^ 2 := by
  simp [diffusionTensorOfSigma1D]

/-- A function `p : E → ℝ` is a strictly positive probability density with respect to `μ₀` if
`p(x) > 0` everywhere, `p` is `μ₀`-integrable, and `∫ p dμ₀ = 1`. -/
def IsPositiveProbabilityDensity {E : Type*} [MeasurableSpace E]
    (p : E → ℝ) (μ₀ : Measure E) : Prop :=
  (∀ x, 0 < p x) ∧ Integrable p μ₀ ∧ ∫ x, p x ∂μ₀ = 1

/-- One-dimensional stationary Fokker–Planck equation `(D p)'' - (b p)' = 0` (`\eqref{eq-den}`). -/
def SolvesStationaryFP1D (b D p : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 D ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 2 p ∧
    ∀ x : ℝ,
      deriv (deriv (fun y ↦ D y * p y)) x - deriv (fun y ↦ b y * p y) x = 0

/-- Multi-dimensional stationary Fokker–Planck equation
`∑_{i,j} ∂_{x_i} ∂_{x_j} (D_{ij} p) - ∑_i ∂_{x_i} (b_i p) = 0` (`\eqref{eq-Fokker-Planck}`). -/
def SolvesStationaryFPMultiD {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ 2 (fun x ↦ D x i j)) ∧
  (∀ i, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b x i)) ∧
  ContDiff ℝ 2 p ∧
  ∀ x : EuclideanSpace ℝ (Fin d),
    (∑ i : Fin d, ∑ j : Fin d,
      euclidPartial (euclidPartial (fun y ↦ D y i j * p y) j) i x) -
    (∑ i : Fin d, euclidPartial (fun y ↦ b y i * p y) i x) = 0

/-- Additive-noise / Langevin stationary Fokker–Planck equation
`(β / 2) Δ p - ∇ · (b p) = 0` (`\eqref{eq-Fokker-Planck-d}`, `\eqref{Fokker-Planck-add}`). -/
def SolvesLangevinFP {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b x i)) ∧
  ContDiff ℝ 2 p ∧
  ∀ x : EuclideanSpace ℝ (Fin d),
    (β / 2) * euclidLaplacian p x -
      (∑ i : Fin d, euclidPartial (fun y ↦ b y i * p y) i x) = 0

/-! ### Primitives, integrability conditions, and explicit Gibbs densities -/

/-- `U : ℝ → ℝ` is a `C^1` primitive of `f : ℝ → ℝ` on `ℝ` (`U' = f`). -/
def HasPrimitive1D (f U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ ∀ x : ℝ, deriv U x = f x

/-- Integrability of the one-dimensional speed measure `∫_ℝ e^{U(x)} / D(x) dx < ∞`
where `D > 0` and `U' = b / D` (`\eqref{con-1}`). -/
def IsIntegrableSpeedMeasure1D (b D U : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < D x) ∧ HasPrimitive1D (fun x ↦ b x / D x) U ∧
    Integrable (fun x ↦ Real.exp (U x) / D x) volume

/-- Feller's non-exit scale condition at `±∞` for a primitive `U` of `b / D`: the scale density
`y ↦ exp(-U(y))` is non-integrable on both `[x₀, ∞)` and `(-∞, x₀]`. -/
def HasNonExitScale1D (U : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ¬IntegrableOn (fun y ↦ Real.exp (-U y)) (Ici x₀) ∧
  ¬IntegrableOn (fun y ↦ Real.exp (-U y)) (Iic x₀)

/-- Normalized one-dimensional stationary Gibbs / speed density
`p_{b,D}(x) = (e^{U(x)} / D(x)) (∫_ℝ e^{U(y)} / D(y) dy)⁻¹` (`\eqref{inv}`). -/
def gibbsDensity1D (D U : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (U x) / D x) / (∫ y : ℝ, Real.exp (U y) / D y)

theorem gibbsDensity1D_def (D U : ℝ → ℝ) (x : ℝ) :
    gibbsDensity1D D U x = (Real.exp (U x) / D x) / (∫ y : ℝ, Real.exp (U y) / D y) := by
  simp [gibbsDensity1D]

/-- Admissible one-dimensional drift-diffusion pair `(b, D) ∈ A` (`\label{sec2}`, `\label{tm-b}`,
`\label{tm-s}`): `b ∈ C^1`, `D ∈ C^2` strictly positive, admitting a primitive `U` of `b / D`
with integrable speed measure (`\eqref{con-1}`) and non-exit scale integrals at `±∞`. -/
def IsAdmissible1D (b D : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 b ∧ ContDiff ℝ 2 D ∧ (∀ x : ℝ, 0 < D x) ∧
    ∃ U : ℝ → ℝ, IsIntegrableSpeedMeasure1D b D U ∧ HasNonExitScale1D U 0

/-- Gradient potential relation `b = ∇ U` on `EuclideanSpace ℝ (Fin d)` (`\eqref{eq-lan}`). -/
def HasGradientPotential {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ ∀ x : EuclideanSpace ℝ (Fin d), gradient U x = b x

/-- Integrability condition `∫_{ℝ^d} e^{2 U(x) / β} dx < ∞` for the `d`-dimensional Langevin
Gibbs measure (`\eqref{con-d}`). -/
def IsIntegrableGibbsMultiD {d : ℕ}
    (β : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < β ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * U x / β))
    (euclideanMeasure d)

/-- Normalized `d`-dimensional Langevin Gibbs density
`p_{b,β}(x) = e^{2 U(x) / β} (∫_{ℝ^d} e^{2 U(y) / β} dy)⁻¹` (`\eqref{lan-d}`). -/
def gibbsDensityMultiD {d : ℕ}
    (β : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (2 * U x / β) /
    (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d))

theorem gibbsDensityMultiD_def {d : ℕ}
    (β : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensityMultiD β U x =
      Real.exp (2 * U x / β) /
        (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d)) := by
  simp [gibbsDensityMultiD]

/-- Admissible `d`-dimensional Langevin pair `(b, β) ∈ A`
(`\label{tm-lan-b}`, `\label{tm-lan-s}`). -/
def IsAdmissibleLangevin {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  0 < β ∧ ∃ U : EuclideanSpace ℝ (Fin d) → ℝ,
    HasGradientPotential b U ∧ IsIntegrableGibbsMultiD β U

/-- Fréchet gradient relation `D U(x)(v) = ⟪b(x), v⟫` on a real Hilbert space `H`
(`\label{sec4}`). -/
def HasHilbertGradientPotential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : H → H) (U : H → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ ∀ x : H, HasFDerivAt U (innerSL ℝ (b x)) x

/-- Exponential integrability condition `Z_U := ∫_H e^{2 U(x) / β} dμ₀(x) < ∞` with respect to
the centered Gaussian reference measure `μ₀` (`\eqref{con-spde}`). -/
def IsIntegrableGibbsHilbert {H : Type*} [MeasurableSpace H]
    (μ₀ : Measure H) (β : ℝ) (U : H → ℝ) : Prop :=
  0 < β ∧ Integrable (fun x : H ↦ Real.exp (2 * U x / β)) μ₀

/-- Normalized infinite-dimensional Gibbs density with respect to `μ₀`:
`p_{b,β}(x) = e^{2 U(x) / β} (∫_H e^{2 U(y) / β} dμ₀(y))⁻¹` (`\eqref{lan-spde}`). -/
def gibbsDensityHilbert {H : Type*} [MeasurableSpace H]
    (μ₀ : Measure H) (β : ℝ) (U : H → ℝ) (x : H) : ℝ :=
  Real.exp (2 * U x / β) / (∫ y : H, Real.exp (2 * U y / β) ∂μ₀)

theorem gibbsDensityHilbert_def {H : Type*} [MeasurableSpace H]
    (μ₀ : Measure H) (β : ℝ) (U : H → ℝ) (x : H) :
    gibbsDensityHilbert μ₀ β U x =
      Real.exp (2 * U x / β) / (∫ y : H, Real.exp (2 * U y / β) ∂μ₀) := by
  simp [gibbsDensityHilbert]

/-- Admissible SPDE pair `(b, β) ∈ A` on a real Hilbert space `H` with reference measure `μ₀`
(`\label{sec4}`, `\label{tm-spde}`). -/
def IsAdmissibleSPDE {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (μ₀ : Measure H) (b : H → H) (β : ℝ) : Prop :=
  0 < β ∧ ∃ U : H → ℝ,
    HasHilbertGradientPotential b U ∧ IsIntegrableGibbsHilbert μ₀ β U

/-! ### Coupled monotonicity, coercivity, polynomial growth, and nondegeneracy conditions -/

/-- Coupled monotonicity (`\eqref{mon-}`), coercivity (`\eqref{coe-}`), polynomial growth
(`\eqref{pol-}`), and uniform nondegeneracy (`\eqref{non}`) conditions for finite-dimensional
SDE coefficients `(b, σ)` (Example 3.1, `\label{ex1}`). -/
def SatisfiesExample1Conditions {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∃ (L₀ L₁ L₂ L₃ L₄ q : ℝ),
    0 < L₀ ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < L₄ ∧ 0 < q ∧
    (∀ x y : EuclideanSpace ℝ (Fin d),
      2 * ⟪b x - b y, x - y⟫ + ∑ i : Fin d, ∑ j : Fin m, (σ x i j - σ y i j) ^ 2 ≤
        L₀ * ‖x - y‖ ^ 2) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      2 * ⟪b x, x⟫ + ∑ i : Fin d, ∑ j : Fin m, (σ x i j) ^ 2 ≤
        L₁ - L₂ * ‖x‖ ^ 2) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖b x‖ ≤ L₃ + L₄ * ‖x‖ ^ q) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      (diffusionTensorOfSigma σ x).PosDef)

/-- One-dimensional specialization of Example 3.1 (`\label{ex1}`, `d = m = 1`). -/
def SatisfiesExample1Conditions1D (b σ : ℝ → ℝ) : Prop :=
  ∃ (L₀ L₁ L₂ L₃ L₄ q : ℝ),
    0 < L₀ ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < L₄ ∧ 0 < q ∧
    (∀ x y : ℝ,
      2 * ((b x - b y) * (x - y)) + (σ x - σ y) ^ 2 ≤ L₀ * (x - y) ^ 2) ∧
    (∀ x : ℝ,
      2 * (b x * x) + (σ x) ^ 2 ≤ L₁ - L₂ * x ^ 2) ∧
    (∀ x : ℝ,
      |b x| ≤ L₃ + L₄ * |x| ^ q) ∧
    (∀ x : ℝ, 0 < diffusionTensorOfSigma1D σ x)

/-- Monotonicity (`\eqref{mon}`), coercivity (`\eqref{coe}`), and polynomial growth
(`\eqref{grow}`) conditions for the SPDE nonlinearity `b : ℝ → ℝ` with principal Dirichlet
eigenvalue `λ₁ = π^2` (Example 4.1, `\label{ex2}`). -/
def SatisfiesExample2Conditions (b : ℝ → ℝ) : Prop :=
  ∃ (K₁ K₂ K₃ K₄ K₅ q : ℝ),
    Real.pi ^ 2 < K₃ ∧ 0 < K₄ ∧ 0 < K₅ ∧ 1 ≤ q ∧
    (∀ ξ η : ℝ, (b ξ - b η) * (ξ - η) ≤ (K₁ + Real.pi ^ 2) * (ξ - η) ^ 2) ∧
    (∀ ξ : ℝ, b ξ * ξ ≤ K₂ - (K₃ - Real.pi ^ 2) * ξ ^ 2) ∧
    (∀ ξ : ℝ, |b ξ| ≤ K₄ + K₅ * |ξ| ^ q)

@[simp]
theorem isInvariantMeasure_iff {E : Type*} [MeasurableSpace E]
    (P : ℝ → (E → ℝ) → E → ℝ) (μ : Measure E) :
    IsInvariantMeasure P μ ↔
      ∀ (φ : E → ℝ), Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        ∀ t : ℝ, 0 ≤ t → ∫ x, P t φ x ∂μ = ∫ x, φ x ∂μ :=
  Iff.rfl

@[simp]
theorem isErgodicMeasure_iff {E : Type*} [MeasurableSpace E]
    (P : ℝ → (E → ℝ) → E → ℝ) (μ : Measure E) :
    IsErgodicMeasure P μ ↔
      IsProbabilityMeasure μ ∧ IsInvariantMeasure P μ ∧
        ∀ (φ : E → ℝ), MemLp φ 2 μ →
          Tendsto
            (fun T : ℝ ↦ ∫ x, ((T⁻¹ * ∫ t in (0 : ℝ)..T, P t φ x) - ∫ y, φ y ∂μ) ^ 2 ∂μ)
            atTop (nhds 0) :=
  Iff.rfl

@[simp]
theorem isPositiveProbabilityDensity_iff {E : Type*} [MeasurableSpace E]
    (p : E → ℝ) (μ₀ : Measure E) :
    IsPositiveProbabilityDensity p μ₀ ↔
      (∀ x, 0 < p x) ∧ Integrable p μ₀ ∧ ∫ x, p x ∂μ₀ = 1 :=
  Iff.rfl

@[simp]
theorem solvesStationaryFP1D_iff (b D p : ℝ → ℝ) :
    SolvesStationaryFP1D b D p ↔
      ContDiff ℝ 2 D ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 2 p ∧
        ∀ x : ℝ,
          deriv (deriv (fun y ↦ D y * p y)) x - deriv (fun y ↦ b y * p y) x = 0 :=
  Iff.rfl

@[simp]
theorem solvesStationaryFPMultiD_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesStationaryFPMultiD b D p ↔
      (∀ i j, ContDiff ℝ 2 (fun x ↦ D x i j)) ∧
      (∀ i, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b x i)) ∧
      ContDiff ℝ 2 p ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin d, ∑ j : Fin d,
          euclidPartial (euclidPartial (fun y ↦ D y i j * p y) j) i x) -
        (∑ i : Fin d, euclidPartial (fun y ↦ b y i * p y) i x) = 0 :=
  Iff.rfl

@[simp]
theorem solvesLangevinFP_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesLangevinFP b β p ↔
      (∀ i, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ b x i)) ∧
      ContDiff ℝ 2 p ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        (β / 2) * euclidLaplacian p x -
          (∑ i : Fin d, euclidPartial (fun y ↦ b y i * p y) i x) = 0 :=
  Iff.rfl

@[simp]
theorem hasPrimitive1D_iff (f U : ℝ → ℝ) :
    HasPrimitive1D f U ↔ ContDiff ℝ 1 U ∧ ∀ x : ℝ, deriv U x = f x :=
  Iff.rfl

@[simp]
theorem isIntegrableSpeedMeasure1D_iff (b D U : ℝ → ℝ) :
    IsIntegrableSpeedMeasure1D b D U ↔
      (∀ x : ℝ, 0 < D x) ∧ HasPrimitive1D (fun x ↦ b x / D x) U ∧
        Integrable (fun x ↦ Real.exp (U x) / D x) volume :=
  Iff.rfl

@[simp]
theorem hasNonExitScale1D_iff (U : ℝ → ℝ) (x₀ : ℝ) :
    HasNonExitScale1D U x₀ ↔
      ¬IntegrableOn (fun y ↦ Real.exp (-U y)) (Ici x₀) ∧
      ¬IntegrableOn (fun y ↦ Real.exp (-U y)) (Iic x₀) :=
  Iff.rfl

@[simp]
theorem isAdmissible1D_iff (b D : ℝ → ℝ) :
    IsAdmissible1D b D ↔
      ContDiff ℝ 1 b ∧ ContDiff ℝ 2 D ∧ (∀ x : ℝ, 0 < D x) ∧
        ∃ U : ℝ → ℝ, IsIntegrableSpeedMeasure1D b D U ∧ HasNonExitScale1D U 0 :=
  Iff.rfl

@[simp]
theorem hasGradientPotential_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasGradientPotential b U ↔
      ContDiff ℝ 1 U ∧ ∀ x : EuclideanSpace ℝ (Fin d), gradient U x = b x :=
  Iff.rfl

@[simp]
theorem isIntegrableGibbsMultiD_iff {d : ℕ}
    (β : ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIntegrableGibbsMultiD β U ↔
      0 < β ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * U x / β))
        (euclideanMeasure d) :=
  Iff.rfl

@[simp]
theorem isAdmissibleLangevin_iff {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsAdmissibleLangevin b β ↔
      0 < β ∧ ∃ U : EuclideanSpace ℝ (Fin d) → ℝ,
        HasGradientPotential b U ∧ IsIntegrableGibbsMultiD β U :=
  Iff.rfl

@[simp]
theorem hasHilbertGradientPotential_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : H → H) (U : H → ℝ) :
    HasHilbertGradientPotential b U ↔
      ContDiff ℝ 1 U ∧ ∀ x : H, HasFDerivAt U (innerSL ℝ (b x)) x :=
  Iff.rfl

@[simp]
theorem isIntegrableGibbsHilbert_iff {H : Type*} [MeasurableSpace H]
    (μ₀ : Measure H) (β : ℝ) (U : H → ℝ) :
    IsIntegrableGibbsHilbert μ₀ β U ↔
      0 < β ∧ Integrable (fun x : H ↦ Real.exp (2 * U x / β)) μ₀ :=
  Iff.rfl

@[simp]
theorem isAdmissibleSPDE_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    (μ₀ : Measure H) (b : H → H) (β : ℝ) :
    IsAdmissibleSPDE μ₀ b β ↔
      0 < β ∧ ∃ U : H → ℝ,
        HasHilbertGradientPotential b U ∧ IsIntegrableGibbsHilbert μ₀ β U :=
  Iff.rfl

@[simp]
theorem satisfiesExample1Conditions_iff {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ) :
    SatisfiesExample1Conditions b σ ↔
      ∃ (L₀ L₁ L₂ L₃ L₄ q : ℝ),
        0 < L₀ ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < L₄ ∧ 0 < q ∧
        (∀ x y : EuclideanSpace ℝ (Fin d),
          2 * ⟪b x - b y, x - y⟫ + ∑ i : Fin d, ∑ j : Fin m, (σ x i j - σ y i j) ^ 2 ≤
            L₀ * ‖x - y‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          2 * ⟪b x, x⟫ + ∑ i : Fin d, ∑ j : Fin m, (σ x i j) ^ 2 ≤
            L₁ - L₂ * ‖x‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          ‖b x‖ ≤ L₃ + L₄ * ‖x‖ ^ q) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          (diffusionTensorOfSigma σ x).PosDef) :=
  Iff.rfl

@[simp]
theorem satisfiesExample1Conditions1D_iff (b σ : ℝ → ℝ) :
    SatisfiesExample1Conditions1D b σ ↔
      ∃ (L₀ L₁ L₂ L₃ L₄ q : ℝ),
        0 < L₀ ∧ 0 < L₁ ∧ 0 < L₂ ∧ 0 < L₃ ∧ 0 < L₄ ∧ 0 < q ∧
        (∀ x y : ℝ,
          2 * ((b x - b y) * (x - y)) + (σ x - σ y) ^ 2 ≤ L₀ * (x - y) ^ 2) ∧
        (∀ x : ℝ,
          2 * (b x * x) + (σ x) ^ 2 ≤ L₁ - L₂ * x ^ 2) ∧
        (∀ x : ℝ,
          |b x| ≤ L₃ + L₄ * |x| ^ q) ∧
        (∀ x : ℝ, 0 < diffusionTensorOfSigma1D σ x) :=
  Iff.rfl

@[simp]
theorem satisfiesExample2Conditions_iff (b : ℝ → ℝ) :
    SatisfiesExample2Conditions b ↔
      ∃ (K₁ K₂ K₃ K₄ K₅ q : ℝ),
        Real.pi ^ 2 < K₃ ∧ 0 < K₄ ∧ 0 < K₅ ∧ 1 ≤ q ∧
        (∀ ξ η : ℝ, (b ξ - b η) * (ξ - η) ≤ (K₁ + Real.pi ^ 2) * (ξ - η) ^ 2) ∧
        (∀ ξ : ℝ, b ξ * ξ ≤ K₂ - (K₃ - Real.pi ^ 2) * ξ ^ 2) ∧
        (∀ ξ : ℝ, |b ξ| ≤ K₄ + K₅ * |ξ| ^ q) :=
  Iff.rfl

/-! ### Positivity and normalization lemmas for Gibbs densities -/

section GibbsAPI

/-- Two `C^1` primitives of the same function on `ℝ` differ by a constant. -/
theorem primitive1D_sub_const {f U₁ U₂ : ℝ → ℝ}
    (h₁ : HasPrimitive1D f U₁) (h₂ : HasPrimitive1D f U₂) :
    ∃ c : ℝ, ∀ x : ℝ, U₁ x = U₂ x + c := by
  have hd1 : Differentiable ℝ U₁ := h₁.1.differentiable one_ne_zero
  have hd2 : Differentiable ℝ U₂ := h₂.1.differentiable one_ne_zero
  let g : ℝ → ℝ := fun y ↦ U₁ y - U₂ y
  have hgd : Differentiable ℝ g := hd1.sub hd2
  have hzero : ∀ x : ℝ, deriv g x = 0 := by
    intro x
    have hsub : deriv g x = deriv U₁ x - deriv U₂ x := deriv_sub (hd1 x) (hd2 x)
    rw [hsub, h₁.2 x, h₂.2 x, sub_self]
  refine ⟨U₁ 0 - U₂ 0, fun x ↦ ?_⟩
  have hgx : g x = g 0 := by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
        hgd.continuous.continuousOn (fun z _ ↦ (hgd z).hasDerivAt)
      rw [hzero c] at hc
      have hne : (0 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hsub0 : g 0 - g x = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (deriv g) hgt
        hgd.continuous.continuousOn (fun z _ ↦ (hgd z).hasDerivAt)
      rw [hzero c] at hc
      have hne : x - (0 : ℝ) ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hsub0 : g x - g 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  dsimp only [g] at hgx
  linarith

/-- The 1D normalized Gibbs density is invariant under the choice of primitive `U` of `b / D`. -/
theorem gibbsDensity1D_congr_primitive {b D U₁ U₂ : ℝ → ℝ}
    (h₁ : HasPrimitive1D (fun x ↦ b x / D x) U₁)
    (h₂ : HasPrimitive1D (fun x ↦ b x / D x) U₂) :
    gibbsDensity1D D U₁ = gibbsDensity1D D U₂ := by
  obtain ⟨c, hc⟩ := primitive1D_sub_const h₁ h₂
  ext x
  simp only [gibbsDensity1D_def]
  have hfn : (fun y : ℝ ↦ Real.exp (U₁ y) / D y) =
      fun y ↦ Real.exp c * (Real.exp (U₂ y) / D y) := by
    ext y
    rw [hc y, Real.exp_add]
    ring
  rw [hfn, integral_const_mul, hc x, Real.exp_add, mul_comm (Real.exp (U₂ x)), mul_div_assoc]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero c)

/-- Under `IsIntegrableSpeedMeasure1D b D U`, the normalizing constant `∫ e^{U}/D` is positive. -/
theorem speedMeasure_integral_pos {b D U : ℝ → ℝ}
    (h : IsIntegrableSpeedMeasure1D b D U) :
    0 < ∫ y : ℝ, Real.exp (U y) / D y := by
  obtain ⟨hD, _, hint⟩ := h
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ div_nonneg (Real.exp_pos _).le (hD y).le) hint]
  have hsupp : Function.support (fun y : ℝ ↦ Real.exp (U y) / D y) = univ := by
    ext y
    simp [Function.mem_support, (hD y).ne']
  rw [hsupp]
  simp

/-- Under `IsIntegrableSpeedMeasure1D b D U`, `gibbsDensity1D D U` is a positive probability
density with respect to Lebesgue measure. -/
theorem gibbsDensity1D_isPositiveProbabilityDensity {b D U : ℝ → ℝ}
    (h : IsIntegrableSpeedMeasure1D b D U) :
    IsPositiveProbabilityDensity (gibbsDensity1D D U) volume := by
  have hZ : 0 < ∫ y : ℝ, Real.exp (U y) / D y := speedMeasure_integral_pos h
  refine ⟨fun x ↦ div_pos (div_pos (Real.exp_pos _) (h.1 x)) hZ,
    h.2.2.div_const _, ?_⟩
  simp only [gibbsDensity1D_def]
  rw [integral_div, div_self hZ.ne']

/-- Under `IsIntegrableGibbsMultiD β U`, the partition function `∫ e^{2 U(x)/β} dx` is positive. -/
theorem gibbsPartitionMultiD_pos {d : ℕ} {β : ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsIntegrableGibbsMultiD β U) :
    0 < ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d) := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le) h.2]
  have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * U y / β)) =
      univ := by
    ext y; simp [Function.mem_support, Real.exp_ne_zero]
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne (euclideanMeasure d))

/-- Under `IsIntegrableGibbsMultiD β U`, `gibbsDensityMultiD β U` is a positive probability
density on `ℝ^d`. -/
theorem gibbsDensityMultiD_isPositiveProbabilityDensity {d : ℕ}
    {β : ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsIntegrableGibbsMultiD β U) :
    IsPositiveProbabilityDensity (gibbsDensityMultiD β U) (euclideanMeasure d) := by
  have hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (2 * U y / β) ∂(euclideanMeasure d) :=
    gibbsPartitionMultiD_pos h
  refine ⟨fun x ↦ div_pos (Real.exp_pos _) hZ, h.2.div_const _, ?_⟩
  simp only [gibbsDensityMultiD_def]
  rw [integral_div, div_self hZ.ne']

/-- Under `IsIntegrableGibbsHilbert μ₀ β U` with `μ₀ ≠ 0`, the partition function
`∫ e^{2 U(x)/β} dμ₀` is positive. -/
theorem gibbsPartitionHilbert_pos {H : Type*} [MeasurableSpace H]
    {μ₀ : Measure H} [NeZero μ₀] {β : ℝ} {U : H → ℝ}
    (h : IsIntegrableGibbsHilbert μ₀ β U) :
    0 < ∫ y : H, Real.exp (2 * U y / β) ∂μ₀ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le) h.2]
  have hsupp : Function.support (fun y : H ↦ Real.exp (2 * U y / β)) = univ := by
    ext y; simp [Function.mem_support, Real.exp_ne_zero]
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ₀)

/-- Under `IsIntegrableGibbsHilbert μ₀ β U` with `μ₀ ≠ 0`, `gibbsDensityHilbert μ₀ β U` is a
positive probability density with respect to `μ₀`. -/
theorem gibbsDensityHilbert_isPositiveProbabilityDensity {H : Type*} [MeasurableSpace H]
    {μ₀ : Measure H} [NeZero μ₀] {β : ℝ} {U : H → ℝ}
    (h : IsIntegrableGibbsHilbert μ₀ β U) :
    IsPositiveProbabilityDensity (gibbsDensityHilbert μ₀ β U) μ₀ := by
  have hZ : 0 < ∫ y : H, Real.exp (2 * U y / β) ∂μ₀ := gibbsPartitionHilbert_pos h
  refine ⟨fun x ↦ div_pos (Real.exp_pos _) hZ, h.2.div_const _, ?_⟩
  simp only [gibbsDensityHilbert_def]
  rw [integral_div, div_self hZ.ne']

end GibbsAPI

end Papers.arxiv_2512_01307
