module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2503_14113.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-!
# Empirical Measures and Mean-Field Leader-Follower Definitions

Empirical probability measures, nonlocal interaction operators, moments, mean-field Lyapunov
functionals, and classical solution predicates for the full-control and hybrid leader-follower
mean-field PDEs.

## Main declarations

- **Empirical measures**:
  - `Papers.arxiv_2503_14113.empiricalMeasure`
  - `Papers.arxiv_2503_14113.microEmpiricalMeasure`
- **Density and measure-valued mean-field operators**:
  - `Papers.arxiv_2503_14113.nonlocalOp`
  - `Papers.arxiv_2503_14113.firstMoment`
  - `Papers.arxiv_2503_14113.mfLyapunov`
  - `Papers.arxiv_2503_14113.nonlocalOpMeasure`
  - `Papers.arxiv_2503_14113.firstMomentMeasure`
  - `Papers.arxiv_2503_14113.mfLyapunovMeasure`
- **Continuity-equation fluxes and solution predicates**:
  - `Papers.arxiv_2503_14113.mfFullFlux`
  - `Papers.arxiv_2503_14113.IsMeanFieldFullControlSolAt`
  - `Papers.arxiv_2503_14113.lfFollowerFlux`
  - `Papers.arxiv_2503_14113.IsLeaderFollowerMFSolAt`

## Source correspondence

Formalizes the measure-theoretic and PDE definitions from `main.tex`
(`arXiv:2503.14113`):
- Section 2.2: empirical measure `\mu^N`, nonlocal operator
  `\mathcal{P}[\mu]`, first moment `m_1[\mu]`, and continuity equation `\eqref{eq:mf_linear}`
- Section 3: leader/follower empirical densities `\eta^{N^L}`,
  `\nu^{N^F}`, and hybrid mean-field system `\eqref{eq:leader_follower_mf}`
- Section 4: mean-field Lyapunov functionals `\mathcal{L}^\mu` and
  `\mathcal{L}^\nu`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter (Tendsto atBot atTop)
open MeasureTheory (AEStronglyMeasurable Integrable Measure volume)
open Metric (ball)

namespace Papers.arxiv_2503_14113

/-! ### 1. Empirical measures -/

section EmpiricalMeasures

/-- The weighted empirical measure `ω • ∑ j ∈ s, δ_{x j}` on `ℝ`. -/
def empiricalMeasure {α : Type*} (s : Finset α) (ω : ℝ) (x : α → ℝ) :
    MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal ω) • ∑ j ∈ s, MeasureTheory.Measure.dirac (x j)

/-- Definitional equality for `empiricalMeasure`. -/
theorem empiricalMeasure_def {α : Type*} (s : Finset α) (ω : ℝ) (x : α → ℝ) :
    empiricalMeasure s ω x = (ENNReal.ofReal ω) • ∑ j ∈ s, MeasureTheory.Measure.dirac (x j) :=
  rfl

/-- Every real function `f : ℝ → ℝ` is integrable with respect to `empiricalMeasure s ω x` when
`0 ≤ ω`. -/
theorem integrable_empiricalMeasure {α : Type*} (s : Finset α) {ω : ℝ} (hω : 0 ≤ ω)
    (x : α → ℝ) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f (empiricalMeasure s ω x) := by
  lift ω to ℝ≥0 using hω
  simpa [empiricalMeasure_def] using
    (MeasureTheory.integrable_finsetSum_measure.mpr fun j _ ↦
      MeasureTheory.integrable_dirac (by simp)).smul_measure_nnreal

/-- Integrating `f : ℝ → ℝ` against `empiricalMeasure s ω x` with `0 ≤ ω` gives the weighted sum
`ω * ∑ j ∈ s, f (x j)`. -/
theorem integral_empiricalMeasure {α : Type*} (s : Finset α) {ω : ℝ} (hω : 0 ≤ ω)
    (x : α → ℝ) (f : ℝ → ℝ) :
    ∫ y : ℝ, f y ∂empiricalMeasure s ω x = ω * ∑ j ∈ s, f (x j) := by
  rw [empiricalMeasure_def, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hω,
    MeasureTheory.integral_finsetSum_measure]
  · simp [smul_eq_mul]
  · intro j _
    exact MeasureTheory.integrable_dirac (by simp)

/-- The microscopic empirical probability measure `(1 / N) • ∑ j : Fin N, δ_{x j}` on `ℝ`. -/
def microEmpiricalMeasure (N : ℕ) (x : Fin N → ℝ) : MeasureTheory.Measure ℝ :=
  empiricalMeasure Finset.univ (1 / (N : ℝ)) x

/-- Definitional equality for `microEmpiricalMeasure`. -/
theorem microEmpiricalMeasure_def (N : ℕ) (x : Fin N → ℝ) :
    microEmpiricalMeasure N x = empiricalMeasure Finset.univ (1 / (N : ℝ)) x :=
  rfl

/-- Every real function `f : ℝ → ℝ` is integrable with respect to `microEmpiricalMeasure N x`. -/
theorem integrable_microEmpiricalMeasure (N : ℕ) (x : Fin N → ℝ) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f (microEmpiricalMeasure N x) :=
  integrable_empiricalMeasure Finset.univ (by positivity) x f

/-- Integrating `f : ℝ → ℝ` against `microEmpiricalMeasure N x` evaluates to the empirical mean
`(1 / N) * ∑ j, f (x j)`. -/
theorem integral_microEmpiricalMeasure (N : ℕ) (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ y : ℝ, f y ∂microEmpiricalMeasure N x = (1 / (N : ℝ)) * ∑ j : Fin N, f (x j) :=
  integral_empiricalMeasure Finset.univ (by positivity) x f

end EmpiricalMeasures

/-! ### 2. Density and measure-valued mean-field operators -/

section MeanFieldOperators

/-- The nonlocal interaction operator `∫ y, P x y * (y - x) * μ y` acting on a real density `μ`.
-/
def nonlocalOp (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, P x y * (y - x) * μ y

/-- Definitional equality for `nonlocalOp`. -/
theorem nonlocalOp_def (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (x : ℝ) :
    nonlocalOp P μ x = ∫ y : ℝ, P x y * (y - x) * μ y :=
  rfl

/-- The first moment `∫ x, x * μ x` of a real density `μ`. -/
def firstMoment (μ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, x * μ x

/-- Definitional equality for `firstMoment`. -/
theorem firstMoment_def (μ : ℝ → ℝ) :
    firstMoment μ = ∫ x : ℝ, x * μ x :=
  rfl

/-- The mean-field Lyapunov functional `∫ x, (x - c) ^ 2 * μ x` centered at `c` for a real density
`μ`. -/
def mfLyapunov (c : ℝ) (μ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (x - c) ^ 2 * μ x

/-- Definitional equality for `mfLyapunov`. -/
theorem mfLyapunov_def (c : ℝ) (μ : ℝ → ℝ) :
    mfLyapunov c μ = ∫ x : ℝ, (x - c) ^ 2 * μ x :=
  rfl

/-- The mean-field Lyapunov functional is nonnegative whenever the density `μ` is pointwise
nonnegative. -/
theorem mfLyapunov_nonneg (c : ℝ) {μ : ℝ → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    0 ≤ mfLyapunov c μ := by
  rw [mfLyapunov_def]
  exact MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg (x - c)) (hμ x)

/-- Measure-valued nonlocal interaction operator `∫ y, P x y * (y - x) ∂μ`. -/
def nonlocalOpMeasure (P : ℝ → ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, P x y * (y - x) ∂μ

/-- Definitional equality for `nonlocalOpMeasure`. -/
theorem nonlocalOpMeasure_def (P : ℝ → ℝ → ℝ) (μ : MeasureTheory.Measure ℝ) (x : ℝ) :
    nonlocalOpMeasure P μ x = ∫ y : ℝ, P x y * (y - x) ∂μ :=
  rfl

/-- Measure-valued first moment `∫ x, x ∂μ`. -/
def firstMomentMeasure (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x : ℝ, x ∂μ

/-- Definitional equality for `firstMomentMeasure`. -/
theorem firstMomentMeasure_def (μ : MeasureTheory.Measure ℝ) :
    firstMomentMeasure μ = ∫ x : ℝ, x ∂μ :=
  rfl

/-- Measure-valued mean-field Lyapunov functional `∫ x, (x - c) ^ 2 ∂μ`. -/
def mfLyapunovMeasure (c : ℝ) (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x : ℝ, (x - c) ^ 2 ∂μ

/-- Definitional equality for `mfLyapunovMeasure`. -/
theorem mfLyapunovMeasure_def (c : ℝ) (μ : MeasureTheory.Measure ℝ) :
    mfLyapunovMeasure c μ = ∫ x : ℝ, (x - c) ^ 2 ∂μ :=
  rfl

/-- Evaluating `nonlocalOpMeasure` on `microEmpiricalMeasure N x` at `x i` recovers
`interactionField`. -/
theorem nonlocalOpMeasure_microEmpiricalMeasure (P : ℝ → ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ)
    (i : Fin N) :
    nonlocalOpMeasure P (microEmpiricalMeasure N x) (x i) = interactionField P N x i := by
  rw [nonlocalOpMeasure_def, interactionField_apply]
  exact integral_microEmpiricalMeasure N x (fun y ↦ P (x i) y * (y - x i))

/-- Evaluating `firstMomentMeasure` on `microEmpiricalMeasure N x` gives the empirical mean. -/
theorem firstMomentMeasure_microEmpiricalMeasure (N : ℕ) (x : Fin N → ℝ) :
    firstMomentMeasure (microEmpiricalMeasure N x) = (1 / (N : ℝ)) * ∑ j : Fin N, x j := by
  rw [firstMomentMeasure_def]
  exact integral_microEmpiricalMeasure N x id

/-- Evaluating `mfLyapunovMeasure` on `microEmpiricalMeasure N x` recovers `microLyapunov`. -/
theorem mfLyapunovMeasure_microEmpiricalMeasure (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    mfLyapunovMeasure c (microEmpiricalMeasure N x) = microLyapunov N c x := by
  rw [mfLyapunovMeasure_def, microLyapunov_def]
  exact integral_microEmpiricalMeasure N x (fun y ↦ (y - c) ^ 2)

/-- For `0 ≤ ω`, evaluating `nonlocalOpMeasure` against `empiricalMeasure s ω z` reduces to the
weighted finite sum `ω * ∑ j ∈ s, P x (z j) * (z j - x)`. -/
theorem nonlocalOpMeasure_empiricalMeasure (P : ℝ → ℝ → ℝ) {α : Type*} (s : Finset α)
    {ω : ℝ} (hω : 0 ≤ ω) (z : α → ℝ) (x : ℝ) :
    nonlocalOpMeasure P (empiricalMeasure s ω z) x =
      ω * ∑ j ∈ s, P x (z j) * (z j - x) := by
  rw [nonlocalOpMeasure_def]
  exact integral_empiricalMeasure s hω z (fun y ↦ P x y * (y - x))

/-- For `0 ≤ ωL`, evaluating `firstMomentMeasure` against `empiricalMeasure JL ωL xL` equals
`leaderMean JL ωL xL`. -/
theorem firstMomentMeasure_empiricalMeasure {α : Type*} (JL : Finset α) {ωL : ℝ}
    (hω : 0 ≤ ωL) (xL : α → ℝ) :
    firstMomentMeasure (empiricalMeasure JL ωL xL) = leaderMean JL ωL xL := by
  rw [firstMomentMeasure_def, leaderMean_def]
  exact integral_empiricalMeasure JL hω xL id

private theorem integral_withDensity_ofReal_mul {μ : ℝ → ℝ}
    (hμ_meas : AEMeasurable μ MeasureTheory.volume)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂(MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (μ x)) =
      ∫ x : ℝ, g x * μ x := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hμ_meas.ennreal_ofReal
    (MeasureTheory.ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hμ_nonneg x), mul_comm]

/-- For an a.e.-measurable nonnegative density `μ`, `nonlocalOpMeasure` on the weighted Lebesgue
measure equals `nonlocalOp` on `μ`. -/
theorem nonlocalOpMeasure_withDensity (P : ℝ → ℝ → ℝ) {μ : ℝ → ℝ}
    (hμ_meas : AEMeasurable μ MeasureTheory.volume)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (x : ℝ) :
    nonlocalOpMeasure P (MeasureTheory.volume.withDensity fun y ↦ ENNReal.ofReal (μ y)) x =
      nonlocalOp P μ x := by
  rw [nonlocalOpMeasure_def, nonlocalOp_def]
  exact integral_withDensity_ofReal_mul hμ_meas hμ_nonneg (fun y ↦ P x y * (y - x))

/-- For an a.e.-measurable nonnegative density `μ`, `firstMomentMeasure` on the weighted Lebesgue
measure equals `firstMoment` on `μ`. -/
theorem firstMomentMeasure_withDensity {μ : ℝ → ℝ}
    (hμ_meas : AEMeasurable μ MeasureTheory.volume)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) :
    firstMomentMeasure (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (μ x)) =
      firstMoment μ := by
  rw [firstMomentMeasure_def, firstMoment_def]
  exact integral_withDensity_ofReal_mul hμ_meas hμ_nonneg id

/-- For an a.e.-measurable nonnegative density `μ`, `mfLyapunovMeasure` on the weighted Lebesgue
measure equals `mfLyapunov` on `μ`. -/
theorem mfLyapunovMeasure_withDensity (c : ℝ) {μ : ℝ → ℝ}
    (hμ_meas : AEMeasurable μ MeasureTheory.volume)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) :
    mfLyapunovMeasure c (MeasureTheory.volume.withDensity fun x ↦ ENNReal.ofReal (μ x)) =
      mfLyapunov c μ := by
  rw [mfLyapunovMeasure_def, mfLyapunov_def]
  exact integral_withDensity_ofReal_mul hμ_meas hμ_nonneg (fun x ↦ (x - c) ^ 2)

end MeanFieldOperators

/-! ### 3. Mean-field fluxes and classical solution predicates -/

section ContinuityEquations

/-- The mean-field full-control transport flux `μ x * (nonlocalOp P μ x + k * (firstMoment μ - c))`.
-/
def mfFullFlux (P : ℝ → ℝ → ℝ) (k c : ℝ) (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * (nonlocalOp P μ x + k * (firstMoment μ - c))

/-- Definitional equality for `mfFullFlux`. -/
theorem mfFullFlux_def (P : ℝ → ℝ → ℝ) (k c : ℝ) (μ : ℝ → ℝ) (x : ℝ) :
    mfFullFlux P k c μ x = μ x * (nonlocalOp P μ x + k * (firstMoment μ - c)) :=
  rfl

/-- Local classical solution conditions at time `t` for the full-control mean-field continuity
equation with density `μ` and time derivative `dtμ`, including probability normalization, flux
derivative, far-field boundary vanishing, dominated time differentiation, and integrability for
integration by parts and Fubini symmetrization. -/
def IsMeanFieldFullControlSolAt (P : ℝ → ℝ → ℝ) (k c : ℝ) (μ dtμ : ℝ → ℝ → ℝ)
    (t : ℝ) : Prop :=
  (∀ x, 0 ≤ μ t x) ∧ (∫ x : ℝ, μ t x = 1) ∧ Integrable (μ t) ∧
  (∀ x : ℝ, HasDerivAt (fun y ↦ mfFullFlux P k c (μ t) y) (-(dtμ t x)) x) ∧
  Tendsto (fun x ↦ (x - c) ^ 2 * mfFullFlux P k c (μ t) x) atBot (nhds 0) ∧
  Tendsto (fun x ↦ (x - c) ^ 2 * mfFullFlux P k c (μ t) x) atTop (nhds 0) ∧
  (∃ ε > 0,
    (∀ s ∈ ball t ε, AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * μ s x) volume) ∧
    Integrable (fun x ↦ (x - c) ^ 2 * μ t x) ∧
    AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * dtμ t x) volume ∧
    (∃ g : ℝ → ℝ, Integrable g ∧ ∀ x : ℝ, ∀ s ∈ ball t ε, |(x - c) ^ 2 * dtμ s x| ≤ g x) ∧
    (∀ x : ℝ, ∀ s ∈ ball t ε, HasDerivAt (fun r ↦ μ r x) (dtμ s x) s)) ∧
  Integrable (fun x ↦ (x - c) ^ 2 * dtμ t x) ∧
  Integrable (fun x ↦ (x - c) * mfFullFlux P k c (μ t) x) ∧
  Integrable (fun x ↦ x * μ t x) ∧
  Integrable (Function.uncurry fun x y : ℝ ↦ (x - c) * P x y * (y - x) * μ t x * μ t y) ∧
  Integrable (Function.uncurry fun x y : ℝ ↦ P x y * (y - x) ^ 2 * μ t x * μ t y)

/-- Definitional equality for `IsMeanFieldFullControlSolAt`. -/
theorem isMeanFieldFullControlSolAt_def (P : ℝ → ℝ → ℝ) (k c : ℝ) (μ dtμ : ℝ → ℝ → ℝ)
    (t : ℝ) :
    IsMeanFieldFullControlSolAt P k c μ dtμ t =
      ((∀ x, 0 ≤ μ t x) ∧ (∫ x : ℝ, μ t x = 1) ∧ Integrable (μ t) ∧
      (∀ x : ℝ, HasDerivAt (fun y ↦ mfFullFlux P k c (μ t) y) (-(dtμ t x)) x) ∧
      Tendsto (fun x ↦ (x - c) ^ 2 * mfFullFlux P k c (μ t) x) atBot (nhds 0) ∧
      Tendsto (fun x ↦ (x - c) ^ 2 * mfFullFlux P k c (μ t) x) atTop (nhds 0) ∧
      (∃ ε > 0,
        (∀ s ∈ ball t ε, AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * μ s x) volume) ∧
        Integrable (fun x ↦ (x - c) ^ 2 * μ t x) ∧
        AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * dtμ t x) volume ∧
        (∃ g : ℝ → ℝ, Integrable g ∧ ∀ x : ℝ, ∀ s ∈ ball t ε, |(x - c) ^ 2 * dtμ s x| ≤ g x) ∧
        (∀ x : ℝ, ∀ s ∈ ball t ε, HasDerivAt (fun r ↦ μ r x) (dtμ s x) s)) ∧
      Integrable (fun x ↦ (x - c) ^ 2 * dtμ t x) ∧
      Integrable (fun x ↦ (x - c) * mfFullFlux P k c (μ t) x) ∧
      Integrable (fun x ↦ x * μ t x) ∧
      Integrable (Function.uncurry fun x y : ℝ ↦ (x - c) * P x y * (y - x) * μ t x * μ t y) ∧
      Integrable (Function.uncurry fun x y : ℝ ↦ P x y * (y - x) ^ 2 * μ t x * μ t y)) := rfl

/-- The hybrid mean-field follower transport flux combining follower-follower nonlocal interaction
with follower-leader discrete interaction. -/
def lfFollowerFlux (P : ℝ → ℝ → ℝ) {α : Type*} (JL : Finset α) (ωL : ℝ) (ν : ℝ → ℝ)
    (xL : α → ℝ) (x : ℝ) : ℝ :=
  ν x * (nonlocalOp P ν x + ωL * ∑ j ∈ JL, P x (xL j) * (xL j - x))

/-- Definitional equality for `lfFollowerFlux`. -/
theorem lfFollowerFlux_def (P : ℝ → ℝ → ℝ) {α : Type*} (JL : Finset α) (ωL : ℝ) (ν : ℝ → ℝ)
    (xL : α → ℝ) (x : ℝ) :
    lfFollowerFlux P JL ωL ν xL x =
      ν x * (nonlocalOp P ν x + ωL * ∑ j ∈ JL, P x (xL j) * (xL j - x)) :=
  rfl

/-- Local classical solution conditions at time `t` for the hybrid leader-follower system
(mean-field follower density `ν` with time derivative `dtν` and microscopic leaders `xL`),
including total follower mass `ρF`, continuity PDE, boundary vanishing, dominated time
differentiation, integration-by-parts/Fubini integrability, and the controlled leader ODE. -/
def IsLeaderFollowerMFSolAt (P : ℝ → ℝ → ℝ) {α : Type*} (JL : Finset α)
    (ρF ωL k c : ℝ) (ν dtν : ℝ → ℝ → ℝ) (xL : ℝ → α → ℝ) (t : ℝ) : Prop :=
  (∀ x, 0 ≤ ν t x) ∧ (∫ x : ℝ, ν t x = ρF) ∧ Integrable (ν t) ∧
  (∀ x : ℝ, HasDerivAt (fun y ↦ lfFollowerFlux P JL ωL (ν t) (xL t) y) (-(dtν t x)) x) ∧
  Tendsto (fun x ↦ (x - c) ^ 2 * lfFollowerFlux P JL ωL (ν t) (xL t) x) atBot (nhds 0) ∧
  Tendsto (fun x ↦ (x - c) ^ 2 * lfFollowerFlux P JL ωL (ν t) (xL t) x) atTop (nhds 0) ∧
  (∃ ε > 0,
    (∀ s ∈ ball t ε, AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * ν s x) volume) ∧
    Integrable (fun x ↦ (x - c) ^ 2 * ν t x) ∧
    AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * dtν t x) volume ∧
    (∃ g : ℝ → ℝ, Integrable g ∧ ∀ x : ℝ, ∀ s ∈ ball t ε, |(x - c) ^ 2 * dtν s x| ≤ g x) ∧
    (∀ x : ℝ, ∀ s ∈ ball t ε, HasDerivAt (fun r ↦ ν r x) (dtν s x) s)) ∧
  Integrable (fun x ↦ (x - c) ^ 2 * dtν t x) ∧
  Integrable (fun x ↦ (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x) ∧
  Integrable (fun x ↦ x * ν t x) ∧
  Integrable (Function.uncurry fun x y : ℝ ↦ (x - c) * P x y * (y - x) * ν t x * ν t y) ∧
  Integrable (Function.uncurry fun x y : ℝ ↦ P x y * (y - x) ^ 2 * ν t x * ν t y) ∧
  (∀ i ∈ JL, HasDerivAt (fun s ↦ xL s i)
    ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
      ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
      k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c))) t) ∧
  (∀ i ∈ JL, Integrable (fun y : ℝ ↦ P (xL t i) y * (y - xL t i) * ν t y))

/-- Definitional equality for `IsLeaderFollowerMFSolAt`. -/
theorem isLeaderFollowerMFSolAt_def (P : ℝ → ℝ → ℝ) {α : Type*} (JL : Finset α)
    (ρF ωL k c : ℝ) (ν dtν : ℝ → ℝ → ℝ) (xL : ℝ → α → ℝ) (t : ℝ) :
    IsLeaderFollowerMFSolAt P JL ρF ωL k c ν dtν xL t =
      ((∀ x, 0 ≤ ν t x) ∧ (∫ x : ℝ, ν t x = ρF) ∧ Integrable (ν t) ∧
      (∀ x : ℝ, HasDerivAt (fun y ↦ lfFollowerFlux P JL ωL (ν t) (xL t) y) (-(dtν t x)) x) ∧
      Tendsto (fun x ↦ (x - c) ^ 2 * lfFollowerFlux P JL ωL (ν t) (xL t) x) atBot (nhds 0) ∧
      Tendsto (fun x ↦ (x - c) ^ 2 * lfFollowerFlux P JL ωL (ν t) (xL t) x) atTop (nhds 0) ∧
      (∃ ε > 0,
        (∀ s ∈ ball t ε, AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * ν s x) volume) ∧
        Integrable (fun x ↦ (x - c) ^ 2 * ν t x) ∧
        AEStronglyMeasurable (fun x ↦ (x - c) ^ 2 * dtν t x) volume ∧
        (∃ g : ℝ → ℝ, Integrable g ∧ ∀ x : ℝ, ∀ s ∈ ball t ε, |(x - c) ^ 2 * dtν s x| ≤ g x) ∧
        (∀ x : ℝ, ∀ s ∈ ball t ε, HasDerivAt (fun r ↦ ν r x) (dtν s x) s)) ∧
      Integrable (fun x ↦ (x - c) ^ 2 * dtν t x) ∧
      Integrable (fun x ↦ (x - c) * lfFollowerFlux P JL ωL (ν t) (xL t) x) ∧
      Integrable (fun x ↦ x * ν t x) ∧
      Integrable (Function.uncurry fun x y : ℝ ↦ (x - c) * P x y * (y - x) * ν t x * ν t y) ∧
      Integrable (Function.uncurry fun x y : ℝ ↦ P x y * (y - x) ^ 2 * ν t x * ν t y) ∧
      (∀ i ∈ JL, HasDerivAt (fun s ↦ xL s i)
        ((∫ y : ℝ, P (xL t i) y * (y - xL t i) * ν t y) +
          ωL * ∑ j ∈ JL, P (xL t i) (xL t j) * (xL t j - xL t i) +
          k * (firstMoment (ν t) - ρF * c + ωL * ∑ j ∈ JL, (xL t j - c))) t) ∧
      (∀ i ∈ JL, Integrable (fun y : ℝ ↦ P (xL t i) y * (y - xL t i) * ν t y))) := rfl

end ContinuityEquations

end Papers.arxiv_2503_14113
