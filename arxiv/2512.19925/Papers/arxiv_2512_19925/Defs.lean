module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
   Calculations", arXiv:2512.19925v2, https://arxiv.org/abs/2512.19925v2, DOI:
   https://doi.org/10.1080/23324309.2026.2638248. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.IntervalMesh1D
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Carriers and Definitions for `arXiv:2512.19925v2`

Shared domain structures, canonical `PaperLib` carrier aliases, discrete/continuous problem
specifications, and solution predicates for the formalization of Caleb A. Shaw and Dmitriy Y.
Anistratov, *Hybrid Weight Window Method for Global Time-Dependent Monte Carlo Particle Transport
Calculations* (`arXiv:2512.19925v2`, DOI: `10.1080/23324309.2026.2638248`), all scoped inside
`namespace Papers.arxiv_2512_19925`.

## Canonical `PaperLib` Carriers Reused

* `NumericalAnalysis.FiniteVolume.IntervalMesh1D` (`SpatialMesh`) and
  `NumericalAnalysis.FiniteVolume.halfCellAvg` (`halfCellSigmaT`): primal 1D finite-volume
  interval mesh and width-weighted dual half-cell averages.
* `NumericalAnalysis.thetaWeight` (`paperThetaWeight`): $\theta$-weighted time-level interpolation.
-/

public section

namespace Papers.arxiv_2512_19925

open MeasureTheory
open scoped BigOperators Matrix Topology Interval

/-! ### Section 2: Weight Window Parameters and Splitting/Rouletting Rules -/

/-- Maximum scalar flux across all `I` spatial cells. -/
@[expose] noncomputable def wwMaxFlux {I : ℕ} [NeZero I] (φ : Fin I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty φ

/-- Standard (unmodified) Cooper–Larsen weight window center
`ww_i^n = \tilde{\phi}_i^n / \max_j \tilde{\phi}_j^n` (Section 2, lines 134–136 of
`arXiv:2512.19925v2`). -/
@[expose] noncomputable def wwCenterStandard {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (i : Fin I) : ℝ :=
  φ i / wwMaxFlux φ

/-- Modified weight window center in cell `i` (`\eqref{ww-center}`, Section 2, lines 162–165 of
`arXiv:2512.19925v2`), rescaling the normalized approximate scalar flux to `[εMin, 1]`. -/
@[expose] noncomputable def wwCenter {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (εMin : ℝ) (i : Fin I) :
    ℝ :=
  (φ i / wwMaxFlux φ) * (1 - εMin) + εMin

/-- Weight window ceiling `w * ρ`. -/
@[expose] def wwCeiling (w ρ : ℝ) : ℝ := w * ρ

/-- Weight window floor `w / ρ`. -/
@[expose] noncomputable def wwFloor (w ρ : ℝ) : ℝ := w / ρ

theorem wwMaxFlux_def {I : ℕ} [NeZero I] (φ : Fin I → ℝ) :
    wwMaxFlux φ = Finset.univ.sup' Finset.univ_nonempty φ := rfl

theorem wwCenterStandard_def {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (i : Fin I) :
    wwCenterStandard φ i = φ i / wwMaxFlux φ := rfl

theorem wwCenter_def {I : ℕ} [NeZero I] (φ : Fin I → ℝ) (εMin : ℝ) (i : Fin I) :
    wwCenter φ εMin i = (φ i / wwMaxFlux φ) * (1 - εMin) + εMin := rfl

theorem wwCeiling_def (w ρ : ℝ) : wwCeiling w ρ = w * ρ := rfl

theorem wwFloor_def (w ρ : ℝ) : wwFloor w ρ = w / ρ := rfl

/-- Number of daughter particles produced by splitting a particle of weight `wP` relative to
window center `wCenter`. -/
@[expose] noncomputable def splitCount (wP wCenter : ℝ) : ℕ :=
  Nat.ceil (wP / wCenter)

/-- Weight of each daughter particle after splitting into `splitCount wP wCenter` daughters. -/
@[expose] noncomputable def daughterWeight (wP wCenter : ℝ) : ℝ :=
  wP / (splitCount wP wCenter : ℝ)

/-- Survival probability when rouletting a particle of weight `wP` toward `wCenter`. -/
@[expose] noncomputable def rouletteSurvProb (wP wCenter : ℝ) : ℝ :=
  wP / wCenter

theorem splitCount_def (wP wCenter : ℝ) :
    splitCount wP wCenter = Nat.ceil (wP / wCenter) := rfl

theorem daughterWeight_def (wP wCenter : ℝ) :
    daughterWeight wP wCenter = wP / (splitCount wP wCenter : ℝ) := rfl

theorem rouletteSurvProb_def (wP wCenter : ℝ) :
    rouletteSurvProb wP wCenter = wP / wCenter := rfl

/-! ### Sections 1 & 3.1: Continuous 1D Slab Transport and LOSM System -/

/-- One-group, time-dependent neutron transport problem in 1D slab geometry `[0, X]` with
isotropic scattering and isotropic external source. -/
structure TransportProblem where
  /-- Particle speed `v`. -/
  v : ℝ
  /-- Spatial slab width `X`. -/
  X : ℝ
  /-- Total macroscopic cross section `\Sigma_t(x, t)`. -/
  sigmaT : ℝ → ℝ → ℝ
  /-- Scattering macroscopic cross section `\Sigma_s(x, t)`. -/
  sigmaS : ℝ → ℝ → ℝ
  /-- Fission macroscopic cross section `\Sigma_f(x, t)`. -/
  sigmaF : ℝ → ℝ → ℝ
  /-- Expected number of neutrons per fission `\nu_f(x, t)`. -/
  nuF : ℝ → ℝ → ℝ
  /-- Isotropic external source `q(x, t)`. -/
  q : ℝ → ℝ → ℝ
  /-- Incoming angular flux `\psi_L(\mu, t)` at the left boundary `x = 0` (`\mu > 0`). -/
  psiL : ℝ → ℝ → ℝ
  /-- Incoming angular flux `\psi_R(\mu, t)` at the right boundary `x = X` (`\mu < 0`). -/
  psiR : ℝ → ℝ → ℝ
  /-- Initial angular flux `\psi^{\mathrm{ini}}(x, \mu)` at `t = 0`. -/
  psiIni : ℝ → ℝ → ℝ

/-- Physical admissibility of a `TransportProblem`: positive particle speed and slab width, and
nonnegative cross sections, fission yield, and external source on `[0, X] \times [0, \infty)`. -/
structure IsAdmissible (P : TransportProblem) : Prop where
  /-- Particle speed is strictly positive. -/
  v_pos : 0 < P.v
  /-- Slab width is strictly positive. -/
  X_pos : 0 < P.X
  /-- Total cross section is nonnegative on `[0, X] \times [0, \infty)`. -/
  sigmaT_nonneg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t → 0 ≤ P.sigmaT x t
  /-- Scattering cross section is nonnegative on `[0, X] \times [0, \infty)`. -/
  sigmaS_nonneg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t → 0 ≤ P.sigmaS x t
  /-- Fission cross section is nonnegative on `[0, X] \times [0, \infty)`. -/
  sigmaF_nonneg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t → 0 ≤ P.sigmaF x t
  /-- Fission neutron yield is nonnegative on `[0, X] \times [0, \infty)`. -/
  nuF_nonneg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t → 0 ≤ P.nuF x t
  /-- External source is nonnegative on `[0, X] \times [0, \infty)`. -/
  q_nonneg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t → 0 ≤ P.q x t

/-- Scalar flux `\phi(x, t) = \int_{-1}^1 \psi(x, \mu, t)\, d\mu`. -/
@[expose] noncomputable def scalarFlux (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, ψ x μ t

theorem scalarFlux_def (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    scalarFlux ψ x t = ∫ μ in (-1 : ℝ)..1, ψ x μ t := rfl

/-- Particle current `J(x, t) = \int_{-1}^1 \mu \psi(x, \mu, t)\, d\mu`. -/
@[expose] noncomputable def current (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * ψ x μ t

theorem current_def (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    current ψ x t = ∫ μ in (-1 : ℝ)..1, μ * ψ x μ t := rfl

/-- Second-moment closure `F(x, t) = \int_{-1}^1 (1/3 - \mu^2)\psi(x, \mu, t)\, d\mu`. -/
@[expose] noncomputable def closureF (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ x μ t

theorem closureF_def (ψ : ℝ → ℝ → ℝ → ℝ) (x t : ℝ) :
    closureF ψ x t = ∫ μ in (-1 : ℝ)..1, (1 / 3 - μ ^ 2) * ψ x μ t := rfl

/-- Incoming partial current `J_L(t) = \int_0^1 \mu \psi_L(\mu, t)\, d\mu` at `x = 0`. -/
@[expose] noncomputable def halfCurrentLeft (ψL : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, μ * ψL μ t

theorem halfCurrentLeft_def (ψL : ℝ → ℝ → ℝ) (t : ℝ) :
    halfCurrentLeft ψL t = ∫ μ in (0 : ℝ)..1, μ * ψL μ t := rfl

/-- Incoming partial current `J_R(t) = \int_{-1}^0 \mu \psi_R(\mu, t)\, d\mu` at `x = X`. -/
@[expose] noncomputable def halfCurrentRight (ψR : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..0, μ * ψR μ t

theorem halfCurrentRight_def (ψR : ℝ → ℝ → ℝ) (t : ℝ) :
    halfCurrentRight ψR t = ∫ μ in (-1 : ℝ)..0, μ * ψR μ t := rfl

/-- Left boundary closure `P_L(t) = \int_{-1}^1 (1/2 - |\mu|)\psi(0, \mu, t)\, d\mu`. -/
@[expose] noncomputable def boundaryClosurePL (ψ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ 0 μ t

theorem boundaryClosurePL_def (ψ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    boundaryClosurePL ψ t = ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ 0 μ t := rfl

/-- Right boundary closure `P_R(t) = \int_{-1}^1 (1/2 - |\mu|)\psi(X, \mu, t)\, d\mu`. -/
@[expose] noncomputable def boundaryClosurePR (X : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ X μ t

theorem boundaryClosurePR_def (X : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    boundaryClosurePR X ψ t = ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ X μ t := rfl

/-- Initial scalar flux `\phi^{\mathrm{ini}}(x) = \int_{-1}^1 \psi^{\mathrm{ini}}(x, \mu)\, d\mu`.
-/
@[expose] noncomputable def phiIni (P : TransportProblem) (x : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, P.psiIni x μ

theorem phiIni_def (P : TransportProblem) (x : ℝ) :
    phiIni P x = ∫ μ in (-1 : ℝ)..1, P.psiIni x μ := rfl

/-- Initial particle current
`J^{\mathrm{ini}}(x) = \int_{-1}^1 \mu \psi^{\mathrm{ini}}(x, \mu)\, d\mu`. -/
@[expose] noncomputable def jIni (P : TransportProblem) (x : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * P.psiIni x μ

theorem jIni_def (P : TransportProblem) (x : ℝ) :
    jIni P x = ∫ μ in (-1 : ℝ)..1, μ * P.psiIni x μ := rfl

/-- Classical solution predicate for the continuous 1D slab neutron transport equation with
isotropic scattering and source, including local dominated differentiability bounds sufficient for
Leibniz differentiation under the angular integral over `\mu \in [-1, 1]`. -/
structure IsClassicalTransportSol (P : TransportProblem)
    (ψ ψ_t ψ_x : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Angular flux is interval integrable over `[-1, 1]` at each `(x, t) \in [0, X] \times
  [0, \infty)`. -/
  integrable : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    IntervalIntegrable (fun μ ↦ ψ x μ t) volume (-1) 1
  /-- Local time-differentiability and dominated integrability of `\partial_t \psi`. -/
  time_reg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    ∃ s ∈ 𝓝 t,
      (∀ τ ∈ s, AEStronglyMeasurable (fun μ ↦ ψ x μ τ) (volume.restrict (Ι (-1) 1))) ∧
      AEStronglyMeasurable (fun μ ↦ ψ_t x μ t) (volume.restrict (Ι (-1) 1)) ∧
      ∃ B : ℝ → ℝ, IntervalIntegrable B volume (-1) 1 ∧
        ∀ μ ∈ Set.Icc (-1) 1, ∀ τ ∈ s,
          ‖ψ_t x μ τ‖ ≤ B μ ∧ HasDerivAt (fun r ↦ ψ x μ r) (ψ_t x μ τ) τ
  /-- Local spatial differentiability and dominated integrability of `\partial_x \psi`. -/
  space_reg : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    ∃ u ∈ 𝓝 x,
      (∀ y ∈ u, AEStronglyMeasurable (fun μ ↦ ψ y μ t) (volume.restrict (Ι (-1) 1))) ∧
      AEStronglyMeasurable (fun μ ↦ ψ_x x μ t) (volume.restrict (Ι (-1) 1)) ∧
      ∃ B : ℝ → ℝ, IntervalIntegrable B volume (-1) 1 ∧
        ∀ μ ∈ Set.Icc (-1) 1, ∀ y ∈ u,
          ‖ψ_x y μ t‖ ≤ B μ ∧ HasDerivAt (fun z ↦ ψ z μ t) (ψ_x y μ t) y
  /-- Pointwise transport PDE on `[0, X] \times [-1, 1] \times [0, \infty)`. -/
  pde : ∀ x ∈ Set.Icc 0 P.X, ∀ μ ∈ Set.Icc (-1) 1, ∀ t, 0 ≤ t →
    (1 / P.v) * ψ_t x μ t + μ * ψ_x x μ t + P.sigmaT x t * ψ x μ t =
      (1 / 2) * ((P.sigmaS x t + P.nuF x t * P.sigmaF x t) * scalarFlux ψ x t + P.q x t)
  /-- Incoming left boundary condition at `x = 0` for `0 < \mu \le 1`. -/
  bc_left : ∀ μ ∈ Set.Ioc 0 1, ∀ t, 0 ≤ t → ψ 0 μ t = P.psiL μ t
  /-- Incoming right boundary condition at `x = X` for `-1 \le \mu < 0`. -/
  bc_right : ∀ μ ∈ Set.Ico (-1) 0, ∀ t, 0 ≤ t → ψ P.X μ t = P.psiR μ t
  /-- Initial condition at `t = 0`. -/
  ic : ∀ x ∈ Set.Icc 0 P.X, ∀ μ ∈ Set.Icc (-1) 1, ψ x μ 0 = P.psiIni x μ

/-- Classical solution predicate for the continuous LOSM system (`\phi`, `J`) with closures
`F`, `P_L`, `P_R`, including the repaired right-boundary condition in terms of `\phi(X, t)`. -/
structure IsClassicalLOSMSol (P : TransportProblem) (F : ℝ → ℝ → ℝ) (PL PR : ℝ → ℝ)
    (φ φ_t φ_x J J_t J_x : ℝ → ℝ → ℝ) : Prop where
  /-- `\phi` is differentiable in `t` with derivative `\phi_t` on `[0, X] \times [0, \infty)`. -/
  phi_hasDerivAt_t : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    HasDerivAt (fun s ↦ φ x s) (φ_t x t) t
  /-- `\phi` is differentiable in `x` with derivative `\phi_x` on `[0, X] \times [0, \infty)`. -/
  phi_hasDerivAt_x : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    HasDerivAt (fun y ↦ φ y t) (φ_x x t) x
  /-- `J` is differentiable in `t` with derivative `J_t` on `[0, X] \times [0, \infty)`. -/
  j_hasDerivAt_t : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    HasDerivAt (fun s ↦ J x s) (J_t x t) t
  /-- `J` is differentiable in `x` with derivative `J_x` on `[0, X] \times [0, \infty)`. -/
  j_hasDerivAt_x : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    HasDerivAt (fun y ↦ J y t) (J_x x t) x
  /-- Closure `F` is differentiable in `x` on `[0, X] \times [0, \infty)`. -/
  F_differentiableAt_x : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    DifferentiableAt ℝ (fun y ↦ F y t) x
  /-- Zeroth-moment balance equation on `[0, X] \times [0, \infty)`. -/
  balance : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    (1 / P.v) * φ_t x t + J_x x t +
      (P.sigmaT x t - P.sigmaS x t - P.nuF x t * P.sigmaF x t) * φ x t = P.q x t
  /-- First-moment equation on `[0, X] \times [0, \infty)`. -/
  moment : ∀ x ∈ Set.Icc 0 P.X, ∀ t, 0 ≤ t →
    (1 / P.v) * J_t x t + (1 / 3) * φ_x x t + P.sigmaT x t * J x t =
      deriv (fun y ↦ F y t) x
  /-- Left LOSM boundary condition at `x = 0`. -/
  bc_left : ∀ t, 0 ≤ t →
    J 0 t = -(1 / 2) * φ 0 t + 2 * halfCurrentLeft P.psiL t + PL t
  /-- Repaired right LOSM boundary condition at `x = X`. -/
  bc_right : ∀ t, 0 ≤ t →
    J P.X t = (1 / 2) * φ P.X t + 2 * halfCurrentRight P.psiR t - PR t
  /-- Initial scalar flux condition at `t = 0`. -/
  ic_phi : ∀ x ∈ Set.Icc 0 P.X, φ x 0 = phiIni P x
  /-- Initial current condition at `t = 0`. -/
  ic_j : ∀ x ∈ Set.Icc 0 P.X, J x 0 = jIni P x

/-- Divergence-form reduced spatial LOSM differential operator `L u = -(D u')' + \sigma u`,
where `dDu'` denotes the spatial derivative `(D u')'`. -/
@[expose] def losmSpatialOp (σ dDu' u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dDu' x + σ x * u x

theorem losmSpatialOp_def (σ dDu' u : ℝ → ℝ) (x : ℝ) :
    losmSpatialOp σ dDu' u x = -dDu' x + σ x * u x := rfl

/-! ### Sections 3.1–3.2: Space-Time Discretization and Discrete HLOSM Systems -/

/-- Canonical 1D spatial finite-volume mesh alias backed by
`NumericalAnalysis.FiniteVolume.IntervalMesh1D`. -/
abbrev SpatialMesh (I : ℕ) [NeZero I] :=
  NumericalAnalysis.FiniteVolume.IntervalMesh1D I

/-- $\theta$-weighted combination `θ • b + (1 - θ) • a` interpolating between time level `n - 1`
(`a`) and time level `n` (`b`), backed by `NumericalAnalysis.thetaWeight (2 * θ - 1) a b`. -/
noncomputable def paperThetaWeight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (a b : E) : E :=
  NumericalAnalysis.thetaWeight (2 * θ - 1) a b

theorem paperThetaWeight_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ : ℝ) (a b : E) :
    paperThetaWeight θ a b = θ • b + (1 - θ) • a := by
  rw [paperThetaWeight, NumericalAnalysis.thetaWeight_def]
  have h1 : (1 + (2 * θ - 1)) / 2 = θ := by ring
  have h2 : (1 - (2 * θ - 1)) / 2 = 1 - θ := by ring
  rw [h1, h2]

/-- Predicate asserting that spatial profiles at time levels `n - 1` (`*Prev`) and `n` (`*Curr`)
satisfy the $\theta$-weighted semi-discrete LOSM balance and first-moment equations on `S`. -/
structure IsThetaSemiDiscreteLOSM (S : Set ℝ) (v dt θ : ℝ)
    (σtPrev σtCurr σsPrev σsCurr σfPrev σfCurr νfPrev νfCurr qPrev qCurr : ℝ → ℝ)
    (φPrev φCurr JPrev JCurr JxPrev JxCurr φxPrev φxCurr FxPrev FxCurr : ℝ → ℝ) : Prop where
  /-- $\theta$-weighted zeroth-moment balance equation on `S`. -/
  balance : ∀ x ∈ S, (1 / (v * dt)) * (φCurr x - φPrev x) +
      θ * (JxCurr x + (σtCurr x - σsCurr x - νfCurr x * σfCurr x) * φCurr x) =
    θ * qCurr x + (θ - 1) *
      (JxPrev x + (σtPrev x - σsPrev x - νfPrev x * σfPrev x) * φPrev x - qPrev x)
  /-- $\theta$-weighted first-moment equation on `S`. -/
  moment : ∀ x ∈ S, (1 / (v * dt)) * (JCurr x - JPrev x) +
      θ * ((1 / 3) * φxCurr x + σtCurr x * JCurr x) =
    θ * FxCurr x + (θ - 1) * ((1 / 3) * φxPrev x + σtPrev x * JPrev x - FxPrev x)

/-- Repaired half-cell total cross section `\hat{\Sigma}_{t,i}` around node `i : Fin (I + 1)`,
backed by `NumericalAnalysis.FiniteVolume.halfCellAvg`. -/
noncomputable def halfCellSigmaT {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) : ℝ :=
  NumericalAnalysis.FiniteVolume.halfCellAvg m σt i

theorem halfCellSigmaT_def {I : ℕ} [NeZero I] (m : SpatialMesh I)
    (σt : Fin I → ℝ) (i : Fin (I + 1)) :
    halfCellSigmaT m σt i =
      (NumericalAnalysis.FiniteVolume.rightCellCoeff σt i * m.rightCellWidth i +
        NumericalAnalysis.FiniteVolume.leftCellCoeff σt i * m.leftCellWidth i) /
        (m.rightCellWidth i + m.leftCellWidth i) :=
  NumericalAnalysis.FiniteVolume.halfCellAvg_def m σt i

/-- Parameters defining one time step `n` of the fully implicit discrete HLOSM system on a
1D spatial mesh of `I` cells (`I ≥ 1`). -/
structure DiscreteHLOSMParams (I : ℕ) [NeZero I] where
  /-- Spatial finite-volume mesh. -/
  mesh : SpatialMesh I
  /-- Particle speed `v > 0`. -/
  v : ℝ
  /-- Time step size `\Delta t^n > 0`. -/
  dt : ℝ
  /-- Implicitness weight `\theta > 0` (`1` for Backward Euler, `1/2` for Crank–Nicolson). -/
  θ : ℝ
  /-- Cell total cross sections at time `n - 1`. -/
  sigmaTPrev : Fin I → ℝ
  /-- Cell total cross sections at time `n`. -/
  sigmaTCurr : Fin I → ℝ
  /-- Cell scattering cross sections at time `n - 1`. -/
  sigmaSPrev : Fin I → ℝ
  /-- Cell scattering cross sections at time `n`. -/
  sigmaSCurr : Fin I → ℝ
  /-- Cell fission cross sections at time `n - 1`. -/
  sigmaFPrev : Fin I → ℝ
  /-- Cell fission cross sections at time `n`. -/
  sigmaFCurr : Fin I → ℝ
  /-- Mean fission multiplicities at time `n - 1`. -/
  nuFPrev : Fin I → ℝ
  /-- Mean fission multiplicities at time `n`. -/
  nuFCurr : Fin I → ℝ
  /-- Cell-integrated external sources `q_k = \int_{x_{k-1}}^{x_k} Q\,dx` at time `n - 1`. -/
  qPrev : Fin I → ℝ
  /-- Cell-integrated external sources `q_k = \int_{x_{k-1}}^{x_k} Q\,dx` at time `n`. -/
  qCurr : Fin I → ℝ
  /-- Scalar flux data `\{\phi_i^{n-1}\}_{i=0}^{I+1}` from the previous time layer. -/
  phiPrev : Fin (I + 2) → ℝ
  /-- Edge current data `\{J_i^{n-1}\}_{i=0}^I` from the previous time layer. -/
  jPrev : Fin (I + 1) → ℝ
  /-- Second-moment closure grid `F^{n-1}` on `Fin (I + 2)`. -/
  fPrev : Fin (I + 2) → ℝ
  /-- Second-moment closure grid `F^n` on `Fin (I + 2)`. -/
  fCurr : Fin (I + 2) → ℝ
  /-- Incoming left boundary partial current `J_L^{n-1}`. -/
  jLPrev : ℝ
  /-- Incoming left boundary partial current `J_L^n`. -/
  jLCurr : ℝ
  /-- Incoming right boundary partial current `J_R^{n-1}`. -/
  jRPrev : ℝ
  /-- Incoming right boundary partial current `J_R^n`. -/
  jRCurr : ℝ
  /-- Left boundary closure `P_L^n`. -/
  pLCurr : ℝ
  /-- Right boundary closure `P_R^n`. -/
  pRCurr : ℝ

/-- Admissibility conditions guaranteeing positive-definite and $M$-matrix solvability of a
discrete HLOSM step: positive speed, step size, implicitness `\theta > 0`, nonnegative total
cross sections, and positive diagonal balance factor `1/(v\Delta t) + \theta(\Sigma_t - \Sigma_s -
\nu_f\Sigma_f) > 0`. -/
def DiscreteHLOSMParams.IsAdmissible {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I) : Prop :=
  0 < P.v ∧ 0 < P.dt ∧ 0 < P.θ ∧ (∀ k, 0 ≤ P.sigmaTCurr k) ∧
    ∀ k, 0 < 1 / (P.v * P.dt) + P.θ * (P.sigmaTCurr k - P.sigmaSCurr k -
      P.nuFCurr k * P.sigmaFCurr k)

theorem DiscreteHLOSMParams.isAdmissible_def {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I) :
    P.IsAdmissible ↔ 0 < P.v ∧ 0 < P.dt ∧ 0 < P.θ ∧ (∀ k, 0 ≤ P.sigmaTCurr k) ∧
      ∀ k, 0 < 1 / (P.v * P.dt) + P.θ * (P.sigmaTCurr k - P.sigmaSCurr k -
        P.nuFCurr k * P.sigmaFCurr k) := Iff.rfl

/-- Repaired fully implicit discrete HLOSM solution predicate (`\eqref{losm-0}`, repaired
`\eqref{losm-1}`, and `\eqref{losm-disc-bc}`). -/
structure IsDiscreteHLOSMSol {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I)
    (φ : Fin (I + 2) → ℝ) (J : Fin (I + 1) → ℝ) : Prop where
  /-- Cell balance equation (`\eqref{losm-0}`) for `k : Fin I`. -/
  balance : ∀ k : Fin I,
    (1 / (P.v * P.dt)) * (φ (NumericalAnalysis.FiniteVolume.cellExtIdx k) -
        P.phiPrev (NumericalAnalysis.FiniteVolume.cellExtIdx k)) * P.mesh.cellWidth k +
      P.θ * ((J k.succ - J k.castSucc) +
        (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k) *
          P.mesh.cellWidth k * φ (NumericalAnalysis.FiniteVolume.cellExtIdx k)) =
    P.θ * P.qCurr k + (P.θ - 1) *
      ((P.jPrev k.succ - P.jPrev k.castSucc) +
        (P.sigmaTPrev k - P.sigmaSPrev k - P.nuFPrev k * P.sigmaFPrev k) *
          P.mesh.cellWidth k *
          P.phiPrev (NumericalAnalysis.FiniteVolume.cellExtIdx k) - P.qPrev k)
  /-- Repaired half-cell first-moment equation (`\eqref{losm-1}`) for `i : Fin (I + 1)`. -/
  moment : ∀ i : Fin (I + 1),
    (1 / (P.v * P.dt)) * (J i - P.jPrev i) * P.mesh.halfCellWidth i +
      P.θ * ((1 / 3) * (φ i.succ - φ i.castSucc) +
        halfCellSigmaT P.mesh P.sigmaTCurr i * P.mesh.halfCellWidth i * J i) =
    P.θ * (P.fCurr i.succ - P.fCurr i.castSucc) + (P.θ - 1) *
      ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
        halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
        P.fPrev i.succ + P.fPrev i.castSucc)
  /-- Left discrete boundary condition at `x_0`. -/
  bc_left : J 0 = -(1 / 2) * φ 0 + 2 * P.jLCurr + P.pLCurr
  /-- Right discrete boundary condition at `x_I`. -/
  bc_right : J (Fin.last I) = (1 / 2) * φ (Fin.last (I + 1)) + 2 * P.jRCurr - P.pRCurr

/-- Repaired semi-implicit discrete HLOSM solution predicate (`\eqref{losm-disc-semi}`), using
previous-step closures `(F^{n-1}, P_L^{n-1}, P_R^{n-1})` at the beginning of step `n`. -/
structure IsSemiImplicitHLOSMSol {I : ℕ} [NeZero I] (P : DiscreteHLOSMParams I)
    (pLPrev pRPrev : ℝ) (φ : Fin (I + 2) → ℝ) (J : Fin (I + 1) → ℝ) : Prop where
  /-- Cell balance equation (`\eqref{losm-0}`) for `k : Fin I`. -/
  balance : ∀ k : Fin I,
    (1 / (P.v * P.dt)) * (φ (NumericalAnalysis.FiniteVolume.cellExtIdx k) -
        P.phiPrev (NumericalAnalysis.FiniteVolume.cellExtIdx k)) * P.mesh.cellWidth k +
      P.θ * ((J k.succ - J k.castSucc) +
        (P.sigmaTCurr k - P.sigmaSCurr k - P.nuFCurr k * P.sigmaFCurr k) *
          P.mesh.cellWidth k * φ (NumericalAnalysis.FiniteVolume.cellExtIdx k)) =
    P.θ * P.qCurr k + (P.θ - 1) *
      ((P.jPrev k.succ - P.jPrev k.castSucc) +
        (P.sigmaTPrev k - P.sigmaSPrev k - P.nuFPrev k * P.sigmaFPrev k) *
          P.mesh.cellWidth k *
          P.phiPrev (NumericalAnalysis.FiniteVolume.cellExtIdx k) - P.qPrev k)
  /-- Semi-implicit first-moment equation (`\eqref{losm-1-semi}`) for `i : Fin (I + 1)`. -/
  moment : ∀ i : Fin (I + 1),
    (1 / (P.v * P.dt)) * (J i - P.jPrev i) * P.mesh.halfCellWidth i +
      P.θ * ((1 / 3) * (φ i.succ - φ i.castSucc) +
        halfCellSigmaT P.mesh P.sigmaTCurr i * P.mesh.halfCellWidth i * J i) =
    P.θ * (P.fPrev i.succ - P.fPrev i.castSucc) + (P.θ - 1) *
      ((1 / 3) * (P.phiPrev i.succ - P.phiPrev i.castSucc) +
        halfCellSigmaT P.mesh P.sigmaTPrev i * P.mesh.halfCellWidth i * P.jPrev i -
        P.fPrev i.succ + P.fPrev i.castSucc)
  /-- Semi-implicit left boundary condition at `x_0`. -/
  bc_left : J 0 = -(1 / 2) * φ 0 + 2 * P.jLCurr + pLPrev
  /-- Semi-implicit right boundary condition at `x_I`. -/
  bc_right : J (Fin.last I) = (1 / 2) * φ (Fin.last (I + 1)) + 2 * P.jRCurr - pRPrev

end Papers.arxiv_2512_19925
