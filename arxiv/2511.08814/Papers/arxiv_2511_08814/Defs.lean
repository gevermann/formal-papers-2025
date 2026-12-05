module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "Kinetic Theory and the
   Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar
   Equation via the Vlasov--Poisson Formalism", arXiv:2511.08814 (v1),
   https://arxiv.org/abs/2511.08814v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Core Definitions and 3D Gaussian Momentum Integrals

Defines the phase-space distribution observables, non-relativistic Vlasov--Poisson system,
Maxwell--Boltzmann ansatz, Boltzmann entropy, Massieu functional, and 3D Gaussian momentum
integrals for `arXiv:2511.08814v1` (`ISOTHERMALFINAL.tex`, Definitions 3.1 and 3.2).
-/

open MeasureTheory Real Set

namespace Papers.arxiv_2511_08814

public section

/-! ### Phase Space, Distribution Function, and Macroscopic Observables (Definition 3.1) -/

/-- Single-particle Hamiltonian energy `E(x, p) = ‖p‖^2 / (2m) + m Φ(x)`. -/
noncomputable def singleParticleEnergy (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + m * Φ x

theorem singleParticleEnergy_def (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    singleParticleEnergy m Φ = fun x p ↦ ‖p‖ ^ 2 / (2 * m) + m * Φ x := by rfl

@[simp]
theorem singleParticleEnergy_apply (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    singleParticleEnergy m Φ x p = ‖p‖ ^ 2 / (2 * m) + m * Φ x := by rfl

/-- Stationary Maxwell--Boltzmann distribution `F_E(x, p) = A exp(-β E(x, p))`. -/
noncomputable def maxwellBoltzmann (A β m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A * Real.exp (-β * singleParticleEnergy m Φ x p)

theorem maxwellBoltzmann_def (A β m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    maxwellBoltzmann A β m Φ =
      fun x p ↦ A * Real.exp (-β * singleParticleEnergy m Φ x p) := by rfl

@[simp]
theorem maxwellBoltzmann_apply (A β m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann A β m Φ x p = A * Real.exp (-β * singleParticleEnergy m Φ x p) := by rfl

/-- Admissible single-particle phase-space distribution on `Γ = Ω × ℝ^3`
(Definition 3.1, `ISOTHERMALFINAL.tex:618-632`). -/
def IsAdmissibleDistribution (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧
    (∀ x ∈ Ω, ∀ p, 0 ≤ F x p) ∧
    (∀ x ∈ frontier Ω, ∀ p, F x p = 0) ∧
    IntegrableOn (Function.uncurry F) (Ω ×ˢ Set.univ) volume

theorem isAdmissibleDistribution_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsAdmissibleDistribution Ω F ↔
      Measurable (Function.uncurry F) ∧
        (∀ x ∈ Ω, ∀ p, 0 ≤ F x p) ∧
        (∀ x ∈ frontier Ω, ∀ p, F x p = 0) ∧
        IntegrableOn (Function.uncurry F) (Ω ×ˢ Set.univ) volume := by rfl

/-- Total particle number `N = ∫_Γ F(x, p) d^3x d^3p` (Definition 3.1, eq. (3.2)). -/
noncomputable def particleNumber (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), F z.1 z.2

theorem particleNumber_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    particleNumber Ω F =
      ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), F z.1 z.2 := by rfl

/-- Total mass `M = ∫_Γ m F(x, p) d^3x d^3p` (Definition 3.1, eq. (3.1)). -/
noncomputable def totalMass (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), m * F z.1 z.2

theorem totalMass_def (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalMass m Ω F =
      ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), m * F z.1 z.2 := by rfl

/-- Total mass satisfies `M = m N` (Definition 3.1, `ISOTHERMALFINAL.tex:625`). -/
theorem totalMass_eq_mul_particleNumber (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalMass m Ω F = m * particleNumber Ω F := by
  simp only [totalMass_def, particleNumber_def, integral_const_mul]

/-- Spatial mass density `ρ(x) = ∫_{ℝ^3} m F(x, p) d^3p` (Definition 3.1, eq. (3.3)). -/
noncomputable def spatialMassDensity (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), m * F x p

theorem spatialMassDensity_def (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    spatialMassDensity m F = fun x ↦ ∫ p : EuclideanSpace ℝ (Fin 3), m * F x p := by rfl

@[simp]
theorem spatialMassDensity_apply (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialMassDensity m F x = ∫ p : EuclideanSpace ℝ (Fin 3), m * F x p := by rfl

/-- Spatial density when `F` is normalized as phase-space mass density
`ρ(x) = ∫_{ℝ^3} F(x, p) d^3p` (Lemma 3.8, eq. (3.44); Theorem 3.9, `ISOTHERMALFINAL.tex:1053`). -/
noncomputable def spatialPhaseDensity
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), F x p

theorem spatialPhaseDensity_def
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    spatialPhaseDensity F = fun x ↦ ∫ p : EuclideanSpace ℝ (Fin 3), F x p := by rfl

@[simp]
theorem spatialPhaseDensity_apply
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialPhaseDensity F x = ∫ p : EuclideanSpace ℝ (Fin 3), F x p := by rfl

theorem spatialMassDensity_eq_mul_spatialPhaseDensity (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialMassDensity m F x = m * spatialPhaseDensity F x := by
  simp only [spatialMassDensity_apply, spatialPhaseDensity_apply, integral_const_mul]

/-- Isotropic scalar pressure `P(x) = (1/3) ∫_{ℝ^3} (‖p‖^2 / m) F(x, p) d^3p`
(Definition 3.1, eq. (3.4)). -/
noncomputable def scalarPressure (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / m) * F x p

theorem scalarPressure_def (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    scalarPressure m F =
      fun x ↦ (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / m) * F x p := by rfl

@[simp]
theorem scalarPressure_apply (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    scalarPressure m F x =
      (1 / 3 : ℝ) * ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / m) * F x p := by rfl

/-- Local internal (kinetic) energy density `E(x) = ∫_{ℝ^3} (‖p‖^2 / (2m)) F(x, p) d^3p`
(§5.1, eq. (5.9)). -/
noncomputable def internalEnergyDensity (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / (2 * m)) * F x p

theorem internalEnergyDensity_def (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    internalEnergyDensity m F =
      fun x ↦ ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / (2 * m)) * F x p := by rfl

@[simp]
theorem internalEnergyDensity_apply (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    internalEnergyDensity m F x =
      ∫ p : EuclideanSpace ℝ (Fin 3), (‖p‖ ^ 2 / (2 * m)) * F x p := by rfl

/-- Total kinetic energy `⟨K⟩ = ∫_Γ (‖p‖^2 / (2m)) F(x, p) d^3x d^3p` (Lemma 5.2, Lemma 5.5). -/
noncomputable def meanKineticEnergy (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), (‖z.2‖ ^ 2 / (2 * m)) * F z.1 z.2

theorem meanKineticEnergy_def (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    meanKineticEnergy m Ω F =
      ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
        (‖z.2‖ ^ 2 / (2 * m)) * F z.1 z.2 := by rfl

/-- Gravitational potential energy `U = W = (1/2) ∫_Ω ρ(x) Φ(x) d^3x`. -/
noncomputable def gravitationalPotentialEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, ρ x * Φ x

theorem gravitationalPotentialEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    gravitationalPotentialEnergy Ω ρ Φ = (1 / 2 : ℝ) * ∫ x in Ω, ρ x * Φ x := by rfl

/-- Boltzmann entropy `H[F] = -k_B ∫_Γ F(x, p) log F(x, p) d^3x d^3p`
(Theorem 3.6, `ISOTHERMALFINAL.tex:770`). -/
noncomputable def boltzmannEntropy (kB : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  -kB * ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
    F z.1 z.2 * Real.log (F z.1 z.2)

theorem boltzmannEntropy_def (kB : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    boltzmannEntropy kB Ω F =
      -kB * ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
        F z.1 z.2 * Real.log (F z.1 z.2) := by rfl

/-- Single-particle energy functional `E[F] = ∫_Γ F(x, p) (‖p‖^2 / (2m) + m Φ(x)) d^3x d^3p`
(Theorem 3.6, `ISOTHERMALFINAL.tex:777`). -/
noncomputable def constrainedEnergy (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
    F z.1 z.2 * singleParticleEnergy m Φ z.1 z.2

theorem constrainedEnergy_def (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    constrainedEnergy m Ω Φ F =
      ∫ z in Ω ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
        F z.1 z.2 * singleParticleEnergy m Φ z.1 z.2 := by rfl

/-- Constrained Massieu functional `J[F] = H[F] - α (N[F] - N_0) - β (E[F] - E_0)`
(Theorem 3.6, `ISOTHERMALFINAL.tex:782`). -/
noncomputable def massieuFunctional (kB α β m N₀ E₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  boltzmannEntropy kB Ω F - α * (particleNumber Ω F - N₀) -
    β * (constrainedEnergy m Ω Φ F - E₀)

theorem massieuFunctional_def (kB α β m N₀ E₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    massieuFunctional kB α β m N₀ E₀ Ω Φ F =
      boltzmannEntropy kB Ω F - α * (particleNumber Ω F - N₀) -
        β * (constrainedEnergy m Ω Φ F - E₀) := by rfl

/-! ### Non-Relativistic Vlasov--Poisson System (Definition 3.2) -/

/-- Time-dependent non-relativistic Vlasov operator
`∂_t F + (p/m) · ∇_x F - m ∇_x Φ · ∇_p F` (Definition 3.2, eq. (3.7)). -/
noncomputable def vlasovOp (m : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun s ↦ F s x p) t +
    inner ℝ ((1 / m) • p) (gradient (fun y ↦ F t y p) x) -
    inner ℝ (m • gradient (Φ t) x) (gradient (fun q ↦ F t x q) p)

theorem vlasovOp_def (m : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    vlasovOp m Φ F = fun t x p ↦
      deriv (fun s ↦ F s x p) t +
        inner ℝ ((1 / m) • p) (gradient (fun y ↦ F t y p) x) -
        inner ℝ (m • gradient (Φ t) x) (gradient (fun q ↦ F t x q) p) := by rfl

@[simp]
theorem vlasovOp_apply (m : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    vlasovOp m Φ F t x p =
      deriv (fun s ↦ F s x p) t +
        inner ℝ ((1 / m) • p) (gradient (fun y ↦ F t y p) x) -
        inner ℝ (m • gradient (Φ t) x) (gradient (fun q ↦ F t x q) p) := by rfl

/-- Stationary Vlasov operator `(p/m) · ∇_x F - m ∇_x Φ · ∇_p F` (eq. (3.16)). -/
noncomputable def stationaryVlasovOp (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ ((1 / m) • p) (gradient (fun y ↦ F y p) x) -
    inner ℝ (m • gradient Φ x) (gradient (fun q ↦ F x q) p)

theorem stationaryVlasovOp_def (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    stationaryVlasovOp m Φ F = fun x p ↦
      inner ℝ ((1 / m) • p) (gradient (fun y ↦ F y p) x) -
        inner ℝ (m • gradient Φ x) (gradient (fun q ↦ F x q) p) := by rfl

@[simp]
theorem stationaryVlasovOp_apply (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    stationaryVlasovOp m Φ F x p =
      inner ℝ ((1 / m) • p) (gradient (fun y ↦ F y p) x) -
        inner ℝ (m • gradient Φ x) (gradient (fun q ↦ F x q) p) := by rfl

/-- A time-independent distribution reduces `vlasovOp` to `stationaryVlasovOp`. -/
theorem vlasovOp_timeIndependent (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin 3)) :
    vlasovOp m (fun _ ↦ Φ) (fun _ ↦ F) t x p = stationaryVlasovOp m Φ F x p := by
  simp only [vlasovOp_apply, stationaryVlasovOp_apply, deriv_const, zero_add]

/-- Component form of the stationary Vlasov operator (Definition 3.2, eq. (3.10)). -/
theorem stationaryVlasovOp_eq_sum (m : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x p : EuclideanSpace ℝ (Fin 3)) :
    stationaryVlasovOp m Φ F x p =
      ∑ i : Fin 3, (p.ofLp i / m) * (gradient (fun y ↦ F y p) x).ofLp i -
      ∑ i : Fin 3, m * (gradient Φ x).ofLp i * (gradient (fun q ↦ F x q) p).ofLp i := by
  simp only [stationaryVlasovOp_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

/-- Stationary Vlasov equation on `Ω × ℝ^3`. -/
def SatisfiesStationaryVlasov (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ p : EuclideanSpace ℝ (Fin 3), stationaryVlasovOp m Φ F x p = 0

theorem satisfiesStationaryVlasov_iff (m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesStationaryVlasov m Ω Φ F ↔
      ∀ x ∈ Ω, ∀ p : EuclideanSpace ℝ (Fin 3), stationaryVlasovOp m Φ F x p = 0 := by rfl

/-- Newtonian Poisson equation `Δ Φ = 4 π G ρ` on `Ω` (Definition 3.2, eq. (3.8)). -/
def SatisfiesPoisson (G : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ Ω, Laplacian.laplacian Φ x = 4 * Real.pi * G * ρ x

theorem satisfiesPoisson_iff (G : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesPoisson G Ω ρ Φ ↔
      ∀ x ∈ Ω, Laplacian.laplacian Φ x = 4 * Real.pi * G * ρ x := by rfl

/-- Full time-dependent Vlasov--Poisson system on `Ω`
(Definition 3.2, `ISOTHERMALFINAL.tex:634-647`). -/
def SatisfiesVlasovPoisson (m G : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ t, ∀ x ∈ frontier Ω, ∀ p, F t x p = 0) ∧
    (∀ t, ∀ x ∈ Ω, ∀ p, vlasovOp m Φ F t x p = 0) ∧
    (∀ t, SatisfiesPoisson G Ω (spatialMassDensity m (F t)) (Φ t))

theorem satisfiesVlasovPoisson_iff (m G : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    SatisfiesVlasovPoisson m G Ω Φ F ↔
      (∀ t, ∀ x ∈ frontier Ω, ∀ p, F t x p = 0) ∧
        (∀ t, ∀ x ∈ Ω, ∀ p, vlasovOp m Φ F t x p = 0) ∧
        (∀ t, SatisfiesPoisson G Ω (spatialMassDensity m (F t)) (Φ t)) := by rfl

/-! ### 3D Gaussian Momentum Integrals -/

private lemma tendsto_mul_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) Filter.atTop (nhds 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha 1
  have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  have hprod : Filter.Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-a * x ^ 2))
      Filter.atTop (nhds 0) := by
    have hdiv := ho.tendsto_div_nhds_zero
    have hmul := hdiv.mul h0
    simp only [mul_zero] at hmul
    refine hmul.congr fun x ↦ ?_
    exact div_mul_cancel₀ _ (Real.exp_ne_zero _)
  exact hprod.congr' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx; simp)

private lemma tendsto_mul_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2)) Filter.atBot (nhds 0) := by
  have htop := (tendsto_mul_exp_neg_mul_sq_atTop ha).neg
  simp only [neg_zero] at htop
  have hcomp := htop.comp Filter.tendsto_neg_atBot_atTop
  refine hcomp.congr fun x ↦ ?_
  simp only [Function.comp_apply, neg_sq, neg_mul, neg_neg]

private lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (2 : ℝ)) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  change x ^ (2 : ℝ) * Real.exp (-a * x ^ 2) = x ^ 2 * Real.exp (-a * x ^ 2)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  let g : ℝ → ℝ := fun x ↦ (x / (2 * a)) * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g
      ((1 / (2 * a)) * Real.exp (-a * x ^ 2) - x ^ 2 * Real.exp (-a * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / (2 * a)) (1 / (2 * a)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * a)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-a * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-a))
      exact hp.exp
    convert h1.mul h2 using 1
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    ring
  have hint1 : Integrable (fun x : ℝ ↦ (1 / (2 * a)) * Real.exp (-a * x ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) :=
    integrable_sq_mul_exp_neg_mul_sq ha
  have hlim_top : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h := (tendsto_mul_exp_neg_mul_sq_atTop ha).const_mul (1 / (2 * a))
    simp only [mul_zero] at h
    refine h.congr fun x ↦ ?_
    simp only [g]; ring
  have hlim_bot : Filter.Tendsto g Filter.atBot (nhds 0) := by
    have h := (tendsto_mul_exp_neg_mul_sq_atBot ha).const_mul (1 / (2 * a))
    simp only [mul_zero] at h
    refine h.congr fun x ↦ ?_
    simp only [g]; ring
  have hzero : ∫ x : ℝ, ((1 / (2 * a)) * Real.exp (-a * x ^ 2) - x ^ 2 * Real.exp (-a * x ^ 2)) =
      0 := by
    have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
      hlim_bot hlim_top
    simpa using this
  rw [MeasureTheory.integral_sub hint1 hint2, sub_eq_zero] at hzero
  rw [← hzero, MeasureTheory.integral_const_mul, integral_gaussian]

private lemma norm_sq_eq_sum_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ∑ i : Fin 3, (p.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma exp_neg_mul_norm_sq_eq_prod (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (-a * ‖p‖ ^ 2) = ∏ i : Fin 3, Real.exp (-a * (p.ofLp i) ^ 2) := by
  rw [norm_sq_eq_sum_sq, Finset.mul_sum, Real.exp_sum]

/-- Integrability of the 3D Gaussian `p ↦ exp(-a ‖p‖^2)` on `ℝ^3` for `a > 0`. -/
theorem integrable_exp_neg_mul_norm_sq_R3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-a * ‖p‖ ^ 2)) := by
  have hpi : Integrable (fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-a * (q i) ^ 2)) volume :=
    Integrable.fintype_prod (fun _ ↦ integrable_exp_neg_mul_sq ha)
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hcomp := (hmp.integrable_comp_emb
    (g := fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-a * (q i) ^ 2))
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr hpi
  refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (exp_neg_mul_norm_sq_eq_prod a p).symm

/-- 3D Gaussian integral `∫_{ℝ^3} exp(-a ‖p‖^2) d^3p = (π / a)^(3/2)` for `a > 0`. -/
theorem integral_exp_neg_mul_norm_sq_R3 {a : ℝ} (ha : 0 < a) :
    ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-a * ‖p‖ ^ 2) = (Real.pi / a) ^ ((3 : ℝ) / 2) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hrew : ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-a * ‖p‖ ^ 2) =
      ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, Real.exp (-a * (q i) ^ 2) := by
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact exp_neg_mul_norm_sq_eq_prod a p
  rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_pow
    (f := fun x : ℝ ↦ Real.exp (-a * x ^ 2)), Fintype.card_fin, integral_gaussian]
  have hpos : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

/-- Integrability of `p ↦ ‖p‖^2 exp(-a ‖p‖^2)` on `ℝ^3` for `a > 0`. -/
theorem integrable_norm_sq_mul_exp_neg_mul_norm_sq_R3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) := by
  have hterm : ∀ j : Fin 3,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) := by
    intro j
    let f : Fin 3 → ℝ → ℝ := fun i x ↦
      if i = j then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)
    have hpi : Integrable (fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (q i)) volume := by
      refine Integrable.fintype_prod fun i ↦ ?_
      by_cases hij : i = j
      · simp only [f, hij, ↓reduceIte]; exact integrable_sq_mul_exp_neg_mul_sq ha
      · simp only [f, hij, ↓reduceIte]; exact integrable_exp_neg_mul_sq ha
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hcomp := (hmp.integrable_comp_emb
      (g := fun q : Fin 3 → ℝ ↦ ∏ i : Fin 3, f i (q i))
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding).mpr hpi
    refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    change ∏ i : Fin 3, f i (p.ofLp i) = (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)
    rw [exp_neg_mul_norm_sq_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (p.ofLp i)) (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.exp (-a * (p.ofLp i) ^ 2))
      (Finset.mem_univ j)]
    have hf_eq : ∀ i ∈ Finset.univ.erase j,
        f i (p.ofLp i) = Real.exp (-a * (p.ofLp i) ^ 2) := fun i hi ↦ by
      simp [f, Finset.ne_of_mem_erase hi]
    rw [Finset.prod_congr rfl hf_eq]
    simp only [f, ↓reduceIte]
    ring
  have hsum : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (p.ofLp 0) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) + (p.ofLp 1) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) +
        (p.ofLp 2) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) :=
    ((hterm 0).add (hterm 1)).add (hterm 2)
  refine hsum.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  change (p.ofLp 0) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) + (p.ofLp 1) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) +
      (p.ofLp 2) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) = ‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2)
  rw [norm_sq_eq_sum_sq, Fin.sum_univ_three]
  ring

/-- 3D second-moment Gaussian integral
`∫_{ℝ^3} ‖p‖^2 exp(-a ‖p‖^2) d^3p = (3 / (2a)) (π / a)^(3/2)` for `a > 0`. -/
theorem integral_norm_sq_mul_exp_neg_mul_norm_sq_R3 {a : ℝ} (ha : 0 < a) :
    ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2) =
      (3 / (2 * a)) * (Real.pi / a) ^ ((3 : ℝ) / 2) := by
  have hterm_int : ∀ j : Fin 3,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) := by
    intro j
    have hle : ∀ p : EuclideanSpace ℝ (Fin 3),
        ‖(p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)‖ ≤ ‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2) := by
      intro p
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    refine (integrable_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha).mono' (by fun_prop)
      (Filter.Eventually.of_forall hle)
  have hterm_val : ∀ j : Fin 3,
      ∫ p : EuclideanSpace ℝ (Fin 3), (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) =
        (1 / (2 * a)) * (Real.pi / a) ^ ((3 : ℝ) / 2) := by
    intro j
    let f : Fin 3 → ℝ → ℝ := fun i x ↦
      if i = j then x ^ 2 * Real.exp (-a * x ^ 2) else Real.exp (-a * x ^ 2)
    have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hrew : ∫ p : EuclideanSpace ℝ (Fin 3), (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) =
        ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, f i (q i) := by
      rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      change (p.ofLp j) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) = ∏ i : Fin 3, f i (p.ofLp i)
      rw [exp_neg_mul_norm_sq_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (p.ofLp i)) (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Real.exp (-a * (p.ofLp i) ^ 2))
        (Finset.mem_univ j)]
      have hf_eq : ∀ i ∈ Finset.univ.erase j,
          f i (p.ofLp i) = Real.exp (-a * (p.ofLp i) ^ 2) := fun i hi ↦ by
        simp [f, Finset.ne_of_mem_erase hi]
      rw [Finset.prod_congr rfl hf_eq]
      simp only [f, ↓reduceIte]
      ring
    rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hf_int : ∀ i ∈ Finset.univ.erase j, ∫ x : ℝ, f i x = Real.sqrt (Real.pi / a) := by
      intro i hi
      simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]
      exact integral_gaussian a
    rw [Finset.prod_congr rfl hf_int, Finset.prod_const]
    have hcard : (Finset.univ.erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    simp only [f, ↓reduceIte, integral_sq_mul_exp_neg_mul_sq ha]
    have hpos : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
    rw [mul_assoc, ← pow_succ', Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  have h01 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (p.ofLp 0) ^ 2 * Real.exp (-a * ‖p‖ ^ 2) + (p.ofLp 1) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) :=
    (hterm_int 0).add (hterm_int 1)
  have hsum : ∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ^ 2 * Real.exp (-a * ‖p‖ ^ 2) =
      (∫ p : EuclideanSpace ℝ (Fin 3), (p.ofLp 0) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) +
      (∫ p : EuclideanSpace ℝ (Fin 3), (p.ofLp 1) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) +
      (∫ p : EuclideanSpace ℝ (Fin 3), (p.ofLp 2) ^ 2 * Real.exp (-a * ‖p‖ ^ 2)) := by
    rw [← integral_add (hterm_int 0) (hterm_int 1), ← integral_add h01 (hterm_int 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_three]
    ring
  rw [hsum, hterm_val 0, hterm_val 1, hterm_val 2]
  ring

end

end Papers.arxiv_2511_08814
