module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quincy Huhn, Jean C. Ragusa, Youngsoo Choi, "Offline Maximizing Minimally Invasive Proper
Orthogonal Decomposition for Reduced Order Modeling of $S_n$ Radiation Transport", arXiv:2512.13963
(2025-12-15), https://arxiv.org/abs/2512.13963v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2512_13963/README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shared Definitions for `arXiv:2512.13963` (OMMI-POD for $S_n$ Radiation Transport)

Core structures, operators, and solution predicates shared across `Papers/arxiv_2512_13963/`.
-/

public section

namespace Papers.arxiv_2512_13963

open MeasureTheory Set
open scoped Matrix InnerProductSpace

/-! ### 1. Continuous & Discretized Neutron Transport (`eq:BTE`, Eq. (2), `eq:GMRES`) -/

/-- Physical spatial domain $\mathbb{R}^3$. -/
abbrev SpaceVec := EuclideanSpace ℝ (Fin 3)

/-- Continuous steady-state neutron transport cross sections and external source on
$\mathbb{R}^3 \times S^2 \times (0, \infty)$. -/
@[ext]
structure NeutronCrossSections where
  /-- Total macroscopic neutron cross section $\sigma_t(\vec{r}, E) \ge 0$. -/
  sigmaT : SpaceVec → ℝ → ℝ
  /-- Differential scattering cross section
  $\sigma_s(\vec{r}, E' \to E, \vec{\Omega}' \to \vec{\Omega}) \ge 0$. -/
  sigmaS : SpaceVec → ℝ → ℝ → KineticTransport.UnitSphere 3 → KineticTransport.UnitSphere 3 → ℝ
  /-- External neutron source $Q_e(\vec{r}, \vec{\Omega}, E)$. -/
  source : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ
  /-- Nonnegativity of the total cross section. -/
  sigmaT_nonneg : ∀ r E, 0 ≤ sigmaT r E
  /-- Nonnegativity of the differential scattering cross section. -/
  sigmaS_nonneg : ∀ r E' E Ω' Ω, 0 ≤ sigmaS r E' E Ω' Ω

/-- Directional streaming derivative
$\vec{\Omega} \cdot \vec{\nabla}\psi(\vec{r}, \vec{\Omega}, E)$. -/
noncomputable def streamingTerm
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) : ℝ :=
  fderiv ℝ (fun x : SpaceVec ↦ ψ x Ω E) r Ω.1

theorem streamingTerm_def
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) :
    streamingTerm ψ r Ω E = fderiv ℝ (fun x : SpaceVec ↦ ψ x Ω E) r Ω.1 := by
  rw [streamingTerm]

/-- Scattering integral source term
$\int_{S^2} d\vec{\Omega}' \int_0^\infty dE'\, \sigma_s(\vec{r}, E' \to E, \vec{\Omega}' \to
\vec{\Omega}) \psi(\vec{r}, \vec{\Omega}', E')$. -/
noncomputable def scatteringTerm (M : NeutronCrossSections)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) : ℝ :=
  ∫ Ω' : KineticTransport.UnitSphere 3,
    (∫ E' in Ioi (0 : ℝ), M.sigmaS r E' E Ω' Ω * ψ r Ω' E')
      ∂(KineticTransport.sphereMeasure 3)

theorem scatteringTerm_def (M : NeutronCrossSections)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) :
    scatteringTerm M ψ r Ω E =
      ∫ Ω' : KineticTransport.UnitSphere 3,
        (∫ E' in Ioi (0 : ℝ), M.sigmaS r E' E Ω' Ω * ψ r Ω' E')
          ∂(KineticTransport.sphereMeasure 3) := by
  rw [scatteringTerm]

/-- Scalar flux $\phi(\vec{r}, E) = \int_{S^2} \psi(\vec{r}, \vec{\Omega}, E)\, d\vec{\Omega}$. -/
noncomputable def scalarFlux (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (E : ℝ) : ℝ :=
  KineticTransport.sphereZerothMoment (fun Ω ↦ ψ r Ω E)

theorem scalarFlux_def (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (E : ℝ) :
    scalarFlux ψ r E = ∫ Ω : KineticTransport.UnitSphere 3, ψ r Ω E
      ∂(KineticTransport.sphereMeasure 3) := by
  rw [scalarFlux, KineticTransport.sphereZerothMoment_def]

/-- Pointwise steady-state Boltzmann neutron transport equation (`\label{eq:BTE}`, Eq. (1)). -/
def solvesBteAt (M : NeutronCrossSections)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x : SpaceVec ↦ ψ x Ω E) r ∧
    IntegrableOn
      (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
      (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) ∧
    streamingTerm ψ r Ω E + M.sigmaT r E * ψ r Ω E =
      scatteringTerm M ψ r Ω E + M.source r Ω E

@[simp, grind =]
theorem solvesBteAt_iff (M : NeutronCrossSections)
    (ψ : SpaceVec → KineticTransport.UnitSphere 3 → ℝ → ℝ)
    (r : SpaceVec) (Ω : KineticTransport.UnitSphere 3) (E : ℝ) :
    solvesBteAt M ψ r Ω E ↔
      DifferentiableAt ℝ (fun x : SpaceVec ↦ ψ x Ω E) r ∧
        IntegrableOn
          (fun p : KineticTransport.UnitSphere 3 × ℝ ↦ M.sigmaS r p.2 E p.1 Ω * ψ r p.1 p.2)
          (Set.univ ×ˢ Ioi 0) ((KineticTransport.sphereMeasure 3).prod volume) ∧
        streamingTerm ψ r Ω E + M.sigmaT r E * ψ r Ω E =
          scatteringTerm M ψ r Ω E + M.source r Ω E := by
  rw [solvesBteAt]

/-- Discretized steady-state multigroup $S_N$ / DG system
$L \psi = M S \phi + Q_e$, $\phi = D \psi$. -/
@[ext]
structure DiscreteTransportEqs (α μ : Type*) [Fintype α] [Fintype μ]
    [DecidableEq α] [DecidableEq μ] where
  /-- Discrete transport streaming-and-loss operator $\mathsf{L}$. -/
  lossOp : Matrix α α ℝ
  /-- Moment-to-discrete operator $\mathsf{M}$ mapping scalar moments to angular unknowns. -/
  momentToDiscrete : Matrix α μ ℝ
  /-- Discrete scattering operator $\mathsf{S}$ on moment unknowns. -/
  scatterOp : Matrix μ μ ℝ
  /-- Discrete-to-moment operator $\mathsf{D}$ integrating angular flux to scalar flux. -/
  discreteToMoment : Matrix μ α ℝ
  /-- Discretized external neutron source $\mathsf{Q}_e$. -/
  externalSource : EuclideanSpace ℝ α
  /-- Invertibility of the discrete loss operator $\mathsf{L}$. -/
  lossOp_isUnit : IsUnit lossOp

section DiscreteOps

variable {α μ : Type*} [Fintype α] [Fintype μ] [DecidableEq α] [DecidableEq μ]

/-- Solution predicate for the coupled discretized transport equations (Eq. (2)). -/
def DiscreteTransportEqs.SolvesDiscreteSystem (sys : DiscreteTransportEqs α μ)
    (ψ : EuclideanSpace ℝ α) (φ : EuclideanSpace ℝ μ) : Prop :=
  sys.lossOp.toEuclideanLin ψ =
      sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ) +
        sys.externalSource ∧
    φ = sys.discreteToMoment.toEuclideanLin ψ

@[simp, grind =]
theorem DiscreteTransportEqs.solvesDiscreteSystem_iff (sys : DiscreteTransportEqs α μ)
    (ψ : EuclideanSpace ℝ α) (φ : EuclideanSpace ℝ μ) :
    sys.SolvesDiscreteSystem ψ φ ↔
      sys.lossOp.toEuclideanLin ψ =
          sys.momentToDiscrete.toEuclideanLin (sys.scatterOp.toEuclideanLin φ) +
            sys.externalSource ∧
        φ = sys.discreteToMoment.toEuclideanLin ψ := by
  rw [DiscreteTransportEqs.SolvesDiscreteSystem]

/-- Scattering-iteration operator $K = D L^{-1} M S$. -/
noncomputable def DiscreteTransportEqs.scatteringIterationOp
    (sys : DiscreteTransportEqs α μ) : Matrix μ μ ℝ :=
  sys.discreteToMoment * sys.lossOp⁻¹ * sys.momentToDiscrete * sys.scatterOp

theorem DiscreteTransportEqs.scatteringIterationOp_def (sys : DiscreteTransportEqs α μ) :
    sys.scatteringIterationOp =
      sys.discreteToMoment * sys.lossOp⁻¹ * sys.momentToDiscrete * sys.scatterOp := by
  rw [DiscreteTransportEqs.scatteringIterationOp]

/-- Sweep-eliminated GMRES system matrix $A = I - D L^{-1} M S$ (`\label{eq:GMRES}`, Eq. (3)). -/
noncomputable def DiscreteTransportEqs.eliminatedMatrix
    (sys : DiscreteTransportEqs α μ) : Matrix μ μ ℝ :=
  1 - sys.scatteringIterationOp

theorem DiscreteTransportEqs.eliminatedMatrix_def (sys : DiscreteTransportEqs α μ) :
    sys.eliminatedMatrix =
      1 - sys.discreteToMoment * sys.lossOp⁻¹ * sys.momentToDiscrete * sys.scatterOp := by
  rw [DiscreteTransportEqs.eliminatedMatrix, DiscreteTransportEqs.scatteringIterationOp_def]

theorem DiscreteTransportEqs.eliminatedMatrix_eq_one_sub (sys : DiscreteTransportEqs α μ) :
    sys.eliminatedMatrix = 1 - sys.scatteringIterationOp := by
  rw [DiscreteTransportEqs.eliminatedMatrix]

/-- Sweep-eliminated GMRES right-hand side vector $b = D L^{-1} Q_e$. -/
noncomputable def DiscreteTransportEqs.eliminatedRhs
    (sys : DiscreteTransportEqs α μ) : EuclideanSpace ℝ μ :=
  (sys.discreteToMoment * sys.lossOp⁻¹).toEuclideanLin sys.externalSource

theorem DiscreteTransportEqs.eliminatedRhs_def (sys : DiscreteTransportEqs α μ) :
    sys.eliminatedRhs =
      (sys.discreteToMoment * sys.lossOp⁻¹).toEuclideanLin sys.externalSource := by
  rw [DiscreteTransportEqs.eliminatedRhs]

end DiscreteOps

/-! ### 2. Projection ROM & Offline Reduced Library (Eqs. (4) and (6)) -/

section ProjectionDefs

variable {n r : ℕ}

/-- Reduced projection matrix $W^T A U \in \mathbb{R}^{r \times r}$. -/
def projReducedMatrix (W : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := Wᵀ * A * U

/-- Definitional formula for `projReducedMatrix`. -/
theorem projReducedMatrix_def (W : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : projReducedMatrix W A U = Wᵀ * A * U := by
  rw [projReducedMatrix]

/-- Entrywise evaluation of `projReducedMatrix`. -/
@[simp, grind =]
theorem projReducedMatrix_apply (W : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (i j : Fin r) :
    projReducedMatrix W A U i j = (Wᵀ * A * U) i j := by
  rw [projReducedMatrix_def]

/-- Reduced projection right-hand side $W^T b \in \mathbb{R}^r$. -/
noncomputable def projReducedRhs (W : Matrix (Fin n) (Fin r) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) := Wᵀ.toEuclideanLin b

/-- Definitional formula for `projReducedRhs`. -/
theorem projReducedRhs_def (W : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    projReducedRhs W b = Wᵀ.toEuclideanLin b := by
  rw [projReducedRhs]

/-- Projection ROM equation $W^T A U c = W^T b$ (Eq. (4)). -/
def SolvesProjectionRom (W : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin r)) : Prop :=
  (projReducedMatrix W A U).toEuclideanLin c = projReducedRhs W b

/-- Characterization of `SolvesProjectionRom` in terms of `Wᵀ * A * U` and `Wᵀ`. -/
@[simp, grind =]
theorem solvesProjectionRom_iff (W : Matrix (Fin n) (Fin r) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin r)) :
    SolvesProjectionRom W A U b c ↔ (Wᵀ * A * U).toEuclideanLin c = Wᵀ.toEuclideanLin b := by
  rw [SolvesProjectionRom, projReducedMatrix_def, projReducedRhs_def]

/-- Galerkin reduced matrix $U^T A U$ ($W = U$). -/
def galerkinReducedMatrix (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := projReducedMatrix U A U

/-- Definitional formula for `galerkinReducedMatrix`. -/
theorem galerkinReducedMatrix_def (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : galerkinReducedMatrix A U = Uᵀ * A * U := by
  rw [galerkinReducedMatrix, projReducedMatrix_def]

/-- Petrov–Galerkin reduced matrix $A_r = (AU)^T A U$ ($W = A U$). -/
def pgReducedMatrix (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := projReducedMatrix (A * U) A U

/-- Definitional formula for `pgReducedMatrix`. -/
theorem pgReducedMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    pgReducedMatrix A U = (A * U)ᵀ * (A * U) := by
  rw [pgReducedMatrix, projReducedMatrix_def, Matrix.mul_assoc]

/-- Petrov–Galerkin reduced right-hand side $b_r = (AU)^T b$ ($W = A U$). -/
noncomputable def pgReducedRhs (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin r) := projReducedRhs (A * U) b

/-- Definitional formula for `pgReducedRhs`. -/
theorem pgReducedRhs_def (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin r) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : pgReducedRhs A U b = (A * U)ᵀ.toEuclideanLin b := by
  rw [pgReducedRhs, projReducedRhs_def]

end ProjectionDefs

/-- Offline reduced system library $\mathfrak{A}_r = [A_{r,0}, \dots, A_{r,N_s}]$,
$\mathfrak{b}_r = [b_{r,0}, \dots, b_{r,N_s}]$ (Eq. (6)). -/
@[ext]
structure ReducedLibrary (P Ns r : ℕ) where
  /-- Training parameter points $\theta_0, \dots, \theta_{N_s} \in \mathbb{R}^P$. -/
  params : Fin (Ns + 1) → EuclideanSpace ℝ (Fin P)
  /-- Offline reduced matrices $A_{r,0}, \dots, A_{r,N_s} \in \mathbb{R}^{r \times r}$. -/
  matrices : Fin (Ns + 1) → Matrix (Fin r) (Fin r) ℝ
  /-- Offline reduced right-hand side vectors $b_{r,0}, \dots, b_{r,N_s} \in \mathbb{R}^r$. -/
  rhss : Fin (Ns + 1) → EuclideanSpace ℝ (Fin r)

end Papers.arxiv_2512_13963
