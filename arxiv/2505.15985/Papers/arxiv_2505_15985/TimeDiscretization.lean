module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Joscha Fregin, Thomas Bendall,
   Thomas Melvin, Daniel Ruprecht, Jemma Shipton, "Fast-wave slow-wave spectral deferred
   correction methods applied to the compressible Euler equations", arXiv:2505.15985,
   https://arxiv.org/abs/2505.15985v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Alex
Brown, Joscha Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton,
"Fast-wave slow-wave spectral deferred correction methods applied to the compressible Euler
equations", arXiv:2505.15985 (v1), https://arxiv.org/abs/2505.15985v1. Original paper copyright:
(c) Crown Copyright, Met Office; copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors, the Met
Office, or copyright holders is implied. See Papers/arxiv_2505_15985/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC
public import Papers.arxiv_2505_15985.GoverningEquations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fast-Wave Slow-Wave Spectral Deferred Correction Time Discretisation

Formalization under standard Lean axioms of the method-of-lines fast-wave/slow-wave operator
splitting `(F, S)`, zero-to-node preconditioned Richardson and FWSW-SDC nodal sweeps, Algorithm 1
collocation sweeps and readout rules, `SDC(M, K)` scheme configurations and temporal orders, and
nonlinear/linear solver tolerance invariants from Sections 2.3, 2.4, and 3 of Alex Brown, Joscha
Fregin, Thomas Bendall, Thomas Melvin, Daniel Ruprecht, and Jemma Shipton, *Fast-wave slow-wave
spectral deferred correction methods applied to the compressible Euler equations*
(`arXiv:2505.15985v1`, <https://arxiv.org/abs/2505.15985v1>).

## Main declarations

* Method-of-lines prognostic field space and fast/slow operators (`Papers.arxiv_2505_15985`):
  `PrognosticFields`, `instAddCommGroupPrognosticFields`, `instModulePrognosticFields`,
  `eulerFastOp`, `eulerSlowOp`, `eulerFastOp_moisture_eq_zero`,
  `eulerFastOp_add_eulerSlowOp_eq_zero_iff`, `eulerFastOp_hydrostatic_earth_eq_zero`.
* Algorithm 1 FWSW-SDC sweeps, collocation readout equivalence, and `SDC(M, K)` temporal orders
  (`Papers.arxiv_2505_15985`):
  `QuadratureRuleKind`, `SDCScheme`, `sdcCollocationTableau`, `sdcCollocationMatrix`,
  `sdcCollocationWeights`, `sdcSweepSequence`, `sdcStep`, `sdcExpectedOrder`,
  `sdcStep_copyFinalNode_eq_collocationReadout_radau`,
  `sdcStep_copyFinalNode_eq_collocationReadout_lobatto`, `not_gaussLegendre_last_eq_one`,
  `sdc23GaussLegendre`, `sdc35GaussLegendre`, `sdc47GaussLegendre`, `sdc23GaussRadau`,
  `sdc35GaussRadau`, `sdc47GaussRadau`, `sdcExpectedOrder_sdc23GaussLegendre`,
  `sdcExpectedOrder_sdc35GaussLegendre`, `sdcExpectedOrder_sdc47GaussLegendre`,
  `sdcExpectedOrder_sdc23GaussRadau`, `sdcExpectedOrder_sdc35GaussRadau`,
  `sdcExpectedOrder_sdc47GaussRadau`.
* Iterative solver tolerances, benchmark preconditioner pairings, and steady-state fixed points
  (`Papers.arxiv_2505_15985`):
  `nonlinearSolverAbsTol`, `nonlinearSolverRelTol`, `linearSolverAbsTol`, `linearSolverRelTol`,
  `implicitSolvesPerStep`, `advectionExplicitPrecond`, `gravityWaveImplicitPrecond`,
  `gravityWaveExplicitPrecond`, `bubbleParallelImplicitPrecond`,
  `bubbleParallelExplicitPrecond`, `fwsw_moist_steady_fixed_point`,
  `fwsw_hydrostatic_earth_fixed_point`.

## Source correspondence

* `main_arxiv.tex`, lines 236–394 (Section 2.3 `\label{subsec:time_disc}` and Section 2.4) and
  lines 397–546 (Section 3 `\label{sec:results}`):
  * Picard integral collocation, preconditioned Richardson cancellation, and zero-to-node FWSW-SDC
    sweeps (lines 238–329): `IsCollocationSol`, `preconditionedRichardson_iff`,
    `preconditionedSweep_nodal_iff`, `IsFWSWNodalSweep`, `fwswNodalSweep`, `collocationReadout`
    (from `PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC`).
  * Fast-wave and slow-wave operator splitting `F(x)` and `S(x)` on `[u, ρ, θ_{vd}, m_v, m_c]^T`
    (lines 330–350): `PrognosticFields`, `eulerFastOp`, `eulerSlowOp`,
    `eulerFastOp_moisture_eq_zero`, `eulerFastOp_add_eulerSlowOp_eq_zero_iff`.
  * Algorithm 1 `\label{alg:SDC}` and Gauss-Legendre vs. Gauss-Radau / Gauss-Lobatto final
    collocation update rule (lines 352–388): `QuadratureRuleKind`, `SDCScheme`,
    `sdcSweepSequence`, `sdcStep`, `sdcStep_copyFinalNode_eq_collocationReadout_radau`,
    `sdcStep_copyFinalNode_eq_collocationReadout_lobatto`, `not_gaussLegendre_last_eq_one`.
  * Newton/GMRES solver tolerances `10^{-4}` and `(M) × (K)` implicit solves per step
    (lines 389–394): `nonlinearSolverAbsTol`, `nonlinearSolverRelTol`, `linearSolverAbsTol`,
    `linearSolverRelTol`, `implicitSolvesPerStep`.
  * `SDC(M, K)` scheme specifications and convergence orders `4, 6, 8` (Gauss-Legendre) and
    `3, 5, 7` (Gauss-Radau) in Section 3 (lines 400, 422–424, 442–444, 498, 538):
    `sdcExpectedOrder`, `sdc23GaussLegendre`, `sdc35GaussLegendre`, `sdc47GaussLegendre`,
    `sdc23GaussRadau`, `sdc35GaussRadau`, `sdc47GaussRadau`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15985

open Matrix ButcherTableau Quadrature SpectralDeferredCorrection

/-! ### 1. Method-of-Lines Prognostic Field Vector Space and Fast-Slow Split -/

/-- Five-component prognostic field vector `[u, ρ, θ_{vd}, m_v, m_c]^T` in the method-of-lines
formulation of the moist compressible Euler equations. -/
@[ext]
structure PrognosticFields where
  /-- Three-dimensional wind velocity field `u : ℝ³ → ℝ³`. -/
  u : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  /-- Dry air density field `ρ : ℝ³ → ℝ`. -/
  ρ : (Fin 3 → ℝ) → ℝ
  /-- Virtual dry potential temperature field `θ_{vd} : ℝ³ → ℝ`. -/
  θvd : (Fin 3 → ℝ) → ℝ
  /-- Water vapour mixing ratio field `m_v : ℝ³ → ℝ`. -/
  mv : (Fin 3 → ℝ) → ℝ
  /-- Cloud water mixing ratio field `m_c : ℝ³ → ℝ`. -/
  mc : (Fin 3 → ℝ) → ℝ

instance instZeroPrognosticFields : Zero PrognosticFields where
  zero := ⟨0, 0, 0, 0, 0⟩

instance instAddPrognosticFields : Add PrognosticFields where
  add a b := ⟨a.u + b.u, a.ρ + b.ρ, a.θvd + b.θvd, a.mv + b.mv, a.mc + b.mc⟩

instance instNegPrognosticFields : Neg PrognosticFields where
  neg a := ⟨-a.u, -a.ρ, -a.θvd, -a.mv, -a.mc⟩

instance instSubPrognosticFields : Sub PrognosticFields where
  sub a b := ⟨a.u - b.u, a.ρ - b.ρ, a.θvd - b.θvd, a.mv - b.mv, a.mc - b.mc⟩

instance instSMulNatPrognosticFields : SMul ℕ PrognosticFields where
  smul n a := ⟨n • a.u, n • a.ρ, n • a.θvd, n • a.mv, n • a.mc⟩

instance instSMulIntPrognosticFields : SMul ℤ PrognosticFields where
  smul z a := ⟨z • a.u, z • a.ρ, z • a.θvd, z • a.mv, z • a.mc⟩

instance instSMulRealPrognosticFields : SMul ℝ PrognosticFields where
  smul r a := ⟨r • a.u, r • a.ρ, r • a.θvd, r • a.mv, r • a.mc⟩

/-- Component-tuple embedding of `PrognosticFields` for transferring algebraic structures. -/
def toProd (a : PrognosticFields) :
    ((Fin 3 → ℝ) → (Fin 3 → ℝ)) × ((Fin 3 → ℝ) → ℝ) × ((Fin 3 → ℝ) → ℝ) ×
      ((Fin 3 → ℝ) → ℝ) × ((Fin 3 → ℝ) → ℝ) :=
  (a.u, a.ρ, a.θvd, a.mv, a.mc)

/-- Injectivity of `toProd`. -/
lemma toProd_injective : Function.Injective toProd := by
  intro a b h
  cases a; cases b
  simp only [toProd, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

instance instAddCommGroupPrognosticFields : AddCommGroup PrognosticFields :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModulePrognosticFields : Module ℝ PrognosticFields :=
  toProd_injective.module ℝ ⟨⟨toProd, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)

@[simp, grind =] lemma zero_u : (0 : PrognosticFields).u = 0 := rfl
@[simp, grind =] lemma zero_ρ : (0 : PrognosticFields).ρ = 0 := rfl
@[simp, grind =] lemma zero_θvd : (0 : PrognosticFields).θvd = 0 := rfl
@[simp, grind =] lemma zero_mv : (0 : PrognosticFields).mv = 0 := rfl
@[simp, grind =] lemma zero_mc : (0 : PrognosticFields).mc = 0 := rfl

@[simp, grind =] lemma add_u (a b : PrognosticFields) : (a + b).u = a.u + b.u := rfl
@[simp, grind =] lemma add_ρ (a b : PrognosticFields) : (a + b).ρ = a.ρ + b.ρ := rfl
@[simp, grind =] lemma add_θvd (a b : PrognosticFields) : (a + b).θvd = a.θvd + b.θvd := rfl
@[simp, grind =] lemma add_mv (a b : PrognosticFields) : (a + b).mv = a.mv + b.mv := rfl
@[simp, grind =] lemma add_mc (a b : PrognosticFields) : (a + b).mc = a.mc + b.mc := rfl

@[simp, grind =] lemma smul_u (r : ℝ) (a : PrognosticFields) : (r • a).u = r • a.u := rfl
@[simp, grind =] lemma smul_ρ (r : ℝ) (a : PrognosticFields) : (r • a).ρ = r • a.ρ := rfl
@[simp, grind =] lemma smul_θvd (r : ℝ) (a : PrognosticFields) : (r • a).θvd = r • a.θvd := rfl
@[simp, grind =] lemma smul_mv (r : ℝ) (a : PrognosticFields) : (r • a).mv = r • a.mv := rfl
@[simp, grind =] lemma smul_mc (r : ℝ) (a : PrognosticFields) : (r • a).mc = r • a.mc := rfl

/-- Fast-wave (implicitly integrated) method-of-lines tendency `F(x)` for the moist compressible
Euler equations with diagnostic Exner pressure `Π = exnerOfState C ρ θ_{vd}`. -/
noncomputable def eulerFastOp (C : MoistGasConstants) (f : ℝ)
    (state : PrognosticFields) : PrognosticFields where
  u := eulerFastMom C f (fun _ ↦ state.u) (fun _ ↦ state.θvd)
    (fun _ ↦ state.mv) (fun _ ↦ state.mc)
    (fun _ x ↦ exnerOfState C (state.ρ x) (state.θvd x)) 0
  ρ := eulerFastRho (fun _ ↦ state.u) (fun _ ↦ state.ρ) 0
  θvd := eulerFastTheta C (fun _ ↦ state.u) (fun _ ↦ state.θvd)
    (fun _ ↦ state.mv) (fun _ ↦ state.mc) 0
  mv := eulerFastTracer 0
  mc := eulerFastTracer 0

/-- Slow-wave (explicitly integrated) method-of-lines tendency `S(x)` including horizontal
advection, nonlinear velocity self-advection, tracer advection, and microphysical sources. -/
noncomputable def eulerSlowOp (S_θ S_mv S_mc : (Fin 3 → ℝ) → ℝ)
    (state : PrognosticFields) : PrognosticFields where
  u := eulerSlowMom (fun _ ↦ state.u) 0
  ρ := eulerSlowRho (fun _ ↦ state.u) (fun _ ↦ state.ρ) 0
  θvd := eulerSlowTheta (fun _ ↦ state.θvd) (fun _ ↦ S_θ) (fun _ ↦ state.u) 0
  mv := eulerSlowTracer (fun _ ↦ state.mv) (fun _ ↦ S_mv) (fun _ ↦ state.u) 0
  mc := eulerSlowTracer (fun _ ↦ state.mc) (fun _ ↦ S_mc) (fun _ ↦ state.u) 0

/-- Both moisture components of the fast-wave operator `F(x)` vanish identically, confirming that
water vapour and cloud water are advanced solely by the explicit slow operator `S(x)`. -/
theorem eulerFastOp_moisture_eq_zero (C : MoistGasConstants) (f : ℝ) (state : PrognosticFields) :
    (eulerFastOp C f state).mv = 0 ∧ (eulerFastOp C f state).mc = 0 :=
  ⟨rfl, rfl⟩

/-- Stationary-state equivalence: a time-independent smooth positive state satisfies
`IsMoistEulerSolution` everywhere on `ℝ³` if and only if its fast-wave and slow-wave operators sum
to zero (`F(x) + S(x) = 0`). -/
theorem eulerFastOp_add_eulerSlowOp_eq_zero_iff (C : MoistGasConstants) (f : ℝ)
    (S_θ S_mv S_mc : (Fin 3 → ℝ) → ℝ) (state : PrognosticFields)
    (hu_diff : ∀ x, ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ state.u y i) x)
    (hρ_diff : ∀ x, DifferentiableAt ℝ state.ρ x)
    (hθ_diff : ∀ x, DifferentiableAt ℝ state.θvd x)
    (hmv_diff : ∀ x, DifferentiableAt ℝ state.mv x)
    (hmc_diff : ∀ x, DifferentiableAt ℝ state.mc x)
    (hexner_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ exnerOfState C (state.ρ y) (state.θvd y)) x)
    (hρ_pos : ∀ x, 0 < state.ρ x) (hθ_pos : ∀ x, 0 < state.θvd x)
    (hmv_nonneg : ∀ x, 0 ≤ state.mv x) (hmc_nonneg : ∀ x, 0 ≤ state.mc x) :
    eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state = 0 ↔
      IsMoistEulerSolution C f Set.univ (fun _ ↦ state.u) (fun _ ↦ state.ρ)
        (fun _ ↦ state.θvd) (fun _ ↦ state.mv) (fun _ ↦ state.mc)
        (fun _ x ↦ exnerOfState C (state.ρ x) (state.θvd x))
        (fun _ ↦ S_θ) (fun _ ↦ S_mv) (fun _ ↦ S_mc) := by
  rw [isMoistEulerSolution_iff_fast_slow]
  constructor
  · intro hsum t x _
    have hu0 : (eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state).u x = 0 :=
      congrFun (congrArg PrognosticFields.u hsum) x
    have hρ0 : (eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state).ρ x = 0 :=
      congrFun (congrArg PrognosticFields.ρ hsum) x
    have hθ0 : (eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state).θvd x = 0 :=
      congrFun (congrArg PrognosticFields.θvd hsum) x
    have hmv0 : (eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state).mv x = 0 :=
      congrFun (congrArg PrognosticFields.mv hsum) x
    have hmc0 : (eulerFastOp C f state + eulerSlowOp S_θ S_mv S_mc state).mc x = 0 :=
      congrFun (congrArg PrognosticFields.mc hsum) x
    refine ⟨fun _ ↦ differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, hu_diff x, hρ_diff x, hθ_diff x,
      hmv_diff x, hmc_diff x, hexner_diff x, hρ_pos x, hθ_pos x, hmv_nonneg x, hmc_nonneg x,
      ?_, ?_, ?_, ?_, ?_, rfl⟩
    · ext i
      have hi := congrFun hu0 i
      simpa [vecTimePartial_apply, eulerFastOp, eulerSlowOp] using hi
    · simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hρ0
    · simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hθ0
    · simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hmv0
    · simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hmc0
  · intro hSol
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmom, hρ, hθ, hmv, hmc, _⟩ :=
      hSol 0 0 trivial
    ext x i
    · have hmom_x := (hSol 0 x trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hi := congrFun hmom_x i
      simpa [vecTimePartial_apply, eulerFastOp, eulerSlowOp] using hi
    · have hρ_x := (hSol 0 x trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hρ_x
    · have hθ_x := (hSol 0 x trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hθ_x
    · have hmv_x := (hSol 0 x trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hmv_x
    · have hmc_x := (hSol 0 x trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa [timePartial_apply, eulerFastOp, eulerSlowOp] using hmc_x

/-- Concrete hydrostatic Earth atmosphere field configuration in `PrognosticFields`. -/
noncomputable def hydrostaticEarthFields : PrognosticFields where
  u := fun _ ↦ 0
  ρ := hydrostaticRho earthGasConstants 0
  θvd := fun _ ↦ hydrostaticTheta0
  mv := fun _ ↦ 0
  mc := fun _ ↦ 0

/-- On the open `10 km` tropospheric slab `hydrostaticDomain`, both the fast-wave operator
`eulerFastOp` and the slow-wave operator `eulerSlowOp 0 0 0` vanish identically on
`hydrostaticEarthFields`. -/
theorem eulerFastOp_and_slow_hydrostatic_earth_eq_zero {x : Fin 3 → ℝ}
    (hx : x ∈ hydrostaticDomain) :
    (eulerFastOp earthGasConstants 0 hydrostaticEarthFields).u x = 0 ∧
    (eulerFastOp earthGasConstants 0 hydrostaticEarthFields).ρ x = 0 ∧
    (eulerFastOp earthGasConstants 0 hydrostaticEarthFields).θvd x = 0 ∧
    (eulerSlowOp 0 0 0 hydrostaticEarthFields).u x = 0 ∧
    (eulerSlowOp 0 0 0 hydrostaticEarthFields).ρ x = 0 ∧
    (eulerSlowOp 0 0 0 hydrostaticEarthFields).θvd x = 0 := by
  have hopen : IsOpen hydrostaticDomain := isOpen_Ioo.preimage (continuous_apply 2)
  have hev :
      (fun y ↦ exnerOfState earthGasConstants (hydrostaticEarthFields.ρ y)
        (hydrostaticEarthFields.θvd y)) =ᶠ[nhds x] hydrostaticExner earthGasConstants 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have heos :=
      (isMoistEulerSolution_hydrostatic_earth 0 0 y hy).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact heos.symm
  have hgrad_eq :
      spatialGrad (fun y ↦ exnerOfState earthGasConstants (hydrostaticEarthFields.ρ y)
        (hydrostaticEarthFields.θvd y)) x =
      spatialGrad (hydrostaticExner earthGasConstants 0) x := by
    ext i
    simp only [spatialGrad_apply, spatialPartial_apply, hev.fderiv_eq]
  have hSol := isMoistEulerSolution_hydrostatic_earth 0
  rw [isMoistEulerSolution_iff_fast_slow] at hSol
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmom, _, _, _, _, _⟩ := hSol 0 x hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    have hi := congrFun hmom i
    simp only [Pi.add_apply, Pi.zero_apply, vecTimePartial_apply, deriv_const, zero_add,
      eulerSlowMom_apply, vecAdvect_apply, zero_dotProduct, add_zero] at hi
    rw [eulerFastOp]
    dsimp only [hydrostaticEarthFields] at hgrad_eq ⊢
    rw [eulerFastMom_apply, hgrad_eq]
    exact hi
  · simp [eulerFastOp, eulerFastRho_apply, hydrostaticEarthFields, spatialDiv_apply]
  · simp [eulerFastOp, eulerFastTheta_apply, hydrostaticEarthFields, spatialDiv_apply]
  · ext i; simp [eulerSlowOp, eulerSlowMom_apply, hydrostaticEarthFields]
  · simp [eulerSlowOp, eulerSlowRho_apply, hydrostaticEarthFields]
  · simp [eulerSlowOp, eulerSlowTheta_apply, hydrostaticEarthFields]

/-! ### 2. Algorithm 1 FWSW-SDC Sweeps, Readout Rules, and `SDC(M, K)` Orders -/

/-- Family of quadrature collocation nodes on `[0, 1]` used by the SDC time integrator. -/
inductive QuadratureRuleKind where
  /-- Gauss–Legendre nodes (`M` interior nodes in `(0, 1)`, order `2M`). -/
  | gaussLegendre
  /-- Right-endpoint Gauss–Radau nodes (`M` nodes in `(0, 1]`, endpoint `1`, order `2M-1`). -/
  | gaussRadau
  /-- Gauss–Lobatto–Legendre nodes (`M` nodes in `[0, 1]` with endpoints `0, 1`, order `2M-2`). -/
  | gaussLobatto
  deriving DecidableEq, Repr

/-- Configuration of an `SDC(M, K)` scheme in Algorithm 1: `M` collocation nodes, `K` correction
sweeps, quadrature node family, low-order IMEX guess vs. initial-state copy, and final collocation
quadrature readout vs. final-node copy. -/
structure SDCScheme where
  /-- Number of collocation nodes `M ≥ 1`. -/
  nodes : ℕ
  /-- Positivity proof `0 < nodes`. -/
  nodes_pos : 0 < nodes
  /-- Number of SDC correction sweeps `K`. -/
  sweeps : ℕ
  /-- Collocation quadrature rule family. -/
  rule : QuadratureRuleKind
  /-- `true` for IMEX Euler initial nodal guess; `false` to copy `x_n` across nodes. -/
  lowOrderGuess : Bool
  /-- `true` to compute final collocation quadrature update, `false` to copy final node `x_M^K`. -/
  finalUpdate : Bool

/-- `(M)`-stage collocation Butcher tableau `T = (Q, w, c)` on `[0, 1]` for a given `SDCScheme`. -/
noncomputable def sdcCollocationTableau (sch : SDCScheme) : ButcherTableau sch.nodes :=
  have hcast : (sch.nodes - 1) + 1 = sch.nodes := Nat.sub_add_cancel sch.nodes_pos
  hcast ▸ match sch.rule with
    | .gaussLegendre => gaussCollocation (sch.nodes - 1)
    | .gaussRadau => radauRightCollocation (sch.nodes - 1)
    | .gaussLobatto => lobattoCollocation (sch.nodes - 1)

/-- Spectral collocation integration matrix `Q ∈ ℝ^{M × M}` for `sch`. -/
noncomputable def sdcCollocationMatrix (sch : SDCScheme) :
    Matrix (Fin sch.nodes) (Fin sch.nodes) ℝ :=
  (sdcCollocationTableau sch).matrix

/-- Final collocation quadrature weight vector `w ∈ ℝ^M` for `sch`. -/
noncomputable def sdcCollocationWeights (sch : SDCScheme) : Fin sch.nodes → ℝ :=
  (sdcCollocationTableau sch).weights

/-- Recursive helper computing the `m`-th IMEX Euler initial nodal state in Algorithm 1. -/
def sdcInitialNodesAux {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    (S : E → E) (solveIMEX : Fin M → E → E) (dt : ℝ) (x₀ : E) : (m : ℕ) → m < M → E
  | 0, hm => solveIMEX ⟨0, hm⟩ (x₀ + dt • S x₀)
  | m + 1, hm =>
    let prev := sdcInitialNodesAux S solveIMEX dt x₀ m (Nat.lt_of_succ_lt hm)
    solveIMEX ⟨m + 1, hm⟩ (prev + dt • S prev)

/-- Initial nodal vector `X^0 ∈ E^M` in Algorithm 1: either copying `x_n` across all `M` nodes or
running sequential IMEX Euler substeps `x^0_m = solveIMEX m (x^0_{m-1} + dt * S(x^0_{m-1}))`. -/
def sdcInitialNodes {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} (lowOrderGuess : Bool)
    (S : E → E) (solveIMEX : Fin M → E → E) (dt : ℝ) (x₀ : E) : Fin M → E :=
  if lowOrderGuess then
    fun j ↦ sdcInitialNodesAux S solveIMEX dt x₀ j.1 j.2
  else
    fun _ ↦ x₀

/-- Sequence of nodal iterates `X^0, X^1, ..., X^K` generated by `K` sweeps of Algorithm 1 using the
zero-to-node FWSW forward-substitution sweep `fwswNodalSweep`. -/
def sdcSweepSequence {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    (Q QImp QExp : Matrix (Fin M) (Fin M) ℝ) (F S : E → E)
    (solveNode : Fin M → E → E) (dt : ℝ) (x₀ : E) (X₀ : Fin M → E) : ℕ → Fin M → E
  | 0 => X₀
  | k + 1 => fwswNodalSweep Q QImp QExp F S solveNode dt x₀
      (sdcSweepSequence Q QImp QExp F S solveNode dt x₀ X₀ k)

/-- Single timestep `x_n ↦ x_{n+1}` of Algorithm 1 (`alg:SDC`): compute initial nodal state `X^0`,
apply `K` FWSW nodal correction sweeps `X^0 ↦ ... ↦ X^K`, and either evaluate `collocationReadout`
or copy the final collocation node `X^K_{M-1}`. -/
noncomputable def sdcStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (sch : SDCScheme) (QImp QExp : Matrix (Fin sch.nodes) (Fin sch.nodes) ℝ)
    (F S : E → E) (solveIMEX solveNode : Fin sch.nodes → E → E) (dt : ℝ) (x₀ : E) : E :=
  let X₀ := sdcInitialNodes sch.lowOrderGuess S solveIMEX dt x₀
  let XK := sdcSweepSequence (sdcCollocationMatrix sch) QImp QExp F S solveNode dt x₀ X₀ sch.sweeps
  if sch.finalUpdate then
    collocationReadout (sdcCollocationWeights sch) F S dt x₀ XK
  else
    XK ⟨sch.nodes - 1, Nat.sub_lt sch.nodes_pos zero_lt_one⟩

/-- Expected temporal order of accuracy of `SDC(M, K)`: each correction sweep adds one order of
accuracy (plus one when performing the final collocation update), capped at the underlying
quadrature order (`2M` for Gauss–Legendre, `2M - 1` for Gauss–Radau, `2M - 2` for Gauss–Lobatto). -/
def sdcExpectedOrder (sch : SDCScheme) : ℕ :=
  let quadOrder := match sch.rule with
    | .gaussLegendre => 2 * sch.nodes
    | .gaussRadau => 2 * sch.nodes - 1
    | .gaussLobatto => 2 * sch.nodes - 2
  let sweepOrder := if sch.finalUpdate then sch.sweeps + 1 else sch.sweeps
  min quadOrder sweepOrder

/-- For right-endpoint Gauss–Radau nodes (`c_{M-1} = 1`), stiff accuracy guarantees that on any
collocation solution `X`, copying the final node `X_{M-1}` coincides identically with evaluating the
final collocation quadrature update (`collocationReadout`). -/
theorem sdcStep_copyFinalNode_eq_collocationReadout_radau
    {E : Type*} [AddCommGroup E] [Module ℝ E] (M : ℕ)
    (F S : E → E) (dt : ℝ) (x₀ : E) (X : Fin (M + 1) → E)
    (hSol : IsCollocationSol (radauRightCollocation M).matrix (fun y ↦ F y + S y) dt x₀ X) :
    collocationReadout (radauRightCollocation M).weights F S dt x₀ X = X (Fin.last M) :=
  collocationReadout_eq_last_of_isStifflyAccurate (radauRightCollocation_isStifflyAccurate M) hSol

/-- For Gauss–Lobatto–Legendre nodes with `M ≥ 2` nodes (`c_{M-1} = 1`), stiff accuracy likewise
identifies final collocation readout with the final node `X_{M-1}` on collocation solutions. -/
theorem sdcStep_copyFinalNode_eq_collocationReadout_lobatto
    {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ} (hM : 1 ≤ M)
    (F S : E → E) (dt : ℝ) (x₀ : E) (X : Fin (M + 1) → E)
    (hSol : IsCollocationSol (lobattoCollocation M).matrix (fun y ↦ F y + S y) dt x₀ X) :
    collocationReadout (lobattoCollocation M).weights F S dt x₀ X = X (Fin.last M) :=
  collocationReadout_eq_last_of_isStifflyAccurate (lobattoCollocation_isStifflyAccurate hM) hSol

/-- By contrast, for Gauss–Legendre collocation nodes, the rightmost node `c_{M-1}` is strictly
less than `1`, explaining why Gauss–Legendre SDC requires the final collocation update step. -/
theorem not_gaussLegendre_last_eq_one (M : ℕ) :
    gaussLegendreUnitNodes M (Fin.last M) ≠ 1 :=
  gaussLegendreUnitNodes_last_ne_one M

/-- Standard `SDC(2, 3)` scheme with Gauss–Legendre nodes, copied initial state, and final
collocation update (used in Sections 3.1, 3.2, 3.3, and 3.4). -/
def sdc23GaussLegendre : SDCScheme :=
  ⟨2, by decide, 3, .gaussLegendre, false, true⟩

/-- Standard `SDC(3, 5)` scheme with Gauss–Legendre nodes, copied initial state, and final
collocation update (used in Section 3.1). -/
def sdc35GaussLegendre : SDCScheme :=
  ⟨3, by decide, 5, .gaussLegendre, false, true⟩

/-- Standard `SDC(4, 7)` scheme with Gauss–Legendre nodes, copied initial state, and final
collocation update (used in Section 3.1). -/
def sdc47GaussLegendre : SDCScheme :=
  ⟨4, by decide, 7, .gaussLegendre, false, true⟩

/-- `SDC(2, 3)` scheme with Gauss–Radau nodes and no final collocation update (used for `p = 1` in
Section 3.2). -/
def sdc23GaussRadau : SDCScheme :=
  ⟨2, by decide, 3, .gaussRadau, false, false⟩

/-- `SDC(3, 5)` scheme with Gauss–Radau nodes and no final collocation update (used for `p = 3` in
Section 3.2). -/
def sdc35GaussRadau : SDCScheme :=
  ⟨3, by decide, 5, .gaussRadau, false, false⟩

/-- `SDC(4, 7)` scheme with Gauss–Radau nodes and no final collocation update (used for `p = 5` in
Section 3.2). -/
def sdc47GaussRadau : SDCScheme :=
  ⟨4, by decide, 7, .gaussRadau, false, false⟩

/-- Gauss–Legendre `SDC(2, 3)` achieves temporal order `4` (Section 3.1 & Section 3.2). -/
theorem sdcExpectedOrder_sdc23GaussLegendre : sdcExpectedOrder sdc23GaussLegendre = 4 := rfl

/-- Gauss–Legendre `SDC(3, 5)` achieves temporal order `6` (Section 3.1). -/
theorem sdcExpectedOrder_sdc35GaussLegendre : sdcExpectedOrder sdc35GaussLegendre = 6 := rfl

/-- Gauss–Legendre `SDC(4, 7)` achieves temporal order `8` (Section 3.1). -/
theorem sdcExpectedOrder_sdc47GaussLegendre : sdcExpectedOrder sdc47GaussLegendre = 8 := rfl

/-- Gauss–Radau `SDC(2, 3)` without final readout achieves temporal order `3` (Section 3.2). -/
theorem sdcExpectedOrder_sdc23GaussRadau : sdcExpectedOrder sdc23GaussRadau = 3 := rfl

/-- Gauss–Radau `SDC(3, 5)` without final readout achieves temporal order `5` (Section 3.2). -/
theorem sdcExpectedOrder_sdc35GaussRadau : sdcExpectedOrder sdc35GaussRadau = 5 := rfl

/-- Gauss–Radau `SDC(4, 7)` without final readout achieves temporal order `7` (Section 3.2). -/
theorem sdcExpectedOrder_sdc47GaussRadau : sdcExpectedOrder sdc47GaussRadau = 7 := rfl

/-! ### 3. Iterative Solver Parameters, Preconditioner Pairings, and Steady Fixed Points -/

/-- Nonlinear Newton linesearch absolute tolerance `tol_a^{nl} = 10^{-4}` (Section 2.4). -/
def nonlinearSolverAbsTol : ℝ := 1e-4

/-- Nonlinear Newton linesearch relative tolerance `tol_r^{nl} = 10^{-4}` (Section 2.4). -/
def nonlinearSolverRelTol : ℝ := 1e-4

/-- Linear GMRES absolute tolerance `tol_a^l = 10^{-4}` (Section 2.4). -/
def linearSolverAbsTol : ℝ := 1e-4

/-- Linear GMRES relative tolerance `tol_r^l = 10^{-4}` (Section 2.4). -/
def linearSolverRelTol : ℝ := 1e-4

/-- Number of implicit nonlinear nodal solves `(M) × (K)` per timestep in Algorithm 1. -/
def implicitSolvesPerStep (sch : SDCScheme) : ℕ := sch.nodes * sch.sweeps

/-- Explicit slow preconditioner `Q_Δ^{EE}` used across the Section 3 benchmark tests. -/
def benchmarkExplicitPrecond {N : ℕ} (ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  qDeltaEE ξ

/-- Weiser `LU` implicit preconditioner `Q_Δ^{LU} = U^T` used in Sections 3.2, 3.3, and 3.4. -/
def benchmarkLUImplicitPrecond {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  qDeltaLU U

/-- Parallelizable diagonal implicit preconditioner `Q_Δ^{MIN-SR-FLEX}` used in Section 3.3. -/
noncomputable def bubbleParallelImplicitPrecond {N : ℕ} (ξ : Fin N → ℝ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  qDeltaMinSRFlex ξ k

/-- Parallelizable diagonal explicit preconditioner `Q_Δ^{MIN-SR-NS}` used in Section 3.3. -/
noncomputable def bubbleParallelExplicitPrecond {N : ℕ} (ξ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  qDeltaMinSRNS ξ

/-- For any stationary state `F(x₀) + S(x₀) = 0` in `PrognosticFields`, collocation matrix `Q`,
lower-triangular `QImp`, and strictly lower-triangular `QExp`, copying `x₀` across all `N`
collocation nodes is an exact fixed point of the FWSW nodal sweep (`IsFWSWNodalSweep`). -/
theorem fwsw_moist_steady_fixed_point {N : ℕ}
    {Q QImp QExp : Matrix (Fin N) (Fin N) ℝ}
    (hImp : ∀ i j : Fin N, i < j → QImp i j = 0)
    (hExp : ∀ i j : Fin N, i ≤ j → QExp i j = 0)
    (C : MoistGasConstants) (f : ℝ) (S_θ S_mv S_mc : (Fin 3 → ℝ) → ℝ)
    (dt : ℝ) (x₀ : PrognosticFields)
    (hSteady : eulerFastOp C f x₀ + eulerSlowOp S_θ S_mv S_mc x₀ = 0) :
    IsFWSWNodalSweep Q QImp QExp (eulerFastOp C f) (eulerSlowOp S_θ S_mv S_mc) dt x₀
      (fun _ ↦ x₀) (fun _ ↦ x₀) := by
  rw [isFWSWNodalSweep_self_iff_isCollocationSol hImp hExp]
  intro m
  simp [-smul_add, hSteady]

end Papers.arxiv_2505_15985
