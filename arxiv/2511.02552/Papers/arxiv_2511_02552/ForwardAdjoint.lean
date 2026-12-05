module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Daniel Walter, Max von
   Danwitz, Alexander Popp, "Sparse Source Identification in Transient Advection-Diffusion
   Problems with a Primal-Dual-Active-Point Strategy", arXiv:2511.02552,
   https://arxiv.org/abs/2511.02552v2, DOI: https://doi.org/10.1016/j.cma.2026.118854. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.Gradient

/-!
# Forward Advection–Diffusion Problem, Space–Time Observations, and Backward Adjoint Duality

This module formalizes in Lean with standard axioms the continuous forward and backward PDEs,
space–time observation operators, moving-sensor benchmark geometry, and drifted Gauss–Weierstrass
operators from Marco Mattuschka, Daniel Walter, Max von Danwitz, and Alexander Popp, *Sparse Source
Identification in Transient Advection-Diffusion Problems with a Primal-Dual-Active-Point Strategy*
(`arXiv:2511.02552v2`).

## Main declarations

* `AdvectionDiffusion.outflowBoundary`, `AdvectionDiffusion.characteristicBoundary`,
  `AdvectionDiffusion.inflowBoundary`, `AdvectionDiffusion.neumannOutflowBoundary`,
  `AdvectionDiffusion.IsSteadyNavierStokesWindOn`: boundary partition and Navier–Stokes winds.
* `AdvectionDiffusion.forwardResidual`, `AdvectionDiffusion.IsClassicalForwardSolOn`,
  `AdvectionDiffusion.IsInflowVanishingTest`, `AdvectionDiffusion.IsInflowVanishingSpaceTimeTest`,
  `AdvectionDiffusion.SatisfiesWeakForwardForm`,
  `AdvectionDiffusion.euclideanOpenBox_satisfiesWeakForwardForm_of_isClassicalForwardSolOn`:
  forward PDE $(\mathcal{P}_{\mathcal{K}})$, weak form, and box integration-by-parts consistency.
* `AdvectionDiffusion.adjointResidual`, `AdvectionDiffusion.adjointOutflowFlux`,
  `AdvectionDiffusion.timeReverse`, `AdvectionDiffusion.forwardResidual_neg_wind_timeReverse`:
  backward adjoint $(\mathcal{P}_{\mathcal{Q}})$, solenoidal divergence identity, and time reversal.
* `AdvectionDiffusion.obsClosedBallCover`, `AdvectionDiffusion.spaceTimeObsCLM`,
  `AdvectionDiffusion.norm_spaceTimeObsCLM`, `AdvectionDiffusion.misfitVec`,
  `AdvectionDiffusion.benchmarkMovingSensor`,
  `AdvectionDiffusion.benchmarkMovingSensor_coord_mem_Ioo`: sensor ball cover, observation operator
  with norm $\sqrt{N_{\mathrm{obs}}}$, misfit vector, and moving-sensor trajectory bounds.
* `AdvectionDiffusion.driftedHeatKernel`,
  `AdvectionDiffusion.forwardResidual_driftedHeatKernel_eq_zero`,
  `AdvectionDiffusion.driftedHeatKernel_eq_of_finrank_eq_two`,
  `AdvectionDiffusion.driftedInitialStateCLM`, `AdvectionDiffusion.driftedAdjointZero`,
  `AdvectionDiffusion.inner_spaceTimeObsCLM_driftedInitialStateCLM_eq_integral_driftedAdjointZero`:
  drifted Gauss–Weierstrass fundamental solution and concrete initial-state / adjoint duality.

## Source correspondence

* `main.tex`: Section 2.1 (`\label{sec:background}`,
  `\eqref{eq:forward_equation}`, `\eqref{eq:adjoint_equation}`), Section 4
  (`\label{sec:discretization}`, lines 493–509, 522–526, Figure 6 `\label{fig:convergence}`), and
  Section 5.1 (`\eqref{eq:INS_strong}`, Figure 9 `\label{fig:example_baseline_moving_initial}`).

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2511_02552
namespace AdvectionDiffusion
open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Section 1: Domain boundary partition and steady Navier–Stokes wind fields -/

section BoundaryPartition
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Outflow boundary $\Gamma_+$ where $\langle v(x), n(x) \rangle > 0$ on $\partial\Omega$. -/
def outflowBoundary (Ω : Set E) (v normal : E → E) : Set E :=
  {x ∈ frontier Ω | 0 < ⟪v x, normal x⟫_ℝ}
/-- Characteristic boundary $\Gamma_0$ with $\langle v(x), n(x) \rangle = 0$ on $\partial\Omega$. -/
def characteristicBoundary (Ω : Set E) (v normal : E → E) : Set E :=
  {x ∈ frontier Ω | ⟪v x, normal x⟫_ℝ = 0}
/-- Inflow boundary $\Gamma_-$ where $\langle v(x), n(x) \rangle < 0$ on $\partial\Omega$. -/
def inflowBoundary (Ω : Set E) (v normal : E → E) : Set E :=
  {x ∈ frontier Ω | ⟪v x, normal x⟫_ℝ < 0}
/-- Combined Neumann outflow-characteristic boundary $\Gamma_+ \cup \Gamma_0$. -/
def neumannOutflowBoundary (Ω : Set E) (v normal : E → E) : Set E :=
  outflowBoundary Ω v normal ∪ characteristicBoundary Ω v normal

theorem outflowBoundary_def (Ω : Set E) (v normal : E → E) :
    outflowBoundary Ω v normal = {x ∈ frontier Ω | 0 < ⟪v x, normal x⟫_ℝ} := rfl
theorem characteristicBoundary_def (Ω : Set E) (v normal : E → E) :
    characteristicBoundary Ω v normal = {x ∈ frontier Ω | ⟪v x, normal x⟫_ℝ = 0} := rfl
theorem inflowBoundary_def (Ω : Set E) (v normal : E → E) :
    inflowBoundary Ω v normal = {x ∈ frontier Ω | ⟪v x, normal x⟫_ℝ < 0} := rfl
theorem neumannOutflowBoundary_def (Ω : Set E) (v normal : E → E) :
    neumannOutflowBoundary Ω v normal =
      outflowBoundary Ω v normal ∪ characteristicBoundary Ω v normal := rfl

@[simp, grind =] theorem mem_outflowBoundary_iff {Ω : Set E} {v normal : E → E} {x : E} :
    x ∈ outflowBoundary Ω v normal ↔ x ∈ frontier Ω ∧ 0 < ⟪v x, normal x⟫_ℝ := Iff.rfl
@[simp, grind =] theorem mem_characteristicBoundary_iff {Ω : Set E} {v normal : E → E} {x : E} :
    x ∈ characteristicBoundary Ω v normal ↔ x ∈ frontier Ω ∧ ⟪v x, normal x⟫_ℝ = 0 := Iff.rfl
@[simp, grind =] theorem mem_inflowBoundary_iff {Ω : Set E} {v normal : E → E} {x : E} :
    x ∈ inflowBoundary Ω v normal ↔ x ∈ frontier Ω ∧ ⟪v x, normal x⟫_ℝ < 0 := Iff.rfl

/-- The combined Neumann boundary $\Gamma_+ \cup \Gamma_0$ consists of frontier points with
$\langle v(x), n(x) \rangle \ge 0$. -/
theorem neumannOutflowBoundary_eq (Ω : Set E) (v normal : E → E) :
    neumannOutflowBoundary Ω v normal = {x ∈ frontier Ω | 0 ≤ ⟪v x, normal x⟫_ℝ} := by
  ext x; simp only [neumannOutflowBoundary_def, mem_union, mem_outflowBoundary_iff,
    mem_characteristicBoundary_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨hx, hp⟩ ↦ ⟨hx, hp.le⟩) (fun ⟨hx, hz⟩ ↦ ⟨hx, hz.symm.le⟩),
    fun ⟨hx, hn⟩ ↦ (lt_or_eq_of_le hn).elim (fun hp ↦ Or.inl ⟨hx, hp⟩)
      (fun hz ↦ Or.inr ⟨hx, hz.symm⟩)⟩

@[simp, grind =] theorem mem_neumannOutflowBoundary_iff {Ω : Set E} {v normal : E → E} {x : E} :
    x ∈ neumannOutflowBoundary Ω v normal ↔ x ∈ frontier Ω ∧ 0 ≤ ⟪v x, normal x⟫_ℝ := by
  rw [neumannOutflowBoundary_eq]; rfl

/-- The outflow boundary $\Gamma_+$ and characteristic boundary $\Gamma_0$ are disjoint. -/
theorem disjoint_outflowBoundary_characteristicBoundary (Ω : Set E) (v normal : E → E) :
    Disjoint (outflowBoundary Ω v normal) (characteristicBoundary Ω v normal) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.2]
/-- The outflow boundary $\Gamma_+$ and inflow boundary $\Gamma_-$ are disjoint. -/
theorem disjoint_outflowBoundary_inflowBoundary (Ω : Set E) (v normal : E → E) :
    Disjoint (outflowBoundary Ω v normal) (inflowBoundary Ω v normal) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.2]
/-- The characteristic boundary $\Gamma_0$ and inflow boundary $\Gamma_-$ are disjoint. -/
theorem disjoint_characteristicBoundary_inflowBoundary (Ω : Set E) (v normal : E → E) :
    Disjoint (characteristicBoundary Ω v normal) (inflowBoundary Ω v normal) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.2]
/-- The combined Neumann boundary $\Gamma_+ \cup \Gamma_0$ and $\Gamma_-$ are disjoint. -/
theorem disjoint_neumannOutflowBoundary_inflowBoundary (Ω : Set E) (v normal : E → E) :
    Disjoint (neumannOutflowBoundary Ω v normal) (inflowBoundary Ω v normal) :=
  Disjoint.union_left (disjoint_outflowBoundary_inflowBoundary Ω v normal)
    (disjoint_characteristicBoundary_inflowBoundary Ω v normal)

/-- The outflow, characteristic, and inflow subsets exhaust $\partial \Omega$. -/
theorem outflowBoundary_union_characteristicBoundary_union_inflowBoundary
    (Ω : Set E) (v normal : E → E) :
    outflowBoundary Ω v normal ∪ characteristicBoundary Ω v normal ∪ inflowBoundary Ω v normal =
      frontier Ω := by
  ext x; simp only [mem_union, mem_outflowBoundary_iff, mem_characteristicBoundary_iff,
    mem_inflowBoundary_iff]
  refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hx ↦ ?_⟩
  rcases lt_trichotomy 0 ⟪v x, normal x⟫_ℝ with hp | hz | hn
  · exact Or.inl (Or.inl ⟨hx, hp⟩)
  · exact Or.inl (Or.inr ⟨hx, hz.symm⟩)
  · exact Or.inr ⟨hx, hn⟩
end BoundaryPartition

section SteadyNavierStokesWind
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Stationary classical incompressible Navier–Stokes wind-pressure pair $(v, \rho)$ on $\Omega$
with viscosity $\nu$ and Dirichlet trace $g$ on $\Gamma_D$. -/
def IsSteadyNavierStokesWindOn (ν : ℝ) (Ω Γ_D : Set E) (g v : E → E) (ρ : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧ TauCeti.PDE.IsClassicalDivergenceFreeOn Ω v ∧ DifferentiableOn ℝ ρ Ω ∧
    (∀ x ∈ Ω, -(ν • Δ v x) + TauCeti.PDE.directionalConvection v v x + ∇ ρ x = 0) ∧
    ∀ x ∈ Γ_D, v x = g x

@[grind =] theorem isSteadyNavierStokesWindOn_iff {ν : ℝ} {Ω Γ_D : Set E} {g v : E → E}
    {ρ : E → ℝ} : IsSteadyNavierStokesWindOn ν Ω Γ_D g v ρ ↔
      ContDiffOn ℝ 2 v Ω ∧ TauCeti.PDE.IsClassicalDivergenceFreeOn Ω v ∧ DifferentiableOn ℝ ρ Ω ∧
        (∀ x ∈ Ω, -(ν • Δ v x) + TauCeti.PDE.directionalConvection v v x + ∇ ρ x = 0) ∧
        ∀ x ∈ Γ_D, v x = g x := Iff.rfl

/-- Every stationary incompressible Navier–Stokes wind field on $\Omega$ is divergence-free. -/
theorem IsSteadyNavierStokesWindOn.isClassicalDivergenceFreeOn
    {ν : ℝ} {Ω Γ_D : Set E} {g v : E → E} {ρ : E → ℝ}
    (h : IsSteadyNavierStokesWindOn ν Ω Γ_D g v ρ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω v := h.2.1

/-- Equivalence between `IsSteadyNavierStokesWindOn` and stationary solutions of
`TauCeti.PDE.IsClassicalNavierStokesOn` with zero body force and Dirichlet trace $g$. -/
theorem isSteadyNavierStokesWindOn_iff_isClassicalNavierStokesOn
    {ν : ℝ} {Ω Γ_D : Set E} {g v : E → E} {ρ : E → ℝ} :
    IsSteadyNavierStokesWindOn ν Ω Γ_D g v ρ ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν 0 univ Ω (fun q ↦ v q.2) (fun q ↦ ρ q.2) ∧
        ∀ x ∈ Γ_D, v x = g x := by
  rw [isSteadyNavierStokesWindOn_iff, TauCeti.PDE.isClassicalNavierStokesOn_iff]
  refine ⟨fun ⟨hv2, hdiv, hρ, hpde, hbc⟩ ↦ ⟨fun t _ ↦ ⟨hv2, hdiv, hρ, fun x hx ↦
    ⟨differentiableAt_const (v x), ?_⟩⟩, hbc⟩, fun ⟨hns, hbc⟩ ↦ ?_⟩
  · rw [deriv_const t (v x), Pi.zero_apply, zero_add]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hpde x hx
  · obtain ⟨hv2, hdiv, hρ, hpde⟩ := hns 0 trivial
    refine ⟨hv2, hdiv, hρ, fun x hx ↦ ?_, hbc⟩
    have h0 := (hpde x hx).2; rw [deriv_const (0 : ℝ) (v x), Pi.zero_apply, zero_add] at h0
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h0

/-- Planar Couette shear $(x_0, x_1) \mapsto (x_1, 0)$ with zero pressure is a stationary
incompressible Navier–Stokes wind field on any $\Omega \subseteq \mathbb{R}^2$. -/
theorem isSteadyNavierStokesWindOn_planarShearVelocity_id
    (ν : ℝ) (Ω Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSteadyNavierStokesWindOn ν Ω Γ_D
      (TauCeti.PDE.planarShearVelocity id) (TauCeti.PDE.planarShearVelocity id) 0 := by
  rw [isSteadyNavierStokesWindOn_iff_isClassicalNavierStokesOn]
  have hns := TauCeti.PDE.isClassicalNavierStokesOn_planarShearVelocity_id ν
  rw [TauCeti.PDE.isClassicalNavierStokesOn_iff] at hns ⊢
  refine ⟨fun t ht ↦ ?_, fun _ _ ↦ rfl⟩
  obtain ⟨hv2, hdiv, hρ, hpde⟩ := hns t ht
  exact ⟨hv2.mono (subset_univ Ω), hdiv.mono (subset_univ Ω), hρ.mono (subset_univ Ω),
    fun x _ ↦ hpde x trivial⟩
end SteadyNavierStokesWind

/-! ### Section 2: Forward advection–diffusion problem and space–time weak formulation -/

section ForwardProblem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise space–time residual $\partial_t u(t, x) - \kappa \Delta u(t)(x) +
\langle v(x), \nabla u(t)(x) \rangle$ of the forward advection–diffusion operator. -/
def forwardResidual (κ : ℝ) (v : E → E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ u s x) t - κ * Δ (u t) x + ⟪v x, ∇ (u t) x⟫_ℝ
theorem forwardResidual_def (κ : ℝ) (v : E → E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    forwardResidual κ v u t x = deriv (fun s ↦ u s x) t - κ * Δ (u t) x + ⟪v x, ∇ (u t) x⟫_ℝ := rfl
@[simp, grind =] theorem forwardResidual_apply (κ : ℝ) (v : E → E) (u : ℝ → E → ℝ) (t : ℝ) (x : E) :
    forwardResidual κ v u t x = deriv (fun s ↦ u s x) t - κ * Δ (u t) x + ⟪v x, ∇ (u t) x⟫_ℝ := rfl

/-- Classical solution predicate for the forward advection–diffusion initial-boundary value problem
$(\mathcal{P}_{\mathcal{K}})$ on $(0, T) \times \Omega$. -/
def IsClassicalForwardSolOn (κ T : ℝ) (Ω : Set E) (v normal : E → E)
    (mI mC : E → ℝ) (u : ℝ → E → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        forwardResidual κ v u t x = mC x) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ neumannOutflowBoundary Ω v normal,
      DifferentiableAt ℝ (u t) x ∧ κ * ⟪∇ (u t) x, normal x⟫_ℝ = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ inflowBoundary Ω v normal, u t x = 0) ∧
    ∀ x ∈ Ω, u 0 x = mI x

@[grind =] theorem isClassicalForwardSolOn_iff {κ T : ℝ} {Ω : Set E} {v normal : E → E}
    {mI mC : E → ℝ} {u : ℝ → E → ℝ} :
    IsClassicalForwardSolOn κ T Ω v normal mI mC u ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
            forwardResidual κ v u t x = mC x) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ neumannOutflowBoundary Ω v normal,
          DifferentiableAt ℝ (u t) x ∧ κ * ⟪∇ (u t) x, normal x⟫_ℝ = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ inflowBoundary Ω v normal, u t x = 0) ∧
        ∀ x ∈ Ω, u 0 x = mI x := Iff.rfl

/-- Space–time weak formulation of $(\mathcal{P}_{\mathcal{K}})$ against $(\varphi, \varphi_0)$. -/
def SatisfiesWeakForwardForm [MeasurableSpace E] [BorelSpace E]
    (κ T : ℝ) (Ω : Set E) (v : E → E) (u : ℝ → E → ℝ) (mI mC : E → ℝ)
    (φ : ℝ → E → ℝ) (φ₀ : E → ℝ) : Prop :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      ((deriv (fun s ↦ u s x) t + ⟪v x, ∇ (u t) x⟫_ℝ) * φ t x +
        κ * ⟪∇ (u t) x, ∇ (φ t) x⟫_ℝ)) + ∫ x in Ω, u 0 x * φ₀ x =
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, mC x * φ t x) + ∫ x in Ω, mI x * φ₀ x
@[grind =] theorem satisfiesWeakForwardForm_iff [MeasurableSpace E] [BorelSpace E]
    {κ T : ℝ} {Ω : Set E} {v : E → E} {u : ℝ → E → ℝ} {mI mC : E → ℝ}
    {φ : ℝ → E → ℝ} {φ₀ : E → ℝ} : SatisfiesWeakForwardForm κ T Ω v u mI mC φ φ₀ ↔
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          ((deriv (fun s ↦ u s x) t + ⟪v x, ∇ (u t) x⟫_ℝ) * φ t x +
            κ * ⟪∇ (u t) x, ∇ (φ t) x⟫_ℝ)) + ∫ x in Ω, u 0 x * φ₀ x =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, mC x * φ t x) + ∫ x in Ω, mI x * φ₀ x := Iff.rfl
end ForwardProblem

section InflowTest
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Spatial test function vanishing on $\Gamma_-$, with continuous value and gradient on
$\overline{\Omega}$ and Fréchet differentiability on $\Omega$. -/
def IsInflowVanishingTest (Ω : Set E) (v normal : E → E) (φ₀ : E → ℝ) : Prop :=
  (∀ x ∈ Ω, DifferentiableAt ℝ φ₀ x) ∧ ContinuousOn φ₀ (closure Ω) ∧
    ContinuousOn (∇ φ₀) (closure Ω) ∧ ∀ x ∈ inflowBoundary Ω v normal, φ₀ x = 0
@[grind =] theorem isInflowVanishingTest_iff {Ω : Set E} {v normal : E → E} {φ₀ : E → ℝ} :
    IsInflowVanishingTest Ω v normal φ₀ ↔
      (∀ x ∈ Ω, DifferentiableAt ℝ φ₀ x) ∧ ContinuousOn φ₀ (closure Ω) ∧
        ContinuousOn (∇ φ₀) (closure Ω) ∧ ∀ x ∈ inflowBoundary Ω v normal, φ₀ x = 0 := Iff.rfl

/-- Every globally $C^1$ function vanishing on $\Gamma_-$ belongs to `IsInflowVanishingTest`. -/
theorem IsInflowVanishingTest.of_contDiff {Ω : Set E} {v normal : E → E} {φ₀ : E → ℝ}
    (hφ₀ : ContDiff ℝ 1 φ₀) (hbc : ∀ x ∈ inflowBoundary Ω v normal, φ₀ x = 0) :
    IsInflowVanishingTest Ω v normal φ₀ :=
  ⟨fun x _ ↦ hφ₀.differentiable one_ne_zero x, hφ₀.continuous.continuousOn,
    (hφ₀.continuous_gradient one_ne_zero).continuousOn, hbc⟩

/-- Space–time test function $\varphi$ whose slices on $(0, T)$ lie in `IsInflowVanishingTest`. -/
def IsInflowVanishingSpaceTimeTest (T : ℝ) (Ω : Set E) (v normal : E → E)
    (φ : ℝ → E → ℝ) : Prop := ∀ t ∈ Ioo 0 T, IsInflowVanishingTest Ω v normal (φ t)
@[grind =] theorem isInflowVanishingSpaceTimeTest_iff {T : ℝ} {Ω : Set E} {v normal : E → E}
    {φ : ℝ → E → ℝ} : IsInflowVanishingSpaceTimeTest T Ω v normal φ ↔
      ∀ t ∈ Ioo 0 T, IsInflowVanishingTest Ω v normal (φ t) := Iff.rfl
end InflowTest

section BoxWeakConsistency
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Open coordinate box $\prod_i (a_i, b_i)$ in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanOpenBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}
/-- Outward coordinate-face normal vector field on `euclideanOpenBox a b`. -/
def boxOutwardNormal {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if b i ≤ x i then 1 else if x i ≤ a i then -1 else 0

@[simp, grind =] theorem mem_euclideanOpenBox_iff {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ euclideanOpenBox a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) :=
  Iff.rfl

/-- `euclideanOpenBox a b` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_euclideanOpenBox {d : ℕ} (a b : Fin d → ℝ) : IsOpen (euclideanOpenBox a b) := by
  have hpre : euclideanOpenBox a b =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.pi univ fun i ↦ Ioo (a i) (b i)) := by ext; simp
  exact hpre ▸ (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- For $a_i < b_i$, `closure (euclideanOpenBox a b) = {x | ∀ i, x i ∈ [a i, b i]}`. -/
theorem closure_euclideanOpenBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    closure (euclideanOpenBox a b) = {x | ∀ i, x i ∈ Icc (a i) (b i)} := by
  let hhomeo := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have hpre : euclideanOpenBox a b = hhomeo ⁻¹' (Set.pi univ fun i ↦ Ioo (a i) (b i)) := by
    ext; simp [hhomeo]
  rw [hpre, ← hhomeo.preimage_closure, closure_pi_set]
  ext x; simp [hhomeo, Pi.le_def, forall_and, fun i ↦ closure_Ioo (hab i).ne]

private lemma integrableOn_box {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) {g : Euc d → ℝ}
    (hg : ContinuousOn g (closure (euclideanOpenBox a b))) :
    IntegrableOn g (euclideanOpenBox a b) := by
  have hpre : closure (euclideanOpenBox a b) = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Icc a b := by
    rw [closure_euclideanOpenBox hab]; ext; simp [Pi.le_def, forall_and]
  exact (hg.integrableOn_compact
    (hpre ▸ (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      isCompact_Icc)).mono_set subset_closure

private lemma grad_coord {d : ℕ} (g : Euc d → ℝ) (p : Euc d) (i : Fin d) :
    (∇ g p) i = fderiv ℝ g p (EuclideanSpace.single i 1) := by
  have h : ⟪∇ g p, EuclideanSpace.single i 1⟫_ℝ = fderiv ℝ g p (EuclideanSpace.single i 1) :=
    inner_gradient_left
  rwa [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h

private lemma insertNth_mem_frontier {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (i : Fin (n + 1)) {c : ℝ} (hc_cl : c ∈ Icc (a i) (b i)) (hc_op : c ∉ Ioo (a i) (b i))
    {y : Fin n → ℝ} (hy : ∀ j, y j ∈ Ioo (a (i.succAbove j)) (b (i.succAbove j))) :
    WithLp.toLp 2 (i.insertNth c y) ∈ frontier (euclideanOpenBox a b) := by
  rw [(isOpen_euclideanOpenBox a b).frontier_eq, closure_euclideanOpenBox hab]
  exact ⟨fun k ↦ i.succAboveCases (by simpa using hc_cl)
    (fun j ↦ by simpa using Ioo_subset_Icc_self (hy j)) k, fun hz ↦ hc_op (by simpa using hz i)⟩

private lemma boundary_flux_mul_test_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ} {Ω : Set E} {v normal : E → E} {w ψ : E → ℝ}
    (hneu : ∀ x ∈ neumannOutflowBoundary Ω v normal,
      DifferentiableAt ℝ w x ∧ κ * ⟪∇ w x, normal x⟫_ℝ = 0)
    (hinf : ∀ x ∈ inflowBoundary Ω v normal, ψ x = 0) {x : E} (hx : x ∈ frontier Ω) :
    (κ * ⟪∇ w x, normal x⟫_ℝ) * ψ x = 0 := by
  rw [← outflowBoundary_union_characteristicBoundary_union_inflowBoundary Ω v normal,
    ← neumannOutflowBoundary_def] at hx
  exact hx.elim (fun hxn ↦ by rw [(hneu x hxn).2, zero_mul])
    (fun hxi ↦ by rw [hinf x hxi, mul_zero])

private lemma box_green_first_identity {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    {κ : ℝ} {v : Euc (n + 1) → Euc (n + 1)} {w ψ : Euc (n + 1) → ℝ}
    (hw_c2 : ∀ p ∈ euclideanOpenBox a b, ContDiffAt ℝ 2 w p)
    (hw_grad : ContinuousOn (∇ w) (closure (euclideanOpenBox a b)))
    (hw_lap : ContinuousOn (Δ w) (closure (euclideanOpenBox a b)))
    (hneu : ∀ p ∈ neumannOutflowBoundary (euclideanOpenBox a b) v (boxOutwardNormal a b),
      DifferentiableAt ℝ w p ∧ κ * ⟪∇ w p, boxOutwardNormal a b p⟫_ℝ = 0)
    (hψ : IsInflowVanishingTest (euclideanOpenBox a b) v (boxOutwardNormal a b) ψ) :
    (∫ p in euclideanOpenBox a b, κ * ⟪∇ w p, ∇ ψ p⟫_ℝ) =
      ∫ p in euclideanOpenBox a b, (-κ * Δ w p) * ψ p := by
  let Ω := euclideanOpenBox a b
  let eE := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearEquiv
  have heE (x : Fin (n + 1) → ℝ) : eE x = WithLp.toLp 2 x := rfl
  have hmap : ∀ x ∈ Icc a b, eE x ∈ closure Ω := fun x hx ↦ by
    rw [closure_euclideanOpenBox hab]; exact fun i ↦ ⟨hx.1 i, hx.2 i⟩
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦ κ * ψ (eE x) * (∇ w (eE x)) i
  let g_i : Fin (n + 1) → Euc (n + 1) → ℝ := fun i p ↦ fderiv ℝ w p (EuclideanSpace.single i 1)
  let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x ↦ κ • ((g_i i (eE x)) • ((fderiv ℝ ψ (eE x)).comp eE.toContinuousLinearMap) +
      ψ (eE x) • ((fderiv ℝ (g_i i) (eE x)).comp eE.toContinuousLinearMap))
  have hCf (i : Fin (n + 1)) : ContinuousOn (f i) (Icc a b) :=
    (continuousOn_const.mul (hψ.2.1.comp eE.continuous.continuousOn hmap)).mul
      ((PiLp.continuous_apply 2 _ i).continuousOn.comp
        (hw_grad.comp eE.continuous.continuousOn hmap) (mapsTo_univ _ _))
  have hDf : ∀ x ∈ (Set.pi univ fun i ↦ Ioo (a i) (b i)) \ (∅ : Set (Fin (n + 1) → ℝ)),
      ∀ i, HasFDerivAt (f i) (f' i x) x := fun x hx i ↦ by
    have hpΩ : eE x ∈ Ω := fun j ↦ hx.1 j trivial
    have hψ_d := (hψ.1 (eE x) hpΩ).hasFDerivAt.comp x eE.hasFDerivAt
    have hw_fd := ((hw_c2 (eE x) hpΩ).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
    have hgi_d : HasFDerivAt (fun y ↦ g_i i (eE y))
        ((fderiv ℝ (g_i i) (eE x)).comp eE.toContinuousLinearMap) x :=
      (hw_fd.clm_apply (differentiableAt_const (EuclideanSpace.single i 1))).hasFDerivAt.comp
        x eE.hasFDerivAt
    have hfeq : f i = fun y ↦ κ * (ψ (eE y) * g_i i (eE y)) := by
      ext y; dsimp only [f, g_i]; rw [grad_coord]; ring
    rw [hfeq]; refine ((hψ_d.mul hgi_d).const_mul κ).congr_fderiv ?_
    ext; simp only [f', smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Function.comp_apply, smul_eq_mul]; ring
  have hsum_eq : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)),
      (∑ i : Fin (n + 1), f' i x (Pi.single i 1)) =
        κ * ⟪∇ w (eE x), ∇ ψ (eE x)⟫_ℝ + κ * Δ w (eE x) * ψ (eE x) := fun x hx ↦ by
    have hw_fd := ((hw_c2 (eE x) fun j ↦ hx j trivial).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    have he_s (i : Fin (n + 1)) : eE (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j; simp [heE, EuclideanSpace.single]
    have hterm (i : Fin (n + 1)) : f' i x (Pi.single i 1) =
        κ * ((∇ w (eE x)) i * (∇ ψ (eE x)) i) + κ * ψ (eE x) *
          fderiv ℝ (fun p ↦ fderiv ℝ w p (EuclideanSpace.single i 1)) (eE x)
            (EuclideanSpace.single i 1) := by
      simp only [f', smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, he_s, ← grad_coord, smul_eq_mul, g_i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hgi : (∑ i, (∇ w (eE x)) i * (∇ ψ (eE x)) i) = ⟪∇ w (eE x), ∇ ψ (eE x)⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
    have hlap : (∑ i, fderiv ℝ (fun p ↦ fderiv ℝ w p (EuclideanSpace.single i 1))
        (eE x) (EuclideanSpace.single i 1)) = Δ w (eE x) := by
      simpa [EuclideanSpace.basisFun_apply] using (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hw_fd).symm
    rw [hgi, hlap]; ring
  let G : Euc (n + 1) → ℝ := fun p ↦ κ * ⟪∇ w p, ∇ ψ p⟫_ℝ + κ * Δ w p * ψ p
  have hG_c : ContinuousOn G (closure Ω) :=
    (continuousOn_const.mul (hw_grad.inner hψ.2.2.1)).add
      ((continuousOn_const.mul hw_lap).mul hψ.2.1)
  have hIoo_ae : (Set.pi univ fun i ↦ Ioo (a i) (b i)) =ᵐ[volume] Icc a b :=
    BoxIntegral.Box.Ioo_ae_eq_Icc ⟨a, b, hab⟩
  have hsum_ae : (fun x ↦ ∑ i, f' i x (Pi.single i 1)) =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ G (eE x) := by
    rw [← Measure.restrict_congr_set hIoo_ae]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
    exact hsum_eq x hx
  have hHi := ((hG_c.comp eE.continuous.continuousOn hmap).integrableOn_compact
    isCompact_Icc).congr_fun_ae hsum_ae.symm
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b
    (fun i ↦ (hab i).le) f f' ∅ countable_empty hCf hDf hHi
  have hfaces : (∑ i : Fin (n + 1),
      ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let Bf : BoxIntegral.Box (Fin n) := ⟨a ∘ i.succAbove, b ∘ i.succAbove, fun j ↦ hab _⟩
    have hface_ae : (BoxIntegral.Box.Ioo Bf : Set (Fin n → ℝ)) =ᵐ[volume]
        Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := BoxIntegral.Box.Ioo_ae_eq_Icc Bf
    rw [← setIntegral_congr_set hface_ae, ← setIntegral_congr_set hface_ae,
      setIntegral_eq_zero_of_forall_eq_zero, setIntegral_eq_zero_of_forall_eq_zero, sub_self]
    · intro y hy
      have hy' : ∀ j, y j ∈ Ioo (a (i.succAbove j)) (b (i.succAbove j)) := fun j ↦ hy j trivial
      have hz_fr := insertNth_mem_frontier hab i (left_mem_Icc.mpr (hab i).le)
        (fun h ↦ h.1.ne rfl) hy'
      have hz_n : boxOutwardNormal a b (WithLp.toLp 2 (i.insertNth (a i) y)) =
          -EuclideanSpace.single i 1 := by
        ext k; refine i.succAboveCases (by simp [boxOutwardNormal, not_le.mpr (hab i)])
          (fun j ↦ ?_) k
        simp [boxOutwardNormal, not_le.mpr (hy' j).2, not_le.mpr (hy' j).1, i.succAbove_ne j]
      have hvan := boundary_flux_mul_test_eq_zero hneu hψ.2.2.2 hz_fr
      rw [hz_n, inner_neg_right, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real] at hvan
      dsimp only [f]; rw [heE]; linear_combination -hvan
    · intro y hy
      have hy' : ∀ j, y j ∈ Ioo (a (i.succAbove j)) (b (i.succAbove j)) := fun j ↦ hy j trivial
      have hz_fr := insertNth_mem_frontier hab i (right_mem_Icc.mpr (hab i).le)
        (fun h ↦ h.2.ne rfl) hy'
      have hz_n : boxOutwardNormal a b (WithLp.toLp 2 (i.insertNth (b i) y)) =
          EuclideanSpace.single i 1 := by
        ext k; refine i.succAboveCases (by simp [boxOutwardNormal]) (fun j ↦ ?_) k
        simp [boxOutwardNormal, not_le.mpr (hy' j).2, not_le.mpr (hy' j).1, i.succAbove_ne j]
      have hvan := boundary_flux_mul_test_eq_zero hneu hψ.2.2.2 hz_fr
      rw [hz_n, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hvan
      dsimp only [f]; rw [heE]; linear_combination hvan
  rw [hfaces] at hdiv
  have htrans : (∫ p in Ω, G p) = ∫ x in Icc a b, G (eE x) := by
    have hpre : WithLp.toLp 2 ⁻¹' Ω = (Set.pi univ fun i ↦ Ioo (a i) (b i)) := by
      ext; simp [Ω, euclideanOpenBox]
    have hemb := ((PiLp.volume_preserving_toLp (Fin (n + 1))).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding G Ω).symm
    rw [hemb, hpre, setIntegral_congr_set hIoo_ae]; rfl
  have hsplit : (∫ p in Ω, G p) =
      (∫ p in Ω, κ * ⟪∇ w p, ∇ ψ p⟫_ℝ) + ∫ p in Ω, κ * Δ w p * ψ p :=
    integral_add
      (integrableOn_box hab ((continuousOn_const (c := κ)).mul (hw_grad.inner hψ.2.2.1)))
      (integrableOn_box hab (((continuousOn_const (c := κ)).mul hw_lap).mul hψ.2.1))
  have hneg : (∫ p in Ω, (-κ * Δ w p) * ψ p) = -∫ p in Ω, κ * Δ w p * ψ p := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (isOpen_euclideanOpenBox a b).measurableSet fun _ _ ↦ by ring
  linarith [htrans.trans ((integral_congr_ae hsum_ae).symm.trans hdiv), hsplit, hneg]

/-- **Classical-to-weak consistency on Euclidean boxes.** Every classical solution $u$ of
$(\mathcal{P}_{\mathcal{K}})$ on $(0, T) \times \prod_i (a_i, b_i)$ ($T \ge 0$, $a_i < b_i$)
across any dimension $d = n + 1 \ge 1$ whose derivatives $\partial_t u$, $\nabla u$, $\Delta u$,
and wind $v$ extend continuously to $\overline{\Omega}$ satisfies `SatisfiesWeakForwardForm`
against all inflow-vanishing test functions. -/
theorem euclideanOpenBox_satisfiesWeakForwardForm_of_isClassicalForwardSolOn
    {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) {κ T : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {mI mC : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u φ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {φ₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : IsClassicalForwardSolOn κ T (euclideanOpenBox a b) v (boxOutwardNormal a b) mI mC u)
    (hv_cont : ContinuousOn v (closure (euclideanOpenBox a b)))
    (hu_dt_cont : ∀ t ∈ Ioo 0 T,
      ContinuousOn (fun p ↦ deriv (fun s ↦ u s p) t) (closure (euclideanOpenBox a b)))
    (hu_grad_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (∇ (u t)) (closure (euclideanOpenBox a b)))
    (hu_lap_cont : ∀ t ∈ Ioo 0 T, ContinuousOn (Δ (u t)) (closure (euclideanOpenBox a b)))
    (hφ : IsInflowVanishingSpaceTimeTest T (euclideanOpenBox a b) v (boxOutwardNormal a b) φ) :
    SatisfiesWeakForwardForm κ T (euclideanOpenBox a b) v u mI mC φ φ₀ := by
  let Ω := euclideanOpenBox a b
  rw [satisfiesWeakForwardForm_iff]
  have hslice : ∀ t ∈ Ioo 0 T,
      (∫ p in Ω, ((deriv (fun s ↦ u s p) t + ⟪v p, ∇ (u t) p⟫_ℝ) * φ t p +
          κ * ⟪∇ (u t) p, ∇ (φ t) p⟫_ℝ)) = ∫ p in Ω, mC p * φ t p := fun t ht ↦ by
    have hgreen := box_green_first_identity hab (fun p hp ↦ (hu.1 t ht p hp).2.1)
      (hu_grad_cont t ht) (hu_lap_cont t ht) (hu.2.1 t ht) (hφ t ht)
    have hint_adv : IntegrableOn
        (fun p ↦ (deriv (fun s ↦ u s p) t + ⟪v p, ∇ (u t) p⟫_ℝ) * φ t p) Ω :=
      integrableOn_box hab
        (((hu_dt_cont t ht).add (hv_cont.inner (hu_grad_cont t ht))).mul (hφ t ht).2.1)
    have hint_diff : IntegrableOn (fun p ↦ κ * ⟪∇ (u t) p, ∇ (φ t) p⟫_ℝ) Ω :=
      integrableOn_box hab ((continuousOn_const (c := κ)).mul ((hu_grad_cont t ht).inner
        (hφ t ht).2.2.1))
    have hint_lap : IntegrableOn (fun p ↦ (-κ * Δ (u t) p) * φ t p) Ω :=
      integrableOn_box hab (((continuousOn_const (c := -κ)).mul (hu_lap_cont t ht)).mul
        (hφ t ht).2.1)
    rw [integral_add hint_adv hint_diff, hgreen, ← integral_add hint_adv hint_lap]
    refine setIntegral_congr_fun (isOpen_euclideanOpenBox a b).measurableSet fun p hp ↦ ?_
    have hpde := (hu.1 t ht p hp).2.2
    rw [forwardResidual_apply] at hpde; linarith [congrArg (· * φ t p) hpde]
  have htime : (∫ t in (0 : ℝ)..T, ∫ p in Ω,
        ((deriv (fun s ↦ u s p) t + ⟪v p, ∇ (u t) p⟫_ℝ) * φ t p +
          κ * ⟪∇ (u t) p, ∇ (φ t) p⟫_ℝ)) = ∫ t in (0 : ℝ)..T, ∫ p in Ω, mC p * φ t p := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hslice
  rw [htime, setIntegral_congr_fun (isOpen_euclideanOpenBox a b).measurableSet
    fun p hp ↦ by rw [hu.2.2.2 p hp]]
end BoxWeakConsistency

/-! ### Section 3: Backward adjoint problem and time-reversal transformation -/

section BackwardAdjoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Robin outflow-characteristic boundary flux $\langle q(t, x) v(x) + \kappa \nabla q(t)(x),
n(x) \rangle$ of $(\mathcal{P}_{\mathcal{Q}})$. -/
def adjointOutflowFlux [CompleteSpace E] (κ : ℝ) (v normal : E → E) (q : ℝ → E → ℝ) (t : ℝ)
    (x : E) : ℝ := ⟪q t x • v x + κ • ∇ (q t) x, normal x⟫_ℝ
theorem adjointOutflowFlux_def [CompleteSpace E] (κ : ℝ) (v normal : E → E) (q : ℝ → E → ℝ)
    (t : ℝ) (x : E) : adjointOutflowFlux κ v normal q t x =
      ⟪q t x • v x + κ • ∇ (q t) x, normal x⟫_ℝ := rfl
@[simp, grind =] theorem adjointOutflowFlux_apply [CompleteSpace E] (κ : ℝ) (v normal : E → E)
    (q : ℝ → E → ℝ) (t : ℝ) (x : E) : adjointOutflowFlux κ v normal q t x =
      ⟪q t x • v x + κ • ∇ (q t) x, normal x⟫_ℝ := rfl

section FiniteDimAdjoint
variable [FiniteDimensional ℝ E]

/-- Pointwise space–time residual $-\partial_t q(t, x) - \kappa \Delta q(t)(x) -
\mathrm{div}(q(t) v)(x)$ of the backward adjoint problem $(\mathcal{P}_{\mathcal{Q}})$. -/
def adjointResidual (κ : ℝ) (v : E → E) (q : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  -deriv (fun s ↦ q s x) t - κ * Δ (q t) x - TauCeti.PDE.pointwiseDiv (fun y ↦ q t y • v y) x
theorem adjointResidual_def (κ : ℝ) (v : E → E) (q : ℝ → E → ℝ) (t : ℝ) (x : E) :
    adjointResidual κ v q t x = -deriv (fun s ↦ q s x) t - κ * Δ (q t) x -
      TauCeti.PDE.pointwiseDiv (fun y ↦ q t y • v y) x := rfl
@[simp, grind =] theorem adjointResidual_apply (κ : ℝ) (v : E → E) (q : ℝ → E → ℝ) (t : ℝ) (x : E) :
    adjointResidual κ v q t x = -deriv (fun s ↦ q s x) t - κ * Δ (q t) x -
      TauCeti.PDE.pointwiseDiv (fun y ↦ q t y • v y) x := rfl

/-- Product rule $\mathrm{div}(f v) = f\,\mathrm{div}\,v + \langle v, \nabla f \rangle$. -/
theorem pointwiseDiv_smul_eq {f : E → ℝ} {v : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • v y) x =
      f x * TauCeti.PDE.pointwiseDiv v x + ⟪v x, ∇ f x⟫_ℝ := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_smul hf hv,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_smulRight, map_add, map_smul, LinearMap.trace_smulRight]
  have hgrad : (fderiv ℝ f x : E →ₗ[ℝ] ℝ) (v x) = ⟪v x, ∇ f x⟫_ℝ := by
    rw [real_inner_comm, inner_gradient_left]; rfl
  rw [hgrad, smul_eq_mul, add_comm]

/-- When $\mathrm{div}\,v(x) = 0$, $\mathrm{div}(f v)(x) = \langle v(x), \nabla f(x) \rangle$. -/
theorem pointwiseDiv_smul_eq_inner_gradient {f : E → ℝ} {v : E → E} {x : E}
    (hv : DifferentiableAt ℝ v x) (hdiv : TauCeti.PDE.pointwiseDiv v x = 0)
    (hf : DifferentiableAt ℝ f x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • v y) x = ⟪v x, ∇ f x⟫_ℝ := by
  rw [pointwiseDiv_smul_eq hf hv, hdiv, mul_zero, zero_add]

/-- Under $\mathrm{div}\,v(x) = 0$, `adjointResidual` simplifies to
$-\partial_t q(t, x) - \kappa \Delta q(t)(x) - \langle v(x), \nabla q(t)(x) \rangle$. -/
theorem adjointResidual_eq_of_pointwiseDiv_eq_zero (κ : ℝ) {v : E → E} {q : ℝ → E → ℝ}
    {t : ℝ} {x : E} (hv : DifferentiableAt ℝ v x) (hdiv : TauCeti.PDE.pointwiseDiv v x = 0)
    (hq : DifferentiableAt ℝ (q t) x) :
    adjointResidual κ v q t x = -deriv (fun s ↦ q s x) t - κ * Δ (q t) x - ⟪v x, ∇ (q t) x⟫_ℝ := by
  rw [adjointResidual_apply, pointwiseDiv_smul_eq_inner_gradient hv hdiv hq]

/-- Time-reversal transformation $\bar{t} \mapsto q(T - \bar{t}, x)$. -/
def timeReverse {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) (tBar : ℝ) (x : X) : ℝ := q (T - tBar) x
theorem timeReverse_def {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) (tBar : ℝ) (x : X) :
    timeReverse T q tBar x = q (T - tBar) x := rfl
@[simp, grind =] theorem timeReverse_apply {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) (tBar : ℝ) (x : X) :
    timeReverse T q tBar x = q (T - tBar) x := rfl
@[simp] theorem timeReverse_zero {X : Type*} (T : ℝ) (q : ℝ → X → ℝ) :
    timeReverse T q 0 = q T := by ext; simp

/-- Chain rule for the temporal derivative under $t = T - \bar{t}$. -/
theorem deriv_timeReverse {X : Type*} (T : ℝ) {q : ℝ → X → ℝ} {tBar : ℝ} {x : X}
    (hq : DifferentiableAt ℝ (fun s ↦ q s x) (T - tBar)) :
    deriv (fun s ↦ timeReverse T q s x) tBar = -deriv (fun s ↦ q s x) (T - tBar) := by
  have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) tBar := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id tBar).neg).const_add T
  simpa [Function.comp_def] using (hq.hasDerivAt.comp tBar hsub).deriv

/-- **Exact time-reversal duality theorem.** Under $t = T - \bar{t}$ and $\mathrm{div}\,v(x) = 0$,
`forwardResidual` of `timeReverse T q` with $-v$ equals `adjointResidual` at $T - \bar{t}$. -/
theorem forwardResidual_neg_wind_timeReverse (κ T : ℝ) {v : E → E} {q : ℝ → E → ℝ}
    {tBar : ℝ} {x : E} (hq_t : DifferentiableAt ℝ (fun s ↦ q s x) (T - tBar))
    (hv : DifferentiableAt ℝ v x) (hdiv : TauCeti.PDE.pointwiseDiv v x = 0)
    (hq_x : DifferentiableAt ℝ (q (T - tBar)) x) :
    forwardResidual κ (-v) (timeReverse T q) tBar x = adjointResidual κ v q (T - tBar) x := by
  have hslice : timeReverse T q tBar = q (T - tBar) := rfl
  rw [forwardResidual_apply, deriv_timeReverse T hq_t, hslice,
    adjointResidual_eq_of_pointwiseDiv_eq_zero κ hv hdiv hq_x, Pi.neg_apply, inner_neg_left]; ring
end FiniteDimAdjoint
end BackwardAdjoint

/-! ### Section 4: Observation ball cover, observation operator, and moving sensor -/

section ObservationBalls
variable {E : Type*} [PseudoMetricSpace E] {N_obs : ℕ}
/-- Union of closed balls $\bar{\Omega}_o = \bigcup_i \overline{B}_{r_0}(x_i^{\mathrm{obs}})$. -/
def obsClosedBallCover (xObs : Fin N_obs → E) (r₀ : ℝ) : Set E :=
  ⋃ i, Metric.closedBall (xObs i) r₀
theorem obsClosedBallCover_def (xObs : Fin N_obs → E) (r₀ : ℝ) :
    obsClosedBallCover xObs r₀ = ⋃ i, Metric.closedBall (xObs i) r₀ := rfl
@[simp, grind =] theorem mem_obsClosedBallCover_iff {xObs : Fin N_obs → E} {r₀ : ℝ} {x : E} :
    x ∈ obsClosedBallCover xObs r₀ ↔ ∃ i, x ∈ Metric.closedBall (xObs i) r₀ := Set.mem_iUnion
/-- In a proper metric space, `obsClosedBallCover xObs r₀` is compact. -/
theorem isCompact_obsClosedBallCover [ProperSpace E] (xObs : Fin N_obs → E) (r₀ : ℝ) :
    IsCompact (obsClosedBallCover xObs r₀) :=
  isCompact_iUnion fun i ↦ isCompact_closedBall (xObs i) r₀
/-- Compactness typeclass instance on the subtype `obsClosedBallCover xObs r₀` in a proper space. -/
instance instCompactSpaceObsClosedBallCover [ProperSpace E] (xObs : Fin N_obs → E) (r₀ : ℝ) :
    CompactSpace (obsClosedBallCover xObs r₀) :=
  isCompact_iff_compactSpace.mp (isCompact_obsClosedBallCover xObs r₀)
/-- Every sensor center belongs to `obsClosedBallCover xObs r₀` when $r_0 \ge 0$. -/
theorem mem_obsClosedBallCover_self (xObs : Fin N_obs → E) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (i : Fin N_obs) : xObs i ∈ obsClosedBallCover xObs r₀ :=
  mem_obsClosedBallCover_iff.mpr ⟨i, Metric.mem_closedBall_self hr₀⟩
/-- Finitely many sensors in an open domain $\Omega$ admit $r_0 > 0$ with
`obsClosedBallCover xObs r₀ ⊆ Ω`. -/
theorem exists_pos_radius_obsClosedBallCover_subset {Ω : Set E} {xObs : Fin N_obs → E}
    (hΩ : IsOpen Ω) (hx : ∀ i, xObs i ∈ Ω) : ∃ r₀ > 0, obsClosedBallCover xObs r₀ ⊆ Ω := by
  rcases isEmpty_or_nonempty (Fin N_obs) with _ | _
  · exact ⟨1, zero_lt_one, by rw [obsClosedBallCover_def, iUnion_of_empty]; exact empty_subset Ω⟩
  · have hex : ∀ i, ∃ r > 0, Metric.closedBall (xObs i) r ⊆ Ω := fun i ↦ by
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ (xObs i) (hx i)
      exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub⟩
    choose r hr_pos hr_sub using hex
    refine ⟨Finset.univ.inf' Finset.univ_nonempty r,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_pos i, iUnion_subset fun i ↦ ?_⟩
    exact (Metric.closedBall_subset_closedBall
      (Finset.inf'_le r (Finset.mem_univ i))).trans (hr_sub i)
end ObservationBalls

section SpaceTimeObsAndSensor
variable {T_sp K_o : Type*} [TopologicalSpace T_sp] [TopologicalSpace K_o]
  [CompactSpace T_sp] [CompactSpace K_o] {N_obs : ℕ}

/-- Continuous linear space–time point-evaluation operator
$\mathcal{B} : C(T_{\mathrm{sp}} \times K_o, \mathbb{R}) \to_L \mathbb{R}^{N_{\mathrm{obs}}}$. -/
def spaceTimeObsCLM (pts : Fin N_obs → T_sp × K_o) :
    C(T_sp × K_o, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N_obs) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ u (pts i)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    (Real.sqrt N_obs) fun u ↦ le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑ i : Fin N_obs, ‖u (pts i)‖ ^ 2)
          ≤ ∑ _i : Fin N_obs, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm u (pts i)) 2
        _ = (Real.sqrt N_obs * ‖u‖) ^ 2 := by
            simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N_obs)]) (by positivity)

theorem spaceTimeObsCLM_def (pts : Fin N_obs → T_sp × K_o) (u : C(T_sp × K_o, ℝ)) :
    spaceTimeObsCLM pts u = WithLp.toLp 2 fun i ↦ u (pts i) := rfl
@[simp, grind =] theorem spaceTimeObsCLM_apply (pts : Fin N_obs → T_sp × K_o)
    (u : C(T_sp × K_o, ℝ)) (i : Fin N_obs) : spaceTimeObsCLM pts u i = u (pts i) := rfl

/-- The operator norm of `spaceTimeObsCLM pts` is at most $\sqrt{N_{\mathrm{obs}}}$. -/
theorem norm_spaceTimeObsCLM_le (pts : Fin N_obs → T_sp × K_o) :
    ‖spaceTimeObsCLM pts‖ ≤ Real.sqrt N_obs :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- When $T_{\mathrm{sp}} \times K_o$ is nonempty, `‖spaceTimeObsCLM pts‖ = √N_obs`. -/
theorem norm_spaceTimeObsCLM [h_ne : Nonempty (T_sp × K_o)] (pts : Fin N_obs → T_sp × K_o) :
    ‖spaceTimeObsCLM pts‖ = Real.sqrt N_obs := by
  refine le_antisymm (norm_spaceTimeObsCLM_le pts) ?_
  obtain ⟨p₀⟩ := h_ne; let u₁ : C(T_sp × K_o, ℝ) := ContinuousMap.const (T_sp × K_o) 1
  have hu₁ : ‖u₁‖ = 1 := le_antisymm (ContinuousMap.norm_le _ zero_le_one |>.mpr fun _ ↦ by
    simp [u₁]) (by simpa [u₁] using ContinuousMap.norm_coe_le_norm u₁ p₀)
  have hval : ‖spaceTimeObsCLM pts u₁‖ = Real.sqrt N_obs := by
    rw [EuclideanSpace.norm_eq]; simp [u₁]
  have hbound := (spaceTimeObsCLM pts).le_opNorm u₁
  rwa [hu₁, mul_one, hval] at hbound
end SpaceTimeObsAndSensor

section MisfitAndMovingSensor
/-- Noise-weighted misfit vector $y = \sigma^{-2} (c - d)$ in `EuclideanSpace ℝ (Fin N_obs)`. -/
def misfitVec {N_obs : ℕ} (σ : ℝ) (c d : EuclideanSpace ℝ (Fin N_obs)) :
    EuclideanSpace ℝ (Fin N_obs) := (1 / σ ^ 2) • (c - d)
theorem misfitVec_def {N_obs : ℕ} (σ : ℝ) (c d : EuclideanSpace ℝ (Fin N_obs)) :
    misfitVec σ c d = (1 / σ ^ 2) • (c - d) := rfl
@[simp, grind =]
theorem misfitVec_apply {N_obs : ℕ} (σ : ℝ) (c d : EuclideanSpace ℝ (Fin N_obs)) (i : Fin N_obs) :
    misfitVec σ c d i = (1 / σ ^ 2) * (c i - d i) := rfl

/-- Planar quadratic moving-sensor trajectory $\gamma(t)$. -/
def benchmarkMovingSensor (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.6 - (11 / 60 : ℝ) * t + (1 / 60 : ℝ) * t ^ 2,
    0.5 + (83 / 300 : ℝ) * t - (19 / 300 : ℝ) * t ^ 2]
theorem benchmarkMovingSensor_def (t : ℝ) :
    benchmarkMovingSensor t = WithLp.toLp 2 ![0.6 - (11 / 60 : ℝ) * t + (1 / 60 : ℝ) * t ^ 2,
      0.5 + (83 / 300 : ℝ) * t - (19 / 300 : ℝ) * t ^ 2] := rfl
@[simp, grind =] theorem benchmarkMovingSensor_apply_zero (t : ℝ) :
    benchmarkMovingSensor t 0 = 0.6 - (11 / 60 : ℝ) * t + (1 / 60 : ℝ) * t ^ 2 := rfl
@[simp, grind =] theorem benchmarkMovingSensor_apply_one (t : ℝ) :
    benchmarkMovingSensor t 1 = 0.5 + (83 / 300 : ℝ) * t - (19 / 300 : ℝ) * t ^ 2 := rfl

/-- Over $t \in [1, 5]$, both coordinates of `benchmarkMovingSensor t` lie strictly in $(0, 1)$. -/
theorem benchmarkMovingSensor_coord_mem_Ioo {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 5) (i : Fin 2) :
    benchmarkMovingSensor t i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, benchmarkMovingSensor_apply_zero, mem_Ioo]
    exact ⟨by nlinarith [sq_nonneg (2 * t - 11)], by nlinarith [ht.1, ht.2]⟩
  · simp only [Fin.mk_one, benchmarkMovingSensor_apply_one, mem_Ioo]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [sq_nonneg (38 * t - 83)]⟩

/-- Over $t \in [1, 5]$, `benchmarkMovingSensor t` remains strictly inside $(0, 1)^2$. -/
theorem benchmarkMovingSensor_mem_unitOpenSquare {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 5) :
    benchmarkMovingSensor t ∈ euclideanOpenBox ![0, 0] ![1, 1] := fun i ↦ by
  have h := benchmarkMovingSensor_coord_mem_Ioo ht i; fin_cases i <;> simpa using h
end MisfitAndMovingSensor

/-! ### Section 5: Drifted Gauss–Weierstrass fundamental solution and concrete operators -/

section DriftedHeatKernelBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Drifted Gauss–Weierstrass fundamental solution
$G_{\kappa, v}(t, x, y) = K_{\kappa t}(x - y - t v)$ on a real inner product space $E$. -/
def driftedHeatKernel (κ : ℝ) (v : E) (t : ℝ) (x y : E) : ℝ :=
  TauCeti.heatKernel (κ * t) (x - y - t • v)
theorem driftedHeatKernel_def (κ : ℝ) (v : E) (t : ℝ) (x y : E) :
    driftedHeatKernel κ v t x y = TauCeti.heatKernel (κ * t) (x - y - t • v) := rfl

/-- For $\kappa > 0$ and $t > 0$, `driftedHeatKernel κ v t x y` is strictly positive everywhere. -/
theorem driftedHeatKernel_pos {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (v x y : E) :
    0 < driftedHeatKernel κ v t x y :=
  TauCeti.heatKernel_pos (mul_pos hκ ht) (x - y - t • v)

/-- Swapping target $x$ and source $y$ in `driftedHeatKernel` inverts the wind $v \mapsto -v$. -/
theorem driftedHeatKernel_symm_wind (κ : ℝ) (v : E) (t : ℝ) (x y : E) :
    driftedHeatKernel κ v t x y = driftedHeatKernel κ (-v) t y x := by
  rw [driftedHeatKernel_def, driftedHeatKernel_def]
  have hneg : y - x - t • (-v) = -(x - y - t • v) := by rw [smul_neg, sub_neg_eq_add]; abel
  rw [hneg, TauCeti.heatKernel_neg]

/-- Spatial smoothness of `y ↦ driftedHeatKernel κ v t x y`. -/
theorem contDiff_driftedHeatKernel_right (κ : ℝ) (v : E) (t : ℝ) (x : E) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y ↦ driftedHeatKernel κ v t x y) :=
  (TauCeti.contDiff_heatKernel (κ * t)).comp ((contDiff_const.sub contDiff_id).sub contDiff_const)

private lemma continuous_driftedHeatKernel_on_pos {κ T₀ T : ℝ} (hκ : 0 < κ) (hT₀ : 0 < T₀)
    (v : E) {K K_o : Set E} :
    Continuous fun q : (Icc T₀ T × K_o) × K ↦ driftedHeatKernel κ v q.1.1.1 q.1.2.1 q.2.1 := by
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have hfn : (fun q : (Icc T₀ T × K_o) × K ↦ driftedHeatKernel κ v q.1.1.1 q.1.2.1 q.2.1) =
      fun q ↦ (4 * Real.pi * (κ * q.1.1.1)) ^ p *
        Real.exp (-‖q.1.2.1 - q.2.1 - q.1.1.1 • v‖ ^ 2 / (4 * (κ * q.1.1.1))) := by
    ext q; simp [driftedHeatKernel_def, TauCeti.heatKernel_apply, p]
  rw [hfn]
  have ht_c : Continuous (fun q : (Icc T₀ T × K_o) × K ↦ q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hvec_c : Continuous (fun q : (Icc T₀ T × K_o) × K ↦ q.1.2.1 - q.2.1 - q.1.1.1 • v) :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_subtype_val.comp continuous_snd)).sub (ht_c.smul continuous_const)
  have hpow_c : Continuous (fun q : (Icc T₀ T × K_o) × K ↦ (4 * Real.pi * (κ * q.1.1.1)) ^ p) :=
    (continuous_const.mul (continuous_const.mul ht_c)).rpow continuous_const fun q ↦ by
      have hq : 0 < q.1.1.1 := hT₀.trans_le q.1.1.2.1
      exact Or.inl (by positivity : (0 : ℝ) < 4 * Real.pi * (κ * q.1.1.1)).ne'
  refine hpow_c.mul (Real.continuous_exp.comp (((hvec_c.norm.pow 2).neg).div
    (continuous_const.mul (continuous_const.mul ht_c)) fun q ↦ ?_))
  have hq : 0 < q.1.1.1 := hT₀.trans_le q.1.1.2.1; positivity

private lemma norm_driftedHeatKernel_mul_le {κ T₀ : ℝ} (hκ : 0 < κ) (hT₀ : 0 < T₀)
    {t : ℝ} (ht : T₀ ≤ t) (v x : E) {K : Set E} [CompactSpace K] (mI : C(K, ℝ)) (z : K) :
    ‖driftedHeatKernel κ v t x z.1 * mI z‖ ≤
      (4 * Real.pi * (κ * T₀)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖mI‖ := by
  have ht_pos : 0 < t := hT₀.trans_le ht
  rw [norm_mul, Real.norm_of_nonneg (driftedHeatKernel_pos hκ ht_pos v x z.1).le]
  refine mul_le_mul ((TauCeti.heatKernel_le (mul_pos hκ ht_pos) (x - z.1 - t • v)).trans ?_)
    (ContinuousMap.norm_coe_le_norm mI z) (norm_nonneg _) (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)

/-- **Two-dimensional drifted Gaussian formula.** When $\dim_{\mathbb{R}} E = 2$, $\kappa > 0$, and
$t > 0$, `driftedHeatKernel κ v t x y` equals
$\exp(-\|x - y - t v\|^2 / (4 t \kappa)) / (4 \pi t \kappa)$. -/
theorem driftedHeatKernel_eq_of_finrank_eq_two (hdim : Module.finrank ℝ E = 2)
    {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (v x y : E) :
    driftedHeatKernel κ v t x y =
      Real.exp (-‖x - y - t • v‖ ^ 2 / (4 * t * κ)) / (4 * Real.pi * t * κ) := by
  have hpos : 0 < 4 * Real.pi * (κ * t) := by positivity
  rw [driftedHeatKernel_def, TauCeti.heatKernel_apply, hdim,
    show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show 4 * Real.pi * (κ * t) = 4 * Real.pi * t * κ by ring,
    show 4 * (κ * t) = 4 * t * κ by ring, inv_mul_eq_div]
end DriftedHeatKernelBasic

section DriftedHeatKernelPDE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma gradient_driftedHeatKernel {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (v x y : E) :
    ∇ (fun z ↦ driftedHeatKernel κ v t z y) x =
      (-(1 / (2 * (κ * t))) * driftedHeatKernel κ v t x y) • (x - y - t • v) := by
  set τ : ℝ := κ * t; have hτ : 0 < τ := mul_pos hκ ht
  set c : ℝ := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set ρ : ℝ → ℝ := fun r ↦ c * Real.exp (-r / (4 * τ))
  have hρ : ∀ r, HasDerivAt ρ (-(1 / (4 * τ)) * ρ r) r := fun r ↦ by
    refine ((((hasDerivAt_id r).neg.div_const (4 * τ)).exp).const_mul c).congr_deriv ?_
    simp only [ρ, Pi.neg_apply, id_eq]; ring
  set g : E → ℝ := fun z ↦ ‖z - (y + t • v)‖ ^ 2
  have hK : (fun z ↦ driftedHeatKernel κ v t z y) = ρ ∘ g := by
    ext z; simp [driftedHeatKernel_def, TauCeti.heatKernel_apply, ρ, c, τ, g, sub_sub]
  have hρx : HasDerivAt ρ (-(1 / (4 * τ)) * ρ (g x)) (g x) := hρ (g x)
  rw [hK, (hρx.comp_hasGradientAt (TauCeti.hasGradientAt_norm_sq_sub (y + t • v) x)).gradient]
  have hρ_val : ρ (g x) = driftedHeatKernel κ v t x y := by
    simp [driftedHeatKernel_def, TauCeti.heatKernel_apply, ρ, c, τ, g, sub_sub]
  rw [hρ_val, sub_sub, smul_smul]; congr 1; field_simp; ring

private lemma laplacian_driftedHeatKernel (κ : ℝ) (v : E) (t : ℝ) (x y : E) :
    Δ (fun z ↦ driftedHeatKernel κ v t z y) x =
      (‖x - y - t • v‖ ^ 2 / (4 * (κ * t) ^ 2) -
          (Module.finrank ℝ E : ℝ) / (2 * (κ * t))) * driftedHeatKernel κ v t x y := by
  have hshift : (fun z ↦ driftedHeatKernel κ v t z y) =
      fun z ↦ TauCeti.heatKernel (κ * t) (z + -(y + t • v)) := by
    ext z; rw [driftedHeatKernel_def]; congr 1; abel
  rw [hshift, congrFun (TauCeti.laplacian_comp_add_right (TauCeti.heatKernel (κ * t))
    (-(y + t • v))) x, show x + -(y + t • v) = x - y - t • v by abel,
    TauCeti.laplacian_heatKernel, driftedHeatKernel_def]

private lemma hasDerivAt_driftedHeatKernel {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (v x y : E) :
    HasDerivAt (fun s ↦ driftedHeatKernel κ v s x y)
      (κ * Δ (fun z ↦ driftedHeatKernel κ v t z y) x -
        ⟪v, ∇ (fun z ↦ driftedHeatKernel κ v t z y) x⟫_ℝ) t := by
  set p : ℝ := -(Module.finrank ℝ E : ℝ) / 2; set a : E := x - y
  have h4πκt : 0 < 4 * Real.pi * (κ * t) := by positivity
  have hpow : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi * (κ * s)) ^ p)
      ((4 * Real.pi * κ) * p * (4 * Real.pi * (κ * t)) ^ p / (4 * Real.pi * (κ * t))) t := by
    refine (((show HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * (κ * s)) (4 * Real.pi * κ) t by
      simpa [mul_assoc] using (hasDerivAt_id t).const_mul (4 * Real.pi * κ)).rpow_const (p := p)
      (Or.inl h4πκt.ne'))).congr_deriv ?_
    rw [Real.rpow_sub_one h4πκt.ne']; ring
  have hquad : HasDerivAt (fun s : ℝ ↦ ‖a - s • v‖ ^ 2) (-2 * ⟪a, v⟫_ℝ + 2 * ‖v‖ ^ 2 * t) t := by
    have hq_eq : (fun s : ℝ ↦ ‖a - s • v‖ ^ 2) =
        fun s ↦ ‖a‖ ^ 2 + (-2 * ⟪a, v⟫_ℝ) * s + ‖v‖ ^ 2 * s ^ 2 := by
      ext s; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    rw [hq_eq]
    exact (show HasDerivAt (fun s : ℝ ↦ ‖a‖ ^ 2 + (-2 * ⟪a, v⟫_ℝ) * s) (-2 * ⟪a, v⟫_ℝ) t by
      simpa using ((hasDerivAt_id t).const_mul (-2 * ⟪a, v⟫_ℝ)).const_add (‖a‖ ^ 2)).add
      ((((hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2))).congr_deriv (by ring))
  have hinner_w : -2 * ⟪a, v⟫_ℝ + 2 * ‖v‖ ^ 2 * t = -2 * ⟪v, a - t • v⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm a v]
    ring
  have hexp_arg : ∀ s : ℝ, -‖a - s • v‖ ^ 2 / (4 * (κ * s)) =
      -(1 / (4 * κ)) * (‖a - s • v‖ ^ 2 * s⁻¹) := fun _ ↦ by ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-‖a - s • v‖ ^ 2 / (4 * (κ * s))))
      (Real.exp (-‖a - t • v‖ ^ 2 / (4 * (κ * t))) *
        (⟪v, a - t • v⟫_ℝ / (2 * (κ * t)) + κ * ‖a - t • v‖ ^ 2 / (4 * (κ * t) ^ 2))) t := by
    simp_rw [hexp_arg]
    refine (((hquad.mul (hasDerivAt_inv ht.ne')).const_mul (-(1 / (4 * κ)))).exp).congr_deriv ?_
    simp only [Pi.mul_apply, ← hexp_arg t, hinner_w]; field_simp; ring
  have hfn : (fun s ↦ driftedHeatKernel κ v s x y) =
      fun s ↦ (4 * Real.pi * (κ * s)) ^ p * Real.exp (-‖a - s • v‖ ^ 2 / (4 * (κ * s))) := by
    ext s; simp [driftedHeatKernel_def, TauCeti.heatKernel_apply, p, a]
  rw [hfn]; refine (hpow.mul hexp).congr_deriv ?_
  rw [laplacian_driftedHeatKernel, gradient_driftedHeatKernel hκ ht, real_inner_smul_right,
    driftedHeatKernel_def, TauCeti.heatKernel_apply]
  simp only [p, a, neg_div]; field_simp; ring

/-- **Fundamental solution PDE theorem.** For every constant wind $v \in E$, diffusivity
$\kappa > 0$, time $t > 0$, and $x, y \in E$, `driftedHeatKernel` solves
$\partial_t G - \kappa \Delta_x G + \langle v, \nabla_x G \rangle = 0$. -/
theorem forwardResidual_driftedHeatKernel_eq_zero {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t)
    (v x y : E) :
    forwardResidual κ (fun _ ↦ v) (fun s z ↦ driftedHeatKernel κ v s z y) t x = 0 := by
  rw [forwardResidual_apply, (hasDerivAt_driftedHeatKernel hκ ht v x y).deriv]; ring

/-- Total spatial mass $\int_E G_{\kappa, v}(t, x, y)\, dx = 1$ for $\kappa, t > 0$. -/
@[simp] theorem integral_driftedHeatKernel [MeasurableSpace E] [BorelSpace E]
    {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (v y : E) :
    ∫ x : E, driftedHeatKernel κ v t x y = 1 := by
  have hshift : (fun x : E ↦ driftedHeatKernel κ v t x y) =
      fun x ↦ TauCeti.heatKernel (κ * t) (x - (y + t • v)) := by
    ext x; simp [driftedHeatKernel_def, sub_sub]
  rw [hshift, integral_sub_right_eq_self (TauCeti.heatKernel (κ * t)) (y + t • v)]
  exact TauCeti.integral_heatKernel (mul_pos hκ ht)
end DriftedHeatKernelPDE

section DriftedInitialAndAdjointOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Concrete misfit-to-initial-adjoint continuous linear operator
$\mathcal{Q}(\cdot)(0, \cdot) : \mathbb{R}^{N_{\mathrm{obs}}} \to_L C(K, \mathbb{R})$ mapping $y$
to $z \mapsto \sum_i y_i\, G_{\kappa, v}(t_i^{\mathrm{obs}}, x_i^{\mathrm{obs}}, z)$. -/
def driftedAdjointZero (κ : ℝ) (v : E) {T₀ T : ℝ} (K : Set E) [CompactSpace K]
    {K_o : Set E} {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o) :
    EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ) :=
  ∑ i : Fin N_obs, (EuclideanSpace.proj i).smulRight
    ⟨fun z : K ↦ driftedHeatKernel κ v (pts i).1.1 (pts i).2.1 z.1,
      (contDiff_driftedHeatKernel_right κ v (pts i).1.1 (pts i).2.1 (k := ⊤)).continuous.comp
        continuous_subtype_val⟩
theorem driftedAdjointZero_def (κ : ℝ) (v : E) {T₀ T : ℝ} (K : Set E) [CompactSpace K]
    {K_o : Set E} {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o)
    (y : EuclideanSpace ℝ (Fin N_obs)) (z : K) : driftedAdjointZero κ v K pts y z =
      ∑ i : Fin N_obs, y i * driftedHeatKernel κ v (pts i).1.1 (pts i).2.1 z.1 := by
  simp [driftedAdjointZero]
@[simp, grind =] theorem driftedAdjointZero_apply (κ : ℝ) (v : E) {T₀ T : ℝ} (K : Set E)
    [CompactSpace K] {K_o : Set E} {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o)
    (y : EuclideanSpace ℝ (Fin N_obs)) (z : K) : driftedAdjointZero κ v K pts y z =
      ∑ i : Fin N_obs, y i * driftedHeatKernel κ v (pts i).1.1 (pts i).2.1 z.1 := by
  simp [driftedAdjointZero]

section MeasureOperators
variable [MeasurableSpace E] [BorelSpace E] {κ T₀ T : ℝ} {K : Set E} [CompactSpace K]

private lemma integrable_driftedKernel_mul (v : E) (t : ℝ) (x : E) (ν : Measure K)
    [IsFiniteMeasure ν] (m : C(K, ℝ)) :
    Integrable (fun z : K ↦ driftedHeatKernel κ v t x z.1 * m z) ν :=
  (((contDiff_driftedHeatKernel_right κ v t x (k := ⊤)).continuous.comp
    continuous_subtype_val).mul m.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Concrete continuous linear initial-value parameter-to-state operator
$\mathcal{K} : C(K, \mathbb{R}) \to_L C([T_0, T] \times K_o, \mathbb{R})$. -/
def driftedInitialStateCLM (hκ : 0 < κ) (v : E) (hT₀ : 0 < T₀) (_hT : T₀ ≤ T)
    (K_o : Set E) [CompactSpace K_o] (ν : Measure K) [IsFiniteMeasure ν] :
    C(K, ℝ) →L[ℝ] C(Icc T₀ T × K_o, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun mI ↦ ⟨fun p ↦ ∫ z : K, driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z ∂ν, by
        have hjoint : Continuous fun q : (Icc T₀ T × K_o) × K ↦
            driftedHeatKernel κ v q.1.1.1 q.1.2.1 q.2.1 * mI q.2 :=
          (continuous_driftedHeatKernel_on_pos hκ hT₀ v).mul (mI.continuous.comp continuous_snd)
        exact continuous_of_dominated
          (fun _ ↦ (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun p ↦ ae_of_all ν (norm_driftedHeatKernel_mul_le hκ hT₀ p.1.2.1 v p.2.1 mI))
          (integrable_const _)
          (ae_of_all ν fun z ↦ hjoint.comp (continuous_id.prodMk (continuous_const (y := z))))⟩
      map_add' := fun m₁ m₂ ↦ by
        ext p; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_driftedKernel_mul v p.1.1 p.2.1 ν m₁)
          (integrable_driftedKernel_mul v p.1.1 p.2.1 ν m₂)
      map_smul' := fun c mI ↦ by
        ext p; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have hmul : (fun z : K ↦ driftedHeatKernel κ v p.1.1 p.2.1 z.1 * (c * mI z)) =
            fun z ↦ c * (driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z) := by ext; ring
        rw [hmul, integral_const_mul] }
    (ν.real univ * (4 * Real.pi * (κ * T₀)) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    fun mI ↦ by
      set C₀ : ℝ := (4 * Real.pi * (κ * T₀)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      have hC₀ : 0 < C₀ := by positivity
      refine ContinuousMap.norm_le _ (by positivity) |>.mpr fun p ↦ ?_
      change ‖∫ z : K, driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z ∂ν‖ ≤ ν.real univ * C₀ * ‖mI‖
      calc ‖∫ z : K, driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z ∂ν‖
          ≤ ∫ _z : K, C₀ * ‖mI‖ ∂ν := norm_integral_le_of_norm_le (integrable_const _)
              (ae_of_all ν (norm_driftedHeatKernel_mul_le hκ hT₀ p.1.2.1 v p.2.1 mI))
        _ = ν.real univ * C₀ * ‖mI‖ := by rw [integral_const, smul_eq_mul]; ring

theorem driftedInitialStateCLM_def (hκ : 0 < κ) (v : E) (hT₀ : 0 < T₀) (hT : T₀ ≤ T)
    (K_o : Set E) [CompactSpace K_o] (ν : Measure K) [IsFiniteMeasure ν]
    (mI : C(K, ℝ)) (p : Icc T₀ T × K_o) : driftedInitialStateCLM hκ v hT₀ hT K_o ν mI p =
      ∫ z : K, driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z ∂ν := rfl
@[simp, grind =] theorem driftedInitialStateCLM_apply (hκ : 0 < κ) (v : E) (hT₀ : 0 < T₀)
    (hT : T₀ ≤ T) (K_o : Set E) [CompactSpace K_o] (ν : Measure K) [IsFiniteMeasure ν]
    (mI : C(K, ℝ)) (p : Icc T₀ T × K_o) : driftedInitialStateCLM hκ v hT₀ hT K_o ν mI p =
      ∫ z : K, driftedHeatKernel κ v p.1.1 p.2.1 z.1 * mI z ∂ν := rfl

/-- **Exact forward–adjoint pairing identity.** For every misfit vector
$y \in \mathbb{R}^{N_{\mathrm{obs}}}$ and continuous initial state $m_I \in C(K, \mathbb{R})$,
$\langle y, \mathcal{B}(\mathcal{K}(m_I)) \rangle_{\mathbb{R}^{N_{\mathrm{obs}}}} =
\int_K m_I(z)\, (\mathcal{Q}(y)(0, z)) \, d\nu(z)$. -/
theorem inner_spaceTimeObsCLM_driftedInitialStateCLM_eq_integral_driftedAdjointZero
    (hκ : 0 < κ) (v : E) (hT₀ : 0 < T₀) (hT : T₀ ≤ T) {K_o : Set E} [CompactSpace K_o]
    (ν : Measure K) [IsFiniteMeasure ν] {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o)
    (y : EuclideanSpace ℝ (Fin N_obs)) (mI : C(K, ℝ)) :
    ⟪y, spaceTimeObsCLM pts (driftedInitialStateCLM hκ v hT₀ hT K_o ν mI)⟫_ℝ =
      ∫ z : K, mI z * driftedAdjointZero κ v K pts y z ∂ν := by
  rw [PiLp.inner_apply]
  have hterm (i : Fin N_obs) :
      inner ℝ (y i) (spaceTimeObsCLM pts (driftedInitialStateCLM hκ v hT₀ hT K_o ν mI) i) =
        ∫ z : K, y i * (driftedHeatKernel κ v (pts i).1.1 (pts i).2.1 z.1 * mI z) ∂ν := by
    rw [spaceTimeObsCLM_apply, driftedInitialStateCLM_apply, RCLike.inner_apply, conj_trivial,
      mul_comm, ← integral_const_mul]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    (integrable_driftedKernel_mul v (pts i).1.1 (pts i).2.1 ν mI).const_mul (y i)]
  refine integral_congr_ae (ae_of_all ν fun z ↦ ?_)
  dsimp only; rw [driftedAdjointZero_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end MeasureOperators
end DriftedInitialAndAdjointOperators

end AdvectionDiffusion
end Papers.arxiv_2511_02552
