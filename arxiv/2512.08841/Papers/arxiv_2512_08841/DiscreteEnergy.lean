module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Work-Energy and Trace Kinetic-Energy Identities

This module formalizes (under standard Lean axioms) the discrete energy and trace kinetic-energy
identities from Section 6.3 of Mukthesh Mahadev and Marc Gerritsma, *"Space-time discretization for
barotropic flow stemming from a multisymplectic variational formulation"*, `arXiv:2512.08841v1`:
the discrete element kinetic energy, boundary trace kinetic energy, general `(N, Nt)` work-energy
identity, exact `Nt = 1` boundary momentum trace-jump residual identities on `[-1, 1]`, and exact
trace-energy conservation when boundary momentum traces match or `Pw = 0`.

## Main declarations

- **Discrete energy functionals**: `discreteKineticEnergy`,
  `discreteKineticEnergy_eq_spaceTimeRefIntegral`, `discreteTraceKineticEnergy`,
  `discreteSpatialL2TraceEnergy`.
- **Work-energy identities and trace-jump decompositions**: `discrete_work_energy_identity`,
  `discrete_velocity_rate_eq_spaceTimeRefIntegral`, `edgePoly_nt_one`, `sample_velocity_nt_one`,
  `discrete_work_energy_nt_one`, `discrete_trace_energy_change_nt_one`,
  `discrete_spatial_l2_trace_energy_change_nt_one`,
  `discrete_trace_energy_conserved_of_matching_traces`,
  `discrete_trace_energy_conserved_zero_pressure`.

## Source correspondence

- `main.tex`, Section 6.3 (`\label{eq:Kinetic_energy_change}`–
  `\label{eq:internal_energy_change}`, L1091–1190): `discreteKineticEnergy`,
  `discreteTraceKineticEnergy`, `discreteSpatialL2TraceEnergy`, `discrete_work_energy_identity`,
  `discrete_velocity_rate_eq_spaceTimeRefIntegral`, `discrete_work_energy_nt_one`,
  `discrete_trace_energy_change_nt_one`, `discrete_spatial_l2_trace_energy_change_nt_one`,
  `discrete_trace_energy_conserved_of_matching_traces`,
  `discrete_trace_energy_conserved_zero_pressure`.

## Source discrepancies

In `arXiv:2512.08841v1` Section 6.3 (L1111), integrating $\widetilde{\bm{\pi}} \cdot \partial_t
\dot{\bm{\varphi}}$ by parts in time requires matching boundary momentum traces
$\widehat{\widetilde{\bm{\pi}}}$; otherwise the exact `Nt = 1` reference-domain work-energy balance
retains the dual-splitting / boundary-trace-jump residual proved in
`discrete_trace_energy_change_nt_one` and `discrete_spatial_l2_trace_energy_change_nt_one`
(see `Papers/arxiv_2512_08841/README.md`, `## Formalization Notes` item 4, and
`PolytropicBenchmarks.lean`).
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial

public section

/-! ### Internal Calculus, Integral, and Matrix Helpers -/

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x :=
  continuous_finsetSum _ fun i _ ↦ hf i

private lemma sum_prod3_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × β × γ → ℝ) :
    (∑ x : α × β × γ, f x) = ∑ c : γ, ∑ a : α, ∑ b : β, f (a, b, c) := by
  rw [Fintype.sum_prod_type]
  trans ∑ a : α, ∑ c : γ, ∑ b : β, f (a, b, c)
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type, Finset.sum_comm]
  · exact Finset.sum_comm

private lemma integrable_ref2 {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma spatialRefIntegral_eq_prodIntegral {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral g = ∫ p, g p.1 p.2 ∂((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod
      (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
  rw [spatialRefIntegral_apply, MeasureTheory.integral_prod _ (integrable_ref2 hg)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma spatialRefIntegral_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) :
    spatialRefIntegral (fun x y ↦ f x y + g x y) =
      spatialRefIntegral f + spatialRefIntegral g := by
  rw [spatialRefIntegral_eq_prodIntegral (hf.add hg), spatialRefIntegral_eq_prodIntegral hf,
    spatialRefIntegral_eq_prodIntegral hg]
  exact MeasureTheory.integral_add (integrable_ref2 hf) (integrable_ref2 hg)

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (A : Matrix α β ℝ) (v : β → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma continuous_spatial_sum {N : ℕ} (c : SpatialNodeIdx N → ℝ)
    (px py : Fin (N + 1) → ℝ[X]) :
    Continuous fun q : ℝ × ℝ ↦ ∑ idx : SpatialNodeIdx N,
      c idx * (px idx.1).eval q.1 * (py idx.2).eval q.2 :=
  continuous_sum_univ fun _ ↦ (continuous_const.mul
    ((poly_eval_continuous _).comp continuous_fst)).mul
      ((poly_eval_continuous _).comp continuous_snd)

private lemma continuous_spatialDualExpand {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (p : SpatialNodeIdx N → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ spatialDualExpand ξ η p q.1 q.2 := by
  simp_rw [spatialDualExpand_apply, ← mul_assoc]; exact continuous_spatial_sum p _ _

/-! ## 1. Discrete Kinetic Energy and Trace Kinetic Energy -/

/-- Discrete element kinetic energy
`(1 / 2) ((E_t *ᵥ φ_x)ᵀ M_{ρ₀} (E_t *ᵥ φ_x) + (E_t *ᵥ φ_y)ᵀ M_{ρ₀} (E_t *ᵥ φ_y))`. -/
noncomputable def discreteKineticEnergy {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (ρ₀ : ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((spaceTimeEt N Nt *ᵥ φx) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φx)) +
     (spaceTimeEt N Nt *ᵥ φy) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φy)))

/-- Unapplied definitional unfolding of `discreteKineticEnergy`. -/
theorem discreteKineticEnergy_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ)
    (ρ₀ : ℝ) : discreteKineticEnergy (N := N) (Nt := Nt) ξ η τ ρ₀ = fun φx φy ↦ (1 / 2 : ℝ) *
      ((spaceTimeEt N Nt *ᵥ φx) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φx)) +
       (spaceTimeEt N Nt *ᵥ φy) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φy))) :=
  by rfl

/-- Evaluation formula for `discreteKineticEnergy`. -/
@[simp, grind =] theorem discreteKineticEnergy_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ) (φx φy : PrimalNodeIdx N Nt → ℝ) :
    discreteKineticEnergy ξ η τ ρ₀ φx φy = (1 / 2 : ℝ) *
      ((spaceTimeEt N Nt *ᵥ φx) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φx)) +
       (spaceTimeEt N Nt *ᵥ φy) ⬝ᵥ (velocityMassMatrix ξ η τ ρ₀ *ᵥ (spaceTimeEt N Nt *ᵥ φy))) :=
  by rfl

/-- Space-time $L^2([-1, 1]^3)$ integral representation of `discreteKineticEnergy`. -/
theorem discreteKineticEnergy_eq_spaceTimeRefIntegral {N Nt : ℕ}
    (ξ η : Fin (N + 1) → ℝ) (τ : Fin (Nt + 1) → ℝ) (ρ₀ : ℝ)
    (φx φy : PrimalNodeIdx N Nt → ℝ) :
    discreteKineticEnergy ξ η τ ρ₀ φx φy = (1 / 2 : ℝ) * ρ₀ *
      (spaceTimeRefIntegral (fun x y t ↦
        (psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φx) x y t) ^ 2) +
       spaceTimeRefIntegral (fun x y t ↦
        (psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φy) x y t) ^ 2)) := by
  rw [discreteKineticEnergy_apply, dotProduct_velocityMassMatrix_mulVec_self,
    dotProduct_velocityMassMatrix_mulVec_self]; ring

/-- Discrete nodal trace kinetic energy `(1 / (2 ρ₀)) (π̂_x ⬝ᵥ π̂_x + π̂_y ⬝ᵥ π̂_y)`. -/
noncomputable def discreteTraceKineticEnergy {N : ℕ} (ρ₀ : ℝ)
    (πhat_x πhat_y : SpatialNodeIdx N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ₀⁻¹ * (πhat_x ⬝ᵥ πhat_x + πhat_y ⬝ᵥ πhat_y)

/-- Unapplied definitional unfolding of `discreteTraceKineticEnergy`. -/
theorem discreteTraceKineticEnergy_def {N : ℕ} (ρ₀ : ℝ) :
    discreteTraceKineticEnergy (N := N) ρ₀ = fun πhat_x πhat_y ↦
      (1 / 2 : ℝ) * ρ₀⁻¹ * (πhat_x ⬝ᵥ πhat_x + πhat_y ⬝ᵥ πhat_y) := by rfl

/-- Evaluation formula for `discreteTraceKineticEnergy`. -/
@[simp, grind =] theorem discreteTraceKineticEnergy_apply {N : ℕ} (ρ₀ : ℝ)
    (πhat_x πhat_y : SpatialNodeIdx N → ℝ) : discreteTraceKineticEnergy ρ₀ πhat_x πhat_y =
      (1 / 2 : ℝ) * ρ₀⁻¹ * (πhat_x ⬝ᵥ πhat_x + πhat_y ⬝ᵥ πhat_y) := by rfl

/-- Spatial $L^2([-1, 1]^2)$ trace kinetic energy
`(1 / (2 ρ₀)) ∫_{[-1, 1]^2} (|π̂_x^h|² + |π̂_y^h|²) dx dy`. -/
noncomputable def discreteSpatialL2TraceEnergy {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (ρ₀ : ℝ)
    (πhat_x πhat_y : SpatialNodeIdx N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ₀⁻¹ * spatialRefIntegral (fun x y ↦
    (spatialDualExpand ξ η πhat_x x y) ^ 2 + (spatialDualExpand ξ η πhat_y x y) ^ 2)

/-- Unapplied definitional unfolding of `discreteSpatialL2TraceEnergy`. -/
theorem discreteSpatialL2TraceEnergy_def {N : ℕ} (ξ η : Fin (N + 1) → ℝ) (ρ₀ : ℝ) :
    discreteSpatialL2TraceEnergy (N := N) ξ η ρ₀ = fun πhat_x πhat_y ↦ (1 / 2 : ℝ) * ρ₀⁻¹ *
      spatialRefIntegral (fun x y ↦
        (spatialDualExpand ξ η πhat_x x y) ^ 2 + (spatialDualExpand ξ η πhat_y x y) ^ 2) := by rfl

/-- Evaluation formula for `discreteSpatialL2TraceEnergy`. -/
@[simp, grind =] theorem discreteSpatialL2TraceEnergy_apply {N : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (ρ₀ : ℝ) (πhat_x πhat_y : SpatialNodeIdx N → ℝ) :
    discreteSpatialL2TraceEnergy ξ η ρ₀ πhat_x πhat_y = (1 / 2 : ℝ) * ρ₀⁻¹ *
      spatialRefIntegral (fun x y ↦
        (spatialDualExpand ξ η πhat_x x y) ^ 2 + (spatialDualExpand ξ η πhat_y x y) ^ 2) := by rfl

/-! ## 2. Discrete Work-Energy and `Nt = 1` Trace-Jump Identities -/

/-- Continuous space-time kinetic-power representation of the nodal-sampled velocity pairing
via temporal degree elevation (`psi0Expand_sample_psi1TauExpand`). -/
theorem discrete_velocity_rate_eq_spaceTimeRefIntegral {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    let vx_nodes : PrimalNodeIdx N Nt → ℝ :=
      fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φx) (ξ i) (η j) (τ k)
    let vy_nodes : PrimalNodeIdx N Nt → ℝ :=
      fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φy) (ξ i) (η j) (τ k)
    vx_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πx) + vy_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πy) =
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φx x y s) t *
          deriv (fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φx x y r) s) t) +
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φy x y s) t *
          deriv (fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φy x y r) s) t) := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨hc_x, hc_y, _, _, _, _⟩
  have hcomp : ∀ (π : TauEdgeIdx N Nt → ℝ) (φ : PrimalNodeIdx N Nt → ℝ),
      ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N Nt *ᵥ φ = 0) →
      (fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φ) (ξ i) (η j) (τ k)) ⬝ᵥ
        ((spaceTimeEt N Nt)ᵀ *ᵥ π) =
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φ x y s) t *
          deriv (fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φ x y r) s) t) := fun π φ hc ↦ by
    rw [← spaceTimeRefIntegral_dualPsi2Tau_mul_deriv_t_psi0 hξ hη hτ]
    congr 1; ext x y t
    rw [dualPsi2TauExpand_eq_rho_mul_deriv_t_of_constitutive hρ hξ hη hτ hc x y t,
      show (fun s ↦ psi0Expand ξ η τ (fun (i, j, k) ↦
          psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φ) (ξ i) (η j) (τ k)) x y s) =
          fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φ x y r) s from funext fun s ↦ (by
        rw [psi0Expand_sample_psi1TauExpand hξ hη hτ, spaceTimeEt_mulVec, deriv_t_psi0Expand hτ])]
  dsimp only; rw [hcomp πx φx hc_x, hcomp πy φy hc_y]

private lemma sum_fin_succ_endpoints {Nt : ℕ} (hNt : 1 ≤ Nt) (f : Fin (Nt + 1) → ℝ)
    (hf : ∀ k : Fin (Nt + 1), k ≠ 0 → k ≠ Fin.last Nt → f k = 0) :
    (∑ k : Fin (Nt + 1), f k) = f 0 + f (Fin.last Nt) := by
  have hne : (0 : Fin (Nt + 1)) ≠ Fin.last Nt := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last Nt)),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ 0⟩)]
  have hrest : (∑ k ∈ (Finset.univ.erase (Fin.last Nt)).erase 0, f k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
  rw [hrest, add_zero, add_comm]

/-- Discrete work-energy identity for arbitrary `(N, Nt)` (`1 ≤ Nt`), positive density `0 < ρ₀`,
injective nodes `ξ, η, τ`, and continuous gauge pressure `Pw`: testing the discrete momentum
equations against the nodal-sampled velocity field `(vx_nodes, vy_nodes)` balances Piola–Kirchhoff
stress work, temporal velocity-rate pairing (and its continuum kinetic-power integral), and boundary
trace work. -/
theorem discrete_work_energy_identity {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    let vx_nodes : PrimalNodeIdx N Nt → ℝ :=
      fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φx) (ξ i) (η j) (τ k)
    let vy_nodes : PrimalNodeIdx N Nt → ℝ :=
      fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N Nt *ᵥ φy) (ξ i) (η j) (τ k)
    (spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ vx_nodes vy_nodes x y t)) +
    (vx_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πx) + vy_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πy)) -
    (vx_nodes ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_x - temporalTraceInit N Nt *ᵥ πhat0_x) +
      vy_nodes ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_y -
        temporalTraceInit N Nt *ᵥ πhat0_y)) = 0) ∧
    (spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ vx_nodes vy_nodes x y t)) +
    (spaceTimeRefIntegral (fun x y t ↦
        ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φx x y s) t *
          deriv (fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φx x y r) s) t) +
      spaceTimeRefIntegral (fun x y t ↦
        ρ₀ * deriv (fun s ↦ psi0Expand ξ η τ φy x y s) t *
          deriv (fun s ↦ deriv (fun r ↦ psi0Expand ξ η τ φy x y r) s) t)) -
    ((∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (vx_nodes (i, j, Fin.last Nt) * πhat1_x (i, j) - vx_nodes (i, j, 0) * πhat0_x (i, j))) +
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (vy_nodes (i, j, Fin.last Nt) * πhat1_y (i, j) -
          vy_nodes (i, j, 0) * πhat0_y (i, j)))) = 0) := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨_, _, hm_x, hm_y, _, _⟩
  intro vx_nodes vy_nodes
  have htr_pair : ∀ (v : PrimalNodeIdx N Nt → ℝ) (p₁ p₀ : SpatialNodeIdx N → ℝ),
      v ⬝ᵥ (temporalTraceFinal N Nt *ᵥ p₁ - temporalTraceInit N Nt *ᵥ p₀) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (v (i, j, Fin.last Nt) * p₁ (i, j) - v (i, j, 0) * p₀ (i, j)) := fun v p₁ p₀ ↦ by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htf : ∀ k : Fin (Nt + 1), (temporalTraceFinal N Nt *ᵥ p₁) (i, j, k) =
        if k = Fin.last Nt then p₁ (i, j) else 0 := fun k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceFinal_apply, hi'.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [temporalTraceFinal_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = Fin.last Nt <;> simp [temporalTraceFinal_apply, hk]
    have hti : ∀ k : Fin (Nt + 1), (temporalTraceInit N Nt *ᵥ p₀) (i, j, k) =
        if k = 0 then p₀ (i, j) else 0 := fun k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceInit_apply, hi'.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by simp [temporalTraceInit_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = 0 <;> simp [temporalTraceInit_apply, hk]
    have hne : (0 : Fin (Nt + 1)) ≠ Fin.last Nt := by
      intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
    rw [sum_fin_succ_endpoints hNt _ (fun k hk0 hkl ↦ by
        simp [Pi.sub_apply, htf k, hti k, hk0, hkl])]
    simp only [Pi.sub_apply, htf, hti, ↓reduceIte, hne, hne.symm, sub_zero, zero_sub]
    ring
  have hx := congrArg (fun v ↦ vx_nodes ⬝ᵥ v) hm_x
  have hy := congrArg (fun v ↦ vy_nodes ⬝ᵥ v) hm_y
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg] at hx hy
  have hbase : spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ vx_nodes vy_nodes x y t)) +
      (vx_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πx) + vy_nodes ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ πy)) -
      (vx_nodes ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_x - temporalTraceInit N Nt *ᵥ πhat0_x) +
        vy_nodes ⬝ᵥ (temporalTraceFinal N Nt *ᵥ πhat1_y -
          temporalTraceInit N Nt *ᵥ πhat0_y)) = 0 := by
    rw [spaceTimeRefIntegral_pkStress_matInner hξ hη hPw φx φy vx_nodes vy_nodes,
      dotProduct_sub vx_nodes, dotProduct_sub vy_nodes]; linarith
  have hrate := discrete_velocity_rate_eq_spaceTimeRefIntegral hρ hξ hη hτ hsol
  dsimp only at hrate
  refine ⟨hbase, ?_⟩
  rw [← hrate, ← htr_pair vx_nodes πhat1_x πhat0_x, ← htr_pair vy_nodes πhat1_y πhat0_y]
  exact hbase

/-- For `Nt = 1` and injective temporal nodes `τ` with `τ 0 = -1` and `τ 1 = 1`, the unique
1D temporal edge basis polynomial is the constant `1 / 2`. -/
theorem edgePoly_nt_one {τ : Fin 2 → ℝ} (hτ : Function.Injective τ)
    (hτ0 : τ 0 = -1) (hτ1 : τ 1 = 1) :
    FiniteElement.edgePoly τ 0 = Polynomial.C (1 / 2 : ℝ) := by
  have hsum := FiniteElement.sum_edgePoly (p := 1) le_rfl hτ
  rw [Fin.sum_univ_one] at hsum
  change Polynomial.C (τ 1 - τ 0) * FiniteElement.edgePoly τ 0 = 1 at hsum
  rw [hτ0, hτ1, show (1 : ℝ) - (-1) = 2 by norm_num] at hsum
  have hmul := congrArg (fun p : ℝ[X] ↦ Polynomial.C (1 / 2 : ℝ) * p) hsum
  rw [← mul_assoc, ← Polynomial.C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Polynomial.C_1,
    one_mul, mul_one] at hmul; exact hmul

/-- For `Nt = 1` with `τ 0 = -1` and `τ 1 = 1`, sampling `psi1TauExpand ξ η τ (spaceTimeEt *ᵥ φ)`
at any primal node `(ξ i, η j, τ k)` gives `(1 / 2) * (φ (i, j, 1) - φ (i, j, 0))`. -/
theorem sample_velocity_nt_one {N : ℕ} {ξ η : Fin (N + 1) → ℝ} {τ : Fin 2 → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ 1 = 1)
    (φ : PrimalNodeIdx N 1 → ℝ) (i j : Fin (N + 1)) (k : Fin 2) :
    psi1TauExpand ξ η τ (spaceTimeEt N 1 *ᵥ φ) (ξ i) (η j) (τ k) =
      (1 / 2 : ℝ) * (φ (i, j, 1) - φ (i, j, 0)) := by
  rw [psi1TauExpand_apply, sum_prod3_last, Fin.sum_univ_one]
  rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [FiniteElement.nodalPoly_eval hξ, ite_eq_right_iff.mpr fun h ↦ absurd h hi',
          zero_mul, zero_mul, mul_zero]) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single j (fun _ _ hj' ↦ by
        rw [FiniteElement.nodalPoly_eval hη, ite_eq_right_iff.mpr fun h ↦ absurd h hj',
          mul_zero, zero_mul, mul_zero]) (fun h ↦ (h (Finset.mem_univ j)).elim),
    FiniteElement.nodalPoly_eval hξ, FiniteElement.nodalPoly_eval hη,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    one_mul, one_mul, edgePoly_nt_one hτ hτ0 hτ1, Polynomial.eval_C, spaceTimeEt_mulVec,
    FiniteElement.tensorGrad_snd_snd_apply]
  change (φ (i, j, 1) - φ (i, j, 0)) * (1 / 2 : ℝ) = _; ring

private lemma discreteGrad2DMatrix_smul_nodes {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (c : ℝ) (ux uy : PrimalNodeIdx N Nt → ℝ) (x y t : ℝ) :
    discreteGrad2DMatrix ξ η τ (fun idx ↦ c * ux idx) (fun idx ↦ c * uy idx) x y t =
      c • discreteGrad2DMatrix ξ η τ ux uy x y t := by
  have hcm : ∀ u : PrimalNodeIdx N Nt → ℝ,
      psi0Expand ξ η τ (fun idx ↦ c * u idx) = fun a b d ↦ c * psi0Expand ξ η τ u a b d :=
    fun u ↦ by
      ext a b d; simp only [psi0Expand_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext r col; revert r col
  rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp only [discreteGrad2DMatrix_zero_zero, discreteGrad2DMatrix_zero_one,
      discreteGrad2DMatrix_one_zero, discreteGrad2DMatrix_one_one, Matrix.smul_apply,
      smul_eq_mul, hcm, deriv_const_mul_field]

/-- Exact `Nt = 1` discrete work-energy balance equating half the Piola–Kirchhoff stress work
on the nodal displacement increment `φ(1) - φ(0)` to half the boundary momentum trace work. -/
theorem discrete_work_energy_nt_one {N : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin 2 → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N 1 → ℝ} {φx φy : PrimalNodeIdx N 1 → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ 1 = 1)
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    let vx_diff : SpatialNodeIdx N → ℝ := fun (i, j) ↦ φx (i, j, 1) - φx (i, j, 0)
    let vy_diff : SpatialNodeIdx N → ℝ := fun (i, j) ↦ φy (i, j, 1) - φy (i, j, 0)
    (1 / 2 : ℝ) * spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ (fun (i, j, _) ↦ φx (i, j, 1) - φx (i, j, 0))
          (fun (i, j, _) ↦ φy (i, j, 1) - φy (i, j, 0)) x y t)) =
      (1 / 2 : ℝ) * (vx_diff ⬝ᵥ (πhat1_x - πhat0_x) + vy_diff ⬝ᵥ (πhat1_y - πhat0_y)) := by
  let Δx : PrimalNodeIdx N 1 → ℝ := fun (i, j, _) ↦ φx (i, j, 1) - φx (i, j, 0)
  let Δy : PrimalNodeIdx N 1 → ℝ := fun (i, j, _) ↦ φy (i, j, 1) - φy (i, j, 0)
  have hwork := (discrete_work_energy_identity le_rfl hρ hξ hη hτ hPw hsol).1; dsimp only at hwork
  have hvel : ∀ φ : PrimalNodeIdx N 1 → ℝ,
      (fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N 1 *ᵥ φ) (ξ i) (η j) (τ k)) =
      fun (i, j, _) ↦ (1 / 2 : ℝ) * (φ (i, j, 1) - φ (i, j, 0)) := fun φ ↦
    funext fun ⟨i, j, k⟩ ↦ sample_velocity_nt_one hξ hη hτ hτ0 hτ1 φ i j k
  have hvx : (fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N 1 *ᵥ φx) (ξ i) (η j) (τ k)) =
      fun idx ↦ (1 / 2 : ℝ) * Δx idx := hvel φx
  have hvy : (fun (i, j, k) ↦ psi1TauExpand ξ η τ (spaceTimeEt N 1 *ᵥ φy) (ξ i) (η j) (τ k)) =
      fun idx ↦ (1 / 2 : ℝ) * Δy idx := hvel φy
  have het0 : ∀ (Δ : PrimalNodeIdx N 1 → ℝ) (π : TauEdgeIdx N 1 → ℝ),
      (∀ i j k, Δ (i, j, k) = Δ (i, j, 0)) →
      (fun idx ↦ (1 / 2 : ℝ) * Δ idx) ⬝ᵥ ((spaceTimeEt N 1)ᵀ *ᵥ π) = 0 := fun Δ π hΔ ↦ by
    rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, show spaceTimeEt N 1 *ᵥ
        (fun idx ↦ (1 / 2 : ℝ) * Δ idx) = 0 from funext fun ⟨i, j, k⟩ ↦ by
      rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
      fin_cases k; simp [hΔ i j 1], zero_dotProduct]
  have hstress : spaceTimeRefIntegral (fun x y t ↦
      matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ η τ (fun idx ↦ (1 / 2 : ℝ) * Δx idx)
          (fun idx ↦ (1 / 2 : ℝ) * Δy idx) x y t)) =
      (1 / 2 : ℝ) * spaceTimeRefIntegral (fun x y t ↦
        matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
          (discreteGrad2DMatrix ξ η τ Δx Δy x y t)) := by
    simp only [spaceTimeRefIntegral_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun y _ ↦
        intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [discreteGrad2DMatrix_smul_nodes, matInner_apply, matInner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have htr : ∀ (Δ : PrimalNodeIdx N 1 → ℝ) (p₁ p₀ : SpatialNodeIdx N → ℝ),
      (∀ i j k, Δ (i, j, k) = Δ (i, j, 0)) →
      (fun idx ↦ (1 / 2 : ℝ) * Δ idx) ⬝ᵥ
        (temporalTraceFinal N 1 *ᵥ p₁ - temporalTraceInit N 1 *ᵥ p₀) =
      (1 / 2 : ℝ) * ((fun (i, j) ↦ Δ (i, j, 0)) ⬝ᵥ (p₁ - p₀)) := fun Δ p₁ p₀ hΔ ↦ by
    rw [dotProduct_sub, dotProduct_temporalTraceFinal_mulVec,
      dotProduct_temporalTraceInit_mulVec]
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    dsimp only; rw [hΔ i j (Fin.last 1)]; ring
  rw [hvx, hvy, hstress, het0 Δx πx (fun _ _ _ ↦ rfl), het0 Δy πy (fun _ _ _ ↦ rfl), add_zero,
    htr Δx πhat1_x πhat0_x (fun _ _ _ ↦ rfl), htr Δy πhat1_y πhat0_y (fun _ _ _ ↦ rfl)] at hwork
  linarith

private lemma spatialDualMassMatrix_mul_primal {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) :
    (Matrix.of fun p q : SpatialNodeIdx N ↦
        (FiniteElement.nodalMass1D ξ)⁻¹ p.1 q.1 * (FiniteElement.nodalMass1D η)⁻¹ p.2 q.2) *
      (Matrix.of fun p q : SpatialNodeIdx N ↦
        FiniteElement.nodalMass1D ξ p.1 q.1 * FiniteElement.nodalMass1D η p.2 q.2) = 1 := by
  have invM : ∀ {u : Fin (N + 1) → ℝ}, Function.Injective u →
      (FiniteElement.nodalMass1D u)⁻¹ * FiniteElement.nodalMass1D u = 1 := fun {u} hu ↦
    Matrix.nonsing_inv_mul _ ((FiniteElement.nodalMass1D u).isUnit_iff_isUnit_det.mp
      (FiniteElement.isUnit_nodalMass1D hu))
  ext ⟨i, j⟩ ⟨i'', j''⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [Matrix.of_apply]
  have hsum : (∑ i', ∑ j', ((FiniteElement.nodalMass1D ξ)⁻¹ i i' *
      (FiniteElement.nodalMass1D η)⁻¹ j j') * (FiniteElement.nodalMass1D ξ i' i'' *
      FiniteElement.nodalMass1D η j' j'')) = ((FiniteElement.nodalMass1D ξ)⁻¹ *
      FiniteElement.nodalMass1D ξ) i i'' * ((FiniteElement.nodalMass1D η)⁻¹ *
      FiniteElement.nodalMass1D η) j j'' := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, invM hξ, invM hη]
  by_cases hi : i = i'' <;> by_cases hj : j = j'' <;>
    simp [Matrix.one_apply, Prod.ext_iff, hi, hj]

private lemma spatialRefIntegral_dual_sq {N : ℕ} {ξ η : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (p : SpatialNodeIdx N → ℝ) :
    spatialRefIntegral (fun x y ↦ (spatialDualExpand ξ η p x y) ^ 2) =
      p ⬝ᵥ ((Matrix.of fun a b : SpatialNodeIdx N ↦
        (FiniteElement.nodalMass1D ξ)⁻¹ a.1 b.1 *
        (FiniteElement.nodalMass1D η)⁻¹ a.2 b.2) *ᵥ p) := by
  let Dxy : Matrix (SpatialNodeIdx N) (SpatialNodeIdx N) ℝ := Matrix.of fun a b ↦
    (FiniteElement.nodalMass1D ξ)⁻¹ a.1 b.1 * (FiniteElement.nodalMass1D η)⁻¹ a.2 b.2
  have hswap : ∀ (M₁ M₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (f₁ f₂ : Fin (N + 1) → ℝ),
      (∑ i', ∑ j', p (i', j') * ((∑ i, M₁ i i' * f₁ i) * (∑ j, M₂ j j' * f₂ j))) =
      ∑ i, ∑ j, (∑ i', ∑ j', M₁ i i' * M₂ j j' * p (i', j')) * (f₁ i * f₂ j) := by
    intro M₁ M₂ f₁ f₂
    have h1 : ∀ i' j', p (i', j') * ((∑ i, M₁ i i' * f₁ i) * (∑ j, M₂ j j' * f₂ j)) =
        ∑ i, ∑ j, M₁ i i' * M₂ j j' * p (i', j') * (f₁ i * f₂ j) := fun i' j' ↦ by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1]
    have h2 : ∀ i', (∑ j', ∑ i, ∑ j, M₁ i i' * M₂ j j' * p (i', j') * (f₁ i * f₂ j)) =
        ∑ i, ∑ j, ∑ j', M₁ i i' * M₂ j j' * p (i', j') * (f₁ i * f₂ j) := fun i' ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [h2]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [Finset.sum_mul]
  have hprimal : ∀ x y : ℝ,
      spatialDualExpand ξ η p x y = spatialPrimalExpand ξ η (Dxy *ᵥ p) x y := fun x y ↦ by
    rw [spatialDualExpand_apply, spatialPrimalExpand_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp_rw [FiniteElement.eval_dualEdgePoly, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Dxy, Matrix.of_apply]
    exact hswap _ _ _ _
  rw [show (fun x y ↦ (spatialDualExpand ξ η p x y) ^ 2) = fun x y ↦
      spatialPrimalExpand ξ η (Dxy *ᵥ p) x y * spatialDualExpand ξ η p x y from
    funext fun x ↦ funext fun y ↦ (by rw [sq, hprimal]),
    spatialRefIntegral_primal_mul_dual hξ hη, dotProduct_comm]

private lemma nt_one_operator_entries {N : ℕ} (π : TauEdgeIdx N 1 → ℝ) (p : SpatialNodeIdx N → ℝ)
    (i j : Fin (N + 1)) :
    (((spaceTimeEt N 1)ᵀ *ᵥ π) (i, j, 0) = -π (i, j, 0) ∧
      ((spaceTimeEt N 1)ᵀ *ᵥ π) (i, j, 1) = π (i, j, 0)) ∧
    ((temporalTraceFinal N 1 *ᵥ p) (i, j, 0) = 0 ∧
      (temporalTraceFinal N 1 *ᵥ p) (i, j, 1) = p (i, j)) ∧
    ((temporalTraceInit N 1 *ᵥ p) (i, j, 0) = p (i, j) ∧
      (temporalTraceInit N 1 *ᵥ p) (i, j, 1) = 0) := by
  have het_i : ∀ k : Fin 2, ((spaceTimeEt N 1)ᵀ *ᵥ π) (i, j, k) =
      if k = 1 then π (i, j, 0) else -π (i, j, 0) := fun k ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Matrix.transpose_apply, spaceTimeEt_apply, hi'.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim), Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun _ _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Matrix.transpose_apply, spaceTimeEt_apply, hj'.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim), Fin.sum_univ_one]
    fin_cases k <;>
      simp [Matrix.transpose_apply, spaceTimeEt_apply, FiniteElement.incidence1D_apply]
  have htr : ∀ k₀ k : Fin 2,
      (∑ a : SpatialNodeIdx N, (if i = a.1 ∧ j = a.2 ∧ k = k₀ then (1 : ℝ) else 0) * p a) =
      if k = k₀ then p (i, j) else 0 := fun k₀ k ↦ by
    rw [Finset.sum_eq_single (i, j) (fun a _ ha ↦ by
          split_ifs with h
          · exact absurd (Prod.ext h.1.symm h.2.1.symm) ha
          · exact zero_mul _) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hk : k = k₀ <;> simp [hk]
  refine ⟨⟨by simpa using het_i 0, by simpa using het_i 1⟩,
    ⟨by simp [Matrix.mulVec, dotProduct, temporalTraceFinal_apply, Fin.last],
     by simpa [Matrix.mulVec, dotProduct, temporalTraceFinal_apply, Fin.last] using htr 1 1⟩,
    ⟨by simpa [Matrix.mulVec, dotProduct, temporalTraceInit_apply] using htr 0 0,
     by simp [Matrix.mulVec, dotProduct, temporalTraceInit_apply]⟩⟩

private lemma nt_one_mom_traces {N : ℕ} (π : TauEdgeIdx N 1 → ℝ) (p₁ p₀ : SpatialNodeIdx N → ℝ)
    (D : PrimalNodeIdx N 1 → ℝ)
    (hm : (spaceTimeEt N 1)ᵀ *ᵥ π + D - temporalTraceFinal N 1 *ᵥ p₁ =
      -(temporalTraceInit N 1 *ᵥ p₀)) :
    (p₁ - (fun idx : SpatialNodeIdx N ↦ π (idx.1, idx.2, 0)) =
      fun idx : SpatialNodeIdx N ↦ D (idx.1, idx.2, 1)) ∧
    (p₀ - (fun idx : SpatialNodeIdx N ↦ π (idx.1, idx.2, 0)) =
      fun idx : SpatialNodeIdx N ↦ -D (idx.1, idx.2, 0)) := by
  constructor <;> ext ⟨i, j⟩ <;>
    have h1 := nt_one_operator_entries π p₁ i j <;> have h0 := nt_one_operator_entries π p₀ i j
  · have hr := congrFun hm (i, j, 1)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      h1.1.2, h1.2.1.2, h0.2.2.2, neg_zero] at hr
    change p₁ (i, j) - π (i, j, 0) = D (i, j, 1); linarith
  · have hr := congrFun hm (i, j, 0)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      h1.1.1, h1.2.1.1, h0.2.2.1, sub_zero] at hr
    change p₀ (i, j) - π (i, j, 0) = -D (i, j, 0); linarith

/-- Exact `Nt = 1` boundary momentum trace identities and trace kinetic energy decomposition
in terms of the interior temporal-edge momentum `πx (i, j, 0)` and Piola–Kirchhoff residuals,
under positive reference density `0 < ρ₀`. -/
theorem discrete_trace_energy_change_nt_one {N : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin 2 → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N 1 → ℝ} {φx φy : PrimalNodeIdx N 1 → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hρ : 0 < ρ₀)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    let mx : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πx (i, j, 0)
    let my : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πy (i, j, 0)
    (πhat1_x - mx = fun (i, j) ↦ (discretePKMatrix ξ η τ Pw *ᵥ φy) (i, j, 1)) ∧
    (πhat0_x - mx = fun (i, j) ↦ -(discretePKMatrix ξ η τ Pw *ᵥ φy) (i, j, 0)) ∧
    (πhat1_y - my = fun (i, j) ↦ -(discretePKMatrix ξ η τ Pw *ᵥ φx) (i, j, 1)) ∧
    (πhat0_y - my = fun (i, j) ↦ (discretePKMatrix ξ η τ Pw *ᵥ φx) (i, j, 0)) ∧
    (discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y -
      discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y =
      ρ₀⁻¹ * (mx ⬝ᵥ (πhat1_x - πhat0_x) + my ⬝ᵥ (πhat1_y - πhat0_y)) +
      (1 / 2 : ℝ) * ρ₀⁻¹ *
        ((πhat1_x - mx) ⬝ᵥ (πhat1_x - mx) - (πhat0_x - mx) ⬝ᵥ (πhat0_x - mx) +
         (πhat1_y - my) ⬝ᵥ (πhat1_y - my) - (πhat0_y - my) ⬝ᵥ (πhat0_y - my))) ∧
    (2 * ρ₀ * (discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y -
      discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y) =
      2 * (mx ⬝ᵥ (πhat1_x - πhat0_x) + my ⬝ᵥ (πhat1_y - πhat0_y)) +
      ((πhat1_x - mx) ⬝ᵥ (πhat1_x - mx) - (πhat0_x - mx) ⬝ᵥ (πhat0_x - mx) +
       (πhat1_y - my) ⬝ᵥ (πhat1_y - my) - (πhat0_y - my) ⬝ᵥ (πhat0_y - my))) := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨_, _, hm_x, hm_y, _, _⟩
  dsimp only
  have hx := nt_one_mom_traces πx πhat1_x πhat0_x (discretePKMatrix ξ η τ Pw *ᵥ φy) hm_x
  rw [sub_eq_add_neg ((spaceTimeEt N 1)ᵀ *ᵥ πy)] at hm_y
  have hy := nt_one_mom_traces πy πhat1_y πhat0_y (-(discretePKMatrix ξ η τ Pw *ᵥ φx)) hm_y
  simp only [Pi.neg_apply, neg_neg] at hy
  have hid : ∀ u v m : SpatialNodeIdx N → ℝ,
      u ⬝ᵥ u - v ⬝ᵥ v = 2 * (m ⬝ᵥ (u - v)) + ((u - m) ⬝ᵥ (u - m) - (v - m) ⬝ᵥ (v - m)) :=
    fun u v m ↦ by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let mx : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πx (i, j, 0)
  let my : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πy (i, j, 0)
  have hdiff : discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y -
      discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y =
      ρ₀⁻¹ * (mx ⬝ᵥ (πhat1_x - πhat0_x) + my ⬝ᵥ (πhat1_y - πhat0_y)) +
      (1 / 2 : ℝ) * ρ₀⁻¹ *
        ((πhat1_x - mx) ⬝ᵥ (πhat1_x - mx) - (πhat0_x - mx) ⬝ᵥ (πhat0_x - mx) +
         (πhat1_y - my) ⬝ᵥ (πhat1_y - my) - (πhat0_y - my) ⬝ᵥ (πhat0_y - my)) := by
    rw [discreteTraceKineticEnergy_apply, discreteTraceKineticEnergy_apply, ← mul_sub,
      show πhat1_x ⬝ᵥ πhat1_x + πhat1_y ⬝ᵥ πhat1_y -
        (πhat0_x ⬝ᵥ πhat0_x + πhat0_y ⬝ᵥ πhat0_y) =
        (πhat1_x ⬝ᵥ πhat1_x - πhat0_x ⬝ᵥ πhat0_x) +
          (πhat1_y ⬝ᵥ πhat1_y - πhat0_y ⬝ᵥ πhat0_y) by ring,
      hid πhat1_x πhat0_x mx, hid πhat1_y πhat0_y my]
    ring
  refine ⟨hx.1, hx.2, hy.1, hy.2, hdiff, ?_⟩
  rw [hdiff]
  have hρ_ne : ρ₀ ≠ 0 := hρ.ne'
  field_simp [hρ_ne]
  ring

/-- Exact `Nt = 1` spatial $L^2([-1, 1]^2)$ trace kinetic energy balance: the change in
$L^2$ trace kinetic energy minus the half-step Piola–Kirchhoff stress work equals the exact
`Nt = 1` dual-splitting / boundary-trace-jump residual identity on `[-1, 1]` measured in the
inverse spatial mass norm. -/
theorem discrete_spatial_l2_trace_energy_change_nt_one {N : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin 2 → ℝ} {ρ₀ : ℝ} {Pw : ℝ → ℝ → ℝ → ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N 1 → ℝ} {φx φy : PrimalNodeIdx N 1 → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hρ : 0 < ρ₀) (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hτ : Function.Injective τ) (hτ0 : τ 0 = -1) (hτ1 : τ 1 = 1)
    (hPw : Continuous fun p : ℝ × ℝ × ℝ ↦ Pw p.1 p.2.1 p.2.2)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    let mx : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πx (i, j, 0)
    let my : SpatialNodeIdx N → ℝ := fun (i, j) ↦ πy (i, j, 0)
    let Dxy : Matrix (SpatialNodeIdx N) (SpatialNodeIdx N) ℝ :=
      Matrix.of fun p q ↦ (FiniteElement.nodalMass1D ξ)⁻¹ p.1 q.1 *
        (FiniteElement.nodalMass1D η)⁻¹ p.2 q.2
    discreteSpatialL2TraceEnergy ξ η ρ₀ πhat1_x πhat1_y -
      discreteSpatialL2TraceEnergy ξ η ρ₀ πhat0_x πhat0_y -
      (1 / 2 : ℝ) * spaceTimeRefIntegral (fun x y t ↦
        matInner (Pw x y t • (discreteGrad2DMatrix ξ η τ φx φy x y t).adjugateᵀ)
          (discreteGrad2DMatrix ξ η τ (fun (i, j, _) ↦ φx (i, j, 1) - φx (i, j, 0))
            (fun (i, j, _) ↦ φy (i, j, 1) - φy (i, j, 0)) x y t)) =
      (1 / 2 : ℝ) * ρ₀⁻¹ *
        ((πhat1_x - mx) ⬝ᵥ (Dxy *ᵥ (πhat1_x - mx)) -
         (πhat0_x - mx) ⬝ᵥ (Dxy *ᵥ (πhat0_x - mx)) +
         (πhat1_y - my) ⬝ᵥ (Dxy *ᵥ (πhat1_y - my)) -
         (πhat0_y - my) ⬝ᵥ (Dxy *ᵥ (πhat0_y - my))) := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨hc_x, hc_y, _, _, _, _⟩
  let Mxy : Matrix (SpatialNodeIdx N) (SpatialNodeIdx N) ℝ :=
    Matrix.of fun p q ↦ FiniteElement.nodalMass1D ξ p.1 q.1 * FiniteElement.nodalMass1D η p.2 q.2
  let Dxy : Matrix (SpatialNodeIdx N) (SpatialNodeIdx N) ℝ := Matrix.of fun p q ↦
    (FiniteElement.nodalMass1D ξ)⁻¹ p.1 q.1 * (FiniteElement.nodalMass1D η)⁻¹ p.2 q.2
  have hDsymm : Dxy.IsSymm := by
    have symInv : ∀ u : Fin (N + 1) → ℝ, (FiniteElement.nodalMass1D u)⁻¹.IsSymm := fun u ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (FiniteElement.isSymm_nodalMass1D u).eq]
    ext ⟨i, j⟩ ⟨i', j'⟩; simp only [Dxy, Matrix.transpose_apply, Matrix.of_apply]
    rw [(symInv ξ).apply i' i, (symInv η).apply j' j]
  have hedge : FiniteElement.edgeMass1D τ 0 0 = 1 / 2 := by
    rw [FiniteElement.edgeMass1D_apply, edgePoly_nt_one hτ hτ0 hτ1]
    simp only [Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hΔ_rel : ∀ (π : TauEdgeIdx N 1 → ℝ) (φ : PrimalNodeIdx N 1 → ℝ),
      ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N 1 *ᵥ φ = 0) →
      ρ₀⁻¹ • (Dxy *ᵥ (fun (i, j) ↦ π (i, j, 0))) =
        (1 / 2 : ℝ) • (fun (i, j) ↦ φ (i, j, 1) - φ (i, j, 0)) := fun π φ hc ↦ by
    have hπ := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ π φ).mp hc
    have hm : (fun (i, j) ↦ π (i, j, 0)) =
        ((1 / 2 : ℝ) * ρ₀) • (Mxy *ᵥ fun (i, j) ↦ φ (i, j, 1) - φ (i, j, 0)) := by
      ext ⟨i, j⟩; dsimp only; have hrow := congrFun hπ (i, j, 0)
      rw [Matrix.mulVec, dotProduct, sum_prod3_last, Fin.sum_univ_one] at hrow
      simp only [velocityMassMatrix_tensor_apply, hedge, spaceTimeEt_mulVec,
        FiniteElement.tensorGrad_snd_snd_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero] at hrow
      rw [hrow, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ (by simp only [Mxy, Matrix.of_apply]; ring)
    rw [hm, Matrix.mulVec_smul, Matrix.mulVec_mulVec, spatialDualMassMatrix_mul_primal hξ hη,
      Matrix.one_mulVec, smul_smul, mul_left_comm, inv_mul_cancel₀ hρ.ne', mul_one]
  have hl2 : ∀ u v : SpatialNodeIdx N → ℝ, discreteSpatialL2TraceEnergy ξ η ρ₀ u v =
      (1 / 2 : ℝ) * ρ₀⁻¹ * (u ⬝ᵥ (Dxy *ᵥ u) + v ⬝ᵥ (Dxy *ᵥ v)) := fun u v ↦ by
    rw [discreteSpatialL2TraceEnergy_apply, spatialRefIntegral_add
      ((continuous_spatialDualExpand ξ η u).pow 2) ((continuous_spatialDualExpand ξ η v).pow 2),
      spatialRefIntegral_dual_sq hξ hη u, spatialRefIntegral_dual_sq hξ hη v]
  have hquad : ∀ u v m : SpatialNodeIdx N → ℝ, u ⬝ᵥ (Dxy *ᵥ u) - v ⬝ᵥ (Dxy *ᵥ v) =
      2 * ((Dxy *ᵥ m) ⬝ᵥ (u - v)) +
        ((u - m) ⬝ᵥ (Dxy *ᵥ (u - m)) - (v - m) ⬝ᵥ (Dxy *ᵥ (v - m))) := fun u v m ↦ by
    have hm : ∀ w, m ⬝ᵥ (Dxy *ᵥ w) = (Dxy *ᵥ m) ⬝ᵥ w := fun _ ↦ by
      rw [dotProduct_mulVec_eq, hDsymm.eq]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hm,
      dotProduct_comm u (Dxy *ᵥ m), dotProduct_comm v (Dxy *ᵥ m)]; ring
  dsimp only; rw [hl2 πhat1_x πhat1_y, hl2 πhat0_x πhat0_y,
    discrete_work_energy_nt_one hρ hξ hη hτ hτ0 hτ1 hPw hsol, ← mul_sub]
  rw [show πhat1_x ⬝ᵥ (Dxy *ᵥ πhat1_x) + πhat1_y ⬝ᵥ (Dxy *ᵥ πhat1_y) -
      (πhat0_x ⬝ᵥ (Dxy *ᵥ πhat0_x) + πhat0_y ⬝ᵥ (Dxy *ᵥ πhat0_y)) =
      (πhat1_x ⬝ᵥ (Dxy *ᵥ πhat1_x) - πhat0_x ⬝ᵥ (Dxy *ᵥ πhat0_x)) +
        (πhat1_y ⬝ᵥ (Dxy *ᵥ πhat1_y) - πhat0_y ⬝ᵥ (Dxy *ᵥ πhat0_y)) by ring,
    hquad πhat1_x πhat0_x (fun (i, j) ↦ πx (i, j, 0)),
    hquad πhat1_y πhat0_y (fun (i, j) ↦ πy (i, j, 0))]
  have hlin : ∀ (π : TauEdgeIdx N 1 → ℝ) (φ : PrimalNodeIdx N 1 → ℝ)
      (p₁ p₀ : SpatialNodeIdx N → ℝ),
      ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ π - spaceTimeEt N 1 *ᵥ φ = 0) →
      (1 / 2 : ℝ) * ρ₀⁻¹ * (2 * ((Dxy *ᵥ fun (i, j) ↦ π (i, j, 0)) ⬝ᵥ (p₁ - p₀))) =
        (1 / 2 : ℝ) * ((fun (i, j) ↦ φ (i, j, 1) - φ (i, j, 0)) ⬝ᵥ (p₁ - p₀)) :=
    fun π φ p₁ p₀ hc ↦ by
      have hl : (1 / 2 : ℝ) * ρ₀⁻¹ * (2 * ((Dxy *ᵥ fun (i, j) ↦ π (i, j, 0)) ⬝ᵥ (p₁ - p₀))) =
          (ρ₀⁻¹ • (Dxy *ᵥ fun (i, j) ↦ π (i, j, 0))) ⬝ᵥ (p₁ - p₀) := by
        rw [smul_dotProduct, smul_eq_mul]; ring
      rw [hl, hΔ_rel π φ hc, smul_dotProduct, smul_eq_mul]
  have hlin_x := hlin πx φx πhat1_x πhat0_x hc_x
  have hlin_y := hlin πy φy πhat1_y πhat0_y hc_y; linarith

/-- Exact conservation of discrete trace kinetic energy under positive density `0 < ρ₀` whenever
the final and initial boundary momentum traces match (`πhat1_x = πhat0_x` and
`πhat1_y = πhat0_y`). -/
theorem discrete_trace_energy_conserved_of_matching_traces {N : ℕ} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) {πhat0_x πhat0_y πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hx : πhat1_x = πhat0_x) (hy : πhat1_y = πhat0_y) :
    discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y =
        discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y ∧
      2 * ρ₀ * discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y =
        πhat0_x ⬝ᵥ πhat0_x + πhat0_y ⬝ᵥ πhat0_y := by
  have hcons : discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y =
      discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y := by rw [hx, hy]
  refine ⟨hcons, ?_⟩
  rw [hcons, discreteTraceKineticEnergy_apply]
  have hρ_ne : ρ₀ ≠ 0 := hρ.ne'
  field_simp [hρ_ne]

/-- Exact conservation of discrete trace kinetic energy and bulk kinetic energy equivalence in
the zero-pressure (`Pw = 0`) regime for any `N : ℕ`, `1 ≤ Nt`, `0 < ρ₀`, and injective
spatial/temporal node sets `ξ, η, τ`. -/
theorem discrete_trace_energy_conserved_zero_pressure {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ} {ρ₀ : ℝ}
    {φ0_x φ0_y πhat0_x πhat0_y : SpatialNodeIdx N → ℝ}
    {πx πy : TauEdgeIdx N Nt → ℝ} {φx φy : PrimalNodeIdx N Nt → ℝ}
    {πhat1_x πhat1_y : SpatialNodeIdx N → ℝ}
    (hNt : 1 ≤ Nt) (hρ : 0 < ρ₀)
    (hξ : Function.Injective ξ) (hη : Function.Injective η) (hτ : Function.Injective τ)
    (hsol : IsDiscreteSpaceTimeSolution ξ η τ ρ₀ (fun _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y) :
    πhat1_x = πhat0_x ∧ πhat1_y = πhat0_y ∧
      πx = (fun (i, j, _) ↦ πhat0_x (i, j)) ∧
      πy = (fun (i, j, _) ↦ πhat0_y (i, j)) ∧
      discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y =
        discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y ∧
      discreteKineticEnergy ξ η τ ρ₀ φx φy =
        (1 / 2 : ℝ) *
          (πx ⬝ᵥ ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πx) +
           πy ⬝ᵥ ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πy)) := by
  rcases (isDiscreteSpaceTimeSolution_iff ξ η τ ρ₀ (fun _ _ _ ↦ 0) φ0_x φ0_y πhat0_x πhat0_y
    πx πy φx φy πhat1_x πhat1_y).mp hsol with ⟨hc_x, hc_y, hm_x, hm_y, _, _⟩
  rw [discretePKMatrix_zero, Matrix.zero_mulVec, add_zero] at hm_x
  rw [discretePKMatrix_zero, Matrix.zero_mulVec, sub_zero] at hm_y
  have hlast_ne_zero : (Fin.last Nt : Fin (Nt + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv; omega
  have hm_solve : ∀ (π : TauEdgeIdx N Nt → ℝ) (p₁ p₀ : SpatialNodeIdx N → ℝ),
      (spaceTimeEt N Nt)ᵀ *ᵥ π - temporalTraceFinal N Nt *ᵥ p₁ =
        -(temporalTraceInit N Nt *ᵥ p₀) →
      p₁ = p₀ ∧ π = fun (i, j, _) ↦ p₀ (i, j) := fun π p₁ p₀ hm ↦ by
    have hrow_Et : ∀ (i j : Fin (N + 1)) (k : Fin (Nt + 1)),
        ((spaceTimeEt N Nt)ᵀ *ᵥ π) (i, j, k) =
          ∑ m : Fin Nt, (if m.succ = k then (1 : ℝ) else if m.castSucc = k then -1 else 0) *
            π (i, j, m) := fun i j k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Matrix.transpose_apply, spaceTimeEt_apply, hi'.symm])
          (fun h ↦ (h (Finset.mem_univ i)).elim), Fintype.sum_prod_type,
        Finset.sum_eq_single j (fun _ _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Matrix.transpose_apply, spaceTimeEt_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Matrix.transpose_apply, spaceTimeEt_apply, FiniteElement.incidence1D_apply,
        ite_mul, one_mul, neg_mul, zero_mul, true_and]
      simp only [@eq_comm _ k]
      split_ifs <;> ring
    have hrow_trF : ∀ (i j : Fin (N + 1)) (k : Fin (Nt + 1)),
        (temporalTraceFinal N Nt *ᵥ p₁) (i, j, k) =
          if k = Fin.last Nt then p₁ (i, j) else 0 := fun i j k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceFinal_apply, hi'.symm])
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by
          simp [temporalTraceFinal_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = Fin.last Nt <;> simp [temporalTraceFinal_apply, hk]
    have hrow_trI : ∀ (i j : Fin (N + 1)) (k : Fin (Nt + 1)),
        (temporalTraceInit N Nt *ᵥ p₀) (i, j, k) =
          if k = 0 then p₀ (i, j) else 0 := fun i j k ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [temporalTraceInit_apply, hi'.symm])
          (fun h ↦ (h (Finset.mem_univ i)).elim),
        Finset.sum_eq_single j (fun _ _ hj' ↦ by
          simp [temporalTraceInit_apply, hj'.symm])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
      by_cases hk : k = 0 <;> simp [temporalTraceInit_apply, hk]
    have hπ_const : ∀ (i j : Fin (N + 1)) (m : ℕ) (hm_lt : m < Nt),
        π (i, j, ⟨m, hm_lt⟩) = p₀ (i, j) := by
      intro i j m
      induction m with
      | zero =>
        intro hm_lt
        have hr := congrFun hm (i, j, 0)
        simp only [Pi.sub_apply, Pi.neg_apply, hrow_Et, hrow_trF, hrow_trI, hlast_ne_zero.symm,
          ↓reduceIte, sub_zero] at hr
        have hsum0 : (∑ m' : Fin Nt, (if m'.succ = 0 then (1 : ℝ)
              else if m'.castSucc = 0 then -1 else 0) * π (i, j, m')) =
            -π (i, j, ⟨0, hm_lt⟩) := by
          rw [Finset.sum_eq_single (⟨0, hm_lt⟩ : Fin Nt)]
          · have hcs : (⟨0, hm_lt⟩ : Fin Nt).castSucc = 0 := rfl
            simp [hcs]
          · intro m' _ hm'
            have h1 : m'.succ ≠ 0 := Fin.succ_ne_zero m'
            have h2 : m'.castSucc ≠ 0 := fun heq ↦ hm' (Fin.ext (by
              have hv := congrArg Fin.val heq; simpa using hv))
            simp [h1, h2]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hsum0] at hr; linarith
      | succ m ih =>
        intro hm_lt
        have hm_lt' : m < Nt := Nat.lt_of_succ_lt hm_lt
        have hk0 : (⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ : Fin (Nt + 1)) ≠ 0 := by
          intro h; have hv := congrArg Fin.val h; simp at hv
        have hkl : (⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ : Fin (Nt + 1)) ≠ Fin.last Nt := by
          intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
        have hr := congrFun hm (i, j, ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩)
        simp only [Pi.sub_apply, Pi.neg_apply, hrow_Et, hrow_trF, hrow_trI, hk0, hkl,
          ↓reduceIte, sub_zero, neg_zero] at hr
        let m₀ : Fin Nt := ⟨m, hm_lt'⟩
        let m₁ : Fin Nt := ⟨m + 1, hm_lt⟩
        have hm_ne : m₀ ≠ m₁ := by intro h; have hv := congrArg Fin.val h; simp [m₀, m₁] at hv
        have hsum_step : (∑ m' : Fin Nt, (if m'.succ = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩
              then (1 : ℝ) else if m'.castSucc = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ then -1
              else 0) * π (i, j, m')) =
            π (i, j, m₀) - π (i, j, m₁) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ m₁⟩)]
          have hm₀_eq : m₀.succ = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ := rfl
          have hm₁_ns : m₁.succ ≠ ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ := by
            intro h; have hv := congrArg Fin.val h; simp [m₁] at hv
          have hm₁_cs : m₁.castSucc = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ := rfl
          have hrest : (∑ x ∈ (Finset.univ.erase m₀).erase m₁,
              (if x.succ = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ then (1 : ℝ)
                else if x.castSucc = ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ then -1 else 0) *
                π (i, j, x)) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hne1 : x ≠ m₁ := Finset.ne_of_mem_erase hx
            have hne0 : x ≠ m₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            have hs : x.succ ≠ ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ := fun h ↦ hne0 (Fin.ext (by
              have hv := congrArg Fin.val h; simp [m₀] at hv ⊢; omega))
            have hcs : x.castSucc ≠ ⟨m + 1, Nat.lt_succ_of_lt hm_lt⟩ := fun h ↦ hne1 (Fin.ext (by
              have hv := congrArg Fin.val h; simpa [m₁] using hv))
            simp [hs, hcs]
          rw [hrest, add_zero, hm₀_eq, hm₁_cs]; simp [hm₁_ns]; ring
        rw [hsum_step] at hr
        have ih_m := ih hm_lt'
        change π (i, j, m₀) = p₀ (i, j) at ih_m
        change π (i, j, m₁) = p₀ (i, j)
        linarith
    have hp1 : p₁ = p₀ := by
      ext ⟨i, j⟩
      have hr := congrFun hm (i, j, Fin.last Nt)
      simp only [Pi.sub_apply, Pi.neg_apply, hrow_Et, hrow_trF, hrow_trI, hlast_ne_zero,
        ↓reduceIte, neg_zero] at hr
      let m_last : Fin Nt := ⟨Nt - 1, Nat.sub_lt hNt Nat.zero_lt_one⟩
      have hsum_last : (∑ m' : Fin Nt, (if m'.succ = Fin.last Nt then (1 : ℝ)
            else if m'.castSucc = Fin.last Nt then -1 else 0) * π (i, j, m')) =
          π (i, j, m_last) := by
        rw [Finset.sum_eq_single m_last]
        · have hs : m_last.succ = Fin.last Nt := Fin.ext (by
            simp [m_last]; omega)
          simp [hs]
        · intro m' _ hm'
          have hs : m'.succ ≠ Fin.last Nt := fun h ↦ hm' (Fin.ext (by
            have hv := congrArg Fin.val h; simp [m_last] at hv ⊢; omega))
          have hcs : m'.castSucc ≠ Fin.last Nt := fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega
          simp [hs, hcs]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum_last, hπ_const i j (Nt - 1) (Nat.sub_lt hNt Nat.zero_lt_one)] at hr
      linarith
    exact ⟨hp1, funext fun ⟨i, j, m⟩ ↦ hπ_const i j m.val m.isLt⟩
  obtain ⟨hx, hπx⟩ := hm_solve πx πhat1_x πhat0_x hm_x
  obtain ⟨hy, hπy⟩ := hm_solve πy πhat1_y πhat0_y hm_y
  have he_kin : discreteKineticEnergy ξ η τ ρ₀ φx φy =
      (1 / 2 : ℝ) *
        (πx ⬝ᵥ ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πx) +
         πy ⬝ᵥ ((velocityMassMatrix ξ η τ ρ₀)⁻¹ *ᵥ πy)) := by
    have hcx := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πx φx).mp hc_x
    have hcy := (algebraicConstitutive_iff_eq_mulVec hρ hξ hη hτ πy φy).mp hc_y
    rw [discreteKineticEnergy_apply, ← hcx, ← hcy, sub_eq_zero.mp hc_x, sub_eq_zero.mp hc_y,
      dotProduct_comm _ πx, dotProduct_comm _ πy]
  exact ⟨hx, hy, hπx, hπy, (discrete_trace_energy_conserved_of_matching_traces hρ hx hy).1, he_kin⟩

end

end Papers.arxiv_2512_08841
