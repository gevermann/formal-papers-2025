module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen

/-!
# Numerical Scheme, Cartesian Ghost-Cell Meshing, and Euler Reflecting Boundary Conditions

Formalization under standard Lean axioms of the multi-dimensional conservation-law formulation,
one-dimensional Shu–Osher WENO5 finite-difference spatial discretization coupled with Runge–Kutta
time stepping, two-dimensional embedded Cartesian ghost-cell meshing with closest boundary-point
normals and equally spaced normal-line stencils, and reflecting slip-wall boundary conditions for
the two-dimensional compressible Euler equations.

## Main declarations

- **Multi-dimensional conservation laws**: `coordUpdate`, `fluxDivergence`,
  `IsConservationLawSolution`, `isConservationLawSolution_const`,
  `isConservationLawSolution_eulerFlux_const`, `isConservationLawSolution_travelingWave_1D`,
  `isConservationLawSolution_eulerContactWave_1D`.
- **1D mesh, ghost-cell count, and Shu–Osher / RK3 scheme**: `meshStep`, `cellCenter`,
  `strictMono_cellCenter`, `cellCenter_mem_Ioo_iff`, `stencilIndexRange`, `ghostIndexSet1D`,
  `ghostIndexSet1D_eq_union`, `card_ghostIndexSet1D`, `shuOsherSpatialOp`,
  `sum_shuOsherSpatialOp_Ico`, `shuOsherSpatialOp_const`, `shuOsherRK3_shuOsherSpatialOp_const`,
  `shuOsherSampledOp`, `tvdrk3Step_shuOsherSampledOp_const`.
- **Flux splitting and fifth-order WENO5 accuracy**: `fluxSplitPos`, `fluxSplitNeg`,
  `monotone_fluxSplitPos`, `antitone_fluxSplitNeg`, `weno5LinearFluxPos`, `weno5LinearFluxNeg`,
  `weno5LinearSplitFlux`, `shuOsherSpatialOp_weno5LinearFluxPos_polynomial`,
  `shuOsherSpatialOp_weno5LinearFluxNeg_polynomial`,
  `shuOsherSpatialOp_weno5LinearSplitFlux_polynomial`,
  `abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le`,
  `exists_weno5LinearFluxPos_truncation_bound_Icc`,
  `shuOsherSpatialOp_weno5LinearFluxPos_monomial_six`.
- **2D Cartesian meshing, closest boundary projection, and normal stencils**: `cartesianNode`,
  `cartesianLattice`, `computationalDomain`, `IsGhostCell`, `IsClosestBoundaryPoint`,
  `interiorNormalVec`, `frontier_nonempty_of_nonempty_of_compl_nonempty`,
  `exists_isClosestBoundaryPoint`, `interiorNormalVec_ne_zero`, `norm_interiorNormalVec_pos`,
  `unitInteriorNormal`, `dirichletNormalNode`, `ghostPoint_on_normalLine`,
  `dist_dirichletNormalNode`, `dirichletStencilValues`, `selectBoundaryExtrapolation`,
  `exteriorUnitDisk_isGhostCell_and_closestBoundary_witness`.
- **2D Euler reflecting wall boundary conditions**: `unitOutwardNormal`, `perpVec2D`, `unitTangent`,
  `tangentialVel`, `normalVel`, `reconstructReflectingVel`, `reflectingGhostVel`,
  `reflectingGhostVelOfFrame`, `mirrorReflectVel`, `norm_unitOutwardNormal`, `norm_unitTangent`,
  `inner_unitOutwardNormal_unitTangent`, `reconstructReflectingVel_components`,
  `norm_sq_reconstructReflectingVel`, `normalVel_reconstructReflectingVel_zero`,
  `norm_mirrorReflectVel`, `eulerPressureOfCons_mirrorReflectVel`,
  `mem_eulerAdmissibleSet_mirrorReflectVel_iff`, `reflectingGhostVelOfFrame_neg_tangent`,
  `reflectingGhostVelOfFrame_neg_normal`, `reflectingGhostVel_swap_points`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:nsmp}`, lines 132–263) of `BMZ18.tex` (`arXiv:2501.17590v1`):
- Lines 134–142: `coordUpdate`, `fluxDivergence`, `IsConservationLawSolution`.
- Lines 143–164, 177–181: `meshStep`, `cellCenter`, `ghostIndexSet1D`,
  `shuOsherSpatialOp`, `fluxSplitPos`, `fluxSplitNeg`, `weno5LinearFluxPos`, `weno5LinearFluxNeg`,
  `weno5LinearSplitFlux`, polynomial exactness, `O(h^5)` truncation error, and TVDRK3 preservation.
- Lines 165–238: `cartesianNode`, `computationalDomain`, `IsGhostCell`,
  `IsClosestBoundaryPoint`, `interiorNormalVec`, `dirichletNormalNode`,
  `selectBoundaryExtrapolation`.
- Lines 239–263: `unitOutwardNormal`, `unitTangent`, `tangentialVel`, `normalVel`,
  `reconstructReflectingVel`, `reflectingGhostVel`, Euler admissibility, and frame sign invariance.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

noncomputable section

namespace Papers.arxiv_2501_17590

/-! ### 1. Multi-Dimensional Hyperbolic Conservation Laws -/

section ConservationLaw

/-- Coordinate perturbation updating coordinate `α` of `x : EuclideanSpace ℝ (Fin d)` to `ξ`. -/
def coordUpdate {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + (ξ - x α) • EuclideanSpace.single α (1 : ℝ)

theorem coordUpdate_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    coordUpdate x α ξ = x + (ξ - x α) • EuclideanSpace.single α (1 : ℝ) := rfl

@[simp, grind =] theorem coordUpdate_same {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d)
    (ξ : ℝ) : coordUpdate x α ξ α = ξ := by simp [coordUpdate_def]

@[simp, grind =] theorem coordUpdate_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {α β : Fin d}
    (ξ : ℝ) (h : β ≠ α) : coordUpdate x α ξ β = x β := by simp [coordUpdate_def, h]

@[simp, grind =] theorem coordUpdate_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    coordUpdate x α (x α) = x := by rw [coordUpdate_def, sub_self, zero_smul, add_zero]

/-- Equivalence between `coordUpdate` and `Function.update` lifted via `WithLp.toLp 2`. -/
theorem coordUpdate_eq_toLp_update {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    coordUpdate x α ξ = WithLp.toLp 2 (Function.update x.ofLp α ξ) := by
  ext β; by_cases h : β = α <;> simp [h]

/-- Spatial flux divergence $\nabla \cdot f(w)(x) =
\sum_{\alpha} \partial_{x_\alpha} f_\alpha(w(x))$ on `EuclideanSpace ℝ (Fin d)`. -/
def fluxDivergence {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin d → E → E) (w : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  ∑ α : Fin d, deriv (fun ξ ↦ f α (w (coordUpdate x α ξ))) (x α)

theorem fluxDivergence_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin d → E → E) (w : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    fluxDivergence f w x = ∑ α : Fin d, deriv (fun ξ ↦ f α (w (coordUpdate x α ξ))) (x α) := rfl

@[simp] theorem fluxDivergence_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin d → E → E) (c : E) (x : EuclideanSpace ℝ (Fin d)) :
    fluxDivergence f (fun _ ↦ c) x = 0 := by simp [fluxDivergence_def]

/-- Classical solution predicate for $u_t + \nabla \cdot f(u) = 0$ on $\Omega \times (0, \infty)$
with initial data $u(x, 0) = u_0(x)$ on $\Omega$. -/
def IsConservationLawSolution {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : Fin d → E → E)
    (u₀ : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d) → ℝ → E) : Prop :=
  (∀ x ∈ Ω, u x 0 = u₀ x) ∧ ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ (u x) t ∧
    (∀ α : Fin d, DifferentiableAt ℝ (fun ξ ↦ f α (u (coordUpdate x α ξ) t)) (x α)) ∧
    deriv (u x) t + fluxDivergence f (fun y ↦ u y t) x = 0

theorem isConservationLawSolution_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : Fin d → E → E)
    (u₀ : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    IsConservationLawSolution Ω f u₀ u = ((∀ x ∈ Ω, u x 0 = u₀ x) ∧ ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (u x) t ∧
      (∀ α : Fin d, DifferentiableAt ℝ (fun ξ ↦ f α (u (coordUpdate x α ξ) t)) (x α)) ∧
      deriv (u x) t + fluxDivergence f (fun y ↦ u y t) x = 0) := rfl

@[simp, grind =] theorem isConservationLawSolution_iff {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin d → E → E} {u₀ : EuclideanSpace ℝ (Fin d) → E}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → E} :
    IsConservationLawSolution Ω f u₀ u ↔ (∀ x ∈ Ω, u x 0 = u₀ x) ∧ ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (u x) t ∧
      (∀ α : Fin d, DifferentiableAt ℝ (fun ξ ↦ f α (u (coordUpdate x α ξ) t)) (x α)) ∧
      deriv (u x) t + fluxDivergence f (fun y ↦ u y t) x = 0 := Iff.rfl

/-- Every spatially and temporally constant state `c : E` solves `IsConservationLawSolution`. -/
theorem isConservationLawSolution_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : Fin d → E → E) (c : E) :
    IsConservationLawSolution Ω f (fun _ ↦ c) (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨differentiableAt_const c, fun _ ↦ differentiableAt_const _,
    by simp⟩⟩

/-- Every uniform conservative Euler state solves `CompressibleEuler.eulerFlux γ` on `Ω`. -/
theorem isConservationLawSolution_eulerFlux_const {d : ℕ} (γ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (U₀ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConservationLawSolution Ω (CompressibleEuler.eulerFlux γ) (fun _ ↦ U₀) (fun _ _ ↦ U₀) :=
  isConservationLawSolution_const Ω (CompressibleEuler.eulerFlux γ) U₀

/-- 1D traveling-wave solution: for differentiable `g : ℝ → E`, $u(x, t) = g(x_0 - a t)$ solves
linear advection $u_t + (a u)_x = 0$. -/
theorem isConservationLawSolution_travelingWave_1D {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) (a : ℝ) {g : ℝ → E} (hg : Differentiable ℝ g) :
    IsConservationLawSolution Ω (fun _ v ↦ a • v)
      (fun x ↦ g (x 0)) (fun x t ↦ g (x 0 - a * t)) := by
  refine ⟨fun x _ ↦ by simp, fun x _ t _ ↦ ?_⟩
  have ht_arg : HasDerivAt (fun s : ℝ ↦ x 0 - a * s) (-a) t :=
    ((hasDerivAt_const t (x 0)).sub ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)
  have ht_u : HasDerivAt (fun s : ℝ ↦ g (x 0 - a * s)) ((-a) • deriv g (x 0 - a * t)) t :=
    HasDerivAt.scomp t (hg (x 0 - a * t)).hasDerivAt ht_arg
  have hx_comp : HasDerivAt (fun ξ : ℝ ↦ g (ξ - a * t)) (deriv g (x 0 - a * t)) (x 0) :=
    (HasDerivAt.scomp (x 0) (hg (x 0 - a * t)).hasDerivAt
      ((hasDerivAt_id (x 0)).sub_const (a * t))).congr_deriv (one_smul ℝ _)
  have hx_f : HasDerivAt (fun ξ : ℝ ↦ a • g (coordUpdate x 0 ξ 0 - a * t))
      (a • deriv g (x 0 - a * t)) (x 0) := by
    rw [show (fun ξ : ℝ ↦ a • g (coordUpdate x 0 ξ 0 - a * t)) = fun ξ ↦ a • g (ξ - a * t) from
      funext fun ξ ↦ by simp]
    exact hx_comp.const_smul a
  refine ⟨ht_u.differentiableAt, fun α ↦ Subsingleton.elim α 0 ▸ hx_f.differentiableAt, ?_⟩
  rw [fluxDivergence_def, Fin.sum_univ_one, ht_u.deriv, hx_f.deriv, neg_smul, neg_add_cancel]

/-- Non-constant 1D compressible Euler contact wave: for $\gamma > 1$, $p_0 > 0$, uniform velocity
$v_0$, and positive differentiable density $\rho_0$, advecting $\rho(x, t) = \rho_0(x_0 - v_0 t)$
at uniform velocity and pressure solves `CompressibleEuler.eulerFlux γ` inside
`CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem isConservationLawSolution_eulerContactWave_1D {γ p₀ : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (v₀ : EuclideanSpace ℝ (Fin 1))
    {ρ₀ : ℝ → ℝ} (hρ_diff : Differentiable ℝ ρ₀) (hρ_pos : ∀ s, 0 < ρ₀ s)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    let U : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := fun x t ↦
      let r := ρ₀ (x 0 - v₀ 0 * t); (r, r • v₀, p₀ / (γ - 1) + (1 / 2) * r * ‖v₀‖ ^ 2)
    (∀ x t, U x t ∈ CompressibleEuler.eulerAdmissibleSet 1) ∧
      IsConservationLawSolution Ω (CompressibleEuler.eulerFlux γ) (fun x ↦ U x 0) U := by
  intro U; have hγ1 : (0 : ℝ) < γ - 1 := sub_pos.mpr hγ
  have hadm : ∀ x t, U x t ∈ CompressibleEuler.eulerAdmissibleSet 1 := fun x t ↦ by
    dsimp only [U]; set r := ρ₀ (x 0 - v₀ 0 * t); have hr : 0 < r := hρ_pos _
    have hkin : ‖r • v₀‖ ^ 2 / (2 * r) = (1 / 2) * r * ‖v₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]; field_simp [hr.ne']
    exact ⟨hr, by rw [hkin]; simp [div_pos hp₀ hγ1]⟩
  refine ⟨hadm, ⟨fun _ _ ↦ rfl, fun x _ t _ ↦ ?_⟩⟩
  set s₀ := x 0 - v₀ 0 * t
  have hin_t : HasDerivAt (fun s : ℝ ↦ x 0 - v₀ 0 * s) (-v₀ 0) t :=
    ((hasDerivAt_const t (x 0)).sub ((hasDerivAt_id t).const_mul (v₀ 0))).congr_deriv (by ring)
  have hρt : HasDerivAt (fun s : ℝ ↦ ρ₀ (x 0 - v₀ 0 * s)) (-v₀ 0 * deriv ρ₀ s₀) t :=
    (HasDerivAt.scomp t (hρ_diff s₀).hasDerivAt hin_t).congr_deriv
      (by simp [s₀, smul_eq_mul, mul_comm])
  have hUt : HasDerivAt (U x) (-v₀ 0 * deriv ρ₀ s₀, (-v₀ 0 * deriv ρ₀ s₀) • v₀,
      (1 / 2) * (-v₀ 0 * deriv ρ₀ s₀) * ‖v₀‖ ^ 2) t :=
    HasDerivAt.prodMk hρt (HasDerivAt.prodMk (hρt.smul_const v₀)
      ((((hρt.const_mul (1 / 2 : ℝ)).mul_const (‖v₀‖ ^ 2)).const_add
        (p₀ / (γ - 1))).congr_deriv (by ring)))
  have hflux_eq : ∀ ξ : ℝ, CompressibleEuler.eulerFlux γ 0 (U (coordUpdate x 0 ξ) t) =
      (ρ₀ (ξ - v₀ 0 * t) * v₀ 0,
        (ρ₀ (ξ - v₀ 0 * t) * v₀ 0) • v₀ + p₀ • EuclideanSpace.single 0 (1 : ℝ),
        (p₀ / (γ - 1) + p₀) * v₀ 0 + (1 / 2) * (ρ₀ (ξ - v₀ 0 * t) * v₀ 0) * ‖v₀‖ ^ 2) := fun ξ ↦ by
    dsimp only [U]; simp only [coordUpdate_same]; set r := ρ₀ (ξ - v₀ 0 * t)
    have hr : r ≠ 0 := (hρ_pos _).ne'
    have hvel : (r • v₀) 0 / r = v₀ 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hr]
    have hpres : CompressibleEuler.eulerPressureOfCons γ
        (r, r • v₀, p₀ / (γ - 1) + (1 / 2) * r * ‖v₀‖ ^ 2) = p₀ := by
      rw [CompressibleEuler.eulerPressureOfCons_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hρ_pos _), mul_pow]; field_simp [hr, hγ1.ne']; ring
    rw [CompressibleEuler.eulerFlux_def, hvel, hpres, PiLp.smul_apply, smul_eq_mul, smul_smul,
      mul_comm (v₀ 0) r]; exact Prod.ext rfl (Prod.ext rfl (by ring))
  have hρx : HasDerivAt (fun ξ : ℝ ↦ ρ₀ (ξ - v₀ 0 * t) * v₀ 0) (v₀ 0 * deriv ρ₀ s₀) (x 0) :=
    ((HasDerivAt.scomp (x 0) (hρ_diff s₀).hasDerivAt
      ((hasDerivAt_id (x 0)).sub_const (v₀ 0 * t))).mul_const (v₀ 0)).congr_deriv
      (by simp [s₀, mul_comm])
  have hFx : HasDerivAt (fun ξ ↦ CompressibleEuler.eulerFlux γ 0 (U (coordUpdate x 0 ξ) t))
      (v₀ 0 * deriv ρ₀ s₀, (v₀ 0 * deriv ρ₀ s₀) • v₀,
        (1 / 2) * (v₀ 0 * deriv ρ₀ s₀) * ‖v₀‖ ^ 2) (x 0) := by
    rw [funext hflux_eq]
    exact HasDerivAt.prodMk hρx (HasDerivAt.prodMk ((hρx.smul_const v₀).add_const _)
      ((((hρx.const_mul (1 / 2 : ℝ)).mul_const (‖v₀‖ ^ 2)).const_add _).congr_deriv (by ring)))
  refine ⟨hUt.differentiableAt, fun α ↦ Subsingleton.elim α 0 ▸ hFx.differentiableAt, ?_⟩
  rw [fluxDivergence_def, Fin.sum_univ_one, hUt.deriv, hFx.deriv]
  refine Prod.ext (by change -v₀ 0 * deriv ρ₀ s₀ + v₀ 0 * deriv ρ₀ s₀ = 0; ring) (Prod.ext ?_ ?_)
  · change (-v₀ 0 * deriv ρ₀ s₀) • v₀ + (v₀ 0 * deriv ρ₀ s₀) • v₀ = 0; module
  · change (1 / 2) * (-v₀ 0 * deriv ρ₀ s₀) * ‖v₀‖ ^ 2 +
      (1 / 2) * (v₀ 0 * deriv ρ₀ s₀) * ‖v₀‖ ^ 2 = 0; ring

end ConservationLaw

/-! ### 2. One-Dimensional Mesh, Ghost-Cell Count, Shu–Osher Operator, and WENO5 Consistency -/

section ShuOsherAndWeno5

/-- Uniform cell width $h = 1 / N$ on $(0, 1)$. -/
def meshStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Cell-centered grid coordinate $x_j = (j + 1 / 2) h$ for $j \in \mathbb{Z}$. -/
def cellCenter (N : ℕ) (j : ℤ) : ℝ := ((j : ℝ) + 1 / 2) * meshStep N

theorem meshStep_def (N : ℕ) : meshStep N = 1 / (N : ℝ) := rfl
theorem cellCenter_def (N : ℕ) (j : ℤ) : cellCenter N j = ((j : ℝ) + 1 / 2) * meshStep N := rfl

@[simp, grind =] theorem meshStep_zero : meshStep 0 = 0 := by simp [meshStep_def]

/-- For $0 < N$, the mesh step $h = 1 / N$ is strictly positive. -/
theorem meshStep_pos {N : ℕ} (hN : 0 < N) : 0 < meshStep N := by rw [meshStep_def]; positivity

/-- Partition identity $N \cdot h = 1$ for $0 < N$. -/
theorem natCast_mul_meshStep {N : ℕ} (hN : 0 < N) : (N : ℝ) * meshStep N = 1 := by
  rw [meshStep_def, mul_one_div, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Adjacent cell centers have uniform spacing $x_{j+1} - x_j = h$. -/
theorem cellCenter_add_one_sub (N : ℕ) (j : ℤ) :
    cellCenter N (j + 1) - cellCenter N j = meshStep N := by
  rw [cellCenter_def, cellCenter_def]; push_cast; ring

/-- For $0 < N$, $j \mapsto x_j$ is strictly increasing on $\mathbb{Z}$. -/
theorem strictMono_cellCenter {N : ℕ} (hN : 0 < N) : StrictMono (cellCenter N) := fun i j hij ↦
  mul_lt_mul_of_pos_right (by linarith [show (i : ℝ) < (j : ℝ) from Int.cast_lt.mpr hij])
    (meshStep_pos hN)

/-- Every interior index $0 \le j < N$ places $x_j \in (0, 1)$. -/
theorem cellCenter_mem_Ioo_of_bounds {N : ℕ} (hN : 0 < N) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN : j < (N : ℤ)) : cellCenter N j ∈ Set.Ioo 0 1 := by
  have hpos : 0 < meshStep N := meshStep_pos hN
  have hj_real : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have hj1_real : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hjN
  exact ⟨mul_pos (by linarith) hpos,
    (mul_lt_mul_of_pos_right (by linarith) hpos).trans_eq (natCast_mul_meshStep hN)⟩

/-- Exact characterization of interior cell centers: for $0 < N$, $x_j \in (0, 1) \iff 0 \le j < N$.
-/
theorem cellCenter_mem_Ioo_iff {N : ℕ} (hN : 0 < N) {j : ℤ} :
    cellCenter N j ∈ Set.Ioo 0 1 ↔ 0 ≤ j ∧ j < (N : ℤ) := by
  refine ⟨fun ⟨hleft, hright⟩ ↦ ?_, fun ⟨hj0, hjN⟩ ↦ cellCenter_mem_Ioo_of_bounds hN hj0 hjN⟩
  have hpos : 0 < meshStep N := meshStep_pos hN
  rw [cellCenter_def] at hleft hright
  have hj_gt : (0 : ℝ) < (j : ℝ) + 1 / 2 := (mul_pos_iff_of_pos_right hpos).mp hleft
  have hj_lt : (j : ℝ) + 1 / 2 < (N : ℝ) := (mul_lt_mul_iff_of_pos_right hpos).mp
    (by rwa [natCast_mul_meshStep hN])
  refine ⟨?_, ?_⟩
  · by_contra hneg; push Not at hneg
    linarith [show (j : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hneg]
  · by_contra hge; push Not at hge
    linarith [show (N : ℝ) ≤ (j : ℝ) by exact_mod_cast hge]

/-- Full 1D stencil index set $\{-k, \dots, N + k - 1\}$ needed across $0 \le j < N$ by a
$2k$-point Shu–Osher numerical flux of order $2k - 1$. -/
def stencilIndexRange (N k : ℕ) : Finset ℤ := Finset.Ico (-(k : ℤ)) ((N : ℤ) + (k : ℤ))

/-- Exterior 1D ghost-cell index set outside $\{0, \dots, N - 1\}$. -/
def ghostIndexSet1D (N k : ℕ) : Finset ℤ := stencilIndexRange N k \ Finset.Ico 0 (N : ℤ)

theorem stencilIndexRange_def (N k : ℕ) :
    stencilIndexRange N k = Finset.Ico (-(k : ℤ)) ((N : ℤ) + (k : ℤ)) := rfl
theorem ghostIndexSet1D_def (N k : ℕ) :
    ghostIndexSet1D N k = stencilIndexRange N k \ Finset.Ico 0 (N : ℤ) := rfl

/-- Left and right $2k$-point interface stencils at every interior cell $0 \le j < N$ lie inside
`stencilIndexRange N k`. -/
theorem stencil_indices_mem_stencilIndexRange {N k : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Ico (0 : ℤ) (N : ℤ)) (s : Fin (2 * k)) :
    j - (k : ℤ) + (s : ℤ) ∈ stencilIndexRange N k ∧
      j - (k : ℤ) + 1 + (s : ℤ) ∈ stencilIndexRange N k := by
  rw [Finset.mem_Ico] at hj
  have hs : (s : ℤ) < 2 * (k : ℤ) := by exact_mod_cast s.isLt
  simp only [stencilIndexRange_def, Finset.mem_Ico]; omega

/-- Decomposition of `ghostIndexSet1D N k` into $k$ left and $k$ right ghost indices. -/
theorem ghostIndexSet1D_eq_union (N k : ℕ) :
    ghostIndexSet1D N k = Finset.Ico (-(k : ℤ)) 0 ∪ Finset.Ico (N : ℤ) ((N : ℤ) + (k : ℤ)) := by
  ext m; simp only [ghostIndexSet1D_def, stencilIndexRange_def, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_Ico]; omega

/-- Exact 1D ghost-cell count: a $(2k - 1)$-th order WENO scheme requires $2k$ ghost cells. -/
@[simp, grind =] theorem card_ghostIndexSet1D (N k : ℕ) : (ghostIndexSet1D N k).card = 2 * k := by
  rw [ghostIndexSet1D_eq_union, Finset.card_union_of_disjoint]
  · simp only [Int.card_Ico]; omega
  · refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
    simp only [Finset.mem_Ico] at hm1 hm2; omega

/-- Semi-discrete Shu–Osher spatial operator
$L(v)_j = -\frac{1}{h}\bigl(\hat{f}_{j+1/2} - \hat{f}_{j-1/2}\bigr)$ for a $2k$-point flux. -/
def shuOsherSpatialOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) (j : ℤ) : E :=
  -(1 / h) • (numFlux (fun s ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) -
    numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ))))

theorem shuOsherSpatialOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux v j =
      -(1 / h) • (numFlux (fun s ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) -
        numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ)))) := rfl

/-- Additivity of `shuOsherSpatialOp` when `numFlux` is additive. -/
theorem shuOsherSpatialOp_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) {numFlux : (Fin (2 * k) → E) → E}
    (hadd : ∀ w₁ w₂, numFlux (w₁ + w₂) = numFlux w₁ + numFlux w₂) (v₁ v₂ : ℤ → E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux (v₁ + v₂) j =
      shuOsherSpatialOp k h numFlux v₁ j + shuOsherSpatialOp k h numFlux v₂ j := by
  rw [shuOsherSpatialOp_def, shuOsherSpatialOp_def, shuOsherSpatialOp_def]
  have hr : (fun s : Fin (2 * k) ↦ (v₁ + v₂) (j - (k : ℤ) + 1 + (s : ℤ))) =
      (fun s : Fin (2 * k) ↦ v₁ (j - (k : ℤ) + 1 + (s : ℤ))) +
        (fun s : Fin (2 * k) ↦ v₂ (j - (k : ℤ) + 1 + (s : ℤ))) := rfl
  have hl : (fun s : Fin (2 * k) ↦ (v₁ + v₂) (j - (k : ℤ) + (s : ℤ))) =
      (fun s : Fin (2 * k) ↦ v₁ (j - (k : ℤ) + (s : ℤ))) +
        (fun s : Fin (2 * k) ↦ v₂ (j - (k : ℤ) + (s : ℤ))) := rfl
  rw [hr, hl, hadd, hadd]; module

/-- Discrete telescoping conservation of `shuOsherSpatialOp` over `0 ≤ j < N` for `h ≠ 0`. -/
theorem sum_shuOsherSpatialOp_Ico {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k N : ℕ) {h : ℝ} (hh : h ≠ 0) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) :
    h • (∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), shuOsherSpatialOp k h numFlux v j) =
      numFlux (fun s ↦ v (-(k : ℤ) + (s : ℤ))) -
        numFlux (fun s ↦ v ((N : ℤ) - (k : ℤ) + (s : ℤ))) := by
  let F : ℤ → E := fun j ↦ numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ)))
  have hrange :
      Finset.Ico (0 : ℤ) (N : ℤ) = (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm0, _⟩ ↦ ⟨m.toNat, by omega, Int.toNat_of_nonneg hm0⟩,
      fun ⟨n, hn, hm⟩ ↦ hm ▸ ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hn⟩⟩
  have htel_range : ∀ M : ℕ, (∑ n ∈ Finset.range M, (F ((n : ℤ) + 1) - F (n : ℤ))) =
      F (M : ℤ) - F 0 := fun M ↦ by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; abel
  have htel : (∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), (F (j + 1) - F j)) = F (N : ℤ) - F 0 := by
    rw [hrange, Finset.sum_map]; exact htel_range N
  have hterm : ∀ j : ℤ, h • shuOsherSpatialOp k h numFlux v j = -(F (j + 1) - F j) := fun j ↦ by
    rw [shuOsherSpatialOp_def, smul_smul, mul_neg, mul_one_div, div_self hh, neg_one_smul]
    have hshift : (fun s : Fin (2 * k) ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) =
        fun s : Fin (2 * k) ↦ v ((j + 1) - (k : ℤ) + (s : ℤ)) := by ext s; congr 1; ring
    rw [hshift]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib, htel]
  simp [F, sub_eq_add_neg, add_comm]

/-- Constant-state annihilation of `shuOsherSpatialOp`. -/
@[simp] theorem shuOsherSpatialOp_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (c : E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux (fun _ ↦ c) j = 0 := by simp [shuOsherSpatialOp_def]

/-- Consistency and constant-state annihilation of `shuOsherSpatialOp`. -/
theorem shuOsherSpatialOp_const_of_consistent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) {numFlux : (Fin (2 * k) → E) → E} {f : E → E}
    (hcons : ∀ c, numFlux (fun _ ↦ c) = f c) (c : E) (j : ℤ) :
    numFlux (fun _ ↦ c) = f c ∧ shuOsherSpatialOp k h numFlux (fun _ ↦ c) j = 0 :=
  ⟨hcons c, shuOsherSpatialOp_const k h numFlux c j⟩

/-- Coupling `shuOsherSpatialOp` with 3-stage Shu–Osher RK3 preserves constant grid states. -/
theorem shuOsherRK3_shuOsherSpatialOp_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h dt : ℝ) (numFlux : (Fin (2 * k) → E) → E) (c : E) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (shuOsherSpatialOp k h numFlux) dt (fun _ ↦ c) 3 = fun _ ↦ c := by
  set L := shuOsherSpatialOp k h numFlux; set vc : ℤ → E := fun _ ↦ c
  have hL : L vc = 0 := funext fun j ↦ shuOsherSpatialOp_const k h numFlux c j
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt vc 1 = vc := by
    rw [shuOsherStages_succ, Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero, hL, smul_zero,
      add_zero]
    exact one_smul ℝ vc
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt vc 2 = vc := by
    rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero,
      hs1, hL, smul_zero, smul_zero, add_zero, add_zero]
    change (3 / 4 : ℝ) • vc + (1 / 4 : ℝ) • vc = vc; module
  rw [shuOsherStages_succ, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, hs1, hs2, hL, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
    add_zero]
  change (1 / 3 : ℝ) • vc + (0 : ℝ) • vc + (2 / 3 : ℝ) • vc = vc; module

/-- Sampled 1D Shu–Osher operator on `EuclideanSpace ℝ (Fin 1) → ℝ` for `tvdrk3Step`. -/
def shuOsherSampledOp (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  shuOsherSpatialOp k h numFlux (fun m ↦ u (coordUpdate x 0 (x 0 + (m : ℝ) * h))) 0

theorem shuOsherSampledOp_def (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    shuOsherSampledOp k h numFlux u x =
      shuOsherSpatialOp k h numFlux (fun m ↦ u (coordUpdate x 0 (x 0 + (m : ℝ) * h))) 0 := rfl

/-- `NumericalAnalysis.tvdrk3Step` coupled with `shuOsherSampledOp` preserves constant states. -/
theorem tvdrk3Step_shuOsherSampledOp_const (k : ℕ) (h dt c : ℝ)
    (numFlux : (Fin (2 * k) → ℝ) → ℝ) :
    NumericalAnalysis.tvdrk3Step (shuOsherSampledOp k h numFlux) dt (fun _ ↦ c) = fun _ ↦ c :=
  NumericalAnalysis.tvdrk3Step_const (funext fun _ ↦ by simp [shuOsherSampledOp_def]) dt

/-- Positive scalar flux splitting $f^+(u) = \frac{1}{2}(f(u) + \alpha u)$. -/
def fluxSplitPos (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2) * (f u + α * u)

/-- Negative scalar flux splitting $f^-(u) = \frac{1}{2}(f(u) - \alpha u)$. -/
def fluxSplitNeg (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2) * (f u - α * u)

theorem fluxSplitPos_def (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u = (1 / 2) * (f u + α * u) := rfl
theorem fluxSplitNeg_def (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitNeg α f u = (1 / 2) * (f u - α * u) := rfl

/-- Exact consistency of flux splitting: $f^+(u) + f^-(u) = f(u)$. -/
@[simp, grind =] theorem fluxSplitPos_add_fluxSplitNeg (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u + fluxSplitNeg α f u = f u := by
  rw [fluxSplitPos_def, fluxSplitNeg_def]; ring

/-- Bridge to `NumericalAnalysis.lfFluxPos` and `NumericalAnalysis.lfFluxNeg`. -/
theorem fluxSplit_eq_lfFlux (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u = NumericalAnalysis.lfFluxPos α (f u) u ∧
      fluxSplitNeg α f u = NumericalAnalysis.lfFluxNeg α (f u) u := ⟨rfl, rfl⟩

/-- Upwind wave-speed monotonicity: if $|f'(u)| \le \alpha$ everywhere, $f^+$ is monotone. -/
theorem monotone_fluxSplitPos {α : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hα : ∀ u, |deriv f u| ≤ α) : Monotone (fluxSplitPos α f) := by
  have hd : ∀ u, HasDerivAt (fluxSplitPos α f) ((1 / 2) * (deriv f u + α)) u := fun u ↦
    ((hf u).hasDerivAt.add (((hasDerivAt_id u).const_mul α).congr_deriv (mul_one α))).const_mul _
  refine monotone_of_deriv_nonneg (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
  rw [(hd u).deriv]; linarith [neg_le_of_abs_le (hα u)]

/-- Downwind wave-speed antitonicity: if $|f'(u)| \le \alpha$ everywhere, $f^-$ is antitone. -/
theorem antitone_fluxSplitNeg {α : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hα : ∀ u, |deriv f u| ≤ α) : Antitone (fluxSplitNeg α f) := by
  have hd : ∀ u, HasDerivAt (fluxSplitNeg α f) ((1 / 2) * (deriv f u - α)) u := fun u ↦
    ((hf u).hasDerivAt.sub (((hasDerivAt_id u).const_mul α).congr_deriv (mul_one α))).const_mul _
  refine antitone_of_deriv_nonpos (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
  rw [(hd u).deriv]; linarith [le_of_abs_le (hα u)]

/-- Fifth-order positive-wind linear WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`. -/
def weno5LinearFluxPos (w : Fin 6 → ℝ) : ℝ :=
  (1 / 60) * (2 * w 0 - 13 * w 1 + 47 * w 2 + 27 * w 3 - 3 * w 4)

/-- Fifth-order negative-wind linear WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`. -/
def weno5LinearFluxNeg (w : Fin 6 → ℝ) : ℝ :=
  (1 / 60) * (-3 * w 1 + 27 * w 2 + 47 * w 3 - 13 * w 4 + 2 * w 5)

/-- Fifth-order flux-split linear WENO5 numerical flux combining `f⁺` and `f⁻` reconstructions. -/
def weno5LinearSplitFlux (α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  weno5LinearFluxPos (fun s ↦ fluxSplitPos α f (u s)) +
    weno5LinearFluxNeg (fun s ↦ fluxSplitNeg α f (u s))

theorem weno5LinearFluxPos_def (w : Fin 6 → ℝ) :
    weno5LinearFluxPos w = (1 / 60) * (2 * w 0 - 13 * w 1 + 47 * w 2 + 27 * w 3 - 3 * w 4) := rfl
theorem weno5LinearFluxNeg_def (w : Fin 6 → ℝ) :
    weno5LinearFluxNeg w = (1 / 60) * (-3 * w 1 + 27 * w 2 + 47 * w 3 - 13 * w 4 + 2 * w 5) := rfl
theorem weno5LinearSplitFlux_def (α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) :
    weno5LinearSplitFlux α f u = weno5LinearFluxPos (fun s ↦ fluxSplitPos α f (u s)) +
      weno5LinearFluxNeg (fun s ↦ fluxSplitNeg α f (u s)) := rfl

/-- Mirror symmetry between `weno5LinearFluxNeg` and `weno5LinearFluxPos` under `Fin.rev`. -/
theorem weno5LinearFluxNeg_eq_pos_rev (w : Fin 6 → ℝ) :
    weno5LinearFluxNeg w = weno5LinearFluxPos (fun s ↦ w s.rev) := by
  rw [weno5LinearFluxNeg_def, weno5LinearFluxPos_def]
  rw [show (0 : Fin 6).rev = 5 by decide, show (1 : Fin 6).rev = 4 by decide,
    show (2 : Fin 6).rev = 3 by decide, show (3 : Fin 6).rev = 2 by decide,
    show (4 : Fin 6).rev = 1 by decide]; ring

/-- Ideal Jiang–Shu substencil convex combination with optimal weights $(1/10, 3/5, 3/10)$. -/
theorem weno5LinearFluxPos_eq_substencil_comb (w : Fin 6 → ℝ) :
    weno5LinearFluxPos w =
      (1 / 10) * ((1 / 3) * w 0 - (7 / 6) * w 1 + (11 / 6) * w 2) +
        (3 / 5) * (-(1 / 6) * w 1 + (5 / 6) * w 2 + (1 / 3) * w 3) +
        (3 / 10) * ((1 / 3) * w 2 + (5 / 6) * w 3 - (1 / 6) * w 4) := by
  rw [weno5LinearFluxPos_def]; ring

/-- Additivity of `weno5LinearFluxPos`. -/
theorem weno5LinearFluxPos_add (w₁ w₂ : Fin 6 → ℝ) :
    weno5LinearFluxPos (w₁ + w₂) = weno5LinearFluxPos w₁ + weno5LinearFluxPos w₂ := by
  simp only [weno5LinearFluxPos_def, Pi.add_apply]; ring

/-- Additivity of `weno5LinearFluxNeg`. -/
theorem weno5LinearFluxNeg_add (w₁ w₂ : Fin 6 → ℝ) :
    weno5LinearFluxNeg (w₁ + w₂) = weno5LinearFluxNeg w₁ + weno5LinearFluxNeg w₂ := by
  simp only [weno5LinearFluxNeg_def, Pi.add_apply]; ring

/-- Constant consistency of `weno5LinearFluxPos`. -/
@[simp] theorem weno5LinearFluxPos_const (c : ℝ) : weno5LinearFluxPos (fun _ ↦ c) = c := by
  rw [weno5LinearFluxPos_def]; ring

/-- Constant consistency of `weno5LinearFluxNeg`. -/
@[simp] theorem weno5LinearFluxNeg_const (c : ℝ) : weno5LinearFluxNeg (fun _ ↦ c) = c := by
  rw [weno5LinearFluxNeg_def]; ring

/-- Constant flux consistency of `weno5LinearSplitFlux`: $\hat{f}(c, \dots, c) = f(c)$. -/
@[simp] theorem weno5LinearSplitFlux_const (α : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    weno5LinearSplitFlux α f (fun _ ↦ c) = f c := by
  rw [weno5LinearSplitFlux_def, weno5LinearFluxPos_const, weno5LinearFluxNeg_const,
    fluxSplitPos_add_fluxSplitNeg]

private lemma polynomial_eval_and_deriv_of_degreeLE_five {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) (y : ℝ) :
    p.eval y = p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 +
        p.coeff 4 * y ^ 4 + p.coeff 5 * y ^ 5 ∧
      deriv (fun x ↦ p.eval x) y = p.coeff 1 + 2 * p.coeff 2 * y + 3 * p.coeff 3 * y ^ 2 +
        4 * p.coeff 4 * y ^ 3 + 5 * p.coeff 5 * y ^ 4 := by
  have hdeg : p.natDegree < 6 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
  have heval : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 +
      p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 + p.coeff 5 * x ^ 5 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' hdeg x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  refine ⟨heval y, ?_⟩; rw [funext heval]
  have hd : HasDerivAt
      (fun x : ℝ ↦ p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 +
        p.coeff 4 * x ^ 4 + p.coeff 5 * x ^ 5)
      (0 + p.coeff 1 * 1 + p.coeff 2 * ((2 : ℕ) * y ^ (2 - 1)) +
        p.coeff 3 * ((3 : ℕ) * y ^ (3 - 1)) + p.coeff 4 * ((4 : ℕ) * y ^ (4 - 1)) +
        p.coeff 5 * ((5 : ℕ) * y ^ (5 - 1))) y :=
    ((((((hasDerivAt_const y (p.coeff 0)).add
      ((hasDerivAt_id y).const_mul (p.coeff 1))).add
      ((hasDerivAt_pow 2 y).const_mul (p.coeff 2))).add
      ((hasDerivAt_pow 3 y).const_mul (p.coeff 3))).add
      ((hasDerivAt_pow 4 y).const_mul (p.coeff 4))).add
      ((hasDerivAt_pow 5 y).const_mul (p.coeff 5)))
  rw [hd.deriv]; push_cast; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearFluxPos`: for every
$p \in \mathbb{R}[X]$ of degree $\le 5$ and $0 < h$, the Shu–Osher WENO5 operator reproduces
$-p'(x_0 + j h)$ exactly. -/
theorem shuOsherSpatialOp_weno5LinearFluxPos_polynomial {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ p.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ p.eval x) (x₀ + (j : ℝ) * h) := by
  have hd := (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (j : ℝ) * h)).2
  have he := fun m : ℤ ↦ (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (m : ℝ) * h)).1
  rw [hd, shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul, he]
  push_cast; field_simp [hh.ne']; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearFluxNeg`: for every
$p \in \mathbb{R}[X]$ of degree $\le 5$ and $0 < h$, the Shu–Osher WENO5 operator reproduces
$-p'(x_0 + j h)$ exactly. -/
theorem shuOsherSpatialOp_weno5LinearFluxNeg_polynomial {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ p.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ p.eval x) (x₀ + (j : ℝ) * h) := by
  have hd := (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (j : ℝ) * h)).2
  have he := fun m : ℤ ↦ (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (m : ℝ) * h)).1
  rw [hd, shuOsherSpatialOp_def, weno5LinearFluxNeg_def, weno5LinearFluxNeg_def]
  simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, smul_eq_mul, he]
  push_cast; field_simp [hh.ne']; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearSplitFlux`: whenever both
$u(x) = q(x)$ and $f(u(x)) = p(x)$ have degree $\le 5$, the split Shu–Osher WENO5 operator
reproduces $-\partial_x f(u(x))$ exactly for every $\alpha \in \mathbb{R}$. -/
theorem shuOsherSpatialOp_weno5LinearSplitFlux_polynomial {p q : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) (hq : q ∈ Polynomial.degreeLE ℝ 5)
    (α : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f (q.eval x) = p.eval x)
    {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h (weno5LinearSplitFlux α f) (fun m ↦ q.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ f (q.eval x)) (x₀ + (j : ℝ) * h) := by
  let pPos : Polynomial ℝ := Polynomial.C (1 / 2) * (p + Polynomial.C α * q)
  let pNeg : Polynomial ℝ := Polynomial.C (1 / 2) * (p - Polynomial.C α * q)
  have hC_mem : ∀ c : ℝ, ∀ r : Polynomial ℝ, r ∈ Polynomial.degreeLE ℝ 5 →
      Polynomial.C c * r ∈ Polynomial.degreeLE ℝ 5 := fun c r hr ↦ by
    rw [Polynomial.mem_degreeLE] at hr ⊢
    exact (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le hr).trans_eq (zero_add _))
  have hpPos_mem : pPos ∈ Polynomial.degreeLE ℝ 5 :=
    hC_mem (1 / 2) _ (Submodule.add_mem _ hp (hC_mem α q hq))
  have hpNeg_mem : pNeg ∈ Polynomial.degreeLE ℝ 5 :=
    hC_mem (1 / 2) _ (Submodule.sub_mem _ hp (hC_mem α q hq))
  have heval_pos : ∀ x, fluxSplitPos α f (q.eval x) = pPos.eval x := fun x ↦ by
    simp [pPos, fluxSplitPos_def, hf x]
  have heval_neg : ∀ x, fluxSplitNeg α f (q.eval x) = pNeg.eval x := fun x ↦ by
    simp [pNeg, fluxSplitNeg_def, hf x]
  have hsplit_op :
      shuOsherSpatialOp 3 h (weno5LinearSplitFlux α f) (fun m ↦ q.eval (x₀ + (m : ℝ) * h)) j =
        shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ pPos.eval (x₀ + (m : ℝ) * h)) j +
          shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ pNeg.eval (x₀ + (m : ℝ) * h)) j := by
    simp only [shuOsherSpatialOp_def, weno5LinearSplitFlux_def, heval_pos, heval_neg, smul_eq_mul]
    ring
  rw [hsplit_op, shuOsherSpatialOp_weno5LinearFluxPos_polynomial hpPos_mem hh x₀ j,
    shuOsherSpatialOp_weno5LinearFluxNeg_polynomial hpNeg_mem hh x₀ j, funext hf]
  have hp_sum : (fun x ↦ p.eval x) = fun x ↦ pPos.eval x + pNeg.eval x :=
    funext fun x ↦ by simp only [pPos, pNeg, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C]; ring
  have hdPos := pPos.hasDerivAt (x₀ + (j : ℝ) * h)
  have hdNeg := pNeg.hasDerivAt (x₀ + (j : ℝ) * h)
  have hdSum : HasDerivAt (fun x ↦ pPos.eval x + pNeg.eval x)
      (deriv (fun x ↦ pPos.eval x) (x₀ + (j : ℝ) * h) +
        deriv (fun x ↦ pNeg.eval x) (x₀ + (j : ℝ) * h)) (x₀ + (j : ℝ) * h) := by
    rw [hdPos.deriv, hdNeg.deriv]; exact hdPos.add hdNeg
  rw [hp_sum, hdSum.deriv]; ring

/-- Order-5 sharpness witness: on $g(x) = x^6$ at $x_0 = 0$, the Shu–Osher WENO5 operator equals
$12 h^5 \ne 0$ for every $h > 0$. -/
theorem shuOsherSpatialOp_weno5LinearFluxPos_monomial_six {h : ℝ} (hh : 0 < h) :
    shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ ((m : ℝ) * h) ^ 6) 0 = 12 * h ^ 5 := by
  rw [shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul]
  push_cast; field_simp [hh.ne']; ring

private def taylorPoly5 (g : ℝ → ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 6,
    Polynomial.C (iteratedDeriv k g x₀ / (k ! : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ k

private lemma taylorPoly5_mem_degreeLE (g : ℝ → ℝ) (x₀ : ℝ) :
    taylorPoly5 g x₀ ∈ Polynomial.degreeLE ℝ 5 := by
  rw [taylorPoly5]; refine Submodule.sum_mem (Polynomial.degreeLE ℝ 5) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [Polynomial.mem_degreeLE]
  have hX : (Polynomial.X - Polynomial.C x₀ : Polynomial ℝ).degree ≤ 1 :=
    (Polynomial.degree_sub_le _ _).trans
      (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by norm_num)))
  calc (Polynomial.C (iteratedDeriv k g x₀ / (k ! : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ k).degree
      ≤ 0 + k • (1 : WithBot ℕ) := (Polynomial.degree_mul_le _ _).trans (add_le_add
          Polynomial.degree_C_le ((Polynomial.degree_pow_le _ k).trans (nsmul_le_nsmul_right hX k)))
    _ = (k : WithBot ℕ) := by simp
    _ ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hk

private lemma taylorPoly5_eval (g : ℝ → ℝ) (x₀ x : ℝ) :
    (taylorPoly5 g x₀).eval x =
      ∑ k ∈ Finset.range 6, (iteratedDeriv k g x₀ / (k ! : ℝ)) * (x - x₀) ^ k := by
  simp only [taylorPoly5, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero]

private lemma deriv_taylorPoly5_eval_self (g : ℝ → ℝ) (x₀ : ℝ) :
    deriv (fun x ↦ (taylorPoly5 g x₀).eval x) x₀ = deriv g x₀ := by
  have heq : (fun x ↦ (taylorPoly5 g x₀).eval x) =
      fun x ↦ iteratedDeriv 0 g x₀ + iteratedDeriv 1 g x₀ * (x - x₀) +
        (iteratedDeriv 2 g x₀ / 2) * (x - x₀) ^ 2 + (iteratedDeriv 3 g x₀ / 6) * (x - x₀) ^ 3 +
        (iteratedDeriv 4 g x₀ / 24) * (x - x₀) ^ 4 +
        (iteratedDeriv 5 g x₀ / 120) * (x - x₀) ^ 5 := by
    ext x; rw [taylorPoly5_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [heq]; have hd_sub : HasDerivAt (fun x : ℝ ↦ x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 2) ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) x₀ :=
    hd_sub.pow 2
  have h3 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 3) ((3 : ℕ) * (x₀ - x₀) ^ (3 - 1) * 1) x₀ :=
    hd_sub.pow 3
  have h4 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 4) ((4 : ℕ) * (x₀ - x₀) ^ (4 - 1) * 1) x₀ :=
    hd_sub.pow 4
  have h5 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 5) ((5 : ℕ) * (x₀ - x₀) ^ (5 - 1) * 1) x₀ :=
    hd_sub.pow 5
  have hd : HasDerivAt
      (fun x ↦ iteratedDeriv 0 g x₀ + iteratedDeriv 1 g x₀ * (x - x₀) +
        (iteratedDeriv 2 g x₀ / 2) * (x - x₀) ^ 2 + (iteratedDeriv 3 g x₀ / 6) * (x - x₀) ^ 3 +
        (iteratedDeriv 4 g x₀ / 24) * (x - x₀) ^ 4 +
        (iteratedDeriv 5 g x₀ / 120) * (x - x₀) ^ 5)
      (0 + iteratedDeriv 1 g x₀ * 1 +
        (iteratedDeriv 2 g x₀ / 2) * ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) +
        (iteratedDeriv 3 g x₀ / 6) * ((3 : ℕ) * (x₀ - x₀) ^ (3 - 1) * 1) +
        (iteratedDeriv 4 g x₀ / 24) * ((4 : ℕ) * (x₀ - x₀) ^ (4 - 1) * 1) +
        (iteratedDeriv 5 g x₀ / 120) * ((5 : ℕ) * (x₀ - x₀) ^ (5 - 1) * 1)) x₀ :=
    ((((((hasDerivAt_const x₀ (iteratedDeriv 0 g x₀)).add
      (hd_sub.const_mul (iteratedDeriv 1 g x₀))).add
      (h2.const_mul (iteratedDeriv 2 g x₀ / 2))).add
      (h3.const_mul (iteratedDeriv 3 g x₀ / 6))).add
      (h4.const_mul (iteratedDeriv 4 g x₀ / 24))).add
      (h5.const_mul (iteratedDeriv 5 g x₀ / 120)))
  rw [hd.deriv, sub_self]; simp [iteratedDeriv_one]

private lemma abs_sub_taylorPoly5_le {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) {x₀ x M : ℝ}
    (hM : ∀ y ∈ Set.uIcc x₀ x, |iteratedDeriv 6 g y| ≤ M) :
    |g x - (taylorPoly5 g x₀).eval x| ≤ M * (x - x₀) ^ 6 / 720 := by
  by_cases hx : x₀ = x
  · subst hx; rw [taylorPoly5_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_self, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    have hzero : ∀ k : ℕ, (0 : ℝ) ^ (k + 1) = 0 := fun k ↦ zero_pow (Nat.succ_ne_zero k)
    simp only [hzero, mul_zero, add_zero, sub_self, abs_zero, zero_div, le_refl]
  · have htw : taylorWithinEval g 5 (Set.uIcc x₀ x) x₀ x = (taylorPoly5 g x₀).eval x := by
      rw [taylor_within_apply, taylorPoly5_eval]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hg.contDiffAt.of_le (by exact_mod_cast hk.le)) Set.left_mem_uIcc, smul_eq_mul]; ring
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hx hg.contDiffOn
    rw [htw] at hlag; rw [hlag, show (5 + 1)! = 720 by decide, Nat.cast_ofNat, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - x₀) ^ 6),
      abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (Set.uIoo_subset_uIcc_self hξ)) (by positivity))
      (by norm_num)

/-- Quantitative fifth-order truncation error bound for `weno5LinearFluxPos` on `C^6` functions:
if $|g^{(6)}| \le M$ on $[x_0 - 3h, x_0 + 3h]$ ($h > 0$), then
$|L_{\mathrm{WENO5}^+}(g)(x_0) - (-g'(x_0))| \le \frac{1}{16} M h^5$. -/
theorem abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 6 g) {x₀ h M : ℝ} (hh : 0 < h)
    (hM : ∀ y ∈ Set.Icc (x₀ - 3 * h) (x₀ + 3 * h), |iteratedDeriv 6 g y| ≤ M) :
    |shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
        (-deriv g x₀)| ≤ (1 / 16) * M * h ^ 5 := by
  let p := taylorPoly5 g x₀; let R : ℝ → ℝ := fun y ↦ g y - p.eval y
  have hg_decomp : (fun m : ℤ ↦ g (x₀ + (m : ℝ) * h)) =
      (fun m : ℤ ↦ p.eval (x₀ + (m : ℝ) * h)) + (fun m : ℤ ↦ R (x₀ + (m : ℝ) * h)) := by
    ext m; simp [R]
  rw [hg_decomp, shuOsherSpatialOp_add 3 h weno5LinearFluxPos_add _ _ 0,
    shuOsherSpatialOp_weno5LinearFluxPos_polynomial (taylorPoly5_mem_degreeLE g x₀) hh x₀ 0,
    Int.cast_zero, zero_mul, add_zero, deriv_taylorPoly5_eval_self g x₀, add_sub_cancel_left]
  have hR_bound : ∀ δ : ℝ, |δ| ≤ 3 * h → |R (x₀ + δ)| ≤ M * δ ^ 6 / 720 := fun δ hδ ↦ by
    have hsub : Set.uIcc x₀ (x₀ + δ) ⊆ Set.Icc (x₀ - 3 * h) (x₀ + 3 * h) := fun y hy ↦ by
      rw [Set.mem_uIcc] at hy; rw [Set.mem_Icc]; have hd := abs_le.mp hδ
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> constructor <;> linarith
    simpa [R] using abs_sub_taylorPoly5_le hg fun y hy ↦ hM y (hsub hy)
  have hR0 : R x₀ = 0 := by simp [R, p, taylorPoly5_eval, Finset.sum_range_succ, iteratedDeriv_zero]
  have hR_m3 : |R (x₀ - 3 * h)| ≤ (729 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-3 * h) (by rw [abs_mul, abs_neg, abs_of_pos hh]; norm_num)
    rw [show x₀ + -3 * h = x₀ - 3 * h by ring] at hb; linarith [hb]
  have hR_m2 : |R (x₀ - 2 * h)| ≤ (64 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-2 * h) (by rw [abs_mul, abs_neg, abs_of_pos hh]; norm_num; linarith)
    rw [show x₀ + -2 * h = x₀ - 2 * h by ring] at hb; linarith [hb]
  have hR_m1 : |R (x₀ - h)| ≤ (1 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-h) (by rw [abs_neg, abs_of_pos hh]; linarith)
    rw [show x₀ + -h = x₀ - h by ring] at hb; linarith [hb]
  have hR_p1 : |R (x₀ + h)| ≤ (1 / 720) * M * h ^ 6 := by
    linarith [hR_bound h (by rw [abs_of_pos hh]; linarith)]
  have hR_p2 : |R (x₀ + 2 * h)| ≤ (64 / 720) * M * h ^ 6 := by
    linarith [hR_bound (2 * h) (by rw [abs_mul, abs_of_pos hh]; norm_num; linarith)]
  have hop_eq : shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ R (x₀ + (m : ℝ) * h)) 0 =
      (2 * R (x₀ - 3 * h) - 15 * R (x₀ - 2 * h) + 60 * R (x₀ - h) -
        30 * R (x₀ + h) + 3 * R (x₀ + 2 * h)) / (60 * h) := by
    rw [shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
      show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul]; push_cast
    rw [show x₀ + (-3 : ℝ) * h = x₀ - 3 * h by ring,
      show x₀ + (-2 : ℝ) * h = x₀ - 2 * h by ring,
      show x₀ + (-1 : ℝ) * h = x₀ - h by ring,
      show x₀ + (0 : ℝ) * h = x₀ by ring,
      show x₀ + (1 : ℝ) * h = x₀ + h by ring, hR0]
    field_simp [hh.ne']; ring
  rw [hop_eq, abs_div, abs_of_pos (by positivity : 0 < 60 * h),
    div_le_iff₀ (by positivity : 0 < 60 * h)]
  have htri : |2 * R (x₀ - 3 * h) - 15 * R (x₀ - 2 * h) + 60 * R (x₀ - h) -
        30 * R (x₀ + h) + 3 * R (x₀ + 2 * h)| ≤
      2 * |R (x₀ - 3 * h)| + 15 * |R (x₀ - 2 * h)| + 60 * |R (x₀ - h)| +
        30 * |R (x₀ + h)| + 3 * |R (x₀ + 2 * h)| := by
    set a := R (x₀ - 3 * h); set b := R (x₀ - 2 * h); set c := R (x₀ - h)
    set d := R (x₀ + h); set e := R (x₀ + 2 * h)
    calc |2 * a - 15 * b + 60 * c - 30 * d + 3 * e|
        = |(2 * a) + (-15 * b) + (60 * c) + (-30 * d) + (3 * e)| := by ring_nf
      _ ≤ |2 * a + (-15 * b) + 60 * c + (-30 * d)| + |3 * e| := abs_add_le _ _
      _ ≤ |2 * a + (-15 * b) + 60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ ≤ |2 * a + (-15 * b)| + |60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ ≤ |2 * a| + |-15 * b| + |60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ = 2 * |a| + 15 * |b| + 60 * |c| + 30 * |d| + 3 * |e| := by
          simp only [abs_mul, abs_neg]; norm_num
  linarith

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for `weno5LinearFluxPos`
on any $g \in C^6(\mathbb{R})$ over $[a, b]$ for $h \in (0, 1)$. -/
theorem exists_weno5LinearFluxPos_truncation_bound_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g)
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          (-deriv g x₀)| ≤ C * h ^ 5 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (a - 3) (b + 3)) (hg.continuous_iteratedDeriv 6 le_rfl).continuousOn
  refine ⟨(1 / 16) * max B 0, by positivity, fun x₀ hx₀ h hh ↦ ?_⟩
  exact abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le hg hh.1
    fun y hy ↦ (Real.norm_eq_abs _ ▸ hB y ⟨by linarith [hx₀.1, hy.1, hh.2],
      by linarith [hx₀.2, hy.2, hh.2]⟩).trans (le_max_left B 0)

end ShuOsherAndWeno5

/-! ### 3. Two-Dimensional Cartesian Meshing, Closest Boundary Projection, and Normal Stencils -/

section CartesianMeshing

/-- Two-dimensional Cartesian mesh node $(\bar{x} + i h_x, \bar{y} + j h_y) \in \mathbb{R}^2$. -/
def cartesianNode (xBar yBar hx hy : ℝ) (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[xBar + (i : ℝ) * hx, yBar + (j : ℝ) * hy]

theorem cartesianNode_def (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j = !₂[xBar + (i : ℝ) * hx, yBar + (j : ℝ) * hy] := rfl

@[simp, grind =] theorem cartesianNode_zero (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j 0 = xBar + (i : ℝ) * hx := rfl

@[simp, grind =] theorem cartesianNode_one (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j 1 = yBar + (j : ℝ) * hy := rfl

/-- Injectivity of `cartesianNode` when $h_x \ne 0$ and $h_y \ne 0$. -/
theorem cartesianNode_injective {xBar yBar hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ ↦ cartesianNode xBar yBar hx hy p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp only [cartesianNode_zero, cartesianNode_one, add_right_inj] at h0 h1
  exact Prod.ext (Int.cast_injective (mul_right_cancel₀ hhx h0))
    (Int.cast_injective (mul_right_cancel₀ hhy h1))

/-- Full 2D Cartesian lattice $(\bar{x} + h_x \mathbb{Z}) \times (\bar{y} + h_y \mathbb{Z})$. -/
def cartesianLattice (xBar yBar hx hy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun p : ℤ × ℤ ↦ cartesianNode xBar yBar hx hy p.1 p.2)

/-- Discrete computational domain $\mathcal{D} = ((\bar{x} + h_x \mathbb{Z}) \times
(\bar{y} + h_y \mathbb{Z})) \cap \Omega$. -/
def computationalDomain (xBar yBar hx hy : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  cartesianLattice xBar yBar hx hy ∩ Ω

theorem cartesianLattice_def (xBar yBar hx hy : ℝ) :
    cartesianLattice xBar yBar hx hy =
      Set.range (fun p : ℤ × ℤ ↦ cartesianNode xBar yBar hx hy p.1 p.2) := rfl
theorem computationalDomain_def (xBar yBar hx hy : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    computationalDomain xBar yBar hx hy Ω = cartesianLattice xBar yBar hx hy ∩ Ω := rfl

@[simp, grind =] theorem mem_cartesianLattice_iff {xBar yBar hx hy : ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ cartesianLattice xBar yBar hx hy ↔ ∃ i j : ℤ, P = cartesianNode xBar yBar hx hy i j := by
  simp [cartesianLattice_def, Prod.exists, eq_comm]

@[simp, grind =] theorem mem_computationalDomain_iff {xBar yBar hx hy : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ computationalDomain xBar yBar hx hy Ω ↔
      P ∈ cartesianLattice xBar yBar hx hy ∧ P ∈ Ω := Iff.rfl

/-- Ghost-cell predicate for a $(2k - 1)$-th order WENO scheme on a 2D Cartesian grid: $P \notin
\Omega$ is a lattice node within $1 \le |s| \le k$ horizontal or vertical steps of $\mathcal{D}$. -/
def IsGhostCell (xBar yBar hx hy : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P ∉ Ω ∧ ∃ i j : ℤ, P = cartesianNode xBar yBar hx hy i j ∧ ∃ s : ℤ, 1 ≤ |s| ∧ |s| ≤ (k : ℤ) ∧
    (cartesianNode xBar yBar hx hy (i + s) j ∈ Ω ∨ cartesianNode xBar yBar hx hy i (j + s) ∈ Ω)

theorem isGhostCell_def (xBar yBar hx hy : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (P : EuclideanSpace ℝ (Fin 2)) :
    IsGhostCell xBar yBar hx hy Ω k P =
      (P ∉ Ω ∧ ∃ i j : ℤ, P = cartesianNode xBar yBar hx hy i j ∧ ∃ s : ℤ, 1 ≤ |s| ∧
        |s| ≤ (k : ℤ) ∧ (cartesianNode xBar yBar hx hy (i + s) j ∈ Ω ∨
          cartesianNode xBar yBar hx hy i (j + s) ∈ Ω)) := rfl

@[simp, grind =] theorem isGhostCell_iff {xBar yBar hx hy : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} {P : EuclideanSpace ℝ (Fin 2)} :
    IsGhostCell xBar yBar hx hy Ω k P ↔
      P ∉ Ω ∧ ∃ i j : ℤ, P = cartesianNode xBar yBar hx hy i j ∧ ∃ s : ℤ, 1 ≤ |s| ∧
        |s| ≤ (k : ℤ) ∧ (cartesianNode xBar yBar hx hy (i + s) j ∈ Ω ∨
          cartesianNode xBar yBar hx hy i (j + s) ∈ Ω) := Iff.rfl

/-- Every ghost cell belongs to `cartesianLattice` and is disjoint from `computationalDomain`. -/
theorem IsGhostCell.mem_lattice_and_not_mem_computationalDomain {xBar yBar hx hy : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ} {P : EuclideanSpace ℝ (Fin 2)}
    (hP : IsGhostCell xBar yBar hx hy Ω k P) :
    P ∈ cartesianLattice xBar yBar hx hy ∧ P ∉ computationalDomain xBar yBar hx hy Ω := by
  rcases hP with ⟨hnot, i, j, rfl, _⟩; exact ⟨⟨(i, j), rfl⟩, fun h ↦ hnot h.2⟩

/-- Stencil-width monotonicity of `IsGhostCell`. -/
theorem IsGhostCell.mono {xBar yBar hx hy : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : IsGhostCell xBar yBar hx hy Ω k₁ P) : IsGhostCell xBar yBar hx hy Ω k₂ P := by
  rcases hP with ⟨hnot, i, j, hEq, s, hs1, hsk, hor⟩
  exact ⟨hnot, i, j, hEq, s, hs1, hsk.trans (Nat.cast_le.mpr hk), hor⟩

/-- Closest boundary point predicate: $P_0 \in \partial\Omega$ minimizes Euclidean distance to $P$
over $\partial\Omega = \mathrm{frontier}(\Omega)$. -/
def IsClosestBoundaryPoint (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (P P₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P₀ ∈ frontier Ω ∧ ∀ B ∈ frontier Ω, dist P P₀ ≤ dist P B

/-- Interior normal vector $\overrightarrow{n}(P) = \overrightarrow{P P_0} = P_0 - P$. -/
def interiorNormalVec (P P₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := P₀ - P

theorem isClosestBoundaryPoint_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    IsClosestBoundaryPoint Ω P P₀ = (P₀ ∈ frontier Ω ∧ ∀ B ∈ frontier Ω, dist P P₀ ≤ dist P B) :=
  rfl
theorem interiorNormalVec_def (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    interiorNormalVec P P₀ = P₀ - P := rfl

@[simp, grind =] theorem isClosestBoundaryPoint_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ : EuclideanSpace ℝ (Fin 2)} :
    IsClosestBoundaryPoint Ω P P₀ ↔ P₀ ∈ frontier Ω ∧ ∀ B ∈ frontier Ω, dist P P₀ ≤ dist P B :=
  Iff.rfl

@[simp, grind =] theorem interiorNormalVec_apply (P P₀ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    interiorNormalVec P P₀ α = P₀ α - P α := rfl

/-- In $\mathbb{R}^2$, any domain $\Omega$ with nonempty $\Omega$ and nonempty $\Omega^c$ has
nonempty boundary $\partial\Omega$. -/
theorem frontier_nonempty_of_nonempty_of_compl_nonempty {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω.Nonempty) (hΩc : Ωᶜ.Nonempty) : (frontier Ω).Nonempty :=
  nonempty_frontier_iff.mpr ⟨hΩ, fun h ↦ by simp [h] at hΩc⟩

/-- Metric projection existence on $\mathbb{R}^2$: whenever $\partial\Omega$ is nonempty, every
$P \in \mathbb{R}^2$ admits a closest boundary point $P_0 \in \partial\Omega$. -/
theorem exists_isClosestBoundaryPoint {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hfr : (frontier Ω).Nonempty) (P : EuclideanSpace ℝ (Fin 2)) :
    ∃ P₀, IsClosestBoundaryPoint Ω P P₀ ∧ dist P P₀ = Metric.infDist P (frontier Ω) := by
  obtain ⟨P₀, hP₀_mem, hP₀_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr P
  exact ⟨P₀, ⟨hP₀_mem, fun B hB ↦ hP₀_dist ▸ Metric.infDist_le_dist_of_mem hB⟩, hP₀_dist.symm⟩

/-- Non-degeneracy of the closest boundary point when $P \notin \overline{\Omega}$. -/
theorem IsClosestBoundaryPoint.ne_of_not_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hP₀ : IsClosestBoundaryPoint Ω P P₀)
    (hP : P ∉ closure Ω) : P₀ ≠ P := by rintro rfl; exact hP (frontier_subset_closure hP₀.1)

/-- For any exterior ghost cell $P \notin \overline{\Omega}$ and closest boundary point $P_0$,
`interiorNormalVec P P₀ ≠ 0`. -/
theorem interiorNormalVec_ne_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hP₀ : IsClosestBoundaryPoint Ω P P₀)
    (hP : P ∉ closure Ω) : interiorNormalVec P P₀ ≠ 0 :=
  sub_ne_zero.mpr (hP₀.ne_of_not_mem_closure hP)

/-- Strict positivity of $\|\overrightarrow{P P_0}\|$ for $P \notin \overline{\Omega}$. -/
theorem norm_interiorNormalVec_pos {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hP₀ : IsClosestBoundaryPoint Ω P P₀)
    (hP : P ∉ closure Ω) : 0 < ‖interiorNormalVec P P₀‖ :=
  norm_pos_iff.mpr (interiorNormalVec_ne_zero hP₀ hP)

/-- Unit interior normal vector $(P_0 - P) / \|P_0 - P\|$ pointing from $P$ into $\Omega$. -/
def unitInteriorNormal (P P₀ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖P₀ - P‖⁻¹ • (P₀ - P)

/-- Equally spaced normal-line node $P_i = P_0 + (i \Delta s) \hat{n}_{\mathrm{int}}$
($i \ge 0$). -/
def dirichletNormalNode (P P₀ : EuclideanSpace ℝ (Fin 2)) (Δs : ℝ) (i : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  P₀ + ((i : ℝ) * Δs) • unitInteriorNormal P P₀

theorem unitInteriorNormal_def (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    unitInteriorNormal P P₀ = ‖P₀ - P‖⁻¹ • (P₀ - P) := rfl
theorem dirichletNormalNode_def (P P₀ : EuclideanSpace ℝ (Fin 2)) (Δs : ℝ) (i : ℕ) :
    dirichletNormalNode P P₀ Δs i = P₀ + ((i : ℝ) * Δs) • unitInteriorNormal P P₀ := rfl

/-- Unit norm of `unitInteriorNormal P P₀` whenever $P \ne P_0$. -/
theorem norm_unitInteriorNormal {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) :
    ‖unitInteriorNormal P P₀‖ = 1 := by
  have hsub : ‖P₀ - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [unitInteriorNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hsub]

@[simp, grind =] theorem dirichletNormalNode_zero (P P₀ : EuclideanSpace ℝ (Fin 2)) (Δs : ℝ) :
    dirichletNormalNode P P₀ Δs 0 = P₀ := by simp [dirichletNormalNode_def]

/-- Collinearity of $P$ on the normal line through $P_0$ at signed coordinate $-\|P - P_0\| < 0$. -/
theorem ghostPoint_on_normalLine {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) :
    P = P₀ + (-‖P - P₀‖) • unitInteriorNormal P P₀ ∧ -‖P - P₀‖ < 0 := by
  have hnorm_pos : 0 < ‖P - P₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨?_, neg_lt_zero.mpr hnorm_pos⟩
  rw [unitInteriorNormal_def, norm_sub_rev P₀ P, smul_smul, neg_mul,
    mul_inv_cancel₀ hnorm_pos.ne', neg_one_smul]; abel

/-- Equal spacing of the Dirichlet normal-line stencil: $\mathrm{dist}(P_i, P_j) = (j - i)\Delta s$
for $P \ne P_0$, $\Delta s \ge 0$, and $i \le j$. -/
theorem dist_dirichletNormalNode {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) {i j : ℕ} (hij : i ≤ j) :
    dist (dirichletNormalNode P P₀ Δs i) (dirichletNormalNode P P₀ Δs j) =
      ((j - i : ℕ) : ℝ) * Δs := by
  rw [dist_comm, dist_eq_norm, dirichletNormalNode_def, dirichletNormalNode_def,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_unitInteriorNormal hne, mul_one,
    Real.norm_eq_abs, ← sub_mul, ← Nat.cast_sub hij, abs_of_nonneg (by positivity)]

/-- Distance from $P$ to $P_i$ equals $\|P - P_0\| + i \Delta s$ for $P \ne P_0$, $\Delta s \ge 0$.
-/
theorem dist_ghostPoint_dirichletNormalNode {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    {Δs : ℝ} (hΔs : 0 ≤ Δs) (i : ℕ) :
    dist P (dirichletNormalNode P P₀ Δs i) = ‖P - P₀‖ + (i : ℝ) * Δs := by
  nth_rw 1 [(ghostPoint_on_normalLine hne).1]
  rw [dist_comm, dist_eq_norm, dirichletNormalNode_def, add_sub_add_left_eq_sub, ← sub_smul,
    sub_neg_eq_add, norm_smul, norm_unitInteriorNormal hne, mul_one, Real.norm_eq_abs, add_comm]
  exact abs_of_nonneg (add_nonneg (norm_nonneg _) (by positivity))

/-- Augmented $(R + 1)$-point Dirichlet stencil values $(u_{\mathrm{BC}}, u(P_1), \dots, u(P_R))$.
-/
def dirichletStencilValues {R : ℕ} (uBC : ℝ) (uP : Fin R → ℝ) : Fin (R + 1) → ℝ := Fin.cons uBC uP

/-- Three-step normal-line boundary selection operator: extrapolates `(uBC, uP)` when
`bc = some uBC` and extrapolates `uN` directly when `bc = none`. -/
def selectBoundaryExtrapolation (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (bc : Option ℝ) (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) : ℝ :=
  match bc with
  | some uBC => extrapDirichlet (dirichletStencilValues uBC uP)
  | none => extrapOutflow uN

theorem dirichletStencilValues_def {R : ℕ} (uBC : ℝ) (uP : Fin R → ℝ) :
    dirichletStencilValues uBC uP = Fin.cons uBC uP := rfl
theorem selectBoundaryExtrapolation_def (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (bc : Option ℝ) (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow bc uN uP =
      match bc with
      | some uBC => extrapDirichlet (dirichletStencilValues uBC uP)
      | none => extrapOutflow uN := rfl

@[simp, grind =] theorem selectBoundaryExtrapolation_some (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (uBC : ℝ) (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow (some uBC) uN uP =
      extrapDirichlet (dirichletStencilValues uBC uP) := rfl

@[simp, grind =] theorem selectBoundaryExtrapolation_none (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow none uN uP = extrapOutflow uN := rfl

/-- Constant-state consistency of `selectBoundaryExtrapolation` in both boundary regimes. -/
theorem selectBoundaryExtrapolation_const (R : ℕ)
    {extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ} {c : ℝ}
    (hD : extrapDirichlet (fun _ ↦ c) = c) (hO : extrapOutflow (fun _ ↦ c) = c) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow (some c)
        (fun _ ↦ c) (fun _ ↦ c) = c ∧
      selectBoundaryExtrapolation R extrapDirichlet extrapOutflow none
        (fun _ ↦ c) (fun _ ↦ c) = c := by
  refine ⟨?_, hO⟩
  have hcons : dirichletStencilValues c (fun _ : Fin R ↦ c) = fun _ ↦ c := by
    ext i; exact Fin.cases (by simp [dirichletStencilValues_def])
      (fun _ ↦ by simp [dirichletStencilValues_def]) i
  rw [selectBoundaryExtrapolation_some, hcons, hD]

/-- Joint curved-obstacle non-vacuity witness on $\mathbb{R}^2$: for the exterior fluid domain
$\Omega = \{x \in \mathbb{R}^2 : \|x\| > 1\}$ and WENO5 half-width $k = 3$ on $h_x = h_y = 1/2$,
$P = (1/2, 0)$ satisfies `IsGhostCell`, $P \notin \overline{\Omega}$, nonempty $\partial\Omega$, and
strictly positive interior normal norm at its closest boundary point. -/
theorem exteriorUnitDisk_isGhostCell_and_closestBoundary_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.closedBall 0 1)ᶜ
    let P : EuclideanSpace ℝ (Fin 2) := cartesianNode 0 0 (1 / 2) (1 / 2) 1 0
    (frontier Ω).Nonempty ∧ IsGhostCell 0 0 (1 / 2) (1 / 2) Ω 3 P ∧ P ∉ closure Ω ∧
      ∃ P₀, IsClosestBoundaryPoint Ω P P₀ ∧ 0 < ‖interiorNormalVec P P₀‖ := by
  intro Ω P
  have hP_norm : ‖P‖ = 1 / 2 := by
    have hsq : ‖P‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [P, cartesianNode_zero, cartesianNode_one]; norm_num
    nlinarith [norm_nonneg P]
  have hQ_norm : ‖cartesianNode 0 0 (1 / 2) (1 / 2) 3 0‖ = 3 / 2 := by
    set Q := cartesianNode 0 0 (1 / 2) (1 / 2) 3 0
    have hsq : ‖Q‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Q, cartesianNode_zero, cartesianNode_one]; norm_num
    nlinarith [norm_nonneg Q]
  have hP_ball : P ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_ball, dist_zero_right, hP_norm]; norm_num
  have hP_not_Ω : P ∉ Ω := by
    simp only [Ω, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hP_norm]
    norm_num
  have hQ_mem_Ω : cartesianNode 0 0 (1 / 2) (1 / 2) (1 + 2) 0 ∈ Ω := by
    simp only [Ω, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    norm_num at hQ_norm ⊢; linarith
  have hfr := frontier_nonempty_of_nonempty_of_compl_nonempty ⟨_, hQ_mem_Ω⟩ ⟨P, hP_not_Ω⟩
  have hP_not_cl : P ∉ closure Ω := by
    intro hmem
    have hsub : Ω ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
      fun x (hx : x ∉ Metric.closedBall 0 1) hxb ↦ hx (Metric.ball_subset_closedBall hxb)
    exact closure_minimal hsub Metric.isOpen_ball.isClosed_compl hmem hP_ball
  obtain ⟨P₀, hP₀, _⟩ := exists_isClosestBoundaryPoint hfr P
  exact ⟨hfr, ⟨hP_not_Ω, 1, 0, rfl, 2, by norm_num, by norm_num, Or.inl hQ_mem_Ω⟩,
    hP_not_cl, ⟨P₀, hP₀, norm_interiorNormalVec_pos hP₀ hP_not_cl⟩⟩

end CartesianMeshing

/-! ### 4. Reflecting Slip-Wall Boundary Conditions for 2D Compressible Euler -/

section EulerReflectingBC

/-- Unit outward normal vector $\overrightarrow{n} = (P - P_0) / \|P - P_0\|$. -/
def unitOutwardNormal (P₀ P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖P - P₀‖⁻¹ • (P - P₀)

/-- Counterclockwise $90^\circ$ rotation $w^\perp = (-w_1, w_0)$ on $\mathbb{R}^2$. -/
def perpVec2D (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-w 1, w 0]

/-- Unit wall tangent vector $\overrightarrow{t} = \overrightarrow{n}^\perp$. -/
def unitTangent (P₀ P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  perpVec2D (unitOutwardNormal P₀ P)

/-- Tangential velocity component $v^t = \overrightarrow{v} \cdot \overrightarrow{t}$. -/
def tangentialVel (P₀ P v : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ v (unitTangent P₀ P)

/-- Normal velocity component $v^n = \overrightarrow{v} \cdot \overrightarrow{n}$. -/
def normalVel (P₀ P v : EuclideanSpace ℝ (Fin 2)) : ℝ := inner ℝ v (unitOutwardNormal P₀ P)

/-- Reconstructed 2D velocity vector $v^t \overrightarrow{t} + v^n \overrightarrow{n}$. -/
def reconstructReflectingVel (P₀ P : EuclideanSpace ℝ (Fin 2)) (vt vn : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vt • unitTangent P₀ P + vn • unitOutwardNormal P₀ P

/-- Reflecting slip-wall ghost-cell velocity reconstruction for 2D Euler: extrapolates tangential
velocity `vN` without a boundary condition and normal velocity `vP` with $v^n(P_0) = 0$. -/
def reflectingGhostVel (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  reconstructReflectingVel P₀ P
    (extrapTangential (fun i ↦ tangentialVel P₀ P (vN i)))
    (extrapNormal (Fin.cons 0 (fun i ↦ normalVel P₀ P (vP i))))

/-- Frame-parameterized reflecting ghost-cell velocity reconstruction for orientation analysis. -/
def reflectingGhostVelOfFrame (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (tVec nVec : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  extrapTangential (fun i ↦ inner ℝ (vN i) tVec) • tVec +
    extrapNormal (Fin.cons 0 (fun i ↦ inner ℝ (vP i) nVec)) • nVec

/-- Mirror velocity reflection across the wall tangent line ($v^t \mapsto v^t$, $v^n \mapsto -v^n$).
-/
def mirrorReflectVel (P₀ P v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (-normalVel P₀ P v)

theorem unitOutwardNormal_def (P₀ P : EuclideanSpace ℝ (Fin 2)) :
    unitOutwardNormal P₀ P = ‖P - P₀‖⁻¹ • (P - P₀) := rfl
theorem perpVec2D_def (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w = !₂[-w 1, w 0] := rfl
theorem unitTangent_def (P₀ P : EuclideanSpace ℝ (Fin 2)) :
    unitTangent P₀ P = perpVec2D (unitOutwardNormal P₀ P) := rfl
theorem tangentialVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    tangentialVel P₀ P v = inner ℝ v (unitTangent P₀ P) := rfl
theorem normalVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    normalVel P₀ P v = inner ℝ v (unitOutwardNormal P₀ P) := rfl
theorem reconstructReflectingVel_def (P₀ P : EuclideanSpace ℝ (Fin 2)) (vt vn : ℝ) :
    reconstructReflectingVel P₀ P vt vn =
      vt • unitTangent P₀ P + vn • unitOutwardNormal P₀ P := rfl
theorem reflectingGhostVel_def (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVel R extrapTangential extrapNormal P₀ P vN vP =
      reconstructReflectingVel P₀ P
        (extrapTangential (fun i ↦ tangentialVel P₀ P (vN i)))
        (extrapNormal (Fin.cons 0 (fun i ↦ normalVel P₀ P (vP i)))) := rfl
theorem reflectingGhostVelOfFrame_def (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (tVec nVec : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVelOfFrame R extrapTangential extrapNormal tVec nVec vN vP =
      extrapTangential (fun i ↦ inner ℝ (vN i) tVec) • tVec +
        extrapNormal (Fin.cons 0 (fun i ↦ inner ℝ (vP i) nVec)) • nVec := rfl
theorem mirrorReflectVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    mirrorReflectVel P₀ P v =
      reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (-normalVel P₀ P v) := rfl

@[simp, grind =] theorem perpVec2D_zero (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w 0 = -w 1 := rfl
@[simp, grind =] theorem perpVec2D_one (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w 1 = w 0 := rfl

/-- Exact bridge between `reflectingGhostVel` and `selectBoundaryExtrapolation`. -/
theorem reflectingGhostVel_eq_selectBoundaryExtrapolation (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVel R extrapTangential extrapNormal P₀ P vN vP =
      reconstructReflectingVel P₀ P
        (selectBoundaryExtrapolation R extrapTangential extrapTangential none
          (fun i ↦ tangentialVel P₀ P (vN i)) (fun i ↦ tangentialVel P₀ P (vP i)))
        (selectBoundaryExtrapolation R extrapNormal extrapNormal (some 0)
          (fun i ↦ normalVel P₀ P (vN i)) (fun i ↦ normalVel P₀ P (vP i))) := rfl

/-- `unitOutwardNormal P₀ P` equals `-unitInteriorNormal P P₀`. -/
theorem unitOutwardNormal_eq_neg_unitInteriorNormal (P₀ P : EuclideanSpace ℝ (Fin 2)) :
    unitOutwardNormal P₀ P = -unitInteriorNormal P P₀ := by
  rw [unitOutwardNormal_def, unitInteriorNormal_def, norm_sub_rev P P₀, ← smul_neg, neg_sub]

/-- Isometry of `perpVec2D`: $\|w^\perp\| = \|w\|$. -/
@[simp, grind =] theorem norm_perpVec2D (w : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2D w‖ = ‖w‖ := by
  have hsq : ‖perpVec2D w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, perpVec2D_zero, perpVec2D_one]; ring
  nlinarith [norm_nonneg (perpVec2D w), norm_nonneg w]

/-- Orthogonality of `perpVec2D`: $\langle w, w^\perp \rangle = 0$. -/
@[simp, grind =] theorem inner_self_perpVec2D (w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ w (perpVec2D w) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, perpVec2D_zero, perpVec2D_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Oddness of `perpVec2D`: $(-w)^\perp = -w^\perp$. -/
@[simp, grind =] theorem perpVec2D_neg (w : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D (-w) = -perpVec2D w := by ext i; fin_cases i <;> simp

/-- Unit norm of `unitOutwardNormal P₀ P` for $P \ne P_0$. -/
theorem norm_unitOutwardNormal {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) :
    ‖unitOutwardNormal P₀ P‖ = 1 := by
  rw [unitOutwardNormal_eq_neg_unitInteriorNormal, norm_neg, norm_unitInteriorNormal hne]

/-- Unit norm of `unitTangent P₀ P` for $P \ne P_0$. -/
theorem norm_unitTangent {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) :
    ‖unitTangent P₀ P‖ = 1 := by rw [unitTangent_def, norm_perpVec2D, norm_unitOutwardNormal hne]

/-- Orthogonality $\langle \overrightarrow{n}, \overrightarrow{t} \rangle = 0$ of the wall frame. -/
@[simp, grind =] theorem inner_unitOutwardNormal_unitTangent (P₀ P : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitOutwardNormal P₀ P) (unitTangent P₀ P) = 0 :=
  inner_self_perpVec2D (unitOutwardNormal P₀ P)

/-- Tangential component extraction from `reconstructReflectingVel` for $P \ne P_0$. -/
@[simp, grind =] theorem tangentialVel_reconstructReflectingVel {P₀ P : EuclideanSpace ℝ (Fin 2)}
    (hne : P ≠ P₀) (vt vn : ℝ) :
    tangentialVel P₀ P (reconstructReflectingVel P₀ P vt vn) = vt := by
  rw [tangentialVel_def, reconstructReflectingVel_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent hne,
    inner_unitOutwardNormal_unitTangent]; ring

/-- Normal component extraction from `reconstructReflectingVel` for $P \ne P_0$. -/
@[simp, grind =] theorem normalVel_reconstructReflectingVel {P₀ P : EuclideanSpace ℝ (Fin 2)}
    (hne : P ≠ P₀) (vt vn : ℝ) :
    normalVel P₀ P (reconstructReflectingVel P₀ P vt vn) = vn := by
  rw [normalVel_def, reconstructReflectingVel_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitOutwardNormal hne,
    real_inner_comm (unitOutwardNormal P₀ P) (unitTangent P₀ P),
    inner_unitOutwardNormal_unitTangent]; ring

/-- Exact orthogonal resolution $v^t \overrightarrow{t} + v^n \overrightarrow{n} = v$ for
$P \ne P_0$. -/
theorem reconstructReflectingVel_components {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    (v : EuclideanSpace ℝ (Fin 2)) :
    reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (normalVel P₀ P v) = v := by
  have hn_sq : (unitOutwardNormal P₀ P) 0 ^ 2 + (unitOutwardNormal P₀ P) 1 ^ 2 = 1 := by
    have h1 := norm_unitOutwardNormal hne
    have h2 := EuclideanSpace.real_norm_sq_eq (unitOutwardNormal P₀ P)
    rw [Fin.sum_univ_two] at h2; nlinarith
  ext i; fin_cases i
  · change reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (normalVel P₀ P v) 0 = v 0
    rw [reconstructReflectingVel_def, tangentialVel_def, normalVel_def, unitTangent_def,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, perpVec2D_zero, perpVec2D_one]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; linear_combination v 0 * hn_sq
  · change reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (normalVel P₀ P v) 1 = v 1
    rw [reconstructReflectingVel_def, tangentialVel_def, normalVel_def, unitTangent_def,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, perpVec2D_zero, perpVec2D_one]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; linear_combination v 1 * hn_sq

/-- Parseval norm identity $\|v^t \overrightarrow{t} + v^n \overrightarrow{n}\|^2 = (v^t)^2 +
(v^n)^2$ for $P \ne P_0$. -/
theorem norm_sq_reconstructReflectingVel {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    (vt vn : ℝ) : ‖reconstructReflectingVel P₀ P vt vn‖ ^ 2 = vt ^ 2 + vn ^ 2 := by
  rw [reconstructReflectingVel_def, norm_add_sq_real, norm_smul, norm_smul,
    norm_unitTangent hne, norm_unitOutwardNormal hne, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (unitOutwardNormal P₀ P) (unitTangent P₀ P),
    inner_unitOutwardNormal_unitTangent, Real.norm_eq_abs, Real.norm_eq_abs]
  ring_nf; simp [sq_abs]

/-- Wall impermeability at zero normal velocity: $\overrightarrow{v} \cdot \overrightarrow{n} = 0$.
-/
@[simp, grind =] theorem normalVel_reconstructReflectingVel_zero
    (P₀ P : EuclideanSpace ℝ (Fin 2)) (vt : ℝ) :
    normalVel P₀ P (reconstructReflectingVel P₀ P vt 0) = 0 := by
  rw [normalVel_def, reconstructReflectingVel_def, zero_smul, add_zero, real_inner_smul_left,
    real_inner_comm (unitOutwardNormal P₀ P) (unitTangent P₀ P),
    inner_unitOutwardNormal_unitTangent, mul_zero]

/-- Mirror velocity reflection preserves speed $\|v_{\mathrm{refl}}\| = \|v\|$ for $P \ne P_0$. -/
theorem norm_mirrorReflectVel {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖mirrorReflectVel P₀ P v‖ = ‖v‖ := by
  have hsq : ‖mirrorReflectVel P₀ P v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [mirrorReflectVel_def, norm_sq_reconstructReflectingVel hne, neg_sq]
    conv_rhs => rw [← reconstructReflectingVel_components hne v]
    rw [norm_sq_reconstructReflectingVel hne]
  nlinarith [norm_nonneg (mirrorReflectVel P₀ P v), norm_nonneg v]

/-- Mirror velocity reflection preserves 2D compressible Euler polytropic pressure. -/
theorem eulerPressureOfCons_mirrorReflectVel {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀)
    (γ ρ E : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    CompressibleEuler.eulerPressureOfCons γ (ρ, ρ • mirrorReflectVel P₀ P v, E) =
      CompressibleEuler.eulerPressureOfCons γ (ρ, ρ • v, E) := by
  rw [CompressibleEuler.eulerPressureOfCons_def, CompressibleEuler.eulerPressureOfCons_def]
  simp only [norm_smul, norm_mirrorReflectVel hne]

/-- Mirror velocity reflection preserves `CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem mem_eulerAdmissibleSet_mirrorReflectVel_iff {P₀ P : EuclideanSpace ℝ (Fin 2)}
    (hne : P ≠ P₀) (ρ E : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (ρ, ρ • mirrorReflectVel P₀ P v, E) ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔
      (ρ, ρ • v, E) ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  simp only [CompressibleEuler.mem_eulerAdmissibleSet_iff, norm_smul, norm_mirrorReflectVel hne]

/-- Tangent sign-reversal invariance under oddness of `extrapTangential`. -/
theorem reflectingGhostVelOfFrame_neg_tangent (R : ℕ)
    {extrapTangential : (Fin (R + 1) → ℝ) → ℝ} (extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (hoddT : ∀ w, extrapTangential (-w) = -extrapTangential w)
    (tVec nVec : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVelOfFrame R extrapTangential extrapNormal (-tVec) nVec vN vP =
      reflectingGhostVelOfFrame R extrapTangential extrapNormal tVec nVec vN vP := by
  rw [reflectingGhostVelOfFrame_def, reflectingGhostVelOfFrame_def]
  have hneg : (fun i : Fin (R + 1) ↦ inner ℝ (vN i) (-tVec)) = -(fun i ↦ inner ℝ (vN i) tVec) := by
    ext i; simp
  rw [hneg, hoddT, neg_smul, smul_neg, neg_neg]

/-- Normal sign-reversal invariance under oddness of `extrapNormal`. -/
theorem reflectingGhostVelOfFrame_neg_normal (R : ℕ)
    (extrapTangential : (Fin (R + 1) → ℝ) → ℝ) {extrapNormal : (Fin (R + 1) → ℝ) → ℝ}
    (hoddN : ∀ w, extrapNormal (-w) = -extrapNormal w)
    (tVec nVec : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVelOfFrame R extrapTangential extrapNormal tVec (-nVec) vN vP =
      reflectingGhostVelOfFrame R extrapTangential extrapNormal tVec nVec vN vP := by
  rw [reflectingGhostVelOfFrame_def, reflectingGhostVelOfFrame_def]
  have hcons_neg : Fin.cons (α := fun _ : Fin (R + 1) ↦ ℝ) (0 : ℝ)
        (fun i : Fin R ↦ inner ℝ (vP i) (-nVec)) =
      -(Fin.cons (α := fun _ : Fin (R + 1) ↦ ℝ) (0 : ℝ) (fun i : Fin R ↦ inner ℝ (vP i) nVec)) := by
    ext j; exact Fin.cases (by simp) (fun i ↦ by simp) j
  rw [hcons_neg, hoddN, neg_smul, smul_neg, neg_neg]

/-- Outward-versus-interior normal orientation invariance of `reflectingGhostVel`: when both scalar
extrapolation operators are odd, swapping $(P_0, P) \mapsto (P, P_0)$ leaves `reflectingGhostVel`
identically invariant. -/
theorem reflectingGhostVel_swap_points (R : ℕ)
    {extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ}
    (hoddT : ∀ w, extrapTangential (-w) = -extrapTangential w)
    (hoddN : ∀ w, extrapNormal (-w) = -extrapNormal w)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVel R extrapTangential extrapNormal P P₀ vN vP =
      reflectingGhostVel R extrapTangential extrapNormal P₀ P vN vP := by
  have hn : unitOutwardNormal P P₀ = -unitOutwardNormal P₀ P := by
    rw [unitOutwardNormal_def, unitOutwardNormal_def, norm_sub_rev P₀ P, ← smul_neg, neg_sub]
  have ht : unitTangent P P₀ = -unitTangent P₀ P := by
    rw [unitTangent_def, hn, perpVec2D_neg, ← unitTangent_def]
  change reflectingGhostVelOfFrame R extrapTangential extrapNormal
      (unitTangent P P₀) (unitOutwardNormal P P₀) vN vP =
    reflectingGhostVelOfFrame R extrapTangential extrapNormal
      (unitTangent P₀ P) (unitOutwardNormal P₀ P) vN vP
  rw [ht, hn, reflectingGhostVelOfFrame_neg_tangent R extrapNormal hoddT,
    reflectingGhostVelOfFrame_neg_normal R extrapTangential hoddN]

end EulerReflectingBC

end Papers.arxiv_2501_17590
