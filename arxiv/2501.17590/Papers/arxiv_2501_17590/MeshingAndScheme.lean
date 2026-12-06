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

public import Papers.arxiv_2501_17590.DonatMarquinaWeno5
public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen

/-!
# Numerical Scheme, Cartesian Ghost-Cell Meshing, and Euler Reflecting Boundary Conditions

Formalization under standard Lean axioms of the multi-dimensional conservation-law formulation,
re-exporting the one-dimensional Shu–Osher WENO5 (linear and nonlinear Jiang–Shu) and
Donat–Marquina characteristic flux-splitting operators (`DonatMarquinaWeno5`), together with
two-dimensional embedded Cartesian ghost-cell meshing, closest boundary-point normals, the full
three-step Cartesian grid-to-normal-line interpolation and extrapolation pipeline (Section 2.2
Steps 1–3), and reflecting slip-wall boundary conditions for the two-dimensional compressible Euler
equations.

## Main declarations

- **Multi-dimensional conservation laws**: `fluxDivergence`, `IsConservationLawSolution`,
  `isConservationLawSolution_const`, `isConservationLawSolution_eulerFlux_const`,
  `isConservationLawSolution_travelingWave_1D`, `isConservationLawSolution_eulerContactWave_1D`.
- **2D Cartesian meshing, closest boundary projection, and normal stencils**: `cartesianNode`,
  `cartesianLattice`, `computationalDomain`, `IsGhostCell`, `IsClosestBoundaryPoint`,
  `interiorNormalVec`, `frontier_nonempty_of_nonempty_of_compl_nonempty`,
  `exists_isClosestBoundaryPoint`, `interiorNormalVec_ne_zero`, `norm_interiorNormalVec_pos`,
  `unitInteriorNormal`, `dirichletNormalNode`, `ghostPoint_on_normalLine`,
  `dist_dirichletNormalNode`, `dirichletStencilValues`, `selectBoundaryExtrapolation`,
  `useVerticalMeshLines`, `normalLineMeshStep`, `normalLineMeshParam`, `normalLineMeshNode`,
  `cartesianGridPatchNode`, `cartesianGridToNormalValues`, `normalLineResampleValues`,
  `cartesianBoundaryExtrapolation`, `cartesianBoundaryExtrapolation_const`,
  `cartesianBoundaryExtrapolation_affine`,
  `exteriorUnitDisk_isGhostCell_and_closestBoundary_witness`.
- **2D Euler reflecting wall boundary conditions**: `unitOutwardNormal`, `perpVec2D`, `unitTangent`,
  `tangentialVel`, `normalVel`, `reconstructReflectingVel`, `reflectingGhostVel`,
  `cartesianReflectingGhostVel`, `reflectingGhostVelOfFrame`, `mirrorReflectVel`,
  `norm_unitOutwardNormal`, `norm_unitTangent`, `inner_unitOutwardNormal_unitTangent`,
  `reconstructReflectingVel_components`, `norm_sq_reconstructReflectingVel`,
  `normalVel_reconstructReflectingVel_zero`, `norm_mirrorReflectVel`,
  `eulerPressureOfCons_mirrorReflectVel`, `mem_eulerAdmissibleSet_mirrorReflectVel_iff`,
  `reflectingGhostVelOfFrame_neg_tangent`, `reflectingGhostVelOfFrame_neg_normal`,
  `reflectingGhostVel_swap_points`.

## Source correspondence

Corresponds to Section 2 (lines 132–263) of `BMZ18.tex` (`arXiv:2501.17590v1`):
- Lines 134–142: `coordUpdate` (via `ShuOsherScheme`), `fluxDivergence`,
  `IsConservationLawSolution`.
- Lines 143–164, 177–181: `ShuOsherScheme` and `DonatMarquinaWeno5` (`meshStep`, `cellCenter`,
  `ghostIndexSet1D`, `shuOsherSpatialOp`, `fluxSplitPos`, `fluxSplitNeg`, `weno5LinearFluxPos`,
  `weno5FluxPos`, `weno5SplitFlux`, `donatMarquinaInterfaceFlux`, `donatMarquinaWeno5Flux`,
  `O(h^5)` truncation bounds, and TVDRK3 preservation).
- Lines 165–238: `cartesianNode`, `computationalDomain`, `IsGhostCell`,
  `IsClosestBoundaryPoint`, `interiorNormalVec`, `dirichletNormalNode`, `normalLineMeshNode`,
  `cartesianGridPatchNode`, `cartesianGridToNormalValues`, `normalLineResampleValues`,
  `selectBoundaryExtrapolation`, `cartesianBoundaryExtrapolation`.
- Lines 239–263: `unitOutwardNormal`, `unitTangent`, `tangentialVel`, `normalVel`,
  `reconstructReflectingVel`, `reflectingGhostVel`, `cartesianReflectingGhostVel`,
  Euler admissibility, and frame sign invariance.

## Formalization Notes

None.
-/

public section

open scoped Nat

noncomputable section

namespace Papers.arxiv_2501_17590

/-! ### 1. Multi-Dimensional Hyperbolic Conservation Laws -/

section ConservationLaw

/-- Spatial flux divergence $\nabla \cdot f(w)(x) =
\sum_{\alpha} \partial_{x_\alpha} f_\alpha(w(x))$ on `EuclideanSpace ℝ (Fin d)`. -/
def fluxDivergence {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin d → E → E) (w : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  ∑ α : Fin d, deriv (fun ξ ↦ f α (w (coordUpdate x α ξ))) (x α)

theorem fluxDivergence_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin d → E → E) (w : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    fluxDivergence f w x = ∑ α : Fin d, deriv (fun ξ ↦ f α (w (coordUpdate x α ξ))) (x α) := by
  unfold fluxDivergence; rfl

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
      deriv (u x) t + fluxDivergence f (fun y ↦ u y t) x = 0) := by
  unfold IsConservationLawSolution; rfl

@[grind =] theorem isConservationLawSolution_iff {d : ℕ} {E : Type*}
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

/-! ### 2. Two-Dimensional Cartesian Meshing, Closest Boundary Projection, and Normal Stencils -/

section CartesianMeshing

/-- Two-dimensional Cartesian mesh node $(\bar{x} + i h_x, \bar{y} + j h_y) \in \mathbb{R}^2$. -/
def cartesianNode (xBar yBar hx hy : ℝ) (i j : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[xBar + (i : ℝ) * hx, yBar + (j : ℝ) * hy]

theorem cartesianNode_def (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j = !₂[xBar + (i : ℝ) * hx, yBar + (j : ℝ) * hy] := by
  unfold cartesianNode; rfl

@[simp, grind =] theorem cartesianNode_zero (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j 0 = xBar + (i : ℝ) * hx := by
  unfold cartesianNode; rfl

@[simp, grind =] theorem cartesianNode_one (xBar yBar hx hy : ℝ) (i j : ℤ) :
    cartesianNode xBar yBar hx hy i j 1 = yBar + (j : ℝ) * hy := by
  unfold cartesianNode; rfl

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
      Set.range (fun p : ℤ × ℤ ↦ cartesianNode xBar yBar hx hy p.1 p.2) := by
  unfold cartesianLattice; rfl

theorem computationalDomain_def (xBar yBar hx hy : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    computationalDomain xBar yBar hx hy Ω = cartesianLattice xBar yBar hx hy ∩ Ω := by
  unfold computationalDomain; rfl

@[grind =] theorem mem_cartesianLattice_iff {xBar yBar hx hy : ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ cartesianLattice xBar yBar hx hy ↔ ∃ i j : ℤ, P = cartesianNode xBar yBar hx hy i j := by
  simp [cartesianLattice_def, Prod.exists, eq_comm]

@[grind =] theorem mem_computationalDomain_iff {xBar yBar hx hy : ℝ}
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
          cartesianNode xBar yBar hx hy i (j + s) ∈ Ω)) := by
  unfold IsGhostCell; rfl

@[grind =] theorem isGhostCell_iff {xBar yBar hx hy : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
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
    IsClosestBoundaryPoint Ω P P₀ = (P₀ ∈ frontier Ω ∧ ∀ B ∈ frontier Ω, dist P P₀ ≤ dist P B) := by
  unfold IsClosestBoundaryPoint; rfl

theorem interiorNormalVec_def (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    interiorNormalVec P P₀ = P₀ - P := by
  unfold interiorNormalVec; rfl

@[grind =] theorem isClosestBoundaryPoint_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {P P₀ : EuclideanSpace ℝ (Fin 2)} :
    IsClosestBoundaryPoint Ω P P₀ ↔ P₀ ∈ frontier Ω ∧ ∀ B ∈ frontier Ω, dist P P₀ ≤ dist P B :=
  Iff.rfl

@[simp, grind =] theorem interiorNormalVec_apply (P P₀ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    interiorNormalVec P P₀ α = P₀ α - P α := by
  unfold interiorNormalVec; rfl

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
    unitInteriorNormal P P₀ = ‖P₀ - P‖⁻¹ • (P₀ - P) := by
  unfold unitInteriorNormal; rfl

theorem dirichletNormalNode_def (P P₀ : EuclideanSpace ℝ (Fin 2)) (Δs : ℝ) (i : ℕ) :
    dirichletNormalNode P P₀ Δs i = P₀ + ((i : ℝ) * Δs) • unitInteriorNormal P P₀ := by
  unfold dirichletNormalNode; rfl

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
    dirichletStencilValues uBC uP = Fin.cons uBC uP := by
  unfold dirichletStencilValues; rfl

theorem selectBoundaryExtrapolation_def (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (bc : Option ℝ) (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow bc uN uP =
      match bc with
      | some uBC => extrapDirichlet (dirichletStencilValues uBC uP)
      | none => extrapOutflow uN := by
  unfold selectBoundaryExtrapolation; rfl

@[simp, grind =] theorem selectBoundaryExtrapolation_some (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (uBC : ℝ) (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow (some uBC) uN uP =
      extrapDirichlet (dirichletStencilValues uBC uP) := by
  unfold selectBoundaryExtrapolation; rfl

@[simp, grind =] theorem selectBoundaryExtrapolation_none (R : ℕ)
    (extrapDirichlet extrapOutflow : (Fin (R + 1) → ℝ) → ℝ)
    (uN : Fin (R + 1) → ℝ) (uP : Fin R → ℝ) :
    selectBoundaryExtrapolation R extrapDirichlet extrapOutflow none uN uP =
      extrapOutflow uN := by
  unfold selectBoundaryExtrapolation; rfl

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

/-- Axis-direction predicate for Section 2.2 Step 1: selects vertical mesh lines
($x = \bar{x} + m h_x$) when $|(\hat{n}_{\mathrm{int}})_1| \le |(\hat{n}_{\mathrm{int}})_0|$,
and horizontal mesh lines ($y = \bar{y} + m h_y$) otherwise. -/
def useVerticalMeshLines (P P₀ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  |unitInteriorNormal P P₀ 1| ≤ |unitInteriorNormal P P₀ 0|

instance (P P₀ : EuclideanSpace ℝ (Fin 2)) : Decidable (useVerticalMeshLines P P₀) :=
  inferInstanceAs (Decidable (|unitInteriorNormal P P₀ 1| ≤ |unitInteriorNormal P P₀ 0|))

/-- Signed integer grid-line step ($\pm 1$) along the selected axis, oriented into the domain
along $\hat{n}_{\mathrm{int}}$. -/
def normalLineAxisSign (P P₀ : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  if useVerticalMeshLines P P₀ then
    if 0 ≤ unitInteriorNormal P P₀ 0 then 1 else -1
  else
    if 0 ≤ unitInteriorNormal P P₀ 1 then 1 else -1

/-- Active component of $\hat{n}_{\mathrm{int}}$ along the selected mesh-line axis. -/
def normalLineAxisComponent (P P₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if useVerticalMeshLines P P₀ then unitInteriorNormal P P₀ 0 else unitInteriorNormal P P₀ 1

/-- Normal-line starting parameter $s_0$ where $P_0 + s_0 \hat{n}_{\mathrm{int}}$ intersects the
`0`-th selected Cartesian mesh line indexed by `i₀`. -/
def normalLineMeshStart (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) : ℝ :=
  if useVerticalMeshLines P P₀ then
    (xBar + (i₀ : ℝ) * hx - P₀ 0) / unitInteriorNormal P P₀ 0
  else
    (yBar + (i₀ : ℝ) * hy - P₀ 1) / unitInteriorNormal P P₀ 1

/-- Uniform normal-line spacing $\Delta s_N$ between successive intersection nodes $N_i$ along the
selected Cartesian mesh lines. -/
def normalLineMeshStep (hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if useVerticalMeshLines P P₀ then
    hx / |unitInteriorNormal P P₀ 0|
  else
    hy / |unitInteriorNormal P P₀ 1|

/-- Signed normal-line coordinate $s_i = s_0 + i \Delta s_N$ of the $i$-th intersection node $N_i$.
-/
def normalLineMeshParam (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ)
    (i : ℕ) : ℝ :=
  normalLineMeshStart xBar yBar hx hy P P₀ i₀ + (i : ℝ) * normalLineMeshStep hx hy P P₀

/-- Normal-line intersection node $N_i = P_0 + s_i \hat{n}_{\mathrm{int}} \in \mathbb{R}^2$. -/
def normalLineMeshNode (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ)
    (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  P₀ + normalLineMeshParam xBar yBar hx hy P P₀ i₀ i • unitInteriorNormal P P₀

/-- Computational-domain grid stencil node $N_{i,j}$ ($0 \le i, j \le R$) on the $i$-th selected
Cartesian mesh line through $N_i$ with per-line starting index `j₀ i : ℤ`. -/
def cartesianGridPatchNode (R : ℕ) (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2))
    (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ) (i j : Fin (R + 1)) : EuclideanSpace ℝ (Fin 2) :=
  if useVerticalMeshLines P P₀ then
    cartesianNode xBar yBar hx hy (i₀ + normalLineAxisSign P P₀ * (i.1 : ℤ)) (j₀ i + (j.1 : ℤ))
  else
    cartesianNode xBar yBar hx hy (j₀ i + (j.1 : ℤ)) (i₀ + normalLineAxisSign P P₀ * (i.1 : ℤ))

/-- Section 2.2 Step 1: interpolates/extrapolates computational-domain grid data `uGrid i` along
the $i$-th selected Cartesian mesh line onto the normal-line intersection node $N_i$. -/
def cartesianGridToNormalValues (R : ℕ)
    (extrapLine : ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (uGrid : Fin (R + 1) → Fin (R + 1) → ℝ) : Fin (R + 1) → ℝ := fun i ↦
  let nNode := normalLineMeshNode xBar yBar hx hy P P₀ i₀ i
  if useVerticalMeshLines P P₀ then
    extrapLine (yBar + (j₀ i : ℝ) * hy) hy (uGrid i) (nNode 1)
  else
    extrapLine (xBar + (j₀ i : ℝ) * hx) hx (uGrid i) (nNode 0)

/-- Section 2.2 Step 2: resamples normal-line nodal values `uN` onto the equally spaced Dirichlet
interior nodes $P_1, \dots, P_R$ along $\hat{n}_{\mathrm{int}}$ with spacing $\Delta s$. -/
def normalLineResampleValues (R : ℕ)
    (extrapResample : ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (Δs : ℝ)
    (uN : Fin (R + 1) → ℝ) : Fin R → ℝ := fun i ↦
  extrapResample (normalLineMeshStart xBar yBar hx hy P P₀ i₀) (normalLineMeshStep hx hy P P₀) uN
    (((i.1 + 1 : ℕ) : ℝ) * Δs)

/-- Full Section 2.2 Steps 1–3 Cartesian ghost-cell extrapolation pipeline from grid patch data
`uGrid` ($N_{i,j}$) via normal-line nodes $N_i$ and resampled Dirichlet nodes $P_1, \dots, P_R$ to
the ghost cell $P$. -/
def cartesianBoundaryExtrapolation (R : ℕ)
    (extrapLine extrapResample extrapDirichlet extrapOutflow :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (Δs : ℝ) (bc : Option ℝ) (uGrid : Fin (R + 1) → Fin (R + 1) → ℝ) : ℝ :=
  let uN := cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid
  let uP := normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs uN
  selectBoundaryExtrapolation R
    (fun w ↦ extrapDirichlet 0 Δs w (-‖P - P₀‖))
    (fun w ↦ extrapOutflow (normalLineMeshStart xBar yBar hx hy P P₀ i₀)
      (normalLineMeshStep hx hy P P₀) w (-‖P - P₀‖))
    bc uN uP

theorem useVerticalMeshLines_iff (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    useVerticalMeshLines P P₀ ↔ |unitInteriorNormal P P₀ 1| ≤ |unitInteriorNormal P P₀ 0| :=
  Iff.rfl

theorem normalLineMeshStart_def (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) :
    normalLineMeshStart xBar yBar hx hy P P₀ i₀ =
      if useVerticalMeshLines P P₀ then
        (xBar + (i₀ : ℝ) * hx - P₀ 0) / unitInteriorNormal P P₀ 0
      else
        (yBar + (i₀ : ℝ) * hy - P₀ 1) / unitInteriorNormal P P₀ 1 := by
  unfold normalLineMeshStart; rfl

theorem normalLineMeshStep_def (hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) :
    normalLineMeshStep hx hy P P₀ =
      if useVerticalMeshLines P P₀ then
        hx / |unitInteriorNormal P P₀ 0|
      else
        hy / |unitInteriorNormal P P₀ 1| := by
  unfold normalLineMeshStep; rfl

theorem normalLineMeshParam_def (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ)
    (i : ℕ) :
    normalLineMeshParam xBar yBar hx hy P P₀ i₀ i =
      normalLineMeshStart xBar yBar hx hy P P₀ i₀ + (i : ℝ) * normalLineMeshStep hx hy P P₀ := by
  unfold normalLineMeshParam; rfl

theorem normalLineMeshNode_def (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ)
    (i : ℕ) :
    normalLineMeshNode xBar yBar hx hy P P₀ i₀ i =
      P₀ + normalLineMeshParam xBar yBar hx hy P P₀ i₀ i • unitInteriorNormal P P₀ := by
  unfold normalLineMeshNode; rfl

theorem cartesianGridPatchNode_def (R : ℕ) (xBar yBar hx hy : ℝ)
    (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ) (i j : Fin (R + 1)) :
    cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j =
      if useVerticalMeshLines P P₀ then
        cartesianNode xBar yBar hx hy (i₀ + normalLineAxisSign P P₀ * (i.1 : ℤ)) (j₀ i + (j.1 : ℤ))
      else
        cartesianNode xBar yBar hx hy (j₀ i + (j.1 : ℤ))
          (i₀ + normalLineAxisSign P P₀ * (i.1 : ℤ)) := by
  unfold cartesianGridPatchNode; rfl

theorem cartesianBoundaryExtrapolation_eq_selectBoundaryExtrapolation (R : ℕ)
    (extrapLine extrapResample extrapDirichlet extrapOutflow :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P P₀ : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (Δs : ℝ) (bc : Option ℝ) (uGrid : Fin (R + 1) → Fin (R + 1) → ℝ) :
    cartesianBoundaryExtrapolation R extrapLine extrapResample extrapDirichlet extrapOutflow
        xBar yBar hx hy P P₀ i₀ j₀ Δs bc uGrid =
      selectBoundaryExtrapolation R
        (fun w ↦ extrapDirichlet 0 Δs w (-‖P - P₀‖))
        (fun w ↦ extrapOutflow (normalLineMeshStart xBar yBar hx hy P P₀ i₀)
          (normalLineMeshStep hx hy P P₀) w (-‖P - P₀‖))
        bc
        (cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid)
        (normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
          (cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid)) := by
  unfold cartesianBoundaryExtrapolation; rfl

/-- Non-degeneracy of the active axis component of $\hat{n}_{\mathrm{int}}$: for $P \ne P_0$,
the chosen component satisfies $(\hat{n}_{\mathrm{int}})_{\text{axis}}^2 \ge 1/2$ and is nonzero.
-/
theorem half_le_normalLineAxisComponent_sq {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) :
    1 / 2 ≤ normalLineAxisComponent P P₀ ^ 2 ∧ normalLineAxisComponent P P₀ ≠ 0 := by
  have hnorm_sq : unitInteriorNormal P P₀ 0 ^ 2 + unitInteriorNormal P P₀ 1 ^ 2 = 1 := by
    have h1 := norm_unitInteriorNormal hne
    have h2 := EuclideanSpace.real_norm_sq_eq (unitInteriorNormal P P₀)
    rw [Fin.sum_univ_two] at h2; nlinarith
  have hsq : 1 / 2 ≤ normalLineAxisComponent P P₀ ^ 2 := by
    dsimp only [normalLineAxisComponent]
    split_ifs with hv
    · rw [useVerticalMeshLines_iff] at hv
      have h10 : unitInteriorNormal P P₀ 1 ^ 2 ≤ unitInteriorNormal P P₀ 0 ^ 2 := by
        rw [← sq_abs (unitInteriorNormal P P₀ 1), ← sq_abs (unitInteriorNormal P P₀ 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hv 2
      linarith
    · rw [useVerticalMeshLines_iff, not_le] at hv
      have h01 : unitInteriorNormal P P₀ 0 ^ 2 ≤ unitInteriorNormal P P₀ 1 ^ 2 := by
        rw [← sq_abs (unitInteriorNormal P P₀ 0), ← sq_abs (unitInteriorNormal P P₀ 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hv.le 2
      linarith
  exact ⟨hsq, fun h0 ↦ by rw [h0] at hsq; norm_num at hsq⟩

/-- Strict positivity of the induced normal-line mesh step $\Delta s_N > 0$ whenever $P \ne P_0$,
$0 < h_x$, and $0 < h_y$. -/
theorem normalLineMeshStep_pos {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) : 0 < normalLineMeshStep hx hy P P₀ := by
  have hnz := (half_le_normalLineAxisComponent_sq hne).2
  dsimp only [normalLineMeshStep, normalLineAxisComponent] at hnz ⊢
  split_ifs with hv
  · exact div_pos hhx (abs_pos.mpr (by simpa [hv] using hnz))
  · exact div_pos hhy (abs_pos.mpr (by simpa [hv] using hnz))

/-- Exact mesh-line alignment of `normalLineMeshNode` and `cartesianGridPatchNode`: for $P \ne P_0$,
$N_i$ lies on the $i$-th selected vertical or horizontal mesh line alongside $N_{i,j}$, and
`cartesianGridPatchNode` varies uniformly by $h_y$ or $h_x$ along that line. -/
theorem normalLineMeshNode_aligned_cartesianGridPatchNode (R : ℕ) (xBar yBar hx hy : ℝ)
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (i j : Fin (R + 1)) :
    (useVerticalMeshLines P P₀ →
      normalLineMeshNode xBar yBar hx hy P P₀ i₀ i.1 0 =
        cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j 0 ∧
      cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j 1 =
        (yBar + (j₀ i : ℝ) * hy) + (j.1 : ℝ) * hy) ∧
    (¬ useVerticalMeshLines P P₀ →
      normalLineMeshNode xBar yBar hx hy P P₀ i₀ i.1 1 =
        cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j 1 ∧
      cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j 0 =
        (xBar + (j₀ i : ℝ) * hx) + (j.1 : ℝ) * hx) := by
  have hnz := (half_le_normalLineAxisComponent_sq hne).2
  dsimp only [normalLineAxisComponent] at hnz
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have hn0 : unitInteriorNormal P P₀ 0 ≠ 0 := by simpa [hv] using hnz
    have hsign : (normalLineAxisSign P P₀ : ℝ) * |unitInteriorNormal P P₀ 0| =
        unitInteriorNormal P P₀ 0 := by
      simp only [normalLineAxisSign, hv, ite_true]
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · push Not at h0; simp [abs_of_neg h0]
    have hdiv : unitInteriorNormal P P₀ 0 / |unitInteriorNormal P P₀ 0| =
        (normalLineAxisSign P P₀ : ℝ) := by
      rw [div_eq_iff (abs_ne_zero.mpr hn0)]
      exact hsign.symm
    refine ⟨?_, ?_⟩
    · simp only [normalLineMeshNode_def, normalLineMeshParam_def, normalLineMeshStart_def,
        normalLineMeshStep_def, cartesianGridPatchNode_def, hv, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, cartesianNode_zero]
      push_cast
      rw [add_mul, div_mul_cancel₀ _ hn0, mul_assoc ((i.1 : ℝ)),
        show hx / |unitInteriorNormal P P₀ 0| * unitInteriorNormal P P₀ 0 =
          hx * (unitInteriorNormal P P₀ 0 / |unitInteriorNormal P P₀ 0|) by ring, hdiv]
      ring
    · simp only [cartesianGridPatchNode_def, hv, ↓reduceIte, cartesianNode_one]
      push_cast; ring
  · have hn1 : unitInteriorNormal P P₀ 1 ≠ 0 := by simpa [hv] using hnz
    have hsign : (normalLineAxisSign P P₀ : ℝ) * |unitInteriorNormal P P₀ 1| =
        unitInteriorNormal P P₀ 1 := by
      simp only [normalLineAxisSign, hv, ite_false]
      split_ifs with h1
      · simp [abs_of_nonneg h1]
      · push Not at h1; simp [abs_of_neg h1]
    have hdiv : unitInteriorNormal P P₀ 1 / |unitInteriorNormal P P₀ 1| =
        (normalLineAxisSign P P₀ : ℝ) := by
      rw [div_eq_iff (abs_ne_zero.mpr hn1)]
      exact hsign.symm
    refine ⟨?_, ?_⟩
    · simp only [normalLineMeshNode_def, normalLineMeshParam_def, normalLineMeshStart_def,
        normalLineMeshStep_def, cartesianGridPatchNode_def, hv, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, cartesianNode_one]
      push_cast
      rw [add_mul, div_mul_cancel₀ _ hn1, mul_assoc ((i.1 : ℝ)),
        show hy / |unitInteriorNormal P P₀ 1| * unitInteriorNormal P P₀ 1 =
          hy * (unitInteriorNormal P P₀ 1 / |unitInteriorNormal P P₀ 1|) by ring, hdiv]
      ring
    · simp only [cartesianGridPatchNode_def, hv, ↓reduceIte, cartesianNode_zero]
      push_cast; ring

/-- Constant-state reproduction of the full Section 2.2 Steps 1–3 pipeline
`cartesianBoundaryExtrapolation` for both `bc = some c` and `bc = none`. -/
theorem cartesianBoundaryExtrapolation_const (R : ℕ)
    {extrapLine extrapResample extrapDirichlet extrapOutflow :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ}
    (hLine : ∀ x₀ h, 0 < h → ∀ c xStar, extrapLine x₀ h (fun _ ↦ c) xStar = c)
    (hRes : ∀ x₀ h, 0 < h → ∀ c xStar, extrapResample x₀ h (fun _ ↦ c) xStar = c)
    (hDir : ∀ x₀ h, 0 < h → ∀ c xStar, extrapDirichlet x₀ h (fun _ ↦ c) xStar = c)
    (hOut : ∀ x₀ h, 0 < h → ∀ c xStar, extrapOutflow x₀ h (fun _ ↦ c) xStar = c)
    (xBar yBar : ℝ) {hx hy Δs : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hΔs : 0 < Δs)
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ) (c : ℝ) :
    cartesianBoundaryExtrapolation R extrapLine extrapResample extrapDirichlet extrapOutflow
        xBar yBar hx hy P P₀ i₀ j₀ Δs (some c) (fun _ _ ↦ c) = c ∧
      cartesianBoundaryExtrapolation R extrapLine extrapResample extrapDirichlet extrapOutflow
        xBar yBar hx hy P P₀ i₀ j₀ Δs none (fun _ _ ↦ c) = c := by
  have hΔN : 0 < normalLineMeshStep hx hy P P₀ := normalLineMeshStep_pos hhx hhy hne
  have huN : cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ (fun _ _ ↦ c) =
      fun _ ↦ c := by
    ext i; dsimp only [cartesianGridToNormalValues]
    split_ifs
    · exact hLine _ hy hhy c _
    · exact hLine _ hx hhx c _
  have huP : normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs (fun _ ↦ c) =
      fun _ ↦ c := by
    ext i; exact hRes _ _ hΔN c _
  rw [cartesianBoundaryExtrapolation_eq_selectBoundaryExtrapolation,
    cartesianBoundaryExtrapolation_eq_selectBoundaryExtrapolation, huN, huP]
  exact selectBoundaryExtrapolation_const R (hDir 0 Δs hΔs c (-‖P - P₀‖))
    (hOut _ _ hΔN c (-‖P - P₀‖))

/-- Exact 2D affine reproduction of the full Section 2.2 Steps 1–3 pipeline
`cartesianBoundaryExtrapolation`: for any 2D affine function `u(x) = c₀ + c₁ x₀ + c₂ x₁`, when the
four 1D stencil operators reproduce 1D affine functions, evaluating `cartesianBoundaryExtrapolation`
on the grid-patch values `u (N_{i,j})` recovers `u(P)` identically in both Dirichlet
(`bc = some (u P₀)`) and outflow (`bc = none`) regimes. -/
theorem cartesianBoundaryExtrapolation_affine (R : ℕ)
    {extrapLine extrapResample extrapDirichlet extrapOutflow :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ}
    (hLine : ∀ x₀ h, 0 < h → ∀ a b xStar,
      extrapLine x₀ h (fun j ↦ a * (x₀ + (j.1 : ℝ) * h) + b) xStar = a * xStar + b)
    (hRes : ∀ x₀ h, 0 < h → ∀ a b xStar,
      extrapResample x₀ h (fun j ↦ a * (x₀ + (j.1 : ℝ) * h) + b) xStar = a * xStar + b)
    (hDir : ∀ x₀ h, 0 < h → ∀ a b xStar,
      extrapDirichlet x₀ h (fun j ↦ a * (x₀ + (j.1 : ℝ) * h) + b) xStar = a * xStar + b)
    (hOut : ∀ x₀ h, 0 < h → ∀ a b xStar,
      extrapOutflow x₀ h (fun j ↦ a * (x₀ + (j.1 : ℝ) * h) + b) xStar = a * xStar + b)
    (xBar yBar : ℝ) {hx hy Δs : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hΔs : 0 < Δs)
    {P P₀ : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (c₀ c₁ c₂ : ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c₀ + c₁ * x 0 + c₂ * x 1
    let uGrid : Fin (R + 1) → Fin (R + 1) → ℝ := fun i j ↦
      u (cartesianGridPatchNode R xBar yBar hx hy P P₀ i₀ j₀ i j)
    cartesianBoundaryExtrapolation R extrapLine extrapResample extrapDirichlet extrapOutflow
        xBar yBar hx hy P P₀ i₀ j₀ Δs (some (u P₀)) uGrid = u P ∧
      cartesianBoundaryExtrapolation R extrapLine extrapResample extrapDirichlet extrapOutflow
        xBar yBar hx hy P P₀ i₀ j₀ Δs none uGrid = u P := by
  intro u uGrid
  have hΔN : 0 < normalLineMeshStep hx hy P P₀ := normalLineMeshStep_pos hhx hhy hne
  have huN_eq : ∀ i : Fin (R + 1),
      cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid i =
        u (normalLineMeshNode xBar yBar hx hy P P₀ i₀ i.1) := by
    intro i
    dsimp only [cartesianGridToNormalValues]
    split_ifs with hv
    · have hvec : uGrid i =
          fun j : Fin (R + 1) ↦
            c₂ * ((yBar + (j₀ i : ℝ) * hy) + (j.1 : ℝ) * hy) +
              (c₀ + c₁ * (normalLineMeshNode xBar yBar hx hy P P₀ i₀ i.1) 0) := by
        ext j
        have haj := (normalLineMeshNode_aligned_cartesianGridPatchNode R xBar yBar hx hy hne i₀ j₀
          i j).1 hv
        dsimp only [uGrid, u]
        rw [haj.1, haj.2]; ring
      rw [hvec, hLine _ hy hhy c₂ _ _]
      dsimp only [u]; ring
    · have hvec : uGrid i =
          fun j : Fin (R + 1) ↦
            c₁ * ((xBar + (j₀ i : ℝ) * hx) + (j.1 : ℝ) * hx) +
              (c₀ + c₂ * (normalLineMeshNode xBar yBar hx hy P P₀ i₀ i.1) 1) := by
        ext j
        have haj := (normalLineMeshNode_aligned_cartesianGridPatchNode R xBar yBar hx hy hne i₀ j₀
          i j).2 hv
        dsimp only [uGrid, u]
        rw [haj.1, haj.2]; ring
      rw [hvec, hLine _ hx hhx c₁ _ _]
      dsimp only [u]; ring
  let nSlope : ℝ := c₁ * unitInteriorNormal P P₀ 0 + c₂ * unitInteriorNormal P P₀ 1
  have hu_on_line : ∀ s : ℝ, u (P₀ + s • unitInteriorNormal P P₀) = nSlope * s + u P₀ := by
    intro s; dsimp only [u, nSlope]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have huN_vec :
      cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid =
        fun i : Fin (R + 1) ↦
          nSlope * (normalLineMeshStart xBar yBar hx hy P P₀ i₀ +
            (i.1 : ℝ) * normalLineMeshStep hx hy P P₀) + u P₀ := by
    ext i; rw [huN_eq i, normalLineMeshNode_def, hu_on_line, normalLineMeshParam_def]
  have huP_eq :
      normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
          (cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid) =
        fun i : Fin R ↦ nSlope * (((i.1 + 1 : ℕ) : ℝ) * Δs) + u P₀ := by
    ext i
    rw [normalLineResampleValues, huN_vec, hRes _ _ hΔN nSlope (u P₀)]
  have huBC_vec :
      dirichletStencilValues (u P₀)
          (normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
            (cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀ uGrid)) =
        fun j : Fin (R + 1) ↦ nSlope * (0 + (j.1 : ℝ) * Δs) + u P₀ := by
    ext j; rw [huP_eq]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [dirichletStencilValues_def]
    · simp [dirichletStencilValues_def]
  have huP_ghost : u P = nSlope * (-‖P - P₀‖) + u P₀ := by
    nth_rw 1 [(ghostPoint_on_normalLine hne).1]
    exact hu_on_line (-‖P - P₀‖)
  refine ⟨?_, ?_⟩
  · rw [cartesianBoundaryExtrapolation_eq_selectBoundaryExtrapolation,
      selectBoundaryExtrapolation_some, huBC_vec, hDir 0 Δs hΔs nSlope (u P₀) (-‖P - P₀‖),
      huP_ghost]
  · rw [cartesianBoundaryExtrapolation_eq_selectBoundaryExtrapolation,
      selectBoundaryExtrapolation_none, huN_vec, hOut _ _ hΔN nSlope (u P₀) (-‖P - P₀‖),
      huP_ghost]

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
    unitOutwardNormal P₀ P = ‖P - P₀‖⁻¹ • (P - P₀) := by
  unfold unitOutwardNormal; rfl

theorem perpVec2D_def (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w = !₂[-w 1, w 0] := by
  unfold perpVec2D; rfl

theorem unitTangent_def (P₀ P : EuclideanSpace ℝ (Fin 2)) :
    unitTangent P₀ P = perpVec2D (unitOutwardNormal P₀ P) := by
  unfold unitTangent; rfl

theorem tangentialVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    tangentialVel P₀ P v = inner ℝ v (unitTangent P₀ P) := by
  unfold tangentialVel; rfl

theorem normalVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    normalVel P₀ P v = inner ℝ v (unitOutwardNormal P₀ P) := by
  unfold normalVel; rfl

theorem reconstructReflectingVel_def (P₀ P : EuclideanSpace ℝ (Fin 2)) (vt vn : ℝ) :
    reconstructReflectingVel P₀ P vt vn =
      vt • unitTangent P₀ P + vn • unitOutwardNormal P₀ P := by
  unfold reconstructReflectingVel; rfl

theorem reflectingGhostVel_def (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVel R extrapTangential extrapNormal P₀ P vN vP =
      reconstructReflectingVel P₀ P
        (extrapTangential (fun i ↦ tangentialVel P₀ P (vN i)))
        (extrapNormal (Fin.cons 0 (fun i ↦ normalVel P₀ P (vP i)))) := by
  unfold reflectingGhostVel; rfl

theorem reflectingGhostVelOfFrame_def (R : ℕ)
    (extrapTangential extrapNormal : (Fin (R + 1) → ℝ) → ℝ)
    (tVec nVec : EuclideanSpace ℝ (Fin 2))
    (vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2))
    (vP : Fin R → EuclideanSpace ℝ (Fin 2)) :
    reflectingGhostVelOfFrame R extrapTangential extrapNormal tVec nVec vN vP =
      extrapTangential (fun i ↦ inner ℝ (vN i) tVec) • tVec +
        extrapNormal (Fin.cons 0 (fun i ↦ inner ℝ (vP i) nVec)) • nVec := by
  unfold reflectingGhostVelOfFrame; rfl

theorem mirrorReflectVel_def (P₀ P v : EuclideanSpace ℝ (Fin 2)) :
    mirrorReflectVel P₀ P v =
      reconstructReflectingVel P₀ P (tangentialVel P₀ P v) (-normalVel P₀ P v) := by
  unfold mirrorReflectVel; rfl

@[simp, grind =] theorem perpVec2D_zero (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w 0 = -w 1 := by
  unfold perpVec2D; rfl

@[simp, grind =] theorem perpVec2D_one (w : EuclideanSpace ℝ (Fin 2)) : perpVec2D w 1 = w 0 := by
  unfold perpVec2D; rfl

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
          (fun i ↦ normalVel P₀ P (vN i)) (fun i ↦ normalVel P₀ P (vP i))) := by
  unfold reflectingGhostVel selectBoundaryExtrapolation dirichletStencilValues; rfl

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

/-- Full Section 2.2 Steps 1–3 reflecting slip-wall ghost-cell velocity reconstruction from 2D
Cartesian computational-domain grid patch velocities
`vGrid : Fin (R + 1) → Fin (R + 1) → EuclideanSpace ℝ (Fin 2)`. -/
def cartesianReflectingGhostVel (R : ℕ)
    (extrapLine extrapResample extrapTangential extrapNormal :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P₀ P : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (Δs : ℝ) (vGrid : Fin (R + 1) → Fin (R + 1) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦
    !₂[cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
        (fun a b ↦ vGrid a b 0) i,
      cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
        (fun a b ↦ vGrid a b 1) i]
  let vP : Fin R → EuclideanSpace ℝ (Fin 2) := fun i ↦
    !₂[normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
        (fun a ↦ vN a 0) i,
      normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
        (fun a ↦ vN a 1) i]
  reflectingGhostVel R
    (fun w ↦ extrapTangential (normalLineMeshStart xBar yBar hx hy P P₀ i₀)
      (normalLineMeshStep hx hy P P₀) w (-‖P - P₀‖))
    (fun w ↦ extrapNormal 0 Δs w (-‖P - P₀‖))
    P₀ P vN vP

theorem cartesianReflectingGhostVel_def (R : ℕ)
    (extrapLine extrapResample extrapTangential extrapNormal :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ)
    (xBar yBar hx hy : ℝ) (P₀ P : EuclideanSpace ℝ (Fin 2)) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    (Δs : ℝ) (vGrid : Fin (R + 1) → Fin (R + 1) → EuclideanSpace ℝ (Fin 2)) :
    cartesianReflectingGhostVel R extrapLine extrapResample extrapTangential extrapNormal
        xBar yBar hx hy P₀ P i₀ j₀ Δs vGrid =
      let vN : Fin (R + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦
        !₂[cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
            (fun a b ↦ vGrid a b 0) i,
          cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
            (fun a b ↦ vGrid a b 1) i]
      let vP : Fin R → EuclideanSpace ℝ (Fin 2) := fun i ↦
        !₂[normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
            (fun a ↦ vN a 0) i,
          normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
            (fun a ↦ vN a 1) i]
      reflectingGhostVel R
        (fun w ↦ extrapTangential (normalLineMeshStart xBar yBar hx hy P P₀ i₀)
          (normalLineMeshStep hx hy P P₀) w (-‖P - P₀‖))
        (fun w ↦ extrapNormal 0 Δs w (-‖P - P₀‖))
        P₀ P vN vP := by
  unfold cartesianReflectingGhostVel; rfl

/-- Constant wall-tangent velocity reproduction of `cartesianReflectingGhostVel`: starting from a
constant grid patch `vGrid i j = v` with `normalVel P₀ P v = 0`, the full Steps 1–3 pipeline
recovers `v` identically. -/
theorem cartesianReflectingGhostVel_const_tangent (R : ℕ)
    {extrapLine extrapResample extrapTangential extrapNormal :
      ℝ → ℝ → (Fin (R + 1) → ℝ) → ℝ → ℝ}
    (hLine : ∀ x₀ h, 0 < h → ∀ c xStar, extrapLine x₀ h (fun _ ↦ c) xStar = c)
    (hRes : ∀ x₀ h, 0 < h → ∀ c xStar, extrapResample x₀ h (fun _ ↦ c) xStar = c)
    (hTan : ∀ x₀ h, 0 < h → ∀ c xStar, extrapTangential x₀ h (fun _ ↦ c) xStar = c)
    (hNorm : ∀ x₀ h, 0 < h → ∀ c xStar, extrapNormal x₀ h (fun _ ↦ c) xStar = c)
    (xBar yBar : ℝ) {hx hy Δs : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hΔs : 0 < Δs)
    {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) (i₀ : ℤ) (j₀ : Fin (R + 1) → ℤ)
    {v : EuclideanSpace ℝ (Fin 2)} (hvn : normalVel P₀ P v = 0) :
    cartesianReflectingGhostVel R extrapLine extrapResample extrapTangential extrapNormal
        xBar yBar hx hy P₀ P i₀ j₀ Δs (fun _ _ ↦ v) = v := by
  have hΔN : 0 < normalLineMeshStep hx hy P P₀ := normalLineMeshStep_pos hhx hhy hne
  have hv2 : !₂[v 0, v 1] = v := by ext α; fin_cases α <;> rfl
  have hN0 : cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
      (fun _ _ ↦ v 0) = fun _ ↦ v 0 := by
    ext i; dsimp only [cartesianGridToNormalValues]; split_ifs
    · exact hLine _ hy hhy _ _
    · exact hLine _ hx hhx _ _
  have hN1 : cartesianGridToNormalValues R extrapLine xBar yBar hx hy P P₀ i₀ j₀
      (fun _ _ ↦ v 1) = fun _ ↦ v 1 := by
    ext i; dsimp only [cartesianGridToNormalValues]; split_ifs
    · exact hLine _ hy hhy _ _
    · exact hLine _ hx hhx _ _
  have hP0 : normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
      (fun _ ↦ (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) 0) = fun _ ↦ v 0 := by
    ext i; exact hRes _ _ hΔN _ _
  have hP1 : normalLineResampleValues R extrapResample xBar yBar hx hy P P₀ i₀ Δs
      (fun _ ↦ (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) 1) = fun _ ↦ v 1 := by
    ext i; exact hRes _ _ hΔN _ _
  rw [cartesianReflectingGhostVel_def, hN0, hN1]
  simp only [hP0, hP1, hv2, reflectingGhostVel_def]
  have hcons0 : Fin.cons (α := fun _ : Fin (R + 1) ↦ ℝ) (0 : ℝ) (fun _ : Fin R ↦ normalVel P₀ P v) =
      fun _ ↦ 0 := by
    ext j; exact Fin.cases rfl (fun _ ↦ hvn) j
  rw [hcons0, hTan _ _ hΔN (tangentialVel P₀ P v) (-‖P - P₀‖), hNorm 0 Δs hΔs 0 (-‖P - P₀‖),
    ← hvn, reconstructReflectingVel_components hne v]

end EulerReflectingBC

end Papers.arxiv_2501_17590
