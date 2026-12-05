module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Driven Turbulent Channel Flow, Q-Criterion Vortex Identification, and Observer Losses

This module formalizes the three-dimensional incompressible channel-flow partial differential
equation, blowing/suction wall actuation and no-slip boundary conditions, Reynolds numbers and
drag-reduction metrics, the $Q$-criterion for coherent vortex identification (including exact wall
boundary formulas and canonical shear, rotational, and strain witnesses), and the supervised $L^2$
data loss and physics-informed Navier–Stokes residual loss from `arXiv:2510.03360v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_03360.Vec3`, `Papers.arxiv_2510_03360.WallTorus`,
  `Papers.arxiv_2510_03360.ChannelDomain`, `Papers.arxiv_2510_03360.minimalChannelDims`,
  `Papers.arxiv_2510_03360.fullChannelDims`, `Papers.arxiv_2510_03360.frictionReynolds`,
  `Papers.arxiv_2510_03360.bulkReynolds`, `Papers.arxiv_2510_03360.dragReductionRate`.
* `Papers.arxiv_2510_03360.IsDrivenChannelNavierStokesOn`,
  `Papers.arxiv_2510_03360.isDrivenChannelNavierStokesOn_iff_isClassicalNavierStokesOn`,
  `Papers.arxiv_2510_03360.IsWallActuationAt`,
  `Papers.arxiv_2510_03360.IsNoSlipNoPenetrationAt`,
  `Papers.arxiv_2510_03360.poiseuilleVelocity`,
  `Papers.arxiv_2510_03360.isDrivenChannelNavierStokesOn_poiseuille`.
* `Papers.arxiv_2510_03360.velocityGradMatrix`, `Papers.arxiv_2510_03360.strainTensor`,
  `Papers.arxiv_2510_03360.vorticityTensor`, `Papers.arxiv_2510_03360.frobeniusNormSq`,
  `Papers.arxiv_2510_03360.qCriterion`, `Papers.arxiv_2510_03360.qCriterion_at_actuated_wall`,
  `Papers.arxiv_2510_03360.qCriterion_eq_zero_at_noSlipNoPenetration_wall`,
  `Papers.arxiv_2510_03360.rigidRotationVel`, `Papers.arxiv_2510_03360.planarStrainVel`.
* `Papers.arxiv_2510_03360.dataLoss`, `Papers.arxiv_2510_03360.pdeResidualR`,
  `Papers.arxiv_2510_03360.pointwisePdeLoss`, `Papers.arxiv_2510_03360.integratedPdeLoss`,
  `Papers.arxiv_2510_03360.isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero`.

## Source correspondence

- Specification files: `texts/1_main.tex` and
  `texts/3_method.tex` (`arXiv:2510.03360v1`).
- Problem setting: `Vec3`,
  `WallTorus`, `ChannelDomain`, `minimalChannelDims`, `fullChannelDims`, `frictionReynolds`,
  `bulkReynolds`, `dragReductionRate`, `IsDrivenChannelNavierStokesOn`, `IsWallActuationAt`,
  `IsNoSlipNoPenetrationAt`, `poiseuilleVelocity`.
- Vortex $Q$-criterion: `velocityGradMatrix`, `strainTensor`,
  `vorticityTensor`, `frobeniusNormSq`, `qCriterion`, `qCriterion_eq_neg_half_trace_sq`,
  `qCriterion_at_actuated_wall`, `qCriterion_eq_zero_at_noSlipNoPenetration_wall`.
- Data and PDE losses:
  `dataLoss`, `pdeResidualR`, `pointwisePdeLoss`, `integratedPdeLoss`,
  `isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero`, `pointwisePdeLoss_poiseuille`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open InnerProductSpace Laplacian MeasureTheory Set
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Canonical 3D fluid carriers, Reynolds numbers, drag reduction, and channel PDE -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ (`0` streamwise $x$, `1` wall-normal $y$,
`2` spanwise $z$). -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Periodic streamwise–spanwise wall torus $(\mathbb{R} / L_x \mathbb{Z}) \times
(\mathbb{R} / L_z \mathbb{Z})$. -/
abbrev WallTorus (Lx Lz : ℝ) : Type := AddCircle Lx × AddCircle Lz

/-- Three-dimensional channel domain with streamwise period $L_x$, wall-normal interval
$[0, 2\delta]$, and spanwise period $L_z$. -/
abbrev ChannelDomain (Lx δ Lz : ℝ) : Type :=
  AddCircle Lx × Set.Icc (0 : ℝ) (2 * δ) × AddCircle Lz

/-- Box dimensions $(1.77\delta, 2\delta, 0.89\delta)$ of the minimal channel domain. -/
def minimalChannelDims (δ : ℝ) : ℝ × ℝ × ℝ := (1.77 * δ, 2 * δ, 0.89 * δ)

theorem minimalChannelDims_def :
    minimalChannelDims = fun δ ↦ (1.77 * δ, 2 * δ, 0.89 * δ) := by rfl

@[simp, grind =]
theorem minimalChannelDims_apply (δ : ℝ) :
    minimalChannelDims δ = (1.77 * δ, 2 * δ, 0.89 * δ) := by rfl

/-- Box dimensions $(2\pi\delta, 2\delta, \pi\delta)$ of the full channel domain. -/
def fullChannelDims (δ : ℝ) : ℝ × ℝ × ℝ := (2 * Real.pi * δ, 2 * δ, Real.pi * δ)

theorem fullChannelDims_def :
    fullChannelDims = fun δ ↦ (2 * Real.pi * δ, 2 * δ, Real.pi * δ) := by rfl

@[simp, grind =]
theorem fullChannelDims_apply (δ : ℝ) :
    fullChannelDims δ = (2 * Real.pi * δ, 2 * δ, Real.pi * δ) := by rfl

/-- Friction Reynolds number $\mathrm{Re}_\tau = u_{\tau_0} \delta / \nu$. -/
def frictionReynolds (u_tau0 δ ν : ℝ) : ℝ := u_tau0 * δ / ν

theorem frictionReynolds_def : frictionReynolds = fun u_tau0 δ ν ↦ u_tau0 * δ / ν := by rfl

@[simp, grind =]
theorem frictionReynolds_apply (u_tau0 δ ν : ℝ) :
    frictionReynolds u_tau0 δ ν = u_tau0 * δ / ν := by rfl

/-- Positivity of the friction Reynolds number when $u_{\tau_0}, \delta, \nu > 0$. -/
theorem frictionReynolds_pos {u_tau0 δ ν : ℝ} (hu : 0 < u_tau0) (hδ : 0 < δ) (hν : 0 < ν) :
    0 < frictionReynolds u_tau0 δ ν :=
  div_pos (mul_pos hu hδ) hν

/-- Bulk Reynolds number $\mathrm{Re}_b = u_b \delta / \nu$. -/
def bulkReynolds (u_b δ ν : ℝ) : ℝ := u_b * δ / ν

theorem bulkReynolds_def : bulkReynolds = fun u_b δ ν ↦ u_b * δ / ν := by rfl

@[simp, grind =]
theorem bulkReynolds_apply (u_b δ ν : ℝ) : bulkReynolds u_b δ ν = u_b * δ / ν := by rfl

/-- Positivity of the bulk Reynolds number when $u_b, \delta, \nu > 0$. -/
theorem bulkReynolds_pos {u_b δ ν : ℝ} (hu : 0 < u_b) (hδ : 0 < δ) (hν : 0 < ν) :
    0 < bulkReynolds u_b δ ν :=
  div_pos (mul_pos hu hδ) hν

/-- Drag reduction rate $\mathrm{DR} = (g_0 - g_T) / g_0$ from initial and terminal mean driving
pressure gradients $g_0$ and $g_T$. -/
def dragReductionRate (g0 gT : ℝ) : ℝ := (g0 - gT) / g0

theorem dragReductionRate_def : dragReductionRate = fun g0 gT ↦ (g0 - gT) / g0 := by rfl

@[simp, grind =]
theorem dragReductionRate_apply (g0 gT : ℝ) : dragReductionRate g0 gT = (g0 - gT) / g0 := by rfl

/-- Zero drag reduction when $g_T = g_0$. -/
theorem dragReductionRate_self {g0 : ℝ} : dragReductionRate g0 g0 = 0 := by simp

/-- Ratio form $\mathrm{DR} = 1 - g_T / g_0$ for $g_0 \neq 0$. -/
theorem dragReductionRate_eq_one_sub {g0 gT : ℝ} (hg0 : g0 ≠ 0) :
    dragReductionRate g0 gT = 1 - gT / g0 := by
  rw [dragReductionRate_apply, sub_div, div_self hg0]

/-- Positive drag reduction holds if and only if $g_T < g_0$ when $g_0 > 0$. -/
theorem dragReductionRate_pos_iff {g0 gT : ℝ} (hg0 : 0 < g0) :
    0 < dragReductionRate g0 gT ↔ gT < g0 := by
  rw [dragReductionRate_apply, div_pos_iff_of_pos_right hg0, sub_pos]

/-- Strict antitonicity of `dragReductionRate g0` for $g_0 > 0$. -/
theorem dragReductionRate_strictAnti {g0 : ℝ} (hg0 : 0 < g0) :
    StrictAnti (dragReductionRate g0) := fun _ _ hab ↦ by
  simp only [dragReductionRate_apply]
  exact div_lt_div_of_pos_right (sub_lt_sub_left hab g0) hg0

/-- Driven incompressible channel Navier–Stokes system on $I \times \Omega \subseteq \mathbb{R}
\times \mathbb{R}^3$ with density $\rho > 0$, viscosity $\nu$, mean streamwise pressure gradient
$\mathrm{d}P/\mathrm{d}x_1$, velocity $u$, and pressure fluctuation $p$. -/
def IsDrivenChannelNavierStokesOn (ρ ν dPdx1 : ℝ) (I : Set ℝ) (Ω : Set Vec3)
    (u : ℝ × Vec3 → Vec3) (p : ℝ × Vec3 → ℝ) : Prop :=
  0 < ρ ∧ ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
    ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      deriv (fun s ↦ u (s, x)) t +
        TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
        -(ρ⁻¹ * dPdx1) • EuclideanSpace.single 0 1 -
          ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x + ν • Δ (fun y ↦ u (t, y)) x

theorem isDrivenChannelNavierStokesOn_def :
    IsDrivenChannelNavierStokesOn = fun (ρ ν dPdx1 : ℝ) (I : Set ℝ) (Ω : Set Vec3)
        (u : ℝ × Vec3 → Vec3) (p : ℝ × Vec3 → ℝ) ↦
      0 < ρ ∧ ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          deriv (fun s ↦ u (s, x)) t +
            TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
            -(ρ⁻¹ * dPdx1) • EuclideanSpace.single 0 1 -
              ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x + ν • Δ (fun y ↦ u (t, y)) x := by rfl

@[simp, grind =]
theorem isDrivenChannelNavierStokesOn_iff {ρ ν dPdx1 : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    {u : ℝ × Vec3 → Vec3} {p : ℝ × Vec3 → ℝ} :
    IsDrivenChannelNavierStokesOn ρ ν dPdx1 I Ω u p ↔
      0 < ρ ∧ ∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          deriv (fun s ↦ u (s, x)) t +
            TauCeti.PDE.directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x =
            -(ρ⁻¹ * dPdx1) • EuclideanSpace.single 0 1 -
              ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x + ν • Δ (fun y ↦ u (t, y)) x := by rfl

/-- Equivalence between `IsDrivenChannelNavierStokesOn` at density $\rho > 0$ and
`TauCeti.PDE.IsClassicalNavierStokesOn` with constant streamwise body force and kinematic pressure
$\rho^{-1} p$. -/
theorem isDrivenChannelNavierStokesOn_iff_isClassicalNavierStokesOn
    {ρ ν dPdx1 : ℝ} (hρ : 0 < ρ) {I : Set ℝ} {Ω : Set Vec3}
    {u : ℝ × Vec3 → Vec3} {p : ℝ × Vec3 → ℝ} :
    IsDrivenChannelNavierStokesOn ρ ν dPdx1 I Ω u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν
        (fun _ ↦ -(ρ⁻¹ * dPdx1) • EuclideanSpace.single 0 1) I Ω u (fun z ↦ ρ⁻¹ * p z) := by
  rw [isDrivenChannelNavierStokesOn_iff, TauCeti.PDE.isClassicalNavierStokesOn_iff,
    and_iff_right hρ]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hdiff : DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ↔
      DifferentiableOn ℝ (fun x ↦ ρ⁻¹ * p (t, x)) Ω :=
    ⟨fun hp ↦ hp.const_mul ρ⁻¹, fun hq ↦ by
      simpa [mul_inv_cancel_left₀ hρ.ne'] using hq.const_mul ρ⟩
  refine and_congr hdiff (forall₂_congr fun x _ ↦ and_congr_right fun _ ↦ ?_)
  have hgrad : ∇ (fun y ↦ ρ⁻¹ * p (t, y)) x = ρ⁻¹ • ∇ (fun y ↦ p (t, y)) x := by
    change ∇ (ρ⁻¹ • fun y ↦ p (t, y)) x = _
    simpa using TauCeti.gradient_const_smul (𝕜 := ℝ) (f := fun y ↦ p (t, y)) (x := x) ρ⁻¹
  rw [hgrad]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩

/-- Wall actuation condition on $y = y_{\mathrm{wall}}$: tangential no-slip ($u_0 = u_2 = 0$) and
wall-normal blowing/suction $u_1 = \varphi(x, z)$. -/
def IsWallActuationAt (y_wall : ℝ) (φ : ℝ × ℝ → ℝ) (v : Vec3 → Vec3) : Prop :=
  ∀ x z : ℝ, v (WithLp.toLp 2 ![x, y_wall, z]) = WithLp.toLp 2 ![0, φ (x, z), 0]

theorem isWallActuationAt_def :
    IsWallActuationAt = fun y_wall φ v ↦
      ∀ x z : ℝ, v (WithLp.toLp 2 ![x, y_wall, z]) = WithLp.toLp 2 ![0, φ (x, z), 0] := by rfl

@[simp, grind =]
theorem isWallActuationAt_iff {y_wall : ℝ} {φ : ℝ × ℝ → ℝ} {v : Vec3 → Vec3} :
    IsWallActuationAt y_wall φ v ↔
      ∀ x z : ℝ, v (WithLp.toLp 2 ![x, y_wall, z]) = WithLp.toLp 2 ![0, φ (x, z), 0] := by rfl

/-- Uncontrolled no-slip and no-penetration wall condition ($\varphi = 0$) on
$y = y_{\mathrm{wall}}$. -/
def IsNoSlipNoPenetrationAt (y_wall : ℝ) (v : Vec3 → Vec3) : Prop := IsWallActuationAt y_wall 0 v

theorem isNoSlipNoPenetrationAt_def :
    IsNoSlipNoPenetrationAt = fun y_wall v ↦ IsWallActuationAt y_wall 0 v := by rfl

@[simp, grind =]
theorem isNoSlipNoPenetrationAt_iff {y_wall : ℝ} {v : Vec3 → Vec3} :
    IsNoSlipNoPenetrationAt y_wall v ↔ IsWallActuationAt y_wall 0 v := by rfl

/-- Characterization of `IsNoSlipNoPenetrationAt` as vanishing full velocity along the wall. -/
theorem isNoSlipNoPenetrationAt_iff_eq_zero {y_wall : ℝ} {v : Vec3 → Vec3} :
    IsNoSlipNoPenetrationAt y_wall v ↔ ∀ x z : ℝ, v (WithLp.toLp 2 ![x, y_wall, z]) = 0 := by
  rw [isNoSlipNoPenetrationAt_iff, isWallActuationAt_iff]
  refine forall₂_congr fun x z ↦ ?_
  have hz : (WithLp.toLp 2 ![0, (0 : ℝ × ℝ → ℝ) (x, z), 0] : Vec3) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [hz]

/-- Laminar Poiseuille channel velocity profile
$u(x, y, z) = \bigl(\frac{g_{\mathrm{mean}}}{2\rho\nu}\,y(2\delta - y), 0, 0\bigr)$. -/
def poiseuilleVelocity (ρ ν g_mean δ : ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![(g_mean / (2 * ρ * ν)) * x 1 * (2 * δ - x 1), 0, 0]

theorem poiseuilleVelocity_def :
    poiseuilleVelocity = fun ρ ν g_mean δ x ↦
      WithLp.toLp 2 ![(g_mean / (2 * ρ * ν)) * x 1 * (2 * δ - x 1), 0, 0] := by rfl

@[simp, grind =]
theorem poiseuilleVelocity_apply (ρ ν g_mean δ : ℝ) (x : Vec3) :
    poiseuilleVelocity ρ ν g_mean δ x =
      WithLp.toLp 2 ![(g_mean / (2 * ρ * ν)) * x 1 * (2 * δ - x 1), 0, 0] := by rfl

private lemma poiseuilleVelocity_eq_smul_single (ρ ν g_mean δ : ℝ) (x : Vec3) :
    poiseuilleVelocity ρ ν g_mean δ x =
      ((g_mean / (2 * ρ * ν)) * x 1 * (2 * δ - x 1)) •
        (EuclideanSpace.single 0 (1 : ℝ) : Vec3) := by
  ext i; fin_cases i <;> simp [poiseuilleVelocity_apply]

private lemma hasFDerivAt_poiseuilleVelocity (ρ ν g_mean δ : ℝ) (x : Vec3) :
    HasFDerivAt (poiseuilleVelocity ρ ν g_mean δ)
      ((((g_mean / (2 * ρ * ν)) * (2 * δ - 2 * x 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) x := by
  rw [funext (poiseuilleVelocity_eq_smul_single ρ ν g_mean δ)]
  let c := g_mean / (2 * ρ * ν)
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c (x 1) := by
    simpa using (hasDerivAt_id (x 1)).const_mul c
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * δ - s) (-1) (x 1) := by
    simpa using (hasDerivAt_id (x 1)).const_sub (2 * δ)
  have hp : HasDerivAt (fun s : ℝ ↦ c * s * (2 * δ - s)) (c * (2 * δ - 2 * x 1)) (x 1) := by
    convert h1.mul h2 using 1; ring
  exact (hp.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

private lemma contDiff_poiseuilleVelocity (ρ ν g_mean δ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (poiseuilleVelocity ρ ν g_mean δ) := by
  rw [funext (poiseuilleVelocity_eq_smul_single ρ ν g_mean δ)]
  have hπ : ContDiff ℝ n (fun y : Vec3 ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  exact ((contDiff_const.mul hπ).mul (contDiff_const.sub hπ)).smul contDiff_const

private lemma laplacian_poiseuilleVelocity (ρ ν g_mean δ : ℝ) (x : Vec3) :
    Δ (poiseuilleVelocity ρ ν g_mean δ) x =
      (-2 * (g_mean / (2 * ρ * ν))) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hfd : fderiv ℝ (poiseuilleVelocity ρ ν g_mean δ) =
      fun y : Vec3 ↦ (((g_mean / (2 * ρ * ν)) * (2 * δ - 2 * y 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight e₀ :=
    funext fun y ↦ (hasFDerivAt_poiseuilleVelocity ρ ν g_mean δ y).fderiv
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (poiseuilleVelocity ρ ν g_mean δ) :=
    contDiff_poiseuilleVelocity ρ ν g_mean δ
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (poiseuilleVelocity ρ ν g_mean δ)) x :=
    ((hcd.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp)) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_fd, Fin.sum_univ_three]
  have hb0 : (fun y : Vec3 ↦ fderiv ℝ (poiseuilleVelocity ρ ν g_mean δ) y (b 0)) = 0 := by
    ext y i; simp [hfd, b, e₀, EuclideanSpace.basisFun_apply]
  have hb2 : (fun y : Vec3 ↦ fderiv ℝ (poiseuilleVelocity ρ ν g_mean δ) y (b 2)) = 0 := by
    ext y i; simp [hfd, b, e₀, EuclideanSpace.basisFun_apply]
  have hb1 : (fun y : Vec3 ↦ fderiv ℝ (poiseuilleVelocity ρ ν g_mean δ) y (b 1)) =
      fun y : Vec3 ↦ ((g_mean / (2 * ρ * ν)) * (2 * δ - 2 * y 1)) • e₀ := by
    ext y i; simp [hfd, b, e₀, EuclideanSpace.basisFun_apply]
  have hlin : HasDerivAt (fun s : ℝ ↦ (g_mean / (2 * ρ * ν)) * (2 * δ - 2 * s))
      (-2 * (g_mean / (2 * ρ * ν))) (x 1) := by
    have hs : HasDerivAt (fun s : ℝ ↦ 2 * δ - 2 * s) (-2) (x 1) := by
      simpa using ((hasDerivAt_id (x 1)).const_mul 2).const_sub (2 * δ)
    convert hs.const_mul (g_mean / (2 * ρ * ν)) using 1; ring
  have hd1 := (hlin.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt).smul_const e₀
  have hd1_eq : fderiv ℝ (fun y : Vec3 ↦ ((g_mean / (2 * ρ * ν)) * (2 * δ - 2 * y 1)) • e₀) x =
      ((-2 * (g_mean / (2 * ρ * ν))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight e₀ :=
    hd1.fderiv
  rw [hb0, hb1, hb2, hd1_eq]
  simp [b, e₀, EuclideanSpace.basisFun_apply]

/-- Stationary Poiseuille flow with $p = 0$ solves `IsDrivenChannelNavierStokesOn` for $\rho > 0$,
$\nu > 0$, and $\mathrm{d}P/\mathrm{d}x_1 = -g_{\mathrm{mean}}$. -/
theorem isDrivenChannelNavierStokesOn_poiseuille {ρ ν g_mean δ : ℝ} (hρ : 0 < ρ) (hν : 0 < ν) :
    IsDrivenChannelNavierStokesOn ρ ν (-g_mean) Set.univ Set.univ
      (fun z ↦ poiseuilleVelocity ρ ν g_mean δ z.2) 0 := by
  refine ⟨hρ, fun t _ ↦ ⟨(contDiff_poiseuilleVelocity ρ ν g_mean δ).contDiffOn, ?_,
    differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const
      (poiseuilleVelocity ρ ν g_mean δ x), ?_⟩⟩⟩
  · refine ⟨((contDiff_poiseuilleVelocity (n := (1 : ℕ)) ρ ν g_mean δ).differentiable
      (by simp)).differentiableOn, fun x _ ↦ ?_⟩
    rw [TauCeti.PDE.pointwiseDiv_apply,
      (hasFDerivAt_poiseuilleVelocity ρ ν g_mean δ x).fderiv,
      ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    simp
  · have hdt : deriv (fun _ : ℝ ↦ poiseuilleVelocity ρ ν g_mean δ x) t = 0 := deriv_const t _
    have hconv : TauCeti.PDE.directionalConvection
        (poiseuilleVelocity ρ ν g_mean δ) (poiseuilleVelocity ρ ν g_mean δ) x = 0 := by
      rw [TauCeti.PDE.directionalConvection_apply,
        (hasFDerivAt_poiseuilleVelocity ρ ν g_mean δ x).fderiv]
      simp [poiseuilleVelocity_apply]
    have hgp : ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := by simp [gradient]
    change deriv (fun _ : ℝ ↦ poiseuilleVelocity ρ ν g_mean δ x) t +
        TauCeti.PDE.directionalConvection (poiseuilleVelocity ρ ν g_mean δ)
          (poiseuilleVelocity ρ ν g_mean δ) x =
        -(ρ⁻¹ * -g_mean) • EuclideanSpace.single 0 (1 : ℝ) -
          ρ⁻¹ • ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x + ν • Δ (poiseuilleVelocity ρ ν g_mean δ) x
    rw [hdt, hconv, hgp, laplacian_poiseuilleVelocity, smul_zero, sub_zero, smul_smul, ← add_smul]
    have hcoeff : -(ρ⁻¹ * -g_mean) + ν * (-2 * (g_mean / (2 * ρ * ν))) = 0 := by
      have hρ0 : ρ ≠ 0 := hρ.ne'
      have hν0 : ν ≠ 0 := hν.ne'
      field_simp; ring
    rw [hcoeff, zero_smul, add_zero]

/-- Laminar Poiseuille velocity satisfies no-slip and no-penetration on the lower wall $y = 0$. -/
theorem isNoSlipNoPenetrationAt_zero_poiseuille (ρ ν g_mean δ : ℝ) :
    IsNoSlipNoPenetrationAt 0 (poiseuilleVelocity ρ ν g_mean δ) := by
  rw [isNoSlipNoPenetrationAt_iff_eq_zero]
  intro x z; ext i; fin_cases i <;> simp [poiseuilleVelocity_apply]

/-- Laminar Poiseuille velocity satisfies no-slip and no-penetration on the upper wall
$y = 2\delta$. -/
theorem isNoSlipNoPenetrationAt_two_mul_poiseuille (ρ ν g_mean δ : ℝ) :
    IsNoSlipNoPenetrationAt (2 * δ) (poiseuilleVelocity ρ ν g_mean δ) := by
  rw [isNoSlipNoPenetrationAt_iff_eq_zero]
  intro x z; ext i; fin_cases i <;> simp [poiseuilleVelocity_apply]

/-! ### 2. Q-criterion for coherent vortex identification and wall boundary behavior -/

/-- Velocity gradient matrix $G_{ij}(x) = \partial u_i / \partial x_j (x)$. -/
def velocityGradMatrix (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i

theorem velocityGradMatrix_def :
    velocityGradMatrix = fun u x ↦
      Matrix.of fun i j ↦ (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i := by rfl

@[simp, grind =]
theorem velocityGradMatrix_apply (u : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    velocityGradMatrix u x i j = (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i := by rfl

/-- Symmetric rate-of-strain tensor $S(x) = \frac{1}{2}(\nabla u(x) + \nabla u(x)^T)$. -/
def strainTensor (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (velocityGradMatrix u x + (velocityGradMatrix u x)ᵀ)

theorem strainTensor_def :
    strainTensor = fun u x ↦
      (1 / 2 : ℝ) • (velocityGradMatrix u x + (velocityGradMatrix u x)ᵀ) := by rfl

@[simp, grind =]
theorem strainTensor_apply (u : Vec3 → Vec3) (x : Vec3) :
    strainTensor u x =
      (1 / 2 : ℝ) • (velocityGradMatrix u x + (velocityGradMatrix u x)ᵀ) := by rfl

/-- Skew-symmetric vorticity tensor $\Omega(x) = \frac{1}{2}(\nabla u(x) - \nabla u(x)^T)$. -/
def vorticityTensor (u : Vec3 → Vec3) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (velocityGradMatrix u x - (velocityGradMatrix u x)ᵀ)

theorem vorticityTensor_def :
    vorticityTensor = fun u x ↦
      (1 / 2 : ℝ) • (velocityGradMatrix u x - (velocityGradMatrix u x)ᵀ) := by rfl

@[simp, grind =]
theorem vorticityTensor_apply (u : Vec3 → Vec3) (x : Vec3) :
    vorticityTensor u x =
      (1 / 2 : ℝ) • (velocityGradMatrix u x - (velocityGradMatrix u x)ᵀ) := by rfl

/-- Squared Frobenius norm $\|M\|_F^2 = \mathrm{tr}(M M^T)$ of a $3 \times 3$ real matrix. -/
def frobeniusNormSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Matrix.trace (M * Mᵀ)

theorem frobeniusNormSq_def : frobeniusNormSq = fun M ↦ Matrix.trace (M * Mᵀ) := by rfl

@[simp, grind =]
theorem frobeniusNormSq_apply (M : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormSq M = Matrix.trace (M * Mᵀ) := by rfl

/-- Nonnegativity of the squared Frobenius norm. -/
theorem frobeniusNormSq_nonneg (M : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_apply, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (M i j)

/-- Hunt $Q$-criterion $Q(x) = \frac{1}{2}(\|\Omega(x)\|_F^2 - \|S(x)\|_F^2)$. -/
def qCriterion (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (frobeniusNormSq (vorticityTensor u x) - frobeniusNormSq (strainTensor u x))

theorem qCriterion_def :
    qCriterion = fun u x ↦
      (1 / 2 : ℝ) *
        (frobeniusNormSq (vorticityTensor u x) - frobeniusNormSq (strainTensor u x)) := by rfl

@[simp, grind =]
theorem qCriterion_apply (u : Vec3 → Vec3) (x : Vec3) :
    qCriterion u x =
      (1 / 2 : ℝ) *
        (frobeniusNormSq (vorticityTensor u x) - frobeniusNormSq (strainTensor u x)) := by rfl

/-- Symmetry of the rate-of-strain tensor: $S(x)^T = S(x)$. -/
theorem strainTensor_transpose (u : Vec3 → Vec3) (x : Vec3) :
    (strainTensor u x)ᵀ = strainTensor u x := by
  ext i j; simp [strainTensor_apply]; ring

/-- Skew-symmetry of the vorticity tensor: $\Omega(x)^T = -\Omega(x)$. -/
theorem vorticityTensor_transpose (u : Vec3 → Vec3) (x : Vec3) :
    (vorticityTensor u x)ᵀ = -vorticityTensor u x := by
  ext i j; simp [vorticityTensor_apply]; ring

/-- Additive decomposition $S(x) + \Omega(x) = \nabla u(x)$. -/
theorem strainTensor_add_vorticityTensor (u : Vec3 → Vec3) (x : Vec3) :
    strainTensor u x + vorticityTensor u x = velocityGradMatrix u x := by
  ext i j; simp [strainTensor_apply, vorticityTensor_apply]; ring

/-- Orthogonal Frobenius norm decomposition $\|\nabla u(x)\|_F^2 = \|S(x)\|_F^2 +
\|\Omega(x)\|_F^2$. -/
theorem frobeniusNormSq_velocityGradMatrix (u : Vec3 → Vec3) (x : Vec3) :
    frobeniusNormSq (velocityGradMatrix u x) =
      frobeniusNormSq (strainTensor u x) + frobeniusNormSq (vorticityTensor u x) := by
  simp only [frobeniusNormSq_apply, strainTensor_apply, vorticityTensor_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Trace-square representation $Q(x) = -\frac{1}{2}\,\mathrm{tr}(\nabla u(x)^2)$. -/
theorem qCriterion_eq_neg_half_trace_sq (u : Vec3 → Vec3) (x : Vec3) :
    qCriterion u x =
      -(1 / 2 : ℝ) * Matrix.trace (velocityGradMatrix u x * velocityGradMatrix u x) := by
  simp only [qCriterion_apply, frobeniusNormSq_apply, strainTensor_apply, vorticityTensor_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- The trace of `velocityGradMatrix u x` equals `TauCeti.PDE.pointwiseDiv u x`. -/
theorem trace_velocityGradMatrix_eq_pointwiseDiv (u : Vec3 → Vec3) (x : Vec3) :
    Matrix.trace (velocityGradMatrix u x) = TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma wall_tangent_deriv {y_wall : ℝ} {φ : ℝ × ℝ → ℝ} {u : Vec3 → Vec3} {x z : ℝ}
    (hwall : IsWallActuationAt y_wall φ u)
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 ![x, y_wall, z]))
    (hφ : DifferentiableAt ℝ φ (x, z)) (j : Fin 3) (d : ℝ × ℝ)
    (hγ : ∀ s : ℝ, WithLp.toLp 2 ![x, y_wall, z] + s • (EuclideanSpace.single j (1 : ℝ) : Vec3) =
      WithLp.toLp 2 ![x + s * d.1, y_wall, z + s * d.2]) :
    fderiv ℝ u (WithLp.toLp 2 ![x, y_wall, z]) (EuclideanSpace.single j (1 : ℝ)) =
      (fderiv ℝ φ (x, z) d) • (EuclideanSpace.single 1 (1 : ℝ) : Vec3) := by
  let x₀ : Vec3 := WithLp.toLp 2 ![x, y_wall, z]
  let e_j : Vec3 := EuclideanSpace.single j (1 : ℝ)
  let e₁ : Vec3 := EuclideanSpace.single 1 (1 : ℝ)
  have hγ_deriv : HasDerivAt (fun s : ℝ ↦ x₀ + s • e_j) e_j 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_j).const_add x₀
  have hu' : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • e_j) := by
    simpa using hu.hasFDerivAt
  have hlhs := hu'.comp_hasDerivAt 0 hγ_deriv
  have hval : (fun s : ℝ ↦ u (x₀ + s • e_j)) = fun s ↦ φ (x + s * d.1, z + s * d.2) • e₁ := by
    ext s i; rw [hγ s, hwall]; fin_cases i <;> simp [e₁]
  have hp1 : HasDerivAt (fun s : ℝ ↦ x + s * d.1) d.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.1).const_add x
  have hp2 : HasDerivAt (fun s : ℝ ↦ z + s * d.2) d.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add z
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (x, z)) (x + (0 : ℝ) * d.1, z + (0 : ℝ) * d.2) := by
    simpa using hφ.hasFDerivAt
  have hrhs : HasDerivAt (fun s : ℝ ↦ u (x₀ + s • e_j)) ((fderiv ℝ φ (x, z) d) • e₁) 0 := by
    rw [hval]; exact (hφ'.comp_hasDerivAt 0 (hp1.prodMk hp2)).smul_const e₁
  exact hlhs.unique hrhs

/-- **Exact $Q$-criterion formula at an actuated wall.** For any incompressible velocity field $u$
satisfying wall actuation $\varphi$ on $y = y_{\mathrm{wall}}$,
$Q(x, y_{\mathrm{wall}}, z) =
-(\partial_y u_0\,\partial_x \varphi + \partial_y u_2\,\partial_z \varphi)$. -/
theorem qCriterion_at_actuated_wall {y_wall : ℝ} {φ : ℝ × ℝ → ℝ} {u : Vec3 → Vec3} {x z : ℝ}
    (hwall : IsWallActuationAt y_wall φ u)
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 ![x, y_wall, z]))
    (hφ : DifferentiableAt ℝ φ (x, z))
    (hdiv : TauCeti.PDE.pointwiseDiv u (WithLp.toLp 2 ![x, y_wall, z]) = 0) :
    qCriterion u (WithLp.toLp 2 ![x, y_wall, z]) =
      -(velocityGradMatrix u (WithLp.toLp 2 ![x, y_wall, z]) 0 1 * fderiv ℝ φ (x, z) (1, 0) +
        velocityGradMatrix u (WithLp.toLp 2 ![x, y_wall, z]) 2 1 * fderiv ℝ φ (x, z) (0, 1)) := by
  set x₀ : Vec3 := WithLp.toLp 2 ![x, y_wall, z]
  have hc0 := wall_tangent_deriv hwall hu hφ 0 (1, 0) fun s ↦ by
    ext i; fin_cases i <;> simp
  have hc2 := wall_tangent_deriv hwall hu hφ 2 (0, 1) fun s ↦ by
    ext i; fin_cases i <;> simp
  have hg00 : velocityGradMatrix u x₀ 0 0 = 0 := by simp [velocityGradMatrix_apply, x₀, hc0]
  have hg10 : velocityGradMatrix u x₀ 1 0 = fderiv ℝ φ (x, z) (1, 0) := by
    simp [velocityGradMatrix_apply, x₀, hc0]
  have hg20 : velocityGradMatrix u x₀ 2 0 = 0 := by simp [velocityGradMatrix_apply, x₀, hc0]
  have hg02 : velocityGradMatrix u x₀ 0 2 = 0 := by simp [velocityGradMatrix_apply, x₀, hc2]
  have hg12 : velocityGradMatrix u x₀ 1 2 = fderiv ℝ φ (x, z) (0, 1) := by
    simp [velocityGradMatrix_apply, x₀, hc2]
  have hg22 : velocityGradMatrix u x₀ 2 2 = 0 := by simp [velocityGradMatrix_apply, x₀, hc2]
  have htr : Matrix.trace (velocityGradMatrix u x₀) = 0 := by
    rw [trace_velocityGradMatrix_eq_pointwiseDiv, hdiv]
  have hg11 : velocityGradMatrix u x₀ 1 1 = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hg00, hg22, zero_add,
      add_zero] at htr
    exact htr
  rw [qCriterion_eq_neg_half_trace_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    hg00, hg10, hg20, hg11, hg02, hg12, hg22]
  ring

/-- Uniform (spatially constant) wall blowing/suction $\varphi \equiv c$ yields $Q = 0$ along an
incompressible wall. -/
theorem qCriterion_eq_zero_at_const_actuated_wall {y_wall c : ℝ} {u : Vec3 → Vec3} {x z : ℝ}
    (hwall : IsWallActuationAt y_wall (fun _ ↦ c) u)
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 ![x, y_wall, z]))
    (hdiv : TauCeti.PDE.pointwiseDiv u (WithLp.toLp 2 ![x, y_wall, z]) = 0) :
    qCriterion u (WithLp.toLp 2 ![x, y_wall, z]) = 0 := by
  rw [qCriterion_at_actuated_wall hwall hu (differentiableAt_const c) hdiv]
  simp

/-- **Vanishing of the $Q$-criterion at a no-slip, no-penetration wall.** -/
theorem qCriterion_eq_zero_at_noSlipNoPenetration_wall {y_wall : ℝ} {u : Vec3 → Vec3} {x z : ℝ}
    (hwall : IsNoSlipNoPenetrationAt y_wall u)
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 ![x, y_wall, z]))
    (hdiv : TauCeti.PDE.pointwiseDiv u (WithLp.toLp 2 ![x, y_wall, z]) = 0) :
    qCriterion u (WithLp.toLp 2 ![x, y_wall, z]) = 0 :=
  qCriterion_eq_zero_at_const_actuated_wall hwall hu hdiv

/-- Laminar Poiseuille channel flow has $Q = 0$ everywhere due to shear–vorticity balance. -/
theorem qCriterion_poiseuilleVelocity (ρ ν g_mean δ : ℝ) (x : Vec3) :
    qCriterion (poiseuilleVelocity ρ ν g_mean δ) x = 0 := by
  rw [qCriterion_eq_neg_half_trace_sq]
  have hfd := (hasFDerivAt_poiseuilleVelocity ρ ν g_mean δ x).fderiv
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    velocityGradMatrix_apply, hfd]

/-- Rigid-body planar rotation velocity $u(x_0, x_1, x_2) = (-\omega x_1, \omega x_0, 0)$. -/
def rigidRotationVel (ω : ℝ) (x : Vec3) : Vec3 := WithLp.toLp 2 ![-ω * x 1, ω * x 0, 0]

theorem rigidRotationVel_def :
    rigidRotationVel = fun ω x ↦ WithLp.toLp 2 ![-ω * x 1, ω * x 0, 0] := by rfl

@[simp, grind =]
theorem rigidRotationVel_apply (ω : ℝ) (x : Vec3) :
    rigidRotationVel ω x = WithLp.toLp 2 ![-ω * x 1, ω * x 0, 0] := by rfl

/-- Exact $Q$-criterion $Q(x) = \omega^2$ of rigid-body rotation on $\mathbb{R}^3$. -/
theorem qCriterion_rigidRotationVel (ω : ℝ) (x : Vec3) :
    qCriterion (rigidRotationVel ω) x = ω ^ 2 := by
  let L : Vec3 →L[ℝ] Vec3 :=
    ((-ω) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (ω • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hfun : rigidRotationVel ω = ⇑L := by
    ext y i; fin_cases i <;> simp [rigidRotationVel_apply, L]
  rw [qCriterion_eq_neg_half_trace_sq, hfun]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    velocityGradMatrix_apply, L.fderiv]
  simp [L]
  ring

/-- Nonzero angular speed $\omega \neq 0$ produces strictly positive $Q = \omega^2 > 0$. -/
theorem qCriterion_rigidRotationVel_pos {ω : ℝ} (hω : ω ≠ 0) (x : Vec3) :
    0 < qCriterion (rigidRotationVel ω) x := by
  rw [qCriterion_rigidRotationVel]; exact sq_pos_of_ne_zero hω

/-- Planar stagnation-strain velocity $u(x_0, x_1, x_2) = (\alpha x_0, -\alpha x_1, 0)$. -/
def planarStrainVel (α : ℝ) (x : Vec3) : Vec3 := WithLp.toLp 2 ![α * x 0, -α * x 1, 0]

theorem planarStrainVel_def :
    planarStrainVel = fun α x ↦ WithLp.toLp 2 ![α * x 0, -α * x 1, 0] := by rfl

@[simp, grind =]
theorem planarStrainVel_apply (α : ℝ) (x : Vec3) :
    planarStrainVel α x = WithLp.toLp 2 ![α * x 0, -α * x 1, 0] := by rfl

/-- Exact $Q$-criterion $Q(x) = -\alpha^2$ of planar stagnation strain on $\mathbb{R}^3$. -/
theorem qCriterion_planarStrainVel (α : ℝ) (x : Vec3) :
    qCriterion (planarStrainVel α) x = -α ^ 2 := by
  let L : Vec3 →L[ℝ] Vec3 :=
    (α • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    ((-α) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hfun : planarStrainVel α = ⇑L := by
    ext y i; fin_cases i <;> simp [planarStrainVel_apply, L]
  rw [qCriterion_eq_neg_half_trace_sq, hfun]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    velocityGradMatrix_apply, L.fderiv]
  simp [L]
  ring

/-- Nonzero strain rate $\alpha \neq 0$ produces strictly negative $Q = -\alpha^2 < 0$. -/
theorem qCriterion_planarStrainVel_neg {α : ℝ} (hα : α ≠ 0) (x : Vec3) :
    qCriterion (planarStrainVel α) x < 0 := by
  rw [qCriterion_planarStrainVel]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hα)

/-! ### 3. Supervised data loss and physics-informed Navier–Stokes residual loss -/

/-- Root-mean-square normalized $L^2$ observer data loss
$L_{\mathrm{data}} = \int_\Omega \bigl(\frac{u_{\mathrm{gt}}(x) - u(x)}{\bar{u}(x)}\bigr)^2 \,
\mathrm{d}\mu(x)$. -/
def dataLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u_gt u u_rms : Ω → ℝ) : ℝ :=
  ∫ x, ((u_gt x - u x) / u_rms x) ^ 2 ∂μ

theorem dataLoss_def {Ω : Type*} [MeasurableSpace Ω] :
    dataLoss (Ω := Ω) = fun μ u_gt u u_rms ↦ ∫ x, ((u_gt x - u x) / u_rms x) ^ 2 ∂μ := by rfl

@[simp, grind =]
theorem dataLoss_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u_gt u u_rms : Ω → ℝ) :
    dataLoss μ u_gt u u_rms = ∫ x, ((u_gt x - u x) / u_rms x) ^ 2 ∂μ := by rfl

/-- Nonnegativity of the observer data loss. -/
theorem dataLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u_gt u u_rms : Ω → ℝ) :
    0 ≤ dataLoss μ u_gt u u_rms :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Zero data loss when predicted and ground-truth fields coincide. -/
theorem dataLoss_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u u_rms : Ω → ℝ) :
    dataLoss μ u u u_rms = 0 := by simp

/-- Under integrability and $\mu$-almost-everywhere positive scale $\bar{u} > 0$, `dataLoss`
vanishes if and only if $u = u_{\mathrm{gt}}$ $\mu$-almost everywhere. -/
theorem dataLoss_eq_zero_iff_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u_gt u u_rms : Ω → ℝ} (hint : Integrable (fun x ↦ ((u_gt x - u x) / u_rms x) ^ 2) μ)
    (hrms : ∀ᵐ x ∂μ, 0 < u_rms x) :
    dataLoss μ u_gt u u_rms = 0 ↔ u =ᵐ[μ] u_gt := by
  rw [dataLoss_apply,
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · filter_upwards [h0, hrms] with x hx hpos
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hx)).resolve_right
      hpos.ne')).symm
  · filter_upwards [heq] with x hx; simp [hx]

/-- Non-dimensionalized spatial Navier–Stokes right-hand-side operator
$R(u, p)(x) = -(u \cdot \nabla) u(x) - (\mathrm{d}P/\mathrm{d}x_1) e_0 - \nabla p(x) +
\mathrm{Re}_\tau^{-1} \Delta u(x)$. -/
def pdeResidualR (dPdx1 Re_tau : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  -TauCeti.PDE.directionalConvection u u x - dPdx1 • EuclideanSpace.single 0 (1 : ℝ) -
    ∇ p x + Re_tau⁻¹ • Δ u x

theorem pdeResidualR_def :
    pdeResidualR = fun (dPdx1 Re_tau : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) ↦
      -TauCeti.PDE.directionalConvection u u x - dPdx1 • EuclideanSpace.single 0 (1 : ℝ) -
        ∇ p x + Re_tau⁻¹ • Δ u x := by rfl

/-- Vector evaluation formula for `pdeResidualR`. -/
theorem pdeResidualR_eq (dPdx1 Re_tau : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) :
    pdeResidualR dPdx1 Re_tau u p x =
      -TauCeti.PDE.directionalConvection u u x - dPdx1 • EuclideanSpace.single 0 (1 : ℝ) -
        ∇ p x + Re_tau⁻¹ • Δ u x := by rfl

/-- Coordinate evaluation of $R(u, p)_i(x)$:
$- \sum_j u_j(x)\,\partial_j u_i(x) - (\mathrm{d}P/\mathrm{d}x_1)\delta_{0 i} - \partial_i p(x) +
\mathrm{Re}_\tau^{-1} (\Delta u(x))_i$. -/
@[simp, grind =]
theorem pdeResidualR_apply (dPdx1 Re_tau : ℝ) (u : Vec3 → Vec3) (p : Vec3 → ℝ)
    (x : Vec3) (i : Fin 3) :
    pdeResidualR dPdx1 Re_tau u p x i =
      -∑ j : Fin 3, u x j * velocityGradMatrix u x i j - (if i = 0 then dPdx1 else 0) -
        fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) + Re_tau⁻¹ * (Δ u x : Vec3) i := by
  have hdecomp : u x = ∑ j : Fin 3, u x j • (EuclideanSpace.single j (1 : ℝ) : Vec3) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  have hconv : (TauCeti.PDE.directionalConvection u u x) i =
      ∑ j : Fin 3, u x j * velocityGradMatrix u x i j := by
    rw [TauCeti.PDE.directionalConvection_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]; simp [Fin.sum_univ_three, velocityGradMatrix_apply]
  have hgrad : (∇ p x) i = fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) := by
    have hinner : ⟪∇ p x, (EuclideanSpace.single i (1 : ℝ) : Vec3)⟫_ℝ =
        fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) := by simp
    have hsl (v : Vec3) : ⟪v, (EuclideanSpace.single i (1 : ℝ) : Vec3)⟫_ℝ = v i := by
      fin_cases i <;> simp [PiLp.inner_apply]
    exact (hsl (∇ p x)).symm.trans hinner
  have hforce : (dPdx1 • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Vec3)) i =
      if i = 0 then dPdx1 else 0 := by
    fin_cases i <;> simp
  rw [pdeResidualR_eq]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    hconv, hforce, hgrad]

private lemma laplacian_vec3_apply {u : Vec3 → Vec3} {x : Vec3} (hu : ContDiffAt ℝ 2 u x)
    (i : Fin 3) : (Δ u x : Vec3) i = Δ (fun y ↦ u y i) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let π : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have hdπ : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y i)) x :=
    ((π.contDiff.contDiffAt.comp x hu).fderiv_right (m := (1 : ℕ))
      (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdu,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdπ]
  change π (∑ j, fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b j)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (b j)) =ᶠ[nhds x]
      fun y ↦ π (fderiv ℝ u y (b j)) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ u y := hy.differentiableAt (by simp)
    change fderiv ℝ (⇑π ∘ u) y (b j) = _
    rw [(π.hasFDerivAt.comp y hdy.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  rw [hev.fderiv_eq]
  let ev_j : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 := ContinuousLinearMap.apply ℝ _ (b j)
  have hdj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b j)) x :=
    (ev_j.hasFDerivAt.comp x hdu.hasFDerivAt).differentiableAt
  change _ = fderiv ℝ (⇑π ∘ fun y ↦ fderiv ℝ u y (b j)) x (b j)
  rw [(π.hasFDerivAt.comp x hdj.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

/-- Component scalar-Laplacian evaluation of $R(u, p)_i(x)$ for $C^2$ velocity fields at $x$:
$- \sum_j u_j(x)\,\partial_j u_i(x) - (\mathrm{d}P/\mathrm{d}x_1)\delta_{0 i} - \partial_i p(x) +
\frac{1}{\mathrm{Re}_\tau}\,\Delta u_i(x)$. -/
theorem pdeResidualR_apply_of_contDiffAt (dPdx1 Re_tau : ℝ) {u : Vec3 → Vec3} (p : Vec3 → ℝ)
    {x : Vec3} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    pdeResidualR dPdx1 Re_tau u p x i =
      -∑ j : Fin 3, u x j * velocityGradMatrix u x i j - (if i = 0 then dPdx1 else 0) -
        fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ)) + (1 / Re_tau) * Δ (fun y ↦ u y i) x := by
  rw [pdeResidualR_apply, laplacian_vec3_apply hu i, one_div]

/-- Pointwise $\ell^1$ physics-informed PDE residual loss
$L_{\mathrm{pde}}(x) = \sum_{i=0}^2 |(\partial_t u)_i(x) - R(u, p)_i(x)|$. -/
def pointwisePdeLoss (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, |du_dt x i - pdeResidualR dPdx1 Re_tau u p x i|

theorem pointwisePdeLoss_def :
    pointwisePdeLoss = fun dPdx1 Re_tau du_dt u p x ↦
      ∑ i : Fin 3, |du_dt x i - pdeResidualR dPdx1 Re_tau u p x i| := by rfl

@[simp, grind =]
theorem pointwisePdeLoss_apply (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3) (p : Vec3 → ℝ)
    (x : Vec3) :
    pointwisePdeLoss dPdx1 Re_tau du_dt u p x =
      ∑ i : Fin 3, |du_dt x i - pdeResidualR dPdx1 Re_tau u p x i| := by rfl

/-- Domain-integrated physics-informed PDE loss $\int L_{\mathrm{pde}}(x) \, \mathrm{d}\mu(x)$. -/
def integratedPdeLoss (μ : Measure Vec3) (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3)
    (p : Vec3 → ℝ) : ℝ :=
  ∫ x, pointwisePdeLoss dPdx1 Re_tau du_dt u p x ∂μ

theorem integratedPdeLoss_def :
    integratedPdeLoss = fun μ dPdx1 Re_tau du_dt u p ↦
      ∫ x, pointwisePdeLoss dPdx1 Re_tau du_dt u p x ∂μ := by rfl

@[simp, grind =]
theorem integratedPdeLoss_apply (μ : Measure Vec3) (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3)
    (p : Vec3 → ℝ) :
    integratedPdeLoss μ dPdx1 Re_tau du_dt u p =
      ∫ x, pointwisePdeLoss dPdx1 Re_tau du_dt u p x ∂μ := by rfl

/-- Nonnegativity of `pointwisePdeLoss`. -/
theorem pointwisePdeLoss_nonneg (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3) (p : Vec3 → ℝ)
    (x : Vec3) : 0 ≤ pointwisePdeLoss dPdx1 Re_tau du_dt u p x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Nonnegativity of `integratedPdeLoss`. -/
theorem integratedPdeLoss_nonneg (μ : Measure Vec3) (dPdx1 Re_tau : ℝ) (du_dt u : Vec3 → Vec3)
    (p : Vec3 → ℝ) : 0 ≤ integratedPdeLoss μ dPdx1 Re_tau du_dt u p :=
  integral_nonneg fun x ↦ pointwisePdeLoss_nonneg dPdx1 Re_tau du_dt u p x

/-- `pointwisePdeLoss` vanishes at $x$ iff $\partial_t u(x) = R(u, p)(x)$. -/
theorem pointwisePdeLoss_eq_zero_iff {dPdx1 Re_tau : ℝ} {du_dt u : Vec3 → Vec3}
    {p : Vec3 → ℝ} {x : Vec3} :
    pointwisePdeLoss dPdx1 Re_tau du_dt u p x = 0 ↔
      du_dt x = pdeResidualR dPdx1 Re_tau u p x := by
  rw [pointwisePdeLoss_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ congrArg (fun v : Vec3 ↦ v i) h⟩

/-- **Exact non-dimensionalization bridge.** Every solution $(u, p)$ of
`IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p` has zero `pointwisePdeLoss` on
$I \times \Omega$. -/
theorem isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero {dPdx1 Re_tau : ℝ}
    {I : Set ℝ} {Ω : Set Vec3} {u : ℝ × Vec3 → Vec3} {p : ℝ × Vec3 → ℝ}
    (hns : IsDrivenChannelNavierStokesOn 1 Re_tau⁻¹ dPdx1 I Ω u p)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    pointwisePdeLoss dPdx1 Re_tau (fun y ↦ deriv (fun s ↦ u (s, y)) t)
      (fun y ↦ u (t, y)) (fun y ↦ p (t, y)) x = 0 := by
  rw [pointwisePdeLoss_eq_zero_iff, pdeResidualR_eq]
  have hmom := ((hns.2 t ht).2.2.2 x hx).2
  simp only [inv_one, one_mul, one_smul, neg_smul] at hmom
  rw [eq_sub_iff_add_eq.mpr hmom]
  abel

/-- Stationary non-dimensionalized laminar Poiseuille flow ($\rho = 1$,
$\nu = \mathrm{Re}_\tau^{-1}$, $\mathrm{Re}_\tau > 0$) has identically zero `pointwisePdeLoss`. -/
theorem pointwisePdeLoss_poiseuille {g_mean Re_tau δ : ℝ} (hRe : 0 < Re_tau) (x : Vec3) :
    pointwisePdeLoss (-g_mean) Re_tau 0 (poiseuilleVelocity 1 Re_tau⁻¹ g_mean δ) 0 x = 0 := by
  have hns := isDrivenChannelNavierStokesOn_poiseuille (g_mean := g_mean) (δ := δ)
    zero_lt_one (inv_pos.mpr hRe)
  have h0 := isDrivenChannelNavierStokesOn_imp_pointwisePdeLoss_eq_zero hns (Set.mem_univ (0 : ℝ))
    (Set.mem_univ x)
  have hd : (fun y : Vec3 ↦ deriv (fun _ : ℝ ↦ poiseuilleVelocity 1 Re_tau⁻¹ g_mean δ y) 0) =
      (0 : Vec3 → Vec3) := by
    ext y i; rw [deriv_const]; rfl
  rw [← hd]
  exact h0

end Papers.arxiv_2510_03360
