module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2510_08745.Permeability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Governing Two-Layer Hydrodynamic Equations, Pressure Gradients, and Non-Dimensionalization

Formalization of the two-dimensional steady incompressible Navier–Stokes equations with
depth-dependent viscosity (Eqs. (1)–(2)), the
two-dimensional Brinkman–Forchheimer–extended Darcy equations with second-rank anisotropic
permeability tensor (Eqs. (3)–(4)), their unidirectional Couette–Poiseuille
reduction (Eqs. (10)–(15)), constancy of the axial pressure gradients via
Schwarz's mixed-partial symmetry (Eqs. (16)–(17)), the dimensional wall and
Ochoa–Tapia interface jump conditions,
exact equivalence with the non-dimensional boundary value problem (Eqs. (18)–(23)),
and the interface stress-jump erratum counterexample
from Sections 2–3 of Karmakar and Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `dimViscosity`, `dimViscosity_interface`, `dimViscosity_pos_of_Icc`: Depth-dependent fluid
  viscosity `\mu_f(\hat{y}) = \mu [1 + A (\hat{y} - \lambda H)]`.
- `fluidContinuity2D`, `fluidMomentum2DX`, `fluidMomentum2DY`, `porousContinuity2D`,
  `porousMomentum2D`: Full 2D continuity, variable-viscosity Navier–Stokes, and tensorial
  Brinkman–Forchheimer–Darcy equations (Eqs. (1)–(4)).
- `fluidContinuity2D_unidirectional`, `fluidMomentum2D_unidirectional`,
  `porousContinuity2D_unidirectional`, `porousMomentum2D_unidirectional`: Reduction of the 2D
  coupled system under unidirectional fully developed flow `\hat{v}_f = \hat{v}_p = 0` to
  Eqs. (10)–(15).
- `fluid_axial_pressure_grad_const`, `porous_axial_pressure_grad_const`: Proof via Schwarz's
  mixed-partial theorem (`ContDiffAt.isSymmSndFDerivAt`) that the axial pressure gradients
  `\partial \hat{P}_f / \partial \hat{x} = -\hat{Q}` and
  `\partial \hat{P}_p / \partial \hat{x} = -G` are constant (Eq. (12), Eqs. (16)–(17)).
- `dimFluidODE`, `dimPorousODE`, `dimBoundaryConds`, `nondimFluidODE`, `nondimPorousODE`,
  `nondimBoundaryConds`, `nondimBoundaryCondsPrinted`, `toNondimVel`, `toDimVel`,
  `channel_governing_system_iff_nondim`: Dimensional and non-dimensional ODE/boundary operators
  (Eqs. (18)–(23)) and exact scaling equivalences for any
  `CompositePorousChannel`.
- `erratum_nondim_stressJump_counterexample`: Concrete counterexample on benchmark Table 2
  parameters (`K = 1, \varphi = 0, Da = 0.01, \beta = 1 / 2`) demonstrating that the printed
  non-dimensional stress jump `\beta d / \sqrt{Da}` in Eq. (22) fails to match the
  dimensional Ochoa–Tapia condition Eq. (9), whereas `\beta b / \sqrt{Da}` matches it
  identically.

## Source correspondence
- Eqs. (1)–(2): `fluidContinuity2D`, `fluidMomentum2DX`, `fluidMomentum2DY`.
- Eqs. (3)–(4): `porousContinuity2D`, `porousMomentum2D`.
- Eq. (6): `dimViscosity`, `dimViscosity_def`, `dimViscosity_apply`,
  `dimViscosity_interface`, `dimViscosity_pos_of_Icc`.
- Eqs. (10)–(15): `fluidContinuity2D_unidirectional`,
  `fluidMomentum2D_unidirectional`, `porousContinuity2D_unidirectional`,
  `porousMomentum2D_unidirectional`.
- Eqs. (16)–(17): `fluid_axial_pressure_grad_const`,
  `porous_axial_pressure_grad_const`.
- Eq. (7), Eqs. (18)–(23):
  `dimFluidODE`, `dimPorousODE`, `dimBoundaryConds`, `nondimFluidODE`, `nondimPorousODE`,
  `nondimBoundaryConds`, `dimFluidODE_iff_nondimFluidODE`, `dimPorousODE_iff_nondimPorousODE`,
  `dimBoundaryConds_iff_nondimBoundaryConds`, `channel_governing_system_iff_nondim`.

## Formalization Notes
In Eq. (22), the source preprint prints `\beta d / \sqrt{Da} u_p` in place of
`\beta b / \sqrt{Da} u_p` from the dimensional Ochoa–Tapia jump condition Eq. (9)
(`erratum_nondim_stressJump_counterexample`).
-/

public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2510_08745

/-! ### Depth-Dependent Viscosity and 2D Coupled Governing Equations -/

/-- Depth-dependent Newtonian viscosity `\mu_f(\hat{y}) = \mu [1 + A (\hat{y} - \lambda H)]`
in the upper free-fluid layer (`\lambda H \le \hat{y} \le H`). -/
@[expose]
def dimViscosity (mu A lam H yhat : ℝ) : ℝ :=
  mu * (1 + A * (yhat - lam * H))

/-- Definitional unfolding lemma for `dimViscosity`. -/
theorem dimViscosity_def (mu A lam H yhat : ℝ) :
    dimViscosity mu A lam H yhat = mu * (1 + A * (yhat - lam * H)) :=
  rfl

@[simp, grind =]
theorem dimViscosity_apply (mu A lam H yhat : ℝ) :
    dimViscosity mu A lam H yhat = mu * (1 + A * (yhat - lam * H)) :=
  rfl

/-- Interface viscosity continuity: at `\hat{y} = \lambda H`, `\mu_f(\lambda H) = \mu`. -/
theorem dimViscosity_interface (mu A lam H : ℝ) :
    dimViscosity mu A lam H (lam * H) = mu := by
  simp

/-- Strict positivity of `\mu_f(\hat{y})` across the fluid layer `\hat{y} \in [\lambda H, H]`
whenever `0 < \mu` and `0 < 1 + A H (1 - \lambda)`. -/
theorem dimViscosity_pos_of_Icc {mu A lam H yhat : ℝ}
    (hmu : 0 < mu) (hvisc : 0 < 1 + A * H * (1 - lam))
    (hy : yhat ∈ Set.Icc (lam * H) H) :
    0 < dimViscosity mu A lam H yhat := by
  rw [dimViscosity_def]
  have h1 : 0 ≤ yhat - lam * H := sub_nonneg.mpr hy.1
  have h2 : yhat - lam * H ≤ H * (1 - lam) := by linarith [hy.2]
  have hfactor : 0 < 1 + A * (yhat - lam * H) := by
    rcases le_or_gt 0 A with hA | hA
    · have : 0 ≤ A * (yhat - lam * H) := mul_nonneg hA h1
      linarith
    · have : A * H * (1 - lam) ≤ A * (yhat - lam * H) := by
        calc
          A * H * (1 - lam) = A * (H * (1 - lam)) := by ring
          _ ≤ A * (yhat - lam * H) := mul_le_mul_of_nonpos_left h2 hA.le
      linarith
  exact mul_pos hmu hfactor

/-- Two-dimensional incompressibility residual `\partial \hat{u}_f / \partial \hat{x} +
\partial \hat{v}_f / \partial \hat{y}` in the clear-fluid layer. -/
@[expose]
noncomputable def fluidContinuity2D (uf vf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : ℝ :=
  deriv (fun x ↦ uf x yhat) xhat + deriv (fun y ↦ vf xhat y) yhat

/-- Definitional unfolding lemma for `fluidContinuity2D`. -/
theorem fluidContinuity2D_def (uf vf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) :
    fluidContinuity2D uf vf xhat yhat =
      deriv (fun x ↦ uf x yhat) xhat + deriv (fun y ↦ vf xhat y) yhat :=
  rfl

/-- Axial (`\hat{x}`) steady variable-viscosity Navier–Stokes momentum equation residual
(`(\hat{V}_f \cdot \hat{\nabla})\hat{u}_f + (1/\rho_f)\partial_{\hat{x}}\hat{P}_f -
(1/\rho_f)\hat{\nabla}\cdot(\mu_f(\hat{\nabla}\hat{V}_f + \hat{\nabla}\hat{V}_f^T))_x`). -/
@[expose]
noncomputable def fluidMomentum2DX
    (rhoF mu A lam H : ℝ) (uf vf Pf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : ℝ :=
  uf xhat yhat * deriv (fun x ↦ uf x yhat) xhat +
    vf xhat yhat * deriv (fun y ↦ uf xhat y) yhat +
    (1 / rhoF) * deriv (fun x ↦ Pf x yhat) xhat -
    (1 / rhoF) *
      (deriv (fun x ↦ 2 * dimViscosity mu A lam H yhat * deriv (fun t ↦ uf t yhat) x) xhat +
       deriv (fun y ↦ dimViscosity mu A lam H y *
         (deriv (fun s ↦ uf xhat s) y + deriv (fun t ↦ vf t y) xhat)) yhat)

/-- Transverse (`\hat{y}`) steady variable-viscosity Navier–Stokes momentum equation residual. -/
@[expose]
noncomputable def fluidMomentum2DY
    (rhoF mu A lam H : ℝ) (uf vf Pf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : ℝ :=
  uf xhat yhat * deriv (fun x ↦ vf x yhat) xhat +
    vf xhat yhat * deriv (fun y ↦ vf xhat y) yhat +
    (1 / rhoF) * deriv (fun y ↦ Pf xhat y) yhat -
    (1 / rhoF) *
      (deriv (fun x ↦ dimViscosity mu A lam H yhat *
         (deriv (fun s ↦ uf x s) yhat + deriv (fun t ↦ vf t yhat) x)) xhat +
       deriv (fun y ↦ 2 * dimViscosity mu A lam H y * deriv (fun s ↦ vf xhat s) y) yhat)

/-- Two-dimensional incompressibility residual `\partial \hat{u}_p / \partial \hat{x} +
\partial \hat{v}_p / \partial \hat{y}` in the porous layer. -/
@[expose]
noncomputable def porousContinuity2D (up vp : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : ℝ :=
  deriv (fun x ↦ up x yhat) xhat + deriv (fun y ↦ vp xhat y) yhat

/-- Two-dimensional vector Brinkman–Forchheimer–extended Darcy momentum equation residual
`-\hat{\nabla}\hat{P}_p + \mu_{\mathrm{eff}}\hat{\nabla}^2\hat{\mathbf{V}}_p -
\mu \overline{\mathbf{K}}^{-1}\hat{\mathbf{V}}_p -
c_F \rho_f \overline{\mathbf{K}}^{-1/2}|\hat{\mathbf{V}}_p|\hat{\mathbf{V}}_p`. -/
@[expose]
noncomputable def porousMomentum2D
    (K₁ K₂ φ mu muEff rhoF cF : ℝ) (up vp Pp : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : Fin 2 → ℝ :=
  let vel : Fin 2 → ℝ := ![up xhat yhat, vp xhat yhat]
  let speed : ℝ := Real.sqrt (up xhat yhat ^ 2 + vp xhat yhat ^ 2)
  let gradP : Fin 2 → ℝ :=
    ![deriv (fun x ↦ Pp x yhat) xhat, deriv (fun y ↦ Pp xhat y) yhat]
  let lapV : Fin 2 → ℝ :=
    ![deriv (fun x ↦ deriv (fun t ↦ up t yhat) x) xhat +
        deriv (fun y ↦ deriv (fun s ↦ up xhat s) y) yhat,
      deriv (fun x ↦ deriv (fun t ↦ vp t yhat) x) xhat +
        deriv (fun y ↦ deriv (fun s ↦ vp xhat s) y) yhat]
  let darcyDrag : Fin 2 → ℝ := invPermeabilityTensor K₁ K₂ φ *ᵥ vel
  let forchDrag : Fin 2 → ℝ := invSqrtPermeabilityTensor K₁ K₂ φ *ᵥ (speed • vel)
  fun i ↦ -gradP i + muEff * lapV i - mu * darcyDrag i - cF * rhoF * forchDrag i

/-! ### Unidirectional Flow Reduction (Eqs. (10)–(15)) -/

/-- Under unidirectional flow `\hat{v}_f = 0`, the 2D fluid continuity equation
reduces to `\partial \hat{u}_f / \partial \hat{x} = 0`. -/
theorem fluidContinuity2D_unidirectional (uf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) :
    fluidContinuity2D uf (fun _ _ ↦ 0) xhat yhat = deriv (fun x ↦ uf x yhat) xhat := by
  simp [fluidContinuity2D_def]

/-- Under fully developed unidirectional flow `\hat{u}_f(\hat{x}, \hat{y}) = u(\hat{y})` and
`\hat{v}_f = 0`, the 2D variable-viscosity Navier–Stokes equations reduce to
the axial momentum balance and zero transverse pressure gradient. -/
theorem fluidMomentum2D_unidirectional
    (rhoF mu A lam H : ℝ) (u : ℝ → ℝ) (Pf : ℝ → ℝ → ℝ) (xhat yhat : ℝ) :
    fluidMomentum2DX rhoF mu A lam H (fun _ y ↦ u y) (fun _ _ ↦ 0) Pf xhat yhat =
      (1 / rhoF) * deriv (fun x ↦ Pf x yhat) xhat -
        (1 / rhoF) * deriv (fun y ↦ dimViscosity mu A lam H y * deriv u y) yhat ∧
    fluidMomentum2DY rhoF mu A lam H (fun _ y ↦ u y) (fun _ _ ↦ 0) Pf xhat yhat =
      (1 / rhoF) * deriv (fun y ↦ Pf xhat y) yhat := by
  simp [fluidMomentum2DX, fluidMomentum2DY]

/-- Under unidirectional flow `\hat{v}_p = 0`, the 2D porous continuity equation
reduces to `\partial \hat{u}_p / \partial \hat{x} = 0`. -/
theorem porousContinuity2D_unidirectional (up : ℝ → ℝ → ℝ) (xhat yhat : ℝ) :
    porousContinuity2D up (fun _ _ ↦ 0) xhat yhat = deriv (fun x ↦ up x yhat) xhat := by
  simp [porousContinuity2D]

/-- Under fully developed unidirectional nonnegative flow `\hat{u}_p(\hat{x}, \hat{y}) = u(\hat{y})
\ge 0` and `\hat{v}_p = 0` with `0 < K₁` and `0 < K₂`, the 2D vector Brinkman–Forchheimer–Darcy
equation reduces componentwise to Eqs. (14) and (15) with
anisotropy coefficients `a, b, c, d`. -/
theorem porousMomentum2D_unidirectional
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (φ mu muEff rhoF cF : ℝ) {u : ℝ → ℝ} {xhat yhat : ℝ} (hu : 0 ≤ u yhat)
    (Pp : ℝ → ℝ → ℝ) :
    let K := anisotropyRatio K₁ K₂
    let a := anisotropyA K φ
    let b := anisotropyB K φ
    let c := anisotropyC K φ
    let d := anisotropyD K φ
    porousMomentum2D K₁ K₂ φ mu muEff rhoF cF (fun _ y ↦ u y) (fun _ _ ↦ 0) Pp xhat yhat 0 =
      -deriv (fun x ↦ Pp x yhat) xhat + muEff * deriv (deriv u) yhat -
        (mu * a / K₁) * u yhat - (rhoF * cF * b / Real.sqrt K₁) * u yhat ^ 2 ∧
    porousMomentum2D K₁ K₂ φ mu muEff rhoF cF (fun _ y ↦ u y) (fun _ _ ↦ 0) Pp xhat yhat 1 =
      -deriv (fun y ↦ Pp xhat y) yhat - (mu * c / K₁) * u yhat -
        (rhoF * cF * d / Real.sqrt K₁) * u yhat ^ 2 := by
  dsimp only [porousMomentum2D]
  have hspeed : Real.sqrt (u yhat ^ 2 + (0 : ℝ) ^ 2) = u yhat := by
    rw [zero_pow (by decide), add_zero, Real.sqrt_sq hu]
  have hsmul : u yhat • ![u yhat, (0 : ℝ)] = ![u yhat ^ 2, 0] := by
    ext i
    fin_cases i <;> simp [sq]
  have hlap0 :
      deriv (fun x : ℝ ↦ deriv (fun _ : ℝ ↦ u yhat) x) xhat +
        deriv (fun y : ℝ ↦ deriv (fun s : ℝ ↦ u s) y) yhat =
      deriv (deriv u) yhat := by
    simp
  have hlap1 :
      deriv (fun x : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) x) xhat +
        deriv (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) y) yhat = 0 := by
    simp
  rw [hspeed, hsmul, invPermeabilityTensor_mulVec_horiz hK₁.ne' hK₂.ne',
    invSqrtPermeabilityTensor_mulVec_horiz hK₁ hK₂]
  constructor
  · simp only [Matrix.cons_val_zero]
    rw [hlap0]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hlap1]
    ring

/-! ### Constant Axial Pressure Gradients via Schwarz's Mixed-Partial Symmetry -/

private lemma hasDerivAt_fst_of_mem_strip {P : ℝ × ℝ → ℝ} {ylo yhi : ℝ}
    (hP : ContDiffOn ℝ 2 P (Set.univ ×ˢ Set.Icc ylo yhi))
    {x y : ℝ} (hy : y ∈ Set.Icc ylo yhi) :
    HasDerivAt (fun t ↦ P (t, y))
      (fderivWithin ℝ P (Set.univ ×ˢ Set.Icc ylo yhi) (x, y) ((1 : ℝ), (0 : ℝ))) x := by
  have hdiff : HasFDerivWithinAt P
      (fderivWithin ℝ P (Set.univ ×ˢ Set.Icc ylo yhi) (x, y))
      (Set.univ ×ˢ Set.Icc ylo yhi) (x, y) :=
    (hP.differentiableOn two_ne_zero (x, y) ⟨trivial, hy⟩).hasFDerivWithinAt
  have hmem : ∀ᶠ (t : ℝ) in nhds x, (t, y) ∈ Set.univ ×ˢ Set.Icc ylo yhi :=
    Filter.Eventually.of_forall fun _ ↦ ⟨trivial, hy⟩
  have hcomp : HasDerivAt (P ∘ fun t : ℝ ↦ (t, y))
      (fderivWithin ℝ P (Set.univ ×ˢ Set.Icc ylo yhi) (x, y) ((1 : ℝ), (0 : ℝ))) x :=
    hdiff.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) hmem
  exact hcomp

private lemma axial_grad_const_on_strip {ylo yhi : ℝ} (hstrip : ylo < yhi)
    {P : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Set.univ ×ˢ Set.Icc ylo yhi))
    (hxx_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo ylo yhi,
      deriv (fun t ↦ deriv (fun r ↦ P (r, y)) t) x = 0)
    (hxy_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo ylo yhi,
      deriv (fun t ↦ deriv (fun s ↦ P (t, s)) y) x = 0) :
    ∃ G : ℝ, ∀ x : ℝ, ∀ y ∈ Set.Icc ylo yhi, deriv (fun t ↦ P (t, y)) x = -G := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc ylo yhi
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo ylo yhi
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hUS : U ⊆ S := Set.prod_mono_right Set.Ioo_subset_Icc_self
  have hS_ud : UniqueDiffOn ℝ S := UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hstrip)
  let px : ℝ × ℝ → ℝ := fun q ↦ fderivWithin ℝ P S q ((1 : ℝ), (0 : ℝ))
  have hP_fderiv : ContDiffOn ℝ 1 (fderivWithin ℝ P S) S :=
    hP.fderivWithin hS_ud (by norm_num)
  have hpx_cd : ContDiffOn ℝ 1 px S :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hP_fderiv
  have hpx_cont : ContinuousOn px S := hpx_cd.continuousOn
  have hP_cdAt : ∀ q ∈ U, ContDiffAt ℝ 2 P q := fun q hq ↦
    hP.contDiffAt (mem_nhds_iff.mpr ⟨U, hUS, hU_open, hq⟩)
  have hP_diffAt : ∀ q ∈ U, DifferentiableAt ℝ P q := fun q hq ↦
    (hP_cdAt q hq).differentiableAt two_ne_zero
  have hpx_eq_fderiv : ∀ q ∈ U, px q = fderiv ℝ P q ((1 : ℝ), (0 : ℝ)) := fun q hq ↦ by
    simp only [px]
    rw [(hP_diffAt q hq).fderivWithin (hS_ud q (hUS hq))]
  have hpx_zero : ∀ q ∈ U, fderivWithin ℝ px U q = 0 := by
    intro q hq
    have hq_cd : ContDiffAt ℝ 2 P q := hP_cdAt q hq
    have hev : px =ᶠ[nhds q] fun r ↦ fderiv ℝ P r ((1 : ℝ), (0 : ℝ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hq) fun r hr ↦ hpx_eq_fderiv r hr
    have hpx_diffAt : DifferentiableAt ℝ px q :=
      (hpx_cd.contDiffAt (Filter.mem_of_superset (hU_open.mem_nhds hq) hUS)).differentiableAt
        one_ne_zero
    rw [hpx_diffAt.fderivWithin (hU_open.uniqueDiffOn q hq), hev.fderiv_eq]
    have hP_fderiv_cd : ContDiffAt ℝ 1 (fderiv ℝ P) q := hq_cd.fderiv_right (by norm_num)
    have hf_diff : DifferentiableAt ℝ (fun r ↦ fderiv ℝ P r ((1 : ℝ), (0 : ℝ))) q :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp q
        hP_fderiv_cd).differentiableAt one_ne_zero
    have hg_diff : DifferentiableAt ℝ (fun r ↦ fderiv ℝ P r ((0 : ℝ), (1 : ℝ))) q :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp q
        hP_fderiv_cd).differentiableAt one_ne_zero
    have he1 : fderiv ℝ (fun r ↦ fderiv ℝ P r ((1 : ℝ), (0 : ℝ))) q ((1 : ℝ), (0 : ℝ)) = 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      rw [← (hf_diff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv]
      have hfn : (fun t : ℝ ↦ fderiv ℝ P (t, q.2) ((1 : ℝ), (0 : ℝ))) =
          fun t : ℝ ↦ deriv (fun r ↦ P (r, q.2)) t := by
        ext t
        have htq : (t, q.2) ∈ U := ⟨trivial, hq.2⟩
        have hp_t : HasDerivAt (fun r : ℝ ↦ P (r, q.2))
            (fderiv ℝ P (t, q.2) ((1 : ℝ), (0 : ℝ))) t :=
          (hP_diffAt (t, q.2) htq).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.2))
        exact hp_t.deriv.symm
      change deriv (fun t ↦ fderiv ℝ P (t, q.2) ((1 : ℝ), (0 : ℝ))) q.1 = 0
      rw [hfn]
      exact hxx_open q.1 q.2 hq.2
    have he2 : fderiv ℝ (fun r ↦ fderiv ℝ P r ((1 : ℝ), (0 : ℝ))) q ((0 : ℝ), (1 : ℝ)) = 0 := by
      have happly1 :
          fderiv ℝ (fun r ↦ fderiv ℝ P r ((1 : ℝ), (0 : ℝ))) q ((0 : ℝ), (1 : ℝ)) =
            fderiv ℝ (fderiv ℝ P) q ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
        have hcomp :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q
            (hP_fderiv_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        exact DFunLike.congr_fun hcomp ((0 : ℝ), (1 : ℝ))
      have happly2 :
          fderiv ℝ (fun r ↦ fderiv ℝ P r ((0 : ℝ), (1 : ℝ))) q ((1 : ℝ), (0 : ℝ)) =
            fderiv ℝ (fderiv ℝ P) q ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
        have hcomp :=
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q
            (hP_fderiv_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        exact DFunLike.congr_fun hcomp ((1 : ℝ), (0 : ℝ))
      have hsymm :
          fderiv ℝ (fderiv ℝ P) q ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
            fderiv ℝ (fderiv ℝ P) q ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
        hq_cd.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le
          ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
      rw [happly1, hsymm, ← happly2]
      have hpath : HasDerivAt (fun t : ℝ ↦ (t, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
      rw [← (hg_diff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv]
      have hfn : (fun t : ℝ ↦ fderiv ℝ P (t, q.2) ((0 : ℝ), (1 : ℝ))) =
          fun t : ℝ ↦ deriv (fun s ↦ P (t, s)) q.2 := by
        ext t
        have htq : (t, q.2) ∈ U := ⟨trivial, hq.2⟩
        have hp_t : HasDerivAt (fun s : ℝ ↦ P (t, s))
            (fderiv ℝ P (t, q.2) ((0 : ℝ), (1 : ℝ))) q.2 :=
          (hP_diffAt (t, q.2) htq).hasFDerivAt.comp_hasDerivAt q.2
            ((hasDerivAt_const q.2 t).prodMk (hasDerivAt_id' q.2))
        exact hp_t.deriv.symm
      change deriv (fun t ↦ fderiv ℝ P (t, q.2) ((0 : ℝ), (1 : ℝ))) q.1 = 0
      rw [hfn]
      exact hxy_open q.1 q.2 hq.2
    refine ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_
    have hdecomp : (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, he1, he2]
    simp
  have hU_conv : Convex ℝ U := convex_univ.prod (convex_Ioo ylo yhi)
  have hpx_diffOn_U : DifferentiableOn ℝ px U :=
    (hpx_cd.mono hUS).differentiableOn one_ne_zero
  let q₀ : ℝ × ℝ := ((0 : ℝ), (ylo + yhi) / 2)
  have hq₀ : q₀ ∈ U := ⟨trivial, by dsimp only [q₀]; constructor <;> linarith⟩
  have hconst_U : Set.EqOn px (fun _ ↦ px q₀) U := fun q hq ↦
    hU_conv.is_const_of_fderivWithin_eq_zero hpx_diffOn_U hpx_zero hq hq₀
  have hclos : S ⊆ closure U := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hstrip.ne]
  have hconst_S : Set.EqOn px (fun _ ↦ px q₀) S :=
    hconst_U.of_subset_closure hpx_cont continuousOn_const hUS hclos
  refine ⟨-px q₀, fun x y hy ↦ ?_⟩
  rw [(hasDerivAt_fst_of_mem_strip hP hy).deriv]
  change px (x, y) = - -px q₀
  rw [hconst_S ⟨trivial, hy⟩, neg_neg]

/-- Constancy of the axial pressure gradient `\partial \hat{P}_f / \partial \hat{x} = -\hat{Q}` in
the fluid layer (`\lambda H \le \hat{y} \le H`): for any pressure field `\hat{P}_f` that is `C ^ 2`
on the physical fluid strip `ℝ × [\lambda H, H]`, whose transverse partial derivative vanishes on
the interior strip `ℝ × (\lambda H, H)`, and whose axial partial derivative is independent of
`\hat{x}`, `\partial \hat{P}_f / \partial \hat{x}` is constant across `ℝ × [\lambda H, H]`. -/
theorem fluid_axial_pressure_grad_const
    {lam H : ℝ} (hstrip : lam * H < H)
    {Pf : ℝ × ℝ → ℝ} (hPf : ContDiffOn ℝ 2 Pf (Set.univ ×ˢ Set.Icc (lam * H) H))
    (hy_zero : ∀ x : ℝ, ∀ y ∈ Set.Ioo (lam * H) H, deriv (fun s ↦ Pf (x, s)) y = 0)
    (hx_indep : ∀ x₁ x₂ : ℝ, ∀ y ∈ Set.Ioo (lam * H) H,
      deriv (fun t ↦ Pf (t, y)) x₁ = deriv (fun t ↦ Pf (t, y)) x₂) :
    ∃ Qhat : ℝ,
      (∀ x : ℝ, ∀ y ∈ Set.Icc (lam * H) H, deriv (fun t ↦ Pf (t, y)) x = -Qhat) ∧
      (∀ x : ℝ, ∀ y ∈ Set.Icc (lam * H) H, Pf (x, y) = -Qhat * x + Pf (0, lam * H)) := by
  have hxx_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo (lam * H) H,
      deriv (fun t ↦ deriv (fun r ↦ Pf (r, y)) t) x = 0 := by
    intro x y hy
    have hconst : (fun t ↦ deriv (fun r ↦ Pf (r, y)) t) =
        fun _ ↦ deriv (fun r ↦ Pf (r, y)) 0 := by
      ext t; exact hx_indep t 0 y hy
    rw [hconst]; simp
  have hxy_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo (lam * H) H,
      deriv (fun t ↦ deriv (fun s ↦ Pf (t, s)) y) x = 0 := by
    intro x y hy
    have hzero : (fun t ↦ deriv (fun s ↦ Pf (t, s)) y) = fun _ ↦ (0 : ℝ) := by
      ext t; exact hy_zero t y hy
    rw [hzero]; simp
  obtain ⟨Qhat, hpx_eq⟩ := axial_grad_const_on_strip hstrip hPf hxx_open hxy_open
  refine ⟨Qhat, hpx_eq, fun x y hy ↦ ?_⟩
  have hpy_const : Pf (x, y) = Pf (x, lam * H) := by
    have hcont : ContinuousOn (fun s ↦ Pf (x, s)) (Set.Icc (lam * H) H) :=
      hPf.continuousOn.comp
        (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        (fun s hs ↦ ⟨trivial, hs⟩)
    have hdiff_open : DifferentiableOn ℝ (fun s ↦ Pf (x, s)) (Set.Ioo (lam * H) H) := by
      intro s hs
      have hcdAt : ContDiffAt ℝ 2 Pf (x, s) :=
        hPf.contDiffAt (mem_nhds_iff.mpr ⟨Set.univ ×ˢ Set.Ioo (lam * H) H,
          Set.prod_mono_right Set.Ioo_subset_Icc_self,
          isOpen_univ.prod isOpen_Ioo, ⟨trivial, hs⟩⟩)
      exact ((hcdAt.differentiableAt two_ne_zero).comp s
        ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (lam * H) H) hcont
      (by rw [interior_Icc]; exact hdiff_open)
      fun s hs ↦ by rw [interior_Icc] at hs; rw [hy_zero x s hs]
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (lam * H) H) hcont
      (by rw [interior_Icc]; exact hdiff_open)
      fun s hs ↦ by rw [interior_Icc] at hs; rw [hy_zero x s hs]
    exact le_antisymm (hanti ⟨le_rfl, hstrip.le⟩ hy hy.1) (hmono ⟨le_rfl, hstrip.le⟩ hy hy.1)
  rw [hpy_const]
  have hline : Differentiable ℝ (fun t : ℝ ↦ Pf (t, lam * H) + Qhat * t) := by
    intro t
    have h_lam : lam * H ∈ Set.Icc (lam * H) H := ⟨le_rfl, hstrip.le⟩
    exact (hasDerivAt_fst_of_mem_strip hPf h_lam).differentiableAt.add
      (differentiableAt_id.const_mul Qhat)
  have hline_deriv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Pf (s, lam * H) + Qhat * s) t = 0 := by
    intro t
    have h_lam : lam * H ∈ Set.Icc (lam * H) H := ⟨le_rfl, hstrip.le⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ Pf (s, lam * H)) (-Qhat) t := by
      have hd := hasDerivAt_fst_of_mem_strip hPf h_lam (x := t)
      rwa [← hd.deriv, hpx_eq t (lam * H) h_lam] at hd
    have hd2 : HasDerivAt (fun s : ℝ ↦ Qhat * s) (Qhat * 1) t :=
      (hasDerivAt_id' t).const_mul Qhat
    have hsum : HasDerivAt (fun s : ℝ ↦ Pf (s, lam * H) + Qhat * s) (-Qhat + Qhat * 1) t :=
      hd1.add hd2
    rw [hsum.deriv]
    ring
  have hconst_x := is_const_of_deriv_eq_zero hline hline_deriv x 0
  simp only [mul_zero, add_zero] at hconst_x
  linarith

/-- Constancy of the axial pressure gradient `\partial \hat{P}_p / \partial \hat{x} = -G` in
the anisotropic porous layer (`0 \le \hat{y} \le \lambda H`, Eqs. (16)–(17)): for
any pressure field `\hat{P}_p` that is `C ^ 2` on the physical porous strip `ℝ × [0, \lambda H]`
and any unidirectional velocity profile `u : ℝ → ℝ` satisfying the porous longitudinal and
transverse momentum equations (Eqs. (14)–(15)) on the interior `ℝ × (0, \lambda H)`,
both second derivatives `\partial_{\hat{x}}^2 \hat{P}_p` and
`\partial_{\hat{y}}\partial_{\hat{x}} \hat{P}_p` vanish (Eqs. (16)–(17)), and
`\partial \hat{P}_p / \partial \hat{x}` is constant across the strip `ℝ × [0, \lambda H]`. -/
theorem porous_axial_pressure_grad_const
    {lam H : ℝ} (hpos : 0 < lam * H)
    {Pp : ℝ × ℝ → ℝ} (hPp : ContDiffOn ℝ 2 Pp (Set.univ ×ˢ Set.Icc 0 (lam * H)))
    (muEff mu a b c d K₁ rhoF cF : ℝ) (u : ℝ → ℝ)
    (hmomX : ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 (lam * H),
      -deriv (fun t ↦ Pp (t, y)) x + muEff * deriv (deriv u) y -
        (mu * a / K₁) * u y - (rhoF * cF * b / Real.sqrt K₁) * u y ^ 2 = 0)
    (hmomY : ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 (lam * H),
      -deriv (fun s ↦ Pp (x, s)) y - (mu * c / K₁) * u y -
        (rhoF * cF * d / Real.sqrt K₁) * u y ^ 2 = 0) :
    (∀ x : ℝ, ∀ y ∈ Set.Icc 0 (lam * H),
      deriv (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) x = 0) ∧
    (∀ x : ℝ, ∀ y ∈ Set.Ioo 0 (lam * H),
      deriv (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) y = 0) ∧
    (∃ G : ℝ, ∀ x : ℝ, ∀ y ∈ Set.Icc 0 (lam * H), deriv (fun t ↦ Pp (t, y)) x = -G) := by
  have hxx_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 (lam * H),
      deriv (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) x = 0 := by
    intro x y hy
    have hconst : (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) =
        fun _ ↦ muEff * deriv (deriv u) y - (mu * a / K₁) * u y -
          (rhoF * cF * b / Real.sqrt K₁) * u y ^ 2 := by
      ext t; linarith [hmomX t y hy]
    rw [hconst]; simp
  have hxy_open : ∀ x : ℝ, ∀ y ∈ Set.Ioo 0 (lam * H),
      deriv (fun t ↦ deriv (fun s ↦ Pp (t, s)) y) x = 0 := by
    intro x y hy
    have hconst : (fun t ↦ deriv (fun s ↦ Pp (t, s)) y) =
        fun _ ↦ -(mu * c / K₁) * u y - (rhoF * cF * d / Real.sqrt K₁) * u y ^ 2 := by
      ext t; linarith [hmomY t y hy]
    rw [hconst]; simp
  obtain ⟨G, hpx_eq⟩ := axial_grad_const_on_strip hpos hPp hxx_open hxy_open
  refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_, G, hpx_eq⟩
  · have hconst : (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) = fun _ ↦ -G := by
      ext t; exact hpx_eq t y hy
    rw [hconst]; simp
  · have hconst_loc : (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) =ᶠ[nhds y] fun _ ↦ -G :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun s hs ↦
        hpx_eq x s ⟨hs.1.le, hs.2.le⟩
    rw [hconst_loc.deriv_eq]; simp

/-! ### Dimensional and Non-Dimensional Governing Systems & Erratum 1 -/

/-- Dimensional fluid-layer differential operator (Eq. (11) with `\partial \hat{P}_f /
\partial \hat{x} = -\hat{Q}`):
`\hat{Q} + d/d\hat{y} (\mu_f(\hat{y}) d\hat{u}_f / d\hat{y})`. -/
@[expose]
noncomputable def dimFluidODE (mu A lam H Qhat : ℝ) (uf : ℝ → ℝ) (yhat : ℝ) : ℝ :=
  Qhat + deriv (fun y ↦ dimViscosity mu A lam H y * deriv uf y) yhat

/-- Definitional unfolding lemma for `dimFluidODE`. -/
theorem dimFluidODE_def (mu A lam H Qhat : ℝ) (uf : ℝ → ℝ) (yhat : ℝ) :
    dimFluidODE mu A lam H Qhat uf yhat =
      Qhat + deriv (fun y ↦ dimViscosity mu A lam H y * deriv uf y) yhat :=
  rfl

/-- Dimensional porous-layer Brinkman–Forchheimer–Darcy differential operator (Eq. (14) with
`\partial \hat{P}_p / \partial \hat{x} = -G`):
`G + \mu_{\mathrm{eff}} d^2\hat{u}_p / d\hat{y}^2 - (\mu a / K₁)\hat{u}_p -
(\rho_f c_F b / \sqrt{K₁})\hat{u}_p^2`. -/
@[expose]
noncomputable def dimPorousODE
    (G muEff mu a b K₁ rhoF cF : ℝ) (up : ℝ → ℝ) (yhat : ℝ) : ℝ :=
  G + muEff * deriv (deriv up) yhat - (mu * a / K₁) * up yhat -
    (rhoF * cF * b / Real.sqrt K₁) * up yhat ^ 2

/-- Definitional unfolding lemma for `dimPorousODE`. -/
theorem dimPorousODE_def (G muEff mu a b K₁ rhoF cF : ℝ) (up : ℝ → ℝ) (yhat : ℝ) :
    dimPorousODE G muEff mu a b K₁ rhoF cF up yhat =
      G + muEff * deriv (deriv up) yhat - (mu * a / K₁) * up yhat -
        (rhoF * cF * b / Real.sqrt K₁) * up yhat ^ 2 :=
  rfl

/-- Dimensional wall and Ochoa–Tapia interface boundary conditions. -/
@[expose]
noncomputable def dimBoundaryConds
    (H lam Uhat muEff mu A beta b K₁ : ℝ) (uf up : ℝ → ℝ) : Prop :=
  uf H = Uhat ∧
  up 0 = 0 ∧
  uf (lam * H) = up (lam * H) ∧
  muEff * deriv up (lam * H) - dimViscosity mu A lam H (lam * H) * deriv uf (lam * H) =
    mu * beta * (up (lam * H) * b / Real.sqrt K₁)

/-- Definitional unfolding lemma for `dimBoundaryConds`. -/
theorem dimBoundaryConds_def
    (H lam Uhat muEff mu A beta b K₁ : ℝ) (uf up : ℝ → ℝ) :
    dimBoundaryConds H lam Uhat muEff mu A beta b K₁ uf up ↔
      uf H = Uhat ∧
      up 0 = 0 ∧
      uf (lam * H) = up (lam * H) ∧
      muEff * deriv up (lam * H) - dimViscosity mu A lam H (lam * H) * deriv uf (lam * H) =
        mu * beta * (up (lam * H) * b / Real.sqrt K₁) :=
  Iff.rfl

/-- Non-dimensional fluid-layer differential operator:
`d/dy ((1 + f (y - \lambda)) du_f / dy) + Q`. -/
@[expose]
noncomputable def nondimFluidODE (f lam Q : ℝ) (uf : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (fun t ↦ (1 + f * (t - lam)) * deriv uf t) y + Q

/-- Definitional unfolding lemma for `nondimFluidODE`. -/
theorem nondimFluidODE_def (f lam Q : ℝ) (uf : ℝ → ℝ) (y : ℝ) :
    nondimFluidODE f lam Q uf y =
      deriv (fun t ↦ (1 + f * (t - lam)) * deriv uf t) y + Q :=
  rfl

/-- Non-dimensional porous-layer differential operator:
`1 + M d^2 u_p / dy^2 - \epsilon^2 a u_p - F b \epsilon u_p^2`. -/
@[expose]
noncomputable def nondimPorousODE (M a F b ε : ℝ) (up : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 + M * deriv (deriv up) y - ε ^ 2 * a * up y - F * b * ε * up y ^ 2

/-- Definitional unfolding lemma for `nondimPorousODE`. -/
theorem nondimPorousODE_def (M a F b ε : ℝ) (up : ℝ → ℝ) (y : ℝ) :
    nondimPorousODE M a F b ε up y =
      1 + M * deriv (deriv up) y - ε ^ 2 * a * up y - F * b * ε * up y ^ 2 :=
  rfl

/-- Repaired non-dimensional Ochoa–Tapia interface stress-jump condition (Eq. (22)
corrected from Eq. (9)):
`M du_p / dy - [1 + f (y - \lambda)] du_f / dy = (\beta b / \sqrt{Da}) u_p` at `y = \lambda`. -/
@[expose]
noncomputable def nondimStressJumpRepaired
    (M f lam beta b Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) : Prop :=
  M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * b / Real.sqrt Da) * up y

/-- Definitional unfolding lemma for `nondimStressJumpRepaired`. -/
theorem nondimStressJumpRepaired_def
    (M f lam beta b Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) :
    nondimStressJumpRepaired M f lam beta b Da uf up y ↔
      M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * b / Real.sqrt Da) * up y :=
  Iff.rfl

/-- Literal printed non-dimensional interface stress-jump condition in Eq. (22) with
transverse factor `d` in place of axial factor `b`:
`M du_p / dy - [1 + f (y - \lambda)] du_f / dy = (\beta d / \sqrt{Da}) u_p`. -/
@[expose]
noncomputable def nondimStressJumpPrinted
    (M f lam beta d Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) : Prop :=
  M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * d / Real.sqrt Da) * up y

/-- Definitional unfolding lemma for `nondimStressJumpPrinted`. -/
theorem nondimStressJumpPrinted_def
    (M f lam beta d Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) :
    nondimStressJumpPrinted M f lam beta d Da uf up y ↔
      M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * d / Real.sqrt Da) * up y :=
  Iff.rfl

/-- Repaired non-dimensional wall and interface boundary conditions (Eqs. (21)–(23)). -/
@[expose]
noncomputable def nondimBoundaryConds
    (U lam M f beta b Da : ℝ) (uf up : ℝ → ℝ) : Prop :=
  uf 1 = U ∧
  uf lam = up lam ∧
  nondimStressJumpRepaired M f lam beta b Da uf up lam ∧
  up 0 = 0

/-- Definitional unfolding lemma for `nondimBoundaryConds`. -/
theorem nondimBoundaryConds_def
    (U lam M f beta b Da : ℝ) (uf up : ℝ → ℝ) :
    nondimBoundaryConds U lam M f beta b Da uf up ↔
      uf 1 = U ∧
      uf lam = up lam ∧
      nondimStressJumpRepaired M f lam beta b Da uf up lam ∧
      up 0 = 0 :=
  Iff.rfl

/-- Literal printed non-dimensional wall and interface boundary conditions (Eqs. (21)–(23)). -/
@[expose]
noncomputable def nondimBoundaryCondsPrinted
    (U lam M f beta d Da : ℝ) (uf up : ℝ → ℝ) : Prop :=
  uf 1 = U ∧
  uf lam = up lam ∧
  nondimStressJumpPrinted M f lam beta d Da uf up lam ∧
  up 0 = 0

/-- Definitional unfolding lemma for `nondimBoundaryCondsPrinted`. -/
theorem nondimBoundaryCondsPrinted_def
    (U lam M f beta d Da : ℝ) (uf up : ℝ → ℝ) :
    nondimBoundaryCondsPrinted U lam M f beta d Da uf up ↔
      uf 1 = U ∧
      uf lam = up lam ∧
      nondimStressJumpPrinted M f lam beta d Da uf up lam ∧
      up 0 = 0 :=
  Iff.rfl

/-- Non-dimensional velocity scaling map:
`u(y) = \hat{u}(H y) / (G H^2 / \mu)`. -/
@[expose]
noncomputable def toNondimVel (G H mu : ℝ) (uhat : ℝ → ℝ) (y : ℝ) : ℝ :=
  uhat (H * y) / (G * H ^ 2 / mu)

/-- Definitional unfolding lemma for `toNondimVel`. -/
theorem toNondimVel_def (G H mu : ℝ) (uhat : ℝ → ℝ) (y : ℝ) :
    toNondimVel G H mu uhat y = uhat (H * y) / (G * H ^ 2 / mu) :=
  rfl

/-- Dimensional velocity reconstruction map:
`\hat{u}(\hat{y}) = (G H^2 / \mu) u(\hat{y} / H)`. -/
@[expose]
noncomputable def toDimVel (G H mu : ℝ) (u : ℝ → ℝ) (yhat : ℝ) : ℝ :=
  (G * H ^ 2 / mu) * u (yhat / H)

/-- Definitional unfolding lemma for `toDimVel`. -/
theorem toDimVel_def (G H mu : ℝ) (u : ℝ → ℝ) (yhat : ℝ) :
    toDimVel G H mu u yhat = (G * H ^ 2 / mu) * u (yhat / H) :=
  rfl

/-- Round-trip inverse identity `toDimVel G H mu (toNondimVel G H mu uhat) = uhat` whenever
`G ≠ 0`, `H ≠ 0`, and `mu ≠ 0`. -/
theorem toDimVel_toNondimVel {G H mu : ℝ} (hG : G ≠ 0) (hH : H ≠ 0) (hmu : mu ≠ 0)
    (uhat : ℝ → ℝ) :
    toDimVel G H mu (toNondimVel G H mu uhat) = uhat := by
  ext yhat
  rw [toDimVel_def, toNondimVel_def, mul_div_cancel₀ _ hH]
  field_simp [hG, hH, hmu]

private lemma deriv_comp_const_mul (g : ℝ → ℝ) {H : ℝ} (hH : H ≠ 0) (y : ℝ) :
    deriv (fun t ↦ g (H * t)) y = deriv g (H * y) * H := by
  by_cases hd : DifferentiableAt ℝ g (H * y)
  · have hg : HasDerivAt (fun t : ℝ ↦ H * t) (H * 1) y := (hasDerivAt_id' y).const_mul H
    have hc : HasDerivAt (fun t : ℝ ↦ g (H * t)) (deriv g (H * y) * (H * 1)) y :=
      HasDerivAt.comp y hd.hasDerivAt hg
    rw [hc.deriv, mul_one]
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ g (H * t)) y := by
      intro hc
      have hinv : ((fun t ↦ g (H * t)) ∘ fun z : ℝ ↦ z / H) = g := by
        ext z
        exact congrArg g (mul_div_cancel₀ z hH)
      have hdiv : DifferentiableAt ℝ (fun z ↦ z / H) (H * y) :=
        differentiableAt_id.div_const H
      have hc' : DifferentiableAt ℝ (fun t ↦ g (H * t)) (H * y / H) := by
        rwa [mul_div_cancel_left₀ y hH]
      have hcomp : DifferentiableAt ℝ ((fun t ↦ g (H * t)) ∘ fun z : ℝ ↦ z / H) (H * y) :=
        hc'.comp (H * y) hdiv
      rw [hinv] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, zero_mul]

/-- First-derivative scaling law `d(toNondimVel G H mu uhat)/dy (y) =
(\mu / (G H)) uhat'(H y)` for `H ≠ 0`. -/
theorem deriv_toNondimVel {G H mu : ℝ} (hH : H ≠ 0) (uhat : ℝ → ℝ) (y : ℝ) :
    deriv (toNondimVel G H mu uhat) y = (mu / (G * H)) * deriv uhat (H * y) := by
  have hscale : toNondimVel G H mu uhat = fun t : ℝ ↦ (mu / (G * H ^ 2)) * uhat (H * t) := by
    ext t
    rw [toNondimVel_def]
    field_simp
  rw [hscale, deriv_const_mul_field, deriv_comp_const_mul uhat hH y]
  calc
    (mu / (G * H ^ 2)) * (deriv uhat (H * y) * H)
      = (mu / (G * H)) * deriv uhat (H * y) := by field_simp [hH]

/-- Second-derivative scaling law `d^2(toNondimVel G H mu uhat)/dy^2 (y) =
(\mu / G) uhat''(H y)` for `H ≠ 0`. -/
theorem deriv_deriv_toNondimVel {G H mu : ℝ} (hH : H ≠ 0) (uhat : ℝ → ℝ) (y : ℝ) :
    deriv (deriv (toNondimVel G H mu uhat)) y = (mu / G) * deriv (deriv uhat) (H * y) := by
  have hfn : deriv (toNondimVel G H mu uhat) =
      fun t : ℝ ↦ (mu / (G * H)) * deriv uhat (H * t) := by
    ext t; exact deriv_toNondimVel hH uhat t
  rw [hfn, deriv_const_mul_field, deriv_comp_const_mul (deriv uhat) hH y]
  field_simp [hH]

/-- Equivalence between the dimensional fluid ODE at `\hat{y} = H y` and the
non-dimensional fluid ODE at `y` for any `CompositePorousChannel`. -/
theorem dimFluidODE_iff_nondimFluidODE (ch : CompositePorousChannel)
    (ufhat : ℝ → ℝ) (y : ℝ) :
    dimFluidODE ch.mu ch.A ch.lam ch.H ch.Qhat ufhat (ch.H * y) = 0 ↔
      nondimFluidODE ch.viscosityGradParam ch.lam ch.pressureGradRatio
        (toNondimVel ch.G ch.H ch.mu ufhat) y = 0 := by
  have hH : ch.H ≠ 0 := ch.hH.ne'
  have hG : ch.G ≠ 0 := ch.hG.ne'
  have hmu : ch.mu ≠ 0 := ch.hmu.ne'
  have hflux : (fun t : ℝ ↦ (1 + ch.viscosityGradParam * (t - ch.lam)) *
      deriv (toNondimVel ch.G ch.H ch.mu ufhat) t) =
      fun t : ℝ ↦ (1 / (ch.G * ch.H)) *
        (dimViscosity ch.mu ch.A ch.lam ch.H (ch.H * t) * deriv ufhat (ch.H * t)) := by
    ext t
    rw [deriv_toNondimVel hH ufhat t, dimViscosity_def,
      CompositePorousChannel.viscosityGradParam_def]
    field_simp [hG, hH, hmu]
  have hscale :
      nondimFluidODE ch.viscosityGradParam ch.lam ch.pressureGradRatio
        (toNondimVel ch.G ch.H ch.mu ufhat) y =
      (1 / ch.G) * dimFluidODE ch.mu ch.A ch.lam ch.H ch.Qhat ufhat (ch.H * y) := by
    rw [nondimFluidODE_def, dimFluidODE_def, hflux, deriv_const_mul_field,
      CompositePorousChannel.pressureGradRatio_def]
    set flux : ℝ → ℝ := fun z ↦ dimViscosity ch.mu ch.A ch.lam ch.H z * deriv ufhat z
    rw [deriv_comp_const_mul flux hH y]
    field_simp [hG, hH]
    ring
  rw [hscale, mul_eq_zero]
  simp [hG]

/-- Equivalence between the dimensional porous Brinkman–Forchheimer–Darcy ODE at
`\hat{y} = H y` and the non-dimensional porous ODE at `y` for any
`CompositePorousChannel`. -/
theorem dimPorousODE_iff_nondimPorousODE (ch : CompositePorousChannel)
    (uphat : ℝ → ℝ) (y : ℝ) :
    dimPorousODE ch.G ch.muEff ch.mu ch.coeffA ch.coeffB ch.K₁ ch.rhoF ch.cF uphat (ch.H * y) = 0 ↔
      nondimPorousODE ch.viscosityRatio ch.coeffA ch.forchheimerNumber ch.coeffB ch.shapeParam
        (toNondimVel ch.G ch.H ch.mu uphat) y = 0 := by
  have hH : ch.H ≠ 0 := ch.hH.ne'
  have hG : ch.G ≠ 0 := ch.hG.ne'
  have hmu : ch.mu ≠ 0 := ch.hmu.ne'
  have hK₁ : ch.K₁ ≠ 0 := ch.hK₁.ne'
  have hsK₁ : Real.sqrt ch.K₁ ≠ 0 := (Real.sqrt_pos.mpr ch.hK₁).ne'
  have hsDa : Real.sqrt (ch.K₁ / ch.H ^ 2) = Real.sqrt ch.K₁ / ch.H := by
    rw [Real.sqrt_div ch.hK₁.le, Real.sqrt_sq ch.hH.le]
  have hsqK₁ : Real.sqrt ch.K₁ ^ 2 = ch.K₁ := Real.sq_sqrt ch.hK₁.le
  have hscale :
      nondimPorousODE ch.viscosityRatio ch.coeffA ch.forchheimerNumber ch.coeffB ch.shapeParam
        (toNondimVel ch.G ch.H ch.mu uphat) y =
      (1 / ch.G) * dimPorousODE ch.G ch.muEff ch.mu ch.coeffA ch.coeffB
        ch.K₁ ch.rhoF ch.cF uphat (ch.H * y) := by
    rw [nondimPorousODE_def, dimPorousODE_def, deriv_deriv_toNondimVel hH uphat y, toNondimVel_def,
      CompositePorousChannel.viscosityRatio_def, CompositePorousChannel.forchheimerNumber_def,
      CompositePorousChannel.shapeParam_def, CompositePorousChannel.darcyNumber_def, hsDa]
    have hpre :
        1 + (ch.muEff / ch.mu) * ((ch.mu / ch.G) * deriv (deriv uphat) (ch.H * y)) -
          (1 / (Real.sqrt ch.K₁ / ch.H)) ^ 2 * ch.coeffA *
            (uphat (ch.H * y) / (ch.G * ch.H ^ 2 / ch.mu)) -
          (ch.cF * ch.rhoF * ch.G * ch.H ^ 3 / ch.mu ^ 2) * ch.coeffB *
            (1 / (Real.sqrt ch.K₁ / ch.H)) *
            (uphat (ch.H * y) / (ch.G * ch.H ^ 2 / ch.mu)) ^ 2 =
        1 + (ch.muEff / ch.G) * deriv (deriv uphat) (ch.H * y) -
          (ch.mu * ch.coeffA / (ch.G * Real.sqrt ch.K₁ ^ 2)) * uphat (ch.H * y) -
          (ch.rhoF * ch.cF * ch.coeffB / (ch.G * Real.sqrt ch.K₁)) * uphat (ch.H * y) ^ 2 := by
      field_simp [hG, hH, hmu, hK₁, hsK₁]
    rw [hpre, hsqK₁]
    field_simp [hG, hK₁, hsK₁]
  rw [hscale, mul_eq_zero]
  simp [hG]

/-- Equivalence between the dimensional boundary/Ochoa–Tapia interface conditions and the
repaired non-dimensional boundary/interface conditions
(Eqs. (21)–(23)) for any `CompositePorousChannel`. -/
theorem dimBoundaryConds_iff_nondimBoundaryConds (ch : CompositePorousChannel)
    (ufhat uphat : ℝ → ℝ) :
    dimBoundaryConds ch.H ch.lam ch.Uhat ch.muEff ch.mu ch.A ch.beta ch.coeffB ch.K₁ ufhat uphat ↔
      nondimBoundaryConds ch.upperPlateVel ch.lam ch.viscosityRatio ch.viscosityGradParam
        ch.beta ch.coeffB ch.darcyNumber
        (toNondimVel ch.G ch.H ch.mu ufhat) (toNondimVel ch.G ch.H ch.mu uphat) := by
  have hH : ch.H ≠ 0 := ch.hH.ne'
  have hG : ch.G ≠ 0 := ch.hG.ne'
  have hmu : ch.mu ≠ 0 := ch.hmu.ne'
  have hsK₁ : Real.sqrt ch.K₁ ≠ 0 := (Real.sqrt_pos.mpr ch.hK₁).ne'
  have hscale_ne : ch.G * ch.H ^ 2 / ch.mu ≠ 0 := by positivity
  have hsDa : Real.sqrt (ch.K₁ / ch.H ^ 2) = Real.sqrt ch.K₁ / ch.H := by
    rw [Real.sqrt_div ch.hK₁.le, Real.sqrt_sq ch.hH.le]
  rw [dimBoundaryConds_def, nondimBoundaryConds_def, nondimStressJumpRepaired_def]
  have h1 : ufhat ch.H = ch.Uhat ↔
      toNondimVel ch.G ch.H ch.mu ufhat 1 = ch.upperPlateVel := by
    rw [toNondimVel_def, mul_one, CompositePorousChannel.upperPlateVel_def,
      div_left_inj₀ hscale_ne]
  have h2 : ufhat (ch.lam * ch.H) = uphat (ch.lam * ch.H) ↔
      toNondimVel ch.G ch.H ch.mu ufhat ch.lam = toNondimVel ch.G ch.H ch.mu uphat ch.lam := by
    rw [toNondimVel_def, toNondimVel_def, mul_comm ch.H ch.lam, div_left_inj₀ hscale_ne]
  have h3 :
      (ch.muEff * deriv uphat (ch.lam * ch.H) -
        dimViscosity ch.mu ch.A ch.lam ch.H (ch.lam * ch.H) * deriv ufhat (ch.lam * ch.H) =
        ch.mu * ch.beta * (uphat (ch.lam * ch.H) * ch.coeffB / Real.sqrt ch.K₁)) ↔
      (ch.viscosityRatio * deriv (toNondimVel ch.G ch.H ch.mu uphat) ch.lam -
        (1 + ch.viscosityGradParam * (ch.lam - ch.lam)) *
          deriv (toNondimVel ch.G ch.H ch.mu ufhat) ch.lam =
        (ch.beta * ch.coeffB / Real.sqrt ch.darcyNumber) *
          toNondimVel ch.G ch.H ch.mu uphat ch.lam) := by
    rw [deriv_toNondimVel hH uphat ch.lam, deriv_toNondimVel hH ufhat ch.lam, toNondimVel_def,
      dimViscosity_interface, CompositePorousChannel.viscosityRatio_def,
      CompositePorousChannel.darcyNumber_def, hsDa, mul_comm ch.H ch.lam, sub_self, mul_zero,
      add_zero, one_mul]
    have hmul :
        (ch.muEff / ch.mu * (ch.mu / (ch.G * ch.H) * deriv uphat (ch.lam * ch.H)) -
          ch.mu / (ch.G * ch.H) * deriv ufhat (ch.lam * ch.H) =
          ch.beta * ch.coeffB / (Real.sqrt ch.K₁ / ch.H) *
            (uphat (ch.lam * ch.H) / (ch.G * ch.H ^ 2 / ch.mu))) ↔
        (ch.G * ch.H) *
          (ch.muEff / ch.mu * (ch.mu / (ch.G * ch.H) * deriv uphat (ch.lam * ch.H)) -
            ch.mu / (ch.G * ch.H) * deriv ufhat (ch.lam * ch.H)) =
        (ch.G * ch.H) *
          (ch.beta * ch.coeffB / (Real.sqrt ch.K₁ / ch.H) *
            (uphat (ch.lam * ch.H) / (ch.G * ch.H ^ 2 / ch.mu))) :=
      (mul_right_inj' (mul_ne_zero hG hH)).symm
    rw [hmul]
    have hlhs :
        (ch.G * ch.H) *
          (ch.muEff / ch.mu * (ch.mu / (ch.G * ch.H) * deriv uphat (ch.lam * ch.H)) -
            ch.mu / (ch.G * ch.H) * deriv ufhat (ch.lam * ch.H)) =
        ch.muEff * deriv uphat (ch.lam * ch.H) -
          ch.mu * deriv ufhat (ch.lam * ch.H) := by
      field_simp [hG, hH, hmu]
    have hrhs :
        (ch.G * ch.H) *
          (ch.beta * ch.coeffB / (Real.sqrt ch.K₁ / ch.H) *
            (uphat (ch.lam * ch.H) / (ch.G * ch.H ^ 2 / ch.mu))) =
        ch.mu * ch.beta * (uphat (ch.lam * ch.H) * ch.coeffB / Real.sqrt ch.K₁) := by
      field_simp [hG, hH, hmu, hsK₁]
    rw [hlhs, hrhs]
  have h4 : uphat 0 = 0 ↔ toNondimVel ch.G ch.H ch.mu uphat 0 = 0 := by
    rw [toNondimVel_def, mul_zero, div_eq_zero_iff]
    simp [hscale_ne]
  tauto

/-- Master equivalence theorem showing that a pair of dimensional velocity profiles
`(\hat{u}_f, \hat{u}_p)` solves the coupled dimensional governing ODEs and boundary/interface
conditions on `ch : CompositePorousChannel` if and only if their non-dimensional rescalings
`(u_f, u_p)` solve the coupled non-dimensional ODEs and repaired boundary/interface conditions. -/
theorem channel_governing_system_iff_nondim (ch : CompositePorousChannel)
    (ufhat uphat : ℝ → ℝ) :
    ((∀ y ∈ Set.Icc ch.lam 1,
        dimFluidODE ch.mu ch.A ch.lam ch.H ch.Qhat ufhat (ch.H * y) = 0) ∧
     (∀ y ∈ Set.Icc (0 : ℝ) ch.lam,
        dimPorousODE ch.G ch.muEff ch.mu ch.coeffA ch.coeffB ch.K₁ ch.rhoF ch.cF
          uphat (ch.H * y) = 0) ∧
     dimBoundaryConds ch.H ch.lam ch.Uhat ch.muEff ch.mu ch.A ch.beta ch.coeffB ch.K₁
       ufhat uphat) ↔
    ((∀ y ∈ Set.Icc ch.lam 1,
        nondimFluidODE ch.viscosityGradParam ch.lam ch.pressureGradRatio
          (toNondimVel ch.G ch.H ch.mu ufhat) y = 0) ∧
     (∀ y ∈ Set.Icc (0 : ℝ) ch.lam,
        nondimPorousODE ch.viscosityRatio ch.coeffA ch.forchheimerNumber ch.coeffB ch.shapeParam
          (toNondimVel ch.G ch.H ch.mu uphat) y = 0) ∧
     nondimBoundaryConds ch.upperPlateVel ch.lam ch.viscosityRatio ch.viscosityGradParam
       ch.beta ch.coeffB ch.darcyNumber
       (toNondimVel ch.G ch.H ch.mu ufhat) (toNondimVel ch.G ch.H ch.mu uphat)) := by
  simp only [dimFluidODE_iff_nondimFluidODE ch, dimPorousODE_iff_nondimPorousODE ch,
    dimBoundaryConds_iff_nondimBoundaryConds ch]

/-- **Erratum 1 counterexample**: On the benchmark Table 2 Scenario 1 Case 2
channel (`K = 1, \varphi = 0, Da = 0.01`) equipped with stress-jump parameter `\beta = 1 / 2` and
velocity profiles `u_f(y) = 1`, `u_p(y) = 6 y^2 - y` (satisfying `u_p(0) = 0`,
`u_f(1/2) = u_p(1/2) = 1`, `u_f(1) = 1`, and `u_p'(1/2) = 5`), the dimensional Ochoa–Tapia
stress-jump condition holds identically and is equivalent to
`nondimStressJumpRepaired` (`\beta b / \sqrt{Da} = 5`), whereas the printed non-dimensional
condition `nondimStressJumpPrinted` (`\beta d / \sqrt{Da} = 0`) fails (`5 ≠ 0`). -/
theorem erratum_nondim_stressJump_counterexample :
    let ch := mkUnitChannel (1 / 100) 1 0 1 1 (1 / 2)
      (by norm_num) one_pos one_pos zero_le_one
    let uf : ℝ → ℝ := fun _ ↦ 1
    let up : ℝ → ℝ := fun y ↦ 6 * y ^ 2 - y
    let ufhat := toDimVel ch.G ch.H ch.mu uf
    let uphat := toDimVel ch.G ch.H ch.mu up
    dimBoundaryConds ch.H ch.lam ch.Uhat ch.muEff ch.mu ch.A ch.beta ch.coeffB ch.K₁ ufhat uphat ∧
    nondimBoundaryConds ch.upperPlateVel ch.lam ch.viscosityRatio ch.viscosityGradParam
      ch.beta ch.coeffB ch.darcyNumber uf up ∧
    ¬ nondimBoundaryCondsPrinted ch.upperPlateVel ch.lam ch.viscosityRatio ch.viscosityGradParam
      ch.beta ch.coeffD ch.darcyNumber uf up := by
  dsimp only
  set ch := mkUnitChannel (1 / 100) 1 0 1 1 (1 / 2)
    (by norm_num) one_pos one_pos zero_le_one
  set uf : ℝ → ℝ := fun _ ↦ 1
  set up : ℝ → ℝ := fun y ↦ 6 * y ^ 2 - y
  have huf_back : toNondimVel ch.G ch.H ch.mu (toDimVel ch.G ch.H ch.mu uf) = uf := by
    ext y
    rw [toNondimVel_def, toDimVel_def]
    have hH : ch.H ≠ 0 := ch.hH.ne'
    have hG : ch.G ≠ 0 := ch.hG.ne'
    have hmu : ch.mu ≠ 0 := ch.hmu.ne'
    field_simp [hH, hG, hmu]
  have hup_back : toNondimVel ch.G ch.H ch.mu (toDimVel ch.G ch.H ch.mu up) = up := by
    ext y
    rw [toNondimVel_def, toDimVel_def]
    have hH : ch.H ≠ 0 := ch.hH.ne'
    have hG : ch.G ≠ 0 := ch.hG.ne'
    have hmu : ch.mu ≠ 0 := ch.hmu.ne'
    field_simp [hH, hG, hmu]
  have hnd := mkUnitChannel_nondim (1 / 100) 1 0 1 1 (1 / 2)
    (by norm_num) one_pos one_pos zero_le_one
  have hb : ch.coeffB = 1 := by
    rw [CompositePorousChannel.coeffB_def, hnd.2.1, hnd.2.2.1, anisotropyB_def]
    norm_num
  have hd : ch.coeffD = 0 := by
    rw [CompositePorousChannel.coeffD_def, hnd.2.1, hnd.2.2.1, anisotropyD_def]
    norm_num
  have hsDa : Real.sqrt ch.darcyNumber = 1 / 10 := by
    rw [hnd.1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  have hlam : ch.lam = 1 / 2 := rfl
  have hdup : deriv up ch.lam = 5 := by
    have hhas := ((hasDerivAt_pow 2 ch.lam).const_mul 6).sub (hasDerivAt_id' ch.lam)
    change deriv ((fun y : ℝ ↦ 6 * y ^ 2) - fun x : ℝ ↦ x) ch.lam = 5
    rw [hhas.deriv, hlam]
    norm_num
  have hduf : deriv uf ch.lam = 0 := deriv_const ch.lam 1
  have hnondim : nondimBoundaryConds ch.upperPlateVel ch.lam ch.viscosityRatio
      ch.viscosityGradParam ch.beta ch.coeffB ch.darcyNumber uf up := by
    rw [nondimBoundaryConds_def, nondimStressJumpRepaired_def, hnd.2.2.2.2.2.2.2,
      hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hb, hsDa, hdup, hduf]
    have hbeta : ch.beta = 1 / 2 := rfl
    rw [hbeta]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp only [uf, up, hlam]
      norm_num
    · simp only [up, hlam]
      norm_num
    · simp only [up]
      norm_num
  have hdim : dimBoundaryConds ch.H ch.lam ch.Uhat ch.muEff ch.mu ch.A ch.beta ch.coeffB ch.K₁
      (toDimVel ch.G ch.H ch.mu uf) (toDimVel ch.G ch.H ch.mu up) := by
    rw [dimBoundaryConds_iff_nondimBoundaryConds, huf_back, hup_back]
    exact hnondim
  refine ⟨hdim, hnondim, ?_⟩
  rintro ⟨_, _, hjump_print, _⟩
  rw [nondimStressJumpPrinted_def, hnd.2.2.2.2.1, hnd.2.2.2.2.2.2.1, hd, hsDa, hdup, hduf]
    at hjump_print
  simp only [up, hlam] at hjump_print
  norm_num at hjump_print

attribute [nolint defsWithUnderscore]
  dimViscosity fluidContinuity2D fluidMomentum2DX fluidMomentum2DY porousContinuity2D
  porousMomentum2D dimFluidODE dimPorousODE dimBoundaryConds nondimFluidODE nondimPorousODE
  nondimStressJumpRepaired nondimStressJumpPrinted nondimBoundaryConds nondimBoundaryCondsPrinted
  toNondimVel toDimVel

end Papers.arxiv_2510_08745
