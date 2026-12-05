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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Governing Two-Layer Hydrodynamic Equations, Pressure Gradients, and Non-Dimensionalization

Formalization of the two-dimensional steady incompressible Navier–Stokes equations with
depth-dependent viscosity (`\label{eq1}`–`\label{eq2}`), the
two-dimensional Brinkman–Forchheimer–extended Darcy equations with second-rank anisotropic
permeability tensor (`\label{eq3}`–`\label{eq4}`), their unidirectional Couette–Poiseuille
reduction (`\label{eq6}`–`\label{eq11}`), constancy of the axial pressure gradients via
Schwarz's mixed-partial symmetry (`\label{eq12}`–`\label{eq13}`), the dimensional wall and
Ochoa–Tapia interface jump conditions,
exact equivalence with the non-dimensional boundary value problem (`\label{nondim1}`–
`\label{nondim6}`), and the interface stress-jump erratum counterexample
from Sections 2–3 of Karmakar and Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `dimViscosity`, `dimViscosity_interface`, `dimViscosity_pos_of_Icc`: Depth-dependent fluid
  viscosity `\mu_f(\hat{y}) = \mu [1 + A (\hat{y} - \lambda H)]`.
- `fluidContinuity2D`, `fluidMomentum2DX`, `fluidMomentum2DY`, `porousContinuity2D`,
  `porousMomentum2D`: Full 2D continuity, variable-viscosity Navier–Stokes, and tensorial
  Brinkman–Forchheimer–Darcy equations (`\label{eq1}`–`\label{eq4}`).
- `fluidContinuity2D_unidirectional`, `fluidMomentum2D_unidirectional`,
  `porousContinuity2D_unidirectional`, `porousMomentum2D_unidirectional`: Reduction of the 2D
  coupled system under unidirectional fully developed flow `\hat{v}_f = \hat{v}_p = 0` to Eqs.
  `\label{eq6}`–`\label{eq11}`.
- `fluid_axial_pressure_grad_const`, `porous_axial_pressure_grad_const`: Proof via Schwarz's
  mixed-partial theorem (`ContDiffAt.isSymmSndFDerivAt`) that the axial pressure gradients
  `\partial \hat{P}_f / \partial \hat{x} = -\hat{Q}` and
  `\partial \hat{P}_p / \partial \hat{x} = -G` are constant (`\label{eq8}`, `\label{eq12}`–
  `\label{eq13}`).
- `dimFluidODE`, `dimPorousODE`, `dimBoundaryConds`, `nondimFluidODE`, `nondimPorousODE`,
  `nondimBoundaryConds`, `nondimBoundaryCondsPrinted`, `toNondimVel`, `toDimVel`,
  `channel_governing_system_iff_nondim`: Dimensional and non-dimensional ODE/boundary operators
  (`\label{nondim1}`–`\label{nondim6}`) and exact scaling equivalences for any
  `CompositePorousChannel`.
- `erratum_nondim_stressJump_counterexample`: Concrete counterexample on benchmark Table 2
  parameters (`K = 1, \varphi = 0, Da = 0.01, \beta = 1 / 2`) demonstrating that the printed
  non-dimensional stress jump `\beta d / \sqrt{Da}` in `\label{nondim5}` fails to match the
  dimensional Ochoa–Tapia condition `\label{eqbcs4}`, whereas `\beta b / \sqrt{Da}` matches it
  identically.

## Source correspondence
- `\label{eq1}`–`\label{eq2}`: `fluidContinuity2D`, `fluidMomentum2DX`, `fluidMomentum2DY`.
- `\label{eq3}`–`\label{eq4}`: `porousContinuity2D`, `porousMomentum2D`.
- `\label{eq5_viscosity}`: `dimViscosity`, `dimViscosity_def`, `dimViscosity_apply`,
  `dimViscosity_interface`, `dimViscosity_pos_of_Icc`.
- `\label{eq6}`–`\label{eq11}`: `fluidContinuity2D_unidirectional`,
  `fluidMomentum2D_unidirectional`, `porousContinuity2D_unidirectional`,
  `porousMomentum2D_unidirectional`.
- `\label{eq12}`–`\label{eq13}`: `fluid_axial_pressure_grad_const`,
  `porous_axial_pressure_grad_const`.
- `\label{eqbcs1}`, `\label{nondim1}`–`\label{nondim6}`:
  `dimFluidODE`, `dimPorousODE`, `dimBoundaryConds`, `nondimFluidODE`, `nondimPorousODE`,
  `nondimBoundaryConds`, `dimFluidODE_iff_nondimFluidODE`, `dimPorousODE_iff_nondimPorousODE`,
  `dimBoundaryConds_iff_nondimBoundaryConds`, `channel_governing_system_iff_nondim`.

## Formalization Notes
In `\label{nondim5}`, the source preprint prints `\beta d / \sqrt{Da} u_p` in place of
`\beta b / \sqrt{Da} u_p` from the dimensional Ochoa–Tapia jump condition `\label{eqbcs4}`
(`erratum_nondim_stressJump_counterexample`).
-/

@[expose] public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2510_08745

/-! ### Depth-Dependent Viscosity and 2D Coupled Governing Equations -/

/-- Depth-dependent Newtonian viscosity `\mu_f(\hat{y}) = \mu [1 + A (\hat{y} - \lambda H)]`
in the upper free-fluid layer (`\lambda H \le \hat{y} \le H`). -/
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
noncomputable def porousContinuity2D (up vp : ℝ → ℝ → ℝ) (xhat yhat : ℝ) : ℝ :=
  deriv (fun x ↦ up x yhat) xhat + deriv (fun y ↦ vp xhat y) yhat

/-- Two-dimensional vector Brinkman–Forchheimer–extended Darcy momentum equation residual
`-\hat{\nabla}\hat{P}_p + \mu_{\mathrm{eff}}\hat{\nabla}^2\hat{\mathbf{V}}_p -
\mu \overline{\mathbf{K}}^{-1}\hat{\mathbf{V}}_p -
c_F \rho_f \overline{\mathbf{K}}^{-1/2}|\hat{\mathbf{V}}_p|\hat{\mathbf{V}}_p`. -/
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

/-! ### Unidirectional Flow Reduction (`\label{eq6}`–`\label{eq11}`) -/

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
equation reduces componentwise to Eqs. `\label{eq10}` and `\label{eq11}` with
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

private lemma deriv_fst_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t ↦ f (t, y)) x = fderiv ℝ f (x, y) ((1 : ℝ), (0 : ℝ)) := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((hf (x, y)).hasFDerivAt.comp_hasDerivAt x hpath).deriv

private lemma deriv_snd_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun s ↦ f (x, s)) y = fderiv ℝ f (x, y) ((0 : ℝ), (1 : ℝ)) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((hf (x, y)).hasFDerivAt.comp_hasDerivAt y hpath).deriv

private lemma fderiv_apply_const {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ 2 P) (w q v : ℝ × ℝ) :
    fderiv ℝ (fun r ↦ fderiv ℝ P r w) q v = fderiv ℝ (fderiv ℝ P) q v w := by
  have hcomp :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q
      ((hP.fderiv_right (by decide)).differentiable one_ne_zero q).hasFDerivAt).fderiv
  exact DFunLike.congr_fun hcomp v

private lemma fderiv_comp_basis_fst
    {f : ℝ × ℝ → ℝ} (hf2 : ContDiff ℝ 2 f) (w : ℝ × ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q w) p ((1 : ℝ), (0 : ℝ)) =
      deriv (fun t ↦ fderiv ℝ f (t, p.2) w) p.1 := by
  have hf1 : Differentiable ℝ (fun q ↦ fderiv ℝ f q w) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hf2.fderiv_right (by decide))).differentiable
      one_ne_zero
  exact (deriv_fst_eq_fderiv hf1 p.1 p.2).symm

private lemma fderiv_comp_basis_snd
    {f : ℝ × ℝ → ℝ} (hf2 : ContDiff ℝ 2 f) (w : ℝ × ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q w) p ((0 : ℝ), (1 : ℝ)) =
      deriv (fun s ↦ fderiv ℝ f (p.1, s) w) p.2 := by
  have hf1 : Differentiable ℝ (fun q ↦ fderiv ℝ f q w) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hf2.fderiv_right (by decide))).differentiable
      one_ne_zero
  exact (deriv_snd_eq_fderiv hf1 p.1 p.2).symm

/-- Constancy of the axial pressure gradient `\partial \hat{P}_f / \partial \hat{x} = -\hat{Q}` in
the fluid layer: for any `C ^ 2` pressure field `\hat{P}_f : ℝ × ℝ → ℝ` whose transverse partial
derivative vanishes and whose axial partial derivative is independent of `\hat{x}`
(as forced by `\label{eq7}`), `\partial \hat{P}_f / \partial \hat{x}` is globally constant. -/
theorem fluid_axial_pressure_grad_const
    {Pf : ℝ × ℝ → ℝ} (hPf : ContDiff ℝ 2 Pf)
    (hy_zero : ∀ x y : ℝ, deriv (fun s ↦ Pf (x, s)) y = 0)
    (hx_indep : ∀ x₁ x₂ y : ℝ, deriv (fun t ↦ Pf (t, y)) x₁ = deriv (fun t ↦ Pf (t, y)) x₂) :
    ∃ Qhat : ℝ, (∀ x y : ℝ, deriv (fun t ↦ Pf (t, y)) x = -Qhat) ∧
      (∀ x y : ℝ, Pf (x, y) = -Qhat * x + Pf (0, 0)) := by
  have hdiff1 : Differentiable ℝ Pf := hPf.differentiable two_ne_zero
  set Qhat : ℝ := -deriv (fun t ↦ Pf (t, 0)) 0
  have hpx_eq : ∀ x y : ℝ, deriv (fun t ↦ Pf (t, y)) x = -Qhat := by
    intro x y
    rw [hx_indep x 0 y]
    have hxy_swap :
        deriv (fun t ↦ Pf (t, y)) 0 = deriv (fun t ↦ Pf (t, 0)) 0 := by
      let px : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Pf q ((1 : ℝ), (0 : ℝ))
      have hpx_diff : Differentiable ℝ px :=
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hPf.fderiv_right (by decide))).differentiable one_ne_zero
      have hpx_fderiv : ∀ q : ℝ × ℝ, fderiv ℝ px q = 0 := by
        intro q
        have hsymm :
            fderiv ℝ (fderiv ℝ Pf) q ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
            fderiv ℝ (fderiv ℝ Pf) q ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
          (hPf.contDiffAt (x := q)).isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le
            ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
        have he1 : fderiv ℝ px q ((1 : ℝ), (0 : ℝ)) = 0 := by
          rw [← deriv_fst_eq_fderiv hpx_diff q.1 q.2]
          have hconst_x : ∀ t : ℝ, px (t, q.2) = px (0, q.2) := fun t ↦ by
            simpa only [px, ← deriv_fst_eq_fderiv hdiff1] using hx_indep t 0 q.2
          simp [hconst_x]
        have he2 : fderiv ℝ px q ((0 : ℝ), (1 : ℝ)) = 0 := by
          rw [fderiv_apply_const hPf ((1 : ℝ), (0 : ℝ)) q ((0 : ℝ), (1 : ℝ)), hsymm,
            ← fderiv_apply_const hPf ((0 : ℝ), (1 : ℝ)) q ((1 : ℝ), (0 : ℝ)),
            fderiv_comp_basis_fst hPf ((0 : ℝ), (1 : ℝ)) q]
          have hpy0 : ∀ t : ℝ, fderiv ℝ Pf (t, q.2) ((0 : ℝ), (1 : ℝ)) = 0 := fun t ↦ by
            rw [← deriv_snd_eq_fderiv hdiff1 t q.2]
            exact hy_zero t q.2
          simp [hpy0]
        refine ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ ?_
        have hdecomp : (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul, he1, he2]
        simp
      have hconst := is_const_of_fderiv_eq_zero hpx_diff hpx_fderiv (0, y) (0, 0)
      simpa only [px, ← deriv_fst_eq_fderiv hdiff1] using hconst
    rw [hxy_swap]
    ring
  refine ⟨Qhat, hpx_eq, fun x y ↦ ?_⟩
  have hpy_const : Pf (x, y) = Pf (x, 0) :=
    is_const_of_deriv_eq_zero
      (hdiff1.comp ((differentiable_const x).prodMk differentiable_id))
      (fun s ↦ hy_zero x s) y 0
  rw [hpy_const]
  have hline : Differentiable ℝ (fun t : ℝ ↦ Pf (t, 0) + Qhat * t) :=
    (hdiff1.comp (differentiable_id.prodMk (differentiable_const 0))).add
      (differentiable_id.const_mul Qhat)
  have hline_deriv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Pf (s, 0) + Qhat * s) t = 0 := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ Pf (s, 0)) (-Qhat) t := by
      have hdiff_t : DifferentiableAt ℝ (fun s : ℝ ↦ Pf (s, 0)) t :=
        (hdiff1.comp (differentiable_id.prodMk (differentiable_const 0))) t
      simpa only [hpx_eq t 0] using hdiff_t.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ Qhat * s) (Qhat * 1) t :=
      (hasDerivAt_id' t).const_mul Qhat
    have hsum : HasDerivAt (fun s : ℝ ↦ Pf (s, 0) + Qhat * s) (-Qhat + Qhat * 1) t :=
      hd1.add hd2
    rw [hsum.deriv]
    ring
  have hconst_x := is_const_of_deriv_eq_zero hline hline_deriv x 0
  simp only [mul_zero, add_zero] at hconst_x
  linarith

/-- Constancy of the axial pressure gradient `\partial \hat{P}_p / \partial \hat{x} = -G` in
the anisotropic porous layer (`\label{eq12}`–`\label{eq13}`): for any `C ^ 2` pressure field
`\hat{P}_p : ℝ × ℝ → ℝ` and unidirectional velocity profile `u : ℝ → ℝ` satisfying the porous
longitudinal and transverse momentum equations (`\label{eq10}`–`\label{eq11}`), both mixed
second derivatives `\partial_{\hat{x}}^2 \hat{P}_p` and `\partial_{\hat{y}}\partial_{\hat{x}}
\hat{P}_p` vanish (`\label{eq12}`–`\label{eq13}`), so `\partial \hat{P}_p / \partial \hat{x}`
is globally constant. -/
theorem porous_axial_pressure_grad_const
    {Pp : ℝ × ℝ → ℝ} (hPp : ContDiff ℝ 2 Pp)
    (muEff mu a b c d K₁ rhoF cF : ℝ) (u : ℝ → ℝ)
    (hmomX : ∀ x y : ℝ,
      -deriv (fun t ↦ Pp (t, y)) x + muEff * deriv (deriv u) y -
        (mu * a / K₁) * u y - (rhoF * cF * b / Real.sqrt K₁) * u y ^ 2 = 0)
    (hmomY : ∀ x y : ℝ,
      -deriv (fun s ↦ Pp (x, s)) y - (mu * c / K₁) * u y -
        (rhoF * cF * d / Real.sqrt K₁) * u y ^ 2 = 0) :
    (∀ x y : ℝ, deriv (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) x = 0) ∧
    (∀ x y : ℝ, deriv (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) y = 0) ∧
    (∃ G : ℝ, ∀ x y : ℝ, deriv (fun t ↦ Pp (t, y)) x = -G) := by
  have hdiff1 : Differentiable ℝ Pp := hPp.differentiable two_ne_zero
  have hpx_formula : ∀ x y : ℝ,
      deriv (fun t ↦ Pp (t, y)) x =
        muEff * deriv (deriv u) y - (mu * a / K₁) * u y -
          (rhoF * cF * b / Real.sqrt K₁) * u y ^ 2 := fun x y ↦ by
    linarith [hmomX x y]
  have hpy_formula : ∀ x y : ℝ,
      deriv (fun s ↦ Pp (x, s)) y =
        -(mu * c / K₁) * u y - (rhoF * cF * d / Real.sqrt K₁) * u y ^ 2 := fun x y ↦ by
    linarith [hmomY x y]
  have hxx : ∀ x y : ℝ, deriv (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) x = 0 := by
    intro x y
    have hconst : (fun t ↦ deriv (fun r ↦ Pp (r, y)) t) =
        fun _ ↦ muEff * deriv (deriv u) y - (mu * a / K₁) * u y -
          (rhoF * cF * b / Real.sqrt K₁) * u y ^ 2 := by
      ext t; exact hpx_formula t y
    rw [hconst]
    simp
  have hxy_symm : ∀ x y : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) y =
        deriv (fun t ↦ deriv (fun s ↦ Pp (t, s)) y) x := by
    intro x y
    have hlhs_fn : (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) =
        fun s ↦ fderiv ℝ Pp (x, s) ((1 : ℝ), (0 : ℝ)) := by
      ext s; exact deriv_fst_eq_fderiv hdiff1 x s
    have hrhs_fn : (fun t ↦ deriv (fun s ↦ Pp (t, s)) y) =
        fun t ↦ fderiv ℝ Pp (t, y) ((0 : ℝ), (1 : ℝ)) := by
      ext t; exact deriv_snd_eq_fderiv hdiff1 t y
    rw [hlhs_fn, hrhs_fn, ← fderiv_comp_basis_snd hPp ((1 : ℝ), (0 : ℝ)) (x, y),
      ← fderiv_comp_basis_fst hPp ((0 : ℝ), (1 : ℝ)) (x, y),
      fderiv_apply_const hPp ((1 : ℝ), (0 : ℝ)) (x, y) ((0 : ℝ), (1 : ℝ)),
      fderiv_apply_const hPp ((0 : ℝ), (1 : ℝ)) (x, y) ((1 : ℝ), (0 : ℝ))]
    exact (hPp.contDiffAt (x := (x, y))).isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  have hyx : ∀ x y : ℝ, deriv (fun s ↦ deriv (fun r ↦ Pp (r, s)) x) y = 0 := by
    intro x y
    rw [hxy_symm x y]
    have hconst : (fun t ↦ deriv (fun s ↦ Pp (t, s)) y) =
        fun _ ↦ -(mu * c / K₁) * u y - (rhoF * cF * d / Real.sqrt K₁) * u y ^ 2 := by
      ext t; exact hpy_formula t y
    rw [hconst]
    simp
  refine ⟨hxx, hyx, ?_⟩
  let px : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Pp q ((1 : ℝ), (0 : ℝ))
  have hpx_diff : Differentiable ℝ px :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hPp.fderiv_right (by decide))).differentiable one_ne_zero
  have hpx_zero : ∀ q : ℝ × ℝ, fderiv ℝ px q = 0 := by
    intro q
    have he1 : fderiv ℝ px q ((1 : ℝ), (0 : ℝ)) = 0 := by
      rw [← deriv_fst_eq_fderiv hpx_diff q.1 q.2]
      have hfn : (fun t ↦ px (t, q.2)) = fun t ↦ deriv (fun r ↦ Pp (r, q.2)) t := by
        ext t; exact (deriv_fst_eq_fderiv hdiff1 t q.2).symm
      rw [hfn]
      exact hxx q.1 q.2
    have he2 : fderiv ℝ px q ((0 : ℝ), (1 : ℝ)) = 0 := by
      rw [← deriv_snd_eq_fderiv hpx_diff q.1 q.2]
      have hfn : (fun s ↦ px (q.1, s)) = fun s ↦ deriv (fun r ↦ Pp (r, s)) q.1 := by
        ext s; exact (deriv_fst_eq_fderiv hdiff1 q.1 s).symm
      rw [hfn]
      exact hyx q.1 q.2
    refine ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ ↦ ?_
    have hdecomp : (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, he1, he2]
    simp
  refine ⟨-px (0, 0), fun x y ↦ ?_⟩
  have hconst := is_const_of_fderiv_eq_zero hpx_diff hpx_zero (x, y) (0, 0)
  rw [deriv_fst_eq_fderiv hdiff1 x y]
  change px (x, y) = - -px (0, 0)
  rw [hconst, neg_neg]

/-! ### Dimensional and Non-Dimensional Governing Systems & Erratum 1 -/

/-- Dimensional fluid-layer differential operator (`\label{eq7}` with `\partial \hat{P}_f /
\partial \hat{x} = -\hat{Q}`):
`\hat{Q} + d/d\hat{y} (\mu_f(\hat{y}) d\hat{u}_f / d\hat{y})`. -/
noncomputable def dimFluidODE (mu A lam H Qhat : ℝ) (uf : ℝ → ℝ) (yhat : ℝ) : ℝ :=
  Qhat + deriv (fun y ↦ dimViscosity mu A lam H y * deriv uf y) yhat

/-- Definitional unfolding lemma for `dimFluidODE`. -/
theorem dimFluidODE_def (mu A lam H Qhat : ℝ) (uf : ℝ → ℝ) (yhat : ℝ) :
    dimFluidODE mu A lam H Qhat uf yhat =
      Qhat + deriv (fun y ↦ dimViscosity mu A lam H y * deriv uf y) yhat :=
  rfl

/-- Dimensional porous-layer Brinkman–Forchheimer–Darcy differential operator (`\label{eq10}` with
`\partial \hat{P}_p / \partial \hat{x} = -G`):
`G + \mu_{\mathrm{eff}} d^2\hat{u}_p / d\hat{y}^2 - (\mu a / K₁)\hat{u}_p -
(\rho_f c_F b / \sqrt{K₁})\hat{u}_p^2`. -/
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
noncomputable def nondimFluidODE (f lam Q : ℝ) (uf : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (fun t ↦ (1 + f * (t - lam)) * deriv uf t) y + Q

/-- Definitional unfolding lemma for `nondimFluidODE`. -/
theorem nondimFluidODE_def (f lam Q : ℝ) (uf : ℝ → ℝ) (y : ℝ) :
    nondimFluidODE f lam Q uf y =
      deriv (fun t ↦ (1 + f * (t - lam)) * deriv uf t) y + Q :=
  rfl

/-- Non-dimensional porous-layer differential operator:
`1 + M d^2 u_p / dy^2 - \epsilon^2 a u_p - F b \epsilon u_p^2`. -/
noncomputable def nondimPorousODE (M a F b ε : ℝ) (up : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 + M * deriv (deriv up) y - ε ^ 2 * a * up y - F * b * ε * up y ^ 2

/-- Definitional unfolding lemma for `nondimPorousODE`. -/
theorem nondimPorousODE_def (M a F b ε : ℝ) (up : ℝ → ℝ) (y : ℝ) :
    nondimPorousODE M a F b ε up y =
      1 + M * deriv (deriv up) y - ε ^ 2 * a * up y - F * b * ε * up y ^ 2 :=
  rfl

/-- Repaired non-dimensional Ochoa–Tapia interface stress-jump condition (`\label{nondim5}`
corrected from `\label{eqbcs4}`):
`M du_p / dy - [1 + f (y - \lambda)] du_f / dy = (\beta b / \sqrt{Da}) u_p` at `y = \lambda`. -/
noncomputable def nondimStressJumpRepaired
    (M f lam beta b Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) : Prop :=
  M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * b / Real.sqrt Da) * up y

/-- Definitional unfolding lemma for `nondimStressJumpRepaired`. -/
theorem nondimStressJumpRepaired_def
    (M f lam beta b Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) :
    nondimStressJumpRepaired M f lam beta b Da uf up y ↔
      M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * b / Real.sqrt Da) * up y :=
  Iff.rfl

/-- Literal printed non-dimensional interface stress-jump condition in `\label{nondim5}` with
transverse factor `d` in place of axial factor `b`:
`M du_p / dy - [1 + f (y - \lambda)] du_f / dy = (\beta d / \sqrt{Da}) u_p`. -/
noncomputable def nondimStressJumpPrinted
    (M f lam beta d Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) : Prop :=
  M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * d / Real.sqrt Da) * up y

/-- Definitional unfolding lemma for `nondimStressJumpPrinted`. -/
theorem nondimStressJumpPrinted_def
    (M f lam beta d Da : ℝ) (uf up : ℝ → ℝ) (y : ℝ) :
    nondimStressJumpPrinted M f lam beta d Da uf up y ↔
      M * deriv up y - (1 + f * (y - lam)) * deriv uf y = (beta * d / Real.sqrt Da) * up y :=
  Iff.rfl

/-- Repaired non-dimensional wall and interface boundary conditions (`\label{nondim4}`–
`\label{nondim6}`). -/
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

/-- Literal printed non-dimensional wall and interface boundary conditions (`\label{nondim4}`–
`\label{nondim6}`). -/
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
noncomputable def toNondimVel (G H mu : ℝ) (uhat : ℝ → ℝ) (y : ℝ) : ℝ :=
  uhat (H * y) / (G * H ^ 2 / mu)

/-- Definitional unfolding lemma for `toNondimVel`. -/
theorem toNondimVel_def (G H mu : ℝ) (uhat : ℝ → ℝ) (y : ℝ) :
    toNondimVel G H mu uhat y = uhat (H * y) / (G * H ^ 2 / mu) :=
  rfl

/-- Dimensional velocity reconstruction map:
`\hat{u}(\hat{y}) = (G H^2 / \mu) u(\hat{y} / H)`. -/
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
(`\label{nondim4}`–`\label{nondim6}`) for any `CompositePorousChannel`. -/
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
  simp only [dimFluidODE_iff_nondimFluidODE, dimPorousODE_iff_nondimPorousODE,
    dimBoundaryConds_iff_nondimBoundaryConds]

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

end Papers.arxiv_2510_08745
