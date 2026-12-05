module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15854.ReformulatedVP
public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dimension-Splitting Subproblems and Semi-Discrete Reformulated Poisson Equations

Operator splitting of the reformulated 1D1V Vlasov–Poisson system into the linear spatial
transport subproblem $H_{\mathbf{f}}$ and the nonlinear electric-field subproblem $H_{\mathbf{E}}$,
exact Lie and Strang fractional-step updates, the quasi-neutral limit Poisson equation, the
first-order and second-order temporal semi-discretizations of the reformulated Poisson equation
(RPE), and the proof of second-order temporal accuracy of the midpoint RPE scheme across both
non-quasi-neutral ($\lambda > 0$) and quasi-neutral ($\lambda = 0$) regimes.

## Main declarations

- `Papers.arxiv_2510_15854.IsLinearSubproblemHf`,
  `Papers.arxiv_2510_15854.IsNonlinearSubproblemHE`,
  `Papers.arxiv_2510_15854.exactHfFlow`, `Papers.arxiv_2510_15854.exactHEFrozenFlow`:
  dimension-splitting subproblems $H_{\mathbf{f}}$ and $H_{\mathbf{E}}$ and exact characteristic
  shifts.
- `Papers.arxiv_2510_15854.lieSplitStep`, `Papers.arxiv_2510_15854.strangSplitStepVP`:
  continuous-space Lie and Strang fractional-step updates.
- `Papers.arxiv_2510_15854.IsQuasiNeutralLimRPE`,
  `Papers.arxiv_2510_15854.IsFirstOrderDiscreteRPE`,
  `Papers.arxiv_2510_15854.isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero`: quasi-neutral
  RPE, first-order semi-discrete RPE, and exact recovery of the quasi-neutral RPE at $\lambda = 0$
  for well-prepared states ($\rho^n = 1$, $\partial_x(\rho u)^n = 0$).
- `Papers.arxiv_2510_15854.IsSecondOrderDiscreteRPE`,
  `Papers.arxiv_2510_15854.hermiteSecondDerivStencil`: second-order semi-discrete RPE and the
  Hermite two-point second-derivative stencil.
- `Papers.arxiv_2510_15854.hermiteSecondDerivStencil_sub_fourth_le`,
  `Papers.arxiv_2510_15854.hermiteSecondDerivStencil_error_le`: $O(\Delta t^3)$ and
  $O(\Delta t^2)$ Taylor remainder bounds via `TauCeti.abs_sub_taylorWithinEval_le`.
- `Papers.arxiv_2510_15854.secondOrderDiscreteRPE_residual_bound`,
  `Papers.arxiv_2510_15854.secondOrderDiscreteRPE_electricField_error_le`,
  `Papers.arxiv_2510_15854.secondOrderDiscreteRPE_potential_error_le`,
  `Papers.arxiv_2510_15854.secondOrderDiscreteRPE_quasiNeutral_electricField_error_le`,
  `Papers.arxiv_2510_15854.secondOrderDiscreteRPE_quasiNeutral_potential_error_le`:
  second-order consistency residual, non-quasi-neutral and quasi-neutral electric-field error
  $|\partial_x\bar{\phi}^{n+1/2} - \partial_x\phi^{n+1/2}| = O(\Delta t^2)$, and potential error
  $|\bar{\phi}^{n+1/2} - \phi^{n+1/2}| = O(\Delta t^2)$.

## Source correspondence

- `section3.tex` (`arXiv:2510.15854v1`):
  - Subproblems $H_{\mathbf{f}}$ and $H_{\mathbf{E}}$ (lines 11–29): `IsLinearSubproblemHf`,
    `IsNonlinearSubproblemHE`, `exactHfFlow`, `exactHEFrozenFlow`,
    `isLinearSubproblemHf_exactHfFlow`.
  - `\label{Liesplitting}`, `\label{Strangsplitting}` (lines 34–45): `lieSplitStep`,
    `strangSplitStepVP`.
  - `\label{RPEqslim}`, `\label{RPEdis1st}` (lines 55–63): `IsQuasiNeutralLimRPE`,
    `IsFirstOrderDiscreteRPE`, `isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero`.
  - `\label{RPEdis2nd}`, Theorem 3.1, `\label{2ndeq}` (lines 73–104): `IsSecondOrderDiscreteRPE`,
    `hermiteSecondDerivStencil`, `hermiteSecondDerivStencil_sub_fourth_le`,
    `hermiteSecondDerivStencil_error_le`, `secondOrderDiscreteRPE_residual_bound`,
    `secondOrderDiscreteRPE_electricField_error_le`,
    `secondOrderDiscreteRPE_potential_error_le`,
    `secondOrderDiscreteRPE_quasiNeutral_electricField_error_le`,
    `secondOrderDiscreteRPE_quasiNeutral_potential_error_le`.

## Formalization Notes

None in theorem statements. In the intermediate proof display `\eqref{2ndeq}` (`section3.tex:97`),
the fourth-derivative coefficient is printed as
$+\frac{\Delta t^2}{192} \partial_{tttt}\rho^{n+1/2}$ instead of
$+\frac{\Delta t^2}{48} \partial_{tttt}\rho^{n+1/2}$ (since
$24 \cdot \frac{(\Delta t/2)^4}{24} - 4 \Delta t \cdot \frac{(\Delta t/2)^3}{6} =
-\frac{\Delta t^4}{48}$); both coefficients are $O(\Delta t^2)$, so the second-order accuracy
conclusion of Theorem 3.1 holds unchanged. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff Nat

namespace Papers.arxiv_2510_15854

/-! ### Dimension-splitting subproblems $H_{\mathbf{f}}$ and $H_{\mathbf{E}}$ -/

/-- Linear spatial advection subproblem $H_{\mathbf{f}}$:
$\partial_t f + v \partial_x f = 0$ and $\partial_t (\partial_x \phi) = 0$ on
$\mathbb{R} \times [v_{\min}, v_{\max}] \times [t_0, t_1]$. -/
def IsLinearSubproblemHf (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) : Prop :=
  (∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
    DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
    DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
    deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x = 0) ∧
  (∀ x, ∀ t ∈ Icc t0 t1,
    DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ phi y s) x) t ∧
    deriv (fun s ↦ deriv (fun y ↦ phi y s) x) t = 0)

theorem isLinearSubproblemHf_def (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) :
    IsLinearSubproblemHf f phi vMin vMax t0 t1 =
      ((∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
        DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
        deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ phi y s) x) t ∧
        deriv (fun s ↦ deriv (fun y ↦ phi y s) x) t = 0)) := rfl

@[simp, grind =]
theorem isLinearSubproblemHf_iff (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) :
    IsLinearSubproblemHf f phi vMin vMax t0 t1 ↔
      (∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
        DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
        deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ phi y s) x) t ∧
        deriv (fun s ↦ deriv (fun y ↦ phi y s) x) t = 0) := Iff.rfl

/-- Nonlinear electric-field subproblem $H_{\mathbf{E}}$:
$\partial_t f + \partial_x \phi \, \partial_v f = 0$ and
$-\partial_x [(\lambda^2 \partial_{tt} + \rho)\partial_x \phi] = -\partial_{xx} S$ on
$\mathbb{R} \times [v_{\min}, v_{\max}] \times [t_0, t_1]$. -/
def IsNonlinearSubproblemHE (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) : Prop :=
  (∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
    DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
    DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
    DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
    deriv (fun s ↦ f x v s) t +
      deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
  (∀ x, ∀ t ∈ Icc t0 t1,
    DifferentiableAt ℝ
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
    - deriv
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
      - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x)

theorem isNonlinearSubproblemHE_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) :
    IsNonlinearSubproblemHE lam f phi vMin vMax t0 t1 =
      ((∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
        DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
        DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
        deriv (fun s ↦ f x v s) t +
          deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
      (∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        - deriv
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x)) := rfl

@[simp, grind =]
theorem isNonlinearSubproblemHE_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ)
    (vMin vMax t0 t1 : ℝ) :
    IsNonlinearSubproblemHE lam f phi vMin vMax t0 t1 ↔
      (∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
        DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
        DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
        deriv (fun s ↦ f x v s) t +
          deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0) ∧
      (∀ x, ∀ t ∈ Icc t0 t1,
        DifferentiableAt ℝ
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        - deriv
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x) := Iff.rfl

/-- Exact evolution operator $\mathcal{S}_{\mathbf{f}}(\Delta t)$ of the linear subproblem
$H_{\mathbf{f}}$: $f(x, v) \mapsto f(x - v \Delta t, v)$. -/
def exactHfFlow (dt : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  f (x - v * dt) v

theorem exactHfFlow_def (dt : ℝ) (f : ℝ → ℝ → ℝ) :
    exactHfFlow dt f = fun x v ↦ f (x - v * dt) v := rfl

@[simp, grind =]
theorem exactHfFlow_apply (dt : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    exactHfFlow dt f x v = f (x - v * dt) v := rfl

/-- Exact velocity-shift evolution under a frozen electric-field gradient `dphiX x` (`= ∂_x φ`):
$f(x, v) \mapsto f(x, v - \partial_x\phi(x) \Delta t)$. -/
def exactHEFrozenFlow (dphiX : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  f x (v - dphiX x * dt)

theorem exactHEFrozenFlow_def (dphiX : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ → ℝ) :
    exactHEFrozenFlow dphiX dt f = fun x v ↦ f x (v - dphiX x * dt) := rfl

@[simp, grind =]
theorem exactHEFrozenFlow_apply (dphiX : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    exactHEFrozenFlow dphiX dt f x v = f x (v - dphiX x * dt) := rfl

/-- Exact solution verification: for any spatial-differentiable initial distribution `f0` and
time-independent potential `phi0`, `f(x, v, t) = exactHfFlow (t - t0) f0 x v` solves
`IsLinearSubproblemHf` on `[t0, t1]`. -/
theorem isLinearSubproblemHf_exactHfFlow {f0 : ℝ → ℝ → ℝ} {phi0 : ℝ → ℝ}
    (vMin vMax t0 t1 : ℝ) (hf0 : ∀ v, Differentiable ℝ (fun y ↦ f0 y v)) :
    IsLinearSubproblemHf (fun x v t ↦ exactHfFlow (t - t0) f0 x v) (fun x _ ↦ phi0 x)
      vMin vMax t0 t1 := by
  refine ⟨fun x v _ t _ ↦ ?_, fun x t _ ↦ ⟨differentiableAt_const _, deriv_const t _⟩⟩
  have hshift_x : HasDerivAt (fun y : ℝ ↦ y - v * (t - t0)) 1 x :=
    (hasDerivAt_id x).sub_const (v * (t - t0))
  have hshift_t : HasDerivAt (fun s : ℝ ↦ x - v * (s - t0)) (-v) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ v * (s - t0)) (v * 1) t :=
      ((hasDerivAt_id t).sub_const t0).const_mul v
    simpa using h1.const_sub x
  let g : ℝ → ℝ := fun z ↦ f0 z v
  have hd_f0 : HasDerivAt g (deriv g (x - v * (t - t0))) (x - v * (t - t0)) :=
    (hf0 v (x - v * (t - t0))).hasDerivAt
  have hdx : HasDerivAt (fun y ↦ f0 (y - v * (t - t0)) v)
      (deriv g (x - v * (t - t0)) * 1) x := by
    simpa [g, Function.comp_def] using hd_f0.comp x hshift_x
  have hdt : HasDerivAt (fun s ↦ f0 (x - v * (s - t0)) v)
      (deriv g (x - v * (t - t0)) * (-v)) t := by
    simpa [g, Function.comp_def] using hd_f0.comp t hshift_t
  simp only [exactHfFlow_apply]
  refine ⟨hdx.differentiableAt, hdt.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  ring

/-- Continuous-phase-space Lie splitting step:
`lieSplitStep Sf SE dt f = SE dt (Sf dt f)`. -/
def lieSplitStep {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) : X :=
  strangCombinedInteriorStep Sf SE dt f

theorem lieSplitStep_def {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    lieSplitStep Sf SE dt f = SE dt (Sf dt f) := rfl

@[simp, grind =]
theorem lieSplitStep_apply {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    lieSplitStep Sf SE dt f = SE dt (Sf dt f) := rfl

/-- Continuous-phase-space Strang splitting step:
`strangSplitStepVP Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f))`. -/
def strangSplitStepVP {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) : X :=
  strangSplitStep Sf SE dt f

theorem strangSplitStepVP_def {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    strangSplitStepVP Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f)) := rfl

@[simp, grind =]
theorem strangSplitStepVP_apply {X : Type*} (Sf SE : ℝ → X → X) (dt : ℝ) (f : X) :
    strangSplitStepVP Sf SE dt f = Sf (dt / 2) (SE dt (Sf (dt / 2) f)) := rfl

/-! ### Semi-discrete reformulated Poisson equations (Lie and Strang splittings) -/

/-- Quasi-neutral limit reformulated Poisson equation for Lie splitting:
$\partial_x (\rho^n \partial_x \phi) = \partial_{xx} S^n$. -/
def IsQuasiNeutralLimRPE (rho S phi : ℝ → ℝ) : Prop :=
  ∀ x,
    DifferentiableAt ℝ phi x ∧
    DifferentiableAt ℝ (fun y ↦ rho y * deriv phi y) x ∧
    DifferentiableAt ℝ (deriv S) x ∧
    deriv (fun y ↦ rho y * deriv phi y) x = deriv (deriv S) x

theorem isQuasiNeutralLimRPE_def (rho S phi : ℝ → ℝ) :
    IsQuasiNeutralLimRPE rho S phi = (∀ x,
      DifferentiableAt ℝ phi x ∧
      DifferentiableAt ℝ (fun y ↦ rho y * deriv phi y) x ∧
      DifferentiableAt ℝ (deriv S) x ∧
      deriv (fun y ↦ rho y * deriv phi y) x = deriv (deriv S) x) := rfl

@[simp, grind =]
theorem isQuasiNeutralLimRPE_iff (rho S phi : ℝ → ℝ) :
    IsQuasiNeutralLimRPE rho S phi ↔ ∀ x,
      DifferentiableAt ℝ phi x ∧
      DifferentiableAt ℝ (fun y ↦ rho y * deriv phi y) x ∧
      DifferentiableAt ℝ (deriv S) x ∧
      deriv (fun y ↦ rho y * deriv phi y) x = deriv (deriv S) x := Iff.rfl

/-- First-order temporal semi-discretization of the reformulated Poisson equation:
$-\partial_x [(\lambda^2 + \rho^n \Delta t^2) \partial_x \phi^{n+1}] =
  -\Delta t^2 \partial_{xx} S^n + \Delta t \partial_x(\rho u)^n - \rho^n + 1$. -/
def IsFirstOrderDiscreteRPE (lam dt : ℝ) (rho J S phiNew : ℝ → ℝ) : Prop :=
  ∀ x,
    DifferentiableAt ℝ phiNew x ∧
    DifferentiableAt ℝ (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x ∧
    DifferentiableAt ℝ J x ∧
    DifferentiableAt ℝ (deriv S) x ∧
    - deriv (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x =
      - dt ^ 2 * deriv (deriv S) x + dt * deriv J x - rho x + 1

theorem isFirstOrderDiscreteRPE_def (lam dt : ℝ) (rho J S phiNew : ℝ → ℝ) :
    IsFirstOrderDiscreteRPE lam dt rho J S phiNew = (∀ x,
      DifferentiableAt ℝ phiNew x ∧
      DifferentiableAt ℝ (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x ∧
      DifferentiableAt ℝ J x ∧
      DifferentiableAt ℝ (deriv S) x ∧
      - deriv (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x =
        - dt ^ 2 * deriv (deriv S) x + dt * deriv J x - rho x + 1) := rfl

@[simp, grind =]
theorem isFirstOrderDiscreteRPE_iff (lam dt : ℝ) (rho J S phiNew : ℝ → ℝ) :
    IsFirstOrderDiscreteRPE lam dt rho J S phiNew ↔ ∀ x,
      DifferentiableAt ℝ phiNew x ∧
      DifferentiableAt ℝ (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x ∧
      DifferentiableAt ℝ J x ∧
      DifferentiableAt ℝ (deriv S) x ∧
      - deriv (fun y ↦ (lam ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x =
        - dt ^ 2 * deriv (deriv S) x + dt * deriv J x - rho x + 1 := Iff.rfl

/-- Asymptotic-preserving limit of the first-order semi-discrete RPE: at $\lambda = 0$ with
$\Delta t \ne 0$, for any well-prepared state satisfying $\rho^n = 1$ and
$\partial_x(\rho u)^n = 0$, `IsFirstOrderDiscreteRPE 0 dt rho J S phiNew` implies
`IsQuasiNeutralLimRPE rho S phiNew`. -/
theorem isQuasiNeutralLimRPE_of_isFirstOrderDiscreteRPE_zero {dt : ℝ} (hdt : dt ≠ 0)
    {rho J S phiNew : ℝ → ℝ} (hrho : ∀ x, rho x = 1) (hJ : ∀ x, deriv J x = 0)
    (h1 : IsFirstOrderDiscreteRPE 0 dt rho J S phiNew) :
    IsQuasiNeutralLimRPE rho S phiNew := by
  intro x
  obtain ⟨hd_phi, hd_flux, _, hd_dS, heq⟩ := h1 x
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have hflux_eq : (fun y ↦ rho y * deriv phiNew y) =
      fun y ↦ (dt ^ 2)⁻¹ * ((0 ^ 2 + rho y * dt ^ 2) * deriv phiNew y) := by
    ext y
    field_simp [hdt2]
    ring
  have hd_qn : DifferentiableAt ℝ (fun y ↦ rho y * deriv phiNew y) x := by
    rw [hflux_eq]
    exact hd_flux.const_mul (dt ^ 2)⁻¹
  refine ⟨hd_phi, hd_qn, hd_dS, ?_⟩
  have hderiv_scale : deriv (fun y ↦ (0 ^ 2 + rho y * dt ^ 2) * deriv phiNew y) x =
      dt ^ 2 * deriv (fun y ↦ rho y * deriv phiNew y) x := by
    have heq2 : (fun y ↦ (0 ^ 2 + rho y * dt ^ 2) * deriv phiNew y) =
        fun y ↦ dt ^ 2 * (rho y * deriv phiNew y) := by ext y; ring
    rw [heq2]
    exact (hd_qn.hasDerivAt.const_mul (dt ^ 2)).deriv
  rw [hderiv_scale, hJ x, hrho x] at heq
  have hlin : dt ^ 2 * deriv (fun y ↦ rho y * deriv phiNew y) x =
      dt ^ 2 * deriv (deriv S) x := by linarith
  exact mul_left_cancel₀ hdt2 hlin

/-- Second-order temporal semi-discretization of the reformulated Poisson equation at the
midpoint $t^{n+1/2}$:
$$-\partial_x\left[\left(\lambda^2 - \frac{\Delta t^2}{24} \rho^{n+1/2}\right)
  \partial_x \phi^{n+1/2}\right]
  = \frac{\Delta t^2}{24} \partial_{xx} S^{n+1/2}
    + \frac{\Delta t}{3} \partial_x(\rho u)^{n+1/2}
    + \frac{\Delta t}{6} \partial_x(\rho u)^n - \rho^n + 1.$$ -/
def IsSecondOrderDiscreteRPE (lam dt : ℝ)
    (rhoN rhoHalf JN JHalf SHalf phiHalf : ℝ → ℝ) : Prop :=
  ∀ x,
    DifferentiableAt ℝ phiHalf x ∧
    DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x ∧
    DifferentiableAt ℝ JN x ∧
    DifferentiableAt ℝ JHalf x ∧
    DifferentiableAt ℝ (deriv SHalf) x ∧
    - deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x =
      (dt ^ 2 / 24) * deriv (deriv SHalf) x +
        (dt / 3) * deriv JHalf x + (dt / 6) * deriv JN x - rhoN x + 1

theorem isSecondOrderDiscreteRPE_def (lam dt : ℝ)
    (rhoN rhoHalf JN JHalf SHalf phiHalf : ℝ → ℝ) :
    IsSecondOrderDiscreteRPE lam dt rhoN rhoHalf JN JHalf SHalf phiHalf = (∀ x,
      DifferentiableAt ℝ phiHalf x ∧
      DifferentiableAt ℝ
        (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x ∧
      DifferentiableAt ℝ JN x ∧
      DifferentiableAt ℝ JHalf x ∧
      DifferentiableAt ℝ (deriv SHalf) x ∧
      - deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x =
        (dt ^ 2 / 24) * deriv (deriv SHalf) x +
          (dt / 3) * deriv JHalf x + (dt / 6) * deriv JN x - rhoN x + 1) := rfl

@[simp, grind =]
theorem isSecondOrderDiscreteRPE_iff (lam dt : ℝ)
    (rhoN rhoHalf JN JHalf SHalf phiHalf : ℝ → ℝ) :
    IsSecondOrderDiscreteRPE lam dt rhoN rhoHalf JN JHalf SHalf phiHalf ↔ ∀ x,
      DifferentiableAt ℝ phiHalf x ∧
      DifferentiableAt ℝ
        (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x ∧
      DifferentiableAt ℝ JN x ∧
      DifferentiableAt ℝ JHalf x ∧
      DifferentiableAt ℝ (deriv SHalf) x ∧
      - deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * rhoHalf y) * deriv phiHalf y) x =
        (dt ^ 2 / 24) * deriv (deriv SHalf) x +
          (dt / 3) * deriv JHalf x + (dt / 6) * deriv JN x - rhoN x + 1 := Iff.rfl

/-! ### Hermite two-point Taylor expansion and second-order accuracy of the midpoint RPE -/

/-- Hermite two-point finite-difference stencil approximating $\partial_{tt} g(t^{n+1/2})$ from
values and first derivatives at $t^n = t^{n+1/2} - \Delta t / 2$ and $t^{n+1/2}$:
$$\frac{-24 g(t^{n+1/2}) + 24 g(t^n) + 8 \Delta t g'(t^{n+1/2}) +
  4 \Delta t g'(t^n)}{\Delta t^2}.$$ -/
def hermiteSecondDerivStencil (g : ℝ → ℝ) (tHalf dt : ℝ) : ℝ :=
  (-24 * g tHalf + 24 * g (tHalf - dt / 2) +
    8 * dt * deriv g tHalf + 4 * dt * deriv g (tHalf - dt / 2)) / dt ^ 2

theorem hermiteSecondDerivStencil_def (g : ℝ → ℝ) (tHalf dt : ℝ) :
    hermiteSecondDerivStencil g tHalf dt =
      (-24 * g tHalf + 24 * g (tHalf - dt / 2) +
        8 * dt * deriv g tHalf + 4 * dt * deriv g (tHalf - dt / 2)) / dt ^ 2 := rfl

@[simp, grind =]
theorem hermiteSecondDerivStencil_apply (g : ℝ → ℝ) (tHalf dt : ℝ) :
    hermiteSecondDerivStencil g tHalf dt =
      (-24 * g tHalf + 24 * g (tHalf - dt / 2) +
        8 * dt * deriv g tHalf + 4 * dt * deriv g (tHalf - dt / 2)) / dt ^ 2 := rfl

private lemma taylorWithinEval_univ_four (g : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval g 4 univ x₀ x =
      g x₀ + deriv g x₀ * (x - x₀) + (1 / 2 : ℝ) * iteratedDeriv 2 g x₀ * (x - x₀) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 g x₀ * (x - x₀) ^ 3 +
        (1 / 24 : ℝ) * iteratedDeriv 4 g x₀ * (x - x₀) ^ 4 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    Nat.factorial, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  rw [iteratedDeriv_one]
  ring

private lemma taylorWithinEval_univ_three (h : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval h 3 univ x₀ x =
      h x₀ + deriv h x₀ * (x - x₀) + (1 / 2 : ℝ) * iteratedDeriv 2 h x₀ * (x - x₀) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 h x₀ * (x - x₀) ^ 3 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    Nat.factorial, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  rw [iteratedDeriv_one]
  ring

/-- Exact fourth-order Taylor expansion with $O(\Delta t^3)$ remainder for the Hermite stencil:
if $g$ is $C^5$ (`0 < dt`) with $|g^{(5)}| \le M_5$ on `(tHalf - dt / 2, tHalf)`, then
$$\left|\partial_{tt} g(t^{n+1/2}) -
  \left(\mathrm{hermiteSecondDerivStencil}(g, t^{n+1/2}, \Delta t)
  + \frac{\Delta t^2}{48} g^{(4)}(t^{n+1/2})\right)\right|
  \le \frac{1}{60} M_5 \Delta t^3.$$ -/
theorem hermiteSecondDerivStencil_sub_fourth_le {g : ℝ → ℝ} {tHalf dt M5 : ℝ}
    (hdt : 0 < dt)
    (hg : ContDiff ℝ (5 : ℕ) g)
    (hbnd : ∀ s ∈ Ioo (tHalf - dt / 2) tHalf, |iteratedDeriv 5 g s| ≤ M5) :
    |iteratedDeriv 2 g tHalf -
        (hermiteSecondDerivStencil g tHalf dt +
          (dt ^ 2 / 48) * iteratedDeriv 4 g tHalf)| ≤
      (1 / 60 : ℝ) * M5 * dt ^ 3 := by
  set tN := tHalf - dt / 2
  have htN_le : tN ≤ tHalf := by dsimp [tN]; linarith
  have hdiff : tN - tHalf = -(dt / 2) := by dsimp [tN]; ring
  have habs_half : |-(dt / 2)| = dt / 2 := by
    rw [abs_neg, abs_of_pos (half_pos hdt)]
  have huIoo : uIoo tHalf tN = Ioo tN tHalf := uIoo_of_ge htN_le
  have hT_g := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 4) (M := M5)
    (x₀ := tHalf) (x := tN)
    (fun s _ ↦ hg.contDiffAt)
    (fun s hs ↦ hbnd s (huIoo ▸ hs))
  have hg' : ContDiff ℝ (4 : ℕ) (deriv g) := by
    have h5 : ((5 : ℕ) : WithTop ℕ∞) = (4 : WithTop ℕ∞) + 1 := by norm_cast
    exact (h5 ▸ hg).deriv'
  have hbnd' : ∀ s ∈ uIoo tHalf tN, |iteratedDeriv 4 (deriv g) s| ≤ M5 := by
    intro s hs
    rw [← iteratedDeriv_succ' (n := 4) (f := g)]
    exact hbnd s (huIoo ▸ hs)
  have hT_g' := TauCeti.abs_sub_taylorWithinEval_le (f := deriv g) (n := 3) (M := M5)
    (x₀ := tHalf) (x := tN)
    (fun s _ ↦ hg'.contDiffAt)
    hbnd'
  rw [taylorWithinEval_univ_four, hdiff, habs_half] at hT_g
  rw [taylorWithinEval_univ_three, ← iteratedDeriv_one (f := deriv g),
    ← iteratedDeriv_succ' (n := 1) (f := g),
    ← iteratedDeriv_succ' (n := 2) (f := g),
    ← iteratedDeriv_succ' (n := 3) (f := g), hdiff, habs_half] at hT_g'
  set R1 := g tN - (g tHalf + deriv g tHalf * -(dt / 2) +
    1 / 2 * iteratedDeriv 2 g tHalf * (-(dt / 2)) ^ 2 +
    1 / 6 * iteratedDeriv 3 g tHalf * (-(dt / 2)) ^ 3 +
    1 / 24 * iteratedDeriv 4 g tHalf * (-(dt / 2)) ^ 4)
  set R2 := deriv g tN - (deriv g tHalf + iteratedDeriv 2 g tHalf * -(dt / 2) +
    1 / 2 * iteratedDeriv 3 g tHalf * (-(dt / 2)) ^ 2 +
    1 / 6 * iteratedDeriv 4 g tHalf * (-(dt / 2)) ^ 3)
  have hR1_le : |R1| ≤ M5 * (dt / 2) ^ 5 / 120 := by
    simpa [Nat.factorial] using hT_g
  have hR2_le : |R2| ≤ M5 * (dt / 2) ^ 4 / 24 := by
    simpa [Nat.factorial] using hT_g'
  have hdt2_pos : 0 < dt ^ 2 := sq_pos_of_pos hdt
  have hdt2_ne : dt ^ 2 ≠ 0 := hdt2_pos.ne'
  have halg : iteratedDeriv 2 g tHalf -
      (hermiteSecondDerivStencil g tHalf dt + (dt ^ 2 / 48) * iteratedDeriv 4 g tHalf) =
      -(24 * R1 + 4 * dt * R2) / dt ^ 2 := by
    rw [hermiteSecondDerivStencil_apply]
    change iteratedDeriv 2 g tHalf -
        ((-24 * g tHalf + 24 * g tN + 8 * dt * deriv g tHalf + 4 * dt * deriv g tN) / dt ^ 2 +
          dt ^ 2 / 48 * iteratedDeriv 4 g tHalf) =
        -(24 * R1 + 4 * dt * R2) / dt ^ 2
    dsimp [R1, R2]
    field_simp [hdt2_ne]
    ring
  rw [halg, abs_div, abs_neg, abs_of_pos hdt2_pos]
  have htri : |24 * R1 + 4 * dt * R2| ≤ 24 * |R1| + 4 * dt * |R2| := by
    calc
      |24 * R1 + 4 * dt * R2| ≤ |24 * R1| + |4 * dt * R2| := abs_add_le _ _
      _ = 24 * |R1| + 4 * dt * |R2| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_pos (mul_pos (by norm_num) hdt)]
  have hnum : 24 * |R1| + 4 * dt * |R2| ≤ (1 / 60 : ℝ) * M5 * dt ^ 5 := by
    calc
      24 * |R1| + 4 * dt * |R2|
          ≤ 24 * (M5 * (dt / 2) ^ 5 / 120) + 4 * dt * (M5 * (dt / 2) ^ 4 / 24) := by
            gcongr
      _ = (1 / 60 : ℝ) * M5 * dt ^ 5 := by ring
  calc
    |24 * R1 + 4 * dt * R2| / dt ^ 2
        ≤ ((1 / 60 : ℝ) * M5 * dt ^ 5) / dt ^ 2 :=
          div_le_div_of_nonneg_right (htri.trans hnum) hdt2_pos.le
    _ = (1 / 60 : ℝ) * M5 * dt ^ 3 := by
          field_simp [hdt2_ne]

/-- Second-order $O(\Delta t^2)$ accuracy of the Hermite stencil for
$\partial_{tt} g(t^{n+1/2})$:
$$\left|\partial_{tt} g(t^{n+1/2}) -
  \mathrm{hermiteSecondDerivStencil}(g, t^{n+1/2}, \Delta t)\right|
  \le \left(\frac{M_4}{48} + \frac{M_5}{60} \Delta t\right) \Delta t^2.$$ -/
theorem hermiteSecondDerivStencil_error_le {g : ℝ → ℝ} {tHalf dt M4 M5 : ℝ}
    (hdt : 0 < dt)
    (hg : ContDiff ℝ (5 : ℕ) g)
    (hbnd4 : |iteratedDeriv 4 g tHalf| ≤ M4)
    (hbnd5 : ∀ s ∈ Ioo (tHalf - dt / 2) tHalf, |iteratedDeriv 5 g s| ≤ M5) :
    |iteratedDeriv 2 g tHalf - hermiteSecondDerivStencil g tHalf dt| ≤
      (M4 / 48 + (1 / 60 : ℝ) * M5 * dt) * dt ^ 2 := by
  have hmain := hermiteSecondDerivStencil_sub_fourth_le hdt hg hbnd5
  have hsplit : iteratedDeriv 2 g tHalf - hermiteSecondDerivStencil g tHalf dt =
      (iteratedDeriv 2 g tHalf -
        (hermiteSecondDerivStencil g tHalf dt + (dt ^ 2 / 48) * iteratedDeriv 4 g tHalf)) +
        (dt ^ 2 / 48) * iteratedDeriv 4 g tHalf := by ring
  rw [hsplit]
  calc
    _ ≤ |iteratedDeriv 2 g tHalf -
          (hermiteSecondDerivStencil g tHalf dt + (dt ^ 2 / 48) * iteratedDeriv 4 g tHalf)| +
          |(dt ^ 2 / 48) * iteratedDeriv 4 g tHalf| := abs_add_le _ _
    _ ≤ (1 / 60 : ℝ) * M5 * dt ^ 3 + (dt ^ 2 / 48) * M4 := by
          gcongr
          rw [abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hdt) (by norm_num))]
          exact mul_le_mul_of_nonneg_left hbnd4 (div_nonneg (sq_nonneg dt) (by norm_num))
    _ = (M4 / 48 + (1 / 60 : ℝ) * M5 * dt) * dt ^ 2 := by ring

/-- Fourth-order $O(\Delta t^4)$ elliptic-flux residual of the midpoint semi-discrete RPE
(corresponding to $O(\Delta t^2)$ after dividing by $\Delta t^2 / 24$): for a smooth solution
`(f, phi)` of the Vlasov–Poisson system $P^\lambda$ on `[0, T]` with vanishing velocity-boundary
flux, if $\bar{\phi}^{n+1/2}$ solves `IsSecondOrderDiscreteRPE` at $t^{n+1/2} \in [\Delta t / 2, T]$
(`0 < dt`), then
$$\left|\partial_x\left[\left(\lambda^2 - \frac{\Delta t^2}{24} \rho^{n+1/2}\right)
  \left(\partial_x\bar{\phi}^{n+1/2} - \partial_x\phi^{n+1/2}\right)\right](x)\right|
  \le \left(\frac{M_4}{1152} + \frac{M_5}{1440} \Delta t\right) \Delta t^4.$$ -/
theorem secondOrderDiscreteRPE_residual_bound {lam dt T tHalf M4 M5 : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {phiBarHalf : ℝ → ℝ} {vMin vMax : ℝ}
    (hv : vMin ≤ vMax) (hT : 0 < T) (hdt : 0 < dt)
    (htN : 0 ≤ tHalf - dt / 2) (htHalf : tHalf ≤ T)
    (hf : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hvp : IsVP1D lam f vMin vMax phi T)
    (hrpe2 : IsSecondOrderDiscreteRPE lam dt
      (fun x ↦ vpDensity f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpDensity f vMin vMax x tHalf)
      (fun x ↦ vpMomentum f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpMomentum f vMin vMax x tHalf)
      (fun x ↦ vpMomentumTensor f vMin vMax x tHalf)
      phiBarHalf)
    (x : ℝ)
    (hbnd4 : |iteratedDeriv 4 (fun s ↦ vpDensity f vMin vMax x s) tHalf| ≤ M4)
    (hbnd5 : ∀ s ∈ Ioo (tHalf - dt / 2) tHalf,
      |iteratedDeriv 5 (fun s ↦ vpDensity f vMin vMax x s) s| ≤ M5) :
    |deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        (deriv phiBarHalf y - deriv (fun z ↦ phi z tHalf) y)) x| ≤
      (M4 / 1152 + (1 / 1440 : ℝ) * M5 * dt) * dt ^ 4 := by
  have h_rho_cd5 : ContDiff ℝ (5 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
    let g : ℝ × ℝ → ℝ := fun q ↦ f x q.2 q.1
    have hg : ContDiff ℝ (5 : ℕ∞) g :=
      hf.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
    simpa [g, vpDensity_def] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)
  have htHalf_mem : tHalf ∈ Icc 0 T := ⟨by linarith, htHalf⟩
  have htN_mem : tHalf - dt / 2 ∈ Icc 0 T := ⟨htN, by linarith⟩
  have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := hf.of_le (by norm_num)
  have hf2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) := hf.of_le (by norm_num)
  have hcont_Half := continuity_eq_of_isVlasov1D hv hf1 hbc hvp.1 x tHalf htHalf_mem
  have hcont_N := continuity_eq_of_isVlasov1D hv hf1 hbc hvp.1 x (tHalf - dt / 2) htN_mem
  have helm_Half := eliminated_momentum_eq_of_isVlasov1D hv hT hf2 hbc hvp.1 x tHalf htHalf_mem
  have hpois_Half := (hvp.2 x tHalf htHalf_mem).2.2
  have hrpe_x := (hrpe2 x).2.2.2.2.2
  have hrhoHalf_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ vpDensity f vMin vMax y tHalf) := by
    let g : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 tHalf
    have hg : ContDiff ℝ (1 : ℕ∞) g :=
      hf1.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    simpa [g, vpDensity_def] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)
  have hrhoHalf_diff : DifferentiableAt ℝ (fun y ↦ vpDensity f vMin vMax y tHalf) x :=
    hrhoHalf_cd.differentiable one_ne_zero x
  have hflux_exact_diff : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        deriv (fun z ↦ phi z tHalf) y) x :=
    ((differentiableAt_const (lam ^ 2)).sub (hrhoHalf_diff.const_mul (dt ^ 2 / 24))).mul
      (hvp.2 x tHalf htHalf_mem).2.1
  have hflux_bar_diff : DifferentiableAt ℝ
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) * deriv phiBarHalf y) x :=
    (hrpe2 x).2.1
  have hsub_deriv : deriv
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        (deriv phiBarHalf y - deriv (fun z ↦ phi z tHalf) y)) x =
      deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        deriv phiBarHalf y) x -
      deriv (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        deriv (fun z ↦ phi z tHalf) y) x := by
    have heq_fn : (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        (deriv phiBarHalf y - deriv (fun z ↦ phi z tHalf) y)) =
        fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) * deriv phiBarHalf y -
          (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
            deriv (fun z ↦ phi z tHalf) y := by ext y; ring
    rw [heq_fn]
    exact (hflux_bar_diff.hasDerivAt.sub hflux_exact_diff.hasDerivAt).deriv
  have hexact_expand : deriv
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        deriv (fun z ↦ phi z tHalf) y) x =
      lam ^ 2 * deriv (deriv (fun y ↦ phi y tHalf)) x -
        (dt ^ 2 / 24) * deriv
          (fun y ↦ vpDensity f vMin vMax y tHalf * deriv (fun z ↦ phi z tHalf) y) x := by
    have hd_prod : DifferentiableAt ℝ
        (fun y ↦ vpDensity f vMin vMax y tHalf * deriv (fun z ↦ phi z tHalf) y) x :=
      hrhoHalf_diff.mul (hvp.2 x tHalf htHalf_mem).2.1
    have heq_fn : (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        deriv (fun z ↦ phi z tHalf) y) =
        fun y ↦ lam ^ 2 * deriv (fun z ↦ phi z tHalf) y -
          (dt ^ 2 / 24) * (vpDensity f vMin vMax y tHalf * deriv (fun z ↦ phi z tHalf) y) := by
      ext y; ring
    rw [heq_fn]
    exact (((hvp.2 x tHalf htHalf_mem).2.1.hasDerivAt.const_mul (lam ^ 2)).sub
      (hd_prod.hasDerivAt.const_mul (dt ^ 2 / 24))).deriv
  have hhermite := hermiteSecondDerivStencil_error_le hdt h_rho_cd5 hbnd4 hbnd5
  have hdt2_ne : dt ^ 2 ≠ 0 := (sq_pos_of_pos hdt).ne'
  have hres_id : deriv
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) *
        (deriv phiBarHalf y - deriv (fun z ↦ phi z tHalf) y)) x =
      -(dt ^ 2 / 24) * (iteratedDeriv 2 (fun s ↦ vpDensity f vMin vMax x s) tHalf -
        hermiteSecondDerivStencil (fun s ↦ vpDensity f vMin vMax x s) tHalf dt) := by
    have hmul_sten : (dt ^ 2 / 24) *
        hermiteSecondDerivStencil (fun s ↦ vpDensity f vMin vMax x s) tHalf dt =
        -vpDensity f vMin vMax x tHalf + vpDensity f vMin vMax x (tHalf - dt / 2) +
          (dt / 3) * deriv (fun s ↦ vpDensity f vMin vMax x s) tHalf +
          (dt / 6) * deriv (fun s ↦ vpDensity f vMin vMax x s) (tHalf - dt / 2) := by
      rw [hermiteSecondDerivStencil_apply]
      field_simp [hdt2_ne]
      ring
    have hdJ_Half : deriv (fun s ↦ vpDensity f vMin vMax x s) tHalf =
        -deriv (fun y ↦ vpMomentum f vMin vMax y tHalf) x := by linarith [hcont_Half]
    have hdJ_N : deriv (fun s ↦ vpDensity f vMin vMax x s) (tHalf - dt / 2) =
        -deriv (fun y ↦ vpMomentum f vMin vMax y (tHalf - dt / 2)) x := by linarith [hcont_N]
    rw [hdJ_Half, hdJ_N] at hmul_sten
    have hiter2 : iteratedDeriv 2 (fun s ↦ vpDensity f vMin vMax x s) tHalf =
        deriv (deriv (fun s ↦ vpDensity f vMin vMax x s)) tHalf := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hsub_deriv, hexact_expand, hiter2]
    dsimp only at hrpe_x
    linear_combination (dt ^ 2 / 24) * helm_Half - hrpe_x - hpois_Half - hmul_sten
  rw [hres_id, abs_mul, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos hdt) (by norm_num))]
  calc
    (dt ^ 2 / 24) * |iteratedDeriv 2 (fun s ↦ vpDensity f vMin vMax x s) tHalf -
        hermiteSecondDerivStencil (fun s ↦ vpDensity f vMin vMax x s) tHalf dt|
        ≤ (dt ^ 2 / 24) * ((M4 / 48 + (1 / 60 : ℝ) * M5 * dt) * dt ^ 2) :=
          mul_le_mul_of_nonneg_left hhermite (div_nonneg (sq_nonneg dt) (by norm_num))
    _ = (M4 / 1152 + (1 / 1440 : ℝ) * M5 * dt) * dt ^ 4 := by ring

private lemma periodic_elliptic_gradient_bound {a e : ℝ → ℝ} {xL xR c0 R : ℝ}
    (hx : xL < xR) (hc0 : 0 < c0) (hR : 0 ≤ R)
    (he_cd : ContDiff ℝ (1 : ℕ) e)
    (ha_flux_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ a y * deriv e y))
    (he_per : Function.Periodic e (xR - xL))
    (ha_lb : ∀ y ∈ Icc xL xR, c0 ≤ |a y|)
    (hres : ∀ y ∈ Icc xL xR, |deriv (fun z ↦ a z * deriv e z) y| ≤ R) :
    ∀ x ∈ Icc xL xR, |deriv e x| ≤ 2 * (xR - xL) * R / c0 := by
  have he_eq : e xL = e xR := by
    have hp := he_per xL
    simpa [add_sub_cancel] using hp.symm
  obtain ⟨x0, hx0_mem, hx0_zero⟩ := exists_deriv_eq_zero hx he_cd.continuous.continuousOn he_eq
  intro x hx_mem
  let F : ℝ → ℝ := fun y ↦ a y * deriv e y
  have hF_x0 : F x0 = 0 := by simp [F, hx0_zero]
  have h1 : ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_cast
  have hF_deriv_cont : Continuous (deriv F) := (h1 ▸ ha_flux_cd).deriv'.continuous
  have hF_ftc : F x - F x0 = ∫ y in x0..x, deriv F y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (ha_flux_cd.differentiable one_ne_zero y).hasDerivAt)
      (hF_deriv_cont.intervalIntegrable x0 x)).symm
  rw [hF_x0, sub_zero] at hF_ftc
  have huIcc_sub : uIcc x0 x ⊆ Icc xL xR :=
    uIcc_subset_Icc ⟨hx0_mem.1.le, hx0_mem.2.le⟩ hx_mem
  have hdist_le : |x - x0| ≤ xR - xL := by
    rw [abs_le]
    exact ⟨by linarith [hx0_mem.2, hx_mem.1], by linarith [hx0_mem.1, hx_mem.2]⟩
  have hF_abs : |F x| ≤ R * (xR - xL) := by
    rw [hF_ftc, ← Real.norm_eq_abs]
    calc
      ‖∫ y in x0..x, deriv F y‖
          ≤ R * |x - x0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
              rw [Real.norm_eq_abs]
              exact hres y (huIcc_sub (Ioc_subset_Icc_self hy))
      _ ≤ R * (xR - xL) := mul_le_mul_of_nonneg_left hdist_le hR
  have ha_pos : 0 < |a x| := lt_of_lt_of_le hc0 (ha_lb x hx_mem)
  have hderiv_le : |deriv e x| ≤ R * (xR - xL) / c0 := by
    have hmul : |a x| * |deriv e x| ≤ R * (xR - xL) := by
      simpa [F, abs_mul] using hF_abs
    calc
      |deriv e x| = (|a x| * |deriv e x|) / |a x| := by
        field_simp [ha_pos.ne']
      _ ≤ (R * (xR - xL)) / |a x| := div_le_div_of_nonneg_right hmul ha_pos.le
      _ ≤ (R * (xR - xL)) / c0 :=
        div_le_div_of_nonneg_left (mul_nonneg hR (sub_pos.mpr hx).le) hc0 (ha_lb x hx_mem)
  have h1le2 : R * (xR - xL) / c0 ≤ 2 * (xR - xL) * R / c0 := by
    have hnn : 0 ≤ (xR - xL) * R / c0 :=
      div_nonneg (mul_nonneg (sub_pos.mpr hx).le hR) hc0.le
    have hdiff_eq : 2 * (xR - xL) * R / c0 - R * (xR - xL) / c0 = (xR - xL) * R / c0 := by ring
    linarith
  exact hderiv_le.trans h1le2

/-- Second-order electric-field accuracy of the midpoint semi-discrete RPE: under periodic
boundary conditions on `[xL, xR]` (`xL < xR`) and nondegenerate elliptic coefficient
`c0 ≤ |lam^2 - (dt^2 / 24) * rho^{n+1/2}(x)|` (`0 < c0`), the electric-field error satisfies
$$\left|\partial_x\bar{\phi}^{n+1/2}(x) - \partial_x\phi^{n+1/2}(x)\right|
  \le \frac{2 (x_R - x_L)}{c_0}
    \left(\frac{M_4}{1152} + \frac{M_5}{1440} \Delta t\right) \Delta t^4.$$ -/
theorem secondOrderDiscreteRPE_electricField_error_le {lam dt T tHalf M4 M5 xL xR c0 : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {phiBarHalf : ℝ → ℝ} {vMin vMax : ℝ}
    (hx : xL < xR) (hc0 : 0 < c0) (hv : vMin ≤ vMax) (hT : 0 < T) (hdt : 0 < dt)
    (hM4 : 0 ≤ M4) (hM5 : 0 ≤ M5)
    (htN : 0 ≤ tHalf - dt / 2) (htHalf : tHalf ≤ T)
    (hf : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ phi y tHalf))
    (hphiBar_cd : ContDiff ℝ (2 : ℕ) phiBarHalf)
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hper : Function.Periodic (fun y ↦ phiBarHalf y - phi y tHalf) (xR - xL))
    (hellip : ∀ y ∈ Icc xL xR,
      c0 ≤ |lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf|)
    (hvp : IsVP1D lam f vMin vMax phi T)
    (hrpe2 : IsSecondOrderDiscreteRPE lam dt
      (fun x ↦ vpDensity f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpDensity f vMin vMax x tHalf)
      (fun x ↦ vpMomentum f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpMomentum f vMin vMax x tHalf)
      (fun x ↦ vpMomentumTensor f vMin vMax x tHalf)
      phiBarHalf)
    (hbnd4 : ∀ y ∈ Icc xL xR, |iteratedDeriv 4 (fun s ↦ vpDensity f vMin vMax y s) tHalf| ≤ M4)
    (hbnd5 : ∀ y ∈ Icc xL xR, ∀ s ∈ Ioo (tHalf - dt / 2) tHalf,
      |iteratedDeriv 5 (fun s ↦ vpDensity f vMin vMax y s) s| ≤ M5) :
    ∀ x ∈ Icc xL xR,
      |deriv phiBarHalf x - deriv (fun z ↦ phi z tHalf) x| ≤
        2 * (xR - xL) * ((M4 / 1152 + (1 / 1440 : ℝ) * M5 * dt) * dt ^ 4) / c0 := by
  let e : ℝ → ℝ := fun z ↦ phiBarHalf z - phi z tHalf
  have he_cd2 : ContDiff ℝ (2 : ℕ) e := hphiBar_cd.sub hphi_cd
  have he_cd : ContDiff ℝ (1 : ℕ) e := he_cd2.of_le (by norm_num)
  have hrhoHalf_cd1 : ContDiff ℝ (1 : ℕ) (fun y ↦ vpDensity f vMin vMax y tHalf) := by
    let g : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 tHalf
    have hg : ContDiff ℝ (1 : ℕ∞) g :=
      (hf.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    simpa [g, vpDensity_def] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)
  have h2_eq : ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
  have hflux_cd : ContDiff ℝ (1 : ℕ)
      (fun y ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf) * deriv e y) :=
    (contDiff_const.sub (contDiff_const.mul hrhoHalf_cd1)).mul (h2_eq ▸ he_cd2).deriv'
  have hderiv_e : ∀ y, deriv e y = deriv phiBarHalf y - deriv (fun z ↦ phi z tHalf) y := fun y ↦
    ((hphiBar_cd.differentiable (by norm_num) y).hasDerivAt.sub
      (hphi_cd.differentiable (by norm_num) y).hasDerivAt).deriv
  have hR_nn : 0 ≤ (M4 / 1152 + (1 / 1440 : ℝ) * M5 * dt) * dt ^ 4 := by positivity
  have hres : ∀ y ∈ Icc xL xR,
      |deriv (fun z ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax z tHalf) * deriv e z) y| ≤
        (M4 / 1152 + (1 / 1440 : ℝ) * M5 * dt) * dt ^ 4 := by
    intro y hy
    have hfun : (fun z ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax z tHalf) * deriv e z) =
        fun z ↦ (lam ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax z tHalf) *
          (deriv phiBarHalf z - deriv (fun w ↦ phi w tHalf) z) := by
      ext z; rw [hderiv_e z]
    rw [hfun]
    exact secondOrderDiscreteRPE_residual_bound hv hT hdt htN htHalf hf hbc hvp hrpe2 y
      (hbnd4 y hy) (hbnd5 y hy)
  intro x hx_mem
  rw [← hderiv_e x]
  exact periodic_elliptic_gradient_bound hx hc0 hR_nn he_cd hflux_cd hper hellip hres x hx_mem

/-- Uniform-in-$\lambda$ quasi-neutral regime ($\lambda = 0$, $\rho^{n+1/2} \ge \rho_{\min} > 0$)
second-order $O(\Delta t^2)$ electric-field accuracy of the midpoint semi-discrete RPE: the
$\Delta t^2 / 24$ factor in the elliptic operator cancels $\Delta t^2$ from the $O(\Delta t^4)$
residual, yielding a clean $O(\Delta t^2)$ bound:
$$\left|\partial_x\bar{\phi}^{n+1/2}(x) - \partial_x\phi^{n+1/2}(x)\right|
  \le \frac{2 (x_R - x_L)}{\rho_{\min}}
    \left(\frac{M_4}{48} + \frac{M_5}{60} \Delta t\right) \Delta t^2.$$ -/
theorem secondOrderDiscreteRPE_quasiNeutral_electricField_error_le
    {dt T tHalf M4 M5 xL xR rhoMin : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {phiBarHalf : ℝ → ℝ} {vMin vMax : ℝ}
    (hx : xL < xR) (hrhoMin : 0 < rhoMin) (hv : vMin ≤ vMax) (hT : 0 < T) (hdt : 0 < dt)
    (hM4 : 0 ≤ M4) (hM5 : 0 ≤ M5)
    (htN : 0 ≤ tHalf - dt / 2) (htHalf : tHalf ≤ T)
    (hf : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ phi y tHalf))
    (hphiBar_cd : ContDiff ℝ (2 : ℕ) phiBarHalf)
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hper : Function.Periodic (fun y ↦ phiBarHalf y - phi y tHalf) (xR - xL))
    (hrho_lb : ∀ y ∈ Icc xL xR, rhoMin ≤ vpDensity f vMin vMax y tHalf)
    (hvp : IsVP1D 0 f vMin vMax phi T)
    (hrpe2 : IsSecondOrderDiscreteRPE 0 dt
      (fun x ↦ vpDensity f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpDensity f vMin vMax x tHalf)
      (fun x ↦ vpMomentum f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpMomentum f vMin vMax x tHalf)
      (fun x ↦ vpMomentumTensor f vMin vMax x tHalf)
      phiBarHalf)
    (hbnd4 : ∀ y ∈ Icc xL xR, |iteratedDeriv 4 (fun s ↦ vpDensity f vMin vMax y s) tHalf| ≤ M4)
    (hbnd5 : ∀ y ∈ Icc xL xR, ∀ s ∈ Ioo (tHalf - dt / 2) tHalf,
      |iteratedDeriv 5 (fun s ↦ vpDensity f vMin vMax y s) s| ≤ M5) :
    ∀ x ∈ Icc xL xR,
      |deriv phiBarHalf x - deriv (fun z ↦ phi z tHalf) x| ≤
        2 * (xR - xL) * (M4 / 48 + (1 / 60 : ℝ) * M5 * dt) / rhoMin * dt ^ 2 := by
  have hc0 : 0 < dt ^ 2 / 24 * rhoMin := by positivity
  have hellip : ∀ y ∈ Icc xL xR,
      dt ^ 2 / 24 * rhoMin ≤ |0 ^ 2 - dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf| := by
    intro y hy
    have hpos : 0 ≤ dt ^ 2 / 24 * vpDensity f vMin vMax y tHalf :=
      mul_nonneg (by positivity) (hrhoMin.le.trans (hrho_lb y hy))
    rw [zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hrho_lb y hy) (by positivity)
  have hgen := secondOrderDiscreteRPE_electricField_error_le hx hc0 hv hT hdt hM4 hM5
    htN htHalf hf hphi_cd hphiBar_cd hbc hper hellip hvp hrpe2 hbnd4 hbnd5
  intro x hx_mem
  have hdt2_ne : dt ^ 2 ≠ 0 := (sq_pos_of_pos hdt).ne'
  have hrho_ne : rhoMin ≠ 0 := hrhoMin.ne'
  refine (hgen x hx_mem).trans_eq ?_
  field_simp [hdt2_ne, hrho_ne]
  ring

/-- Second-order $O(\Delta t^2)$ electrostatic potential error bound: when $\bar{\phi}^{n+1/2}$
and $\phi^{n+1/2}$ satisfy a zero-mean (common integral) gauge on `[xL, xR]` and
$|\partial_x\bar{\phi}^{n+1/2} - \partial_x\phi^{n+1/2}| \le E_{\mathrm{err}} \Delta t^2$ on
`[xL, xR]`, the potential error satisfies
$|\bar{\phi}^{n+1/2}(x) - \phi^{n+1/2}(x)| \le (x_R - x_L) E_{\mathrm{err}} \Delta t^2$. -/
theorem secondOrderDiscreteRPE_potential_error_le {phiBarHalf phiHalf : ℝ → ℝ}
    {xL xR dt Eerr : ℝ} (hx : xL < xR) (hE : 0 ≤ Eerr)
    (hbar_cd : ContDiff ℝ (1 : ℕ) phiBarHalf)
    (hphi_cd : ContDiff ℝ (1 : ℕ) phiHalf)
    (hmean : ∫ y in xL..xR, phiBarHalf y = ∫ y in xL..xR, phiHalf y)
    (hgrad : ∀ y ∈ Icc xL xR, |deriv phiBarHalf y - deriv phiHalf y| ≤ Eerr * dt ^ 2) :
    ∀ x ∈ Icc xL xR, |phiBarHalf x - phiHalf x| ≤ (xR - xL) * Eerr * dt ^ 2 := by
  let e : ℝ → ℝ := fun y ↦ phiBarHalf y - phiHalf y
  have he_cd : ContDiff ℝ (1 : ℕ) e := hbar_cd.sub hphi_cd
  have h1 : ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_cast
  have he_deriv_cont : Continuous (deriv e) := (h1 ▸ he_cd).deriv'.continuous
  have hint_zero : ∫ y in xL..xR, e y = 0 := by
    change (∫ y in xL..xR, (phiBarHalf y - phiHalf y)) = 0
    rw [intervalIntegral.integral_sub (hbar_cd.continuous.intervalIntegrable xL xR)
      (hphi_cd.continuous.intervalIntegrable xL xR), hmean, sub_self]
  let G : ℝ → ℝ := fun z ↦ ∫ y in xL..z, e y
  have hG_deriv : ∀ z, HasDerivAt G (e z) z := fun z ↦
    he_cd.continuous.integral_hasStrictDerivAt xL z |>.hasDerivAt
  have hG_diff : Differentiable ℝ G := fun z ↦ (hG_deriv z).differentiableAt
  have hG_eq : G xL = G xR := by
    simp only [G, intervalIntegral.integral_same, hint_zero]
  obtain ⟨x0, hx0_mem, hx0_deriv⟩ := exists_deriv_eq_zero hx hG_diff.continuous.continuousOn hG_eq
  have hx0_zero : e x0 = 0 := by
    rw [← (hG_deriv x0).deriv]
    exact hx0_deriv
  intro x hx_mem
  have hftc : e x - e x0 = ∫ y in x0..x, deriv e y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (he_cd.differentiable one_ne_zero y).hasDerivAt)
      (he_deriv_cont.intervalIntegrable x0 x)).symm
  rw [hx0_zero, sub_zero] at hftc
  have huIcc_sub : uIcc x0 x ⊆ Icc xL xR :=
    uIcc_subset_Icc ⟨hx0_mem.1.le, hx0_mem.2.le⟩ hx_mem
  have hdist_le : |x - x0| ≤ xR - xL := by
    rw [abs_le]
    exact ⟨by linarith [hx0_mem.2, hx_mem.1], by linarith [hx0_mem.1, hx_mem.2]⟩
  have hderiv_e : ∀ y, deriv e y = deriv phiBarHalf y - deriv phiHalf y := fun y ↦
    ((hbar_cd.differentiable one_ne_zero y).hasDerivAt.sub
      (hphi_cd.differentiable one_ne_zero y).hasDerivAt).deriv
  change |e x| ≤ (xR - xL) * Eerr * dt ^ 2
  rw [hftc, ← Real.norm_eq_abs]
  calc
    ‖∫ y in x0..x, deriv e y‖
        ≤ (Eerr * dt ^ 2) * |x - x0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Real.norm_eq_abs, hderiv_e y]
            exact hgrad y (huIcc_sub (Ioc_subset_Icc_self hy))
    _ ≤ (Eerr * dt ^ 2) * (xR - xL) :=
          mul_le_mul_of_nonneg_left hdist_le (mul_nonneg hE (sq_nonneg dt))
    _ = (xR - xL) * Eerr * dt ^ 2 := by ring

/-! ### Concrete non-vacuity witness for semi-discrete RPE schemes -/

/-- Joint intended-domain non-vacuity witness: `(smoothQuasiNeutralProfile, 0)` on `[-1, 1]`
simultaneously satisfies `IsQuasiNeutralLimRPE`, `IsFirstOrderDiscreteRPE`, and
`IsSecondOrderDiscreteRPE` for all $\lambda, \Delta t, t^{n+1/2} \in \mathbb{R}$. -/
theorem isSecondOrderDiscreteRPE_smoothQuasiNeutralProfile (lam dt tHalf : ℝ) :
    IsQuasiNeutralLimRPE
        (fun x ↦ vpDensity smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun x ↦ vpMomentumTensor smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun _ ↦ 0) ∧
      IsFirstOrderDiscreteRPE lam dt
        (fun x ↦ vpDensity smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun x ↦ vpMomentum smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun x ↦ vpMomentumTensor smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun _ ↦ 0) ∧
      IsSecondOrderDiscreteRPE lam dt
        (fun x ↦ vpDensity smoothQuasiNeutralProfile (-1) 1 x (tHalf - dt / 2))
        (fun x ↦ vpDensity smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun x ↦ vpMomentum smoothQuasiNeutralProfile (-1) 1 x (tHalf - dt / 2))
        (fun x ↦ vpMomentum smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun x ↦ vpMomentumTensor smoothQuasiNeutralProfile (-1) 1 x tHalf)
        (fun _ ↦ 0) := by
  have hrho_eq : ∀ s x, vpDensity smoothQuasiNeutralProfile (-1) 1 x s = 1 := by
    intro s x
    have hqn := (isVP1D_smoothQuasiNeutralProfile lam).2.1.2 x 0 ⟨le_rfl, zero_le_one⟩
    simpa [vpDensity_apply, smoothQuasiNeutralProfile_apply] using hqn
  have hJ_const : ∀ s, ∃ c : ℝ, ∀ x, vpMomentum smoothQuasiNeutralProfile (-1) 1 x s = c :=
    fun s ↦ ⟨∫ v in (-1 : ℝ)..1, v * smoothQuasiNeutralProfile 0 v s, fun x ↦ by
      simp [vpMomentum_apply, smoothQuasiNeutralProfile_apply]⟩
  have hS_const : ∀ s, ∃ c : ℝ, ∀ x, vpMomentumTensor smoothQuasiNeutralProfile (-1) 1 x s = c :=
    fun s ↦ ⟨∫ v in (-1 : ℝ)..1, v ^ 2 * smoothQuasiNeutralProfile 0 v s, fun x ↦ by
      simp [vpMomentumTensor_apply, smoothQuasiNeutralProfile_apply]⟩
  obtain ⟨cJH, hcJH⟩ := hJ_const tHalf
  obtain ⟨cJN, hcJN⟩ := hJ_const (tHalf - dt / 2)
  obtain ⟨cSH, hcSH⟩ := hS_const tHalf
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [hcSH, deriv_const', deriv_const, mul_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, differentiableAt_const 0, trivial⟩
  · simp only [hrho_eq, hcJH, hcSH, deriv_const', deriv_const, mul_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, differentiableAt_const cJH,
      differentiableAt_const 0, by ring⟩
  · simp only [hrho_eq, hcJH, hcJN, hcSH, deriv_const', deriv_const, mul_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, differentiableAt_const cJN,
      differentiableAt_const cJH, differentiableAt_const 0, by ring⟩

/-- Combined quasi-neutral ($\lambda = 0$) second-order $O(\Delta t^2)$ electrostatic potential
error bound directly from `IsVP1D 0` and `IsSecondOrderDiscreteRPE 0` under a common-mean gauge on
`[xL, xR]`. -/
theorem secondOrderDiscreteRPE_quasiNeutral_potential_error_le
    {dt T tHalf M4 M5 xL xR rhoMin : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ} {phiBarHalf : ℝ → ℝ} {vMin vMax : ℝ}
    (hx : xL < xR) (hrhoMin : 0 < rhoMin) (hv : vMin ≤ vMax) (hT : 0 < T) (hdt : 0 < dt)
    (hM4 : 0 ≤ M4) (hM5 : 0 ≤ M5)
    (htN : 0 ≤ tHalf - dt / 2) (htHalf : tHalf ≤ T)
    (hf : ContDiff ℝ (5 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ phi y tHalf))
    (hphiBar_cd : ContDiff ℝ (2 : ℕ) phiBarHalf)
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hper : Function.Periodic (fun y ↦ phiBarHalf y - phi y tHalf) (xR - xL))
    (hmean : ∫ y in xL..xR, phiBarHalf y = ∫ y in xL..xR, phi y tHalf)
    (hrho_lb : ∀ y ∈ Icc xL xR, rhoMin ≤ vpDensity f vMin vMax y tHalf)
    (hvp : IsVP1D 0 f vMin vMax phi T)
    (hrpe2 : IsSecondOrderDiscreteRPE 0 dt
      (fun x ↦ vpDensity f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpDensity f vMin vMax x tHalf)
      (fun x ↦ vpMomentum f vMin vMax x (tHalf - dt / 2))
      (fun x ↦ vpMomentum f vMin vMax x tHalf)
      (fun x ↦ vpMomentumTensor f vMin vMax x tHalf)
      phiBarHalf)
    (hbnd4 : ∀ y ∈ Icc xL xR, |iteratedDeriv 4 (fun s ↦ vpDensity f vMin vMax y s) tHalf| ≤ M4)
    (hbnd5 : ∀ y ∈ Icc xL xR, ∀ s ∈ Ioo (tHalf - dt / 2) tHalf,
      |iteratedDeriv 5 (fun s ↦ vpDensity f vMin vMax y s) s| ≤ M5) :
    ∀ x ∈ Icc xL xR,
      |phiBarHalf x - phi x tHalf| ≤
        2 * (xR - xL) ^ 2 * (M4 / 48 + (1 / 60 : ℝ) * M5 * dt) / rhoMin * dt ^ 2 := by
  have hgrad := secondOrderDiscreteRPE_quasiNeutral_electricField_error_le hx hrhoMin hv hT hdt
    hM4 hM5 htN htHalf hf hphi_cd hphiBar_cd hbc hper hrho_lb hvp hrpe2 hbnd4 hbnd5
  have hE : 0 ≤ 2 * (xR - xL) * (M4 / 48 + (1 / 60 : ℝ) * M5 * dt) / rhoMin := by
    have hxpos : 0 < xR - xL := sub_pos.mpr hx
    positivity
  have hpot := secondOrderDiscreteRPE_potential_error_le hx hE (hphiBar_cd.of_le (by norm_num))
    (hphi_cd.of_le (by norm_num)) hmean hgrad
  intro x hx_mem
  refine (hpot x hx_mem).trans_eq ?_
  ring

end Papers.arxiv_2510_15854

end
