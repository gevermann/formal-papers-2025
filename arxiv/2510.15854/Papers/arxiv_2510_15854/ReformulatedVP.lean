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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reformulated Vlasov–Poisson System and Quasi-Neutral Equivalence

Physical Debye scales, velocity moments (`vpDensity`, `vpMomentum`, `vpKineticEnergy`,
`vpMomentumTensor`), the 1D1V Vlasov–Poisson system $P^\lambda$, its quasi-neutral limit $P^0$,
and the reformulated systems $RP^0$ and $RP^\lambda$, together with proofs of the continuity and
momentum balance equations, the equivalence criteria for $RP^0 \iff P^0$ and $RP^\lambda \iff
P^\lambda$, and smooth equilibrium and non-well-prepared witnesses.

## Main declarations

- `Papers.arxiv_2510_15854.debyeLength`, `Papers.arxiv_2510_15854.dimlessDebyeLength`,
  `Papers.arxiv_2510_15854.dimlessDebyeLength_pos`: physical and dimensionless Debye lengths.
- `Papers.arxiv_2510_15854.vpDensity`, `Papers.arxiv_2510_15854.vpMomentum`,
  `Papers.arxiv_2510_15854.vpKineticEnergy`, `Papers.arxiv_2510_15854.vpMomentumTensor`:
  macroscopic velocity moments $\rho$, $\rho u$, $W$, and $S$.
- `Papers.arxiv_2510_15854.IsVlasov1D`, `Papers.arxiv_2510_15854.IsPoisson1D`,
  `Papers.arxiv_2510_15854.IsVP1D`, `Papers.arxiv_2510_15854.IsQuasiNeutralVP1D`,
  `Papers.arxiv_2510_15854.IsReformulatedQuasiNeutralVP1D`,
  `Papers.arxiv_2510_15854.IsReformulatedVP1D`: classical PDE formulations for $P^\lambda$,
  $P^0$, $RP^0$, and $RP^\lambda$.
- `Papers.arxiv_2510_15854.continuity_eq_of_isVlasov1D`,
  `Papers.arxiv_2510_15854.momentum_eq_of_isVlasov1D`,
  `Papers.arxiv_2510_15854.eliminated_momentum_eq_of_isVlasov1D`: moment identities for smooth
  solutions.
- `Papers.arxiv_2510_15854.IsQuasiNeutralVP1D.to_isReformulatedQuasiNeutralVP1D`,
  `Papers.arxiv_2510_15854.isQuasiNeutralVP1D_iff_wellPrepared_of_isReformulated`: $P^0
  \Rightarrow RP^0$ and the $RP^0 \Rightarrow P^0$ well-prepared initial-data equivalence.
- `Papers.arxiv_2510_15854.IsVP1D.to_isReformulatedVP1D`,
  `Papers.arxiv_2510_15854.isVP1D_iff_wellPrepared_of_isReformulatedVP1D`: $P^\lambda
  \Rightarrow RP^\lambda$ and the $RP^\lambda \Rightarrow P^\lambda$ initial-data equivalence.
- `Papers.arxiv_2510_15854.smoothQuasiNeutralProfile`,
  `Papers.arxiv_2510_15854.isVP1D_smoothQuasiNeutralProfile`,
  `Papers.arxiv_2510_15854.isReformulatedVP1D_illPrepared_not_isVP1D`: concrete smooth
  equilibrium and non-well-prepared separation witnesses.

## Source correspondence

- `section2.tex` (`arXiv:2510.15854v1`):
  - Debye length (Sec. 2.1, lines 20–24): `debyeLength`, `dimlessDebyeLength`.
  - `\label{VP1-dim}`, `\label{Poisson1dim}` (lines 28–36): `vpDensity`,
    `vpMomentum`, `vpKineticEnergy`, `vpMomentumTensor`, `IsVlasov1D`, `IsPoisson1D`, `IsVP1D`.
  - `\label{VP1-dim-qls}`, `\label{VP1-dim-ql}` (lines 51–78): `IsQuasiNeutralVP1D`,
    `IsReformulatedQuasiNeutralVP1D`, `div_momentum_eq_zero_of_isQuasiNeutralVP1D`,
    `momentum_eq_of_isVlasov1D`.
  - Lemma 2.1 & Remark 2.1 (lines 81–110): `IsQuasiNeutralVP1D.to_isReformulatedQuasiNeutralVP1D`,
    `isQuasiNeutralVP1D_iff_wellPrepared_of_isReformulated`.
  - `\label{continuity}`, `\label{RPE}`
    (lines 120–140): `continuity_eq_of_isVlasov1D`, `eliminated_momentum_eq_of_isVlasov1D`,
    `IsReformulatedVP1D`.
  - Lemma 2.2 (lines 146–176): `IsVP1D.to_isReformulatedVP1D`,
    `isVP1D_iff_wellPrepared_of_isReformulatedVP1D`.

## Formalization Notes

None in statements. In the informal proof of Lemma 2.1 (`section2.tex:103`),
$\rho(x, t) = \rho(x, 0) + t \partial_x(\rho u)(x, 0)$ has a sign typo for
$\rho(x, 0) - t \partial_x(\rho u)(x, 0)$; similarly in Lemma 2.2 (`section2.tex:173`),
the linear-$t$ coefficient is $+ t(\partial_x(\rho u)(x, 0) +
\lambda^2 \partial_t\partial_{xx}\phi(x, 0))$ instead of
$- t(\partial_x(\rho u)(x, 0) + \lambda^2 \partial_t\partial_{xx}\phi(x, 0))$. Both
lemma statements are exact. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2510_15854

/-! ### Debye lengths and velocity moments -/

/-- The physical Debye length $\lambda_D = (\varepsilon_0 k_B T_0 / (e^2 n_0))^{1/2}$. -/
def debyeLength (eps0 kB T0 e n0 : ℝ) : ℝ :=
  Real.sqrt (eps0 * kB * T0 / (e ^ 2 * n0))

theorem debyeLength_def (eps0 kB T0 e n0 : ℝ) :
    debyeLength eps0 kB T0 e n0 = Real.sqrt (eps0 * kB * T0 / (e ^ 2 * n0)) := rfl

@[simp, grind =]
theorem debyeLength_apply (eps0 kB T0 e n0 : ℝ) :
    debyeLength eps0 kB T0 e n0 = Real.sqrt (eps0 * kB * T0 / (e ^ 2 * n0)) := rfl

/-- The dimensionless Debye length $\lambda = \lambda_D / x_0$. -/
def dimlessDebyeLength (x0 eps0 kB T0 e n0 : ℝ) : ℝ :=
  debyeLength eps0 kB T0 e n0 / x0

theorem dimlessDebyeLength_def (x0 eps0 kB T0 e n0 : ℝ) :
    dimlessDebyeLength x0 eps0 kB T0 e n0 = debyeLength eps0 kB T0 e n0 / x0 := rfl

@[simp, grind =]
theorem dimlessDebyeLength_apply (x0 eps0 kB T0 e n0 : ℝ) :
    dimlessDebyeLength x0 eps0 kB T0 e n0 = debyeLength eps0 kB T0 e n0 / x0 := rfl

/-- Positivity of the dimensionless Debye length when all physical scales are positive. -/
theorem dimlessDebyeLength_pos {x0 eps0 kB T0 e n0 : ℝ}
    (hx0 : 0 < x0) (heps : 0 < eps0) (hkB : 0 < kB) (hT0 : 0 < T0)
    (he : 0 < e) (hn0 : 0 < n0) :
    0 < dimlessDebyeLength x0 eps0 kB T0 e n0 := by
  rw [dimlessDebyeLength_apply, debyeLength_apply]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) hx0

/-- Electron number density $\rho(x, t) = \int_{v_{\min}}^{v_{\max}} f(x, v, t) \, \mathrm{d}v$. -/
def vpDensity (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) : ℝ :=
  ∫ v in vMin..vMax, f x v t

theorem vpDensity_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpDensity f vMin vMax = fun x t ↦ ∫ v in vMin..vMax, f x v t := rfl

@[simp, grind =]
theorem vpDensity_apply (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) :
    vpDensity f vMin vMax x t = ∫ v in vMin..vMax, f x v t := rfl

/-- Electron momentum $(\rho u)(x, t) = \int_{v_{\min}}^{v_{\max}} v f(x, v, t) \, \mathrm{d}v$. -/
def vpMomentum (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) : ℝ :=
  ∫ v in vMin..vMax, v * f x v t

theorem vpMomentum_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpMomentum f vMin vMax = fun x t ↦ ∫ v in vMin..vMax, v * f x v t := rfl

@[simp, grind =]
theorem vpMomentum_apply (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) :
    vpMomentum f vMin vMax x t = ∫ v in vMin..vMax, v * f x v t := rfl

/-- Kinetic energy density
$W(x, t) = \int_{v_{\min}}^{v_{\max}} \frac{v^2}{2} f(x, v, t) \, \mathrm{d}v$. -/
def vpKineticEnergy (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) : ℝ :=
  ∫ v in vMin..vMax, (v ^ 2 / 2) * f x v t

theorem vpKineticEnergy_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpKineticEnergy f vMin vMax = fun x t ↦ ∫ v in vMin..vMax, (v ^ 2 / 2) * f x v t := rfl

@[simp, grind =]
theorem vpKineticEnergy_apply (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) :
    vpKineticEnergy f vMin vMax x t = ∫ v in vMin..vMax, (v ^ 2 / 2) * f x v t := rfl

/-- Second velocity moment (momentum flux tensor)
$S(x, t) = \int_{v_{\min}}^{v_{\max}} v^2 f(x, v, t) \, \mathrm{d}v$. -/
def vpMomentumTensor (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) : ℝ :=
  ∫ v in vMin..vMax, v ^ 2 * f x v t

theorem vpMomentumTensor_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpMomentumTensor f vMin vMax = fun x t ↦ ∫ v in vMin..vMax, v ^ 2 * f x v t := rfl

@[simp, grind =]
theorem vpMomentumTensor_apply (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax x t : ℝ) :
    vpMomentumTensor f vMin vMax x t = ∫ v in vMin..vMax, v ^ 2 * f x v t := rfl

/-! ### Classical 1D1V Vlasov–Poisson systems $P^\lambda$, $P^0$, $RP^0$, and $RP^\lambda$ -/

/-- Classical 1D1V Vlasov equation
$\partial_t f + v \partial_x f + \partial_x \phi \partial_v f = 0$
on $\mathbb{R} \times [v_{\min}, v_{\max}] \times [0, T]$ with explicit differentiability guards. -/
def IsVlasov1D (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (vMin vMax T : ℝ) : Prop :=
  ∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc 0 T,
    DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
    DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
    DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
    DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
    deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
      deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0

theorem isVlasov1D_def (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (vMin vMax T : ℝ) :
    IsVlasov1D f phi vMin vMax T = (∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
      DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
      DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
      DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
      deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
        deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0) := rfl

@[simp, grind =]
theorem isVlasov1D_iff (f : ℝ → ℝ → ℝ → ℝ) (phi : ℝ → ℝ → ℝ) (vMin vMax T : ℝ) :
    IsVlasov1D f phi vMin vMax T ↔ ∀ x, ∀ v ∈ Icc vMin vMax, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ f y v t) x ∧
      DifferentiableAt ℝ (fun w ↦ f x w t) v ∧
      DifferentiableAt ℝ (fun s ↦ f x v s) t ∧
      DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
      deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x +
        deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v = 0 := Iff.rfl

/-- Classical 1D Poisson equation $\lambda^2 \partial_{xx} \phi = \rho - 1$
on $\mathbb{R} \times [0, T]$. -/
def IsPoisson1D (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x, ∀ t ∈ Icc 0 T,
    DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ phi y t)) x ∧
    lam ^ 2 * deriv (deriv (fun y ↦ phi y t)) x = vpDensity f vMin vMax x t - 1

theorem isPoisson1D_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsPoisson1D lam f vMin vMax phi T = (∀ x, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ phi y t)) x ∧
      lam ^ 2 * deriv (deriv (fun y ↦ phi y t)) x = vpDensity f vMin vMax x t - 1) := rfl

@[simp, grind =]
theorem isPoisson1D_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsPoisson1D lam f vMin vMax phi T ↔ ∀ x, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ phi y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ phi y t)) x ∧
      lam ^ 2 * deriv (deriv (fun y ↦ phi y t)) x = vpDensity f vMin vMax x t - 1 := Iff.rfl

/-- Dimensionless 1D1V Vlasov–Poisson system $P^\lambda$. -/
def IsVP1D (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  IsVlasov1D f phi vMin vMax T ∧ IsPoisson1D lam f vMin vMax phi T

theorem isVP1D_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsVP1D lam f vMin vMax phi T =
      (IsVlasov1D f phi vMin vMax T ∧ IsPoisson1D lam f vMin vMax phi T) := rfl

@[simp, grind =]
theorem isVP1D_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsVP1D lam f vMin vMax phi T ↔
      IsVlasov1D f phi vMin vMax T ∧ IsPoisson1D lam f vMin vMax phi T := Iff.rfl

/-- Quasi-neutral 1D1V Vlasov–Poisson system $P^0$
($\partial_t f + v \partial_x f + \partial_x \phi \partial_v f = 0$, $\rho = 1$). -/
def IsQuasiNeutralVP1D (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  IsVlasov1D f phi vMin vMax T ∧
    ∀ x, ∀ t ∈ Icc 0 T, vpDensity f vMin vMax x t = 1

theorem isQuasiNeutralVP1D_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsQuasiNeutralVP1D f vMin vMax phi T = (IsVlasov1D f phi vMin vMax T ∧
      ∀ x, ∀ t ∈ Icc 0 T, vpDensity f vMin vMax x t = 1) := rfl

@[simp, grind =]
theorem isQuasiNeutralVP1D_iff (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsQuasiNeutralVP1D f vMin vMax phi T ↔ IsVlasov1D f phi vMin vMax T ∧
      ∀ x, ∀ t ∈ Icc 0 T, vpDensity f vMin vMax x t = 1 := Iff.rfl

/-- Reformulated quasi-neutral Vlasov–Poisson system $RP^0$
($\partial_t f + v \partial_x f + \partial_x \phi \partial_v f = 0$ and
$\partial_x(\rho \partial_x \phi) = \partial_{xx} S$). -/
def IsReformulatedQuasiNeutralVP1D (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
    DifferentiableAt ℝ (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
    deriv (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
      deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x

theorem isReformulatedQuasiNeutralVP1D_def (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsReformulatedQuasiNeutralVP1D f vMin vMax phi T =
      (IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        deriv (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x) := rfl

@[simp, grind =]
theorem isReformulatedQuasiNeutralVP1D_iff (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsReformulatedQuasiNeutralVP1D f vMin vMax phi T ↔
      IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        deriv (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x := Iff.rfl

/-- Reformulated Vlasov–Poisson system $RP^\lambda$
($\partial_t f + v \partial_x f + \partial_x \phi \partial_v f = 0$ and
$-\partial_x[(\lambda^2 \partial_{tt} + \rho)\partial_x \phi] = -\partial_{xx} S$). -/
def IsReformulatedVP1D (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
    DifferentiableAt ℝ
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
    - deriv
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
      - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x

theorem isReformulatedVP1D_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsReformulatedVP1D lam f vMin vMax phi T =
      (IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        - deriv
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x) := rfl

@[simp, grind =]
theorem isReformulatedVP1D_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (vMin vMax : ℝ)
    (phi : ℝ → ℝ → ℝ) (T : ℝ) :
    IsReformulatedVP1D lam f vMin vMax phi T ↔
      IsVlasov1D f phi vMin vMax T ∧ ∀ x, ∀ t ∈ Icc 0 T,
        DifferentiableAt ℝ
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x ∧
        - deriv
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
            vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
          - deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x := Iff.rfl

/-! ### Moment equations and derivative calculus helpers -/

section SmoothMoments

private lemma contDiff_slice3_x {f : ℝ → ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (v t : ℝ) :
    ContDiff ℝ m (fun y ↦ f y v t) :=
  hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

private lemma contDiff_slice3_v {f : ℝ → ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x t : ℝ) :
    ContDiff ℝ m (fun w ↦ f x w t) :=
  hf.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

private lemma contDiff_slice3_t {f : ℝ → ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x v : ℝ) :
    ContDiff ℝ m (fun s ↦ f x v s) :=
  hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

private lemma contDiff_slice2_x {phi : ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hphi : ContDiff ℝ m (fun p : ℝ × ℝ ↦ phi p.1 p.2)) (t : ℝ) :
    ContDiff ℝ m (fun y ↦ phi y t) :=
  hphi.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_deriv_one {g : ℝ → ℝ} {m : ℕ} (hg : ContDiff ℝ (m + 1 : ℕ) g) :
    ContDiff ℝ (m : ℕ) (deriv g) := by
  have hm : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  rw [hm] at hg
  exact hg.deriv'

private lemma contDiff_uncurry3_dx {f : ℝ → ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ f y p.2.1 p.2.2) p.1) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (1, 0, 0)) :=
    (hf.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ f y p.2.1 p.2.2) p.1) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (1, 0, 0) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p) p :=
      (hf.differentiable hne p).hasFDerivAt
    have hx : HasDerivAt (fun y ↦ f y p.2.1 p.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (1, 0, 0)) p.1 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk
          ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))
    exact hx.deriv
  rw [heq]
  exact h1

private lemma contDiff_uncurry3_dt {f : ℝ → ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ f p.1 p.2.1 s) p.2.2) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 0, 1)) :=
    (hf.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun s ↦ f p.1 p.2.1 s) p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 0, 1) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p) p :=
      (hf.differentiable hne p).hasFDerivAt
    have ht : HasDerivAt (fun s ↦ f p.1 p.2.1 s)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) p (0, 0, 1)) p.2.2 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.2.2
        ((hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk
          (hasDerivAt_id p.2.2)))
    exact ht.deriv
  rw [heq]
  exact h1

private lemma contDiff_uncurry2_dx {phi : ℝ → ℝ → ℝ} {m : ℕ}
    (hphi : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun y ↦ phi y p.2) p.1) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (1, 0)) :=
    (hphi.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ phi y p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (1, 0) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ phi q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p) p :=
      (hphi.differentiable hne p).hasFDerivAt
    have hx : HasDerivAt (fun y ↦ phi y p.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (1, 0)) p.1 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact hx.deriv
  rw [heq]
  exact h1

private lemma contDiff_uncurry2_dt {phi : ℝ → ℝ → ℝ} {m : ℕ}
    (hphi : ContDiff ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2)) :
    ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ phi p.1 s) p.2) := by
  have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by rw [hm1]; simp
  have h1 : ContDiff ℝ (m : ℕ)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (0, 1)) :=
    (hphi.fderiv_right (m := (m : ℕ∞)) (by rw [hm1]; exact le_rfl)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ phi p.1 s) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (0, 1) := by
    ext p
    have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ phi q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p) p :=
      (hphi.differentiable hne p).hasFDerivAt
    have ht : HasDerivAt (fun s ↦ phi p.1 s)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ phi q.1 q.2) p (0, 1)) p.2 := by
      simpa [Function.comp_def] using hd.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact ht.deriv
  rw [heq]
  exact h1

private lemma hasDerivAt_integral_param {g : ℝ → ℝ → ℝ} (vMin vMax : ℝ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ ∫ v in vMin..vMax, g z v)
      (∫ v in vMin..vMax, deriv (fun y ↦ g y v) z₀) z₀ := by
  let s : Set ℝ := Icc (z₀ - 1) (z₀ + 1)
  have hs_nhds : s ∈ nhds z₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hcompact : IsCompact (s ×ˢ uIcc vMin vMax) := isCompact_Icc.prod isCompact_uIcc
  have hDg_cont : Continuous
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) p (1, 0)) :=
    ((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hDg_cont.continuousOn
  have hderiv : ∀ x v, HasDerivAt (fun y ↦ g y v)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)) x := fun x v ↦ by
    have hd := (hg.differentiable one_ne_zero (x, v)).hasFDerivAt
    simpa [Function.comp_def] using
      hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  have hmeas : ∀ᶠ x in nhds z₀,
      AEStronglyMeasurable (fun v ↦ g x v) (volume.restrict (uIoc vMin vMax)) :=
    Filter.Eventually.of_forall fun x ↦
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hint0 : IntervalIntegrable (fun v ↦ g z₀ v) volume vMin vMax :=
    (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable vMin vMax
  have hmeas' : AEStronglyMeasurable
      (fun v ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (z₀, v) (1, 0))
      (volume.restrict (uIoc vMin vMax)) :=
    (hDg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ v ∂volume, v ∈ uIoc vMin vMax → ∀ x ∈ s,
      ‖fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)‖ ≤ M :=
    Filter.Eventually.of_forall fun v hv x hx ↦
      hM (x, v) ⟨hx, uIoc_subset_uIcc hv⟩
  have hdiff_ae : ∀ᵐ v ∂volume, v ∈ uIoc vMin vMax → ∀ x ∈ s,
      HasDerivAt (fun y ↦ g y v)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, v) (1, 0)) x :=
    Filter.Eventually.of_forall fun v _ x _ ↦ hderiv x v
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hmeas hint0 hmeas' hbound continuousOn_const.intervalIntegrable hdiff_ae).2
  refine hI.congr_deriv (intervalIntegral.integral_congr fun v _ ↦ ?_)
  exact (hderiv z₀ v).deriv.symm

private lemma contDiff_vpMoment_t {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (p : ℕ) (x : ℝ) :
    ContDiff ℝ (m : ℕ) (fun t ↦ ∫ v in vMin..vMax, v ^ p * f x v t) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ p * f x q.2 q.1
  have hg : ContDiff ℝ (m : ℕ∞) g :=
    (contDiff_snd.pow p).mul (hf.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))
  simpa [g] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma contDiff_vpMoment_x {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (p : ℕ) (t : ℝ) :
    ContDiff ℝ (m : ℕ) (fun x ↦ ∫ v in vMin..vMax, v ^ p * f x v t) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ p * f q.1 q.2 t
  have hg : ContDiff ℝ (m : ℕ∞) g :=
    (contDiff_snd.pow p).mul (hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  simpa [g] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma contDiff_vpMoment_xt {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (p : ℕ) :
    ContDiff ℝ (m : ℕ) (fun q : ℝ × ℝ ↦ ∫ v in vMin..vMax, v ^ p * f q.1 v q.2) := by
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 ^ p * f q.1.1 q.2 q.1.2
  have hg : ContDiff ℝ (m : ℕ∞) g :=
    (contDiff_snd.pow p).mul
      (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))
  simpa [g] using hg.parametric_intervalIntegral (a := vMin) (b := vMax)

private lemma schwarz_swap_2 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ g p.1 p.2)) (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ g y τ) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ g y τ) t) x := by
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hG_diff : DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)
  have hsym := second_derivative_symmetric (𝕜 := ℝ) (f := G)
    (fun p ↦ (hg.differentiable (by norm_num) p).hasFDerivAt)
    hG_diff.hasFDerivAt ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have h_tx : HasDerivAt (fun τ ↦ deriv (fun y ↦ g y τ) x)
      (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (1, 0)) t := by
    have ht1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ G) (x, t))) (x, t) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp (x, t)
        hG_diff.hasFDerivAt
    have ht2 := ht1.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    refine ht2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hd : HasFDerivAt G (fderiv ℝ G (x, τ)) (x, τ) :=
      (hg.differentiable (by norm_num) (x, τ)).hasFDerivAt
    have hx : HasDerivAt (fun y ↦ g y τ) (fderiv ℝ G (x, τ) (1, 0)) x := by
      simpa [G, Function.comp_def] using
        hd.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x τ))
    exact hx.deriv
  have h_xt : HasDerivAt (fun y ↦ deriv (fun τ ↦ g y τ) t)
      (fderiv ℝ (fderiv ℝ G) (x, t) (1, 0) (0, 1)) x := by
    have hx1 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ G) (x, t))) (x, t) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp (x, t)
        hG_diff.hasFDerivAt
    have hx2 := hx1.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    refine hx2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    have hd : HasFDerivAt G (fderiv ℝ G (y, t)) (y, t) :=
      (hg.differentiable (by norm_num) (y, t)).hasFDerivAt
    have ht : HasDerivAt (fun τ ↦ g y τ) (fderiv ℝ G (y, t) (0, 1)) t := by
      simpa [G, Function.comp_def] using
        hd.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    exact ht.deriv
  rw [h_tx.deriv, h_xt.deriv]
  simpa using hsym.symm

private lemma deriv_vpDensity_t {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x t : ℝ) :
    deriv (fun s ↦ vpDensity f vMin vMax x s) t =
      ∫ v in vMin..vMax, deriv (fun s ↦ f x v s) t := by
  let g : ℝ → ℝ → ℝ := fun s v ↦ f x v s
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    hf.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
  exact (hasDerivAt_integral_param vMin vMax hg t).deriv

private lemma deriv_vpMomentum_x {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x t : ℝ) :
    deriv (fun y ↦ vpMomentum f vMin vMax y t) x =
      ∫ v in vMin..vMax, v * deriv (fun y ↦ f y v t) x := by
  let g : ℝ → ℝ → ℝ := fun y v ↦ v * f y v t
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    contDiff_snd.mul (hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have h := (hasDerivAt_integral_param vMin vMax hg x).deriv
  refine h.trans (intervalIntegral.integral_congr fun v _ ↦ ?_)
  dsimp only [g]
  rw [deriv_const_mul]
  exact ((contDiff_slice3_x hf v t).differentiable one_ne_zero x)

private lemma deriv_vpMomentum_t {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x t : ℝ) :
    deriv (fun s ↦ vpMomentum f vMin vMax x s) t =
      ∫ v in vMin..vMax, v * deriv (fun s ↦ f x v s) t := by
  let g : ℝ → ℝ → ℝ := fun s v ↦ v * f x v s
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    contDiff_snd.mul (hf.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)))
  have h := (hasDerivAt_integral_param vMin vMax hg t).deriv
  refine h.trans (intervalIntegral.integral_congr fun v _ ↦ ?_)
  dsimp only [g]
  rw [deriv_const_mul]
  exact ((contDiff_slice3_t hf x v).differentiable one_ne_zero t)

private lemma deriv_vpMomentumTensor_x {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) (x t : ℝ) :
    deriv (fun y ↦ vpMomentumTensor f vMin vMax y t) x =
      ∫ v in vMin..vMax, v ^ 2 * deriv (fun y ↦ f y v t) x := by
  let g : ℝ → ℝ → ℝ := fun y v ↦ v ^ 2 * f y v t
  have hg : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    (contDiff_snd.pow 2).mul
      (hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have h := (hasDerivAt_integral_param vMin vMax hg x).deriv
  refine h.trans (intervalIntegral.integral_congr fun v _ ↦ ?_)
  dsimp only [g]
  rw [deriv_const_mul]
  exact ((contDiff_slice3_x hf v t).differentiable one_ne_zero x)

private lemma integral_deriv_v_eq_zero {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) {x t : ℝ}
    (hbc : f x vMin t = 0 ∧ f x vMax t = 0) :
    ∫ v in vMin..vMax, deriv (fun w ↦ f x w t) v = 0 := by
  have hc : Continuous (fun v ↦ deriv (fun w ↦ f x w t) v) :=
    (contDiff_slice3_v hf x t).continuous_deriv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦ f x w t)
    (fun v _ ↦ ((contDiff_slice3_v hf x t).differentiable one_ne_zero v).hasDerivAt)
    (hc.intervalIntegrable vMin vMax)]
  rw [hbc.1, hbc.2, sub_self]

private lemma integral_mul_deriv_v_eq_neg {f : ℝ → ℝ → ℝ → ℝ} {vMin vMax : ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) {x t : ℝ}
    (hbc : f x vMin t = 0 ∧ f x vMax t = 0) :
    ∫ v in vMin..vMax, v * deriv (fun w ↦ f x w t) v = -vpDensity f vMin vMax x t := by
  have hc : Continuous (fun v ↦ deriv (fun w ↦ f x w t) v) :=
    (contDiff_slice3_v hf x t).continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := vMin) (b := vMax)
    (u := fun v ↦ v) (u' := fun _ ↦ 1) (v := fun v ↦ f x v t)
    (v' := fun v ↦ deriv (fun w ↦ f x w t) v)
    (fun v _ ↦ hasDerivAt_id v)
    (fun v _ ↦ ((contDiff_slice3_v hf x t).differentiable one_ne_zero v).hasDerivAt)
    continuousOn_const.intervalIntegrable (hc.intervalIntegrable vMin vMax)
  simp only [one_mul, hbc.1, hbc.2, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, vpDensity_apply]

/-- Continuity equation: $\partial_t \rho + \partial_x(\rho u) = 0$
on $\mathbb{R} \times [0, T]$ for smooth solutions of the 1D Vlasov equation with vanishing
velocity-boundary flux. -/
theorem continuity_eq_of_isVlasov1D {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ}
    {vMin vMax T : ℝ} (hv : vMin ≤ vMax)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hvl : IsVlasov1D f phi vMin vMax T) :
    ∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ vpDensity f vMin vMax x s) t +
        deriv (fun y ↦ vpMomentum f vMin vMax y t) x = 0 := by
  intro x t ht
  rw [deriv_vpDensity_t hf x t, deriv_vpMomentum_x hf x t]
  have hi1 : IntervalIntegrable (fun v ↦ deriv (fun s ↦ f x v s) t) volume vMin vMax :=
    ((contDiff_uncurry3_dt (m := 0) hf).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable
      vMin vMax
  have hi2 : IntervalIntegrable (fun v ↦ v * deriv (fun y ↦ f y v t) x) volume vMin vMax :=
    (continuous_id.mul ((contDiff_uncurry3_dx (m := 0) hf).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable
      vMin vMax
  have hpoint : ∀ v ∈ Icc vMin vMax,
      deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x =
        -(deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v) := fun v hvm ↦ by
    have h := (hvl x v hvm t ht).2.2.2.2
    linarith
  rw [← intervalIntegral.integral_add hi1 hi2]
  have hcongr : ∫ v in vMin..vMax,
      (deriv (fun s ↦ f x v s) t + v * deriv (fun y ↦ f y v t) x) =
      ∫ v in vMin..vMax, -(deriv (fun y ↦ phi y t) x * deriv (fun w ↦ f x w t) v) := by
    refine intervalIntegral.integral_congr fun v hvu ↦ hpoint v ?_
    rw [uIcc_of_le hv] at hvu
    exact hvu
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    integral_deriv_v_eq_zero hf (hbc x t ht), mul_zero, neg_zero]

/-- Divergence-free momentum constraint: under $P^0$ on a nontrivial time
interval $0 < T$, $\partial_x(\rho u) = 0$ on $\mathbb{R} \times [0, T]$. -/
theorem div_momentum_eq_zero_of_isQuasiNeutralVP1D {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ}
    {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hqn : IsQuasiNeutralVP1D f vMin vMax phi T) :
    ∀ x, ∀ t ∈ Icc 0 T, deriv (fun y ↦ vpMomentum f vMin vMax y t) x = 0 := by
  intro x t ht
  have hcont := continuity_eq_of_isVlasov1D hv hf hbc hqn.1 x t ht
  have hconst : (fun s ↦ vpDensity f vMin vMax x s) =ᶠ[nhdsWithin t (Icc 0 T)] fun _ ↦ 1 :=
    eventually_nhdsWithin_of_forall fun s hs ↦ hqn.2 x s hs
  have hud : UniqueDiffWithinAt ℝ (Icc 0 T) t := (uniqueDiffOn_Icc hT) t ht
  have hdiff : DifferentiableAt ℝ (fun s ↦ vpDensity f vMin vMax x s) t := by
    simpa only [vpDensity_def, one_mul, pow_zero] using
      (contDiff_vpMoment_t hf 0 x).differentiable one_ne_zero t
  have hw : derivWithin (fun s ↦ vpDensity f vMin vMax x s) (Icc 0 T) t =
      deriv (fun s ↦ vpDensity f vMin vMax x s) t :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hud
  have hw0 : derivWithin (fun s ↦ vpDensity f vMin vMax x s) (Icc 0 T) t =
      derivWithin (fun _ ↦ (1 : ℝ)) (Icc 0 T) t :=
    Filter.EventuallyEq.derivWithin_eq_of_mem hconst ht
  have hc0 : derivWithin (fun _ ↦ (1 : ℝ)) (Icc 0 T) t = 0 :=
    (hasDerivWithinAt_const t (Icc 0 T) (1 : ℝ)).derivWithin hud
  rw [← hw, hw0, hc0] at hcont
  linarith

/-- First-moment (momentum) equation:
$\partial_t(\rho u) + \partial_x S = \rho \partial_x \phi$ on $\mathbb{R} \times [0, T]$. -/
theorem momentum_eq_of_isVlasov1D {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ}
    {vMin vMax T : ℝ} (hv : vMin ≤ vMax)
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hvl : IsVlasov1D f phi vMin vMax T) :
    ∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ vpMomentum f vMin vMax x s) t +
        deriv (fun y ↦ vpMomentumTensor f vMin vMax y t) x =
        vpDensity f vMin vMax x t * deriv (fun y ↦ phi y t) x := by
  intro x t ht
  rw [deriv_vpMomentum_t hf x t, deriv_vpMomentumTensor_x hf x t]
  have hi1 : IntervalIntegrable (fun v ↦ v * deriv (fun s ↦ f x v s) t) volume vMin vMax :=
    (continuous_id.mul ((contDiff_uncurry3_dt (m := 0) hf).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable
      vMin vMax
  have hi2 : IntervalIntegrable (fun v ↦ v ^ 2 * deriv (fun y ↦ f y v t) x) volume vMin vMax :=
    ((continuous_id.pow 2).mul ((contDiff_uncurry3_dx (m := 0) hf).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable
      vMin vMax
  have hpoint : ∀ v ∈ Icc vMin vMax,
      v * deriv (fun s ↦ f x v s) t + v ^ 2 * deriv (fun y ↦ f y v t) x =
        -(deriv (fun y ↦ phi y t) x * (v * deriv (fun w ↦ f x w t) v)) := fun v hvm ↦ by
    have h := (hvl x v hvm t ht).2.2.2.2
    linear_combination v * h
  rw [← intervalIntegral.integral_add hi1 hi2]
  have hcongr : ∫ v in vMin..vMax,
      (v * deriv (fun s ↦ f x v s) t + v ^ 2 * deriv (fun y ↦ f y v t) x) =
      ∫ v in vMin..vMax, -(deriv (fun y ↦ phi y t) x * (v * deriv (fun w ↦ f x w t) v)) := by
    refine intervalIntegral.integral_congr fun v hvu ↦ hpoint v ?_
    rw [uIcc_of_le hv] at hvu
    exact hvu
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    integral_mul_deriv_v_eq_neg hf (hbc x t ht)]
  ring

/-- Eliminated-momentum equation:
$\partial_{tt} \rho - \partial_{xx} S + \partial_x(\rho \partial_x \phi) = 0$
on $\mathbb{R} \times [0, T]$. -/
theorem eliminated_momentum_eq_of_isVlasov1D {f : ℝ → ℝ → ℝ → ℝ} {phi : ℝ → ℝ → ℝ}
    {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hvl : IsVlasov1D f phi vMin vMax T) :
    ∀ x, ∀ t ∈ Icc 0 T,
      deriv (deriv (fun s ↦ vpDensity f vMin vMax x s)) t -
        deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x +
        deriv (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x = 0 := by
  intro x t ht
  have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    hf.of_le (by norm_num)
  have hud_t : UniqueDiffWithinAt ℝ (Icc 0 T) t := (uniqueDiffOn_Icc hT) t ht
  have hcont_eq : ∀ s ∈ Icc 0 T,
      deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
        deriv (fun y ↦ vpMomentum f vMin vMax y s) x = 0 :=
    fun s hs ↦ continuity_eq_of_isVlasov1D hv hf1 hbc hvl x s hs
  have hmom_eq : ∀ y,
      deriv (fun s ↦ vpMomentum f vMin vMax y s) t +
        deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y =
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y :=
    fun y ↦ momentum_eq_of_isVlasov1D hv hf1 hbc hvl y t ht
  have hru_cd : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦ vpMomentum f vMin vMax q.1 q.2) := by
    simpa only [vpMomentum_def, pow_one] using contDiff_vpMoment_xt (m := 2) hf 1
  have hS_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ vpMomentumTensor f vMin vMax y t) := by
    simpa only [vpMomentumTensor_def] using contDiff_vpMoment_x (m := 2) hf 2 t
  have hrho_tc : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
    simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
  have hrho_t_cd : ContDiff ℝ (1 : ℕ) (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s) :=
    contDiff_deriv_one (m := 1) hrho_tc
  have hru_xt_cd : ContDiff ℝ (1 : ℕ) (fun s ↦ deriv (fun y ↦ vpMomentum f vMin vMax y s) x) :=
    (contDiff_uncurry2_dx (m := 1) hru_cd).comp (contDiff_const.prodMk contDiff_id)
  have h_dt_eq : deriv (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
      deriv (fun y ↦ vpMomentum f vMin vMax y s) x) t = 0 := by
    have hsum_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
        deriv (fun y ↦ vpMomentum f vMin vMax y s) x) t :=
      (hrho_t_cd.differentiable one_ne_zero t).add (hru_xt_cd.differentiable one_ne_zero t)
    have h0 : derivWithin (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
        deriv (fun y ↦ vpMomentum f vMin vMax y s) x) (Icc 0 T) t = 0 := by
      have hcongr : (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
          deriv (fun y ↦ vpMomentum f vMin vMax y s) x) =ᶠ[nhdsWithin t (Icc 0 T)]
          fun _ ↦ 0 :=
        eventually_nhdsWithin_of_forall fun s hs ↦ hcont_eq s hs
      rw [Filter.EventuallyEq.derivWithin_eq_of_mem hcongr ht,
        (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).derivWithin hud_t]
    rw [← hsum_diff.hasDerivAt.hasDerivWithinAt.derivWithin hud_t, h0]
  have h_dt_add : deriv (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
      deriv (fun y ↦ vpMomentum f vMin vMax y s) x) t =
      deriv (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s) t +
        deriv (fun s ↦ deriv (fun y ↦ vpMomentum f vMin vMax y s) x) t :=
    ((hrho_t_cd.differentiable one_ne_zero t).hasDerivAt.add
      (hru_xt_cd.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [h_dt_add] at h_dt_eq
  have hswap := schwarz_swap_2 (g := fun y s ↦ vpMomentum f vMin vMax y s)
    (hru_cd.of_le (by norm_num)) x t
  have hru_tx_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun s ↦ vpMomentum f vMin vMax y s) t) :=
    (contDiff_uncurry2_dt (m := 1) hru_cd).comp (contDiff_id.prodMk contDiff_const)
  have hS_x_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y) :=
    contDiff_deriv_one (m := 1) hS_cd
  have h_dx_eq := congrArg (fun g : ℝ → ℝ ↦ deriv g x) (funext hmom_eq)
  have h_dx_add : deriv (fun y ↦ deriv (fun s ↦ vpMomentum f vMin vMax y s) t +
      deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y) x =
      deriv (fun y ↦ deriv (fun s ↦ vpMomentum f vMin vMax y s) t) x +
        deriv (fun y ↦ deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y) x :=
    ((hru_tx_cd.differentiable one_ne_zero x).hasDerivAt.add
      (hS_x_cd.differentiable one_ne_zero x).hasDerivAt).deriv
  rw [h_dx_add] at h_dx_eq
  have h_dt_rho : deriv (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s) t =
      deriv (deriv (fun s ↦ vpDensity f vMin vMax x s)) t := rfl
  have h_dx_S : deriv (fun y ↦ deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y) x =
      deriv (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x := rfl
  rw [h_dt_rho] at h_dt_eq
  rw [h_dx_S] at h_dx_eq
  linarith

/-! ### Quasi-neutral equivalence $RP^0 \iff P^0$ -/

/-- Direct implication $P^0 \Rightarrow RP^0$: every smooth solution of the quasi-neutral
Vlasov–Poisson system $P^0$ satisfies the reformulated system $RP^0$. -/
theorem IsQuasiNeutralVP1D.to_isReformulatedQuasiNeutralVP1D {f : ℝ → ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ → ℝ} {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hqn : IsQuasiNeutralVP1D f vMin vMax phi T) :
    IsReformulatedQuasiNeutralVP1D f vMin vMax phi T := by
  refine ⟨hqn.1, fun x t ht ↦ ?_⟩
  have hf1 : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    hf.of_le (by norm_num)
  have hrho_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ vpDensity f vMin vMax y t) := by
    simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_x (m := 1) hf1 0 t
  have hphi_dx_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun z ↦ phi z t) y) :=
    contDiff_deriv_one (m := 1) (contDiff_slice2_x hphi t)
  have hS_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ vpMomentumTensor f vMin vMax y t) := by
    simpa only [vpMomentumTensor_def] using contDiff_vpMoment_x (m := 2) hf 2 t
  have hS_dx_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun z ↦ vpMomentumTensor f vMin vMax z t) y) :=
    contDiff_deriv_one (m := 1) hS_cd
  have hd1 : DifferentiableAt ℝ (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x :=
    (hrho_cd.mul hphi_dx_cd).differentiable one_ne_zero x
  have hd2 : DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x :=
    hS_dx_cd.differentiable one_ne_zero x
  refine ⟨hd1, hd2, ?_⟩
  have helm := eliminated_momentum_eq_of_isVlasov1D hv hT hf hbc hqn.1 x t ht
  have hud : UniqueDiffWithinAt ℝ (Icc 0 T) t := (uniqueDiffOn_Icc hT) t ht
  have hrho_t_cd : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
    simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
  have hrho_t_cd1 : ContDiff ℝ (1 : ℕ) (deriv (fun s ↦ vpDensity f vMin vMax x s)) :=
    contDiff_deriv_one (m := 1) hrho_t_cd
  have hderiv_const : ∀ s ∈ Icc 0 T, deriv (fun τ ↦ vpDensity f vMin vMax x τ) s = 0 := by
    intro s hs
    have hc : (fun τ ↦ vpDensity f vMin vMax x τ) =ᶠ[nhdsWithin s (Icc 0 T)] fun _ ↦ 1 :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ hqn.2 x τ hτ
    have hud_s := (uniqueDiffOn_Icc hT) s hs
    have hd_s : DifferentiableAt ℝ (fun τ ↦ vpDensity f vMin vMax x τ) s :=
      hrho_t_cd.differentiable (by norm_num) s
    rw [← hd_s.hasDerivAt.hasDerivWithinAt.derivWithin hud_s,
      Filter.EventuallyEq.derivWithin_eq_of_mem hc hs,
      (hasDerivWithinAt_const s (Icc 0 T) (1 : ℝ)).derivWithin hud_s]
  have hderiv2 : deriv (deriv (fun s ↦ vpDensity f vMin vMax x s)) t = 0 := by
    have hc2 : deriv (fun τ ↦ vpDensity f vMin vMax x τ) =ᶠ[nhdsWithin t (Icc 0 T)] fun _ ↦ 0 :=
      eventually_nhdsWithin_of_forall hderiv_const
    have hd2_t : DifferentiableAt ℝ (deriv (fun s ↦ vpDensity f vMin vMax x s)) t :=
      hrho_t_cd1.differentiable one_ne_zero t
    rw [← hd2_t.hasDerivAt.hasDerivWithinAt.derivWithin hud,
      Filter.EventuallyEq.derivWithin_eq_of_mem hc2 ht,
      (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).derivWithin hud]
  linarith

/-- Quasi-neutral equivalence ($RP^0 \iff P^0$): given a smooth solution of the reformulated
quasi-neutral system $RP^0$ on $[0, T]$ ($T > 0$) with vanishing velocity-boundary flux, it solves
$P^0$ if and only if the initial data are well prepared: $\rho(x, 0) = 1$ and
$\partial_x(\rho u)(x, 0) = 0$ for all $x \in \mathbb{R}$. -/
theorem isQuasiNeutralVP1D_iff_wellPrepared_of_isReformulated {f : ℝ → ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ → ℝ} {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hrp0 : IsReformulatedQuasiNeutralVP1D f vMin vMax phi T) :
    IsQuasiNeutralVP1D f vMin vMax phi T ↔
      (∀ x, vpDensity f vMin vMax x 0 = 1) ∧
        (∀ x, deriv (fun y ↦ vpMomentum f vMin vMax y 0) x = 0) := by
  have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    hf.of_le (by norm_num)
  constructor
  · intro hqn
    refine ⟨fun x ↦ hqn.2 x 0 ⟨le_rfl, hT.le⟩, fun x ↦ ?_⟩
    exact div_momentum_eq_zero_of_isQuasiNeutralVP1D hv hT hf1 hbc hqn x 0 ⟨le_rfl, hT.le⟩
  · rintro ⟨hrho0, hdiv0⟩
    refine ⟨hrp0.1, fun x t ht ↦ ?_⟩
    have hrho_t_cd : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
      simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
    have hrho_t_cd1 : ContDiff ℝ (1 : ℕ) (deriv (fun τ' ↦ vpDensity f vMin vMax x τ')) :=
      contDiff_deriv_one (m := 1) hrho_t_cd
    have helm : ∀ s ∈ Icc 0 T,
        deriv (deriv (fun τ ↦ vpDensity f vMin vMax x τ)) s = 0 := fun s hs ↦ by
      have h1 := eliminated_momentum_eq_of_isVlasov1D hv hT hf hbc hrp0.1 x s hs
      have h2 := (hrp0.2 x s hs).2.2
      linarith
    have hcont : ∀ s ∈ Icc 0 T,
        deriv (fun τ ↦ vpDensity f vMin vMax x τ) s +
          deriv (fun y ↦ vpMomentum f vMin vMax y s) x = 0 :=
      fun s hs ↦ continuity_eq_of_isVlasov1D hv hf1 hbc hrp0.1 x s hs
    have hdt0 : deriv (fun τ ↦ vpDensity f vMin vMax x τ) 0 = 0 := by
      have h0 := hcont 0 ⟨le_rfl, hT.le⟩
      rw [hdiv0 x, add_zero] at h0
      exact h0
    have hderiv1_zero : ∀ s ∈ Icc 0 T, deriv (fun τ ↦ vpDensity f vMin vMax x τ) s = 0 := by
      intro s hs
      have hd_diff : ∀ τ ∈ Ico 0 s,
          HasDerivWithinAt (deriv (fun τ' ↦ vpDensity f vMin vMax x τ')) 0 (Ici τ) τ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le.trans hs.2⟩
        have hd2 := (hrho_t_cd1.differentiable one_ne_zero τ).hasDerivAt
        rw [helm τ hτT] at hd2
        exact hd2.hasDerivWithinAt
      have hc : ContinuousOn (deriv (fun τ' ↦ vpDensity f vMin vMax x τ')) (Icc 0 s) :=
        hrho_t_cd1.continuous.continuousOn
      have hconst := constant_of_has_deriv_right_zero hc hd_diff s ⟨hs.1, le_rfl⟩
      exact hconst.trans hdt0
    have hrho_diff : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun τ ↦ vpDensity f vMin vMax x τ) 0 (Ici s) s := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hd1 := (hrho_t_cd.differentiable (by norm_num) s).hasDerivAt
      rw [hderiv1_zero s hsT] at hd1
      exact hd1.hasDerivWithinAt
    have hrho_c : ContinuousOn (fun τ ↦ vpDensity f vMin vMax x τ) (Icc 0 t) :=
      hrho_t_cd.continuous.continuousOn
    have hconst_rho := constant_of_has_deriv_right_zero hrho_c hrho_diff t ⟨ht.1, le_rfl⟩
    exact hconst_rho.trans (hrho0 x)

/-! ### General $RP^\lambda \iff P^\lambda$ equivalence (Lemma 2.2) -/

/-- Mixed third partial commutation for smooth $\phi(x, t)$:
$\partial_t (\partial_{xx} \phi)(x, t) = \partial_x (\partial_t \partial_x \phi)(x, t)$ and
$\partial_{tt} (\partial_{xx} \phi)(x, t) = \partial_x (\partial_{tt} \partial_x \phi)(x, t)$. -/
private lemma mixed_partials_phi {phi : ℝ → ℝ → ℝ}
    (hphi : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2)) (x t : ℝ) :
    deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) t =
      deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) t) x ∧
    deriv (deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x)) t =
      deriv (fun y ↦ deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t) x := by
  let g1 : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ phi z s) y
  have hg1 : ContDiff ℝ (3 : ℕ) (fun p : ℝ × ℝ ↦ g1 p.1 p.2) :=
    contDiff_uncurry2_dx (m := 3) hphi
  have hswap1 : deriv (fun s ↦ deriv (fun y ↦ g1 y s) x) t =
      deriv (fun y ↦ deriv (fun s ↦ g1 y s) t) x :=
    schwarz_swap_2 (g := g1) (hg1.of_le (by norm_num)) x t
  let g2 : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun τ ↦ g1 y τ) s
  have hg2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ g2 p.1 p.2) :=
    contDiff_uncurry2_dt (m := 2) hg1
  have hswap2 : deriv (fun τ ↦ deriv (fun y ↦ g2 y τ) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ g2 y τ) t) x :=
    schwarz_swap_2 (g := g2) (hg2.of_le (by norm_num)) x t
  refine ⟨hswap1, ?_⟩
  have heq : (fun τ ↦ deriv (fun y ↦ g2 y τ) x) =
      fun τ ↦ deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) τ := by
    ext τ
    exact (schwarz_swap_2 (g := g1) (hg1.of_le (by norm_num)) x τ).symm
  change deriv (fun τ ↦ deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) τ) t =
      deriv (fun y ↦ deriv (fun τ ↦ g2 y τ) t) x
  rw [← heq]
  exact hswap2

/-- Every smooth solution of the Vlasov–Poisson system $P^\lambda$ solves $RP^\lambda$. -/
theorem IsVP1D.to_isReformulatedVP1D {lam : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ → ℝ} {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hvp : IsVP1D lam f vMin vMax phi T) :
    IsReformulatedVP1D lam f vMin vMax phi T := by
  have hphi2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2) := hphi.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    hf.of_le (by norm_num)
  refine ⟨hvp.1, fun x t ht ↦ ?_⟩
  have hrho_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ vpDensity f vMin vMax y t) := by
    simpa only [vpDensity_def, one_mul, pow_zero] using
      contDiff_vpMoment_x (m := 1) (hf.of_le (by norm_num)) 0 t
  have hphi_dx_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun z ↦ phi z t) y) :=
    contDiff_deriv_one (m := 1) (contDiff_slice2_x hphi2 t)
  have hphi_ttx_cd : ContDiff ℝ (1 : ℕ)
      (fun y ↦ deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t) := by
    have h1 := contDiff_uncurry2_dx (phi := phi) (m := 3) hphi
    have h2 := contDiff_uncurry2_dt (phi := fun y s ↦ deriv (fun z ↦ phi z s) y) (m := 2) h1
    have h3 := contDiff_uncurry2_dt
      (phi := fun y τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) (m := 1) h2
    exact h3.comp (contDiff_id.prodMk contDiff_const)
  have hS_cd : ContDiff ℝ (2 : ℕ) (fun y ↦ vpMomentumTensor f vMin vMax y t) := by
    simpa only [vpMomentumTensor_def] using contDiff_vpMoment_x (m := 2) hf 2 t
  have hd1 : DifferentiableAt ℝ
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x :=
    ((contDiff_const.mul hphi_ttx_cd).add (hrho_cd.mul hphi_dx_cd)).differentiable one_ne_zero x
  have hd2 : DifferentiableAt ℝ (deriv (fun y ↦ vpMomentumTensor f vMin vMax y t)) x :=
    (contDiff_deriv_one (m := 1) hS_cd).differentiable one_ne_zero x
  refine ⟨hd1, hd2, ?_⟩
  have helm := eliminated_momentum_eq_of_isVlasov1D hv hT hf hbc hvp.1 x t ht
  have hud : UniqueDiffWithinAt ℝ (Icc 0 T) t := (uniqueDiffOn_Icc hT) t ht
  have hpois_eq : ∀ s ∈ Icc 0 T,
      lam ^ 2 * deriv (deriv (fun y ↦ phi y s)) x = vpDensity f vMin vMax x s - 1 :=
    fun s hs ↦ (hvp.2 x s hs).2.2
  have hrho_t_cd : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
    simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
  have hphi_xx_t_cd : ContDiff ℝ (2 : ℕ) (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) := by
    have h1 := contDiff_uncurry2_dx (phi := phi) (m := 3) hphi
    have h2 := contDiff_uncurry2_dx (phi := fun y s ↦ deriv (fun z ↦ phi z s) y) (m := 2) h1
    exact h2.comp (contDiff_const.prodMk contDiff_id)
  have hphi_xx_t_cd1 : ContDiff ℝ (1 : ℕ) (deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x)) :=
    contDiff_deriv_one (m := 1) hphi_xx_t_cd
  have hrho_t_cd1 : ContDiff ℝ (1 : ℕ) (deriv (fun τ ↦ vpDensity f vMin vMax x τ)) :=
    contDiff_deriv_one (m := 1) hrho_t_cd
  have h_eq_d1 : ∀ s ∈ Icc 0 T,
      lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) s =
        deriv (fun τ ↦ vpDensity f vMin vMax x τ) s := by
    intro s hs
    have hc : (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) =ᶠ[nhdsWithin s (Icc 0 T)]
        (fun τ ↦ vpDensity f vMin vMax x τ - 1) :=
      eventually_nhdsWithin_of_forall hpois_eq
    have hud_s := (uniqueDiffOn_Icc hT) s hs
    have hd_lhs : DifferentiableAt ℝ (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) s :=
      (contDiff_const.mul hphi_xx_t_cd).differentiable (by norm_num) s
    have hd_rhs : DifferentiableAt ℝ (fun τ ↦ vpDensity f vMin vMax x τ - 1) s :=
      (hrho_t_cd.sub contDiff_const).differentiable (by norm_num) s
    have hdw := Filter.EventuallyEq.derivWithin_eq_of_mem hc hs
    rw [hd_lhs.hasDerivAt.hasDerivWithinAt.derivWithin hud_s,
      hd_rhs.hasDerivAt.hasDerivWithinAt.derivWithin hud_s] at hdw
    have hdl : deriv (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) s =
        lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) s :=
      ((hphi_xx_t_cd.differentiable (by norm_num) s).hasDerivAt.const_mul (lam ^ 2)).deriv
    have hdr : deriv (fun τ ↦ vpDensity f vMin vMax x τ - 1) s =
        deriv (fun τ ↦ vpDensity f vMin vMax x τ) s :=
      ((hrho_t_cd.differentiable (by norm_num) s).hasDerivAt.sub_const 1).deriv
    rw [hdl, hdr] at hdw
    exact hdw
  have h_eq_d2 :
      lam ^ 2 * deriv (deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x)) t =
        deriv (deriv (fun s ↦ vpDensity f vMin vMax x s)) t := by
    have hc2 : (fun s ↦ lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) s)
        =ᶠ[nhdsWithin t (Icc 0 T)] (fun s ↦ deriv (fun τ ↦ vpDensity f vMin vMax x τ) s) :=
      eventually_nhdsWithin_of_forall h_eq_d1
    have hdw := Filter.EventuallyEq.derivWithin_eq_of_mem hc2 ht
    have hd_lhs : DifferentiableAt ℝ
        (fun s ↦ lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) s) t :=
      (contDiff_const.mul hphi_xx_t_cd1).differentiable one_ne_zero t
    have hd_rhs : DifferentiableAt ℝ (deriv (fun τ ↦ vpDensity f vMin vMax x τ)) t :=
      hrho_t_cd1.differentiable one_ne_zero t
    rw [hd_lhs.hasDerivAt.hasDerivWithinAt.derivWithin hud,
      hd_rhs.hasDerivAt.hasDerivWithinAt.derivWithin hud] at hdw
    have hdl : deriv (fun s ↦ lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) s) t =
        lam ^ 2 * deriv (deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x)) t :=
      ((hphi_xx_t_cd1.differentiable one_ne_zero t).hasDerivAt.const_mul (lam ^ 2)).deriv
    rw [hdl] at hdw
    exact hdw
  have hmix := (mixed_partials_phi hphi x t).2
  have hadd : deriv
      (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t +
        vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x =
      lam ^ 2 * deriv (fun y ↦ deriv (fun τ ↦ deriv (fun s ↦ deriv (fun z ↦ phi z s) y) τ) t) x +
        deriv (fun y ↦ vpDensity f vMin vMax y t * deriv (fun z ↦ phi z t) y) x :=
    (((hphi_ttx_cd.differentiable one_ne_zero x).hasDerivAt.const_mul (lam ^ 2)).add
      ((hrho_cd.mul hphi_dx_cd).differentiable one_ne_zero x).hasDerivAt).deriv
  rw [hadd, ← hmix, h_eq_d2]
  linarith

/-- General reformulation equivalence ($RP^\lambda \iff P^\lambda$): given a smooth solution of
the reformulated Vlasov–Poisson system $RP^\lambda$ on $[0, T]$ ($T > 0$) with vanishing
velocity-boundary flux, it solves $P^\lambda$ if and only if at initial time $t = 0$ both
$\lambda^2 \partial_{xx} \phi(x, 0) = \rho(x, 0) - 1$ and
$\lambda^2 \partial_t \partial_{xx} \phi(x, 0) = -\partial_x(\rho u)(x, 0)$ hold for all
$x \in \mathbb{R}$. -/
theorem isVP1D_iff_wellPrepared_of_isReformulatedVP1D {lam : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {phi : ℝ → ℝ → ℝ} {vMin vMax T : ℝ} (hv : vMin ≤ vMax) (hT : 0 < T)
    (hf : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hphi : ContDiff ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2))
    (hbc : ∀ x, ∀ t ∈ Icc 0 T, f x vMin t = 0 ∧ f x vMax t = 0)
    (hrpl : IsReformulatedVP1D lam f vMin vMax phi T) :
    IsVP1D lam f vMin vMax phi T ↔
      (∀ x, lam ^ 2 * deriv (deriv (fun y ↦ phi y 0)) x = vpDensity f vMin vMax x 0 - 1) ∧
        (∀ x, lam ^ 2 * deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) 0 =
          - deriv (fun y ↦ vpMomentum f vMin vMax y 0) x) := by
  have hphi2 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ phi p.1 p.2) := hphi.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    hf.of_le (by norm_num)
  constructor
  · intro hvp
    refine ⟨fun x ↦ (hvp.2 x 0 ⟨le_rfl, hT.le⟩).2.2, fun x ↦ ?_⟩
    have hcont := continuity_eq_of_isVlasov1D hv hf1 hbc hvp.1 x 0 ⟨le_rfl, hT.le⟩
    have hpois : ∀ s ∈ Icc 0 T,
        lam ^ 2 * deriv (deriv (fun y ↦ phi y s)) x = vpDensity f vMin vMax x s - 1 :=
      fun s hs ↦ (hvp.2 x s hs).2.2
    have hrho_tc : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
      simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
    have hphi_xx_tc : ContDiff ℝ (2 : ℕ) (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) := by
      have h1 := contDiff_uncurry2_dx (phi := phi) (m := 3) hphi
      have h2 := contDiff_uncurry2_dx (phi := fun y s ↦ deriv (fun z ↦ phi z s) y) (m := 2) h1
      exact h2.comp (contDiff_const.prodMk contDiff_id)
    have hc : (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) =ᶠ[nhdsWithin 0 (Icc 0 T)]
        (fun τ ↦ vpDensity f vMin vMax x τ - 1) :=
      eventually_nhdsWithin_of_forall hpois
    have hud := (uniqueDiffOn_Icc hT) 0 ⟨le_rfl, hT.le⟩
    have hd_lhs : DifferentiableAt ℝ (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) 0 :=
      (contDiff_const.mul hphi_xx_tc).differentiable (by norm_num) 0
    have hd_rhs : DifferentiableAt ℝ (fun τ ↦ vpDensity f vMin vMax x τ - 1) 0 :=
      (hrho_tc.sub contDiff_const).differentiable (by norm_num) 0
    have hdw := Filter.EventuallyEq.derivWithin_eq_of_mem hc ⟨le_rfl, hT.le⟩
    rw [hd_lhs.hasDerivAt.hasDerivWithinAt.derivWithin hud,
      hd_rhs.hasDerivAt.hasDerivWithinAt.derivWithin hud] at hdw
    have hdl : deriv (fun τ ↦ lam ^ 2 * deriv (deriv (fun y ↦ phi y τ)) x) 0 =
        lam ^ 2 * deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x) 0 :=
      ((hphi_xx_tc.differentiable (by norm_num) 0).hasDerivAt.const_mul (lam ^ 2)).deriv
    have hdr : deriv (fun τ ↦ vpDensity f vMin vMax x τ - 1) 0 =
        deriv (fun τ ↦ vpDensity f vMin vMax x τ) 0 :=
      ((hrho_tc.differentiable (by norm_num) 0).hasDerivAt.sub_const 1).deriv
    rw [hdl, hdr] at hdw
    linarith
  · rintro ⟨hinit0, hinit1⟩
    refine ⟨hrpl.1, fun x t ht ↦ ?_⟩
    have hd_phi : DifferentiableAt ℝ (fun y ↦ phi y t) x :=
      (contDiff_slice2_x hphi2 t).differentiable (by norm_num) x
    have hd_dphi : DifferentiableAt ℝ (deriv (fun y ↦ phi y t)) x :=
      (contDiff_deriv_one (m := 1) (contDiff_slice2_x hphi2 t)).differentiable one_ne_zero x
    refine ⟨hd_phi, hd_dphi, ?_⟩
    have hrho_tc : ContDiff ℝ (2 : ℕ) (fun s ↦ vpDensity f vMin vMax x s) := by
      simpa only [vpDensity_def, one_mul, pow_zero] using contDiff_vpMoment_t (m := 2) hf 0 x
    have hphi_xx_tc : ContDiff ℝ (2 : ℕ) (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) := by
      have h1 := contDiff_uncurry2_dx (phi := phi) (m := 3) hphi
      have h2 := contDiff_uncurry2_dx (phi := fun y s ↦ deriv (fun z ↦ phi z s) y) (m := 2) h1
      exact h2.comp (contDiff_const.prodMk contDiff_id)
    have hrho_tc1 : ContDiff ℝ (1 : ℕ) (deriv (fun s ↦ vpDensity f vMin vMax x s)) :=
      contDiff_deriv_one (m := 1) hrho_tc
    have hphi_xx_tc1 : ContDiff ℝ (1 : ℕ) (deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x)) :=
      contDiff_deriv_one (m := 1) hphi_xx_tc
    let err : ℝ → ℝ := fun s ↦ vpDensity f vMin vMax x s - 1 -
      lam ^ 2 * deriv (deriv (fun y ↦ phi y s)) x
    have herr_cd : ContDiff ℝ (2 : ℕ) err :=
      (hrho_tc.sub contDiff_const).sub (contDiff_const.mul hphi_xx_tc)
    have herr_cd1 : ContDiff ℝ (1 : ℕ) (deriv err) := contDiff_deriv_one (m := 1) herr_cd
    have herr0 : err 0 = 0 := by
      change vpDensity f vMin vMax x 0 - 1 - lam ^ 2 * deriv (deriv (fun y ↦ phi y 0)) x = 0
      linarith [hinit0 x]
    have herr_deriv_eq : ∀ τ : ℝ, deriv err τ = deriv (fun s ↦ vpDensity f vMin vMax x s) τ -
        lam ^ 2 * deriv (fun s ↦ deriv (deriv (fun y ↦ phi y s)) x) τ := fun τ ↦
      (((hrho_tc.differentiable (by norm_num) τ).hasDerivAt.sub_const 1).sub
        ((hphi_xx_tc.differentiable (by norm_num) τ).hasDerivAt.const_mul (lam ^ 2))).deriv
    have herr'0 : deriv err 0 = 0 := by
      have hcont := continuity_eq_of_isVlasov1D hv hf1 hbc hrpl.1 x 0 ⟨le_rfl, hT.le⟩
      rw [herr_deriv_eq 0]
      linarith [hinit1 x]
    have herr''_zero : ∀ s ∈ Icc 0 T, deriv (deriv err) s = 0 := by
      intro s hs
      have helm := eliminated_momentum_eq_of_isVlasov1D hv hT hf hbc hrpl.1 x s hs
      have hrpe := (hrpl.2 x s hs).2.2
      have hmix := (mixed_partials_phi hphi x s).2
      have hrho_s_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ vpDensity f vMin vMax y s) := by
        simpa only [vpDensity_def, one_mul, pow_zero] using
          contDiff_vpMoment_x (m := 1) (hf.of_le (by norm_num)) 0 s
      have hphi_dx_s_cd : ContDiff ℝ (1 : ℕ) (fun y ↦ deriv (fun z ↦ phi z s) y) :=
        contDiff_deriv_one (m := 1) (contDiff_slice2_x hphi2 s)
      have hphi_ttx_s_cd : ContDiff ℝ (1 : ℕ)
          (fun y ↦ deriv (fun τ ↦ deriv (fun s' ↦ deriv (fun z ↦ phi z s') y) τ) s) := by
        have h1 := contDiff_uncurry2_dx (phi := phi) (m := 3) hphi
        have h2 := contDiff_uncurry2_dt (phi := fun y s ↦ deriv (fun z ↦ phi z s) y) (m := 2) h1
        have h3 := contDiff_uncurry2_dt
          (phi := fun y τ ↦ deriv (fun s' ↦ deriv (fun z ↦ phi z s') y) τ) (m := 1) h2
        exact h3.comp (contDiff_id.prodMk contDiff_const)
      have hadd : deriv
          (fun y ↦ lam ^ 2 * deriv (fun τ ↦ deriv (fun s' ↦ deriv (fun z ↦ phi z s') y) τ) s +
            vpDensity f vMin vMax y s * deriv (fun z ↦ phi z s) y) x =
          lam ^ 2 * deriv
            (fun y ↦ deriv (fun τ ↦ deriv (fun s' ↦ deriv (fun z ↦ phi z s') y) τ) s) x +
            deriv (fun y ↦ vpDensity f vMin vMax y s * deriv (fun z ↦ phi z s) y) x :=
        (((hphi_ttx_s_cd.differentiable one_ne_zero x).hasDerivAt.const_mul (lam ^ 2)).add
          ((hrho_s_cd.mul hphi_dx_s_cd).differentiable one_ne_zero x).hasDerivAt).deriv
      have hd1_eq : deriv err = fun τ ↦ deriv (fun σ ↦ vpDensity f vMin vMax x σ) τ -
          lam ^ 2 * deriv (fun σ ↦ deriv (deriv (fun y ↦ phi y σ)) x) τ :=
        funext herr_deriv_eq
      have hd2_sub : deriv (fun τ ↦ deriv (fun σ ↦ vpDensity f vMin vMax x σ) τ -
          lam ^ 2 * deriv (fun σ ↦ deriv (deriv (fun y ↦ phi y σ)) x) τ) s =
          deriv (deriv (fun σ ↦ vpDensity f vMin vMax x σ)) s -
            lam ^ 2 * deriv (deriv (fun τ ↦ deriv (deriv (fun y ↦ phi y τ)) x)) s :=
        ((hrho_tc1.differentiable one_ne_zero s).hasDerivAt.sub
          ((hphi_xx_tc1.differentiable one_ne_zero s).hasDerivAt.const_mul
            (lam ^ 2))).deriv
      rw [hd1_eq, hd2_sub, hmix]
      rw [hadd] at hrpe
      linarith
    have herr'_zero : ∀ s ∈ Icc 0 T, deriv err s = 0 := by
      intro s hs
      have hd_diff : ∀ τ ∈ Ico 0 s, HasDerivWithinAt (deriv err) 0 (Ici τ) τ := by
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le.trans hs.2⟩
        have hd2 := (herr_cd1.differentiable one_ne_zero τ).hasDerivAt
        rw [herr''_zero τ hτT] at hd2
        exact hd2.hasDerivWithinAt
      have hc : ContinuousOn (deriv err) (Icc 0 s) := herr_cd1.continuous.continuousOn
      have hconst := constant_of_has_deriv_right_zero hc hd_diff s ⟨hs.1, le_rfl⟩
      exact hconst.trans herr'0
    have herr_t : err t = 0 := by
      have hd_diff : ∀ s ∈ Ico 0 t, HasDerivWithinAt err 0 (Ici s) s := by
        intro s hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
        have hd1 := (herr_cd.differentiable (by norm_num) s).hasDerivAt
        rw [herr'_zero s hsT] at hd1
        exact hd1.hasDerivWithinAt
      have hconst := constant_of_has_deriv_right_zero herr_cd.continuous.continuousOn hd_diff t
        ⟨ht.1, le_rfl⟩
      exact hconst.trans herr0
    change vpDensity f vMin vMax x t - 1 - lam ^ 2 * deriv (deriv (fun y ↦ phi y t)) x = 0 at herr_t
    linarith

end SmoothMoments

/-! ### Smooth equilibrium and ill-prepared witnesses -/

/-- Explicit smooth compactly-supported equilibrium profile on `v ∈ [-1, 1]`:
$f_0(x, v, t) = \frac{35}{32} (1 - v^2)^3$, satisfying $\rho = 1$, $\rho u = 0$, and
$f_0(x, \pm 1, t) = 0$. -/
def smoothQuasiNeutralProfile (_ : ℝ) (v _ : ℝ) : ℝ :=
  (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3

theorem smoothQuasiNeutralProfile_def :
    smoothQuasiNeutralProfile = fun _ v _ ↦ (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 := rfl

@[simp, grind =]
theorem smoothQuasiNeutralProfile_apply (x v t : ℝ) :
    smoothQuasiNeutralProfile x v t = (35 / 32 : ℝ) * (1 - v ^ 2) ^ 3 := rfl

private lemma vpDensity_smoothQuasiNeutralProfile (x t : ℝ) :
    vpDensity smoothQuasiNeutralProfile (-1) 1 x t = 1 := by
  rw [vpDensity_apply]
  have hpoly : ∀ v : ℝ, smoothQuasiNeutralProfile x v t =
      (35 / 32 : ℝ) * (1 - 3 * v ^ 2 + 3 * v ^ 4 - v ^ 6) := fun v ↦ by
    simp only [smoothQuasiNeutralProfile_apply]; ring
  have hprim : ∀ v ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ (35 / 32 : ℝ) * (w - w ^ 3 + (3 / 5 : ℝ) * w ^ 5 -
        (1 / 7 : ℝ) * w ^ 7)) (smoothQuasiNeutralProfile x v t) v := fun v _ ↦ by
    rw [hpoly]
    have hd : HasDerivAt (fun w : ℝ ↦ (35 / 32 : ℝ) * (w - w ^ 3 + (3 / 5 : ℝ) * w ^ 5 -
        (1 / 7 : ℝ) * w ^ 7))
        ((35 / 32 : ℝ) * (1 - 3 * v ^ 2 + (3 / 5 : ℝ) * (5 * v ^ 4) -
          (1 / 7 : ℝ) * (7 * v ^ 6))) v := by
      have hp := (((hasDerivAt_id v).sub (hasDerivAt_pow 3 v)).add
        ((hasDerivAt_pow 5 v).const_mul (3 / 5 : ℝ))).sub
        ((hasDerivAt_pow 7 v).const_mul (1 / 7 : ℝ))
      simpa using hp.const_mul (35 / 32 : ℝ)
    convert hd using 1
    ring
  have hcont : Continuous (fun v ↦ smoothQuasiNeutralProfile x v t) := by
    simp only [smoothQuasiNeutralProfile_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable _ _)]
  norm_num

private lemma vpMomentum_smoothQuasiNeutralProfile (x t : ℝ) :
    vpMomentum smoothQuasiNeutralProfile (-1) 1 x t = 0 := by
  rw [vpMomentum_apply]
  have hsym := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun v ↦ v * smoothQuasiNeutralProfile x v t)
  simp only [neg_neg, smoothQuasiNeutralProfile_apply, neg_sq, neg_mul] at hsym ⊢
  have heq : (∫ v in (-1 : ℝ)..1, -(v * ((35 / 32 : ℝ) * (1 - v ^ 2) ^ 3))) =
      -(∫ v in (-1 : ℝ)..1, v * ((35 / 32 : ℝ) * (1 - v ^ 2) ^ 3)) :=
    intervalIntegral.integral_neg
  linarith

/-- Positive non-vacuity witness: `(smoothQuasiNeutralProfile, 0)` on `[-1, 1] × [0, 1]`
simultaneously solves $P^\lambda$, $P^0$, $RP^0$, and $RP^\lambda$ for every $\lambda$. -/
theorem isVP1D_smoothQuasiNeutralProfile (lam : ℝ) :
    IsVP1D lam smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 ∧
      IsQuasiNeutralVP1D smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 ∧
      IsReformulatedQuasiNeutralVP1D smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 ∧
      IsReformulatedVP1D lam smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 := by
  have hvl : IsVlasov1D smoothQuasiNeutralProfile (fun _ _ ↦ 0) (-1) 1 1 := by
    intro x v _ t _
    refine ⟨differentiableAt_const _, ?_, differentiableAt_const _, differentiableAt_const _, ?_⟩
    · exact ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).pow 3
        |>.const_mul _
    · simp [smoothQuasiNeutralProfile_apply]
  have hpois : IsPoisson1D lam smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 := by
    intro x t _
    refine ⟨differentiableAt_const _, by simp, ?_⟩
    rw [vpDensity_smoothQuasiNeutralProfile]
    simp
  have hqn : IsQuasiNeutralVP1D smoothQuasiNeutralProfile (-1) 1 (fun _ _ ↦ 0) 1 :=
    ⟨hvl, fun x t _ ↦ vpDensity_smoothQuasiNeutralProfile x t⟩
  have hf_cd : ContDiff ℝ (2 : ℕ)
      (fun p : ℝ × ℝ × ℝ ↦ smoothQuasiNeutralProfile p.1 p.2.1 p.2.2) := by
    simp only [smoothQuasiNeutralProfile_apply]
    exact contDiff_const.mul ((contDiff_const.sub (contDiff_snd.fst.pow 2)).pow 3)
  have hbc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      smoothQuasiNeutralProfile x (-1) t = 0 ∧ smoothQuasiNeutralProfile x 1 t = 0 := by
    intro x t _
    norm_num [smoothQuasiNeutralProfile_apply]
  refine ⟨⟨hvl, hpois⟩, hqn, ?_, ?_⟩
  · exact hqn.to_isReformulatedQuasiNeutralVP1D (by norm_num) zero_lt_one hf_cd contDiff_const hbc
  · exact IsVP1D.to_isReformulatedVP1D (by norm_num) zero_lt_one hf_cd contDiff_const hbc
      ⟨hvl, hpois⟩

/-- Negative separation witness for the reformulation equivalences: doubling the equilibrium
density (`2 * smoothQuasiNeutralProfile`, `φ = 0`) solves $RP^0$ and $RP^\lambda$ on `[0, 1]` yet
fails $P^0$ and $P^\lambda$ because initial preparation fails (`ρ(x, 0) = 2 ≠ 1`). -/
theorem isReformulatedVP1D_illPrepared_not_isVP1D (lam : ℝ) :
    IsReformulatedQuasiNeutralVP1D (fun x v t ↦ 2 * smoothQuasiNeutralProfile x v t)
        (-1) 1 (fun _ _ ↦ 0) 1 ∧
      IsReformulatedVP1D lam (fun x v t ↦ 2 * smoothQuasiNeutralProfile x v t)
        (-1) 1 (fun _ _ ↦ 0) 1 ∧
      ¬ IsQuasiNeutralVP1D (fun x v t ↦ 2 * smoothQuasiNeutralProfile x v t)
        (-1) 1 (fun _ _ ↦ 0) 1 ∧
      ¬ IsVP1D lam (fun x v t ↦ 2 * smoothQuasiNeutralProfile x v t)
        (-1) 1 (fun _ _ ↦ 0) 1 := by
  let f2 : ℝ → ℝ → ℝ → ℝ := fun x v t ↦ 2 * smoothQuasiNeutralProfile x v t
  have hf2_vl : IsVlasov1D f2 (fun _ _ ↦ 0) (-1) 1 1 := by
    intro x v _ t _
    refine ⟨differentiableAt_const (f2 x v t), ?_, differentiableAt_const (f2 x v t),
      differentiableAt_const (0 : ℝ), ?_⟩
    · exact (((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).pow 3
        |>.const_mul _).const_mul 2
    · simp [f2, smoothQuasiNeutralProfile_apply]
  have hS_const : ∀ t, ∃ c : ℝ, ∀ y, vpMomentumTensor f2 (-1) 1 y t = c := fun t ↦
    ⟨∫ v in (-1 : ℝ)..1, v ^ 2 * (2 * ((35 / 32 : ℝ) * (1 - v ^ 2) ^ 3)), fun _ ↦ rfl⟩
  have hrp0 : IsReformulatedQuasiNeutralVP1D f2 (-1) 1 (fun _ _ ↦ 0) 1 := by
    refine ⟨hf2_vl, fun x t _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hS_const t
    simp only [hc, deriv_const', deriv_const, mul_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, trivial⟩
  have hrpl : IsReformulatedVP1D lam f2 (-1) 1 (fun _ _ ↦ 0) 1 := by
    refine ⟨hf2_vl, fun x t _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hS_const t
    simp only [hc, deriv_const', deriv_const, mul_zero, add_zero]
    exact ⟨differentiableAt_const 0, differentiableAt_const 0, trivial⟩
  have hrho2 : vpDensity f2 (-1) 1 0 0 = 2 := by
    rw [vpDensity_apply]
    simp only [f2]
    rw [intervalIntegral.integral_const_mul, ← vpDensity_apply,
      vpDensity_smoothQuasiNeutralProfile, mul_one]
  refine ⟨hrp0, hrpl, ?_, ?_⟩
  · intro hqn
    have h1 := hqn.2 0 0 ⟨le_rfl, zero_le_one⟩
    linarith [h1, hrho2]
  · intro hvp
    have h1 := (hvp.2 0 0 ⟨le_rfl, zero_le_one⟩).2.2
    simp only [deriv_const', deriv_const, mul_zero] at h1
    linarith [h1, hrho2]

end Papers.arxiv_2510_15854

end
