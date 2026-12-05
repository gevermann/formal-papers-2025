module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexDeriv
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Landen
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Periodic Traveling Waves of the Focusing Modified Korteweg-de Vries Equation

This file formalizes the focusing modified Korteweg-de Vries (mKdV) partial differential equation
$$u_t + 6 u^2 u_x + u_{xxx} = 0,$$
its scaling and translational symmetries, the traveling-wave reduction $u(x, t) = U(x - c t)$ to a
hierarchy of third-, second-, and first-order ordinary differential equations (each guarded with
explicit regularity hypotheses to exclude totalized-derivative artifacts), the explicit dnoidal and
cnoidal periodic traveling-wave solutions in terms of Jacobi elliptic functions, and the Vieta root
relations for the quartic phase-plane potential $Q(U) = U^4 - c U^2 - 2 b U$.

## Main declarations

* `Papers.arxiv_2501_15621.mKdVResidual`: left-hand side $u_t + 6 u^2 u_x + u_{xxx}$ of the
  focusing mKdV equation.
* `Papers.arxiv_2501_15621.IsMKdVSolution`: classical solution predicate (with $C^1_t$ and
  $C^3_x$ regularity) stating that $u(x, t)$ solves the focusing mKdV equation on $\mathbb{R}^2$.
* `Papers.arxiv_2501_15621.scaleWave`, `Papers.arxiv_2501_15621.translateWave`: scaling
  $u(x, t) \mapsto \alpha u(\alpha x, \alpha^3 t)$ and spatiotemporal translation
  $u(x, t) \mapsto u(x + x_0, t + t_0)$, with invariance theorems `IsMKdVSolution.scaleWave` and
  `IsMKdVSolution.translateWave`.
* `Papers.arxiv_2501_15621.travelingWave`: traveling-wave ansatz $u(x, t) = U(x - c t)$.
* `Papers.arxiv_2501_15621.IsTravelingProfile3`, `Papers.arxiv_2501_15621.IsTravelingProfile2`,
  `Papers.arxiv_2501_15621.IsFirstOrderInvariant`: $C^3$ third-order ODE
  $U''' + 6 U^2 U' - c U' = 0$, $C^2$ second-order integrated ODE $U'' + 2 U^3 - c U = b$, and
  differentiable first-order invariant $(U')^2 + Q(U) = d$, together with the density bridge
  `IsFirstOrderInvariant.isTravelingProfile2_of_dense_deriv_ne_zero`.
* `Papers.arxiv_2501_15621.quarticQ`, `Papers.arxiv_2501_15621.phaseHamiltonian`: quartic
  potential $Q(u) = u^4 - c u^2 - 2 b u$ and Hamiltonian $\mathcal{H}(u, u') = (u')^2 + Q(u)$.
* `Papers.arxiv_2501_15621.dnoidalWave`, `Papers.arxiv_2501_15621.cnoidalWave`: exact dnoidal
  and cnoidal waves with smoothness, ODE verification, and periods $2 K(k)$ and $4 K(k)$.
* `Papers.arxiv_2501_15621.SatisfiesVietaRelations`,
  `Papers.arxiv_2501_15621.SatisfiesComplexVietaRelations`: Vieta root relations for four roots
  of $Q(u) - d = 0$.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - `\label{ini_1}` (L137–172): `mKdVResidual`, `IsMKdVSolution`, `scaleWave`, `translateWave`,
    `IsMKdVSolution.scaleWave`, `IsMKdVSolution.translateWave`.
  - `\label{ini_3}` (L144–148): `travelingWave`, `IsTravelingProfile3`,
    `IsTravelingProfile3.isMKdVSolution`.
  - `\label{ini_4}` (L149–152): `IsTravelingProfile2`, `IsTravelingProfile2.isTravelingProfile3`,
    `IsTravelingProfile2.isMKdVSolution`.
  - `\label{dn-wave}` (L154–157): `dnoidalWave`, `isFirstOrderInvariant_dnoidalWave`,
    `isTravelingProfile2_dnoidalWave`, `isTravelingProfile3_dnoidalWave`,
    `isMKdVSolution_dnoidalWave`, `periodic_dnoidalWave`.
  - `\label{cn-wave}` (L159–162): `cnoidalWave`, `isFirstOrderInvariant_cnoidalWave`,
    `isTravelingProfile2_cnoidalWave`, `isTravelingProfile3_cnoidalWave`,
    `isMKdVSolution_cnoidalWave`, `periodic_cnoidalWave`.
  - `\label{ini_5}` (L247–252): `quarticQ`, `phaseHamiltonian`, `IsFirstOrderInvariant`,
    `IsFirstOrderInvariant.isTravelingProfile2_of_dense_deriv_ne_zero`.
  - `\label{relation_u1}` (L253–264): `SatisfiesVietaRelations`, `SatisfiesComplexVietaRelations`,
    `quarticQ_sub_eq_prod_of_satisfiesVietaRelations`,
    `quarticQ_sub_eq_prod_of_satisfiesComplexVietaRelations`.

## Formalization Notes

None in the equations formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open TauCeti.Real

/-! ### Focusing mKdV equation and symmetries -/

/-- The differential residual $u_t + 6 u^2 u_x + u_{xxx}$ of the focusing modified Korteweg-de
Vries (mKdV) equation evaluated at $(x, t) \in \mathbb{R}^2$. -/
def mKdVResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ u x t') t + 6 * u x t ^ 2 * deriv (fun x' ↦ u x' t) x +
    iteratedDeriv 3 (fun x' ↦ u x' t) x

theorem mKdVResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mKdVResidual u x t =
      deriv (fun t' ↦ u x t') t + 6 * u x t ^ 2 * deriv (fun x' ↦ u x' t) x +
        iteratedDeriv 3 (fun x' ↦ u x' t) x := by
  rfl

@[simp, grind =]
theorem mKdVResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mKdVResidual u x t =
      deriv (fun t' ↦ u x t') t + 6 * u x t ^ 2 * deriv (fun x' ↦ u x' t) x +
        iteratedDeriv 3 (fun x' ↦ u x' t) x := by
  rfl

/-- A function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution of the
focusing mKdV equation $u_t + 6 u^2 u_x + u_{xxx} = 0$ if it is differentiable in $t$,
$C^3$ in $x$, and its residual vanishes everywhere on $\mathbb{R}^2$. -/
def IsMKdVSolution (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, Differentiable ℝ (fun t' ↦ u x t')) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun x' ↦ u x' t)) ∧
    ∀ x t : ℝ, mKdVResidual u x t = 0

theorem isMKdVSolution_def (u : ℝ → ℝ → ℝ) :
    IsMKdVSolution u ↔
      (∀ x : ℝ, Differentiable ℝ (fun t' ↦ u x t')) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun x' ↦ u x' t)) ∧
        ∀ x t : ℝ, mKdVResidual u x t = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isMKdVSolution_iff (u : ℝ → ℝ → ℝ) :
    IsMKdVSolution u ↔
      (∀ x : ℝ, Differentiable ℝ (fun t' ↦ u x t')) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun x' ↦ u x' t)) ∧
        ∀ x t : ℝ, mKdVResidual u x t = 0 :=
  Iff.rfl

/-- The mKdV scaling transformation $(x, t) \mapsto \alpha u(\alpha x, \alpha^3 t)$. -/
def scaleWave (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  α * u (α * x) (α ^ 3 * t)

theorem scaleWave_def (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    scaleWave α u x t = α * u (α * x) (α ^ 3 * t) := by
  rfl

@[simp, grind =]
theorem scaleWave_apply (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    scaleWave α u x t = α * u (α * x) (α ^ 3 * t) := by
  rfl

/-- The spatiotemporal translation $(x, t) \mapsto u(x + x_0, t + t_0)$. -/
def translateWave (x₀ t₀ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u (x + x₀) (t + t₀)

theorem translateWave_def (x₀ t₀ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    translateWave x₀ t₀ u x t = u (x + x₀) (t + t₀) := by
  rfl

@[simp, grind =]
theorem translateWave_apply (x₀ t₀ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    translateWave x₀ t₀ u x t = u (x + x₀) (t + t₀) := by
  rfl

private lemma iteratedDeriv_comp_mul_left (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun x' ↦ f (α * x')) x = α ^ n * iteratedDeriv n f (α * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field,
      deriv_comp_mul_left (f := iteratedDeriv n f), smul_eq_mul, iteratedDeriv_succ]
    ring

/-- Under the mKdV scaling transformation `scaleWave α u`, the mKdV residual scales by $\alpha^4$
at $(\alpha x, \alpha^3 t)$. -/
theorem mKdVResidual_scaleWave (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mKdVResidual (scaleWave α u) x t = α ^ 4 * mKdVResidual u (α * x) (α ^ 3 * t) := by
  simp only [mKdVResidual_apply, scaleWave_apply]
  have ht :
      deriv (fun t' ↦ α * u (α * x) (α ^ 3 * t')) t =
        α * (α ^ 3 * deriv (fun s ↦ u (α * x) s) (α ^ 3 * t)) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp
  have hx :
      deriv (fun x' ↦ α * u (α * x') (α ^ 3 * t)) x =
        α * (α * deriv (fun y ↦ u y (α ^ 3 * t)) (α * x)) := by
    rw [deriv_const_mul_field, deriv_comp_mul_left (f := fun y ↦ u y (α ^ 3 * t))]
    simp
  have hxxx :
      iteratedDeriv 3 (fun x' ↦ α * u (α * x') (α ^ 3 * t)) x =
        α * (α ^ 3 * iteratedDeriv 3 (fun y ↦ u y (α ^ 3 * t)) (α * x)) := by
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_mul_left 3 α (fun y ↦ u y (α ^ 3 * t)) x]
  rw [ht, hx, hxxx]
  ring

/-- The focusing mKdV equation is invariant under the scaling symmetry
$u(x, t) \mapsto \alpha u(\alpha x, \alpha^3 t)$. -/
theorem IsMKdVSolution.scaleWave {u : ℝ → ℝ → ℝ} (hu : IsMKdVSolution u) (α : ℝ) :
    IsMKdVSolution (Papers.arxiv_2501_15621.scaleWave α u) := by
  rcases hu with ⟨ht, hx, hres⟩
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · have hlin : Differentiable ℝ (fun t' : ℝ ↦ α ^ 3 * t') :=
      differentiable_id.const_mul (α ^ 3)
    exact ((ht (α * x)).comp hlin).const_mul α
  · have hlin : ContDiff ℝ 3 (fun x' : ℝ ↦ α * x') := contDiff_const.mul contDiff_id
    exact contDiff_const.mul ((hx (α ^ 3 * t)).comp hlin)
  · rw [mKdVResidual_scaleWave, hres (α * x) (α ^ 3 * t), mul_zero]

/-- Under the spatiotemporal translation `translateWave x₀ t₀ u`, the mKdV residual is translated
by $(x_0, t_0)$. -/
theorem mKdVResidual_translateWave (x₀ t₀ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    mKdVResidual (translateWave x₀ t₀ u) x t = mKdVResidual u (x + x₀) (t + t₀) := by
  simp only [mKdVResidual_apply, translateWave_apply]
  rw [deriv_comp_add_const, deriv_comp_add_const (f := fun y ↦ u y (t + t₀)),
    iteratedDeriv_comp_add_const (f := fun y ↦ u y (t + t₀))]

/-- The focusing mKdV equation is invariant under spatiotemporal translations
$u(x, t) \mapsto u(x + x_0, t + t_0)$. -/
theorem IsMKdVSolution.translateWave {u : ℝ → ℝ → ℝ} (hu : IsMKdVSolution u) (x₀ t₀ : ℝ) :
    IsMKdVSolution (Papers.arxiv_2501_15621.translateWave x₀ t₀ u) := by
  rcases hu with ⟨ht, hx, hres⟩
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · exact (ht (x + x₀)).comp (differentiable_id.add_const t₀)
  · exact (hx (t + t₀)).comp (contDiff_id.add contDiff_const)
  · rw [mKdVResidual_translateWave, hres (x + x₀) (t + t₀)]

/-! ### Traveling-wave reduction and ODE hierarchy -/

/-- The traveling-wave ansatz $u(x, t) = U(x - c t)$ with wave speed $c$ and spatial profile $U$. -/
def travelingWave (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ :=
  U (x - c * t)

theorem travelingWave_def (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    travelingWave c U x t = U (x - c * t) := by
  rfl

@[simp, grind =]
theorem travelingWave_apply (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    travelingWave c U x t = U (x - c * t) := by
  rfl

/-- The third-order traveling-wave profile equation $U''' + 6 U^2 U' - c U' = 0$ for a
$C^3$ profile $U : \mathbb{R} \to \mathbb{R}$. -/
def IsTravelingProfile3 (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 U ∧
    ∀ x : ℝ, iteratedDeriv 3 U x + 6 * U x ^ 2 * deriv U x - c * deriv U x = 0

theorem isTravelingProfile3_def (c : ℝ) (U : ℝ → ℝ) :
    IsTravelingProfile3 c U ↔
      ContDiff ℝ 3 U ∧
        ∀ x : ℝ, iteratedDeriv 3 U x + 6 * U x ^ 2 * deriv U x - c * deriv U x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isTravelingProfile3_iff (c : ℝ) (U : ℝ → ℝ) :
    IsTravelingProfile3 c U ↔
      ContDiff ℝ 3 U ∧
        ∀ x : ℝ, iteratedDeriv 3 U x + 6 * U x ^ 2 * deriv U x - c * deriv U x = 0 :=
  Iff.rfl

/-- Evaluating the mKdV residual on the traveling-wave ansatz $u(x, t) = U(x - c t)$ yields the
third-order profile expression $(U''' + 6 U^2 U' - c U')(x - c t)$. -/
theorem mKdVResidual_travelingWave (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    mKdVResidual (travelingWave c U) x t =
      iteratedDeriv 3 U (x - c * t) + 6 * U (x - c * t) ^ 2 * deriv U (x - c * t) -
        c * deriv U (x - c * t) := by
  simp only [mKdVResidual_apply, travelingWave_apply]
  have ht : deriv (fun t' ↦ U (x - c * t')) t = -c * deriv U (x - c * t) := by
    have hfun : (fun t' ↦ U (x - c * t')) = fun t' ↦ (fun y ↦ U (y + x)) (-c * t') := by
      ext t'
      ring_nf
    rw [hfun, deriv_comp_mul_left (f := fun y ↦ U (y + x)), deriv_comp_add_const, smul_eq_mul,
      show -c * t + x = x - c * t by ring]
  rw [ht, deriv_comp_sub_const, iteratedDeriv_comp_sub_const]
  ring

/-- Any $C^3$ profile $U$ satisfying the third-order traveling-wave ODE
$U''' + 6 U^2 U' - c U' = 0$ generates a classical traveling-wave solution
$u(x, t) = U(x - c t)$ of the focusing mKdV equation. -/
theorem IsTravelingProfile3.isMKdVSolution {c : ℝ} {U : ℝ → ℝ} (hU : IsTravelingProfile3 c U) :
    IsMKdVSolution (travelingWave c U) := by
  rcases hU with ⟨hc3, hode⟩
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun x t ↦ ?_⟩
  · have hdiff : Differentiable ℝ U := hc3.differentiable (by norm_num)
    exact hdiff.comp ((differentiable_const x).sub (differentiable_id.const_mul c))
  · exact hc3.comp (contDiff_id.sub contDiff_const)
  · rw [mKdVResidual_travelingWave, hode (x - c * t)]

/-- The integrated second-order traveling-wave profile equation $U'' + 2 U^3 - c U = b$ with
integration constant $b$ for a $C^2$ profile $U : \mathbb{R} \to \mathbb{R}$. -/
def IsTravelingProfile2 (c b : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ∀ x : ℝ, iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x = b

theorem isTravelingProfile2_def (c b : ℝ) (U : ℝ → ℝ) :
    IsTravelingProfile2 c b U ↔
      ContDiff ℝ 2 U ∧ ∀ x : ℝ, iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x = b :=
  Iff.rfl

@[simp, grind =]
theorem isTravelingProfile2_iff (c b : ℝ) (U : ℝ → ℝ) :
    IsTravelingProfile2 c b U ↔
      ContDiff ℝ 2 U ∧ ∀ x : ℝ, iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x = b :=
  Iff.rfl

/-- Differentiating the $C^2$ second-order profile equation $U'' + 2 U^3 - c U = b$ yields a $C^3$
profile satisfying the third-order equation $U''' + 6 U^2 U' - c U' = 0$. -/
theorem IsTravelingProfile2.isTravelingProfile3 {c b : ℝ} {U : ℝ → ℝ}
    (h : IsTravelingProfile2 c b U) :
    IsTravelingProfile3 c U := by
  rcases h with ⟨hc2, hode⟩
  have hU : Differentiable ℝ U := hc2.differentiable (by norm_num)
  have h2eq : iteratedDeriv 2 U = fun y ↦ b - 2 * U y ^ 3 + c * U y := by
    ext y
    linarith [hode y]
  have hU'c : ContDiff ℝ 1 (deriv U) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hc2)).2.2
  have hU' : Differentiable ℝ (deriv U) := hU'c.differentiable (by norm_num)
  have hc3 : ContDiff ℝ 3 U := by
    have h1 : ContDiff ℝ 1 U := hc2.of_le (by norm_num)
    have h2c : ContDiff ℝ 1 (deriv (deriv U)) := by
      have heq : deriv (deriv U) = iteratedDeriv 2 U := by
        ext y
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq, h2eq]
      exact (contDiff_const.sub (contDiff_const.mul (h1.pow 3))).add (contDiff_const.mul h1)
    have h1d : ContDiff ℝ 2 (deriv U) :=
      (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hU', by simp, h2c⟩
    exact (contDiff_succ_iff_deriv (n := 2)).mpr ⟨hU, by simp, h1d⟩
  refine ⟨hc3, fun x ↦ ?_⟩
  have hd :
      HasDerivAt (fun y ↦ b - 2 * U y ^ 3 + c * U y)
        (0 - 2 * ((3 : ℕ) * U x ^ (3 - 1) * deriv U x) + c * deriv U x) x := by
    refine ((hasDerivAt_const x b).sub (((hU x).hasDerivAt.pow 3).const_mul 2)).add ?_
    exact (hU x).hasDerivAt.const_mul c
  rw [iteratedDeriv_succ, h2eq, hd.deriv]
  ring

/-- A $C^2$ profile $U$ satisfying the second-order ODE $U'' + 2 U^3 - c U = b$ generates a
classical traveling-wave solution $u(x, t) = U(x - c t)$ of the focusing mKdV equation. -/
theorem IsTravelingProfile2.isMKdVSolution {c b : ℝ} {U : ℝ → ℝ}
    (h : IsTravelingProfile2 c b U) :
    IsMKdVSolution (travelingWave c U) :=
  h.isTravelingProfile3.isMKdVSolution

/-- The quartic potential $Q(u) = u^4 - c u^2 - 2 b u$ appearing in the integrated first-order
traveling-wave invariant. -/
def quarticQ (c b u : ℝ) : ℝ :=
  u ^ 4 - c * u ^ 2 - 2 * b * u

theorem quarticQ_def (c b u : ℝ) :
    quarticQ c b u = u ^ 4 - c * u ^ 2 - 2 * b * u := by
  rfl

@[simp, grind =]
theorem quarticQ_apply (c b u : ℝ) :
    quarticQ c b u = u ^ 4 - c * u ^ 2 - 2 * b * u := by
  rfl

/-- The phase-plane Hamiltonian $\mathcal{H}(u, u') = (u')^2 + Q(u)$ on $\mathbb{R}^2$. -/
def phaseHamiltonian (c b u u' : ℝ) : ℝ :=
  u' ^ 2 + quarticQ c b u

theorem phaseHamiltonian_def (c b u u' : ℝ) :
    phaseHamiltonian c b u u' = u' ^ 2 + quarticQ c b u := by
  rfl

@[simp, grind =]
theorem phaseHamiltonian_apply (c b u u' : ℝ) :
    phaseHamiltonian c b u u' = u' ^ 2 + quarticQ c b u := by
  rfl

/-- The first-order traveling-wave invariant $(U')^2 + Q(U) = d$ with integration constant $d$ for
a differentiable profile $U : \mathbb{R} \to \mathbb{R}$. -/
def IsFirstOrderInvariant (c b d : ℝ) (U : ℝ → ℝ) : Prop :=
  Differentiable ℝ U ∧ ∀ x : ℝ, deriv U x ^ 2 + quarticQ c b (U x) = d

theorem isFirstOrderInvariant_def (c b d : ℝ) (U : ℝ → ℝ) :
    IsFirstOrderInvariant c b d U ↔
      Differentiable ℝ U ∧ ∀ x : ℝ, deriv U x ^ 2 + quarticQ c b (U x) = d :=
  Iff.rfl

@[simp, grind =]
theorem isFirstOrderInvariant_iff (c b d : ℝ) (U : ℝ → ℝ) :
    IsFirstOrderInvariant c b d U ↔
      Differentiable ℝ U ∧ ∀ x : ℝ, deriv U x ^ 2 + quarticQ c b (U x) = d :=
  Iff.rfl

/-- The derivative of the quartic potential $Q(u) = u^4 - c u^2 - 2 b u$ is
$Q'(u) = 2(2 u^3 - c u - b)$. -/
theorem hasDerivAt_quarticQ (c b u : ℝ) :
    HasDerivAt (quarticQ c b) (2 * (2 * u ^ 3 - c * u - b)) u := by
  have hfun : quarticQ c b = fun x : ℝ ↦ x ^ 4 - c * x ^ 2 - 2 * b * x := by
    ext x
    rw [quarticQ_apply]
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) ((4 : ℕ) * u ^ (4 - 1) * 1) u :=
    (hasDerivAt_id u).pow 4
  have h2 : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * ((2 : ℕ) * u ^ (2 - 1) * 1)) u :=
    ((hasDerivAt_id u).pow 2).const_mul c
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * b * x) (2 * b * 1) u :=
    (hasDerivAt_id u).const_mul (2 * b)
  convert (h1.sub h2).sub h3 using 1
  ring

/-- Along any profile $U$ differentiable to second order at $x$, the derivative of the phase-plane
energy $y \mapsto (U'(y))^2 + Q(U(y))$ is $2 U'(x) (U''(x) + 2 U(x)^3 - c U(x) - b)$. -/
theorem hasDerivAt_phaseHamiltonian_comp {c b : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (hU : HasDerivAt U (deriv U x) x) (hU' : HasDerivAt (deriv U) (iteratedDeriv 2 U x) x) :
    HasDerivAt (fun y ↦ deriv U y ^ 2 + quarticQ c b (U y))
      (2 * deriv U x * (iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x - b)) x := by
  have hsq :
      HasDerivAt (fun y ↦ deriv U y ^ 2)
        ((2 : ℕ) * deriv U x ^ (2 - 1) * iteratedDeriv 2 U x) x :=
    hU'.pow 2
  have hQ : HasDerivAt (fun y ↦ quarticQ c b (U y))
      (2 * (2 * U x ^ 3 - c * U x - b) * deriv U x) x :=
    (hasDerivAt_quarticQ c b (U x)).comp x hU
  convert hsq.add hQ using 1
  ring

/-- If $U$ and $U'$ are differentiable at $x$, $U$ satisfies the first-order invariant
$(U')^2 + Q(U) = d$, and $U'(x) \neq 0$, then $U$ satisfies the second-order profile equation
$U''(x) + 2 U(x)^3 - c U(x) = b$ at $x$. -/
theorem IsFirstOrderInvariant.secondOrder_eq_of_deriv_ne_zero {c b d : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (h : IsFirstOrderInvariant c b d U)
    (hU' : DifferentiableAt ℝ (deriv U) x) (hx : deriv U x ≠ 0) :
    iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x = b := by
  have hU'' : HasDerivAt (deriv U) (iteratedDeriv 2 U x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hU'.hasDerivAt
  have hd := hasDerivAt_phaseHamiltonian_comp (c := c) (b := b) (h.1 x).hasDerivAt hU''
  have hconst : (fun y ↦ deriv U y ^ 2 + quarticQ c b (U y)) = fun _ ↦ d := funext h.2
  rw [hconst] at hd
  have hzero : 2 * deriv U x * (iteratedDeriv 2 U x + 2 * U x ^ 3 - c * U x - b) = 0 :=
    hd.unique (hasDerivAt_const x d)
  rcases mul_eq_zero.mp hzero with h2 | h2
  · exfalso
    exact mul_ne_zero two_ne_zero hx h2
  · linarith

/-- If a $C^2$ profile $U$ satisfies the first-order invariant $(U')^2 + Q(U) = d$ and the set
$\{x \in \mathbb{R} \mid U'(x) \neq 0\}$ is dense in $\mathbb{R}$, then $U$ satisfies the
second-order traveling-wave profile equation $U'' + 2 U^3 - c U = b$ everywhere on $\mathbb{R}$. -/
theorem IsFirstOrderInvariant.isTravelingProfile2_of_dense_deriv_ne_zero {c b d : ℝ} {U : ℝ → ℝ}
    (hc2 : ContDiff ℝ 2 U) (h : IsFirstOrderInvariant c b d U)
    (hdense : Dense {x : ℝ | deriv U x ≠ 0}) :
    IsTravelingProfile2 c b U := by
  refine ⟨hc2, fun x ↦ ?_⟩
  have hcont2 : Continuous (iteratedDeriv 2 U) := hc2.continuous_iteratedDeriv 2 (by norm_num)
  have hcontU : Continuous U := hc2.continuous
  have hcontF : Continuous (fun y ↦ iteratedDeriv 2 U y + 2 * U y ^ 3 - c * U y) := by
    fun_prop
  have hU'diff : Differentiable ℝ (deriv U) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp (by norm_num; exact hc2)).2.2).differentiable
      (by norm_num)
  have hclosed : IsClosed {y : ℝ | iteratedDeriv 2 U y + 2 * U y ^ 3 - c * U y = b} :=
    isClosed_eq hcontF continuous_const
  have hsub : {y : ℝ | deriv U y ≠ 0} ⊆
      {y : ℝ | iteratedDeriv 2 U y + 2 * U y ^ 3 - c * U y = b} :=
    fun y hy ↦ h.secondOrder_eq_of_deriv_ne_zero (hU'diff y) hy
  have huniv : Set.univ ⊆ {y : ℝ | iteratedDeriv 2 U y + 2 * U y ^ 3 - c * U y = b} := by
    rw [← hdense.closure_eq]
    exact closure_minimal hsub hclosed
  exact huniv (Set.mem_univ x)

/-! ### Real analyticity of Jacobi elliptic functions for `k ^ 2 < 1` -/

private lemma analyticAt_of_complex_strip {k : ℝ} (hk0 : k ≠ 0) {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hdiff : ∀ z : ℂ, |z.im| < legendreK (JacobiElliptic.complementaryModulus k) →
      DifferentiableAt ℂ F z)
    (hofReal : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ)) (u : ℝ) :
    AnalyticAt ℝ f u := by
  let R := legendreK (JacobiElliptic.complementaryModulus k)
  have hR : 0 < R := legendreK_pos (JacobiElliptic.complementaryModulus_sq_lt_one hk0)
  let S : Set ℂ := {z : ℂ | |z.im| < R}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hu_mem : (u : ℂ) ∈ S := by
    change |(u : ℂ).im| < R
    simpa [Complex.ofReal_im] using hR
  have hF_diff : DifferentiableOn ℂ F S := fun z hz ↦ (hdiff z hz).differentiableWithinAt
  have hF_ana : AnalyticAt ℂ F (u : ℂ) := hF_diff.analyticAt (hS_open.mem_nhds hu_mem)
  exact hF_ana.re_ofReal.congr (Filter.Eventually.of_forall fun x ↦ by simp [hofReal])

/-- For $k^2 < 1$, the Jacobi elliptic function $\mathrm{sn}(\cdot, k)$ is real-analytic at every
$u \in \mathbb{R}$. -/
theorem analyticAt_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    AnalyticAt ℝ (jacobiSn k) u := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [jacobiSn_zero_modulus]
    exact Real.analyticAt_sin
  · exact analyticAt_of_complex_strip hk0
      (fun z hz ↦ (JacobiElliptic.hasDerivAt_complexJacobiSn hk hz).differentiableAt)
      (JacobiElliptic.complexJacobiSn_ofReal hk) u

/-- For $k^2 < 1$, the Jacobi elliptic function $\mathrm{cn}(\cdot, k)$ is real-analytic at every
$u \in \mathbb{R}$. -/
theorem analyticAt_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    AnalyticAt ℝ (jacobiCn k) u := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [jacobiCn_zero_modulus]
    exact Real.analyticAt_cos
  · exact analyticAt_of_complex_strip hk0
      (fun z hz ↦ (JacobiElliptic.hasDerivAt_complexJacobiCn hk hz).differentiableAt)
      (JacobiElliptic.complexJacobiCn_ofReal hk) u

/-- For $k^2 < 1$, the Jacobi elliptic function $\mathrm{dn}(\cdot, k)$ is real-analytic at every
$u \in \mathbb{R}$. -/
theorem analyticAt_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    AnalyticAt ℝ (jacobiDn k) u := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [jacobiDn_zero_modulus]
    exact analyticAt_const
  · exact analyticAt_of_complex_strip hk0
      (fun z hz ↦ (JacobiElliptic.hasDerivAt_complexJacobiDn hk hz).differentiableAt)
      (JacobiElliptic.complexJacobiDn_ofReal hk) u

/-! ### Dnoidal periodic traveling wave -/

/-- The dnoidal wave profile $U(x) = \mathrm{dn}(x, k)$ with elliptic modulus $k$. -/
def dnoidalWave (k x : ℝ) : ℝ :=
  jacobiDn k x

theorem dnoidalWave_def (k x : ℝ) :
    dnoidalWave k x = jacobiDn k x := by
  rfl

@[simp, grind =]
theorem dnoidalWave_apply (k x : ℝ) :
    dnoidalWave k x = jacobiDn k x := by
  rfl

/-- The wave speed $c = 2 - k^2$ of the dnoidal traveling wave. -/
def dnoidalSpeed (k : ℝ) : ℝ :=
  2 - k ^ 2

theorem dnoidalSpeed_def (k : ℝ) :
    dnoidalSpeed k = 2 - k ^ 2 := by
  rfl

@[simp, grind =]
theorem dnoidalSpeed_apply (k : ℝ) :
    dnoidalSpeed k = 2 - k ^ 2 := by
  rfl

/-- The first-order invariant constant $d = -(1 - k^2)$ of the dnoidal traveling wave. -/
def dnoidalInvariant (k : ℝ) : ℝ :=
  -(1 - k ^ 2)

theorem dnoidalInvariant_def (k : ℝ) :
    dnoidalInvariant k = -(1 - k ^ 2) := by
  rfl

@[simp, grind =]
theorem dnoidalInvariant_apply (k : ℝ) :
    dnoidalInvariant k = -(1 - k ^ 2) := by
  rfl

/-- For $k^2 < 1$, the dnoidal wave profile is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (dnoidalWave k) :=
  contDiffOn_univ.mp
    (AnalyticOnNhd.contDiffOn (fun u _ ↦ analyticAt_jacobiDn hk u) uniqueDiffOn_univ)

/-- For $k^2 < 1$, the derivative of the dnoidal wave profile is
$\frac{d}{dx}\mathrm{dn}(x, k) = -k^2 \mathrm{sn}(x, k)\,\mathrm{cn}(x, k)$. -/
theorem hasDerivAt_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (dnoidalWave k) (-k ^ 2 * jacobiSn k x * jacobiCn k x) x :=
  hasDerivAt_jacobiDn hk x

/-- Pointwise first derivative of the dnoidal wave profile for $k^2 < 1$. -/
theorem deriv_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    deriv (dnoidalWave k) x = -k ^ 2 * jacobiSn k x * jacobiCn k x :=
  (hasDerivAt_dnoidalWave hk x).deriv

/-- For $k^2 < 1$, the dnoidal wave profile is differentiable on $\mathbb{R}$. -/
theorem differentiable_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (dnoidalWave k) :=
  fun x ↦ (hasDerivAt_dnoidalWave hk x).differentiableAt

/-- For $k^2 < 1$, the dnoidal wave profile $\mathrm{dn}(x, k)$ satisfies the first-order
invariant $(U')^2 + Q(U) = -(1 - k^2)$ with speed $c = 2 - k^2$ and $b = 0$. -/
theorem isFirstOrderInvariant_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsFirstOrderInvariant (dnoidalSpeed k) 0 (dnoidalInvariant k) (dnoidalWave k) := by
  refine ⟨differentiable_dnoidalWave hk, fun x ↦ ?_⟩
  rw [deriv_dnoidalWave hk x, quarticQ_apply, dnoidalSpeed_apply, dnoidalInvariant_apply,
    dnoidalWave_apply]
  have hsn : jacobiSn k x ^ 2 + jacobiCn k x ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k x
  have hdn : jacobiDn k x ^ 2 = 1 - k ^ 2 * jacobiSn k x ^ 2 := jacobiDn_sq hk.le x
  linear_combination k ^ 4 * jacobiSn k x ^ 2 * hsn +
    (jacobiDn k x ^ 2 - k ^ 2 * jacobiSn k x ^ 2 - 1 + k ^ 2) * hdn

/-- For $k^2 < 1$, the second derivative of the dnoidal wave profile satisfies
$\frac{d^2}{dx^2}\mathrm{dn}(x, k) = (2 - k^2)\,\mathrm{dn}(x, k) - 2\,\mathrm{dn}(x, k)^3$. -/
theorem hasDerivAt_deriv_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (deriv (dnoidalWave k))
      ((2 - k ^ 2) * dnoidalWave k x - 2 * dnoidalWave k x ^ 3) x := by
  have hderiv : deriv (dnoidalWave k) = fun y ↦ -k ^ 2 * jacobiSn k y * jacobiCn k y :=
    funext (deriv_dnoidalWave hk)
  rw [hderiv, dnoidalWave_apply]
  have h1 : HasDerivAt (fun y ↦ -k ^ 2 * jacobiSn k y)
      (-k ^ 2 * (jacobiCn k x * jacobiDn k x)) x :=
    (hasDerivAt_jacobiSn hk x).const_mul (-k ^ 2)
  have h2 := h1.mul (hasDerivAt_jacobiCn hk x)
  convert h2 using 1
  have hsn : jacobiSn k x ^ 2 + jacobiCn k x ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k x
  have hdn : jacobiDn k x ^ 2 = 1 - k ^ 2 * jacobiSn k x ^ 2 := jacobiDn_sq hk.le x
  linear_combination k ^ 2 * jacobiDn k x * hsn - 2 * jacobiDn k x * hdn

/-- Pointwise second derivative of the dnoidal wave profile for $k^2 < 1$. -/
theorem iteratedDeriv_two_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    iteratedDeriv 2 (dnoidalWave k) x =
      (2 - k ^ 2) * dnoidalWave k x - 2 * dnoidalWave k x ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_dnoidalWave hk x).deriv

/-- For $k^2 < 1$, the dnoidal wave profile $\mathrm{dn}(x, k)$ satisfies the second-order profile
ODE $U'' + 2 U^3 - (2 - k^2) U = 0$. -/
theorem isTravelingProfile2_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsTravelingProfile2 (dnoidalSpeed k) 0 (dnoidalWave k) := by
  refine ⟨(contDiff_dnoidalWave hk).of_le (by simp), fun x ↦ ?_⟩
  rw [iteratedDeriv_two_dnoidalWave hk x, dnoidalSpeed_apply]
  ring

/-- For $k^2 < 1$, the dnoidal wave profile $\mathrm{dn}(x, k)$ satisfies the third-order profile
ODE $U''' + 6 U^2 U' - (2 - k^2) U' = 0$. -/
theorem isTravelingProfile3_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsTravelingProfile3 (dnoidalSpeed k) (dnoidalWave k) :=
  (isTravelingProfile2_dnoidalWave hk).isTravelingProfile3

/-- Pointwise third derivative of the dnoidal wave profile for $k^2 < 1$. -/
theorem iteratedDeriv_three_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    iteratedDeriv 3 (dnoidalWave k) x =
      ((2 - k ^ 2) - 6 * dnoidalWave k x ^ 2) * deriv (dnoidalWave k) x := by
  have h := (isTravelingProfile3_dnoidalWave hk).2 x
  rw [dnoidalSpeed_apply] at h
  linarith

/-- For $k^2 < 1$, the traveling dnoidal wave $u(x, t) = \mathrm{dn}(x - (2 - k^2) t, k)$ is a
classical solution of the focusing mKdV equation. -/
theorem isMKdVSolution_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsMKdVSolution (travelingWave (dnoidalSpeed k) (dnoidalWave k)) :=
  (isTravelingProfile3_dnoidalWave hk).isMKdVSolution

/-- For $k^2 < 1$, the dnoidal wave profile $\mathrm{dn}(x, k)$ is periodic with period
$2 K(k)$. -/
theorem periodic_dnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (dnoidalWave k) (2 * legendreK k) :=
  jacobiDn_periodic hk

/-! ### Cnoidal periodic traveling wave -/

/-- The cnoidal wave profile $U(x) = k\,\mathrm{cn}(x, k)$ with elliptic modulus $k$. -/
def cnoidalWave (k x : ℝ) : ℝ :=
  k * jacobiCn k x

theorem cnoidalWave_def (k x : ℝ) :
    cnoidalWave k x = k * jacobiCn k x := by
  rfl

@[simp, grind =]
theorem cnoidalWave_apply (k x : ℝ) :
    cnoidalWave k x = k * jacobiCn k x := by
  rfl

/-- The wave speed $c = 2 k^2 - 1$ of the cnoidal traveling wave. -/
def cnoidalSpeed (k : ℝ) : ℝ :=
  2 * k ^ 2 - 1

theorem cnoidalSpeed_def (k : ℝ) :
    cnoidalSpeed k = 2 * k ^ 2 - 1 := by
  rfl

@[simp, grind =]
theorem cnoidalSpeed_apply (k : ℝ) :
    cnoidalSpeed k = 2 * k ^ 2 - 1 := by
  rfl

/-- The first-order invariant constant $d = k^2 (1 - k^2)$ of the cnoidal traveling wave. -/
def cnoidalInvariant (k : ℝ) : ℝ :=
  k ^ 2 * (1 - k ^ 2)

theorem cnoidalInvariant_def (k : ℝ) :
    cnoidalInvariant k = k ^ 2 * (1 - k ^ 2) := by
  rfl

@[simp, grind =]
theorem cnoidalInvariant_apply (k : ℝ) :
    cnoidalInvariant k = k ^ 2 * (1 - k ^ 2) := by
  rfl

/-- For $k^2 < 1$, the cnoidal wave profile is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (cnoidalWave k) :=
  contDiff_const.mul
    (contDiffOn_univ.mp
      (AnalyticOnNhd.contDiffOn (fun u _ ↦ analyticAt_jacobiCn hk u) uniqueDiffOn_univ))

/-- For $k^2 < 1$, the derivative of the cnoidal wave profile is
$\frac{d}{dx}(k\,\mathrm{cn}(x, k)) = -k\,\mathrm{sn}(x, k)\,\mathrm{dn}(x, k)$. -/
theorem hasDerivAt_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (cnoidalWave k) (-k * jacobiSn k x * jacobiDn k x) x := by
  rw [show cnoidalWave k = fun y ↦ k * jacobiCn k y from rfl]
  convert (hasDerivAt_jacobiCn hk x).const_mul k using 1
  ring

/-- Pointwise first derivative of the cnoidal wave profile for $k^2 < 1$. -/
theorem deriv_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    deriv (cnoidalWave k) x = -k * jacobiSn k x * jacobiDn k x :=
  (hasDerivAt_cnoidalWave hk x).deriv

/-- For $k^2 < 1$, the cnoidal wave profile is differentiable on $\mathbb{R}$. -/
theorem differentiable_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    Differentiable ℝ (cnoidalWave k) :=
  fun x ↦ (hasDerivAt_cnoidalWave hk x).differentiableAt

/-- For $k^2 < 1$, the cnoidal wave profile $k\,\mathrm{cn}(x, k)$ satisfies the first-order
invariant $(U')^2 + Q(U) = k^2(1 - k^2)$ with speed $c = 2 k^2 - 1$ and $b = 0$. -/
theorem isFirstOrderInvariant_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsFirstOrderInvariant (cnoidalSpeed k) 0 (cnoidalInvariant k) (cnoidalWave k) := by
  refine ⟨differentiable_cnoidalWave hk, fun x ↦ ?_⟩
  rw [deriv_cnoidalWave hk x, quarticQ_apply, cnoidalSpeed_apply, cnoidalInvariant_apply,
    cnoidalWave_apply]
  have hsn : jacobiSn k x ^ 2 + jacobiCn k x ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k x
  have hdn : jacobiDn k x ^ 2 = 1 - k ^ 2 * jacobiSn k x ^ 2 := jacobiDn_sq hk.le x
  linear_combination (k ^ 2 - k ^ 4 * (jacobiSn k x ^ 2 + 1 - jacobiCn k x ^ 2)) * hsn +
    k ^ 2 * jacobiSn k x ^ 2 * hdn

/-- For $k^2 < 1$, the second derivative of the cnoidal wave profile satisfies
$\frac{d^2}{dx^2}(k\,\mathrm{cn}(x, k)) = (2 k^2 - 1) U(x) - 2 U(x)^3$. -/
theorem hasDerivAt_deriv_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    HasDerivAt (deriv (cnoidalWave k))
      ((2 * k ^ 2 - 1) * cnoidalWave k x - 2 * cnoidalWave k x ^ 3) x := by
  have hderiv : deriv (cnoidalWave k) = fun y ↦ -k * jacobiSn k y * jacobiDn k y :=
    funext (deriv_cnoidalWave hk)
  rw [hderiv, cnoidalWave_apply]
  have h1 : HasDerivAt (fun y ↦ -k * jacobiSn k y)
      (-k * (jacobiCn k x * jacobiDn k x)) x :=
    (hasDerivAt_jacobiSn hk x).const_mul (-k)
  have h2 := h1.mul (hasDerivAt_jacobiDn hk x)
  convert h2 using 1
  have hsn : jacobiSn k x ^ 2 + jacobiCn k x ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k x
  have hdn : jacobiDn k x ^ 2 = 1 - k ^ 2 * jacobiSn k x ^ 2 := jacobiDn_sq hk.le x
  linear_combination -2 * k ^ 3 * jacobiCn k x * hsn + k * jacobiCn k x * hdn

/-- Pointwise second derivative of the cnoidal wave profile for $k^2 < 1$. -/
theorem iteratedDeriv_two_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    iteratedDeriv 2 (cnoidalWave k) x =
      (2 * k ^ 2 - 1) * cnoidalWave k x - 2 * cnoidalWave k x ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_cnoidalWave hk x).deriv

/-- For $k^2 < 1$, the cnoidal wave profile $k\,\mathrm{cn}(x, k)$ satisfies the second-order
profile ODE $U'' + 2 U^3 - (2 k^2 - 1) U = 0$. -/
theorem isTravelingProfile2_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsTravelingProfile2 (cnoidalSpeed k) 0 (cnoidalWave k) := by
  refine ⟨(contDiff_cnoidalWave hk).of_le (by simp), fun x ↦ ?_⟩
  rw [iteratedDeriv_two_cnoidalWave hk x, cnoidalSpeed_apply]
  ring

/-- For $k^2 < 1$, the cnoidal wave profile $k\,\mathrm{cn}(x, k)$ satisfies the third-order
profile ODE $U''' + 6 U^2 U' - (2 k^2 - 1) U' = 0$. -/
theorem isTravelingProfile3_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsTravelingProfile3 (cnoidalSpeed k) (cnoidalWave k) :=
  (isTravelingProfile2_cnoidalWave hk).isTravelingProfile3

/-- Pointwise third derivative of the cnoidal wave profile for $k^2 < 1$. -/
theorem iteratedDeriv_three_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) (x : ℝ) :
    iteratedDeriv 3 (cnoidalWave k) x =
      ((2 * k ^ 2 - 1) - 6 * cnoidalWave k x ^ 2) * deriv (cnoidalWave k) x := by
  have h := (isTravelingProfile3_cnoidalWave hk).2 x
  rw [cnoidalSpeed_apply] at h
  linarith

/-- For $k^2 < 1$, the traveling cnoidal wave $u(x, t) = k\,\mathrm{cn}(x - (2 k^2 - 1) t, k)$ is a
classical solution of the focusing mKdV equation. -/
theorem isMKdVSolution_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    IsMKdVSolution (travelingWave (cnoidalSpeed k) (cnoidalWave k)) :=
  (isTravelingProfile3_cnoidalWave hk).isMKdVSolution

/-- For $k^2 < 1$, the cnoidal wave profile $k\,\mathrm{cn}(x, k)$ is periodic with period
$4 K(k)$. -/
theorem periodic_cnoidalWave {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (cnoidalWave k) (4 * legendreK k) := by
  intro x
  simp only [cnoidalWave_apply, jacobiCn_periodic hk x]

/-! ### Vieta root relations for the quartic potential -/

/-- The Vieta symmetric polynomial relations connecting the four roots $(u_1, u_2, u_3, u_4)$ of
$u^4 - c u^2 - 2 b u - d = 0$ to the coefficients $(c, b, d)$ over a commutative ring $R$. -/
def SatisfiesVietaRelations {R : Type*} [CommRing R] (u₁ u₂ u₃ u₄ c b d : R) : Prop :=
  u₁ + u₂ + u₃ + u₄ = 0 ∧
    u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄ = -c ∧
    u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄ = 2 * b ∧
    u₁ * u₂ * u₃ * u₄ = -d

theorem satisfiesVietaRelations_def {R : Type*} [CommRing R] (u₁ u₂ u₃ u₄ c b d : R) :
    SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d ↔
      u₁ + u₂ + u₃ + u₄ = 0 ∧
        u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄ = -c ∧
        u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄ = 2 * b ∧
        u₁ * u₂ * u₃ * u₄ = -d := by
  rfl

@[simp, grind =]
theorem satisfiesVietaRelations_iff {R : Type*} [CommRing R] (u₁ u₂ u₃ u₄ c b d : R) :
    SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d ↔
      u₁ + u₂ + u₃ + u₄ = 0 ∧
        u₁ * u₂ + u₁ * u₃ + u₁ * u₄ + u₂ * u₃ + u₂ * u₄ + u₃ * u₄ = -c ∧
        u₁ * u₂ * u₃ + u₁ * u₂ * u₄ + u₁ * u₃ * u₄ + u₂ * u₃ * u₄ = 2 * b ∧
        u₁ * u₂ * u₃ * u₄ = -d := by
  rfl

/-- If $(u_1, u_2, u_3, u_4)$ satisfy the Vieta relations for $(c, b, d)$, then
$(u - u_1)(u - u_2)(u - u_3)(u - u_4) = u^4 - c u^2 - 2 b u - d$ for all $u \in R$. -/
theorem quartic_factor_eq_of_satisfiesVietaRelations {R : Type*} [CommRing R]
    {u₁ u₂ u₃ u₄ c b d : R} (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (u : R) :
    (u - u₁) * (u - u₂) * (u - u₃) * (u - u₄) = u ^ 4 - c * u ^ 2 - 2 * b * u - d := by
  rcases h with ⟨h1, h2, h3, h4⟩
  linear_combination -u ^ 3 * h1 + u ^ 2 * h2 - u * h3 + h4

/-- Real specialization of the Vieta quartic factorization:
$Q(u) - d = (u - u_1)(u - u_2)(u - u_3)(u - u_4)$. -/
theorem quarticQ_sub_eq_prod_of_satisfiesVietaRelations {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) (u : ℝ) :
    quarticQ c b u - d = (u - u₁) * (u - u₂) * (u - u₃) * (u - u₄) := by
  rw [quartic_factor_eq_of_satisfiesVietaRelations h u, quarticQ_apply]

/-- The real Vieta relations for two real roots $u_1, u_2$ and a complex-conjugate root pair
$u_3 = \gamma + i \eta$, $u_4 = \gamma - i \eta$ of $Q(u) - d = 0$. -/
def SatisfiesComplexVietaRelations (u₁ u₂ γ η c b d : ℝ) : Prop :=
  u₁ + u₂ + 2 * γ = 0 ∧
    u₁ * u₂ + 2 * (u₁ + u₂) * γ + (γ ^ 2 + η ^ 2) = -c ∧
    2 * u₁ * u₂ * γ + (u₁ + u₂) * (γ ^ 2 + η ^ 2) = 2 * b ∧
    u₁ * u₂ * (γ ^ 2 + η ^ 2) = -d

theorem satisfiesComplexVietaRelations_def (u₁ u₂ γ η c b d : ℝ) :
    SatisfiesComplexVietaRelations u₁ u₂ γ η c b d ↔
      u₁ + u₂ + 2 * γ = 0 ∧
        u₁ * u₂ + 2 * (u₁ + u₂) * γ + (γ ^ 2 + η ^ 2) = -c ∧
        2 * u₁ * u₂ * γ + (u₁ + u₂) * (γ ^ 2 + η ^ 2) = 2 * b ∧
        u₁ * u₂ * (γ ^ 2 + η ^ 2) = -d := by
  rfl

@[simp, grind =]
theorem satisfiesComplexVietaRelations_iff (u₁ u₂ γ η c b d : ℝ) :
    SatisfiesComplexVietaRelations u₁ u₂ γ η c b d ↔
      u₁ + u₂ + 2 * γ = 0 ∧
        u₁ * u₂ + 2 * (u₁ + u₂) * γ + (γ ^ 2 + η ^ 2) = -c ∧
        2 * u₁ * u₂ * γ + (u₁ + u₂) * (γ ^ 2 + η ^ 2) = 2 * b ∧
        u₁ * u₂ * (γ ^ 2 + η ^ 2) = -d := by
  rfl

/-- Four roots $(u_1, u_2, \gamma + i \eta, \gamma - i \eta) \in \mathbb{C}^4$ satisfy the Vieta
relations in $\mathbb{C}$ if and only if $(u_1, u_2, \gamma, \eta)$ satisfy the real complex-pair
Vieta relations `SatisfiesComplexVietaRelations`. -/
theorem satisfiesVietaRelations_complex_iff (u₁ u₂ γ η c b d : ℝ) :
    SatisfiesVietaRelations (u₁ : ℂ) (u₂ : ℂ)
      ((γ : ℂ) + (η : ℂ) * Complex.I) ((γ : ℂ) - (η : ℂ) * Complex.I)
      (c : ℂ) (b : ℂ) (d : ℂ) ↔
      SatisfiesComplexVietaRelations u₁ u₂ γ η c b d := by
  rw [satisfiesVietaRelations_iff, satisfiesComplexVietaRelations_iff]
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have heq1 :
      (u₁ : ℂ) + (u₂ : ℂ) + ((γ : ℂ) + (η : ℂ) * Complex.I) +
        ((γ : ℂ) - (η : ℂ) * Complex.I) = ((u₁ + u₂ + 2 * γ : ℝ) : ℂ) := by
    push_cast
    ring
  have heq2 :
      (u₁ : ℂ) * (u₂ : ℂ) + (u₁ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) +
        (u₁ : ℂ) * ((γ : ℂ) - (η : ℂ) * Complex.I) +
        (u₂ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) +
        (u₂ : ℂ) * ((γ : ℂ) - (η : ℂ) * Complex.I) +
        ((γ : ℂ) + (η : ℂ) * Complex.I) * ((γ : ℂ) - (η : ℂ) * Complex.I) =
        ((u₁ * u₂ + 2 * (u₁ + u₂) * γ + (γ ^ 2 + η ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination -(η : ℂ) ^ 2 * hI
  have heq3 :
      (u₁ : ℂ) * (u₂ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) +
        (u₁ : ℂ) * (u₂ : ℂ) * ((γ : ℂ) - (η : ℂ) * Complex.I) +
        (u₁ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) * ((γ : ℂ) - (η : ℂ) * Complex.I) +
        (u₂ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) * ((γ : ℂ) - (η : ℂ) * Complex.I) =
        ((2 * u₁ * u₂ * γ + (u₁ + u₂) * (γ ^ 2 + η ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination -((u₁ : ℂ) + (u₂ : ℂ)) * (η : ℂ) ^ 2 * hI
  have heq4 :
      (u₁ : ℂ) * (u₂ : ℂ) * ((γ : ℂ) + (η : ℂ) * Complex.I) *
        ((γ : ℂ) - (η : ℂ) * Complex.I) =
        ((u₁ * u₂ * (γ ^ 2 + η ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination -(u₁ : ℂ) * (u₂ : ℂ) * (η : ℂ) ^ 2 * hI
  rw [heq1, heq2, heq3, heq4]
  simp only [← Complex.ofReal_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat, Complex.ofReal_inj]

/-- If $(u_1, u_2, \gamma, \eta)$ satisfy `SatisfiesComplexVietaRelations` for $(c, b, d)$, then
$Q(u) - d = (u - u_1)(u - u_2)((u - \gamma)^2 + \eta^2)$ for all $u \in \mathbb{R}$. -/
theorem quarticQ_sub_eq_prod_of_satisfiesComplexVietaRelations {u₁ u₂ γ η c b d : ℝ}
    (h : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) (u : ℝ) :
    quarticQ c b u - d = (u - u₁) * (u - u₂) * ((u - γ) ^ 2 + η ^ 2) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [quarticQ_apply]
  linear_combination u ^ 3 * h1 - u ^ 2 * h2 + u * h3 - h4

end Papers.arxiv_2501_15621
