module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2511.11997/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sturm–Liouville Operators, Boundary Lifting, and Modal Truncation

This module formalizes the functional-analytic and PDE foundations for boundary control of
one-dimensional linear reaction–diffusion equations from Sections 2 and 3 of
Paulo Henrique F. Biazetto, Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade,
*Imitation Learning with Safety and $L^2$ Stability Certificates for Boundary Control of
Reaction–Diffusion PDEs* (`arXiv:2511.11997v1`), proved in Lean under standard Lean axioms.

## Main declarations

- **Hilbert space $L^2(0, 1)$**:
  - `Papers.«arxiv-2511.11997».unitIntervalMeasure`: Lebesgue measure restricted to $[0, 1]$.
  - `Papers.«arxiv-2511.11997».L2UnitInterval`: the Hilbert space $L^2(0, 1)$ modeled as
    `MeasureTheory.Lp ℝ 2 unitIntervalMeasure`.
  - `Papers.«arxiv-2511.11997».inner_toLp_unitIntervalMeasure`: identifies the $L^2(0, 1)$ inner
    product of `MemLp.toLp` representatives with the interval integral $\int_0^1 f(x) g(x)\,dx$.
- **Sturm–Liouville operators and symmetry**:
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOp`: the differential expression
    $\mathcal{A}f(x) = -(p(x) f'(x))'$.
  - `Papers.«arxiv-2511.11997».InSturmLiouvilleDomain`: separated homogeneous boundary conditions
    $\cos\theta_0\,f(0) - \sin\theta_0\,f'(0) = 0$ and
    $\cos\theta_1\,f(1) + \sin\theta_1\,f'(1) = 0$ on $C^2$ functions.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOp_integral_symm`: formal self-adjointness
    $\int_0^1 (\mathcal{A}f)(x) g(x)\,dx = \int_0^1 f(x) (\mathcal{A}g)(x)\,dx$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOp_eigenfun_orthogonal`: orthogonality of
    eigenfunctions corresponding to distinct eigenvalues.
- **Reaction–diffusion PDE and boundary lifting**:
  - `Papers.«arxiv-2511.11997».IsReactionDiffusionSol`: classical solutions of
    $z_t = (p z_x)_x + q_c z$ with $z_x(t, 0) = 0$ and Dirichlet actuation $z(t, 1) = u(t)$.
  - `Papers.«arxiv-2511.11997».liftedState`, `Papers.«arxiv-2511.11997».liftingForcing`,
    `Papers.«arxiv-2511.11997».IsHomogeneousLiftedSol`: the boundary-lifting transformation
    $w(t, x) = z(t, x) + b(x) u(t)$ and forcing $a(x) = -(p(x) b'(x))' - q_c b(x)$.
  - `Papers.«arxiv-2511.11997».counterexample_remark_b_conditions`: concrete smooth witness
    showing that the literal boundary condition $b(0) = 0,\,b(1) = -1$ does not preserve
    $w_x(t, 0) = 0$.
  - `Papers.«arxiv-2511.11997».isHomogeneousLiftedSol_liftedState`: sharp repaired lifting
    theorem under $b'(0) = 0$ and $b(1) = -1$.
- **System operator, modal ODEs, boundary actuation formula, and truncation**:
  - `Papers.«arxiv-2511.11997».InSystemDomain`: Neumann–Dirichlet domain $f'(0) = 0,\,f(1) = 0$.
  - `Papers.«arxiv-2511.11997».sturmLiouvilleOp_quadForm_eq`,
    `Papers.«arxiv-2511.11997».sturmLiouvilleOp_quadForm_nonneg`: quadratic form identity
    $\int_0^1 (\mathcal{A}f)(x) f(x)\,dx = \int_0^1 p(x) f'(x)^2\,dx \ge 0$.
  - `Papers.«arxiv-2511.11997».integral_liftedPdeRhs_mul_eigenfun`,
    `Papers.«arxiv-2511.11997».hasDerivAt_liftedModalCoeff`: spectral projection and Leibniz
    differentiation under the integral sign for the lifted PDE, yielding
    $\dot w_n(t) = (-\lambda_n + q_c) w_n(t) + a_n u(t) + b_n \dot u(t)$.
  - `Papers.«arxiv-2511.11997».modalControlCoeff`,
    `Papers.«arxiv-2511.11997».modalControlCoeff_eq_boundary`: modal input coefficient
    $\beta_n = (-\lambda_n + q_c) b_n + a_n$ and boundary identity $\beta_n = -p(1)\Phi_n'(1)$.
  - `Papers.«arxiv-2511.11997».hasDerivAt_modalCoeff_of_lifted`,
    `Papers.«arxiv-2511.11997».hasDerivAt_modalCoeff_of_isReactionDiffusionSol`: inverse-lifting
    modal ODE $\dot z_n(t) = (-\lambda_n + q_c) z_n(t) + \beta_n u(t)$.
  - `Papers.«arxiv-2511.11997».truncStateMatrix`, `Papers.«arxiv-2511.11997».truncInputMatrix`,
    `Papers.«arxiv-2511.11997».hasDerivAt_truncModalVec`: finite-dimensional $n_0$-mode
    state-space system $\dot Z_{n_0}(t) = A_{n_0} Z_{n_0}(t) + B_{n_0} u(t)$.

## Source correspondence

- Section 2 (`def:sturm-liouville`, `eq:SLoperator`, lines 195–227): `unitIntervalMeasure`,
  `L2UnitInterval`, `inner_toLp_unitIntervalMeasure`, `sturmLiouvilleOp`,
  `InSturmLiouvilleDomain`, `sturmLiouvilleOp_integral_symm`,
  `sturmLiouvilleOp_eigenfun_orthogonal`.
- Section 3.A (`eq:pde_main`, `eq:pde_bc`, `eq:w_pde`, `eq:w_bcs`, `rem:b_conditions`,
  lines 272–309): `IsReactionDiffusionSol`, `liftedState`, `liftingForcing`,
  `IsHomogeneousLiftedSol`, `counterexample_remark_b_conditions`,
  `isHomogeneousLiftedSol_liftedState`.
- Section 3.B–3.C (`eq:SLdomain`, `eq:w_decomposed`, `eq:modes`, `eq:sys_trunc`, lines 313–509):
  `InSystemDomain`, `inSystemDomain_iff_inSturmLiouvilleDomain`, `sturmLiouvilleOp_quadForm_eq`,
  `sturmLiouvilleOp_quadForm_nonneg`, `integral_liftedPdeRhs_mul_eigenfun`,
  `hasDerivAt_liftedModalCoeff`, `modalControlCoeff`, `modalControlCoeff_eq_boundary`,
  `hasDerivAt_modalCoeff_of_lifted`, `hasDerivAt_modalCoeff_of_isReactionDiffusionSol`,
  `truncStateMatrix`, `truncInputMatrix`, `hasDerivAt_truncModalVec`.

## Formalization notes

- **Boundary lifting condition at $x = 0$ (`rem:b_conditions`, `main.tex` lines 306–308 of
  `arXiv:2511.11997v1`)**: Remark 1 states that $b$ should satisfy $b(0) = 0$ and $b(1) = -1$ to
  make the lifted boundary conditions $w_x(t, 0) = 0$ and $w(t, 1) = 0$ homogeneous. Because
  $w_x(t, 0) = z_x(t, 0) + b'(0) u(t)$ with $z_x(t, 0) = 0$, homogeneity at $x = 0$ for nonzero
  control inputs requires the Neumann condition $b'(0) = 0$ rather than $b(0) = 0$ (as satisfied
  by the concrete choice $b(x) = -x^2$ used in Section 5). This statement discrepancy is
  witnessed by `counterexample_remark_b_conditions` using $b(x) = -x$ and repaired in
  `isHomogeneousLiftedSol_liftedState`.
-/

public section

namespace Papers.arxiv_2511_11997

open MeasureTheory Set intervalIntegral
open scoped Real Interval Matrix

/-! ### Hilbert space $L^2(0, 1)$ -/

/-- Lebesgue measure restricted to the closed unit interval $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Icc 0 1) := by rfl

/-- The restricted Lebesgue measure on $[0, 1]$ is finite. -/
instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]; exact isFiniteMeasure_restrict.2 (by simp)

/-- The real Hilbert space $L^2(0, 1)$ of square-integrable functions on $[0, 1]$. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 unitIntervalMeasure

/-- The $L^2(0, 1)$ inner product of two square-integrable functions agrees with their interval
integral $\int_0^1 f(x) g(x)\,dx$. -/
theorem inner_toLp_unitIntervalMeasure {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    @inner ℝ L2UnitInterval _ (hf.toLp f) (hg.toLp g) = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def]
  have hae : (fun x ↦ @inner ℝ ℝ _ (hf.toLp f x) (hg.toLp g x)) =ᵐ[unitIntervalMeasure]
      fun x ↦ f x * g x := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm]
  rw [integral_congr_ae hae, unitIntervalMeasure_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-! ### Sturm–Liouville operator and formal self-adjointness -/

/-- The Sturm–Liouville differential expression $\mathcal{A}f(x) = -(p(x) f'(x))'$. -/
noncomputable def sturmLiouvilleOp (p f : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ -deriv (fun y ↦ p y * deriv f y) x

theorem sturmLiouvilleOp_def (p f : ℝ → ℝ) :
    sturmLiouvilleOp p f = fun x ↦ -deriv (fun y ↦ p y * deriv f y) x := by rfl

@[simp, grind =]
theorem sturmLiouvilleOp_apply (p f : ℝ → ℝ) (x : ℝ) :
    sturmLiouvilleOp p f x = -deriv (fun y ↦ p y * deriv f y) x := by rfl

/-- Separated homogeneous Sturm–Liouville domain predicate on $C^2$ functions:
$\cos\theta_0\,f(0) - \sin\theta_0\,f'(0) = 0$ and
$\cos\theta_1\,f(1) + \sin\theta_1\,f'(1) = 0$. -/
def InSturmLiouvilleDomain (θ₀ θ₁ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ Real.cos θ₀ * f 0 - Real.sin θ₀ * deriv f 0 = 0 ∧
    Real.cos θ₁ * f 1 + Real.sin θ₁ * deriv f 1 = 0

theorem inSturmLiouvilleDomain_def (θ₀ θ₁ : ℝ) (f : ℝ → ℝ) :
    InSturmLiouvilleDomain θ₀ θ₁ f = (ContDiff ℝ 2 f ∧
      Real.cos θ₀ * f 0 - Real.sin θ₀ * deriv f 0 = 0 ∧
      Real.cos θ₁ * f 1 + Real.sin θ₁ * deriv f 1 = 0) := by rfl

@[simp, grind =]
theorem inSturmLiouvilleDomain_iff {θ₀ θ₁ : ℝ} {f : ℝ → ℝ} :
    InSturmLiouvilleDomain θ₀ θ₁ f ↔ ContDiff ℝ 2 f ∧
      Real.cos θ₀ * f 0 - Real.sin θ₀ * deriv f 0 = 0 ∧
      Real.cos θ₁ * f 1 + Real.sin θ₁ * deriv f 1 = 0 := by rfl

private lemma memLp_unitIntervalMeasure_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 unitIntervalMeasure := by
  rw [unitIntervalMeasure_def, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact (hf.pow 2).integrableOn_Icc

/-- Every function in the Sturm–Liouville domain belongs to $L^2(0, 1)$. -/
theorem InSturmLiouvilleDomain.memLp_unitInterval {θ₀ θ₁ : ℝ} {f : ℝ → ℝ}
    (hf : InSturmLiouvilleDomain θ₀ θ₁ f) : MemLp f 2 unitIntervalMeasure := by
  exact memLp_unitIntervalMeasure_of_continuous hf.1.continuous

private lemma integral_sturmLiouvilleOp_mul {p f g : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x =
      -(p 1 * deriv f 1 * g 1 - p 0 * deriv f 0 * g 0) +
        ∫ x in (0 : ℝ)..1, p x * deriv f x * deriv g x := by
  have hpf' : ContDiff ℝ 1 (fun y ↦ p y * deriv f y) := hp.mul hf.deriv'
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt g (deriv g x) x := fun x _ ↦
    (hg.differentiable one_ne_zero x).hasDerivAt
  have hv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun y ↦ p y * deriv f y) (deriv (fun y ↦ p y * deriv f y) x) x := fun x _ ↦
    (hpf'.differentiable one_ne_zero x).hasDerivAt
  have hu' : IntervalIntegrable (deriv g) volume 0 1 :=
    hg.continuous_deriv_one.intervalIntegrable 0 1
  have hv' : IntervalIntegrable (deriv (fun y ↦ p y * deriv f y)) volume 0 1 :=
    hpf'.continuous_deriv_one.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hrew : (∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x) =
      -∫ x in (0 : ℝ)..1, g x * deriv (fun y ↦ p y * deriv f y) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [mul_comm]
  rw [hrew, hibp]
  have hint_eq : (∫ x in (0 : ℝ)..1, deriv g x * (p x * deriv f x)) =
      ∫ x in (0 : ℝ)..1, p x * deriv f x * deriv g x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  linarith [hint_eq]

private lemma wronskian_eq_zero_of_bc {θ a a' b b' : ℝ}
    (ha : Real.cos θ * a - Real.sin θ * a' = 0)
    (hb : Real.cos θ * b - Real.sin θ * b' = 0) :
    a * b' - a' * b = 0 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination
    -(a * b' - a' * b) * hcs + (Real.sin θ * b + Real.cos θ * b') * ha -
      (Real.sin θ * a + Real.cos θ * a') * hb

/-- Formal self-adjointness of the Sturm–Liouville operator under separated homogeneous boundary
conditions: $\int_0^1 (\mathcal{A}f)(x) g(x)\,dx = \int_0^1 f(x) (\mathcal{A}g)(x)\,dx$. -/
theorem sturmLiouvilleOp_integral_symm {p f g : ℝ → ℝ} {θ₀ θ₁ : ℝ}
    (hp : ContDiff ℝ 1 p) (hf : InSturmLiouvilleDomain θ₀ θ₁ f)
    (hg : InSturmLiouvilleDomain θ₀ θ₁ g) :
    ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x =
      ∫ x in (0 : ℝ)..1, f x * sturmLiouvilleOp p g x := by
  have hfg := integral_sturmLiouvilleOp_mul hp hf.1 (hg.1.of_le one_le_two)
  have hgf := integral_sturmLiouvilleOp_mul hp hg.1 (hf.1.of_le one_le_two)
  have hcomm_rhs : (∫ x in (0 : ℝ)..1, f x * sturmLiouvilleOp p g x) =
      ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p g x * f x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hcomm_mid : (∫ x in (0 : ℝ)..1, p x * deriv f x * deriv g x) =
      ∫ x in (0 : ℝ)..1, p x * deriv g x * deriv f x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hw0 : f 0 * deriv g 0 - deriv f 0 * g 0 = 0 :=
    wronskian_eq_zero_of_bc hf.2.1 hg.2.1
  have hw1 : f 1 * deriv g 1 - deriv f 1 * g 1 = 0 := by
    have h := wronskian_eq_zero_of_bc (θ := θ₁) (a := f 1) (a' := -deriv f 1)
      (b := g 1) (b' := -deriv g 1) (by linarith [hf.2.2]) (by linarith [hg.2.2])
    linarith
  rw [hcomm_rhs, hfg, hgf, hcomm_mid]
  linear_combination p 1 * hw1 - p 0 * hw0

/-- Eigenfunctions of a Sturm–Liouville operator corresponding to distinct eigenvalues are
orthogonal on $[0, 1]$. -/
theorem sturmLiouvilleOp_eigenfun_orthogonal {p f g : ℝ → ℝ} {θ₀ θ₁ lam₁ lam₂ : ℝ}
    (hp : ContDiff ℝ 1 p) (hf : InSturmLiouvilleDomain θ₀ θ₁ f)
    (hg : InSturmLiouvilleDomain θ₀ θ₁ g)
    (heigf : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p f x = lam₁ * f x)
    (heigg : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p g x = lam₂ * g x)
    (hne : lam₁ ≠ lam₂) :
    ∫ x in (0 : ℝ)..1, f x * g x = 0 := by
  have hsym := sturmLiouvilleOp_integral_symm hp hf hg
  have hlhs : (∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * g x) =
      lam₁ * ∫ x in (0 : ℝ)..1, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heigf x hx, mul_assoc]
  have hrhs : (∫ x in (0 : ℝ)..1, f x * sturmLiouvilleOp p g x) =
      lam₂ * ∫ x in (0 : ℝ)..1, f x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heigg x hx]
    ring
  have hsub : (lam₁ - lam₂) * ∫ x in (0 : ℝ)..1, f x * g x = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-! ### Reaction–diffusion PDE and boundary lifting -/

/-- Classical solution predicate for the reaction–diffusion boundary control PDE
$z_t(t, x) = (p(x) z_x(t, x))_x + q_c z(t, x)$ on $t \ge 0$, $x \in [0, 1]$ with Neumann
boundary condition $z_x(t, 0) = 0$ and Dirichlet boundary control $z(t, 1) = u(t)$. -/
def IsReactionDiffusionSol (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ContDiff ℝ 2 (z t) ∧ deriv (z t) 0 = 0 ∧ z t 1 = u t ∧
    ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ z s x)
      (deriv (fun y ↦ p y * deriv (z t) y) x + qc * z t x) t

theorem isReactionDiffusionSol_def (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsReactionDiffusionSol p qc z u = (∀ t ≥ 0, ContDiff ℝ 2 (z t) ∧ deriv (z t) 0 = 0 ∧
      z t 1 = u t ∧ ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ z s x)
        (deriv (fun y ↦ p y * deriv (z t) y) x + qc * z t x) t) := by rfl

@[simp, grind =]
theorem isReactionDiffusionSol_iff {p : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsReactionDiffusionSol p qc z u ↔ ∀ t ≥ 0, ContDiff ℝ 2 (z t) ∧ deriv (z t) 0 = 0 ∧
      z t 1 = u t ∧ ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ z s x)
        (deriv (fun y ↦ p y * deriv (z t) y) x + qc * z t x) t := by rfl

/-- Boundary-lifted state $w(t, x) = z(t, x) + b(x) u(t)$. -/
def liftedState (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x ↦ z t x + b x * u t

theorem liftedState_def (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) :
    liftedState z b u = fun t x ↦ z t x + b x * u t := by rfl

@[simp, grind =]
theorem liftedState_apply (z : ℝ → ℝ → ℝ) (b u : ℝ → ℝ) (t x : ℝ) :
    liftedState z b u t x = z t x + b x * u t := by rfl

/-- Spatial forcing profile $a(x) = -(p(x) b'(x))' - q_c b(x)$ induced by the lifting profile
$b$. -/
noncomputable def liftingForcing (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ -deriv (fun y ↦ p y * deriv b y) x - qc * b x

theorem liftingForcing_def (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) :
    liftingForcing p qc b = fun x ↦ -deriv (fun y ↦ p y * deriv b y) x - qc * b x := by rfl

@[simp, grind =]
theorem liftingForcing_apply (p : ℝ → ℝ) (qc : ℝ) (b : ℝ → ℝ) (x : ℝ) :
    liftingForcing p qc b x = -deriv (fun y ↦ p y * deriv b y) x - qc * b x := by rfl

/-- Classical solution predicate for the lifted reaction–diffusion PDE with homogeneous boundary
conditions $w_x(t, 0) = 0$, $w(t, 1) = 0$ and distributed control inputs
$a(x) u(t) + b(x) u'(t)$. -/
def IsHomogeneousLiftedSol (p : ℝ → ℝ) (qc : ℝ) (a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (u u' : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ContDiff ℝ 2 (w t) ∧ deriv (w t) 0 = 0 ∧ w t 1 = 0 ∧
    ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ w s x)
      (deriv (fun y ↦ p y * deriv (w t) y) x + qc * w t x + a x * u t + b x * u' t) t

theorem isHomogeneousLiftedSol_def (p : ℝ → ℝ) (qc : ℝ) (a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (u u' : ℝ → ℝ) :
    IsHomogeneousLiftedSol p qc a b w u u' = (∀ t ≥ 0, ContDiff ℝ 2 (w t) ∧ deriv (w t) 0 = 0 ∧
      w t 1 = 0 ∧ ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ w s x)
        (deriv (fun y ↦ p y * deriv (w t) y) x + qc * w t x + a x * u t + b x * u' t) t) := by rfl

@[simp, grind =]
theorem isHomogeneousLiftedSol_iff {p : ℝ → ℝ} {qc : ℝ} {a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {u u' : ℝ → ℝ} :
    IsHomogeneousLiftedSol p qc a b w u u' ↔ ∀ t ≥ 0, ContDiff ℝ 2 (w t) ∧ deriv (w t) 0 = 0 ∧
      w t 1 = 0 ∧ ∀ x ∈ Icc 0 1, HasDerivAt (fun s ↦ w s x)
        (deriv (fun y ↦ p y * deriv (w t) y) x + qc * w t x + a x * u t + b x * u' t) t := by rfl

/-- Smooth counterexample showing that the literal conditions $b(0) = 0$ and $b(1) = -1$ do not
ensure homogeneous Neumann boundary conditions $w_x(t, 0) = 0$ for the lifted state
$w(t, x) = z(t, x) + b(x) u(t)$: with $p \equiv 1$, $q_c = 0$, $z \equiv 1$, $u \equiv 1$, and
$b(x) = -x$, one obtains $w_x(0, 0) = -1 \ne 0$. -/
theorem counterexample_remark_b_conditions :
    ∃ (p : ℝ → ℝ) (qc : ℝ) (z : ℝ → ℝ → ℝ) (u u' b : ℝ → ℝ),
      ContDiff ℝ 1 p ∧ (∀ x, 0 < p x) ∧ (∀ t, HasDerivAt u (u' t) t) ∧
      IsReactionDiffusionSol p qc z u ∧ ContDiff ℝ 2 b ∧ b 0 = 0 ∧ b 1 = -1 ∧
      deriv (liftedState z b u 0) 0 = -1 ∧
      ¬ IsHomogeneousLiftedSol p qc (liftingForcing p qc b) b (liftedState z b u) u u' := by
  have hderiv : deriv (liftedState (fun _ _ ↦ 1) (fun x ↦ -x) (fun _ ↦ 1) 0) 0 = -1 := by
    have hd : HasDerivAt (liftedState (fun _ _ ↦ 1) (fun x ↦ -x) (fun _ ↦ 1) 0) (-1) 0 := by
      rw [liftedState_def]
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).neg.mul_const (1 : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  refine ⟨fun _ ↦ 1, 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun x ↦ -x,
    contDiff_const, fun _ ↦ zero_lt_one, fun t ↦ hasDerivAt_const t 1, ?_,
    contDiff_id.neg, by norm_num, by norm_num, hderiv,
    fun hsol ↦ by linarith [(hsol 0 le_rfl).2.1]⟩
  intro t _
  refine ⟨contDiff_const, deriv_const 0 1, rfl, fun x _ ↦ ?_⟩
  have hzero : deriv (fun y : ℝ ↦ (1 : ℝ) * deriv (fun _ : ℝ ↦ (1 : ℝ)) y) x + 0 * 1 = 0 := by
    simp
  rw [hzero]
  exact hasDerivAt_const t 1

/-- Sharp boundary-lifting theorem: if $p \in C^1$, $b \in C^2$ satisfies $b'(0) = 0$ and
$b(1) = -1$, and $u$ has derivative $u'$ on $[0, \infty)$, then $w(t, x) = z(t, x) + b(x) u(t)$
transforms any classical solution of the boundary-actuated reaction–diffusion PDE into a
classical solution of the homogeneous-boundary PDE with forcing $a(x) u(t) + b(x) u'(t)$. -/
theorem isHomogeneousLiftedSol_liftedState {p b u u' : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 2 b) (hb0 : deriv b 0 = 0) (hb1 : b 1 = -1)
    (hu : ∀ t ≥ 0, HasDerivAt u (u' t) t) (hz : IsReactionDiffusionSol p qc z u) :
    IsHomogeneousLiftedSol p qc (liftingForcing p qc b) b (liftedState z b u) u u' := by
  intro t ht
  obtain ⟨hzt, hz0, hz1, hzpde⟩ := hz t ht
  have hw_cd : ContDiff ℝ 2 (liftedState z b u t) := hzt.add (hb.mul contDiff_const)
  have hwt_deriv :
      ∀ y : ℝ, deriv (liftedState z b u t) y = deriv (z t) y + deriv b y * u t := by
    intro y
    have h1 := ((hzt.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
    have h2 := (((hb.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt).mul_const (u t)
    exact (h1.add h2).deriv
  refine ⟨hw_cd, ?_, ?_, ?_⟩
  · rw [hwt_deriv 0, hz0, hb0, zero_mul, add_zero]
  · simp [hz1, hb1]
  · intro x hx
    have htime := (hzpde x hx).add ((hu t ht).const_mul (b x))
    have hpz_diff : DifferentiableAt ℝ (fun y ↦ p y * deriv (z t) y) x :=
      ((hp.mul hzt.deriv').differentiable one_ne_zero) x
    have hpb_diff : DifferentiableAt ℝ (fun y ↦ p y * deriv b y) x :=
      ((hp.mul hb.deriv').differentiable one_ne_zero) x
    have hpw_eq : (fun y ↦ p y * deriv (liftedState z b u t) y) =
        fun y ↦ p y * deriv (z t) y + (p y * deriv b y) * u t := by
      ext y
      rw [hwt_deriv y]
      ring
    have hpw_deriv : deriv (fun y ↦ p y * deriv (liftedState z b u t) y) x =
        deriv (fun y ↦ p y * deriv (z t) y) x + deriv (fun y ↦ p y * deriv b y) x * u t := by
      rw [hpw_eq]
      exact ((hpz_diff.hasDerivAt).add ((hpb_diff.hasDerivAt).mul_const (u t))).deriv
    refine htime.congr_deriv ?_
    rw [hpw_deriv, liftedState_apply, liftingForcing_apply]
    ring

/-! ### System operator, modal ODEs, boundary actuation formula, and truncation -/

/-- Domain predicate for the lifted reaction–diffusion Sturm–Liouville system operator:
$C^2$ functions satisfying $f'(0) = 0$ and $f(1) = 0$. -/
def InSystemDomain (f : ℝ → ℝ) : Prop := ContDiff ℝ 2 f ∧ deriv f 0 = 0 ∧ f 1 = 0

theorem inSystemDomain_def (f : ℝ → ℝ) :
    InSystemDomain f = (ContDiff ℝ 2 f ∧ deriv f 0 = 0 ∧ f 1 = 0) := by rfl

@[simp, grind =]
theorem inSystemDomain_iff {f : ℝ → ℝ} :
    InSystemDomain f ↔ ContDiff ℝ 2 f ∧ deriv f 0 = 0 ∧ f 1 = 0 := by rfl

/-- Every function in the Neumann–Dirichlet system domain belongs to $L^2(0, 1)$. -/
theorem InSystemDomain.memLp_unitInterval {f : ℝ → ℝ} (hf : InSystemDomain f) :
    MemLp f 2 unitIntervalMeasure := by
  exact memLp_unitIntervalMeasure_of_continuous hf.1.continuous

/-- The Neumann–Dirichlet system domain coincides with `InSturmLiouvilleDomain (π / 2) 0`. -/
theorem inSystemDomain_iff_inSturmLiouvilleDomain {f : ℝ → ℝ} :
    InSystemDomain f ↔ InSturmLiouvilleDomain (Real.pi / 2) 0 f := by
  simp only [inSystemDomain_iff, inSturmLiouvilleDomain_iff, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_mul, one_mul, zero_sub, add_zero,
    neg_eq_zero]

/-- Quadratic form identity for the Sturm–Liouville operator on the Neumann–Dirichlet domain:
$\int_0^1 (\mathcal{A}f)(x) f(x)\,dx = \int_0^1 p(x) f'(x)^2\,dx$. -/
theorem sturmLiouvilleOp_quadForm_eq {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hf : InSystemDomain f) :
    ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * f x =
      ∫ x in (0 : ℝ)..1, p x * (deriv f x) ^ 2 := by
  have hibp := integral_sturmLiouvilleOp_mul hp hf.1 (hf.1.of_le one_le_two)
  rw [hf.2.1, hf.2.2] at hibp
  have hint : (∫ x in (0 : ℝ)..1, p x * deriv f x * deriv f x) =
      ∫ x in (0 : ℝ)..1, p x * (deriv f x) ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  linarith [hibp, hint]

/-- Nonnegativity of the Sturm–Liouville quadratic form when $p(x) \ge 0$ on $[0, 1]$. -/
theorem sturmLiouvilleOp_quadForm_nonneg {p f : ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hp_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ p x) (hf : InSystemDomain f) :
    0 ≤ ∫ x in (0 : ℝ)..1, sturmLiouvilleOp p f x * f x := by
  rw [sturmLiouvilleOp_quadForm_eq hp hf]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hp_nonneg x hx) (sq_nonneg _)

/-- Spatial projection of the lifted reaction–diffusion right-hand side onto a system
eigenfunction $\Phi \in D(\mathcal{A})$ satisfying $\mathcal{A}\Phi = \lambda\Phi$ on $[0, 1]$:
formal self-adjointness reduces the diffusion term to $-\lambda\langle w, \Phi\rangle$. -/
theorem integral_liftedPdeRhs_mul_eigenfun {p wt Φ a b : ℝ → ℝ} {lam qc ut u't : ℝ}
    (hp : ContDiff ℝ 1 p) (hw : InSystemDomain wt) (hΦ : InSystemDomain Φ)
    (heig : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p Φ x = lam * Φ x)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1,
        (deriv (fun y ↦ p y * deriv wt y) x + qc * wt x + a x * ut + b x * u't) * Φ x =
      (-lam + qc) * (∫ x in (0 : ℝ)..1, wt x * Φ x) +
        (∫ x in (0 : ℝ)..1, a x * Φ x) * ut + (∫ x in (0 : ℝ)..1, b x * Φ x) * u't := by
  have hint1 : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ p y * deriv wt y) x * Φ x) volume 0 1 :=
    (((hp.mul hw.1.deriv').continuous_deriv_one).mul hΦ.1.continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x ↦ qc * wt x * Φ x) volume 0 1 :=
    ((continuous_const.mul hw.1.continuous).mul hΦ.1.continuous).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun x ↦ a x * ut * Φ x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (ha.mul continuousOn_const).mul hΦ.1.continuous.continuousOn
  have hint4 : IntervalIntegrable (fun x ↦ b x * u't * Φ x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (hb.mul continuousOn_const).mul hΦ.1.continuous.continuousOn
  have hsplit :
      (∫ x in (0 : ℝ)..1,
        (deriv (fun y ↦ p y * deriv wt y) x + qc * wt x + a x * ut + b x * u't) * Φ x) =
      (∫ x in (0 : ℝ)..1, deriv (fun y ↦ p y * deriv wt y) x * Φ x) +
        (∫ x in (0 : ℝ)..1, qc * wt x * Φ x) +
        (∫ x in (0 : ℝ)..1, a x * ut * Φ x) +
        (∫ x in (0 : ℝ)..1, b x * u't * Φ x) := by
    have hpt :
        (fun x ↦
          (deriv (fun y ↦ p y * deriv wt y) x + qc * wt x + a x * ut + b x * u't) * Φ x) =
        fun x ↦ deriv (fun y ↦ p y * deriv wt y) x * Φ x + qc * wt x * Φ x +
          a x * ut * Φ x + b x * u't * Φ x := by
      ext x; ring
    rw [hpt, intervalIntegral.integral_add ((hint1.add hint2).add hint3) hint4,
      intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
  have hsl : (∫ x in (0 : ℝ)..1, deriv (fun y ↦ p y * deriv wt y) x * Φ x) =
      -lam * ∫ x in (0 : ℝ)..1, wt x * Φ x := by
    have hneg : (∫ x in (0 : ℝ)..1, deriv (fun y ↦ p y * deriv wt y) x * Φ x) =
        -∫ x in (0 : ℝ)..1, sturmLiouvilleOp p wt x * Φ x := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [sturmLiouvilleOp_apply]
    rw [hneg, sturmLiouvilleOp_integral_symm hp
      (inSystemDomain_iff_inSturmLiouvilleDomain.mp hw)
      (inSystemDomain_iff_inSturmLiouvilleDomain.mp hΦ)]
    have heig_int : (∫ x in (0 : ℝ)..1, wt x * sturmLiouvilleOp p Φ x) =
        lam * ∫ x in (0 : ℝ)..1, wt x * Φ x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [heig x hx]; ring
    linarith [heig_int]
  have hqc : (∫ x in (0 : ℝ)..1, qc * wt x * Φ x) = qc * ∫ x in (0 : ℝ)..1, wt x * Φ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have ha_int : (∫ x in (0 : ℝ)..1, a x * ut * Φ x) =
      (∫ x in (0 : ℝ)..1, a x * Φ x) * ut := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hb_int : (∫ x in (0 : ℝ)..1, b x * u't * Φ x) =
      (∫ x in (0 : ℝ)..1, b x * Φ x) * u't := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsplit, hsl, hqc, ha_int, hb_int]
  ring

/-- Lifted modal ODE: if $w$ is a classical $C^{1,2}$ solution of the homogeneous-boundary lifted
PDE on $[0, \infty) \times [0, 1]$, then for every $t > 0$,
$w_n(t) = \int_0^1 w(t, x) \Phi(x)\,dx$ satisfies
$\dot w_n(t) = (-\lambda + q_c) w_n(t) + a_n u(t) + b_n u'(t)$. -/
theorem hasDerivAt_liftedModalCoeff {p a b Φ u u' : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hw : IsHomogeneousLiftedSol p qc a b w u u')
    (hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      deriv (fun y ↦ p y * deriv (w q.1) y) q.2 + qc * w q.1 q.2 + a q.2 * u q.1 +
        b q.2 * u' q.1) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ)
    (heig : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p Φ x = lam * Φ x)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, w s x * Φ x)
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, w t x * Φ x) +
        (∫ x in (0 : ℝ)..1, a x * Φ x) * u t + (∫ x in (0 : ℝ)..1, b x * Φ x) * u' t) t := by
  let ε : ℝ := t / 2
  have hε : 0 < ε := half_pos ht
  have hball_icc : ∀ s ∈ Metric.ball t ε, s ∈ Icc (t / 2) (3 * t / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have habs := abs_lt.mp hs
    have hε_eq : ε = t / 2 := rfl
    rw [hε_eq] at habs
    exact ⟨by linarith, by linarith⟩
  have hball_nonneg : ∀ s ∈ Metric.ball t ε, 0 ≤ s := fun s hs ↦
    le_trans (by linarith) (hball_icc s hs).1
  let F : ℝ → ℝ → ℝ := fun s x ↦ w s x * Φ x
  let rhs : ℝ → ℝ → ℝ := fun s x ↦
    deriv (fun y ↦ p y * deriv (w s) y) x + qc * w s x + a x * u s + b x * u' s
  let F' : ℝ → ℝ → ℝ := fun s x ↦ rhs s x * Φ x
  let K : Set (ℝ × ℝ) := Icc (t / 2) (3 * t / 2) ×ˢ Icc 0 1
  have hK_sub : K ⊆ Ici 0 ×ˢ Icc 0 1 :=
    Set.prod_mono (fun s hs ↦ le_trans (by linarith) hs.1) Subset.rfl
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF'norm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ‖F' q.1 q.2‖) K :=
    ((hw_cont.mono hK_sub).mul (hΦ.1.continuous.comp continuous_snd).continuousOn).norm
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hF'norm_cont).bddAbove
  have hF_meas : ∀ᶠ s in nhds t, AEStronglyMeasurable (F s) (volume.restrict (Ι 0 1)) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds t hε) fun s hs ↦
      ((hw s (hball_nonneg s hs)).1.continuous.mul hΦ.1.continuous).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t) volume 0 1 :=
    ((hw t ht.le).1.continuous.mul hΦ.1.continuous).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Ι 0 1)) := by
    have hwt_cd := (hw t ht.le).1
    have hrhs_cont : ContinuousOn (rhs t) (Icc 0 1) :=
      (((hp.mul hwt_cd.deriv').continuous_deriv_one.continuousOn.add
        (continuousOn_const.mul hwt_cd.continuous.continuousOn)).add
        (ha.mul continuousOn_const)).add (hb.mul continuousOn_const)
    have hcont_uIoc : ContinuousOn (F' t) (Ι 0 1) :=
      (hrhs_cont.mul hΦ.1.continuous.continuousOn).mono
        (by rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc)
    exact hcont_uIoc.aestronglyMeasurable measurableSet_uIoc
  have hx_icc : ∀ {x : ℝ}, x ∈ Ι 0 1 → x ∈ Icc 0 1 := fun hx ↦ by
    rw [← uIcc_of_le zero_le_one]
    exact uIoc_subset_uIcc hx
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι 0 1 → ∀ s ∈ Metric.ball t ε, ‖F' s x‖ ≤ M :=
    Filter.Eventually.of_forall fun x hx s hs ↦
      hM ⟨(s, x), ⟨hball_icc s hs, hx_icc hx⟩, rfl⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι 0 1 →
      ∀ s ∈ Metric.ball t ε, HasDerivAt (fun r ↦ F r x) (F' s x) s :=
    Filter.Eventually.of_forall fun x hx s hs ↦
      ((hw s (hball_nonneg s hs)).2.2.2 x (hx_icc hx)).mul_const (Φ x)
  have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε) hF_meas hF_int hF'_meas h_bound
    (intervalIntegrable_const (c := M)) h_diff).2
  have hwt := hw t ht.le
  exact hder.congr_deriv
    (integral_liftedPdeRhs_mul_eigenfun hp ⟨hwt.1, hwt.2.1, hwt.2.2.1⟩ hΦ heig ha hb)

/-- Modal boundary-actuation coefficient $\beta_n = (-\lambda_n + q_c) b_n + a_n$. -/
def modalControlCoeff (lam qc bn an : ℝ) : ℝ := (-lam + qc) * bn + an

theorem modalControlCoeff_def :
    modalControlCoeff = fun lam qc bn an ↦ (-lam + qc) * bn + an := by rfl

@[simp, grind =]
theorem modalControlCoeff_apply (lam qc bn an : ℝ) :
    modalControlCoeff lam qc bn an = (-lam + qc) * bn + an := by rfl

/-- Boundary evaluation formula for the modal control effectiveness coefficient: for any
eigenfunction $\Phi \in D(\mathcal{A})$ with $\mathcal{A}\Phi = \lambda\Phi$ on $[0, 1]$ and any
lifting profile $b \in C^2$ satisfying $b'(0) = 0$ and $b(1) = -1$, the modal coefficient equals
$-p(1)\Phi'(1)$, independent of the interior choice of $b$ and of $q_c$. -/
theorem modalControlCoeff_eq_boundary {p b Φ : ℝ → ℝ} {lam qc : ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 2 b) (hb0 : deriv b 0 = 0) (hb1 : b 1 = -1)
    (hΦ : InSystemDomain Φ) (heig : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p Φ x = lam * Φ x) :
    modalControlCoeff lam qc (∫ x in (0 : ℝ)..1, b x * Φ x)
      (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * Φ x) = -p 1 * deriv Φ 1 := by
  have hibp1 := integral_sturmLiouvilleOp_mul hp hb (hΦ.1.of_le one_le_two)
  have hibp2 := integral_sturmLiouvilleOp_mul hp hΦ.1 (hb.of_le one_le_two)
  rw [hb0, hΦ.2.2] at hibp1
  rw [hb1, hΦ.2.1] at hibp2
  have hmid : (∫ x in (0 : ℝ)..1, p x * deriv b x * deriv Φ x) =
      ∫ x in (0 : ℝ)..1, p x * deriv Φ x * deriv b x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have heig_int : (∫ x in (0 : ℝ)..1, sturmLiouvilleOp p Φ x * b x) =
      lam * ∫ x in (0 : ℝ)..1, b x * Φ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [heig x hx]
    ring
  have hint_slb : IntervalIntegrable (fun x ↦ sturmLiouvilleOp p b x * Φ x) volume 0 1 :=
    (((hp.mul hb.deriv').continuous_deriv_one.neg).mul hΦ.1.continuous).intervalIntegrable 0 1
  have hint_qcb : IntervalIntegrable (fun x ↦ qc * (b x * Φ x)) volume 0 1 :=
    (continuous_const.mul (hb.continuous.mul hΦ.1.continuous)).intervalIntegrable 0 1
  have han : (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * Φ x) =
      (∫ x in (0 : ℝ)..1, sturmLiouvilleOp p b x * Φ x) -
        qc * ∫ x in (0 : ℝ)..1, b x * Φ x := by
    have hpt : (fun x ↦ liftingForcing p qc b x * Φ x) =
        fun x ↦ sturmLiouvilleOp p b x * Φ x - qc * (b x * Φ x) := by
      ext x
      simp [liftingForcing_apply, sturmLiouvilleOp_apply]
      ring
    rw [hpt, intervalIntegral.integral_sub hint_slb hint_qcb, intervalIntegral.integral_const_mul]
  rw [modalControlCoeff_apply, han]
  linarith [hibp1, hibp2, hmid, heig_int]

private lemma liftedState_pdeRhs_eq {p b u u' : ℝ → ℝ} {qc : ℝ} {z : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 2 b) {s : ℝ} (hzs : ContDiff ℝ 2 (z s)) (x : ℝ) :
    deriv (fun y ↦ p y * deriv (liftedState z b u s) y) x + qc * liftedState z b u s x +
        liftingForcing p qc b x * u s + b x * u' s =
      (deriv (fun y ↦ p y * deriv (z s) y) x + qc * z s x) + b x * u' s := by
  have hwt_deriv :
      ∀ y : ℝ, deriv (liftedState z b u s) y = deriv (z s) y + deriv b y * u s := fun y ↦ by
    have h1 := ((hzs.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
    have h2 := (((hb.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt).mul_const (u s)
    exact (h1.add h2).deriv
  have hpz_diff : DifferentiableAt ℝ (fun y ↦ p y * deriv (z s) y) x :=
    ((hp.mul hzs.deriv').differentiable one_ne_zero) x
  have hpb_diff : DifferentiableAt ℝ (fun y ↦ p y * deriv b y) x :=
    ((hp.mul hb.deriv').differentiable one_ne_zero) x
  have hpw_eq : (fun y ↦ p y * deriv (liftedState z b u s) y) =
      fun y ↦ p y * deriv (z s) y + (p y * deriv b y) * u s := by
    ext y; rw [hwt_deriv y]; ring
  have hpw_deriv : deriv (fun y ↦ p y * deriv (liftedState z b u s) y) x =
      deriv (fun y ↦ p y * deriv (z s) y) x + deriv (fun y ↦ p y * deriv b y) x * u s := by
    rw [hpw_eq]
    exact ((hpz_diff.hasDerivAt).add ((hpb_diff.hasDerivAt).mul_const (u s))).deriv
  rw [hpw_deriv, liftedState_apply, liftingForcing_apply]
  ring

/-- Inverse-lifting modal ODE: if $z$ is a classical $C^{1,2}$ solution of the reaction–diffusion
boundary control PDE with $u \in C^1([0, \infty))$ and lifting profile $b \in C^2$ satisfying
$b'(0) = 0$ and $b(1) = -1$, then for every $t > 0$ and eigenfunction $\Phi \in D(\mathcal{A})$
with eigenvalue $\lambda$, $z_n(t) = \int_0^1 z(t, x)\Phi(x)\,dx$ satisfies
$\dot z_n(t) = (-\lambda + q_c) z_n(t) + \beta_n u(t)$, where
$\beta_n = \mathrm{modalControlCoeff}\;\lambda\;q_c\;\langle b, \Phi\rangle\;\langle a, \Phi\rangle
= -p(1)\Phi'(1)$. -/
theorem hasDerivAt_modalCoeff_of_lifted {p b Φ u u' : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p) (hb : ContDiff ℝ 2 b) (hb0 : deriv b 0 = 0) (hb1 : b 1 = -1)
    (hu : ∀ s ≥ 0, HasDerivAt u (u' s) s) (hu' : ContinuousOn u' (Ici 0))
    (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      deriv (fun y ↦ p y * deriv (z q.1) y) q.2 + qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ)
    (heig : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p Φ x = lam * Φ x) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * Φ x)
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * Φ x) +
        modalControlCoeff lam qc (∫ x in (0 : ℝ)..1, b x * Φ x)
          (∫ x in (0 : ℝ)..1, liftingForcing p qc b x * Φ x) * u t) t := by
  let w := liftedState z b u
  let a := liftingForcing p qc b
  have hw : IsHomogeneousLiftedSol p qc a b w u u' :=
    isHomogeneousLiftedSol_liftedState hp hb hb0 hb1 hu hz
  have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      deriv (fun y ↦ p y * deriv (w q.1) y) q.2 + qc * w q.1 q.2 + a q.2 * u q.1 +
        b q.2 * u' q.1) (Ici 0 ×ˢ Icc 0 1) := by
    have hsum_cont : ContinuousOn (fun q : ℝ × ℝ ↦
        (deriv (fun y ↦ p y * deriv (z q.1) y) q.2 + qc * z q.1 q.2) + b q.2 * u' q.1)
        (Ici 0 ×ˢ Icc 0 1) :=
      hz_cont.add ((hb.continuous.comp continuous_snd).continuousOn.mul
        (hu'.comp continuous_fst.continuousOn (fun _ hq ↦ hq.1)))
    refine hsum_cont.congr fun q hq ↦ ?_
    exact liftedState_pdeRhs_eq hp hb (hz q.1 hq.1).1 q.2
  have ha_cont : ContinuousOn a (Icc 0 1) :=
    (((hp.mul hb.deriv').continuous_deriv_one.neg).sub
      (continuous_const.mul hb.continuous)).continuousOn
  have hw_der := hasDerivAt_liftedModalCoeff hp hw hw_cont ht hΦ heig ha_cont
    hb.continuous.continuousOn
  have hsub_der : HasDerivAt
      (fun s ↦ (∫ x in (0 : ℝ)..1, w s x * Φ x) - (∫ x in (0 : ℝ)..1, b x * Φ x) * u s)
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * Φ x) +
        modalControlCoeff lam qc (∫ x in (0 : ℝ)..1, b x * Φ x)
          (∫ x in (0 : ℝ)..1, a x * Φ x) * u t) t := by
    have hdiff := hw_der.sub ((hu t ht.le).const_mul (∫ x in (0 : ℝ)..1, b x * Φ x))
    have hw_eq_t : (∫ x in (0 : ℝ)..1, w t x * Φ x) =
        (∫ x in (0 : ℝ)..1, z t x * Φ x) + (∫ x in (0 : ℝ)..1, b x * Φ x) * u t := by
      have hz_int : IntervalIntegrable (fun x ↦ z t x * Φ x) volume 0 1 :=
        ((hz t ht.le).1.continuous.mul hΦ.1.continuous).intervalIntegrable 0 1
      have hbu_int : IntervalIntegrable (fun x ↦ b x * u t * Φ x) volume 0 1 :=
        ((hb.continuous.mul continuous_const).mul hΦ.1.continuous).intervalIntegrable 0 1
      have hpt : (fun x ↦ w t x * Φ x) = fun x ↦ z t x * Φ x + b x * u t * Φ x := funext fun x ↦ by
        simp [w, liftedState_apply]; ring
      rw [hpt, intervalIntegral.integral_add hz_int hbu_int]
      have hconst : (∫ x in (0 : ℝ)..1, b x * u t * Φ x) =
          (∫ x in (0 : ℝ)..1, b x * Φ x) * u t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hconst]
    refine hdiff.congr_deriv ?_
    rw [hw_eq_t, modalControlCoeff_apply]
    ring
  have hev : (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * Φ x) =ᶠ[nhds t]
      fun s ↦ (∫ x in (0 : ℝ)..1, w s x * Φ x) - (∫ x in (0 : ℝ)..1, b x * Φ x) * u s := by
    refine Filter.Eventually.mono (Metric.ball_mem_nhds t (half_pos ht)) fun s hs ↦ ?_
    rw [Real.dist_eq] at hs
    have hs_nn : 0 ≤ s := by linarith [abs_lt.mp hs]
    have hz_int : IntervalIntegrable (fun x ↦ z s x * Φ x) volume 0 1 :=
      ((hz s hs_nn).1.continuous.mul hΦ.1.continuous).intervalIntegrable 0 1
    have hbu_int : IntervalIntegrable (fun x ↦ b x * u s * Φ x) volume 0 1 :=
      ((hb.continuous.mul continuous_const).mul hΦ.1.continuous).intervalIntegrable 0 1
    have hpt : (fun x ↦ w s x * Φ x) = fun x ↦ z s x * Φ x + b x * u s * Φ x := funext fun x ↦ by
      simp [w, liftedState_apply]; ring
    dsimp only
    rw [hpt, intervalIntegral.integral_add hz_int hbu_int]
    have hconst : (∫ x in (0 : ℝ)..1, b x * u s * Φ x) =
        (∫ x in (0 : ℝ)..1, b x * Φ x) * u s := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hconst]
    ring
  exact hsub_der.congr_of_eventuallyEq hev

/-- Boundary-evaluated modal ODE directly from `IsReactionDiffusionSol`: eliminating the lifting
profile $b$ via $b(x) = -x^2$ and `modalControlCoeff_eq_boundary` yields
$\dot z_n(t) = (-\lambda + q_c) z_n(t) - p(1)\Phi'(1)\,u(t)$. -/
theorem hasDerivAt_modalCoeff_of_isReactionDiffusionSol {p Φ u u' : ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {lam qc t : ℝ}
    (hp : ContDiff ℝ 1 p)
    (hu : ∀ s ≥ 0, HasDerivAt u (u' s) s) (hu' : ContinuousOn u' (Ici 0))
    (hz : IsReactionDiffusionSol p qc z u)
    (hz_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      deriv (fun y ↦ p y * deriv (z q.1) y) q.2 + qc * z q.1 q.2) (Ici 0 ×ˢ Icc 0 1))
    (ht : 0 < t) (hΦ : InSystemDomain Φ)
    (heig : ∀ x ∈ Icc 0 1, sturmLiouvilleOp p Φ x = lam * Φ x) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, z s x * Φ x)
      ((-lam + qc) * (∫ x in (0 : ℝ)..1, z t x * Φ x) + (-p 1 * deriv Φ 1) * u t) t := by
  let b : ℝ → ℝ := fun x ↦ -x ^ 2
  have hb : ContDiff ℝ 2 b := (contDiff_id.pow 2).neg
  have hb0 : deriv b 0 = 0 := by
    have h0 : HasDerivAt (fun x : ℝ ↦ -(x * x)) (-(1 * 0 + 0 * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).neg
    have hbeq : b = fun x : ℝ ↦ -(x * x) := funext fun x ↦ by simp [b, sq]
    rw [hbeq]
    exact h0.deriv.trans (by norm_num)
  have hb1 : b 1 = -1 := by norm_num [b]
  have hmod := hasDerivAt_modalCoeff_of_lifted hp hb hb0 hb1 hu hu' hz hz_cont ht hΦ heig
  rwa [modalControlCoeff_eq_boundary hp hb hb0 hb1 hΦ heig] at hmod

/-- Truncated $n_0 \times n_0$ diagonal modal state matrix
$A_{n_0} = \mathrm{diag}(-\lambda_0 + q_c, \dots, -\lambda_{n_0 - 1} + q_c)$. -/
def truncStateMatrix (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  Matrix.diagonal fun i ↦ -lam i.val + qc

theorem truncStateMatrix_def (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) :
    truncStateMatrix n₀ lam qc = Matrix.diagonal fun i ↦ -lam i.val + qc := by rfl

@[simp, grind =]
theorem truncStateMatrix_apply (n₀ : ℕ) (lam : ℕ → ℝ) (qc : ℝ) (i j : Fin n₀) :
    truncStateMatrix n₀ lam qc i j = if i = j then -lam i.val + qc else 0 := by
  rw [truncStateMatrix_def, Matrix.diagonal_apply]

/-- Truncated $n_0 \times 1$ modal input matrix
$B_{n_0} = [\beta_0, \dots, \beta_{n_0 - 1}]^{\mathsf{T}}$. -/
def truncInputMatrix (n₀ : ℕ) (β : ℕ → ℝ) : Matrix (Fin n₀) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ β i.val

theorem truncInputMatrix_def (n₀ : ℕ) (β : ℕ → ℝ) :
    truncInputMatrix n₀ β = Matrix.of fun i _ ↦ β i.val := by rfl

@[simp, grind =]
theorem truncInputMatrix_apply (n₀ : ℕ) (β : ℕ → ℝ) (i : Fin n₀) (j : Fin 1) :
    truncInputMatrix n₀ β i j = β i.val := by rfl

/-- Assembles the first $n_0$ scalar modal ODEs into the vector state-space ODE
$\dot Z_{n_0}(t) = A_{n_0} Z_{n_0}(t) + B_{n_0} u(t)$. -/
theorem hasDerivAt_truncModalVec {n₀ : ℕ} {lam β : ℕ → ℝ} {qc : ℝ} {z : ℕ → ℝ → ℝ}
    {u : ℝ → ℝ} {t : ℝ}
    (hz :
      ∀ i : Fin n₀, HasDerivAt (z i.val) ((-lam i.val + qc) * z i.val t + β i.val * u t) t) :
    HasDerivAt (fun s (i : Fin n₀) ↦ z i.val s)
      (truncStateMatrix n₀ lam qc *ᵥ (fun i ↦ z i.val t) +
        truncInputMatrix n₀ β *ᵥ (fun _ ↦ u t)) t := by
  rw [hasDerivAt_pi]
  intro i
  refine (hz i).congr_deriv ?_
  rw [Pi.add_apply, truncStateMatrix_def, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

end Papers.arxiv_2511_11997
