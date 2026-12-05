module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "A novel construction
   of Jacobi's elliptic functions from deformed Lie algebra", arXiv:2502.02604 (v1),
   https://arxiv.org/abs/2502.02604v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_02604.DeformedSo21
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differential Realization of Deformed $\mathfrak{so}(2, 1)$ and Jacobi Elliptic Functions

Formalization of Section 1 (vector field Lie brackets and elliptic integral inverses), Section 3
(coupled nonlinear ODEs, Jacobi elliptic coefficient functions, differential Casimir operator, and
$\kappa = 0$ trigonometric reduction), and Remark 1 of `arXiv:2502.02604v1`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2502_02604.vectorFieldOp`: first-order differential operator
  $(V_f g)(u) = f(u) g'(u)$ on $\mathbb{R}$.
- `Papers.arxiv_2502_02604.vectorFieldOp_commutator_apply`: Lie bracket formula
  $[V_{f_1}, V_{f_2}] = V_{f_1 f_2' - f_2 f_1'}$ on $C^2$ test functions.
- `Papers.arxiv_2502_02604.jacobiFieldCoeff`: coefficient triplet
  $f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$, $f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$,
  $f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$.
- `Papers.arxiv_2502_02604.jacobiFieldCoeff_ode_system`: coupled nonlinear ODE system Eq. (5).
- `Papers.arxiv_2502_02604.jacobiVectorField_lieBracket` and
  `Papers.arxiv_2502_02604.jacobiVectorField_rescaled_lieBracket`: commutation relations of the
  Jacobi vector fields and the rescaled realization matching Eq. (4).
- `Papers.arxiv_2502_02604.jacobiCasimirOp_apply`: evaluation of the differential Casimir
  $\mathcal{C}_T = V_1^2 - V_2^2 - (1 - \kappa^2) V_3^2$ on $C^2$ functions.

## Source correspondence

- `main.tex` lines 95–100: `vectorFieldOp`,
  `vectorFieldOp_commutator_apply`.
- `main.tex` lines 106–110, 196–197: `legendreF_jacobiAm_eq`.
- `main.tex` lines 183–198: `jacobiFieldCoeff`,
  `jacobiFieldCoeff_ode_system`, `jacobiFieldCoeff_quadratics`, `jacobiFieldCoeff_reduced_ode`,
  `jacobiVectorField_lieBracket`, `jacobiCasimirOp_apply`, `jacobiFieldCoeff_zero_modulus`.
- `main.tex` lines 200–202 (Remark 1): `remark1_parameter_bounds`.

## Formalization Notes

- In `main.tex` lines 176 and 183–198, the unrescaled vector fields
  $V_m = f_m(u; \kappa)\frac{d}{du}$ satisfy $[V_1, V_2] = V_3$ and
  $[V_3, V_1] = (1 - \kappa^2) V_2$, whereas Eq. (4) places the $(1 - \gamma^2)$ factor on
  $T^{(\gamma)}_3$ rather than $T^{(\gamma)}_2$; `not_unrescaled_jacobiVectorField_eq4` exhibits
  the discrepancy at $\kappa = 1/2, u = 0$, and `jacobiVectorField_rescaled_lieBracket` proves that
  $\tilde{V}_1 = V_1$, $\tilde{V}_2 = \sqrt{1 - \kappa^2}\,V_2$,
  $\tilde{V}_3 = (\sqrt{1 - \kappa^2})^{-1}\,V_3$ satisfies Eq. (4) identically for all
  $\kappa^2 < 1$.
- In `main.tex` line 197, $f_2(u; 0) = -\cos u$ is a misprint for
  $f_3(u; 0) = -\cos u$; `jacobiFieldCoeff_zero_modulus` records the exact $\kappa = 0$ values
  $(-1, \sin u, -\cos u)$.
-/

namespace Papers.arxiv_2502_02604

public section

open TauCeti.Real

/-- First-order differential operator $(V_f g)(u) = f(u) g'(u)$ acting on functions
$g : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def vectorFieldOp (f : ℝ → ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u * deriv g u

/-- Additivity of the vector field operator $V_f$ on differentiable functions. -/
theorem vectorFieldOp_add (f : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ} {u : ℝ}
    (h₁ : DifferentiableAt ℝ g₁ u) (h₂ : DifferentiableAt ℝ g₂ u) :
    vectorFieldOp f (g₁ + g₂) u = vectorFieldOp f g₁ u + vectorFieldOp f g₂ u := by
  simp only [vectorFieldOp]
  rw [deriv_add h₁ h₂]
  ring

/-- Homogeneity of the vector field operator $V_f$ on differentiable functions. -/
theorem vectorFieldOp_smul (f : ℝ → ℝ) (c : ℝ) {g : ℝ → ℝ} {u : ℝ}
    (hg : DifferentiableAt ℝ g u) :
    vectorFieldOp f (c • g) u = c * vectorFieldOp f g u := by
  simp only [vectorFieldOp]
  rw [deriv_const_smul c hg]
  ring

/-- Second-order evaluation $(V_{f_1}(V_{f_2} g))(u) = f_1(u) f_2'(u) g'(u) + f_1(u) f_2(u) g''(u)$
for differentiable $f_2$ and $C^2$ test function $g$. -/
theorem vectorFieldOp_comp_apply {f₁ f₂ g : ℝ → ℝ} {u : ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ u) (hg : ContDiff ℝ 2 g) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u =
      f₁ u * deriv f₂ u * deriv g u + f₁ u * f₂ u * deriv (deriv g) u := by
  have hg' : DifferentiableAt ℝ (deriv g) u := hg.differentiable_deriv_two u
  have hfun : vectorFieldOp f₂ g = fun v ↦ f₂ v * deriv g v := rfl
  simp only [vectorFieldOp]
  rw [hfun, deriv_fun_mul hf₂ hg']
  ring

/-- Commutator $[V_{f_1}, V_{f_2}] = V_{f_1} V_{f_2} - V_{f_2} V_{f_1}$ of two vector fields on
$C^2$ functions: $[V_{f_1}, V_{f_2}] g = V_{f_1 f_2' - f_2 f_1'} g$. -/
theorem vectorFieldOp_commutator_apply {f₁ f₂ g : ℝ → ℝ} {u : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ u) (hf₂ : DifferentiableAt ℝ f₂ u) (hg : ContDiff ℝ 2 g) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u - vectorFieldOp f₂ (vectorFieldOp f₁ g) u =
      vectorFieldOp (fun v ↦ f₁ v * deriv f₂ v - f₂ v * deriv f₁ v) g u := by
  rw [vectorFieldOp_comp_apply (f₁ := f₁) hf₂ hg, vectorFieldOp_comp_apply (f₁ := f₂) hf₁ hg]
  simp only [vectorFieldOp]
  ring

/-- Antisymmetry $[V_{f_1}, V_{f_2}] = -[V_{f_2}, V_{f_1}]$ (`main.tex` line 97). -/
theorem vectorFieldOp_commutator_antisymm (f₁ f₂ g : ℝ → ℝ) (u : ℝ) :
    vectorFieldOp f₁ (vectorFieldOp f₂ g) u - vectorFieldOp f₂ (vectorFieldOp f₁ g) u =
      -(vectorFieldOp f₂ (vectorFieldOp f₁ g) u - vectorFieldOp f₁ (vectorFieldOp f₂ g) u) := by
  ring

/-- The three Jacobi elliptic coefficient functions of modulus $\kappa$:
$f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$,
$f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$,
$f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$. -/
@[expose] noncomputable def jacobiFieldCoeff (κ : ℝ) (m : Fin 3) (u : ℝ) : ℝ :=
  match m with
  | 0 => -jacobiDn κ u
  | 1 => jacobiSn κ u
  | 2 => -jacobiCn κ u

/-- Derivatives of the Jacobi elliptic coefficient functions for $\kappa^2 < 1$. -/
theorem hasDerivAt_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    HasDerivAt (jacobiFieldCoeff κ m)
      (match m with
        | 0 => κ ^ 2 * jacobiSn κ u * jacobiCn κ u
        | 1 => jacobiCn κ u * jacobiDn κ u
        | 2 => jacobiSn κ u * jacobiDn κ u) u :=
  match m with
  | 0 => by
      have h0 : jacobiFieldCoeff κ 0 = fun x ↦ -jacobiDn κ x := rfl
      rw [h0]
      convert (hasDerivAt_jacobiDn hk u).neg using 1
      ring
  | 1 => hasDerivAt_jacobiSn hk u
  | 2 => by
      have h2 : jacobiFieldCoeff κ 2 = fun x ↦ -jacobiCn κ x := rfl
      rw [h2]
      convert (hasDerivAt_jacobiCn hk u).neg using 1
      ring

/-- Pointwise `deriv` values of `jacobiFieldCoeff κ m` for $\kappa^2 < 1$. -/
theorem deriv_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    deriv (jacobiFieldCoeff κ m) u =
      match m with
      | 0 => κ ^ 2 * jacobiSn κ u * jacobiCn κ u
      | 1 => jacobiCn κ u * jacobiDn κ u
      | 2 => jacobiSn κ u * jacobiDn κ u :=
  (hasDerivAt_jacobiFieldCoeff hk m u).deriv

/-- Differentiability of `jacobiFieldCoeff κ m` for $\kappa^2 < 1$. -/
theorem differentiableAt_jacobiFieldCoeff {κ : ℝ} (hk : κ ^ 2 < 1) (m : Fin 3) (u : ℝ) :
    DifferentiableAt ℝ (jacobiFieldCoeff κ m) u :=
  (hasDerivAt_jacobiFieldCoeff hk m u).differentiableAt

/-- Initial values at $u = 0$: $f_1(0; \kappa) = -1$, $f_2(0; \kappa) = 0$,
$f_3(0; \kappa) = -1$. -/
theorem jacobiFieldCoeff_zero (κ : ℝ) :
    jacobiFieldCoeff κ 0 0 = -1 ∧
    jacobiFieldCoeff κ 1 0 = 0 ∧
    jacobiFieldCoeff κ 2 0 = -1 := by
  simp [jacobiFieldCoeff, jacobiDn_zero, jacobiSn_zero, jacobiCn_zero]

/-- Coupled nonlinear ordinary differential equation system Eq. (5) (`main.tex` line 185) with
$K_1^2 = \kappa^2$, $K_2^2 = -1$, $K_3^2 = 1$:
- $f_1'(u) + \kappa^2 f_2(u) f_3(u) = 0$,
- $-f_2'(u) + f_3(u) f_1(u) = 0$,
- $f_3'(u) + f_1(u) f_2(u) = 0$. -/
theorem jacobiFieldCoeff_ode_system {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    deriv (jacobiFieldCoeff κ 0) u +
        κ ^ 2 * (jacobiFieldCoeff κ 1 u * jacobiFieldCoeff κ 2 u) = 0 ∧
    -deriv (jacobiFieldCoeff κ 1) u +
        jacobiFieldCoeff κ 2 u * jacobiFieldCoeff κ 0 u = 0 ∧
    deriv (jacobiFieldCoeff κ 2) u +
        jacobiFieldCoeff κ 0 u * jacobiFieldCoeff κ 1 u = 0 := by
  rw [deriv_jacobiFieldCoeff hk 0 u, deriv_jacobiFieldCoeff hk 1 u, deriv_jacobiFieldCoeff hk 2 u]
  simp only [jacobiFieldCoeff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Quadratic conservation laws (`main.tex` lines 187–189):
$f_2(u)^2 + f_3(u)^2 = 1$, $f_1(u)^2 + \kappa^2 f_2(u)^2 = 1$, and
$f_1(u)^2 - \kappa^2 f_3(u)^2 = 1 - \kappa^2$. -/
theorem jacobiFieldCoeff_quadratics {κ : ℝ} (hk : κ ^ 2 ≤ 1) (u : ℝ) :
    jacobiFieldCoeff κ 1 u ^ 2 + jacobiFieldCoeff κ 2 u ^ 2 = 1 ∧
    jacobiFieldCoeff κ 0 u ^ 2 + κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2 = 1 ∧
    jacobiFieldCoeff κ 0 u ^ 2 - κ ^ 2 * jacobiFieldCoeff κ 2 u ^ 2 = 1 - κ ^ 2 := by
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk u
  simp only [jacobiFieldCoeff, neg_sq]
  refine ⟨hsc, hds, ?_⟩
  linear_combination hds - κ ^ 2 * hsc

/-- Reduced first-order differential equation Eq. (6) (`main.tex` line 191):
$(f_2'(u))^2 = (1 - \kappa^2 f_2(u)^2)(1 - f_2(u)^2)$. -/
theorem jacobiFieldCoeff_reduced_ode {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    deriv (jacobiFieldCoeff κ 1) u ^ 2 =
      (1 - κ ^ 2 * jacobiFieldCoeff κ 1 u ^ 2) * (1 - jacobiFieldCoeff κ 1 u ^ 2) := by
  have h := deriv_jacobiSn_sq hk u
  have h1 : jacobiFieldCoeff κ 1 = jacobiSn κ := rfl
  rw [h1, h]
  ring

/-- Elliptic integral inversion (`main.tex` lines 106–110, 196–197): for $\kappa^2 < 1$,
$F(\mathrm{am}(u; \kappa), \kappa) = u$ and
$\mathrm{sn}(u; \kappa) = \sin(\mathrm{am}(u; \kappa))$. -/
theorem legendreF_jacobiAm_eq {κ : ℝ} (hk : κ ^ 2 < 1) (u : ℝ) :
    legendreF (jacobiAm κ u) κ = u ∧
    jacobiFieldCoeff κ 1 u = Real.sin (jacobiAm κ u) :=
  ⟨legendreF_jacobiAm hk u, jacobiSn_def κ u⟩

/-- The vector fields $V_m = f_m(u; \kappa) \frac{d}{du}$ ($m = 1, 2, 3$) satisfy the commutation
relations $[V_1, V_2] = V_3$, $[V_2, V_3] = -V_1$, and $[V_3, V_1] = (1 - \kappa^2) V_2$ on any
$C^2$ function $g : \mathbb{R} \to \mathbb{R}$. -/
theorem jacobiVectorField_lieBracket {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : ℝ) :
    let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
    V 0 (V 1 g) u - V 1 (V 0 g) u = V 2 g u ∧
    V 1 (V 2 g) u - V 2 (V 1 g) u = -V 0 g u ∧
    V 2 (V 0 g) u - V 0 (V 2 g) u = (1 - κ ^ 2) * V 1 g u := by
  intro V
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hf0 : DifferentiableAt ℝ (jacobiFieldCoeff κ 0) u :=
    differentiableAt_jacobiFieldCoeff hk 0 u
  have hf1 : DifferentiableAt ℝ (jacobiFieldCoeff κ 1) u :=
    differentiableAt_jacobiFieldCoeff hk 1 u
  have hf2 : DifferentiableAt ℝ (jacobiFieldCoeff κ 2) u :=
    differentiableAt_jacobiFieldCoeff hk 2 u
  refine ⟨?_, ?_, ?_⟩
  · rw [vectorFieldOp_commutator_apply hf0 hf1 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (-jacobiDn κ u * (jacobiCn κ u * jacobiDn κ u) -
          jacobiSn κ u * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u)) * deriv g u
        = -jacobiCn κ u * (jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2) * deriv g u := by ring
      _ = -jacobiCn κ u * deriv g u := by rw [hds]; ring
  · rw [vectorFieldOp_commutator_apply hf1 hf2 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (jacobiSn κ u * (jacobiSn κ u * jacobiDn κ u) -
          -jacobiCn κ u * (jacobiCn κ u * jacobiDn κ u)) * deriv g u
        = jacobiDn κ u * (jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2) * deriv g u := by ring
      _ = -(-jacobiDn κ u * deriv g u) := by rw [hsc]; ring
  · rw [vectorFieldOp_commutator_apply hf2 hf0 hg]
    simp only [V, vectorFieldOp, deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
    calc
      (-jacobiCn κ u * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
          -jacobiDn κ u * (jacobiSn κ u * jacobiDn κ u)) * deriv g u
        = jacobiSn κ u * ((jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2) -
            κ ^ 2 * (jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2)) * deriv g u := by ring
      _ = (1 - κ ^ 2) * (jacobiSn κ u * deriv g u) := by rw [hds, hsc]; ring

/-- Counterexample showing that the unrescaled vector fields $V_1, V_2, V_3$ do not satisfy
$[V_1, V_2] = (1 - \kappa^2) V_3$ when $\kappa = 1/2$: at $u = 0$ and $g = \mathrm{id}$,
$[V_1, V_2]\mathrm{id}(0) = -1$ whereas $(1 - \kappa^2) V_3\mathrm{id}(0) = -3/4$. -/
theorem not_unrescaled_jacobiVectorField_eq4 :
    let κ : ℝ := 1 / 2
    let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
    V 0 (V 1 id) 0 - V 1 (V 0 id) 0 ≠ (1 - κ ^ 2) * V 2 id 0 := by
  intro κ V
  have hk : κ ^ 2 < 1 := by norm_num [κ]
  obtain ⟨h01, _, _⟩ := jacobiVectorField_lieBracket hk contDiff_id 0
  rw [h01]
  simp only [V, vectorFieldOp, jacobiFieldCoeff, jacobiCn_zero, κ]
  norm_num

/-- Sharp rescaled differential realization of Eq. (4) (`main.tex` line 176): for $\kappa^2 < 1$,
setting $\tilde{V}_1 = V_1$, $\tilde{V}_2 = \sqrt{1 - \kappa^2}\,V_2$, and
$\tilde{V}_3 = (\sqrt{1 - \kappa^2})^{-1}\,V_3$ yields
$[\tilde{V}_1, \tilde{V}_2] = (1 - \kappa^2)\tilde{V}_3$,
$[\tilde{V}_2, \tilde{V}_3] = -\tilde{V}_1$, and
$[\tilde{V}_3, \tilde{V}_1] = \tilde{V}_2$. -/
theorem jacobiVectorField_rescaled_lieBracket {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (u : ℝ) :
    let V : Fin 3 → (ℝ → ℝ) → (ℝ → ℝ) := fun m ↦
      match m with
      | 0 => vectorFieldOp (jacobiFieldCoeff κ 0)
      | 1 => fun h ↦ Real.sqrt (1 - κ ^ 2) • vectorFieldOp (jacobiFieldCoeff κ 1) h
      | 2 => fun h ↦ (Real.sqrt (1 - κ ^ 2))⁻¹ • vectorFieldOp (jacobiFieldCoeff κ 2) h
    V 0 (V 1 g) u - V 1 (V 0 g) u = (1 - κ ^ 2) * V 2 g u ∧
    V 1 (V 2 g) u - V 2 (V 1 g) u = -V 0 g u ∧
    V 2 (V 0 g) u - V 0 (V 2 g) u = V 1 g u := by
  intro V
  have hpos : 0 < 1 - κ ^ 2 := by linarith
  have hne : Real.sqrt (1 - κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2) = 1 - κ ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hcancel : (Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2) = Real.sqrt (1 - κ ^ 2) := by
    calc
      (Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2)
        = (Real.sqrt (1 - κ ^ 2))⁻¹ * (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) := by
            rw [hsq]
      _ = Real.sqrt (1 - κ ^ 2) := inv_mul_cancel_left₀ hne _
  obtain ⟨h01, h12, h20⟩ := jacobiVectorField_lieBracket hk hg u
  have hd0 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 0) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 0 u).mul (hg.differentiable_deriv_two u))
  have hd1 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 1) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 1 u).mul (hg.differentiable_deriv_two u))
  have hd2 : DifferentiableAt ℝ (vectorFieldOp (jacobiFieldCoeff κ 2) g) u :=
    ((differentiableAt_jacobiFieldCoeff hk 2 u).mul (hg.differentiable_deriv_two u))
  refine ⟨?_, ?_, ?_⟩
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd1]
    calc
      Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u -
        Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u
        = Real.sqrt (1 - κ ^ 2) *
            (vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u) := by
          ring
      _ = Real.sqrt (1 - κ ^ 2) * vectorFieldOp (jacobiFieldCoeff κ 2) g u := by rw [h01]
      _ = (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) *
            ((Real.sqrt (1 - κ ^ 2))⁻¹ * vectorFieldOp (jacobiFieldCoeff κ 2) g u) := by
          rw [mul_assoc, mul_inv_cancel_left₀ hne]
      _ = (1 - κ ^ 2) *
            ((Real.sqrt (1 - κ ^ 2))⁻¹ * vectorFieldOp (jacobiFieldCoeff κ 2) g u) := by
          rw [hsq]
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd2, vectorFieldOp_smul _ _ hd1]
    calc
      Real.sqrt (1 - κ ^ 2) * ((Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u) -
        (Real.sqrt (1 - κ ^ 2))⁻¹ * (Real.sqrt (1 - κ ^ 2) *
          vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u)
        = (Real.sqrt (1 - κ ^ 2) * (Real.sqrt (1 - κ ^ 2))⁻¹) *
            (vectorFieldOp (jacobiFieldCoeff κ 1) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 1) g) u) := by
          ring
      _ = -vectorFieldOp (jacobiFieldCoeff κ 0) g u := by
          rw [mul_inv_cancel₀ hne, one_mul, h12]
  · simp only [V, Pi.smul_apply, smul_eq_mul]
    rw [vectorFieldOp_smul _ _ hd2]
    calc
      (Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u -
        (Real.sqrt (1 - κ ^ 2))⁻¹ *
          vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u
        = (Real.sqrt (1 - κ ^ 2))⁻¹ *
            (vectorFieldOp (jacobiFieldCoeff κ 2) (vectorFieldOp (jacobiFieldCoeff κ 0) g) u -
              vectorFieldOp (jacobiFieldCoeff κ 0) (vectorFieldOp (jacobiFieldCoeff κ 2) g) u) := by
          ring
      _ = ((Real.sqrt (1 - κ ^ 2))⁻¹ * (1 - κ ^ 2)) *
            vectorFieldOp (jacobiFieldCoeff κ 1) g u := by rw [h20]; ring
      _ = Real.sqrt (1 - κ ^ 2) * vectorFieldOp (jacobiFieldCoeff κ 1) g u := by
          rw [hcancel]

/-- Second-order differential Casimir operator (`main.tex` line 198):
$\mathcal{C}_T = V_1^2 - V_2^2 - (1 - \kappa^2) V_3^2$. -/
noncomputable def jacobiCasimirOp (κ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  let V := fun m : Fin 3 ↦ vectorFieldOp (jacobiFieldCoeff κ m)
  V 0 (V 0 g) u - V 1 (V 1 g) u - (1 - κ ^ 2) * V 2 (V 2 g) u

/-- Explicit second-order ODE formula for the Casimir operator (`main.tex` line 198):
$\mathcal{C}_T g(u) = \kappa^2 \left((\mathrm{cn}^2(u; \kappa) - \mathrm{sn}^2(u; \kappa)) g''(u) -
2\,\mathrm{sn}(u; \kappa)\,\mathrm{cn}(u; \kappa)\,\mathrm{dn}(u; \kappa)\,g'(u)\right)$. -/
theorem jacobiCasimirOp_apply {κ : ℝ} (hk : κ ^ 2 < 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (u : ℝ) :
    jacobiCasimirOp κ g u =
      κ ^ 2 * ((jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * deriv (deriv g) u -
        2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u * deriv g u) := by
  have hsc : jacobiSn κ u ^ 2 + jacobiCn κ u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq κ u
  have hds : jacobiDn κ u ^ 2 + κ ^ 2 * jacobiSn κ u ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hf0 : DifferentiableAt ℝ (jacobiFieldCoeff κ 0) u :=
    differentiableAt_jacobiFieldCoeff hk 0 u
  have hf1 : DifferentiableAt ℝ (jacobiFieldCoeff κ 1) u :=
    differentiableAt_jacobiFieldCoeff hk 1 u
  have hf2 : DifferentiableAt ℝ (jacobiFieldCoeff κ 2) u :=
    differentiableAt_jacobiFieldCoeff hk 2 u
  simp only [jacobiCasimirOp]
  rw [vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 0) hf0 hg,
    vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 1) hf1 hg,
    vectorFieldOp_comp_apply (f₁ := jacobiFieldCoeff κ 2) hf2 hg]
  simp only [deriv_jacobiFieldCoeff hk, jacobiFieldCoeff]
  have hcoeff2 :
      (-jacobiDn κ u) * (-jacobiDn κ u) - jacobiSn κ u * jacobiSn κ u -
          (1 - κ ^ 2) * ((-jacobiCn κ u) * (-jacobiCn κ u)) =
        κ ^ 2 * (jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) := by
    linear_combination hds - hsc
  have hcoeff1 :
      (-jacobiDn κ u) * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
          jacobiSn κ u * (jacobiCn κ u * jacobiDn κ u) -
          (1 - κ ^ 2) * ((-jacobiCn κ u) * (jacobiSn κ u * jacobiDn κ u)) =
        κ ^ 2 * (-2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u) := by
    ring
  calc
    _ = ((-jacobiDn κ u) * (-jacobiDn κ u) - jacobiSn κ u * jacobiSn κ u -
            (1 - κ ^ 2) * ((-jacobiCn κ u) * (-jacobiCn κ u))) * deriv (deriv g) u +
          ((-jacobiDn κ u) * (κ ^ 2 * jacobiSn κ u * jacobiCn κ u) -
            jacobiSn κ u * (jacobiCn κ u * jacobiDn κ u) -
            (1 - κ ^ 2) * ((-jacobiCn κ u) * (jacobiSn κ u * jacobiDn κ u))) * deriv g u := by
      ring
    _ = κ ^ 2 * ((jacobiCn κ u ^ 2 - jacobiSn κ u ^ 2) * deriv (deriv g) u -
          2 * jacobiSn κ u * jacobiCn κ u * jacobiDn κ u * deriv g u) := by
      rw [hcoeff2, hcoeff1]
      ring

/-- Trigonometric degeneration at $\kappa = 0$ (`main.tex` line 197):
$f_1(u; 0) = -1$, $f_2(u; 0) = \sin u$, and $f_3(u; 0) = -\cos u$. -/
theorem jacobiFieldCoeff_zero_modulus (u : ℝ) :
    jacobiFieldCoeff 0 0 u = -1 ∧
    jacobiFieldCoeff 0 1 u = Real.sin u ∧
    jacobiFieldCoeff 0 2 u = -Real.cos u := by
  simp [jacobiFieldCoeff, jacobiDn_zero_modulus, jacobiSn_zero_modulus, jacobiCn_zero_modulus]

/-- At $\kappa = 0$, the differential Casimir $\mathcal{C}_T$ vanishes identically. -/
theorem jacobiCasimirOp_zero_modulus {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (u : ℝ) :
    jacobiCasimirOp 0 g u = 0 := by
  have hk : (0 : ℝ) ^ 2 < 1 := by norm_num
  rw [jacobiCasimirOp_apply hk hg u]
  ring

/-- Remark 1 (`main.tex` lines 200–202): for $\gamma = \sin\vartheta$, we have
$0 \le |\gamma| \le 1$, and the degenerate boundary $|\gamma| = 1$ coincides with
$\cos\vartheta = 0$ (where the frame factor $\omega = \cos\vartheta$ vanishes). -/
theorem remark1_parameter_bounds (θ : ℝ) :
    0 ≤ |Real.sin θ| ∧ |Real.sin θ| ≤ 1 ∧ (|Real.sin θ| = 1 ↔ Real.cos θ = 0) := by
  refine ⟨abs_nonneg _, Real.abs_sin_le_one θ, ?_⟩
  have habs : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs _
  have h1 : |Real.sin θ| = 1 ↔ Real.sin θ ^ 2 = 1 := by
    constructor
    · intro h
      rw [← habs, h]
      norm_num
    · intro h
      have h2 : |Real.sin θ| ^ 2 = 1 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · exact h3
      · linarith [abs_nonneg (Real.sin θ)]
  rw [h1]
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · intro h
    have hcos2 : Real.cos θ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hcos2
  · intro h
    rw [h] at hsc
    linarith

end

end Papers.arxiv_2502_02604
