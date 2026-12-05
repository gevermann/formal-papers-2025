module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_25571.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Crossing Deadbeat Parking for the Dubins Vehicle

Formalization of Section IV-A of `arXiv:2509.25571v1` ("Parking without crossing in front of the
target"), establishing half-global smooth finite-time deadbeat
parking of the constant-speed polar Dubins vehicle while preventing the vehicle from crossing the
positive target ray $\{(x, y) \mid x > 0 \wedge y = 0\}$ in front of the target:

1. **Non-crossing steering law, rate constants, and horizon**: `noCrossB`, `noCrossZeta`,
   `noCrossBarOmega`, `noCrossOmega`, explicit $\rho_0$-dependent exponential decay rates
   `noCrossBeta1 ≥ noCrossBeta2 > 0`, prefactors `noCrossN2 ≥ noCrossN1 > 0`, and finite-time
   horizon `noCrossHorizon`.
2. **Target-line geometry and closed-loop Lyapunov analysis**: geometric non-crossing property
   `no_crossing_target_line` for $\rho > 0$ and $\delta \in (-\pi, \pi)$, closed-loop Lyapunov
   derivative `noCross_lyapunov_deriv` of $V(t) = (2 \tan(\delta(t) / 2))^2 + \zeta(t)^2$, two-angle
   bootstrap invariance on $(-\pi, \pi) \times (-\pi / 2, \pi / 2)$, and a-priori estimates
   `dubins_ft_stabilize3_apriori`.
3. **Maximal deadbeat parking, concrete witness, and decay-rate sharpness**: maximal finite-time
   non-crossing parking `dubins_ft_stabilize3` (constructed via `exists_maximal_closedLoopPolarSol`
   on $I_\delta = (-\pi, \pi)$), concrete simulation-matched intended-domain witness
   `dubins_ft_stabilize3_witness`, and closed-loop refutation of $\rho_0$-independent decay rates
   `not_exists_rho0_indep_beta_noCross`.

## Main declarations

* `noCrossB`, `noCrossB_def`, `noCrossB_zero_zero`, `noCrossB_nonneg`, `noCrossB_sq`
* `noCrossZeta`, `noCrossZeta_def`, `noCrossZeta_zero_zero`, `noCrossBarOmega`,
  `noCrossBarOmega_def`, `noCrossBarOmega_zero_zero`, `noCrossOmega`, `noCrossOmega_def`,
  `noCrossOmega_zero_zero`
* `noCrossBeta1`, `noCrossBeta1_def`, `noCrossBeta1_pos`, `noCrossBeta2`, `noCrossBeta2_def`,
  `noCrossBeta2_pos`, `noCrossBeta2_le_noCrossBeta1`
* `noCrossN1`, `noCrossN1_def`, `noCrossN1_pos`, `noCrossN2`, `noCrossN2_def`, `noCrossN2_pos`,
  `noCrossN1_le_noCrossN2`
* `noCrossHorizon`, `noCrossHorizon_def`, `noCrossHorizon_zero_angles`, `noCrossHorizon_pos`,
  `div_le_noCrossHorizon`
* `no_crossing_target_line`, `noCross_lyapunov_deriv`, `dubins_ft_stabilize3_apriori`,
  `dubins_ft_stabilize3`, `dubins_ft_stabilize3_witness`, `not_exists_rho0_indep_beta_noCross`

## Source correspondence

* Section IV-A, `\eqref{eq-third-controller1}`,
  `\eqref{eq-third-controller}` (`\eqref{eq-third-controller2}`, `\eqref{eq-third-controller3}`):
  `noCrossB`, `noCrossZeta`, `noCrossBarOmega`, `noCrossOmega`.
* Linear distance bound `\eqref{eq2-rho-bound3}`, angular norm bound `\eqref{eq2-deltan-bound3}`,
  steering decay bound `\eqref{eq2-omega(t)-bound3}`, finite-time horizon $t_1$, and non-crossing
  invariance $\delta(t) \in (-\pi, \pi)$: `noCrossBeta1`, `noCrossBeta2`, `noCrossN1`, `noCrossN2`,
  `noCrossHorizon`, `no_crossing_target_line`, `noCross_lyapunov_deriv`,
  `dubins_ft_stabilize3_apriori`, `dubins_ft_stabilize3`.
* Simulation parameters (`\label{fig:thrm2vs3}`, $v = 0.2$, $c_1 = 1$, $c_2 = 15$):
  `dubins_ft_stabilize3_witness`.

## Formalization Notes

* In Section IV-A, as in `\label{thm:Dubins-FT-stabilize2}`,
  the quantifier order introduces constants $\beta_1 \ge \beta_2 > 0$ before quantifying over
  $\rho_0 > 0$ while allowing only $N_2(\rho_0) \ge N_1(\rho_0) > 0$ to depend on $\rho_0$. Because
  the closed-loop Lyapunov function $V = 4 \tan^2(\delta / 2) + \zeta^2$ satisfies $dV / d\rho = (2
  / \rho^2)(c_1 \cdot 4 \tan^2(\delta / 2) + c_2 \zeta^2)$ (with exact rate $2 / \rho^2$ when $c_1 =
  c_2 = 1$), the normalized exponential decay exponent in $1 - t / t_1$ scales as $1 / \rho_0$.
  Accordingly, `dubins_ft_stabilize3` places $\rho_0 > 0$ before the existential constants
  (witnessed explicitly by `noCrossBeta1` and `noCrossBeta2`), and
  `not_exists_rho0_indep_beta_noCross` proves that no $\rho_0$-independent $\beta_1 \ge \beta_2 > 0$
  can satisfy `\eqref{eq2-deltan-bound3}` across all $\rho_0 > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Non-Crossing Controller, Rate Constants, and Horizon -/

section NoCrossController

/-- Barrier-like angular norm
$B(\delta, \gamma) = \sqrt{4 \tan^2(\delta / 2) + \tan^2\gamma}$ for non-crossing deadbeat parking
of the Dubins vehicle. -/
noncomputable def noCrossB (δ γ : ℝ) : ℝ :=
  Real.sqrt (4 * Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossB`. -/
theorem noCrossB_def (δ γ : ℝ) :
    noCrossB δ γ = Real.sqrt (4 * Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2) := rfl

@[simp, grind =]
theorem noCrossB_zero_zero : noCrossB 0 0 = 0 := by simp [noCrossB_def]

/-- Nonnegativity of `Papers.arxiv_2509_25571.noCrossB`. -/
theorem noCrossB_nonneg (δ γ : ℝ) : 0 ≤ noCrossB δ γ := Real.sqrt_nonneg _

/-- Squared angular norm identity
$B(\delta, \gamma)^2 = 4 \tan^2(\delta / 2) + \tan^2\gamma$. -/
theorem noCrossB_sq (δ γ : ℝ) :
    noCrossB δ γ ^ 2 = 4 * Real.tan (δ / 2) ^ 2 + Real.tan γ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Non-crossing backstepping error variable $\zeta = \tan\gamma + (c_1 / \rho) \sin\delta$. -/
noncomputable def noCrossZeta (c₁ ρ δ γ : ℝ) : ℝ :=
  Real.tan γ + (c₁ / ρ) * Real.sin δ

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossZeta`. -/
theorem noCrossZeta_def (c₁ ρ δ γ : ℝ) :
    noCrossZeta c₁ ρ δ γ = Real.tan γ + (c₁ / ρ) * Real.sin δ := rfl

@[simp, grind =]
theorem noCrossZeta_zero_zero (c₁ ρ : ℝ) : noCrossZeta c₁ ρ 0 0 = 0 := by
  simp [noCrossZeta_def]

/-- Virtual steering input
$\bar{\omega} = (1 + \tan^2(\delta / 2)) (2 \tan(\delta / 2)) +
(c_1 (\cos\delta \tan\gamma + \sin\delta) + c_2 \zeta) / \rho$ for the non-crossing Dubins
controller. -/
noncomputable def noCrossBarOmega (c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (1 + Real.tan (δ / 2) ^ 2) * (2 * Real.tan (δ / 2)) +
    (c₁ * (Real.cos δ * Real.tan γ + Real.sin δ) + c₂ * noCrossZeta c₁ ρ δ γ) / ρ

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossBarOmega`. -/
theorem noCrossBarOmega_def (c₁ c₂ ρ δ γ : ℝ) :
    noCrossBarOmega c₁ c₂ ρ δ γ =
      (1 + Real.tan (δ / 2) ^ 2) * (2 * Real.tan (δ / 2)) +
        (c₁ * (Real.cos δ * Real.tan γ + Real.sin δ) + c₂ * noCrossZeta c₁ ρ δ γ) / ρ := rfl

@[simp, grind =]
theorem noCrossBarOmega_zero_zero (c₁ c₂ ρ : ℝ) : noCrossBarOmega c₁ c₂ ρ 0 0 = 0 := by
  simp [noCrossBarOmega_def]

/-- Non-crossing smooth backstepping steering control law
$\omega = (v / \rho) (\sin\gamma + \cos^3\gamma\, \bar{\omega})$. -/
noncomputable def noCrossOmega (v c₁ c₂ ρ δ γ : ℝ) : ℝ :=
  (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * noCrossBarOmega c₁ c₂ ρ δ γ)

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossOmega`. -/
theorem noCrossOmega_def (v c₁ c₂ ρ δ γ : ℝ) :
    noCrossOmega v c₁ c₂ ρ δ γ =
      (v / ρ) * (Real.sin γ + Real.cos γ ^ 3 * noCrossBarOmega c₁ c₂ ρ δ γ) := rfl

@[simp, grind =]
theorem noCrossOmega_zero_zero (v c₁ c₂ ρ : ℝ) : noCrossOmega v c₁ c₂ ρ 0 0 = 0 := by
  simp [noCrossOmega_def]

/-- Explicit state-norm exponential decay rate
$\beta_1(c_1, c_2, \rho_0) = \min(c_1, c_2) / \rho_0$ for the non-crossing Dubins controller. -/
noncomputable def noCrossBeta1 (c₁ c₂ ρ₀ : ℝ) : ℝ := min c₁ c₂ / ρ₀

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossBeta1`. -/
theorem noCrossBeta1_def (c₁ c₂ ρ₀ : ℝ) : noCrossBeta1 c₁ c₂ ρ₀ = min c₁ c₂ / ρ₀ := rfl

/-- Positivity of `Papers.arxiv_2509_25571.noCrossBeta1` for `0 < min c₁ c₂` and `0 < ρ₀`. -/
theorem noCrossBeta1_pos {c₁ c₂ ρ₀ : ℝ} (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    0 < noCrossBeta1 c₁ c₂ ρ₀ := by
  rw [noCrossBeta1_def]; positivity

/-- Explicit steering exponential decay rate
$\beta_2(c_1, c_2, \rho_0) = \min(c_1, c_2) / (4 \rho_0)$ for the non-crossing Dubins
controller. -/
noncomputable def noCrossBeta2 (c₁ c₂ ρ₀ : ℝ) : ℝ := min c₁ c₂ / (4 * ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossBeta2`. -/
theorem noCrossBeta2_def (c₁ c₂ ρ₀ : ℝ) : noCrossBeta2 c₁ c₂ ρ₀ = min c₁ c₂ / (4 * ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.noCrossBeta2` for `0 < min c₁ c₂` and `0 < ρ₀`. -/
theorem noCrossBeta2_pos {c₁ c₂ ρ₀ : ℝ} (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    0 < noCrossBeta2 c₁ c₂ ρ₀ := by
  rw [noCrossBeta2_def]; positivity

/-- Ordering `noCrossBeta2 c₁ c₂ ρ₀ ≤ noCrossBeta1 c₁ c₂ ρ₀` for `0 < min c₁ c₂` and `0 < ρ₀`. -/
theorem noCrossBeta2_le_noCrossBeta1 {c₁ c₂ ρ₀ : ℝ} (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    noCrossBeta2 c₁ c₂ ρ₀ ≤ noCrossBeta1 c₁ c₂ ρ₀ := by
  rw [noCrossBeta2_def, noCrossBeta1_def]
  exact div_le_div_of_nonneg_left hc.le hρ₀ (by linarith)

/-- Explicit state-norm prefactor $N_1(c_1, c_2, \rho_0)$ for the squared angular-norm decay
bound under `Papers.arxiv_2509_25571.noCrossOmega`. -/
noncomputable def noCrossN1 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
    Real.exp (2 * min c₁ c₂ / ρ₀)

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossN1`. -/
theorem noCrossN1_def (c₁ c₂ ρ₀ : ℝ) :
    noCrossN1 c₁ c₂ ρ₀ =
      (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        Real.exp (2 * min c₁ c₂ / ρ₀) := rfl

/-- Positivity of `Papers.arxiv_2509_25571.noCrossN1` across all real parameters. -/
theorem noCrossN1_pos (c₁ c₂ ρ₀ : ℝ) : 0 < noCrossN1 c₁ c₂ ρ₀ := by
  rw [noCrossN1_def]; positivity

/-- Explicit steering prefactor $N_2(c_1, c_2, \rho_0) \ge N_1(c_1, c_2, \rho_0)$ for the
steering-input decay bound under `Papers.arxiv_2509_25571.noCrossOmega`. -/
noncomputable def noCrossN2 (c₁ c₂ ρ₀ : ℝ) : ℝ :=
  max (noCrossN1 c₁ c₂ ρ₀)
    (Real.sqrt (noCrossN1 c₁ c₂ ρ₀) *
      (4 * (1 + max 1 (noCrossN1 c₁ c₂ ρ₀ / 4)) / min c₁ c₂ +
        32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
        384 * c₁ * c₂ / min c₁ c₂ ^ 3))

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossN2`. -/
theorem noCrossN2_def (c₁ c₂ ρ₀ : ℝ) :
    noCrossN2 c₁ c₂ ρ₀ =
      max (noCrossN1 c₁ c₂ ρ₀)
        (Real.sqrt (noCrossN1 c₁ c₂ ρ₀) *
          (4 * (1 + max 1 (noCrossN1 c₁ c₂ ρ₀ / 4)) / min c₁ c₂ +
            32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
            384 * c₁ * c₂ / min c₁ c₂ ^ 3)) := rfl

/-- Ordering `noCrossN1 c₁ c₂ ρ₀ ≤ noCrossN2 c₁ c₂ ρ₀`. -/
theorem noCrossN1_le_noCrossN2 (c₁ c₂ ρ₀ : ℝ) :
    noCrossN1 c₁ c₂ ρ₀ ≤ noCrossN2 c₁ c₂ ρ₀ := le_max_left _ _

/-- Positivity of `Papers.arxiv_2509_25571.noCrossN2` across all real parameters. -/
theorem noCrossN2_pos (c₁ c₂ ρ₀ : ℝ) : 0 < noCrossN2 c₁ c₂ ρ₀ :=
  (noCrossN1_pos c₁ c₂ ρ₀).trans_le (noCrossN1_le_noCrossN2 c₁ c₂ ρ₀)

/-- Finite-time deadbeat parking horizon bound
$t_1(\rho_0, \delta_0, \gamma_0, v, \beta_1, N_1) =
(\rho_0 / v) \sqrt{1 + N_1 e^{-\beta_1} B(\delta_0, \gamma_0)^2}$
for the non-crossing Dubins controller. -/
noncomputable def noCrossHorizon (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) : ℝ :=
  (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2)

/-- Defining equality for `Papers.arxiv_2509_25571.noCrossHorizon`. -/
theorem noCrossHorizon_def (ρ₀ δ₀ γ₀ v β₁ N₁ : ℝ) :
    noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁ =
      (ρ₀ / v) * Real.sqrt (1 + N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2) := rfl

@[simp, grind =]
theorem noCrossHorizon_zero_angles (ρ₀ v β₁ N₁ : ℝ) :
    noCrossHorizon ρ₀ 0 0 v β₁ N₁ = ρ₀ / v := by
  simp [noCrossHorizon_def]

/-- Positivity of `Papers.arxiv_2509_25571.noCrossHorizon` for `0 < ρ₀`, `0 < v`, and `0 ≤ N₁`. -/
theorem noCrossHorizon_pos {ρ₀ v N₁ : ℝ} (hρ₀ : 0 < ρ₀) (hv : 0 < v) (hN₁ : 0 ≤ N₁)
    (δ₀ γ₀ β₁ : ℝ) :
    0 < noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁ := by
  rw [noCrossHorizon_def]; exact mul_pos (div_pos hρ₀ hv) (Real.sqrt_pos.mpr (by positivity))

/-- Lower bound `ρ₀ / v ≤ noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁` for `0 ≤ ρ₀`, `0 ≤ v`, and `0 ≤ N₁`. -/
theorem div_le_noCrossHorizon {ρ₀ v N₁ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hv : 0 ≤ v) (hN₁ : 0 ≤ N₁)
    (δ₀ γ₀ β₁ : ℝ) :
    ρ₀ / v ≤ noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁ := by
  rw [noCrossHorizon_def]
  have hnonneg : 0 ≤ N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2 := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith)
  exact le_mul_of_one_le_right (div_nonneg hρ₀ hv) h1

end NoCrossController

/-! ## 2. Target-Line Geometry and Closed-Loop Lyapunov Analysis -/

section NoCrossAnalysis

/-- **Target-line non-crossing lemma**: if the radial distance is strictly positive (`0 < ρ`) and
the polar angle lies strictly in `(-π, π)`, then the Cartesian vehicle position
`(polarCartX ρ δ, polarCartY ρ δ)` never lies on the positive horizontal ray
`{(x, y) | 0 < x ∧ y = 0}` directly in front of the target. -/
theorem no_crossing_target_line {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    ¬ (0 < polarCartX ρ δ ∧ polarCartY ρ δ = 0) := by
  rintro ⟨hx, hy⟩
  rw [polarCartX_apply] at hx
  rw [polarCartY_apply] at hy
  have hsin0 : Real.sin δ = 0 := by
    rcases mul_eq_zero.mp hy with hnegρ | hsin
    · linarith
    · exact hsin
  have hδ0 : δ = 0 := by
    rcases lt_trichotomy δ 0 with hlt | rfl | hgt
    · have hpos : 0 < Real.sin (-δ) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hδ.1])
      rw [Real.sin_neg] at hpos
      linarith
    · rfl
    · have hpos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hgt hδ.2
      linarith
  rw [hδ0, Real.cos_zero, mul_one] at hx
  linarith

private lemma abs_two_tan_half_le_noCrossB (δ γ : ℝ) :
    |2 * Real.tan (δ / 2)| ≤ noCrossB δ γ := by
  rw [noCrossB_def]
  refine Real.abs_le_sqrt ?_
  linarith [sq_nonneg (Real.tan γ),
    show (2 * Real.tan (δ / 2)) ^ 2 = 4 * Real.tan (δ / 2) ^ 2 by ring]

private lemma abs_tan_gamma_le_noCrossB (δ γ : ℝ) :
    |Real.tan γ| ≤ noCrossB δ γ := by
  rw [noCrossB_def]
  exact Real.abs_le_sqrt (by linarith [sq_nonneg (Real.tan (δ / 2))])

private lemma one_add_tan_half_sq_mul_sin {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    (1 + Real.tan (δ / 2) ^ 2) * Real.sin δ = 2 * Real.tan (δ / 2) := by
  have hcos : Real.cos (δ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).ne'
  have hsec : 1 + Real.tan (δ / 2) ^ 2 = 1 / Real.cos (δ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; exact Real.cos_sq_add_sin_sq _
  have hsin2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    simpa only [show 2 * (δ / 2) = δ by ring] using Real.sin_two_mul (δ / 2)
  rw [hsec, hsin2, Real.tan_eq_sin_div_cos]; field_simp [hcos]

private lemma sin_sq_le_two_tan_half_sq {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) :
    Real.sin δ ^ 2 ≤ (2 * Real.tan (δ / 2)) ^ 2 := by
  have h1 : 1 ≤ (1 + Real.tan (δ / 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (Real.tan (δ / 2))]
  calc
    Real.sin δ ^ 2 ≤ (1 + Real.tan (δ / 2) ^ 2) ^ 2 * Real.sin δ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) h1
    _ = ((1 + Real.tan (δ / 2) ^ 2) * Real.sin δ) ^ 2 := by ring
    _ = (2 * Real.tan (δ / 2)) ^ 2 := by rw [one_add_tan_half_sq_mul_sin hδ]

private lemma abs_sin_le_noCrossB {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi) (γ : ℝ) :
    |Real.sin δ| ≤ noCrossB δ γ := by
  have hsin_le : |Real.sin δ| ≤ |2 * Real.tan (δ / 2)| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    simpa only [sq_abs] using sin_sq_le_two_tan_half_sq hδ
  exact hsin_le.trans (abs_two_tan_half_le_noCrossB δ γ)

private lemma sq_add_linear_sq_le_of_sq_le {k u s y : ℝ} (hs : s ^ 2 ≤ u ^ 2) :
    u ^ 2 + (y + k * s) ^ 2 ≤ (2 + 2 * k ^ 2) * (u ^ 2 + y ^ 2) := by
  have h1 : (y + k * s) ^ 2 ≤ 2 * y ^ 2 + 2 * k ^ 2 * s ^ 2 := by
    nlinarith [sq_nonneg (y - k * s)]
  have h2 : 2 * k ^ 2 * s ^ 2 ≤ 2 * k ^ 2 * u ^ 2 :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith [sq_nonneg u, sq_nonneg (k * y)]

private lemma zeta_lyap_le_noCrossB_sq (c₁ ρ : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi)
    (γ : ℝ) :
    (2 * Real.tan (δ / 2)) ^ 2 + noCrossZeta c₁ ρ δ γ ^ 2 ≤
      (2 + 2 * c₁ ^ 2 / ρ ^ 2) * noCrossB δ γ ^ 2 := by
  rw [noCrossZeta_def, noCrossB_sq,
    show 4 * Real.tan (δ / 2) ^ 2 = (2 * Real.tan (δ / 2)) ^ 2 by ring,
    show 2 * c₁ ^ 2 / ρ ^ 2 = 2 * (c₁ / ρ) ^ 2 by ring]
  exact sq_add_linear_sq_le_of_sq_le (sin_sq_le_two_tan_half_sq hδ)

private lemma noCrossB_sq_le_zeta_lyap (c₁ ρ : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo (-Real.pi) Real.pi)
    (γ : ℝ) :
    noCrossB δ γ ^ 2 ≤
      (2 + 2 * c₁ ^ 2 / ρ ^ 2) * ((2 * Real.tan (δ / 2)) ^ 2 + noCrossZeta c₁ ρ δ γ ^ 2) := by
  rw [noCrossB_sq, show 4 * Real.tan (δ / 2) ^ 2 = (2 * Real.tan (δ / 2)) ^ 2 by ring,
    show Real.tan γ = noCrossZeta c₁ ρ δ γ + (-(c₁ / ρ)) * Real.sin δ by
      rw [noCrossZeta_def]; ring,
    show 2 * c₁ ^ 2 / ρ ^ 2 = 2 * (-(c₁ / ρ)) ^ 2 by ring]
  exact sq_add_linear_sq_le_of_sq_le (sin_sq_le_two_tan_half_sq hδ)

/-- **Closed-loop Lyapunov derivative for the non-crossing controller**: along any closed-loop
polar trajectory `(ρ, δ, γ)` under `Papers.arxiv_2509_25571.noCrossOmega v c₁ c₂` whose angular
states lie in
`(-π, π) × (-π / 2, π / 2)` on `[0, T')`, the composite Lyapunov function
$V(t) = (2 \tan(\delta(t) / 2))^2 + \zeta(t)^2$ satisfies
$V'(t) = -2 (v \cos\gamma(t) / \rho(t)^2) (c_1 (2 \tan(\delta(t) / 2))^2 + c_2 \zeta(t)^2)$ within
`Set.Ico 0 T'`. -/
theorem noCross_lyapunov_deriv {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ t ∈ Ico 0 T',
      HasDerivWithinAt
        (fun u ↦ (2 * Real.tan (δ u / 2)) ^ 2 + noCrossZeta c₁ (ρ u) (δ u) (γ u) ^ 2)
        (-2 * (v * Real.cos (γ t) / ρ t ^ 2) *
          (c₁ * (2 * Real.tan (δ t / 2)) ^ 2 +
            c₂ * noCrossZeta c₁ (ρ t) (δ t) (γ t) ^ 2))
        (Ico 0 T') t := by
  intro s hs
  have hcos_half_ne : Real.cos (δ s / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(h_in s hs).1.1], by linarith [(h_in s hs).1.2]⟩).ne'
  have hcos_ne : Real.cos (γ s) ≠ 0 := (Real.cos_pos_of_mem_Ioo (h_in s hs).2).ne'
  have hρ_ne : ρ s ≠ 0 := (hsol.rho_pos hs).ne'
  have hsinγ : Real.sin (γ s) = Real.cos (γ s) * Real.tan (γ s) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  have hsec_half : 1 / Real.cos (δ s / 2) ^ 2 = 1 + Real.tan (δ s / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_half_ne]
    exact (Real.cos_sq_add_sin_sq _).symm
  have hdu : HasDerivWithinAt (fun u ↦ 2 * Real.tan (δ u / 2))
      (-(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * (2 * Real.tan (δ s / 2)) +
        (v * Real.cos (γ s) / ρ s) * (1 + Real.tan (δ s / 2) ^ 2) *
          noCrossZeta c₁ (ρ s) (δ s) (γ s))
      (Ico 0 T') s := by
    have hd_half : HasDerivWithinAt (fun u ↦ δ u / 2)
        ((v / ρ s * Real.sin (γ s)) / 2) (Ico 0 T') s :=
      (hsol.hasDerivWithinAt_delta hs).div_const 2
    refine (((Real.hasDerivAt_tan hcos_half_ne).comp_hasDerivWithinAt s hd_half).const_mul
      2).congr_deriv ?_
    rw [hsec_half, hsinγ, show Real.tan (γ s) =
        noCrossZeta c₁ (ρ s) (δ s) (γ s) - (c₁ / ρ s) * Real.sin (δ s) by
      rw [noCrossZeta_def]; ring]
    have hsinδ := one_add_tan_half_sq_mul_sin (h_in s hs).1
    calc
      2 * ((1 + Real.tan (δ s / 2) ^ 2) * (v / ρ s * (Real.cos (γ s) *
          (noCrossZeta c₁ (ρ s) (δ s) (γ s) - c₁ / ρ s * Real.sin (δ s))) / 2))
        = -(c₁ * v * Real.cos (γ s) / ρ s ^ 2) *
            ((1 + Real.tan (δ s / 2) ^ 2) * Real.sin (δ s)) +
            (v * Real.cos (γ s) / ρ s) * (1 + Real.tan (δ s / 2) ^ 2) *
              noCrossZeta c₁ (ρ s) (δ s) (γ s) := by field_simp [hρ_ne]; ring
      _ = -(c₁ * v * Real.cos (γ s) / ρ s ^ 2) * (2 * Real.tan (δ s / 2)) +
            (v * Real.cos (γ s) / ρ s) * (1 + Real.tan (δ s / 2) ^ 2) *
              noCrossZeta c₁ (ρ s) (δ s) (γ s) := by rw [hsinδ]
  have hdζ : HasDerivWithinAt (fun u ↦ noCrossZeta c₁ (ρ u) (δ u) (γ u))
      (-(v * Real.cos (γ s) / ρ s) * (1 + Real.tan (δ s / 2) ^ 2) * (2 * Real.tan (δ s / 2)) -
        (c₂ * v * Real.cos (γ s) / ρ s ^ 2) * noCrossZeta c₁ (ρ s) (δ s) (γ s))
      (Ico 0 T') s := by
    have hdtan := hsol.isPolarUnicycleSolOn.hasDerivWithinAt_tan_gamma_of_barOmega hs hcos_ne
      (noCrossOmega_def v c₁ c₂ (ρ s) (δ s) (γ s))
    have hcρ : HasDerivWithinAt (fun u ↦ c₁ / ρ u)
        (-(c₁ * (-v * Real.cos (γ s)) / ρ s ^ 2)) (Ico 0 T') s :=
      (((hsol.hasDerivWithinAt_rho hs).inv hρ_ne).const_mul c₁).congr
        (fun u _ ↦ div_eq_mul_inv c₁ (ρ u)) (div_eq_mul_inv c₁ (ρ s)) |>.congr_deriv (by ring)
    have hdsinδ : HasDerivWithinAt (fun u ↦ Real.sin (δ u))
        (Real.cos (δ s) * (v / ρ s * Real.sin (γ s))) (Ico 0 T') s :=
      (Real.hasDerivAt_sin (δ s)).comp_hasDerivWithinAt s (hsol.hasDerivWithinAt_delta hs)
    refine (hdtan.add (hcρ.mul hdsinδ)).congr_deriv ?_
    rw [noCrossBarOmega_def, hsinγ]; field_simp [hρ_ne]; ring
  refine ((hdu.pow 2).add (hdζ.pow 2)).congr_deriv ?_
  field_simp [hρ_ne]; ring

private lemma rho_le_init_noCross {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s)) :
    ∀ s ∈ Ico 0 T', ρ s ≤ ρ₀ := fun s hs ↦ by
  have hsub : Icc 0 s ⊆ Ico 0 T' := fun u hu ↦ ⟨hu.1, hu.2.trans_lt hs.2⟩
  have hcont : ContinuousOn ρ (Icc 0 s) :=
    fun u hu ↦ (hsol.hasDerivWithinAt_rho (hsub hu)).continuousWithinAt.mono hsub
  have hd : ∀ u ∈ Ioo 0 s, HasDerivAt ρ (-v * Real.cos (γ u)) u := fun u hu ↦
    (hsol.hasDerivWithinAt_rho ⟨hu.1.le, hu.2.trans hs.2⟩).hasDerivAt
      (Ico_mem_nhds hu.1 (hu.2.trans hs.2))
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont
    (fun u hu ↦
      (hd u (by simpa only [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have hu' : u ∈ Ioo 0 s := by simpa only [interior_Icc] using hu
      rw [(hd u hu').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le)
        (hcos_pos u ⟨hu'.1.le, hu'.2.trans hs.2⟩).le)
  exact hsol.rho_zero ▸ hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1

private lemma noCross_lyapunov_bound {v c₁ c₂ ρ₀ δ₀ γ₀ T' : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hδ₀ : δ₀ ∈ Ioo (-Real.pi) Real.pi)
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ δ γ)
    (h_in : ∀ s ∈ Ico 0 T',
      δ s ∈ Ioo (-Real.pi) Real.pi ∧ γ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∀ s ∈ Ico 0 T',
      noCrossB (δ s) (γ s) ^ 2 ≤
        noCrossN1 c₁ c₂ ρ₀ * Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) *
          noCrossB δ₀ γ₀ ^ 2 ∧
      ρ s ≤ ρ₀ := by
  let c : ℝ := min c₁ c₂
  have hcos_pos : ∀ s ∈ Ico 0 T', 0 < Real.cos (γ s) :=
    fun s hs ↦ Real.cos_pos_of_mem_Ioo (h_in s hs).2
  have hρ_le := rho_le_init_noCross hv hsol hcos_pos
  let V : ℝ → ℝ := fun s ↦ (2 * Real.tan (δ s / 2)) ^ 2 + noCrossZeta c₁ (ρ s) (δ s) (γ s) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    -2 * (v * Real.cos (γ s) / ρ s ^ 2) *
      (c₁ * (2 * Real.tan (δ s / 2)) ^ 2 + c₂ * noCrossZeta c₁ (ρ s) (δ s) (γ s) ^ 2)
  have hV_ineq : ∀ s ∈ Ico 0 T',
      V' s ≤ (2 * c * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s := by
    intro s hs
    have hcos_s := hcos_pos s hs
    have hfactor : 0 ≤ 2 * (v * Real.cos (γ s) / ρ s ^ 2) := by positivity
    have hquad : c * V s ≤
        c₁ * (2 * Real.tan (δ s / 2)) ^ 2 + c₂ * noCrossZeta c₁ (ρ s) (δ s) (γ s) ^ 2 := by
      dsimp only [V, c]
      nlinarith [min_le_left c₁ c₂, min_le_right c₁ c₂, sq_nonneg (2 * Real.tan (δ s / 2)),
        sq_nonneg (noCrossZeta c₁ (ρ s) (δ s) (γ s))]
    have hmul := mul_le_mul_of_nonneg_left hquad hfactor
    dsimp only [V']
    linarith [show (2 * c * (-v * Real.cos (γ s)) / ρ s ^ 2) * V s =
      -(2 * (v * Real.cos (γ s) / ρ s ^ 2) * (c * V s)) by ring]
  have hV_comp := traj_le_exp_inv_of_deriv_le hsol.rho_zero
    (fun s hs ↦ hsol.rho_pos hs) (noCross_lyapunov_deriv hsol h_in)
    (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) hV_ineq
  intro s hs
  have hρs_pos := hsol.rho_pos hs
  have hV0_le : V 0 ≤ (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * noCrossB δ₀ γ₀ ^ 2 := by
    dsimp only [V]; rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero]
    exact zeta_lyap_le_noCrossB_sq c₁ ρ₀ hδ₀ γ₀
  have hexp_split : Real.exp (2 * c * (1 / ρ₀ - 1 / ρ s)) =
      Real.exp (2 * c / ρ₀) * Real.exp (-c / ρ s) *
        Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) := by
    rw [← Real.exp_add, ← Real.exp_add, noCrossBeta1_def]; congr 1
    dsimp only [c]; field_simp [hρ₀.ne', hρs_pos.ne']; ring
  have habsorb : (2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-c / ρ s) ≤
      2 + 4 * c₁ ^ 2 / c ^ 2 := by
    have hexp_le_one : Real.exp (-c / ρ s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hρs_pos.le)
    have hmul_sq := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le hc hρs_pos)
      (show 0 ≤ 2 * c₁ ^ 2 by positivity)
    calc
      (2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-c / ρ s)
        = 2 * Real.exp (-c / ρ s) + 2 * c₁ ^ 2 * ((1 / ρ s ^ 2) * Real.exp (-c / ρ s)) := by ring
      _ ≤ 2 * 1 + 2 * c₁ ^ 2 * (2 / c ^ 2) := by linarith
      _ = 2 + 4 * c₁ ^ 2 / c ^ 2 := by ring
  refine ⟨?_, hρ_le s hs⟩
  have hp1 : 0 ≤ 2 + 2 * c₁ ^ 2 / ρ s ^ 2 := by positivity
  have hstep1 := (noCrossB_sq_le_zeta_lyap c₁ (ρ s) (h_in s hs).1 (γ s)).trans
    (mul_le_mul_of_nonneg_left
      ((hV_comp s hs).trans (mul_le_mul_of_nonneg_right hV0_le (Real.exp_nonneg _))) hp1)
  rw [hexp_split] at hstep1
  refine hstep1.trans ?_
  rw [noCrossN1_def]
  have hrest_nonneg : 0 ≤ (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * c / ρ₀) *
      Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right habsorb hrest_nonneg
  dsimp only [c] at hmul ⊢
  linarith [show (2 + 2 * c₁ ^ 2 / ρ s ^ 2) *
      (((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * noCrossB δ₀ γ₀ ^ 2) *
        (Real.exp (2 * min c₁ c₂ / ρ₀) * Real.exp (-min c₁ c₂ / ρ s) *
          Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)))) =
    ((2 + 2 * c₁ ^ 2 / ρ s ^ 2) * Real.exp (-min c₁ c₂ / ρ s)) *
      ((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * min c₁ c₂ / ρ₀) *
        Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * noCrossB δ₀ γ₀ ^ 2) by ring,
    show (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        ((2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * Real.exp (2 * min c₁ c₂ / ρ₀) *
          Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * noCrossB δ₀ γ₀ ^ 2) =
      (2 + 2 * c₁ ^ 2 / ρ₀ ^ 2) * (2 + 4 * c₁ ^ 2 / min c₁ c₂ ^ 2) *
        Real.exp (2 * min c₁ c₂ / ρ₀) *
        Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ s / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 by ring]

private lemma abs_noCrossOmega_le {v c₁ c₂ ρ δ γ δ₀ γ₀ N₁ : ℝ}
    (hv : 0 ≤ v) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hρ : 0 < ρ) (hδ : δ ∈ Ioo (-Real.pi) Real.pi)
    (hcos : 0 < Real.cos γ) (hB_le : noCrossB δ γ ^ 2 ≤ N₁ * noCrossB δ₀ γ₀ ^ 2) :
    let M₄ := max 1 (N₁ / 4)
    |noCrossOmega v c₁ c₂ ρ δ γ| ≤
      v * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ γ *
        ((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) := by
  intro M₄
  let B := noCrossB δ γ
  let B₀ := noCrossB δ₀ γ₀
  have hB_nonneg : 0 ≤ B := noCrossB_nonneg δ γ
  have hB0_nonneg : 0 ≤ B₀ := noCrossB_nonneg δ₀ γ₀
  have h1B2 : 1 ≤ 1 + B₀ ^ 2 := by linarith [sq_nonneg B₀]
  have hM₄_pos : 0 < M₄ := zero_lt_one.trans_le (le_max_left 1 (N₁ / 4))
  have h2tan_le : |2 * Real.tan (δ / 2)| ≤ B := abs_two_tan_half_le_noCrossB δ γ
  have htan_le : |Real.tan γ| ≤ B := abs_tan_gamma_le_noCrossB δ γ
  have hsinδ_le : |Real.sin δ| ≤ B := abs_sin_le_noCrossB hδ γ
  have hcos_le : Real.cos γ ≤ 1 := Real.cos_le_one γ
  have hcos3_pos : 0 < Real.cos γ ^ 3 := pow_pos hcos 3
  have hcos3_le : Real.cos γ ^ 3 ≤ 1 := pow_le_one₀ hcos.le hcos_le
  have hsinγ_le : |Real.sin γ| ≤ (1 + B₀ ^ 2) * B := by
    have h1 : |Real.sin γ| ≤ B := by
      rw [show Real.sin γ = Real.cos γ * Real.tan γ by
        rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne'], abs_mul, abs_of_pos hcos]
      exact (mul_le_mul hcos_le htan_le (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    exact h1.trans (by nlinarith)
  have hsec_le : 1 + Real.tan (δ / 2) ^ 2 ≤ M₄ * (1 + B₀ ^ 2) := by
    have h4u : 4 * Real.tan (δ / 2) ^ 2 ≤ N₁ * B₀ ^ 2 := by
      have hsub : 4 * Real.tan (δ / 2) ^ 2 ≤ B ^ 2 := by
        dsimp only [B]; rw [noCrossB_sq]; linarith [sq_nonneg (Real.tan γ)]
      exact hsub.trans hB_le
    have hu : Real.tan (δ / 2) ^ 2 ≤ (N₁ / 4) * B₀ ^ 2 := by linarith
    have hm1 : 1 ≤ M₄ := le_max_left 1 (N₁ / 4)
    have hm2 : (N₁ / 4) * B₀ ^ 2 ≤ M₄ * B₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (N₁ / 4)) (sq_nonneg B₀)
    linarith
  have hterm0 : |(1 + Real.tan (δ / 2) ^ 2) * (2 * Real.tan (δ / 2))| ≤
      M₄ * (1 + B₀ ^ 2) * B := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hsec_le h2tan_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hζ_le : |noCrossZeta c₁ ρ δ γ| ≤ (1 + c₁ / ρ) * B := by
    rw [noCrossZeta_def]
    calc
      |Real.tan γ + (c₁ / ρ) * Real.sin δ| ≤ |Real.tan γ| + (c₁ / ρ) * |Real.sin δ| := by
        have h := abs_add_le (Real.tan γ) ((c₁ / ρ) * Real.sin δ)
        rwa [abs_mul, abs_of_nonneg (div_nonneg hc₁ hρ.le)] at h
      _ ≤ B + (c₁ / ρ) * B :=
        add_le_add htan_le (mul_le_mul_of_nonneg_left hsinδ_le (div_nonneg hc₁ hρ.le))
      _ = (1 + c₁ / ρ) * B := by ring
  have hcs_le : |Real.cos δ * Real.tan γ + Real.sin δ| ≤ 2 * B := calc
    |Real.cos δ * Real.tan γ + Real.sin δ| ≤ |Real.cos δ| * |Real.tan γ| + |Real.sin δ| :=
      (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ 1 * B + B :=
      add_le_add (mul_le_mul (Real.abs_cos_le_one _) htan_le (abs_nonneg _) zero_le_one) hsinδ_le
    _ = 2 * B := by ring
  have hfrac_le : |(c₁ * (Real.cos δ * Real.tan γ + Real.sin δ) + c₂ * noCrossZeta c₁ ρ δ γ) / ρ| ≤
      ((2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) * (1 + B₀ ^ 2) * B := by
    rw [abs_div, abs_of_pos hρ]
    have hnum : |c₁ * (Real.cos δ * Real.tan γ + Real.sin δ) + c₂ * noCrossZeta c₁ ρ δ γ| ≤
        c₁ * (2 * B) + c₂ * ((1 + c₁ / ρ) * B) := by
      calc
        |c₁ * (Real.cos δ * Real.tan γ + Real.sin δ) + c₂ * noCrossZeta c₁ ρ δ γ|
          ≤ c₁ * |Real.cos δ * Real.tan γ + Real.sin δ| + c₂ * |noCrossZeta c₁ ρ δ γ| := by
            have h := abs_add_le (c₁ * (Real.cos δ * Real.tan γ + Real.sin δ))
              (c₂ * noCrossZeta c₁ ρ δ γ)
            rwa [abs_mul c₁, abs_mul c₂, abs_of_nonneg hc₁, abs_of_nonneg hc₂] at h
        _ ≤ c₁ * (2 * B) + c₂ * ((1 + c₁ / ρ) * B) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs_le hc₁)
              (mul_le_mul_of_nonneg_left hζ_le hc₂)
    have hdiv := div_le_div_of_nonneg_right hnum hρ.le
    have hrew : (c₁ * (2 * B) + c₂ * ((1 + c₁ / ρ) * B)) / ρ =
        ((2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) * B := by field_simp [hρ.ne']; ring
    have hcoef_nonneg : 0 ≤ ((2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) * B := by positivity
    exact (hdiv.trans_eq hrew).trans
      ((le_mul_of_one_le_right hcoef_nonneg h1B2).trans_eq (by ring))
  have hbar_le : |noCrossBarOmega c₁ c₂ ρ δ γ| ≤
      (M₄ + (2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) * (1 + B₀ ^ 2) * B := by
    rw [noCrossBarOmega_def]
    exact ((abs_add_le _ _).trans (add_le_add hterm0 hfrac_le)).trans_eq (by ring)
  rw [noCrossOmega_def, abs_mul, abs_of_nonneg (div_nonneg hv hρ.le)]
  have hsum : |Real.sin γ + Real.cos γ ^ 3 * noCrossBarOmega c₁ c₂ ρ δ γ| ≤
      (1 + B₀ ^ 2) * B * ((1 + M₄) + (2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) := by
    calc
      |Real.sin γ + Real.cos γ ^ 3 * noCrossBarOmega c₁ c₂ ρ δ γ|
        ≤ |Real.sin γ| + Real.cos γ ^ 3 * |noCrossBarOmega c₁ c₂ ρ δ γ| := by
            have h := abs_add_le (Real.sin γ) (Real.cos γ ^ 3 * noCrossBarOmega c₁ c₂ ρ δ γ)
            rwa [abs_mul, abs_of_pos hcos3_pos] at h
      _ ≤ (1 + B₀ ^ 2) * B +
            1 * ((M₄ + (2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) * (1 + B₀ ^ 2) * B) :=
          add_le_add hsinγ_le (mul_le_mul hcos3_le hbar_le (abs_nonneg _) zero_le_one)
      _ = (1 + B₀ ^ 2) * B * ((1 + M₄) + (2 * c₁ + c₂) / ρ + (c₁ * c₂) / ρ ^ 2) := by ring
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hv hρ.le)).trans_eq
    (by dsimp only [B, B₀]; field_simp [hρ.ne'])

private lemma noCrossB_le_sqrt_mul_exp {B N₁ b q B₀ : ℝ}
    (hN₁ : 0 ≤ N₁) (hB₀ : 0 ≤ B₀) (hsq : B ^ 2 ≤ N₁ * Real.exp (-b / q) * B₀ ^ 2) :
    B ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by
  have hrhs : 0 ≤ Real.sqrt N₁ * Real.exp (-(b / 2) / q) * B₀ := by positivity
  have hexp_sq : Real.exp (-(b / 2) / q) ^ 2 = Real.exp (-b / q) := by
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  refine le_of_sq_le_sq (hsq.trans_eq ?_) hrhs
  rw [mul_pow, mul_pow, Real.sq_sqrt hN₁, hexp_sq]

private lemma exp_neg_div_le_exp_neg {b r ρ₀ : ℝ}
    (hb : 0 ≤ b) (hr : 0 < r) (hρ₀ : 0 < ρ₀) (hle : r ≤ ρ₀) :
    Real.exp (-b / (r / ρ₀)) ≤ Real.exp (-b) := by
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonpos_left (one_le_one_div (div_pos hr hρ₀) ((div_le_one hρ₀).mpr hle))
    (neg_nonpos.mpr hb)
  linarith [show -b * (1 / (r / ρ₀)) = -b / (r / ρ₀) by ring]

private lemma abs_noCrossOmega_le_exp {v c₁ c₂ ρ ρ₀ δ γ δ₀ γ₀ : ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ)
    (hδ : δ ∈ Ioo (-Real.pi) Real.pi) (hcos : 0 < Real.cos γ)
    (hB_sq : noCrossB δ γ ^ 2 ≤
      noCrossN1 c₁ c₂ ρ₀ * Real.exp (-noCrossBeta1 c₁ c₂ ρ₀ / (ρ / ρ₀)) * noCrossB δ₀ γ₀ ^ 2) :
    |noCrossOmega v c₁ c₂ ρ δ γ| ≤
      v * noCrossN2 c₁ c₂ ρ₀ * Real.exp (-noCrossBeta2 c₁ c₂ ρ₀ / (ρ / ρ₀)) *
        (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀ := by
  let β₁ := noCrossBeta1 c₁ c₂ ρ₀
  let β₂ := noCrossBeta2 c₁ c₂ ρ₀
  let N₁ := noCrossN1 c₁ c₂ ρ₀
  let N₂ := noCrossN2 c₁ c₂ ρ₀
  have hc₁ : 0 ≤ c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂ : 0 ≤ c₂ := by linarith [min_le_right c₁ c₂]
  have hN₁_pos : 0 < N₁ := noCrossN1_pos c₁ c₂ ρ₀
  have hβ₁_pos : 0 < β₁ := noCrossBeta1_pos hc hρ₀
  have hB0_nonneg : 0 ≤ noCrossB δ₀ γ₀ := noCrossB_nonneg δ₀ γ₀
  have hB_unsq := noCrossB_le_sqrt_mul_exp hN₁_pos.le hB0_nonneg hB_sq
  have hB_N₁ : noCrossB δ γ ^ 2 ≤ N₁ * noCrossB δ₀ γ₀ ^ 2 := by
    have hexp_le_one : Real.exp (-β₁ / (ρ / ρ₀)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₁_pos.le) (div_nonneg hρ.le hρ₀.le))
    calc
      noCrossB δ γ ^ 2 ≤ N₁ * Real.exp (-β₁ / (ρ / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 := hB_sq
      _ ≤ N₁ * 1 * noCrossB δ₀ γ₀ ^ 2 := by gcongr
      _ = N₁ * noCrossB δ₀ γ₀ ^ 2 := by ring
  let c₄ : ℝ := min c₁ c₂ / 4
  have hc₄_pos : 0 < c₄ := by dsimp only [c₄]; positivity
  have hexp_split : Real.exp (-(β₁ / 2) / (ρ / ρ₀)) =
      Real.exp (-c₄ / ρ) * Real.exp (-β₂ / (ρ / ρ₀)) := by
    rw [← Real.exp_add]; congr 1
    dsimp only [β₁, β₂, c₄]; rw [noCrossBeta1_def, noCrossBeta2_def]
    field_simp [hρ₀.ne', hρ.ne']; ring
  let M₄ : ℝ := max 1 (N₁ / 4)
  have hM₄_pos : 0 < M₄ := zero_lt_one.trans_le (le_max_left 1 (N₁ / 4))
  have habsorb :
      ((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) * Real.exp (-c₄ / ρ) ≤
      4 * (1 + M₄) / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
        384 * c₁ * c₂ / min c₁ c₂ ^ 3 := by
    have hm1 := mul_le_mul_of_nonneg_left (inv_mul_exp_neg_div_le hc₄_pos hρ)
      (show 0 ≤ 1 + M₄ by positivity)
    have hm2 := mul_le_mul_of_nonneg_left (inv_sq_mul_exp_neg_div_le hc₄_pos hρ)
      (show 0 ≤ 2 * c₁ + c₂ by positivity)
    have hm3 := mul_le_mul_of_nonneg_left (inv_cube_mul_exp_neg_div_le hc₄_pos hρ)
      (mul_nonneg hc₁ hc₂)
    have hrew1 : ((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) *
        Real.exp (-c₄ / ρ) =
        (1 + M₄) * ((1 / ρ) * Real.exp (-c₄ / ρ)) +
          (2 * c₁ + c₂) * ((1 / ρ ^ 2) * Real.exp (-c₄ / ρ)) +
          (c₁ * c₂) * ((1 / ρ ^ 3) * Real.exp (-c₄ / ρ)) := by ring
    have hrew2 : (1 + M₄) * (1 / c₄) + (2 * c₁ + c₂) * (2 / c₄ ^ 2) +
        (c₁ * c₂) * (6 / c₄ ^ 3) =
        4 * (1 + M₄) / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
          384 * c₁ * c₂ / min c₁ c₂ ^ 3 := by
      dsimp only [c₄]; field_simp [hc.ne']; ring
    linarith
  have hN₂_ge : Real.sqrt N₁ *
      (4 * (1 + M₄) / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
        384 * c₁ * c₂ / min c₁ c₂ ^ 3) ≤ N₂ := by
    dsimp only [N₂, M₄, N₁]; rw [noCrossN2_def]; exact le_max_right _ _
  have hpoly_nonneg :
      0 ≤ (1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3 := by positivity
  calc
    |noCrossOmega v c₁ c₂ ρ δ γ|
      ≤ v * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ γ *
          ((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) :=
        abs_noCrossOmega_le hv.le hc₁ hc₂ hρ hδ hcos hB_N₁
    _ ≤ v * (1 + noCrossB δ₀ γ₀ ^ 2) *
          (Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ / ρ₀)) * noCrossB δ₀ γ₀) *
          ((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) := by gcongr
    _ = (Real.sqrt N₁ * (((1 + M₄) / ρ + (2 * c₁ + c₂) / ρ ^ 2 + (c₁ * c₂) / ρ ^ 3) *
          Real.exp (-c₄ / ρ))) *
          (v * Real.exp (-β₂ / (ρ / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀) := by
        rw [hexp_split]; ring
    _ ≤ (Real.sqrt N₁ * (4 * (1 + M₄) / min c₁ c₂ + 32 * (2 * c₁ + c₂) / min c₁ c₂ ^ 2 +
          384 * c₁ * c₂ / min c₁ c₂ ^ 3)) *
          (v * Real.exp (-β₂ / (ρ / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀) := by
        gcongr
    _ ≤ N₂ * (v * Real.exp (-β₂ / (ρ / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀) := by
        gcongr
    _ = v * N₂ * Real.exp (-β₂ / (ρ / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀ := by
        ring

/-- **A-priori estimates for the non-crossing Dubins controller**: along any closed-loop polar
trajectory `(ρ, δ, γ)` on `[0, T)` under `Papers.arxiv_2509_25571.noCrossOmega v c₁ c₂` starting
from `ρ₀ > 0`,
`δ₀ ∈ (-π, π)`, and `γ₀ ∈ (-π / 2, π / 2)` with `0 < v` and `0 < min c₁ c₂`, using the explicit
constants `β₁ = noCrossBeta1 c₁ c₂ ρ₀`, `β₂ = noCrossBeta2 c₁ c₂ ρ₀`, `N₁ = noCrossN1 c₁ c₂ ρ₀`,
`N₂ = noCrossN2 c₁ c₂ ρ₀`, and horizon `t₁ = noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁`, the horizon
satisfies `T ≤ t₁`, both angles remain trapped strictly inside `(-π, π) × (-π / 2, π / 2)` via
two-angle bootstrap invariance so the Cartesian position never crosses the positive target ray, and
both singular distance-ratio bounds and linear-horizon distance, state-norm, and steering decay
bounds hold. -/
theorem dubins_ft_stabilize3_apriori {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {ρ δ γ : ℝ → ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hδ₀ : δ₀ ∈ Ioo (-Real.pi) Real.pi)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hsol : IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ) :
    let β₁ := noCrossBeta1 c₁ c₂ ρ₀
    let β₂ := noCrossBeta2 c₁ c₂ ρ₀
    let N₁ := noCrossN1 c₁ c₂ ρ₀
    let N₂ := noCrossN2 c₁ c₂ ρ₀
    let t₁ := noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁
    T ≤ t₁ ∧
      (∀ t ∈ Ico 0 T,
        |δ t| ≤ 2 * Real.arctan (Real.sqrt N₁ * Real.exp (-β₁ / 2) * noCrossB δ₀ γ₀ / 2) ∧
          δ t ∈ Ioo (-Real.pi) Real.pi ∧
        |γ t| ≤ Real.arctan (Real.sqrt N₁ * Real.exp (-β₁ / 2) * noCrossB δ₀ γ₀) ∧
          γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos (γ t) ∧
          ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0)) ∧
      (∀ t ∈ Ico 0 T,
        noCrossB (δ t) (γ t) ^ 2 ≤
          N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 ∧
        |noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀) ∧
      ∀ t ∈ Ico 0 (min t₁ T),
        ρ t ≤ ρ₀ * (1 - t / t₁) ∧
        noCrossB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁ / (1 - t / t₁)) * noCrossB δ₀ γ₀ ^ 2 ∧
        |noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
          v * N₂ * Real.exp (-β₂ / (1 - t / t₁)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀ ∧
        δ t ∈ Ioo (-Real.pi) Real.pi ∧
        ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0) := by
  intro β₁ β₂ N₁ N₂ t₁
  have hN₁_pos : 0 < N₁ := noCrossN1_pos c₁ c₂ ρ₀
  have hβ₁_pos : 0 < β₁ := noCrossBeta1_pos hc hρ₀
  have hβ₂_pos : 0 < β₂ := noCrossBeta2_pos hc hρ₀
  have hB0_nonneg : 0 ≤ noCrossB δ₀ γ₀ := noCrossB_nonneg δ₀ γ₀
  let R : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * noCrossB δ₀ γ₀
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_half_nonneg : 0 ≤ R / 2 := div_nonneg hR_nonneg zero_le_two
  have hR_sq : R ^ 2 = N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2 := by
    dsimp only [R]
    have hexp_sq : Real.exp (-β₁ / 2) ^ 2 = Real.exp (-β₁) := by
      rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hN₁_pos.le, hexp_sq]
  have hboot := abs_delta_gamma_le_arctan_of_bootstrap (K₁ := (R / 2) ^ 2) (K₂ := R ^ 2)
    hsol.continuousOn_delta hsol.continuousOn_gamma
    (hsol.delta_zero.symm ▸ hδ₀) (hsol.gamma_zero.symm ▸ hγ₀)
    (sq_nonneg (R / 2)) (sq_nonneg R) fun t' ht' h_sub s hs ↦ by
      obtain ⟨hB_sub, hρ_sub⟩ :=
        noCross_lyapunov_bound hv hc hρ₀ hδ₀ (hsol.restrict ht'.1 ht'.2) h_sub s hs
      have hexp_le := exp_neg_div_le_exp_neg hβ₁_pos.le
        (hsol.rho_pos ⟨hs.1, hs.2.trans_le ht'.2⟩) hρ₀ hρ_sub
      have hB_le_R : noCrossB (δ s) (γ s) ^ 2 ≤ R ^ 2 :=
        hB_sub.trans ((by gcongr : N₁ * Real.exp (-β₁ / (ρ s / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 ≤
          N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2).trans_eq hR_sq.symm)
      rw [noCrossB_sq] at hB_le_R
      refine ⟨?_, by linarith [sq_nonneg (Real.tan (δ s / 2))]⟩
      have h4 : 4 * Real.tan (δ s / 2) ^ 2 ≤ R ^ 2 := by
        linarith [sq_nonneg (Real.tan (γ s))]
      linarith [show (R / 2) ^ 2 = R ^ 2 / 4 by ring]
  have h_in_all : ∀ t ∈ Ico 0 T,
      δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht ↦ ⟨(hboot t ht).2.1, (hboot t ht).2.2.2.1⟩
  have hlyap := noCross_lyapunov_bound hv hc hρ₀ hδ₀ hsol h_in_all
  have h_angles : ∀ t ∈ Ico 0 T,
      |δ t| ≤ 2 * Real.arctan (R / 2) ∧ δ t ∈ Ioo (-Real.pi) Real.pi ∧
        |γ t| ≤ Real.arctan R ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        0 < Real.cos (γ t) ∧
        ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0) := fun t ht ↦ by
    obtain ⟨habsδ, hδ_mem, habsγ, hγ_mem, hcosγ⟩ := hboot t ht
    rw [Real.sqrt_sq hR_half_nonneg] at habsδ
    rw [Real.sqrt_sq hR_nonneg] at habsγ
    exact ⟨habsδ, hδ_mem, habsγ, hγ_mem, hcosγ,
      no_crossing_target_line (hsol.rho_pos ht) hδ_mem⟩
  have hB_const : ∀ t ∈ Ico 0 T, noCrossB (δ t) (γ t) ^ 2 ≤ R ^ 2 := fun t ht ↦ by
    have hexp_le := exp_neg_div_le_exp_neg hβ₁_pos.le (hsol.rho_pos ht) hρ₀ (hlyap t ht).2
    exact (hlyap t ht).1.trans
      ((by gcongr : N₁ * Real.exp (-β₁ / (ρ t / ρ₀)) * noCrossB δ₀ γ₀ ^ 2 ≤
        N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2).trans_eq hR_sq.symm)
  have hω_ratio : ∀ t ∈ Ico 0 T,
      |noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
        v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀ :=
    fun t ht ↦ abs_noCrossOmega_le_exp hv hc hρ₀ (hsol.rho_pos ht) (h_in_all t ht).1
      (h_angles t ht).2.2.2.2.1 (hlyap t ht).1
  have htan_const : ∀ t ∈ Ico 0 T,
      Real.tan (γ t) ^ 2 ≤ N₁ * Real.exp (-β₁) * noCrossB δ₀ γ₀ ^ 2 := fun t ht ↦ by
    have htan_le : Real.tan (γ t) ^ 2 ≤ noCrossB (δ t) (γ t) ^ 2 := by
      rw [noCrossB_sq]; linarith [sq_nonneg (Real.tan (δ t / 2))]
    exact htan_le.trans ((hB_const t ht).trans_eq hR_sq)
  have hρ_lin : ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / t₁) := by
    simpa only [t₁, noCrossHorizon_def] using rho_le_linear_of_tan_sq_le hv hρ₀ (by positivity)
      hsol.rho_zero (fun t ht ↦ hsol.hasDerivWithinAt_rho ht)
      (fun t ht ↦ (h_angles t ht).2.2.2.2.1) htan_const
  have hT_le : T ≤ t₁ := by
    by_contra hgt
    have ht₁_pos := noCrossHorizon_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁
    have ht₁_mem : t₁ ∈ Ico 0 T := ⟨ht₁_pos.le, not_le.mp hgt⟩
    have h1 := hsol.rho_pos ht₁_mem
    have h2 := hρ_lin t₁ ht₁_mem
    rw [div_self ht₁_pos.ne', sub_self, mul_zero] at h2
    linarith
  refine ⟨hT_le, h_angles, fun t ht ↦ ⟨(hlyap t ht).1, hω_ratio t ht⟩, fun t ht ↦ ?_⟩
  have ht_T : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hq_lin : ρ t / ρ₀ ≤ 1 - t / t₁ := (div_le_iff₀ hρ₀).mpr (by linarith [hρ_lin t ht_T])
  have hinv_le := one_div_le_one_div_of_le (div_pos (hsol.rho_pos ht_T) hρ₀) hq_lin
  have hexp_mon : ∀ {b : ℝ}, 0 ≤ b →
      Real.exp (-b / (ρ t / ρ₀)) ≤ Real.exp (-b / (1 - t / t₁)) := fun {b} hb ↦ by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left hinv_le (neg_nonpos.mpr hb)
    linarith [show -b * (1 / (ρ t / ρ₀)) = -b / (ρ t / ρ₀) by ring,
      show -b * (1 / (1 - t / t₁)) = -b / (1 - t / t₁) by ring]
  have hN₂_nonneg : 0 ≤ N₂ := (noCrossN2_pos c₁ c₂ ρ₀).le
  refine ⟨hρ_lin t ht_T, (hlyap t ht_T).1.trans ?_, (hω_ratio t ht_T).trans ?_,
    (h_angles t ht_T).2.1, (h_angles t ht_T).2.2.2.2.2⟩
  · have hm := hexp_mon hβ₁_pos.le; gcongr
  · have hm := hexp_mon hβ₂_pos.le; gcongr

end NoCrossAnalysis

/-! ## 3. Maximal Non-Crossing Deadbeat Parking, Witness, and Sharpness -/

section NoCrossParking

private lemma tendsto_exp_neg_div_zero {r : ℝ → ℝ} {b T : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hr_pos : ∀ t ∈ Ico 0 T, 0 < r t)
    (hr_tend : Tendsto r (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t ↦ Real.exp (-b / r t)) (𝓝[<] T) (𝓝 0) := by
  have hupper : Tendsto (fun t ↦ (1 / b) * r t) (𝓝[<] T) (𝓝 0) := by
    simpa only [mul_zero] using hr_tend.const_mul (1 / b)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ Real.exp_nonneg _) ?_ hupper
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hrt := hr_pos t ⟨ht.1.le, ht.2⟩
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (inv_mul_exp_neg_div_le hb hrt) hrt.le)
  field_simp [hrt.ne']

private lemma tendsto_delta_gamma_zero_of_tendsto_noCrossB {δ γ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hδ : ∀ t ∈ Ico 0 T, δ t ∈ Ioo (-Real.pi) Real.pi)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hB : Tendsto (fun t ↦ noCrossB (δ t) (γ t)) (𝓝[<] T) (𝓝 0)) :
    Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) := by
  have h2tan_half : Tendsto (fun t ↦ 2 * Real.tan (δ t / 2)) (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_two_tan_half_le_noCrossB (δ t) (γ t)) hB
  have htan_half : Tendsto (fun t ↦ Real.tan (δ t / 2)) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      h2tan_half.div_const 2
  have harctan_half : Tendsto (fun t ↦ 2 * Real.arctan (Real.tan (δ t / 2))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero, mul_zero] using
      ((Real.continuous_arctan.tendsto 0).comp htan_half).const_mul 2
  have hδ_tend : Tendsto δ (𝓝[<] T) (𝓝 0) := by
    refine harctan_half.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have ht_in := hδ t ⟨ht.1.le, ht.2⟩
    rw [Real.arctan_tan (by linarith [ht_in.1]) (by linarith [ht_in.2])]; ring
  have htanγ : Tendsto (fun t ↦ Real.tan (γ t)) (𝓝[<] T) (𝓝 0) := squeeze_zero_norm'
    (eventually_nhdsWithin_of_forall fun t _ ↦ abs_tan_gamma_le_noCrossB (δ t) (γ t)) hB
  have harctanγ : Tendsto (fun t ↦ Real.arctan (Real.tan (γ t))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp htanγ
  refine ⟨hδ_tend, harctanγ.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  exact Real.arctan_tan (hγ t ⟨ht.1.le, ht.2⟩).1 (hγ t ⟨ht.1.le, ht.2⟩).2

private lemma contDiffOn_noCrossClosedLoopVec (v c₁ c₂ : ℝ) :
    ContDiffOn ℝ 1 (polarClosedLoopVec (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂))
      {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Ioo (-Real.pi) Real.pi ∧
        z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
  let Ω : Set (Fin 3 → ℝ) :=
    {z : Fin 3 → ℝ | 0 < z 0 ∧ z 1 ∈ Ioo (-Real.pi) Real.pi ∧
      z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  refine contDiffOn_polarClosedLoopVec (fun z hz ↦ hz.1.ne') contDiffOn_const ?_
  have hz0 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 0) Ω := (contDiffOn_pi.mp contDiffOn_id) 0
  have hz1 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 1) Ω := (contDiffOn_pi.mp contDiffOn_id) 1
  have hz2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2) Ω := (contDiffOn_pi.mp contDiffOn_id) 2
  have hsin1 := Real.contDiff_sin.contDiffOn.comp hz1 (mapsTo_univ _ _)
  have hcos1 := Real.contDiff_cos.contDiffOn.comp hz1 (mapsTo_univ _ _)
  have hsin2 := Real.contDiff_sin.contDiffOn.comp hz2 (mapsTo_univ _ _)
  have hcos2 := Real.contDiff_cos.contDiffOn.comp hz2 (mapsTo_univ _ _)
  have htan2 : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.tan (z 2)) Ω :=
    (hsin2.div hcos2 fun z hz ↦ (Real.cos_pos_of_mem_Ioo hz.2.2).ne').congr
      fun z _ ↦ Real.tan_eq_sin_div_cos (z 2)
  have htan_h : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ Real.tan (z 1 / 2)) Ω :=
    ((Real.contDiff_sin.contDiffOn.comp (hz1.div_const 2) (mapsTo_univ _ _)).div
      (Real.contDiff_cos.contDiffOn.comp (hz1.div_const 2) (mapsTo_univ _ _))
      fun z hz ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩).ne').congr
      fun z _ ↦ Real.tan_eq_sin_div_cos (z 1 / 2)
  have hζ : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ noCrossZeta c₁ (z 0) (z 1) (z 2)) Ω :=
    htan2.add ((contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul hsin1)
  have hbar : ContDiffOn ℝ 1 (fun z : Fin 3 → ℝ ↦ noCrossBarOmega c₁ c₂ (z 0) (z 1) (z 2)) Ω :=
    ((contDiffOn_const.add (htan_h.pow 2)).mul (contDiffOn_const.mul htan_h)).add
      (((contDiffOn_const.mul ((hcos1.mul htan2).add hsin1)).add (contDiffOn_const.mul hζ)).div
        hz0 fun z hz ↦ hz.1.ne')
  exact (contDiffOn_const.div hz0 fun z hz ↦ hz.1.ne').mul (hsin2.add ((hcos2.pow 3).mul hbar))

/-- **Half-global non-crossing smooth finite-time deadbeat parking**: for any constant forward
velocity `0 < v`, positive gains `0 < min c₁ c₂`, and initial radial distance `0 < ρ₀`, there exist
decay rates `β₁ ≥ β₂ > 0` and prefactors `N₂ ≥ N₁ > 0` such that for every initial polar angle
`δ₀ ∈ (-π, π)` and line-of-sight angle `γ₀ ∈ (-π / 2, π / 2)` there exist a unique maximal
deadbeat parking horizon `0 < T ≤ noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁` and a closed-loop trajectory
`(ρ, δ, γ)` under `Papers.arxiv_2509_25571.noCrossOmega v c₁ c₂` such that `(ρ, δ, γ)` stays
strictly in
`(-π, π) × (-π / 2, π / 2)` and never crosses the positive target ray `{(x, y) | 0 < x ∧ y = 0}`,
`(ρ, δ, γ, ω) → 0` as `t → T⁻`, `(ρ T, δ T, γ T) = (0, 0, 0)`, and the linear-horizon distance,
exponential squared-norm, and steering decay bounds hold on `[0, min t₁ T)`. -/
theorem dubins_ft_stabilize3 {v c₁ c₂ ρ₀ : ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) (hρ₀ : 0 < ρ₀) :
    ∃ β₁ β₂ N₁ N₂ : ℝ,
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      ∀ (δ₀ γ₀ : ℝ),
        δ₀ ∈ Ioo (-Real.pi) Real.pi →
        γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
        ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
          0 < T ∧ T ≤ noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁ ∧
          IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T ρ δ γ ∧
          (∀ t ∈ Ico 0 T,
            δ t ∈ Ioo (-Real.pi) Real.pi ∧
            γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
            ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0)) ∧
          Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
          Tendsto (fun t ↦ noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
          ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 ∧
          (∀ (T' : ℝ) (ρ' δ' γ' : ℝ → ℝ),
            IsClosedLoopPolarSolOn (fun _ _ _ ↦ v) (noCrossOmega v c₁ c₂) ρ₀ δ₀ γ₀ T' ρ' δ' γ' →
            T' ≤ T ∧ EqOn ρ' ρ (Ico 0 T') ∧ EqOn δ' δ (Ico 0 T') ∧ EqOn γ' γ (Ico 0 T')) ∧
          ∀ t ∈ Ico 0 (min (noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁) T),
            ρ t ≤ ρ₀ * (1 - t / noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁) ∧
            noCrossB (δ t) (γ t) ^ 2 ≤
              N₁ * Real.exp (-β₁ / (1 - t / noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁)) *
                noCrossB δ₀ γ₀ ^ 2 ∧
            |noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)| ≤
              v * N₂ * Real.exp (-β₂ / (1 - t / noCrossHorizon ρ₀ δ₀ γ₀ v β₁ N₁)) *
                (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀ ∧
            ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0) := by
  let β₁ := noCrossBeta1 c₁ c₂ ρ₀
  let β₂ := noCrossBeta2 c₁ c₂ ρ₀
  let N₁ := noCrossN1 c₁ c₂ ρ₀
  let N₂ := noCrossN2 c₁ c₂ ρ₀
  have hβ₁_pos : 0 < β₁ := noCrossBeta1_pos hc hρ₀
  have hβ₂_pos : 0 < β₂ := noCrossBeta2_pos hc hρ₀
  have hN₁_pos : 0 < N₁ := noCrossN1_pos c₁ c₂ ρ₀
  refine ⟨β₁, β₂, N₁, N₂, noCrossBeta2_le_noCrossBeta1 hc hρ₀, hβ₂_pos,
    noCrossN1_le_noCrossN2 c₁ c₂ ρ₀, hN₁_pos, fun δ₀ γ₀ hδ₀ hγ₀ ↦ ?_⟩
  let R : ℝ := Real.sqrt N₁ * Real.exp (-β₁ / 2) * noCrossB δ₀ γ₀
  let Kδγ : Set (ℝ × ℝ) :=
    Icc (-(2 * Real.arctan (R / 2))) (2 * Real.arctan (R / 2)) ×ˢ
      Icc (-Real.arctan R) (Real.arctan R)
  have hK_sub : Kδγ ⊆ Ioo (-Real.pi) Real.pi ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro ⟨d, g⟩ ⟨hd, hg⟩
    have harctan_half : Real.arctan (R / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two (R / 2)
    have harctan_full : Real.arctan R < Real.pi / 2 := Real.arctan_lt_pi_div_two R
    exact ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hmem, htend_ρ, hρT, hδT, hγT, hmax⟩ :=
    exists_maximal_closedLoopPolarSol isOpen_Ioo (contDiffOn_noCrossClosedLoopVec v c₁ c₂)
      hρ₀ hδ₀ hγ₀ (fun _ _ ↦ hv) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (noCrossHorizon_pos hρ₀ hv hN₁_pos.le δ₀ γ₀ β₁) fun T' ρ' δ' γ' _ hsol' _ ↦ by
        obtain ⟨hT'_le, h_all, _, _⟩ := dubins_ft_stabilize3_apriori hv hc hρ₀ hδ₀ hγ₀ hsol'
        exact ⟨hT'_le, fun t ht ↦ ⟨abs_le.mp (h_all t ht).1, abs_le.mp (h_all t ht).2.2.1⟩⟩
  obtain ⟨_, h_all, hratios, hbounds⟩ := dubins_ft_stabilize3_apriori hv hc hρ₀ hδ₀ hγ₀ hsol
  have hq_pos : ∀ t ∈ Ico 0 T, 0 < ρ t / ρ₀ := fun t ht ↦ div_pos (hsol.rho_pos ht) hρ₀
  have hq_tend : Tendsto (fun t ↦ ρ t / ρ₀) (𝓝[<] T) (𝓝 0) := by
    simpa only [zero_div] using htend_ρ.div_const ρ₀
  have hB_tend : Tendsto (fun t ↦ noCrossB (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp_half := tendsto_exp_neg_div_zero hT_pos (half_pos hβ₁_pos) hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ Real.sqrt N₁ * Real.exp (-(β₁ / 2) / (ρ t / ρ₀)) * noCrossB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hexp_half.const_mul (Real.sqrt N₁)).mul_const (noCrossB δ₀ γ₀)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ noCrossB_nonneg (δ t) (γ t))
      ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    exact noCrossB_le_sqrt_mul_exp hN₁_pos.le (noCrossB_nonneg δ₀ γ₀) (hratios t ⟨ht.1.le, ht.2⟩).1
  obtain ⟨hδ_tend, hγ_tend⟩ :=
    tendsto_delta_gamma_zero_of_tendsto_noCrossB hT_pos (fun t ht ↦ (hmem t ht).1)
      (fun t ht ↦ (hmem t ht).2) hB_tend
  have hω_tend : Tendsto (fun t ↦ noCrossOmega v c₁ c₂ (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) := by
    have hexp2 := tendsto_exp_neg_div_zero hT_pos hβ₂_pos hq_pos hq_tend
    have hupper : Tendsto
        (fun t ↦ v * N₂ * Real.exp (-β₂ / (ρ t / ρ₀)) * (1 + noCrossB δ₀ γ₀ ^ 2) * noCrossB δ₀ γ₀)
        (𝓝[<] T) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((hexp2.const_mul (v * N₂)).mul_const (1 + noCrossB δ₀ γ₀ ^ 2)).mul_const
          (noCrossB δ₀ γ₀)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht using (hratios t ⟨ht.1.le, ht.2⟩).2
  exact ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol,
    fun t ht ↦ ⟨(h_all t ht).2.1, (h_all t ht).2.2.2.1, (h_all t ht).2.2.2.2.2⟩,
    htend_ρ, hδ_tend, hγ_tend, hω_tend, hρT, hδT, hγT,
    fun T' ρ' δ' γ' hsol' ↦ by
      obtain ⟨_, h_all', _, _⟩ := dubins_ft_stabilize3_apriori hv hc hρ₀ hδ₀ hγ₀ hsol'
      exact hmax T' ρ' δ' γ' hsol'.pos hsol' fun t ht ↦
        ⟨(h_all' t ht).2.1, (h_all' t ht).2.2.2.1⟩,
    fun t ht ↦ ⟨(hbounds t ht).1, (hbounds t ht).2.1, (hbounds t ht).2.2.1,
      (hbounds t ht).2.2.2.2⟩⟩

/-- Concrete intended-domain witness for `Papers.arxiv_2509_25571.dubins_ft_stabilize3` at the
simulation parameters
`(v, c₁, c₂, ρ₀, δ₀, γ₀) = (1 / 5, 1, 15, 1, -π / 2, -π / 3)`. -/
theorem dubins_ft_stabilize3_witness :
    ∃ (β₁ β₂ N₁ N₂ T : ℝ) (ρ δ γ : ℝ → ℝ),
      β₁ ≥ β₂ ∧ β₂ > 0 ∧ N₂ ≥ N₁ ∧ N₁ > 0 ∧
      0 < T ∧ T ≤ noCrossHorizon 1 (-(Real.pi / 2)) (-(Real.pi / 3)) (1 / 5) β₁ N₁ ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 / 5 : ℝ))
        (noCrossOmega (1 / 5) 1 15)
        1 (-(Real.pi / 2)) (-(Real.pi / 3)) T ρ δ γ ∧
      (∀ t ∈ Ico 0 T,
        δ t ∈ Ioo (-Real.pi) Real.pi ∧
        ¬ (0 < polarCartX (ρ t) (δ t) ∧ polarCartY (ρ t) (δ t) = 0)) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧ Tendsto δ (𝓝[<] T) (𝓝 0) ∧ Tendsto γ (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ noCrossOmega (1 / 5) 1 15 (ρ t) (δ t) (γ t)) (𝓝[<] T) (𝓝 0) ∧
      ρ T = 0 ∧ δ T = 0 ∧ γ T = 0 := by
  obtain ⟨β₁, β₂, N₁, N₂, hβ, hβ₂, hN, hN₁, hall⟩ :=
    dubins_ft_stabilize3 (v := 1 / 5) (c₁ := 1) (c₂ := 15) (ρ₀ := 1)
      (by norm_num) (by norm_num) one_pos
  obtain ⟨T, ρ, δ, γ, hT_pos, hT_le, hsol, hsafe, hρ, hδ, hγ, hω, hρT, hδT, hγT, _, _⟩ :=
    hall (-(Real.pi / 2)) (-(Real.pi / 3))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨β₁, β₂, N₁, N₂, T, ρ, δ, γ, hβ, hβ₂, hN, hN₁, hT_pos, hT_le, hsol,
    fun t ht ↦ ⟨(hsafe t ht).1, (hsafe t ht).2.2⟩, hρ, hδ, hγ, hω, hρT, hδT, hγT⟩

private lemma exists_unit_noCross_sol {ρ₀ γ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hγ₀ : γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ (T : ℝ) (ρ δ γ : ℝ → ℝ),
      0 < T ∧ ρ₀ ≤ T ∧
      IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 : ℝ)) (noCrossOmega 1 1 1) ρ₀ 0 γ₀ T ρ δ γ ∧
      (∀ t ∈ Ico 0 T,
        δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      Tendsto ρ (𝓝[<] T) (𝓝 0) ∧
      ∀ t ∈ Ico 0 T, ρ₀ - t ≤ ρ t := by
  obtain ⟨_, _, _, _, _, _, _, _, hexists⟩ :=
    dubins_ft_stabilize3 (v := 1) (c₁ := 1) (c₂ := 1) (ρ₀ := ρ₀)
      one_pos (by norm_num) hρ₀
  obtain ⟨T, ρ, δ, γ, hT_pos, _, hsol, hsafe, htend_ρ, _, _, _, _, _, _, _, _⟩ :=
    hexists 0 γ₀ ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩ hγ₀
  have hρ_lower : ∀ s ∈ Ico 0 T, ρ₀ - s ≤ ρ s := fun s hs ↦ by
    have h :=
      rho_ge_sub_mul zero_le_one hsol.rho_zero (fun u hu ↦ hsol.hasDerivWithinAt_rho hu) s hs
    linarith
  have hlin_tend : Tendsto (fun s ↦ ρ₀ - s) (𝓝[<] T) (𝓝 (ρ₀ - T)) :=
    (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  have hle : ρ₀ - T ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlin_tend htend_ρ ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs using hρ_lower s ⟨hs.1.le, hs.2⟩
  exact ⟨T, ρ, δ, γ, hT_pos, by linarith, hsol,
    fun t ht ↦ ⟨(hsafe t ht).1, (hsafe t ht).2.1⟩, htend_ρ, hρ_lower⟩

private lemma exp_quarter_contradiction {β₁ ρ₀ N₁ ε : ℝ}
    (hβ₁ : 0 < β₁) (hρ₀ : 0 < ρ₀) (hN₁ : 0 < N₁) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hε_small : ε ≤ (β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2))))
    (hgap : Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε))) :
    False := by
  have hm := mul_le_mul_of_nonneg_right hgap (Real.exp_nonneg (3 * β₁ / (4 * ε)))
  have hlhs : Real.exp (-β₁ / (2 * ε)) * Real.exp (3 * β₁ / (4 * ε)) =
      Real.exp (β₁ / (4 * ε)) := by
    rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
  have hrhs : (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε)) *
      Real.exp (3 * β₁ / (4 * ε)) = N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by
    rw [mul_assoc (_ * N₁), ← Real.exp_add,
      show -3 * β₁ / (4 * ε) + 3 * β₁ / (4 * ε) = 0 by ring, Real.exp_zero]; ring
  have hexp_le : Real.exp (β₁ / (4 * ε)) ≤ N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by linarith
  have hx_nonneg : 0 ≤ β₁ / (4 * ε) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hx3 : (β₁ / (4 * ε)) ^ 3 / 6 ≤ N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) := by
    have hx2 : 0 ≤ (β₁ / (4 * ε)) ^ 2 / 2 := by positivity
    linarith
  have hm3 := mul_le_mul_of_nonneg_right hx3 (pow_nonneg hε.le 3)
  have hl3 : (β₁ / (4 * ε)) ^ 3 / 6 * ε ^ 3 = β₁ ^ 3 / 384 := by field_simp [hε.ne']; ring
  have hr3 : N₁ * (2 + 2 / (ρ₀ * ε) ^ 2) * ε ^ 3 = N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) := by
    field_simp [hρ₀.ne', hε.ne']
  have hpoly : β₁ ^ 3 / 384 ≤ N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) := by linarith
  have hε3_le : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε, show ε ≤ 1 by linarith]
  have hC_pos : 0 < N₁ * (2 + 2 / ρ₀ ^ 2) := by positivity
  have hL_pos : 0 < β₁ ^ 3 / 384 := by positivity
  have hrhs_lt : N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2) ≤ (β₁ ^ 3 / 384) / 2 := calc
    N₁ * (2 * ε ^ 3 + 2 * ε / ρ₀ ^ 2)
      ≤ N₁ * (2 * ε + 2 * ε / ρ₀ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hN₁.le
    _ = ε * (N₁ * (2 + 2 / ρ₀ ^ 2)) := by ring
    _ ≤ ((β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2)))) * (N₁ * (2 + 2 / ρ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_right hε_small hC_pos.le
    _ = (β₁ ^ 3 / 384) / 2 := by field_simp [hC_pos.ne']
  linarith

/-- **Sharpness of $\rho_0$-dependent exponential decay rates**: for `(v, c₁, c₂) = (1, 1, 1)`,
there do not exist $\rho_0$-independent constants `β₁ ≥ β₂ > 0` such that for every `ρ₀ > 0` some
`N₂ ≥ N₁ > 0` makes the linear-horizon squared-norm bound
`noCrossB (δ t) (γ t) ^ 2 ≤ N₁ * exp (-β₁ / (1 - t / t₁)) * noCrossB δ₀ γ₀ ^ 2`
hold across all initial angles `δ₀ ∈ (-π, π)`, `γ₀ ∈ (-π / 2, π / 2)` and maximal closed-loop
trajectories of `Papers.arxiv_2509_25571.noCrossOmega 1 1 1`. -/
theorem not_exists_rho0_indep_beta_noCross :
    ¬ ∃ β₁ β₂ : ℝ, β₁ ≥ β₂ ∧ β₂ > 0 ∧
      ∀ ρ₀ : ℝ, 0 < ρ₀ →
        ∃ N₁ N₂ : ℝ, N₂ ≥ N₁ ∧ N₁ > 0 ∧
          ∀ (δ₀ γ₀ : ℝ),
            δ₀ ∈ Ioo (-Real.pi) Real.pi →
            γ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
            ∀ (T : ℝ) (ρ δ γ : ℝ → ℝ),
              IsClosedLoopPolarSolOn (fun _ _ _ ↦ (1 : ℝ)) (noCrossOmega 1 1 1)
                ρ₀ δ₀ γ₀ T ρ δ γ →
              (∀ t ∈ Ico 0 T,
                δ t ∈ Ioo (-Real.pi) Real.pi ∧ γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
              Tendsto ρ (𝓝[<] T) (𝓝 0) →
              ∀ t ∈ Ico 0 (min (noCrossHorizon ρ₀ δ₀ γ₀ 1 β₁ N₁) T),
                noCrossB (δ t) (γ t) ^ 2 ≤
                  N₁ * Real.exp (-β₁ / (1 - t / noCrossHorizon ρ₀ δ₀ γ₀ 1 β₁ N₁)) *
                    noCrossB δ₀ γ₀ ^ 2 := by
  rintro ⟨β₁, β₂, hβ, hβ₂_pos, hforall_ρ₀⟩
  have hβ₁_pos : 0 < β₁ := hβ₂_pos.trans_le hβ
  have hρ₀_pos : 0 < 4 / β₁ := div_pos (by norm_num) hβ₁_pos
  obtain ⟨N₁, _, _, hN₁_pos, hclaim⟩ := hforall_ρ₀ (4 / β₁) hρ₀_pos
  obtain ⟨ρ₀, hρ₀_def⟩ : ∃ r : ℝ, r = 4 / β₁ := ⟨4 / β₁, rfl⟩
  rw [← hρ₀_def] at hρ₀_pos hclaim
  obtain ⟨ε, hε_def⟩ : ∃ e : ℝ,
      e = min (1 / 2) ((β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2)))) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; exact lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := hε_def ▸ min_le_left _ _
  have hε_small : ε ≤ (β₁ ^ 3 / 384) / (2 * (N₁ * (2 + 2 / ρ₀ ^ 2))) := hε_def ▸ min_le_right _ _
  obtain ⟨τ, hτ_def⟩ : ∃ s : ℝ, s = Real.sqrt ((ε / 3) / (N₁ * Real.exp (-β₁))) := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = (ε / 3) / (N₁ * Real.exp (-β₁)) := by
    rw [hτ_def]; exact Real.sq_sqrt (by positivity)
  have hδ₀_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hγ₀_mem : Real.arctan τ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt.mp (by rw [← Real.arctan_neg]; exact Real.arctan_lt_pi_div_two (-τ)),
      Real.arctan_lt_pi_div_two τ⟩
  obtain ⟨T, ρ, δ, γ, hT_pos, hρ₀_le_T, hsol, h_in, htend_ρ, hρ_lower⟩ :=
    exists_unit_noCross_sol hρ₀_pos hγ₀_mem
  obtain ⟨t₁, ht₁_def⟩ : ∃ h : ℝ, h = noCrossHorizon ρ₀ 0 (Real.arctan τ) 1 β₁ N₁ := ⟨_, rfl⟩
  have hB0_sq : noCrossB 0 (Real.arctan τ) ^ 2 = τ ^ 2 := by
    rw [noCrossB_sq, zero_div, Real.tan_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      Real.tan_arctan]
  have ht₁_eq : t₁ = ρ₀ * Real.sqrt (1 + ε / 3) := by
    rw [ht₁_def, noCrossHorizon_def, div_one, hB0_sq, hτ_sq]
    congr 2
    have hexp_ne : Real.exp (-β₁) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hN₁_pos.ne', hexp_ne]
  have hρ₀_le_t₁ : ρ₀ ≤ t₁ := by
    rw [ht₁_eq]
    have h1 : 1 ≤ Real.sqrt (1 + ε / 3) := Real.one_le_sqrt.mpr (by linarith)
    nlinarith
  have ht₁_le : t₁ ≤ ρ₀ * (1 + ε / 3) := by
    rw [ht₁_eq]
    have hsqrt_le : Real.sqrt (1 + ε / 3) ≤ 1 + ε / 3 := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_left hsqrt_le hρ₀_pos.le
  obtain ⟨t, ht_def⟩ : ∃ u : ℝ, u = ρ₀ * (1 - ε) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [ht_def]; exact mul_pos hρ₀_pos (by linarith)
  have ht_lt_ρ₀ : t < ρ₀ := by rw [ht_def]; nlinarith
  have ht_mem_T : t ∈ Ico 0 T := ⟨ht_pos.le, ht_lt_ρ₀.trans_le hρ₀_le_T⟩
  have hupper := hclaim 0 (Real.arctan τ) hδ₀_mem hγ₀_mem T ρ δ γ hsol h_in htend_ρ t
    ⟨ht_pos.le, ht_lt_ρ₀.trans_le (ht₁_def ▸ le_min hρ₀_le_t₁ hρ₀_le_T)⟩
  rw [← ht₁_def, hB0_sq] at hupper
  have hVt_eq := traj_eq_exp_inv_of_deriv_eq (a := 2) hT_pos hsol.rho_zero
    (fun s hs ↦ hsol.rho_pos hs)
    (fun s hs ↦ (noCross_lyapunov_deriv hsol h_in s hs).congr_deriv (by ring))
    (fun s hs ↦ hsol.hasDerivWithinAt_rho hs) (fun _ _ ↦ rfl) t ht_mem_T
  have hV0_eq : (2 * Real.tan (δ 0 / 2)) ^ 2 + noCrossZeta 1 (ρ 0) (δ 0) (γ 0) ^ 2 = τ ^ 2 := by
    rw [hsol.rho_zero, hsol.delta_zero, hsol.gamma_zero, noCrossZeta_def, zero_div, Real.tan_zero,
      Real.sin_zero, Real.tan_arctan]
    ring
  have hρt_ge : ρ₀ * ε ≤ ρ t := by linarith [hρ_lower t ht_mem_T]
  have hexp_low : Real.exp (-β₁ / (2 * ε)) ≤ Real.exp (2 * (1 / ρ₀ - 1 / ρ t)) := by
    apply Real.exp_le_exp.mpr
    have hinv_le := one_div_le_one_div_of_le (mul_pos hρ₀_pos hε_pos) hρt_ge
    have hrew : -2 / (ρ₀ * ε) = -β₁ / (2 * ε) := by
      rw [hρ₀_def]; field_simp [hβ₁_pos.ne', hε_pos.ne']; ring
    have hpos_term : 0 ≤ 2 / ρ₀ := by positivity
    linarith [show 2 * (1 / ρ₀ - 1 / ρ t) = 2 / ρ₀ - 2 * (1 / ρ t) by ring,
      show -2 * (1 / (ρ₀ * ε)) = -2 / (ρ₀ * ε) by ring]
  have hVt_low : τ ^ 2 * Real.exp (-β₁ / (2 * ε)) ≤
      (2 * Real.tan (δ t / 2)) ^ 2 + noCrossZeta 1 (ρ t) (δ t) (γ t) ^ 2 := by
    rw [hVt_eq, hV0_eq]; exact mul_le_mul_of_nonneg_left hexp_low (sq_nonneg τ)
  have hVt_le_B : (2 * Real.tan (δ t / 2)) ^ 2 + noCrossZeta 1 (ρ t) (δ t) (γ t) ^ 2 ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * noCrossB (δ t) (γ t) ^ 2 := by
    have hsq_le : (ρ₀ * ε) ^ 2 ≤ ρ t ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hρ₀_pos.le hε_pos.le) hρt_ge 2
    have hdiv_le : 2 * 1 ^ 2 / ρ t ^ 2 ≤ 2 / (ρ₀ * ε) ^ 2 := by
      rw [one_pow, mul_one]
      exact div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos (mul_pos hρ₀_pos hε_pos)) hsq_le
    exact (zeta_lyap_le_noCrossB_sq 1 (ρ t) (h_in t ht_mem_T).1 (γ t)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hρ₀_pos hρ₀_le_t₁
  have h1mt_pos : 0 < 1 - t / t₁ := by
    linarith [(div_lt_one ht₁_pos).mpr (ht_lt_ρ₀.trans_le hρ₀_le_t₁)]
  have h1mt_le : 1 - t / t₁ ≤ 4 * ε / 3 := by
    rw [show 1 - t / t₁ = (t₁ - t) / t₁ by field_simp [ht₁_pos.ne']]
    calc
      (t₁ - t) / t₁ ≤ (ρ₀ * (4 * ε / 3)) / t₁ :=
        div_le_div_of_nonneg_right (by linarith) ht₁_pos.le
      _ ≤ (ρ₀ * (4 * ε / 3)) / ρ₀ :=
          div_le_div_of_nonneg_left (by positivity) hρ₀_pos hρ₀_le_t₁
      _ = 4 * ε / 3 := mul_div_cancel_left₀ _ hρ₀_pos.ne'
  have hexp_high : Real.exp (-β₁ / (1 - t / t₁)) ≤ Real.exp (-3 * β₁ / (4 * ε)) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le h1mt_pos h1mt_le)
      (neg_nonpos.mpr hβ₁_pos.le)
    have hrew : -β₁ * (1 / (4 * ε / 3)) = -3 * β₁ / (4 * ε) := by field_simp [hε_pos.ne']
    linarith [show -β₁ * (1 / (1 - t / t₁)) = -β₁ / (1 - t / t₁) by ring]
  have hupper' : noCrossB (δ t) (γ t) ^ 2 ≤ N₁ * Real.exp (-3 * β₁ / (4 * ε)) * τ ^ 2 :=
    hupper.trans (by gcongr)
  have hcomb : τ ^ 2 * Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * (N₁ * Real.exp (-3 * β₁ / (4 * ε)) * τ ^ 2) :=
    hVt_low.trans (hVt_le_B.trans (mul_le_mul_of_nonneg_left hupper' (by positivity)))
  have hgap : Real.exp (-β₁ / (2 * ε)) ≤
      (2 + 2 / (ρ₀ * ε) ^ 2) * N₁ * Real.exp (-3 * β₁ / (4 * ε)) :=
    le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos hτ_pos)
  exact exp_quarter_contradiction hβ₁_pos hρ₀_pos hN₁_pos hε_pos hε_half hε_small hgap

end NoCrossParking

end Papers.arxiv_2509_25571
