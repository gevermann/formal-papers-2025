module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred M. Grundland, Javier de Lucas,
   Bartosz M. Zawora, "Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
   models", arXiv:2503.19842 (v1), https://arxiv.org/abs/2503.19842. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2503_19842.EnergyCasimir
public import Papers.arxiv_2503_19842.PoissonVariational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $(1+1)$-Dimensional Born-Infeld Gas Model and Energy-Casimir Stability

Formalization of Section 5 (`\section{Born-Infeld model}`, lines 524–602) of Grundland,
de Lucas, and Zawora, *"Stability analysis of the $(1+1)$-dimensional Nambu-Goto action gas
models"* (`arXiv:2503.19842v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Lagrangian formulation and elimination (Subsection 5.1)**: `bornInfeldLagrangianDensity`,
  `bornInfeldLagrangian`, `IsBornInfeldEulerLagrangeSol`, `bornInfeld_ansatz_first_eq`,
  `bornInfeld_ansatz_second_eq_eval`, `isBornInfeldEulerLagrangeSol_ansatz_iff`,
  `exists_counterexample_bornInfeld_ansatz_unit_speed`, and `bornInfeld_eliminated_eq`.
- **Hamiltonian formulation and non-relativistic limit (Subsection 5.2)**:
  `bornInfeldHamiltonianDensity`, `bornInfeldHamiltonian`, `bornInfeldHamVecField`,
  `IsBornInfeldHamiltonianSol`, `tendsto_bornInfeld_mass_flux_atTop`,
  `tendsto_bornInfeld_momentum_potential_atTop`, and `tendsto_bornInfeld_nonrelativistic_limit`.
- **Energy-Casimir stability algorithm for `c = a = 1` (Subsection 5.3)**:
  `firstVariationAt_bornInfeldHamiltonian_unit`, `bornInfeldHamiltonian_derivs_on_manifold`,
  `hydroBracketPairing_bornInfeld_unit_eq_zero`, `bornInfeldHamVecField_unit_eq_zero`,
  `bornInfeldCasimir`, `bornInfeldHamiltonian_add_casimir_on_manifold`,
  `firstVariationAt_bornInfeldCasimir`, `firstVariationAt_bornInfeldEnergyCasimir_eq_zero`,
  `bornInfeldHamiltonian_sub_eq_on_manifold`, `bornInfeldEnergyCasimir_sub_eq_on_manifold`,
  `exists_counterexample_bornInfeld_unscaled_Q1`, `bornInfeldQ1`,
  `bornInfeld_two_sided_quadratic_bounds`, and `bornInfeld_unit_lyapunov_stable_on_manifold`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.19842v1`):

- Subsection 5.1 (lines 528–548), Lagrangian density, equations of motion, stationary ansatz,
  and Born-Infeld wave equation `\eqref{eq:BornInfeld}`: `bornInfeldLagrangianDensity`,
  `bornInfeldLagrangian`, `IsBornInfeldEulerLagrangeSol`,
  `isBornInfeldEulerLagrangeSol_ansatz_iff`, and `bornInfeld_eliminated_eq`.
- Subsection 5.2 (lines 549–564), Hamiltonian `\eqref{Eq::BIHam}`, equations `\eqref{Eq::BIEq}`,
  and non-relativistic limit `c \to \infty` to the Chaplygin gas with `\lambda = a^2 / 2`:
  `bornInfeldHamiltonianDensity`, `bornInfeldHamiltonian`, `bornInfeldHamVecField`,
  `IsBornInfeldHamiltonianSol`, `tendsto_bornInfeld_mass_flux_atTop`, and
  `tendsto_bornInfeld_momentum_potential_atTop`.
- Subsection 5.3 (lines 565–602), Poisson bracket vanishing on `p\rho = 1`, Casimir functional,
  second-order remainder identity, quadratic form `Q_1`, and Lyapunov stability of `(1, 1)` on
  `p\rho = 1`: `bornInfeldCasimir`, `bornInfeldHamiltonian_sub_eq_on_manifold`,
  `bornInfeldEnergyCasimir_sub_eq_on_manifold`, `bornInfeldQ1`,
  `bornInfeld_two_sided_quadratic_bounds`, and `bornInfeld_unit_lyapunov_stable_on_manifold`.

## Formalization Notes

- In Subsection 5.1 (`main.tex` line 542), the ansatz
  `\theta(t, x) = \int_0^x (a / \rho(y))\,dy - t` solves the Lagrangian equations of motion if
  and only if `c^2 = 1`; for general `c`, the temporal coefficient must be `-c^2 t`, whereas
  unit temporal speed leaves residual `c^2 - 1 \neq 0` whenever `c^2 \neq 1`
  (`isBornInfeldEulerLagrangeSol_ansatz_iff`,
  `exists_counterexample_bornInfeld_ansatz_unit_speed`).
- In Subsection 5.3 (`main.tex` lines 595–601), because `H_C = H + C = (1 / 2) H` on
  `p\rho = 1`, the lower-bound quadratic form `Q_1` requires the factor `1 / 2`, namely
  `Q_1(\Delta\rho) = (1 / 2) \int (\Delta\rho^2 / \beta)\,dx`; omitting the `1 / 2` factor
  violates `Q_1(\Delta u) \le H_C(u) - H_C(u_e)` whenever `\beta > 1`
  (`exists_counterexample_bornInfeld_unscaled_Q1`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2503_19842

/-! ### 5.1 Lagrangian Formulation and Elimination -/

section LagrangianFormulation

/-- Pointwise Lagrangian density of the $(1+1)$-dimensional Born-Infeld gas model:
$L_{\mathrm{BI}}(\theta, \theta_t, \theta_x, \rho, \rho_t) = \theta\rho_t -
\sqrt{(\rho^2 c^2 + a^2)(c^2 + \theta_x^2)}$. -/
def bornInfeldLagrangianDensity (a c theta _theta_t theta_x rho rho_t : ℝ) : ℝ :=
  theta * rho_t - Real.sqrt ((rho ^ 2 * c ^ 2 + a ^ 2) * (c ^ 2 + theta_x ^ 2))

/-- Definitional unfolding of `bornInfeldLagrangianDensity`. -/
theorem bornInfeldLagrangianDensity_def (a c theta theta_t theta_x rho rho_t : ℝ) :
    bornInfeldLagrangianDensity a c theta theta_t theta_x rho rho_t =
      theta * rho_t - Real.sqrt ((rho ^ 2 * c ^ 2 + a ^ 2) * (c ^ 2 + theta_x ^ 2)) := rfl

/-- Spatial Lagrangian functional $L(t) = \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\left(\theta\partial_t\rho - \sqrt{(\rho^2 c^2 + a^2)(c^2 + (\partial_x\theta)^2)}\right)\,dx$
of the $(1+1)$-dimensional Born-Infeld model. -/
def bornInfeldLagrangian (a_int b_int a c : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in a_int..b_int,
    bornInfeldLagrangianDensity a c (theta t x) (deriv (fun s ↦ theta s x) t)
      (deriv (theta t) x) (rho t x) (deriv (fun s ↦ rho s x) t)

/-- Definitional unfolding of `bornInfeldLagrangian`. -/
theorem bornInfeldLagrangian_def (a_int b_int a c : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) :
    bornInfeldLagrangian a_int b_int a c theta rho t =
      ∫ x in a_int..b_int,
        bornInfeldLagrangianDensity a c (theta t x) (deriv (fun s ↦ theta s x) t)
          (deriv (theta t) x) (rho t x) (deriv (fun s ↦ rho s x) t) := rfl

/-- Over a degenerate spatial interval `[a_int, a_int]`, `bornInfeldLagrangian` vanishes. -/
@[simp, grind =]
theorem bornInfeldLagrangian_same (a_int a c : ℝ) (theta rho : ℝ → ℝ → ℝ) (t : ℝ) :
    bornInfeldLagrangian a_int a_int a c theta rho t = 0 := intervalIntegral.integral_same

/-- Predicate expressing that `(\theta, \rho)` solves the $(1+1)$-dimensional Born-Infeld
Euler-Lagrange equations with positive density `\rho > 0`. -/
def IsBornInfeldEulerLagrangeSol (a c : ℝ) (theta rho : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x, 0 < rho t x) ∧
  (∀ t x,
    deriv (fun s ↦ rho s x) t +
      deriv (fun y ↦
        deriv (theta t) y *
          Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) x = 0) ∧
  (∀ t x,
    deriv (fun s ↦ theta s x) t +
      rho t x * c ^ 2 *
        Real.sqrt ((c ^ 2 + deriv (theta t) x ^ 2) / (rho t x ^ 2 * c ^ 2 + a ^ 2)) = 0)

/-- Characterization of `IsBornInfeldEulerLagrangeSol`. -/
@[simp, grind =]
theorem isBornInfeldEulerLagrangeSol_iff (a c : ℝ) (theta rho : ℝ → ℝ → ℝ) :
    IsBornInfeldEulerLagrangeSol a c theta rho ↔
      (∀ t x, 0 < rho t x) ∧
      (∀ t x,
        deriv (fun s ↦ rho s x) t +
          deriv (fun y ↦
            deriv (theta t) y *
              Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) x = 0) ∧
      (∀ t x,
        deriv (fun s ↦ theta s x) t +
          rho t x * c ^ 2 *
            Real.sqrt ((c ^ 2 + deriv (theta t) x ^ 2) / (rho t x ^ 2 * c ^ 2 + a ^ 2)) = 0) :=
  Iff.rfl

private theorem deriv_bornInfeld_ansatz_space {a v : ℝ} {ρ₀ : ℝ → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x) (t x : ℝ) :
    deriv (fun y ↦ (∫ z in (0 : ℝ)..y, a / ρ₀ z) - v * t) x = a / ρ₀ x := by
  have hcont : Continuous (fun z ↦ a / ρ₀ z) :=
    continuous_const.div hρ₀_cont fun z ↦ (hρ₀_pos z).ne'
  have hint : IntervalIntegrable (fun z ↦ a / ρ₀ z) volume 0 x := hcont.intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  simpa using (hftc.sub_const (v * t)).deriv

private theorem bornInfeld_ansatz_ratio_sq {a c r : ℝ} (hac : a ^ 2 + c ^ 2 ≠ 0) (hr : 0 < r) :
    (r ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + (a / r) ^ 2) = r ^ 2 := by
  have hden : c ^ 2 + (a / r) ^ 2 ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg (a / r)]
    have ha0 : a / r = 0 := by nlinarith [sq_nonneg c, sq_nonneg (a / r)]
    rcases div_eq_zero_iff.mp ha0 with ha0 | hr0
    · exact hac (by simp [ha0, hc0])
    · exact hr.ne' hr0
  have hnum : r ^ 2 * c ^ 2 + a ^ 2 ≠ 0 := by
    intro h0
    have hc0 : r * c = 0 := by nlinarith [sq_nonneg (r * c), sq_nonneg a]
    have ha0 : a = 0 := by nlinarith [sq_nonneg (r * c), sq_nonneg a]
    rcases mul_eq_zero.mp hc0 with hr0 | hc0
    · exact hr.ne' hr0
    · exact hac (by simp [ha0, hc0])
  field_simp [hr.ne', hden, hnum]

/-- For any continuous strictly positive spatial profile `\rho_0` and any temporal speed `v`,
the stationary-density ansatz `\theta(t, x) = \int_0^x (a/\rho_0(y))\,dy - v t`,
`\rho(t, x) = \rho_0(x)` satisfies the first Born-Infeld Euler-Lagrange equation identically. -/
theorem bornInfeld_ansatz_first_eq {a c v : ℝ} (hac : a ^ 2 + c ^ 2 ≠ 0) {ρ₀ : ℝ → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x) (t x : ℝ) :
    let theta : ℝ → ℝ → ℝ := fun s y ↦ (∫ z in (0 : ℝ)..y, a / ρ₀ z) - v * s
    let rho : ℝ → ℝ → ℝ := fun _ y ↦ ρ₀ y
    deriv (fun s ↦ rho s x) t +
      deriv (fun y ↦
        deriv (theta t) y *
          Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) x = 0 := by
  dsimp only
  have hflux : (fun y ↦ deriv (fun w ↦ (∫ z in (0 : ℝ)..w, a / ρ₀ z) - v * t) y *
      Real.sqrt ((ρ₀ y ^ 2 * c ^ 2 + a ^ 2) /
        (c ^ 2 + deriv (fun w ↦ (∫ z in (0 : ℝ)..w, a / ρ₀ z) - v * t) y ^ 2))) =
      fun _ ↦ a := by
    ext y
    rw [deriv_bornInfeld_ansatz_space hρ₀_cont hρ₀_pos t y,
      bornInfeld_ansatz_ratio_sq hac (hρ₀_pos y), Real.sqrt_sq (hρ₀_pos y).le]
    field_simp [(hρ₀_pos y).ne']
  rw [hflux, deriv_const, deriv_const, add_zero]

/-- On the ansatz `\theta(t, x) = \int_0^x (a/\rho_0(y))\,dy - v t`, `\rho(t, x) = \rho_0(x)`,
the left-hand side of the second Born-Infeld Euler-Lagrange equation evaluates to `c^2 - v`. -/
theorem bornInfeld_ansatz_second_eq_eval {a c v : ℝ} (hac : a ^ 2 + c ^ 2 ≠ 0) {ρ₀ : ℝ → ℝ}
    (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x) (t x : ℝ) :
    let theta : ℝ → ℝ → ℝ := fun s y ↦ (∫ z in (0 : ℝ)..y, a / ρ₀ z) - v * s
    let rho : ℝ → ℝ → ℝ := fun _ y ↦ ρ₀ y
    deriv (fun s ↦ theta s x) t +
      rho t x * c ^ 2 *
        Real.sqrt ((c ^ 2 + deriv (theta t) x ^ 2) / (rho t x ^ 2 * c ^ 2 + a ^ 2)) =
      c ^ 2 - v := by
  dsimp only
  have hdt : deriv (fun s ↦ (∫ z in (0 : ℝ)..x, a / ρ₀ z) - v * s) t = -v := by
    simp
  have hinv : (c ^ 2 + (a / ρ₀ x) ^ 2) / (ρ₀ x ^ 2 * c ^ 2 + a ^ 2) = (1 / ρ₀ x) ^ 2 := by
    rw [← inv_div, bornInfeld_ansatz_ratio_sq hac (hρ₀_pos x), one_div, inv_pow]
  rw [hdt, deriv_bornInfeld_ansatz_space hρ₀_cont hρ₀_pos t x, hinv,
    Real.sqrt_sq (one_div_nonneg.mpr (hρ₀_pos x).le)]
  have hcancel : ρ₀ x * c ^ 2 * (1 / ρ₀ x) = c ^ 2 := by field_simp [(hρ₀_pos x).ne']
  linarith

/-- Necessary and sufficient wave-speed condition for the stationary-density ansatz:
`\theta(t, x) = \int_0^x (a/\rho_0(y))\,dy - v t`, `\rho(t, x) = \rho_0(x)` solves the
Born-Infeld Euler-Lagrange equations if and only if `v = c^2`. -/
theorem isBornInfeldEulerLagrangeSol_ansatz_iff {a c v : ℝ} (hac : a ^ 2 + c ^ 2 ≠ 0)
    {ρ₀ : ℝ → ℝ} (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x) :
    IsBornInfeldEulerLagrangeSol a c
        (fun s y ↦ (∫ z in (0 : ℝ)..y, a / ρ₀ z) - v * s) (fun _ y ↦ ρ₀ y) ↔
      v = c ^ 2 := by
  rw [isBornInfeldEulerLagrangeSol_iff]
  refine ⟨fun ⟨_, _, h2⟩ ↦ ?_, fun hv ↦ ⟨fun _ x ↦ hρ₀_pos x,
    bornInfeld_ansatz_first_eq hac hρ₀_cont hρ₀_pos, fun t x ↦ ?_⟩⟩
  · have h0 := h2 0 0
    rw [bornInfeld_ansatz_second_eq_eval hac hρ₀_cont hρ₀_pos 0 0] at h0; linarith
  · rw [bornInfeld_ansatz_second_eq_eval hac hρ₀_cont hρ₀_pos t x, hv, sub_self]

/-- Counterexample to the unit-speed ansatz `\theta = \int (a/\rho)\,dx - t` when `c^2 \ne 1`:
for `\rho_0(x) = 2 + \cos x`, `a = 1`, `c = 2`, the ansatz satisfies `1 \le \rho_0(x) \le 3` and
the first Euler-Lagrange equation, but fails the second Euler-Lagrange equation with residual
`3 \ne 0`. -/
theorem exists_counterexample_bornInfeld_ansatz_unit_speed :
    ∃ (a c : ℝ) (ρ₀ : ℝ → ℝ),
      0 < a ∧ 0 < c ∧ (∀ x, 1 ≤ ρ₀ x ∧ ρ₀ x ≤ 3) ∧
      ¬ IsBornInfeldEulerLagrangeSol a c
        (fun s y ↦ (∫ z in (0 : ℝ)..y, a / ρ₀ z) - 1 * s) (fun _ y ↦ ρ₀ y) := by
  refine ⟨1, 2, fun x ↦ 2 + Real.cos x, zero_lt_one, by norm_num, fun x ↦ ?_, fun hsol ↦ ?_⟩
  · exact ⟨by linarith [Real.neg_one_le_cos x], by linarith [Real.cos_le_one x]⟩
  · have hρ₀_cont : Continuous (fun x : ℝ ↦ 2 + Real.cos x) :=
      continuous_const.add Real.continuous_cos
    have hρ₀_pos : ∀ x : ℝ, 0 < 2 + Real.cos x := fun x ↦ by linarith [Real.neg_one_le_cos x]
    have hv := (isBornInfeldEulerLagrangeSol_ansatz_iff (by norm_num) hρ₀_cont hρ₀_pos).mp hsol
    norm_num at hv

/-- Elimination of `\rho` yielding the second-order Born-Infeld equation `\eqref{eq:BornInfeld}`:
for `a > 0`, `c > 0`, and any solution `(\theta, \rho)` with `t \mapsto \rho(t, x)`
differentiable, setting `p = \partial_x\theta`, `\theta_t = \partial_t\theta`, and
`W = \sqrt{c^2 - \theta_t^2 / c^2 + p^2}`, one has
`(1 / c^2) \partial_t(\theta_t / W) - \partial_x(p / W) = 0`. -/
theorem bornInfeld_eliminated_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {theta rho : ℝ → ℝ → ℝ} (hsol : IsBornInfeldEulerLagrangeSol a c theta rho)
    (hρ_diff : ∀ t x, DifferentiableAt ℝ (fun s ↦ rho s x) t) (t x : ℝ) :
    let p : ℝ → ℝ → ℝ := fun s y ↦ deriv (theta s) y
    let theta_t : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun r ↦ theta r y) s
    let W : ℝ → ℝ → ℝ := fun s y ↦
      Real.sqrt (c ^ 2 - (theta_t s y) ^ 2 / c ^ 2 + (p s y) ^ 2)
    (1 / c ^ 2) * deriv (fun s ↦ theta_t s x / W s x) t -
      deriv (fun y ↦ p t y / W t y) x = 0 := by
  dsimp only
  obtain ⟨_, hEL1, hEL2⟩ := (isBornInfeldEulerLagrangeSol_iff a c theta rho).mp hsol
  have hW_formula : ∀ s y,
      Real.sqrt (c ^ 2 - (deriv (fun r ↦ theta r y) s) ^ 2 / c ^ 2 + (deriv (theta s) y) ^ 2) =
        a * Real.sqrt (c ^ 2 + deriv (theta s) y ^ 2) /
          Real.sqrt (rho s y ^ 2 * c ^ 2 + a ^ 2) := by
    intro s y
    have hθt : deriv (fun r ↦ theta r y) s =
        -rho s y * c ^ 2 *
          Real.sqrt ((c ^ 2 + deriv (theta s) y ^ 2) / (rho s y ^ 2 * c ^ 2 + a ^ 2)) := by
      linarith [hEL2 s y]
    have hnum_nonneg : 0 ≤ c ^ 2 + deriv (theta s) y ^ 2 := by positivity
    have hden_pos : 0 < rho s y ^ 2 * c ^ 2 + a ^ 2 := by positivity
    have h1 : (deriv (fun r ↦ theta r y) s) ^ 2 =
        rho s y ^ 2 * c ^ 4 *
          ((c ^ 2 + deriv (theta s) y ^ 2) / (rho s y ^ 2 * c ^ 2 + a ^ 2)) := by
      rw [hθt, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hnum_nonneg hden_pos.le)]
      ring
    have h2 : (a * Real.sqrt (c ^ 2 + deriv (theta s) y ^ 2) /
          Real.sqrt (rho s y ^ 2 * c ^ 2 + a ^ 2)) ^ 2 =
        a ^ 2 * (c ^ 2 + deriv (theta s) y ^ 2) / (rho s y ^ 2 * c ^ 2 + a ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hnum_nonneg, Real.sq_sqrt hden_pos.le]
    have hrad : c ^ 2 - (deriv (fun r ↦ theta r y) s) ^ 2 / c ^ 2 + (deriv (theta s) y) ^ 2 =
        (a * Real.sqrt (c ^ 2 + deriv (theta s) y ^ 2) /
          Real.sqrt (rho s y ^ 2 * c ^ 2 + a ^ 2)) ^ 2 := by
      rw [h1, h2]
      field_simp [hc.ne', hden_pos.ne']
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
  have hquot_t : (fun s ↦ deriv (fun r ↦ theta r x) s /
      Real.sqrt (c ^ 2 - (deriv (fun r ↦ theta r x) s) ^ 2 / c ^ 2 + (deriv (theta s) x) ^ 2)) =
      fun s ↦ -(c ^ 2 / a) * rho s x := by
    ext s; rw [hW_formula s x]
    have hθt : deriv (fun r ↦ theta r x) s =
        -rho s x * c ^ 2 *
          Real.sqrt ((c ^ 2 + deriv (theta s) x ^ 2) / (rho s x ^ 2 * c ^ 2 + a ^ 2)) := by
      linarith [hEL2 s x]
    have hnum_pos : 0 < Real.sqrt (c ^ 2 + deriv (theta s) x ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < Real.sqrt (rho s x ^ 2 * c ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hθt, Real.sqrt_div (by positivity)]; field_simp [ha.ne', hnum_pos.ne', hden_pos.ne']
  have hquot_x : (fun y ↦ deriv (theta t) y /
      Real.sqrt (c ^ 2 - (deriv (fun r ↦ theta r y) t) ^ 2 / c ^ 2 + (deriv (theta t) y) ^ 2)) =
      fun y ↦ (1 / a) * (deriv (theta t) y *
        Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) := by
    ext y; rw [hW_formula t y]
    have hnum_pos : 0 < Real.sqrt (c ^ 2 + deriv (theta t) y ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < Real.sqrt (rho t y ^ 2 * c ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.sqrt_div (by positivity)]; field_simp [ha.ne', hnum_pos.ne', hden_pos.ne']
  rw [hquot_t, hquot_x, deriv_const_mul _ (hρ_diff t x), deriv_const_mul_field]
  have h1 := hEL1 t x
  calc (1 / c ^ 2) * (-(c ^ 2 / a) * deriv (fun s ↦ rho s x) t) -
        (1 / a) * deriv (fun y ↦ deriv (theta t) y *
          Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) x
      = -(1 / a) * (deriv (fun s ↦ rho s x) t +
          deriv (fun y ↦ deriv (theta t) y *
            Real.sqrt ((rho t y ^ 2 * c ^ 2 + a ^ 2) / (c ^ 2 + deriv (theta t) y ^ 2))) x) := by
          field_simp [hc.ne', ha.ne']
          ring
    _ = 0 := by rw [h1, mul_zero]

end LagrangianFormulation

/-! ### 5.2 Hamiltonian Formulation and Non-Relativistic Limit `c \to \infty` -/

section HamiltonianFormulation

/-- Pointwise Hamiltonian density of the $(1+1)$-dimensional Born-Infeld model:
$h_{\mathrm{BI}}(p, \rho) = \sqrt{\rho^2 c^2 + a^2}\sqrt{c^2 + p^2}$. -/
def bornInfeldHamiltonianDensity (a c p rho : ℝ) : ℝ :=
  Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) * Real.sqrt (c ^ 2 + p ^ 2)

/-- Definitional unfolding of `bornInfeldHamiltonianDensity`. -/
theorem bornInfeldHamiltonianDensity_def (a c p rho : ℝ) :
    bornInfeldHamiltonianDensity a c p rho =
      Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) * Real.sqrt (c ^ 2 + p ^ 2) := rfl

/-- Hamiltonian functional `\eqref{Eq::BIHam}` of the $(1+1)$-dimensional Born-Infeld model:
$H(p, \rho) = \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\sqrt{\rho(x)^2 c^2 + a^2}\sqrt{c^2 + p(x)^2}\,dx$. -/
def bornInfeldHamiltonian (a_int b_int a c : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  ∫ x in a_int..b_int, bornInfeldHamiltonianDensity a c (u.1 x) (u.2 x)

/-- Definitional unfolding of `bornInfeldHamiltonian`. -/
theorem bornInfeldHamiltonian_def (a_int b_int a c : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    bornInfeldHamiltonian a_int b_int a c u =
      ∫ x in a_int..b_int, bornInfeldHamiltonianDensity a c (u.1 x) (u.2 x) := rfl

/-- Over a degenerate spatial interval `[a_int, a_int]`, `bornInfeldHamiltonian` vanishes. -/
@[simp, grind =]
theorem bornInfeldHamiltonian_same (a_int a c : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    bornInfeldHamiltonian a_int a_int a c u = 0 := intervalIntegral.integral_same

/-- Hamiltonian vector field `X_H(p, \rho)` of the $(1+1)$-dimensional Born-Infeld model
ordered as `(\dot{p}, \dot{\rho})`. -/
def bornInfeldHamVecField (a c : ℝ) (p rho : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun x ↦ -deriv (fun y ↦
      rho y * c ^ 2 * Real.sqrt (c ^ 2 + p y ^ 2) / Real.sqrt (rho y ^ 2 * c ^ 2 + a ^ 2)) x,
   fun x ↦ -deriv (fun y ↦
      p y * Real.sqrt (rho y ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p y ^ 2)) x)

/-- Definitional unfolding of `bornInfeldHamVecField`. -/
theorem bornInfeldHamVecField_def (a c : ℝ) (p rho : ℝ → ℝ) :
    bornInfeldHamVecField a c p rho =
      (fun x ↦ -deriv (fun y ↦
          rho y * c ^ 2 * Real.sqrt (c ^ 2 + p y ^ 2) / Real.sqrt (rho y ^ 2 * c ^ 2 + a ^ 2)) x,
       fun x ↦ -deriv (fun y ↦
          p y * Real.sqrt (rho y ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p y ^ 2)) x) := rfl

/-- Predicate expressing that `(p, \rho)` solves the $(1+1)$-dimensional Born-Infeld Hamiltonian
system `\eqref{Eq::BIEq}`. -/
def IsBornInfeldHamiltonianSol (a c : ℝ) (p rho : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x,
    deriv (fun s ↦ rho s x) t = (bornInfeldHamVecField a c (p t) (rho t)).2 x ∧
    deriv (fun s ↦ p s x) t = (bornInfeldHamVecField a c (p t) (rho t)).1 x

/-- Characterization of `IsBornInfeldHamiltonianSol`. -/
@[simp, grind =]
theorem isBornInfeldHamiltonianSol_iff (a c : ℝ) (p rho : ℝ → ℝ → ℝ) :
    IsBornInfeldHamiltonianSol a c p rho ↔
      ∀ t x,
        deriv (fun s ↦ rho s x) t = (bornInfeldHamVecField a c (p t) (rho t)).2 x ∧
        deriv (fun s ↦ p s x) t = (bornInfeldHamVecField a c (p t) (rho t)).1 x := Iff.rfl

private theorem bornInfeld_mass_flux_eq_of_pos {a p rho c : ℝ} (hc : 0 < c) :
    p * Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p ^ 2) =
      p * Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) / Real.sqrt (1 + p ^ 2 / c ^ 2) := by
  have h1 : rho ^ 2 * c ^ 2 + a ^ 2 = c ^ 2 * (rho ^ 2 + a ^ 2 / c ^ 2) := by field_simp [hc.ne']
  have h2 : c ^ 2 + p ^ 2 = c ^ 2 * (1 + p ^ 2 / c ^ 2) := by field_simp [hc.ne']
  rw [h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp [hc.ne']

private theorem bornInfeld_momentum_potential_eq_of_pos {a p rho c : ℝ}
    (hρ : 0 < rho) (hc : 0 < c) :
    rho * c ^ 2 * Real.sqrt (c ^ 2 + p ^ 2) / Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) - c ^ 2 =
      (rho ^ 2 * p ^ 2 - a ^ 2) /
        (Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) *
          (rho * Real.sqrt (1 + p ^ 2 / c ^ 2) + Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2))) := by
  have h1 : rho ^ 2 * c ^ 2 + a ^ 2 = c ^ 2 * (rho ^ 2 + a ^ 2 / c ^ 2) := by field_simp [hc.ne']
  have h2 : c ^ 2 + p ^ 2 = c ^ 2 * (1 + p ^ 2 / c ^ 2) := by field_simp [hc.ne']
  set S₁ := Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)
  set S₂ := Real.sqrt (1 + p ^ 2 / c ^ 2)
  have hS₁_pos : 0 < S₁ := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < rho * S₂ + S₁ := by positivity
  rw [h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hstep1 : rho * c ^ 2 * (c * S₂) / (c * S₁) - c ^ 2 = c ^ 2 * (rho * S₂ - S₁) / S₁ := by
    field_simp [hc.ne', hS₁_pos.ne']
  rw [hstep1]
  have hdiff_sq : (rho * S₂ - S₁) * (rho * S₂ + S₁) = (rho ^ 2 * p ^ 2 - a ^ 2) / c ^ 2 := by
    calc (rho * S₂ - S₁) * (rho * S₂ + S₁)
        = rho ^ 2 * S₂ ^ 2 - S₁ ^ 2 := by ring
      _ = rho ^ 2 * (1 + p ^ 2 / c ^ 2) - (rho ^ 2 + a ^ 2 / c ^ 2) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = (rho ^ 2 * p ^ 2 - a ^ 2) / c ^ 2 := by field_simp [hc.ne']; ring
  rw [eq_div_of_mul_eq hsum_pos.ne' hdiff_sq]
  field_simp [hc.ne', hS₁_pos.ne', hsum_pos.ne']

private theorem tendsto_const_div_sq_atTop (k : ℝ) :
    Tendsto (fun c : ℝ ↦ k / c ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))

/-- Non-relativistic limit (`c \to \infty`) of the Born-Infeld mass flux:
$p\sqrt{\rho^2 c^2 + a^2} / \sqrt{c^2 + p^2} \to p\rho$, recovering the continuity equation
`\partial_t\rho + \partial_x(p\rho) = 0` of the Chaplygin gas. -/
theorem tendsto_bornInfeld_mass_flux_atTop (a p rho : ℝ) (hρ : 0 < rho) :
    Tendsto (fun c : ℝ ↦
        p * Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p ^ 2))
      atTop (𝓝 (p * rho)) := by
  have hev : (fun c : ℝ ↦
        p * Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p ^ 2)) =ᶠ[atTop]
      fun c : ℝ ↦ p * Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) / Real.sqrt (1 + p ^ 2 / c ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact bornInfeld_mass_flux_eq_of_pos hc
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun c : ℝ ↦ Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)) atTop (𝓝 rho) := by
    have h1' : Tendsto (fun c : ℝ ↦ Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)) atTop
        (𝓝 (Real.sqrt (rho ^ 2 + 0))) :=
      Filter.Tendsto.sqrt ((tendsto_const_nhds (x := rho ^ 2)).add
        (tendsto_const_div_sq_atTop (a ^ 2)))
    rwa [add_zero, Real.sqrt_sq hρ.le] at h1'
  have h2 : Tendsto (fun c : ℝ ↦ Real.sqrt (1 + p ^ 2 / c ^ 2)) atTop (𝓝 1) := by
    simpa [add_zero, Real.sqrt_one] using
      Filter.Tendsto.sqrt ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_sq_atTop (p ^ 2)))
  have hlim : Tendsto (fun c : ℝ ↦ p * Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) /
      Real.sqrt (1 + p ^ 2 / c ^ 2)) atTop (𝓝 (p * rho / 1)) :=
    (tendsto_const_nhds.mul h1).div h2 one_ne_zero
  rwa [div_one] at hlim

/-- Non-relativistic limit (`c \to \infty`) of the Born-Infeld momentum potential (shifted by the
rest energy `c^2`, whose spatial gradient vanishes):
$\rho c^2 \sqrt{c^2 + p^2} / \sqrt{\rho^2 c^2 + a^2} - c^2 \to
\frac{p^2}{2} - \frac{\lambda}{\rho^2}$
with `\lambda = a^2 / 2`, recovering the Chaplygin gas momentum equation. -/
theorem tendsto_bornInfeld_momentum_potential_atTop (a p rho : ℝ) (hρ : 0 < rho) :
    Tendsto (fun c : ℝ ↦
        rho * c ^ 2 * Real.sqrt (c ^ 2 + p ^ 2) / Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) - c ^ 2)
      atTop (𝓝 (p ^ 2 / 2 - (a ^ 2 / 2) / rho ^ 2)) := by
  have hev :
      (fun c : ℝ ↦
        rho * c ^ 2 * Real.sqrt (c ^ 2 + p ^ 2) /
          Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) - c ^ 2) =ᶠ[atTop]
      fun c : ℝ ↦ (rho ^ 2 * p ^ 2 - a ^ 2) /
        (Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) *
          (rho * Real.sqrt (1 + p ^ 2 / c ^ 2) + Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact bornInfeld_momentum_potential_eq_of_pos hρ hc
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun c : ℝ ↦ Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)) atTop (𝓝 rho) := by
    have h1' : Tendsto (fun c : ℝ ↦ Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)) atTop
        (𝓝 (Real.sqrt (rho ^ 2 + 0))) :=
      Filter.Tendsto.sqrt ((tendsto_const_nhds (x := rho ^ 2)).add
        (tendsto_const_div_sq_atTop (a ^ 2)))
    rwa [add_zero, Real.sqrt_sq hρ.le] at h1'
  have h2 : Tendsto (fun c : ℝ ↦ Real.sqrt (1 + p ^ 2 / c ^ 2)) atTop (𝓝 1) := by
    simpa [add_zero, Real.sqrt_one] using
      Filter.Tendsto.sqrt ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_sq_atTop (p ^ 2)))
  have hden : Tendsto (fun c : ℝ ↦ Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2) *
      (rho * Real.sqrt (1 + p ^ 2 / c ^ 2) + Real.sqrt (rho ^ 2 + a ^ 2 / c ^ 2)))
      atTop (𝓝 (rho * (rho * 1 + rho))) :=
    h1.mul ((tendsto_const_nhds.mul h2).add h1)
  have hlim := (tendsto_const_nhds (x := rho ^ 2 * p ^ 2 - a ^ 2)).div hden
    (show rho * (rho * 1 + rho) ≠ 0 by positivity)
  have hval : (rho ^ 2 * p ^ 2 - a ^ 2) / (rho * (rho * 1 + rho)) =
      p ^ 2 / 2 - (a ^ 2 / 2) / rho ^ 2 := by field_simp [hρ.ne']; ring
  rwa [hval] at hlim

/-- Combined non-relativistic limit (`c \to \infty`) of both fluxes of `\eqref{Eq::BIEq}`
toward the Chaplygin gas fluxes with `\lambda = a^2 / 2`. -/
theorem tendsto_bornInfeld_nonrelativistic_limit (a p rho : ℝ) (hρ : 0 < rho) :
    Tendsto (fun c : ℝ ↦
        (p * Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) / Real.sqrt (c ^ 2 + p ^ 2),
         rho * c ^ 2 * Real.sqrt (c ^ 2 + p ^ 2) / Real.sqrt (rho ^ 2 * c ^ 2 + a ^ 2) - c ^ 2))
      atTop (𝓝 (p * rho, p ^ 2 / 2 - (a ^ 2 / 2) / rho ^ 2)) := by
  rw [nhds_prod_eq]
  exact (tendsto_bornInfeld_mass_flux_atTop a p rho hρ).prodMk
    (tendsto_bornInfeld_momentum_potential_atTop a p rho hρ)

end HamiltonianFormulation

/-! ### 5.3 Stability Algorithm for `c = a = 1` -/

section StabilityUnitParams

private theorem hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 < f x) :
    HasDerivAt (fun y ↦ Real.sqrt (f y)) (f' / (2 * Real.sqrt (f x))) x := by
  have hrpow := hf.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')
  have hfn : (fun y ↦ f y ^ (1 / 2 : ℝ)) = fun y ↦ Real.sqrt (f y) := by
    ext y; exact (Real.sqrt_eq_rpow (f y)).symm
  have hval : f' * (1 / 2 : ℝ) * f x ^ ((1 / 2 : ℝ) - 1) = f' / (2 * Real.sqrt (f x)) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le,
      ← Real.sqrt_eq_rpow]
    ring
  rwa [hfn, hval] at hrpow

private theorem hasDerivAt_bornInfeldDensity_line (p₀ ρ₀ δp δρ ε : ℝ) :
    HasDerivAt (fun s : ℝ ↦ bornInfeldHamiltonianDensity 1 1 (p₀ + s * δp) (ρ₀ + s * δρ))
      (((p₀ + ε * δp) * Real.sqrt (((ρ₀ + ε * δρ) ^ 2 + 1) / ((p₀ + ε * δp) ^ 2 + 1))) * δp +
        ((ρ₀ + ε * δρ) * Real.sqrt (((p₀ + ε * δp) ^ 2 + 1) / ((ρ₀ + ε * δρ) ^ 2 + 1))) * δρ)
      ε := by
  have hp : HasDerivAt (fun s : ℝ ↦ p₀ + s * δp) δp ε := by
    simpa using ((hasDerivAt_id ε).mul_const δp).const_add p₀
  have hρ : HasDerivAt (fun s : ℝ ↦ ρ₀ + s * δρ) δρ ε := by
    simpa using ((hasDerivAt_id ε).mul_const δρ).const_add ρ₀
  have hf1 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + 1))
      ((ρ₀ + ε * δρ) / Real.sqrt ((ρ₀ + ε * δρ) ^ 2 + 1)) (ρ₀ + ε * δρ) := by
    have h1 := hasDerivAt_sqrt_of_pos ((hasDerivAt_pow 2 (ρ₀ + ε * δρ)).add_const (1 : ℝ))
      (by positivity : 0 < (ρ₀ + ε * δρ) ^ 2 + 1)
    have hsq : 0 < Real.sqrt ((ρ₀ + ε * δρ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    exact h1.congr_deriv (by norm_num; field_simp [hsq.ne'])
  have hf2 : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 + w ^ 2))
      ((p₀ + ε * δp) / Real.sqrt (1 + (p₀ + ε * δp) ^ 2)) (p₀ + ε * δp) := by
    have h2 := hasDerivAt_sqrt_of_pos ((hasDerivAt_pow 2 (p₀ + ε * δp)).const_add (1 : ℝ))
      (by positivity : 0 < 1 + (p₀ + ε * δp) ^ 2)
    have hsq : 0 < Real.sqrt (1 + (p₀ + ε * δp) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact h2.congr_deriv (by norm_num; field_simp [hsq.ne'])
  have hprod := (hf1.comp ε hρ).mul (hf2.comp ε hp)
  have hsimp :
      ((ρ₀ + ε * δρ) / Real.sqrt ((ρ₀ + ε * δρ) ^ 2 + 1) * δρ) *
          Real.sqrt (1 + (p₀ + ε * δp) ^ 2) +
        Real.sqrt ((ρ₀ + ε * δρ) ^ 2 + 1) *
          ((p₀ + ε * δp) / Real.sqrt (1 + (p₀ + ε * δp) ^ 2) * δp) =
      ((p₀ + ε * δp) * Real.sqrt (((ρ₀ + ε * δρ) ^ 2 + 1) / ((p₀ + ε * δp) ^ 2 + 1))) * δp +
        ((ρ₀ + ε * δρ) * Real.sqrt (((p₀ + ε * δp) ^ 2 + 1) / ((ρ₀ + ε * δρ) ^ 2 + 1))) * δρ := by
    have hsq1 : 0 < Real.sqrt ((ρ₀ + ε * δρ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt ((p₀ + ε * δp) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      show 1 + (p₀ + ε * δp) ^ 2 = (p₀ + ε * δp) ^ 2 + 1 by ring]
    field_simp [hsq1.ne', hsq2.ne']; ring
  refine (hprod.congr_deriv hsimp).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, Pi.mul_apply, bornInfeldHamiltonianDensity_def, one_pow, mul_one]

private theorem hasDerivAt_intervalIntegral_of_continuousOn {a_int b_int δ : ℝ} (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2)
      (Metric.closedBall (0 : ℝ) δ ×ˢ [[a_int, b_int]]))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2)
      (Metric.closedBall (0 : ℝ) δ ×ˢ [[a_int, b_int]]))
    (hdiff : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ [[a_int, b_int]],
      HasDerivAt (fun s ↦ F s x) (F' ε x) ε) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in a_int..b_int, F ε x)
      (∫ x in a_int..b_int, F' 0 x) 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) δ ×ˢ [[a_int, b_int]]) :=
    (isCompact_closedBall (0 : ℝ) δ).prod isCompact_uIcc
  obtain ⟨q₀, _, hmax⟩ := hcomp.exists_isMaxOn
    ⟨(0, a_int), Metric.mem_closedBall_self hδ.le, left_mem_uIcc⟩
    (continuous_norm.comp_continuousOn hF'_cont)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Ι a_int b_int)) := by
    refine eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε ↦ ?_
    have hslice : ContinuousOn (F ε) [[a_int, b_int]] :=
      hF_cont.comp (continuous_const.prodMk continuous_id').continuousOn fun x hx ↦
        ⟨Metric.ball_subset_closedBall hε, hx⟩
    exact (hslice.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F 0) volume a_int b_int :=
    (hF_cont.comp (continuous_const.prodMk continuous_id').continuousOn fun x hx ↦
      ⟨Metric.mem_closedBall_self hδ.le, hx⟩).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι a_int b_int)) := by
    have hslice : ContinuousOn (F' 0) [[a_int, b_int]] :=
      hF'_cont.comp (continuous_const.prodMk continuous_id').continuousOn fun x hx ↦
        ⟨Metric.mem_closedBall_self hδ.le, hx⟩
    exact (hslice.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_Ioc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ) hF_meas hF_int hF'_meas
    (Eventually.of_forall fun x hx ε hε ↦
      isMaxOn_iff.mp hmax (ε, x) ⟨Metric.ball_subset_closedBall hε, uIoc_subset_uIcc hx⟩)
    (continuous_const.intervalIntegrable a_int b_int)
    (Eventually.of_forall fun x hx ε hε ↦ hdiff ε hε x (uIoc_subset_uIcc hx))).2

/-- Gateaux first variation of the unit-parameter Born-Infeld Hamiltonian `H` (`c = a = 1`):
$\delta H(p, \rho)(\delta p, \delta\rho) = \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\left(p\sqrt{\frac{\rho^2 + 1}{p^2 + 1}}\,\delta p +
\rho\sqrt{\frac{p^2 + 1}{\rho^2 + 1}}\,\delta\rho\right)\,dx$. -/
theorem firstVariationAt_bornInfeldHamiltonian_unit (a_int b_int : ℝ)
    (u δu : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    firstVariationAt (bornInfeldHamiltonian a_int b_int 1 1) u δu =
      ∫ x in a_int..b_int,
        ((u.1 x * Real.sqrt ((u.2 x ^ 2 + 1) / (u.1 x ^ 2 + 1))) * δu.1 x +
          (u.2 x * Real.sqrt ((u.1 x ^ 2 + 1) / (u.2 x ^ 2 + 1))) * δu.2 x) := by
  let F : ℝ → ℝ → ℝ := fun ε x ↦
    bornInfeldHamiltonianDensity 1 1 (u.1 x + ε * δu.1 x) (u.2 x + ε * δu.2 x)
  let F' : ℝ → ℝ → ℝ := fun ε x ↦
    ((u.1 x + ε * δu.1 x) *
      Real.sqrt (((u.2 x + ε * δu.2 x) ^ 2 + 1) / ((u.1 x + ε * δu.1 x) ^ 2 + 1))) * δu.1 x +
    ((u.2 x + ε * δu.2 x) *
      Real.sqrt (((u.1 x + ε * δu.1 x) ^ 2 + 1) / ((u.2 x + ε * δu.2 x) ^ 2 + 1))) * δu.2 x
  have hF_cont : Continuous (fun q : ℝ × ℝ ↦ F q.1 q.2) := by
    unfold F bornInfeldHamiltonianDensity; fun_prop
  have hF'_cont : Continuous (fun q : ℝ × ℝ ↦ F' q.1 q.2) := by
    dsimp only [F']
    have hd1 : ∀ q : ℝ × ℝ, (u.1 q.2 + q.1 * δu.1 q.2) ^ 2 + 1 ≠ 0 := fun _ ↦ by positivity
    have hd2 : ∀ q : ℝ × ℝ, (u.2 q.2 + q.1 * δu.2 q.2) ^ 2 + 1 ≠ 0 := fun _ ↦ by positivity
    fun_prop (disch := assumption)
  have hderiv0 := hasDerivAt_intervalIntegral_of_continuousOn (a_int := a_int) (b_int := b_int)
    zero_lt_one hF_cont.continuousOn hF'_cont.continuousOn
    (fun ε _ x _ ↦ hasDerivAt_bornInfeldDensity_line (u.1 x) (u.2 x) (δu.1 x) (δu.2 x) ε)
  have h_eq : (fun ε : ℝ ↦ ∫ x in a_int..b_int, F ε x) =
      fun ε : ℝ ↦ bornInfeldHamiltonian a_int b_int 1 1 (u + ε • δu) := by
    ext ε; simp [F, bornInfeldHamiltonian_def]
  rw [h_eq] at hderiv0
  simpa [F'] using firstVariationAt_of_hasDerivAt hderiv0

/-- On the invariant manifold `p \rho = 1` with `\rho > 0`, both variational derivatives of the
unit-parameter Born-Infeld Hamiltonian equal `1` identically. -/
theorem bornInfeldHamiltonian_derivs_on_manifold {p rho : ℝ} (hpr : p * rho = 1) (hρ : 0 < rho) :
    p * Real.sqrt ((rho ^ 2 + 1) / (p ^ 2 + 1)) = 1 ∧
      rho * Real.sqrt ((p ^ 2 + 1) / (rho ^ 2 + 1)) = 1 := by
  have hp : p = 1 / rho := eq_one_div_of_mul_eq_one_left hpr
  have h1 : (rho ^ 2 + 1) / (p ^ 2 + 1) = rho ^ 2 := by rw [hp]; field_simp [hρ.ne']; ring
  have h2 : (p ^ 2 + 1) / (rho ^ 2 + 1) = (1 / rho) ^ 2 := by rw [hp]; field_simp [hρ.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [h1, Real.sqrt_sq hρ.le, hp]; field_simp [hρ.ne']
  · rw [h2, Real.sqrt_sq (one_div_nonneg.mpr hρ.le)]; field_simp [hρ.ne']

/-- On `p \rho = 1` with `\rho > 0`, the hydrodynamic Poisson bracket `{F, H}` vanishes for
every pair of variational derivatives `(\delta F_p, \delta F_\rho)`. -/
theorem hydroBracketPairing_bornInfeld_unit_eq_zero (a_int b_int : ℝ) (δF_p δF_ρ : ℝ → ℝ) :
    hydroBracketPairing a_int b_int δF_p δF_ρ (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  simp [hydroBracketPairing_def]

/-- Every state `(p, \rho)` satisfying `p(x)\rho(x) = 1` and `\rho(x) > 0` for all `x` is an
equilibrium point of the unit-parameter Born-Infeld Hamiltonian vector field `X_H`. -/
theorem bornInfeldHamVecField_unit_eq_zero {p rho : ℝ → ℝ}
    (hmanifold : ∀ x, p x * rho x = 1 ∧ 0 < rho x) :
    bornInfeldHamVecField 1 1 p rho = (0, 0) := by
  have hcomp1 : (fun y ↦ rho y * Real.sqrt (1 + p y ^ 2) / Real.sqrt (rho y ^ 2 + 1)) =
      fun _ ↦ (1 : ℝ) := by
    ext y
    have h := (bornInfeldHamiltonian_derivs_on_manifold (hmanifold y).1 (hmanifold y).2).2
    rw [Real.sqrt_div (by positivity)] at h
    simpa [mul_div_assoc, add_comm] using h
  have hcomp2 : (fun y ↦ p y * Real.sqrt (rho y ^ 2 + 1) / Real.sqrt (1 + p y ^ 2)) =
      fun _ ↦ (1 : ℝ) := by
    ext y
    have h := (bornInfeldHamiltonian_derivs_on_manifold (hmanifold y).1 (hmanifold y).2).1
    rw [Real.sqrt_div (by positivity)] at h
    simpa [mul_div_assoc, add_comm] using h
  ext x
  · simp only [bornInfeldHamVecField_def, one_pow, mul_one]; rw [hcomp1]; simp
  · simp only [bornInfeldHamVecField_def, one_pow, mul_one]; rw [hcomp2]; simp

/-- Casimir functional (`\text{line 581}`) of the unit-parameter Born-Infeld model:
$C(p, \rho) = -\frac{1}{2} \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\left(\frac{1}{\rho(x)} + \rho(x)\right)\,dx$. -/
def bornInfeldCasimir (a_int b_int : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x in a_int..b_int, (1 / u.2 x + u.2 x)

/-- Definitional unfolding of `bornInfeldCasimir`. -/
theorem bornInfeldCasimir_def (a_int b_int : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    bornInfeldCasimir a_int b_int u = -(1 / 2 : ℝ) * ∫ x in a_int..b_int, (1 / u.2 x + u.2 x) := rfl

/-- Over a degenerate spatial interval `[a_int, a_int]`, `bornInfeldCasimir` vanishes. -/
@[simp, grind =]
theorem bornInfeldCasimir_same (a_int : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    bornInfeldCasimir a_int a_int u = 0 := by simp [bornInfeldCasimir_def]

/-- Pointwise Hamiltonian density identity on `p \rho = 1` with `\rho > 0`:
$h_{\mathrm{BI}}(1, 1, p, \rho) = \frac{1}{\rho} + \rho$. -/
theorem bornInfeldHamiltonianDensity_unit_eq_on_manifold {p rho : ℝ}
    (hpr : p * rho = 1) (hρ : 0 < rho) :
    bornInfeldHamiltonianDensity 1 1 p rho = 1 / rho + rho := by
  have hp : p = 1 / rho := eq_one_div_of_mul_eq_one_left hpr
  have hprod : (rho ^ 2 * 1 ^ 2 + 1 ^ 2) * (1 ^ 2 + p ^ 2) = (1 / rho + rho) ^ 2 := by
    rw [hp]; field_simp [hρ.ne']; ring
  rw [bornInfeldHamiltonianDensity_def, ← Real.sqrt_mul (by positivity), hprod,
    Real.sqrt_sq (by positivity)]

/-- On the manifold `p \rho = 1` (`\rho > 0`), `C(u) = -(1/2) H(u)` and hence
`H_C(u) = H(u) + C(u) = (1 / 2) H(u)`. -/
theorem bornInfeldHamiltonian_add_casimir_on_manifold (a_int b_int : ℝ)
    {u : C(ℝ, ℝ) × C(ℝ, ℝ)} (hmem : ∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ 0 < u.2 x) :
    bornInfeldHamiltonian a_int b_int 1 1 u =
        ∫ x in a_int..b_int, (1 / u.2 x + u.2 x) ∧
      bornInfeldCasimir a_int b_int u =
        -(1 / 2 : ℝ) * bornInfeldHamiltonian a_int b_int 1 1 u ∧
      bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u =
        (1 / 2 : ℝ) * bornInfeldHamiltonian a_int b_int 1 1 u := by
  have hH : bornInfeldHamiltonian a_int b_int 1 1 u =
      ∫ x in a_int..b_int, (1 / u.2 x + u.2 x) := by
    rw [bornInfeldHamiltonian_def]
    exact intervalIntegral.integral_congr fun x hx ↦
      bornInfeldHamiltonianDensity_unit_eq_on_manifold (hmem x hx).1 (hmem x hx).2
  refine ⟨hH, by rw [bornInfeldCasimir_def, hH], by rw [bornInfeldCasimir_def, hH]; ring⟩

/-- Gateaux first variation of `bornInfeldCasimir` at any strictly positive density `\rho`:
$\delta C(p, \rho)(\delta p, \delta\rho) = -\frac{1}{2} \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\left(1 - \frac{1}{\rho(x)^2}\right)\delta\rho(x)\,dx$. -/
theorem firstVariationAt_bornInfeldCasimir (a_int b_int : ℝ) (u δu : C(ℝ, ℝ) × C(ℝ, ℝ))
    (hρ_pos : ∀ x ∈ [[a_int, b_int]], 0 < u.2 x) :
    firstVariationAt (bornInfeldCasimir a_int b_int) u δu =
      -(1 / 2 : ℝ) * ∫ x in a_int..b_int, (1 - 1 / u.2 x ^ 2) * δu.2 x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_uIcc.exists_isMinOn
    (nonempty_uIcc (a := a_int) (b := b_int)) u.2.continuous.continuousOn
  set m := u.2 x₀
  have hm : 0 < m := hρ_pos x₀ hx₀
  obtain ⟨y₀, _, hmax⟩ := isCompact_uIcc.exists_isMaxOn
    (nonempty_uIcc (a := a_int) (b := b_int)) (continuous_abs.comp δu.2.continuous).continuousOn
  set M := |δu.2 y₀|
  set δ := m / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hpos_cball : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ∀ x ∈ [[a_int, b_int]],
      m / 2 ≤ u.2 x + ε * δu.2 x := by
    intro ε hε x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hε
    have hprod : |ε * δu.2 x| ≤ m / 2 := by
      rw [abs_mul]
      have h1 : |ε| * |δu.2 x| ≤ δ * M := mul_le_mul hε (hmax hx) (abs_nonneg _) hδ.le
      have h2 : δ * M ≤ m / 2 := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg (δu.2 y₀)]
      exact h1.trans h2
    have hlow : -(m / 2) ≤ ε * δu.2 x := by linarith [neg_abs_le (ε * δu.2 x)]
    linarith [show m ≤ u.2 x from hmin hx]
  let F : ℝ → ℝ → ℝ := fun ε x ↦ 1 / (u.2 x + ε * δu.2 x) + (u.2 x + ε * δu.2 x)
  let F' : ℝ → ℝ → ℝ := fun ε x ↦ (1 - 1 / (u.2 x + ε * δu.2 x) ^ 2) * δu.2 x
  have hF₁ : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2)
      (Metric.closedBall (0 : ℝ) δ ×ˢ [[a_int, b_int]]) :=
    (continuousOn_const.div (by fun_prop) fun q hq ↦ by
      linarith [hpos_cball q.1 hq.1 q.2 hq.2]).add (by fun_prop)
  have hF'₁ : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2)
      (Metric.closedBall (0 : ℝ) δ ×ˢ [[a_int, b_int]]) :=
    (continuousOn_const.sub (continuousOn_const.div
      ((by fun_prop : Continuous (fun q : ℝ × ℝ ↦ u.2 q.2 + q.1 * δu.2 q.2)).pow 2).continuousOn
      fun q hq ↦ pow_ne_zero 2 (by linarith [hpos_cball q.1 hq.1 q.2 hq.2]))).mul (by fun_prop)
  have hderiv0 := hasDerivAt_intervalIntegral_of_continuousOn hδ hF₁ hF'₁ fun ε hε x hx ↦ by
    have hpos_q : 0 < u.2 x + ε * δu.2 x := by
      linarith [hpos_cball ε (Metric.ball_subset_closedBall hε) x hx]
    have hline : HasDerivAt (fun s : ℝ ↦ u.2 x + s * δu.2 x) (δu.2 x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (δu.2 x)).const_add (u.2 x)
    have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-1 / (u.2 x + ε * δu.2 x) ^ 2)
        (u.2 x + ε * δu.2 x) := by
      simpa [one_div, inv_pow, neg_div] using hasDerivAt_inv hpos_q.ne'
    have hsum := (hinv.comp ε hline).add hline
    refine (hsum.congr_deriv (by simp [F']; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.add_apply, Function.comp_apply, F]
  have hcas : (fun ε : ℝ ↦ bornInfeldCasimir a_int b_int (u + ε • δu)) =
      fun ε : ℝ ↦ -(1 / 2 : ℝ) * ∫ x in a_int..b_int, F ε x := by
    ext ε; simp [F, bornInfeldCasimir_def]
  rw [firstVariationAt_def, hcas, (hderiv0.const_mul (-(1 / 2 : ℝ))).deriv]
  simp [F']

/-- Critical-point vanishing of the first variation of `H_C = H + C` at the uniform equilibrium
`u_e = (1, 1)` along tangent variations `\delta p + \delta\rho = 0` (`\text{line 585}`). -/
theorem firstVariationAt_bornInfeldEnergyCasimir_eq_zero (a_int b_int : ℝ)
    (δu : C(ℝ, ℝ) × C(ℝ, ℝ)) (htan : ∀ x ∈ [[a_int, b_int]], δu.1 x + δu.2 x = 0) :
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    firstVariationAt (bornInfeldHamiltonian a_int b_int 1 1) u_e δu +
      firstVariationAt (bornInfeldCasimir a_int b_int) u_e δu = 0 := by
  dsimp only
  rw [firstVariationAt_bornInfeldHamiltonian_unit,
    firstVariationAt_bornInfeldCasimir a_int b_int _ _ (fun _ _ ↦ zero_lt_one)]
  have hH_zero : ∫ x in a_int..b_int,
      (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x *
          Real.sqrt (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x ^ 2 + 1) /
            ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x ^ 2 + 1))) * δu.1 x +
        ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x *
          Real.sqrt (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x ^ 2 + 1) /
            ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x ^ 2 + 1))) * δu.2 x) = 0 := by
    have hpt : EqOn (fun x ↦
        (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x *
            Real.sqrt (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x ^ 2 + 1) /
              ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x ^ 2 + 1))) * δu.1 x +
          ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x *
            Real.sqrt (((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).1 x ^ 2 + 1) /
              ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1).2 x ^ 2 + 1))) * δu.2 x))
        (fun _ ↦ (0 : ℝ)) [[a_int, b_int]] := by
      intro x hx
      simp only [ContinuousMap.const_apply, one_pow, one_add_one_eq_two,
        div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.sqrt_one, mul_one, one_mul]
      exact htan x hx
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_zero]
  rw [hH_zero]
  simp

/-- Exact nonlinear Hamiltonian increment on `p\rho = 1` (`\rho > 0`, `\text{line 591}`):
$H(p, \rho) - H(1, 1) = \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\frac{(\rho(x) - 1)^2}{\rho(x)}\,dx$. -/
theorem bornInfeldHamiltonian_sub_eq_on_manifold (a_int b_int : ℝ)
    {u : C(ℝ, ℝ) × C(ℝ, ℝ)} (hmem : ∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ 0 < u.2 x) :
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    bornInfeldHamiltonian a_int b_int 1 1 u - bornInfeldHamiltonian a_int b_int 1 1 u_e =
      ∫ x in a_int..b_int, (u.2 x - 1) ^ 2 / u.2 x := by
  dsimp only
  have hHe : bornInfeldHamiltonian a_int b_int 1 1
      (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1) =
      ∫ _ in a_int..b_int, (2 : ℝ) := by
    rw [bornInfeldHamiltonian_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simpa [one_add_one_eq_two] using
      bornInfeldHamiltonianDensity_unit_eq_on_manifold (p := 1) (rho := 1) (by norm_num) zero_lt_one
  rw [(bornInfeldHamiltonian_add_casimir_on_manifold a_int b_int hmem).1, hHe]
  have hint1 : IntervalIntegrable (fun x ↦ 1 / u.2 x + u.2 x) volume a_int b_int :=
    ((continuousOn_const.div u.2.continuous.continuousOn fun x hx ↦
      (hmem x hx).2.ne').add u.2.continuous.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 (continuous_const.intervalIntegrable a_int b_int)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hρ := (hmem x hx).2.ne'; field_simp [hρ]; ring

/-- Exact nonlinear energy-Casimir increment `H_C(u) - H_C(u_e)` on `p\rho = 1` (`\rho > 0`):
$(H + C)(p, \rho) - (H + C)(1, 1) = \frac{1}{2} \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
\frac{(\rho(x) - 1)^2}{\rho(x)}\,dx$. -/
theorem bornInfeldEnergyCasimir_sub_eq_on_manifold (a_int b_int : ℝ)
    {u : C(ℝ, ℝ) × C(ℝ, ℝ)} (hmem : ∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ 0 < u.2 x) :
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    (bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u) -
        (bornInfeldHamiltonian a_int b_int 1 1 u_e + bornInfeldCasimir a_int b_int u_e) =
      (1 / 2 : ℝ) * ∫ x in a_int..b_int, (u.2 x - 1) ^ 2 / u.2 x := by
  dsimp only
  have he_mem : ∀ x ∈ [[a_int, b_int]],
      ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1) : C(ℝ, ℝ) × C(ℝ, ℝ)).1 x *
        ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1) : C(ℝ, ℝ) × C(ℝ, ℝ)).2 x = 1 ∧
      0 < ((ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1) : C(ℝ, ℝ) × C(ℝ, ℝ)).2 x :=
    fun _ _ ↦ ⟨mul_one 1, zero_lt_one⟩
  rw [(bornInfeldHamiltonian_add_casimir_on_manifold a_int b_int hmem).2.2,
    (bornInfeldHamiltonian_add_casimir_on_manifold a_int b_int he_mem).2.2,
    ← mul_sub, bornInfeldHamiltonian_sub_eq_on_manifold a_int b_int hmem]

/-- Counterexample showing that omitting the `1 / 2` factor in `Q_1` (`main.tex` line 595)
violates the lower bound `Q_1(\Delta u) \le (H + C)(u) - (H + C)(u_e)`: on `[0, 1]` with
`\beta = 2`, `\gamma = 1`, and constant state `(p, \rho) = (1/2, 2)`, the unscaled quadratic
form evaluates to `1 / 2` whereas `(H + C)(u) - (H + C)(u_e) = 1 / 4`. -/
theorem exists_counterexample_bornInfeld_unscaled_Q1 :
    ∃ (a_int b_int beta gamma : ℝ) (u : C(ℝ, ℝ) × C(ℝ, ℝ)),
      a_int < b_int ∧ 0 < gamma ∧ gamma ≤ beta ∧
      (∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ gamma ≤ u.2 x ∧ u.2 x ≤ beta) ∧
      let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
      let Q1_unscaled := ∫ x in a_int..b_int, (u.2 x - u_e.2 x) ^ 2 / beta
      (bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u) -
        (bornInfeldHamiltonian a_int b_int 1 1 u_e + bornInfeldCasimir a_int b_int u_e) <
        Q1_unscaled := by
  refine ⟨0, 1, 2, 1, (ContinuousMap.const ℝ (1 / 2 : ℝ), ContinuousMap.const ℝ (2 : ℝ)),
    zero_lt_one, zero_lt_one, by norm_num, fun _ _ ↦ by norm_num, ?_⟩
  dsimp only
  have hmem : ∀ x ∈ [[(0 : ℝ), (1 : ℝ)]],
      (ContinuousMap.const ℝ (1 / 2 : ℝ)) x * (ContinuousMap.const ℝ (2 : ℝ)) x = 1 ∧
      0 < (ContinuousMap.const ℝ (2 : ℝ)) x := fun _ _ ↦ by norm_num
  rw [bornInfeldEnergyCasimir_sub_eq_on_manifold 0 1 hmem]
  simp only [ContinuousMap.const_apply, intervalIntegral.integral_const, sub_zero, one_smul]
  norm_num

/-- Bilinear form inducing `bornInfeldQ1` on `C(ℝ, ℝ) × C(ℝ, ℝ)`. -/
def bornInfeldQ1Bilin (a_int b_int beta : ℝ) :
    LinearMap.BilinForm ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in a_int..b_int, (u.2 x * v.2 x) / (2 * beta))
    (fun u₁ u₂ v ↦ by
      have h1 : IntervalIntegrable (fun x ↦ (u₁.2 x * v.2 x) / (2 * beta)) volume a_int b_int :=
        ((u₁.2.continuous.mul v.2.continuous).div_const (2 * beta)).intervalIntegrable a_int b_int
      have h2 : IntervalIntegrable (fun x ↦ (u₂.2 x * v.2 x) / (2 * beta)) volume a_int b_int :=
        ((u₂.2.continuous.mul v.2.continuous).div_const (2 * beta)).intervalIntegrable a_int b_int
      have hpt : (fun x ↦ ((u₁ + u₂).2 x * v.2 x) / (2 * beta)) =
          fun x ↦ (u₁.2 x * v.2 x) / (2 * beta) + (u₂.2 x * v.2 x) / (2 * beta) := by
        ext x; simp; ring
      rw [hpt, intervalIntegral.integral_add h1 h2])
    (fun r u v ↦ by
      have hpt : (fun x ↦ ((r • u).2 x * v.2 x) / (2 * beta)) =
          fun x ↦ r * ((u.2 x * v.2 x) / (2 * beta)) := by ext x; simp; ring
      rw [hpt, intervalIntegral.integral_const_mul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      have h1 : IntervalIntegrable (fun x ↦ (u.2 x * v₁.2 x) / (2 * beta)) volume a_int b_int :=
        ((u.2.continuous.mul v₁.2.continuous).div_const (2 * beta)).intervalIntegrable a_int b_int
      have h2 : IntervalIntegrable (fun x ↦ (u.2 x * v₂.2 x) / (2 * beta)) volume a_int b_int :=
        ((u.2.continuous.mul v₂.2.continuous).div_const (2 * beta)).intervalIntegrable a_int b_int
      have hpt : (fun x ↦ (u.2 x * (v₁ + v₂).2 x) / (2 * beta)) =
          fun x ↦ (u.2 x * v₁.2 x) / (2 * beta) + (u.2 x * v₂.2 x) / (2 * beta) := by
        ext x; simp; ring
      rw [hpt, intervalIntegral.integral_add h1 h2])
    (fun r u v ↦ by
      have hpt : (fun x ↦ (u.2 x * (r • v).2 x) / (2 * beta)) =
          fun x ↦ r * ((u.2 x * v.2 x) / (2 * beta)) := by ext x; simp; ring
      rw [hpt, intervalIntegral.integral_const_mul, smul_eq_mul])

/-- Corrected quadratic form `Q_1` (`\text{line 595}` with the required `1 / 2` prefactor)
on `C(\mathbb{R}, \mathbb{R}) \times C(\mathbb{R}, \mathbb{R})`:
$Q_1(\Delta p, \Delta\rho) = \frac{1}{2\beta} \int_{a_{\mathrm{int}}}^{b_{\mathrm{int}}}
(\Delta\rho(x))^2\,dx$. -/
def bornInfeldQ1 (a_int b_int beta : ℝ) : QuadraticForm ℝ (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  (bornInfeldQ1Bilin a_int b_int beta).toQuadraticMap

/-- Definitional unfolding of `bornInfeldQ1`. -/
theorem bornInfeldQ1_def (a_int b_int beta : ℝ) :
    bornInfeldQ1 a_int b_int beta = (bornInfeldQ1Bilin a_int b_int beta).toQuadraticMap := rfl

/-- Evaluation lemma for `bornInfeldQ1`. -/
@[simp, grind =]
theorem bornInfeldQ1_apply (a_int b_int beta : ℝ) (Δu : C(ℝ, ℝ) × C(ℝ, ℝ)) :
    bornInfeldQ1 a_int b_int beta Δu =
      ∫ x in a_int..b_int, (Δu.2 x) ^ 2 / (2 * beta) := by
  simp only [bornInfeldQ1_def, LinearMap.BilinMap.toQuadraticMap_apply, bornInfeldQ1Bilin,
    LinearMap.mk₂_apply, sq]

/-- Two-sided quadratic bounds (`\text{lines 596–600}`) for the energy-Casimir functional
`H_C = H + C` on the invariant set
$S = \{(p, \rho) \mid \forall x \in [a_{\mathrm{int}}, b_{\mathrm{int}}],\;
p(x)\rho(x) = 1 \wedge \gamma \le \rho(x) \le \beta\}$
with upper constant `a = \beta / \gamma`:
$Q_1(u - u_e) \le (H + C)(u) - (H + C)(u_e) \le (\beta / \gamma)\, Q_1(u - u_e)$. -/
theorem bornInfeld_two_sided_quadratic_bounds {a_int b_int beta gamma : ℝ}
    (hab : a_int ≤ b_int) (hγ : 0 < gamma) (hβ : gamma ≤ beta)
    {u : C(ℝ, ℝ) × C(ℝ, ℝ)}
    (hu : ∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ gamma ≤ u.2 x ∧ u.2 x ≤ beta) :
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    bornInfeldQ1 a_int b_int beta (u - u_e) ≤
        (bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u) -
          (bornInfeldHamiltonian a_int b_int 1 1 u_e + bornInfeldCasimir a_int b_int u_e) ∧
      (bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u) -
          (bornInfeldHamiltonian a_int b_int 1 1 u_e + bornInfeldCasimir a_int b_int u_e) ≤
        (beta / gamma) * bornInfeldQ1 a_int b_int beta (u - u_e) := by
  dsimp only
  have hbeta_pos : 0 < beta := hγ.trans_le hβ
  have hmem : ∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ 0 < u.2 x :=
    fun x hx ↦ ⟨(hu x hx).1, hγ.trans_le (hu x hx).2.1⟩
  rw [bornInfeldEnergyCasimir_sub_eq_on_manifold a_int b_int hmem, bornInfeldQ1_apply]
  have hint_Q : IntervalIntegrable (fun x ↦
      ((u - (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)).2 x) ^ 2 / (2 * beta))
      volume a_int b_int := by
    have hcont : Continuous (fun x ↦
        ((u - (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)).2 x) ^ 2 / (2 * beta)) := by
      simp only [Prod.snd_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply]; fun_prop
    exact hcont.intervalIntegrable a_int b_int
  have hint_HC : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * ((u.2 x - 1) ^ 2 / u.2 x))
      volume a_int b_int :=
    (continuousOn_const.mul (((u.2.continuous.sub continuous_const).pow 2).continuousOn.div
      u.2.continuous.continuousOn fun x hx ↦ (hmem x hx).2.ne')).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
    ← intervalIntegral.integral_const_mul (beta / gamma)]
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_mono_on hab hint_Q hint_HC fun x hx ↦ ?_
    rw [← uIcc_of_le hab] at hx
    have hρ_pos : 0 < u.2 x := (hmem x hx).2
    have hρ_le : u.2 x ≤ beta := (hu x hx).2.2
    have hden_pos : 0 < 2 * u.2 x := by positivity
    simp only [Prod.snd_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    have hle : (u.2 x - 1) ^ 2 / (2 * beta) ≤ (u.2 x - 1) ^ 2 / (2 * u.2 x) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    linarith [show (1 / 2 : ℝ) * ((u.2 x - 1) ^ 2 / u.2 x) =
      (u.2 x - 1) ^ 2 / (2 * u.2 x) by ring]
  · refine intervalIntegral.integral_mono_on hab hint_HC (hint_Q.const_mul (beta / gamma))
      fun x hx ↦ ?_
    rw [← uIcc_of_le hab] at hx
    have hγ_le : gamma ≤ u.2 x := (hu x hx).2.1
    have hden_pos : 0 < 2 * gamma := by positivity
    simp only [Prod.snd_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    have hle : (u.2 x - 1) ^ 2 / (2 * u.2 x) ≤ (u.2 x - 1) ^ 2 / (2 * gamma) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    have heq : (beta / gamma) * ((u.2 x - 1) ^ 2 / (2 * beta)) =
        (u.2 x - 1) ^ 2 / (2 * gamma) := by field_simp [hγ.ne', hbeta_pos.ne']
    rw [heq]
    linarith [show (1 / 2 : ℝ) * ((u.2 x - 1) ^ 2 / u.2 x) =
      (u.2 x - 1) ^ 2 / (2 * u.2 x) by ring]

/-- Clamping `x : ℝ` into `Icc a_int b_int` when `a_int ≤ b_int`. -/
theorem clampIcc_mem {a_int b_int : ℝ} (hab : a_int ≤ b_int) (x : ℝ) :
    max a_int (min b_int x) ∈ Icc a_int b_int :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem clampIcc_of_mem {a_int b_int x : ℝ} (hx : x ∈ Icc a_int b_int) :
    max a_int (min b_int x) = x := by
  simp [min_eq_right hx.2, max_eq_right hx.1]

/-- Linear extension from `C([a_int, b_int], ℝ)` to `C(ℝ, ℝ) × C(ℝ, ℝ)` via clamping. -/
def bornInfeldExtendIccLinear (a_int b_int : ℝ) (hab : a_int ≤ b_int) :
    C(Icc a_int b_int, ℝ) →ₗ[ℝ] C(ℝ, ℝ) × C(ℝ, ℝ) where
  toFun f :=
    let clamp : C(ℝ, Icc a_int b_int) :=
      { toFun := fun x : ℝ ↦ ⟨max a_int (min b_int x), clampIcc_mem hab x⟩
        continuous_toFun :=
          Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id')) _ }
    (0, f.comp clamp)
  map_add' f g := by ext <;> simp
  map_smul' r f := by ext <;> simp

/-- Restriction of `bornInfeldQ1` to `C([a_int, b_int], ℝ)`. -/
def bornInfeldIccQ1 (a_int b_int beta : ℝ) (hab : a_int ≤ b_int) :
    QuadraticForm ℝ (C(Icc a_int b_int, ℝ)) :=
  (bornInfeldQ1 a_int b_int beta).comp (bornInfeldExtendIccLinear a_int b_int hab)

/-- Evaluation lemma for `bornInfeldIccQ1`. -/
@[simp, grind =]
theorem bornInfeldIccQ1_apply (a_int b_int beta : ℝ) (hab : a_int ≤ b_int)
    (f : C(Icc a_int b_int, ℝ)) :
    bornInfeldIccQ1 a_int b_int beta hab f =
      ∫ x in a_int..b_int,
        (f ⟨max a_int (min b_int x), clampIcc_mem hab x⟩) ^ 2 / (2 * beta) := by
  simp [bornInfeldIccQ1, bornInfeldExtendIccLinear, bornInfeldQ1_apply]

private theorem bornInfeldIccQ1_pos {a_int b_int beta : ℝ} (hab : a_int < b_int) (hβ : 0 < beta)
    (f : C(Icc a_int b_int, ℝ)) (hf : f ≠ 0) :
    0 < bornInfeldIccQ1 a_int b_int beta hab.le f +
      (0 : QuadraticForm ℝ (C(Icc a_int b_int, ℝ))) f := by
  rw [zero_apply, add_zero, bornInfeldIccQ1_apply]
  let g : ℝ → ℝ := fun x ↦
    (f ⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩) ^ 2 / (2 * beta)
  have hg_cont : Continuous g := by
    have hcomp : Continuous (fun x ↦ f ⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩) :=
      f.continuous.comp (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id')) _)
    exact (hcomp.pow 2).div_const (2 * beta)
  refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity)
    fun hzero ↦ hf ?_
  have hae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ by positivity)
    (hg_cont.intervalIntegrable a_int b_int)).mp hzero.symm
  have heq_oo : EqOn g 0 (Ioo a_int b_int) :=
    Measure.eqOn_Ioo_of_ae_eq volume
      (ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ Or.inl (Ioo_subset_Ioc_self hx)) hae)
      hg_cont.continuousOn continuousOn_const
  have hzero_oo : ∀ x (hx : x ∈ Ioo a_int b_int), f ⟨x, Ioo_subset_Icc_self hx⟩ = 0 := by
    intro x hx
    have hpt := heq_oo hx
    simp only [g, Pi.zero_apply, div_eq_zero_iff, sq_eq_zero_iff] at hpt
    rcases hpt with h0 | h0
    · have hc : (⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ : Icc a_int b_int) =
          ⟨x, Ioo_subset_Icc_self hx⟩ := Subtype.ext (clampIcc_of_mem (Ioo_subset_Icc_self hx))
      rwa [hc] at h0
    · exact False.elim ((by positivity : (2 * beta) ≠ 0) h0)
  ext ⟨x, hx⟩
  simp only [ContinuousMap.zero_apply]
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := ⟨x, hx⟩))
    |f ⟨x, hx⟩| (abs_pos.mpr hne)
  let t := min (1 / 2 : ℝ) (δ / (2 * (b_int - a_int)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y := (1 - t) * x + t * ((a_int + b_int) / 2)
  have hy_oo : y ∈ Ioo a_int b_int := by
    have hx1 := hx.1; have hx2 := hx.2
    dsimp only [y]
    exact ⟨by nlinarith, by nlinarith⟩
  have hdist : dist (⟨y, Ioo_subset_Icc_self hy_oo⟩ : Icc a_int b_int) ⟨x, hx⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq,
      show y - x = t * ((a_int + b_int) / 2 - x) by dsimp only [y]; ring, abs_mul,
      abs_of_pos ht_pos]
    have hbound : |(a_int + b_int) / 2 - x| ≤ b_int - a_int := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    calc t * |(a_int + b_int) / 2 - x| ≤ t * (b_int - a_int) :=
          mul_le_mul_of_nonneg_left hbound ht_pos.le
      _ ≤ (δ / (2 * (b_int - a_int))) * (b_int - a_int) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = δ / 2 := by field_simp [(by linarith : b_int - a_int ≠ 0)]
      _ < δ := half_lt_self hδ
  have hlt := hball hdist
  rw [hzero_oo y hy_oo, Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

/-- Nonlinear Lyapunov stability of `(p_e, \rho_e) = (1, 1)` on the invariant manifold
$S = \{(p, \rho) \mid \forall x \in [a_{\mathrm{int}}, b_{\mathrm{int}}],\;
p(x)\rho(x) = 1 \wedge \gamma \le \rho(x) \le \beta\}$
(`0 < \gamma \le \beta`, `a_{\mathrm{int}} < b_{\mathrm{int}}`), proved via
`energyCasimir_stability_on_set_of_two_sided_bounds` and yielding explicit `L^2([a_int, b_int])`
Lyapunov bounds for both `\rho(t) - 1` and `p(t) - 1`. -/
theorem bornInfeld_unit_lyapunov_stable_on_manifold {a_int b_int beta gamma : ℝ}
    (hab : a_int < b_int) (hγ : 0 < gamma) (hβ : gamma ≤ beta)
    (IsSol : ℝ → (ℝ → C(ℝ, ℝ) × C(ℝ, ℝ)) → Prop)
    (hcons : ∀ t₀ : ℝ, ∀ u : ℝ → C(ℝ, ℝ) × C(ℝ, ℝ), IsSol t₀ u →
      (∀ x ∈ [[a_int, b_int]], (u t₀).1 x * (u t₀).2 x = 1 ∧
        gamma ≤ (u t₀).2 x ∧ (u t₀).2 x ≤ beta) →
      (∀ t ≥ t₀, ∀ x ∈ [[a_int, b_int]], (u t).1 x * (u t).2 x = 1 ∧
        gamma ≤ (u t).2 x ∧ (u t).2 x ≤ beta) →
      ∀ t ≥ t₀,
        bornInfeldHamiltonian a_int b_int 1 1 (u t) =
          bornInfeldHamiltonian a_int b_int 1 1 (u t₀) ∧
        bornInfeldCasimir a_int b_int (u t) = bornInfeldCasimir a_int b_int (u t₀)) :
    let S : Set (C(ℝ, ℝ) × C(ℝ, ℝ)) := {u | ∀ x ∈ [[a_int, b_int]],
      u.1 x * u.2 x = 1 ∧ gamma ≤ u.2 x ∧ u.2 x ≤ beta}
    let u_e : C(ℝ, ℝ) × C(ℝ, ℝ) := (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)
    ∀ ε > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ t₀ : ℝ, ∀ u : ℝ → C(ℝ, ℝ) × C(ℝ, ℝ),
      IsSol t₀ u → u t₀ ∈ S → (∀ t ≥ t₀, u t ∈ S) →
      bornInfeldQ1 a_int b_int beta (u t₀ - u_e) < σ ^ 2 →
      ∀ t ≥ t₀,
        bornInfeldQ1 a_int b_int beta (u t - u_e) < ε ^ 2 ∧
        ∫ x in a_int..b_int, ((u t).2 x - 1) ^ 2 < 2 * beta * ε ^ 2 ∧
        ∫ x in a_int..b_int, ((u t).1 x - 1) ^ 2 < (2 * beta / gamma ^ 2) * ε ^ 2 := by
  dsimp only
  have hbeta_pos : 0 < beta := hγ.trans_le hβ
  let Q₁ := bornInfeldIccQ1 a_int b_int beta hab.le
  let Q₂ : QuadraticForm ℝ (C(Icc a_int b_int, ℝ)) := 0
  let hpos := bornInfeldIccQ1_pos hab hbeta_pos
  let restrictRho : C(ℝ, ℝ) × C(ℝ, ℝ) → C(Icc a_int b_int, ℝ) :=
    fun u ↦ (u.2 - ContinuousMap.const ℝ 1).restrict (Icc a_int b_int)
  let H_Icc : C(Icc a_int b_int, ℝ) → ℝ := fun f ↦
    (1 / 2 : ℝ) * ∫ x in a_int..b_int,
      (f ⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩) ^ 2 /
        (f ⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ + 1)
  let C_Icc : C(Icc a_int b_int, ℝ) → ℝ := fun _ ↦ 0
  let S_Icc : Set (C(Icc a_int b_int, ℝ)) :=
    {f | ∀ y : Icc a_int b_int, gamma ≤ f y + 1 ∧ f y + 1 ≤ beta}
  let IsSol_Icc : ℝ → (ℝ → C(Icc a_int b_int, ℝ)) → Prop := fun t₀ f ↦
    ∃ u : ℝ → C(ℝ, ℝ) × C(ℝ, ℝ), IsSol t₀ u ∧
      (∀ t ≥ t₀, ∀ x ∈ [[a_int, b_int]],
        (u t).1 x * (u t).2 x = 1 ∧ gamma ≤ (u t).2 x ∧ (u t).2 x ≤ beta) ∧
      ∀ t, f t = restrictRho (u t)
  have hrel_energy : ∀ u : C(ℝ, ℝ) × C(ℝ, ℝ),
      (∀ x ∈ [[a_int, b_int]], u.1 x * u.2 x = 1 ∧ gamma ≤ u.2 x ∧ u.2 x ≤ beta) →
      H_Icc (restrictRho u) + C_Icc (restrictRho u) =
        (bornInfeldHamiltonian a_int b_int 1 1 u + bornInfeldCasimir a_int b_int u) -
          (bornInfeldHamiltonian a_int b_int 1 1
              (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1) +
            bornInfeldCasimir a_int b_int
              (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)) := by
    intro u hu
    rw [bornInfeldEnergyCasimir_sub_eq_on_manifold a_int b_int
      (fun x hx ↦ ⟨(hu x hx).1, hγ.trans_le (hu x hx).2.1⟩)]
    dsimp only [H_Icc, C_Icc, restrictRho]; rw [add_zero]; congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    have hc : (⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ : Icc a_int b_int) =
        ⟨x, hx⟩ := Subtype.ext (clampIcc_of_mem hx)
    rw [hc]; simp
  have hrel_Q1 : ∀ u : C(ℝ, ℝ) × C(ℝ, ℝ),
      Q₁ (restrictRho u) =
        bornInfeldQ1 a_int b_int beta
          (u - (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)) := by
    intro u
    dsimp only [Q₁, restrictRho]; rw [bornInfeldIccQ1_apply, bornInfeldQ1_apply]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    have hc : (⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ : Icc a_int b_int) =
        ⟨x, hx⟩ := Subtype.ext (clampIcc_of_mem hx)
    rw [hc]; simp
  have hstab := energyCasimir_stability_on_set_of_two_sided_bounds
    Q₁ Q₂ hpos H_Icc C_Icc 0 S_Icc (beta / gamma) IsSol_Icc
    (fun f hf ↦ by
      rw [sub_zero, zero_apply, add_zero]
      have h0 : H_Icc 0 + C_Icc 0 = 0 := by simp [H_Icc, C_Icc]
      rw [h0, sub_zero]
      dsimp only [Q₁, H_Icc, C_Icc]
      rw [bornInfeldIccQ1_apply, add_zero, ← intervalIntegral.integral_const_mul]
      have hcont_f : Continuous
          (fun y ↦ f ⟨max a_int (min b_int y), clampIcc_mem hab.le y⟩) :=
        f.continuous.comp (Continuous.subtype_mk
          (continuous_const.max (continuous_const.min continuous_id')) _)
      refine intervalIntegral.integral_mono_on hab.le
        (((hcont_f.pow 2).div_const (2 * beta)).intervalIntegrable a_int b_int)
        ((continuousOn_const.mul ((hcont_f.pow 2).continuousOn.div
          (hcont_f.add continuous_const).continuousOn fun y _ ↦
            (hγ.trans_le (hf _).1).ne')).intervalIntegrable)
        fun x hx ↦ ?_
      have hc : (⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ : Icc a_int b_int) =
          ⟨x, hx⟩ := Subtype.ext (clampIcc_of_mem hx)
      rw [hc]
      have hle := (hf ⟨x, hx⟩).2
      have hpos_x : 0 < f ⟨x, hx⟩ + 1 := hγ.trans_le (hf ⟨x, hx⟩).1
      have hden_pos : 0 < 2 * (f ⟨x, hx⟩ + 1) := by positivity
      have hdiv : (f ⟨x, hx⟩) ^ 2 / (2 * beta) ≤ (f ⟨x, hx⟩) ^ 2 / (2 * (f ⟨x, hx⟩ + 1)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
      have heq : (1 / 2 : ℝ) * ((f ⟨x, hx⟩) ^ 2 / (f ⟨x, hx⟩ + 1)) =
          (f ⟨x, hx⟩) ^ 2 / (2 * (f ⟨x, hx⟩ + 1)) := by field_simp [hpos_x.ne']
      linarith)
    (fun f hf ↦ by
      rw [sub_zero, zero_apply, add_zero]
      have h0 : H_Icc 0 + C_Icc 0 = 0 := by simp [H_Icc, C_Icc]
      rw [h0, sub_zero]
      dsimp only [Q₁, H_Icc, C_Icc]
      rw [bornInfeldIccQ1_apply, add_zero, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      have hcont_f : Continuous
          (fun y ↦ f ⟨max a_int (min b_int y), clampIcc_mem hab.le y⟩) :=
        f.continuous.comp (Continuous.subtype_mk
          (continuous_const.max (continuous_const.min continuous_id')) _)
      refine intervalIntegral.integral_mono_on hab.le
        ((continuousOn_const.mul ((hcont_f.pow 2).continuousOn.div
          (hcont_f.add continuous_const).continuousOn fun y _ ↦
            (hγ.trans_le (hf _).1).ne')).intervalIntegrable)
        ((((hcont_f.pow 2).div_const (2 * beta)).intervalIntegrable a_int b_int).const_mul _)
        fun x hx ↦ ?_
      have hc : (⟨max a_int (min b_int x), clampIcc_mem hab.le x⟩ : Icc a_int b_int) =
          ⟨x, hx⟩ := Subtype.ext (clampIcc_of_mem hx)
      rw [hc]
      have hge := (hf ⟨x, hx⟩).1
      have hpos_x : 0 < f ⟨x, hx⟩ + 1 := hγ.trans_le hge
      have hden_pos : 0 < 2 * gamma := by positivity
      have hdiv : (f ⟨x, hx⟩) ^ 2 / (2 * (f ⟨x, hx⟩ + 1)) ≤ (f ⟨x, hx⟩) ^ 2 / (2 * gamma) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
      have heq1 : (beta / gamma) * ((f ⟨x, hx⟩) ^ 2 / (2 * beta)) =
          (f ⟨x, hx⟩) ^ 2 / (2 * gamma) := by field_simp [hγ.ne', hbeta_pos.ne']
      have heq2 : (1 / 2 : ℝ) * ((f ⟨x, hx⟩) ^ 2 / (f ⟨x, hx⟩ + 1)) =
          (f ⟨x, hx⟩) ^ 2 / (2 * (f ⟨x, hx⟩ + 1)) := by field_simp [hpos_x.ne']
      linarith)
    (fun t₀ f ⟨u, hu_sol, huS, hf_eq⟩ _ _ t ht ↦ by
      have hcons_t := hcons t₀ u hu_sol (huS t₀ le_rfl) huS t ht
      rw [hf_eq t, hf_eq t₀]
      have h1 := hrel_energy (u t) (huS t ht)
      have h2 := hrel_energy (u t₀) (huS t₀ le_rfl)
      dsimp only [C_Icc] at h1 h2
      rw [add_zero] at h1 h2
      rw [h1, h2, hcons_t.1, hcons_t.2]
      exact ⟨rfl, rfl⟩)
  intro ε hε
  obtain ⟨σ, hσ, hlyap⟩ := hstab ε hε
  refine ⟨σ, hσ, fun t₀ u hu_sol hu₀ huS hQ₀ t ht ↦ ?_⟩
  let w : ℝ → WithQuadraticNorm Q₁ Q₂ hpos :=
    fun s ↦ toQuadraticNorm Q₁ Q₂ hpos (restrictRho (u s))
  have hw₀ : ofQuadraticNorm (w t₀) ∈ S_Icc := fun ⟨x, hx⟩ ↦ by
    have hx' : x ∈ [[a_int, b_int]] := by rwa [uIcc_of_le hab.le]
    simpa [w, restrictRho] using (hu₀ x hx').2
  have hwS : ∀ s ≥ t₀, ofQuadraticNorm (w s) ∈ S_Icc := fun s hs ⟨x, hx⟩ ↦ by
    have hx' : x ∈ [[a_int, b_int]] := by rwa [uIcc_of_le hab.le]
    simpa [w, restrictRho] using (huS s hs x hx').2
  have hnorm₀ : ‖w t₀ - toQuadraticNorm Q₁ Q₂ hpos 0‖ < σ := by
    refine lt_of_pow_lt_pow_left₀ 2 hσ.le ?_
    rw [← toQuadraticNorm_sub, norm_toQuadraticNorm_sq, sub_zero, zero_apply, add_zero, hrel_Q1]
    exact hQ₀
  have hQt : bornInfeldQ1 a_int b_int beta
      (u t - (ContinuousMap.const ℝ 1, ContinuousMap.const ℝ 1)) < ε ^ 2 := by
    have hsq := pow_lt_pow_left₀
      (hlyap t₀ w ⟨u, hu_sol, huS, fun _ ↦ rfl⟩ hw₀ hwS hnorm₀ t ht) (norm_nonneg _) two_ne_zero
    rwa [← toQuadraticNorm_sub, norm_toQuadraticNorm_sq, sub_zero, zero_apply, add_zero, hrel_Q1]
      at hsq
  have hρ_L2 : ∫ x in a_int..b_int, ((u t).2 x - 1) ^ 2 < 2 * beta * ε ^ 2 := by
    have h1 := hQt
    rw [bornInfeldQ1_apply, intervalIntegral.integral_div] at h1
    simp only [Prod.snd_sub, ContinuousMap.sub_apply, ContinuousMap.const_apply] at h1
    have hmul := (div_lt_iff₀ (show (0 : ℝ) < 2 * beta by positivity)).mp h1
    linarith [show ε ^ 2 * (2 * beta) = 2 * beta * ε ^ 2 by ring]
  have hp_L2 : ∫ x in a_int..b_int, ((u t).1 x - 1) ^ 2 < (2 * beta / gamma ^ 2) * ε ^ 2 := by
    have hmono : ∫ x in a_int..b_int, ((u t).1 x - 1) ^ 2 ≤
        ∫ x in a_int..b_int, (1 / gamma ^ 2) * ((u t).2 x - 1) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab.le
        ((((u t).1.continuous.sub continuous_const).pow 2).intervalIntegrable a_int b_int)
        (((((u t).2.continuous.sub continuous_const).pow 2).intervalIntegrable
          a_int b_int).const_mul _)
        fun x hx ↦ ?_
      rw [← uIcc_of_le hab.le] at hx
      have hpr := (huS t ht x hx).1
      have hγ_le := (huS t ht x hx).2.1
      have hρ_pos : 0 < (u t).2 x := hγ.trans_le hγ_le
      have hdiff_sq : ((u t).1 x - 1) ^ 2 = ((u t).2 x - 1) ^ 2 / ((u t).2 x) ^ 2 := by
        rw [eq_one_div_of_mul_eq_one_left hpr]; field_simp [hρ_pos.ne']; ring
      rw [hdiff_sq]
      have hsq_le : gamma ^ 2 ≤ ((u t).2 x) ^ 2 := pow_le_pow_left₀ hγ.le hγ_le 2
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg ((u t).2 x - 1))
        (by positivity : (0 : ℝ) < gamma ^ 2) hsq_le
      linarith [show (1 / gamma ^ 2) * ((u t).2 x - 1) ^ 2 =
        ((u t).2 x - 1) ^ 2 / gamma ^ 2 by ring]
    rw [intervalIntegral.integral_const_mul] at hmono
    calc ∫ x in a_int..b_int, ((u t).1 x - 1) ^ 2
        ≤ (1 / gamma ^ 2) * ∫ x in a_int..b_int, ((u t).2 x - 1) ^ 2 := hmono
      _ < (1 / gamma ^ 2) * (2 * beta * ε ^ 2) := mul_lt_mul_of_pos_left hρ_L2 (by positivity)
      _ = (2 * beta / gamma ^ 2) * ε ^ 2 := by ring
  exact ⟨hQt, hρ_L2, hp_L2⟩

end StabilityUnitParams

end Papers.arxiv_2503_19842
