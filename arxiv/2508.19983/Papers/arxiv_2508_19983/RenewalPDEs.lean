module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Renewal PDE Limits and Large-$N$ Scaling Regimes

This module formalizes the continuum renewal PDE limits, steady-state profiles, mass-balance
identities, boundary-layer matching recurrence, and $N \to \infty$ scaling limits from Section 7
of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.pde1Residual`,
  `Papers.arxiv_2508_19983.pde1BoundaryValue`,
  `Papers.arxiv_2508_19983.pde1DecayRate`,
  `Papers.arxiv_2508_19983.pde1Residual_steadyState`,
  `Papers.arxiv_2508_19983.pde1BoundaryValue_steadyState`,
  `Papers.arxiv_2508_19983.pde1BoundaryValue_steadyState_ne_of_pos_loss`,
  `Papers.arxiv_2508_19983.pde1_no_nonzero_nonneg_steadyState_of_pos_loss`,
  `Papers.arxiv_2508_19983.pde1_mass_balance`: Renewal PDE 1 operator, exponential steady
  state with decay rate $\lambda = (\beta + \delta)/(\alpha(e^\Delta - e^E))$, exact
  general-$\delta$ boundary evaluation (showing `\eqref{PDE1bound}` forbids nonzero steady states
  when $\delta > 0$), and boundary outflow mass balance.
- `Papers.arxiv_2508_19983.pde2Residual`,
  `Papers.arxiv_2508_19983.pde2WrittenResidual`,
  `Papers.arxiv_2508_19983.pde2DecayRate`,
  `Papers.arxiv_2508_19983.pde2SteadyStateProfile`,
  `Papers.arxiv_2508_19983.pde2FixedSourceResidual_steadyState`,
  `Papers.arxiv_2508_19983.pde2DecayRate_lt_one_iff`,
  `Papers.arxiv_2508_19983.pde2_mass_balance`: Renewal PDE 2 operator (both physical rightward
  transport and written transport sign), steady-state profile with $\lambda < 1 \iff e^\Delta >
  1 + \beta/\alpha$, self-consistent half-line limit $m = \lim_{L \to \infty} \frac{\beta}{1 -
  e^{-L}} \int_0^L g(x)\,dx$, and mass-balance identity.
- `Papers.arxiv_2508_19983.boundaryLayerB1`,
  `Papers.arxiv_2508_19983.boundaryLayerB2`,
  `Papers.arxiv_2508_19983.boundaryLayerSol`,
  `Papers.arxiv_2508_19983.boundaryLayerSol_eq_zero`,
  `Papers.arxiv_2508_19983.boundaryLayerSol_recurrence`,
  `Papers.arxiv_2508_19983.tendsto_boundaryLayerSol_atTop`: exact boundary-matching recurrence
  solution $n_k = B_1 n_S e^{-kE} + B_2(n_S)$ and its $k \to \infty$ plateau.
- `Papers.arxiv_2508_19983.tendsto_scaled_critDelta_pde1`,
  `Papers.arxiv_2508_19983.tendsto_scaled_psiExponent_pde1`,
  `Papers.arxiv_2508_19983.tendsto_scaled_psiExponent_pde2`,
  `Papers.arxiv_2508_19983.tendsto_scaled_exp_critDelta_pde2`: rigorous $N \to \infty$ scaling
  limits for critical chemical potentials and spatial decay exponents.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 7: PDE 1 `\eqref{PDE1}`–`\eqref{IC PDE1}`, PDE 2 `\eqref{PDE2}`–`\eqref{PDE2bound}`,
  critical discrimination threshold $e^\Delta > 1 + \beta/\alpha$, and large-$N$ scalings.
- Section 7.1: discrete-to-continuum boundary-layer matching $n_k = B_1 n_S e^{-kE} + B_2(n_S)$.

## Formalization Notes

1. In Section 7 (`main.tex:1874-1882`), `\eqref{PDE1}`–`\eqref{PDE1bound}` includes $\delta > 0$
   and asserts steady states $A e^{-\lambda x}$ with $\lambda = (\beta + \delta)/(\alpha(e^\Delta
   - e^E))$; however, `\eqref{PDE1bound}` evaluates to $\frac{\beta}{\beta + \delta} A(1 -
   e^{-\lambda L}) \to \frac{\beta}{\beta + \delta} A$, which cannot equal $A$ when $\delta > 0$
   and $A \ne 0$ (nor can any nonzero nonnegative steady state exist for $\delta > 0$; see
   `pde1BoundaryValue_steadyState_ne_of_pos_loss` and
   `pde1_no_nonzero_nonneg_steadyState_of_pos_loss`).
2. In Section 7 (`\eqref{PDE2}`), the backward difference $N[f(\tau, x - 1/N) - f(\tau, x)]$
   converges to $-\partial_x f(\tau, x)$ rather than $+\partial_x f(\tau, x)$, reversing the sign of
   the advection term from $-\alpha(e^\Delta - 1)\partial_x f$ to $-\alpha(1 - e^\Delta)\partial_x
   f$ (which yields exponential growth rather than decay $e^{-\lambda x}$ with $\lambda =
   \frac{\beta}{\alpha(e^\Delta - 1)}$; see `pde2WrittenResidual_sign_erratum`).
3. In Section 7, the stationary solution of PDE 2 with $f(0) = 0$ and $\delta = 0$ has prefactor
   $\frac{\overline{m}}{\beta - \alpha(e^\Delta - 1)}$ (and $C = -1$) rather than $\overline{m}$,
   and on a finite interval $[0, L]$ with $\delta = 0$ the exact mass balance $\frac{d}{d\tau}
   \int_0^L f(\tau, x)\,dx = -\alpha(e^\Delta - 1) f(\tau, L)$ allows nonzero steady states only
   in the $L \to \infty$ half-line limit (where $\frac{\beta}{1 - e^{-L}} \int_0^L g(x)\,dx \to
   \overline{m}$ holds self-consistently).
-/

@[expose] public section

open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2508_19983

/-! ### Renewal PDE 1: Operator, Steady State, and Mass Balance -/

section RenewalPDE1

/-- Exponential spatial decay rate $\lambda_1 = \frac{\beta + \delta}{\alpha(e^\Delta - e^E)}$
for Renewal PDE 1. -/
noncomputable def pde1DecayRate (α E Δ β δ : ℝ) : ℝ :=
  (β + δ) / (α * (Real.exp Δ - Real.exp E))

theorem pde1DecayRate_def (α E Δ β δ : ℝ) :
    pde1DecayRate α E Δ β δ = (β + δ) / (α * (Real.exp Δ - Real.exp E)) := rfl

/-- Pointwise residual of Renewal PDE 1:
$\partial_\tau f(\tau, x) - \bigl(-\beta f(\tau, x) - \alpha(e^\Delta - e^E)\partial_x f(\tau, x)
- \delta f(\tau, x)\bigr)$. -/
noncomputable def pde1Residual (α E Δ β δ : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun t ↦ f t x) τ -
    (- β * f τ x - α * (Real.exp Δ - Real.exp E) * deriv (fun y ↦ f τ y) x - δ * f τ x)

theorem pde1Residual_def (α E Δ β δ : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    pde1Residual α E Δ β δ f τ x =
      deriv (fun t ↦ f t x) τ -
        (- β * f τ x - α * (Real.exp Δ - Real.exp E) * deriv (fun y ↦ f τ y) x - δ * f τ x) :=
  rfl

/-- Algebraic equivalence between $-\alpha(e^\Delta - e^E)\partial_x f$ and the written transport
term $+\alpha(e^E - e^\Delta)\partial_x f$ in Renewal PDE 1. -/
theorem pde1Residual_eq_written (α E Δ β δ : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    pde1Residual α E Δ β δ f τ x =
      deriv (fun t ↦ f t x) τ -
        (- β * f τ x + α * (Real.exp E - Real.exp Δ) * deriv (fun y ↦ f τ y) x - δ * f τ x) := by
  rw [pde1Residual_def]
  ring

/-- Nonlocal renewal boundary condition $f(\tau, 0) = \frac{\beta}{\alpha(e^\Delta - e^E)}
\int_0^L f(\tau, x)\,dx$ for Renewal PDE 1. -/
noncomputable def pde1BoundaryValue (α E Δ β L : ℝ) (f : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  (β / (α * (Real.exp Δ - Real.exp E))) * ∫ x in (0 : ℝ)..L, f τ x

theorem pde1BoundaryValue_def (α E Δ β L : ℝ) (f : ℝ → ℝ → ℝ) (τ : ℝ) :
    pde1BoundaryValue α E Δ β L f τ =
      (β / (α * (Real.exp Δ - Real.exp E))) * ∫ x in (0 : ℝ)..L, f τ x := rfl

/-- Stationary exponential profile $f(\tau, x) = A e^{-\lambda x}$. -/
noncomputable def pde1SteadyState (A lam : ℝ) (_τ x : ℝ) : ℝ :=
  A * Real.exp (- lam * x)

theorem pde1SteadyState_def (A lam τ x : ℝ) :
    pde1SteadyState A lam τ x = A * Real.exp (- lam * x) := rfl

/-- Exact exponential steady-state theorem for Renewal PDE 1: $f(\tau, x) = A e^{-\lambda_1 x}$
with $\lambda_1 = \frac{\beta + \delta}{\alpha(e^\Delta - e^E)}$ annihilates `pde1Residual`
everywhere on $\mathbb{R}^2$. -/
theorem pde1Residual_steadyState {α E Δ : ℝ} (hα : α ≠ 0) (hΔE : Δ ≠ E) (β δ A τ x : ℝ) :
    pde1Residual α E Δ β δ (pde1SteadyState A (pde1DecayRate α E Δ β δ)) τ x = 0 := by
  set lam := pde1DecayRate α E Δ β δ
  have ht : HasDerivAt (fun t ↦ pde1SteadyState A lam t x) 0 τ := by
    simpa [pde1SteadyState_def] using hasDerivAt_const τ (A * Real.exp (- lam * x))
  have hx : HasDerivAt (fun y ↦ pde1SteadyState A lam τ y)
      (A * (- lam * Real.exp (- lam * x))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ - lam * y) (- lam) x := by
      simpa using (hasDerivAt_id x).const_mul (- lam)
    simpa [pde1SteadyState_def, mul_comm] using (hlin.exp).const_mul A
  rw [pde1Residual_def, ht.deriv, hx.deriv, pde1SteadyState_def]
  have hΔE1 : Real.exp Δ - Real.exp E ≠ 0 := sub_ne_zero.mpr (Real.exp_injective.ne hΔE)
  have hlam : α * (Real.exp Δ - Real.exp E) * lam = β + δ := by
    simp only [lam, pde1DecayRate_def]
    field_simp
  calc
    0 - (-β * (A * Real.exp (-lam * x)) -
        α * (Real.exp Δ - Real.exp E) * (A * (-lam * Real.exp (-lam * x))) -
        δ * (A * Real.exp (-lam * x)))
      = A * Real.exp (-lam * x) * (β + δ - α * (Real.exp Δ - Real.exp E) * lam) := by ring
    _ = 0 := by rw [hlam, sub_self, mul_zero]

/-- Exact finite-interval boundary integral of the exponential profile $A e^{-\lambda_1 x}$
for general $\beta, \delta$ with $\beta + \delta \ne 0$:
$\frac{\beta}{\alpha(e^\Delta - e^E)} \int_0^L A e^{-\lambda_1 x}\,dx =
\frac{\beta}{\beta + \delta} A (1 - e^{-\lambda_1 L})$. -/
theorem pde1BoundaryValue_steadyState {α E Δ β δ : ℝ} (hα : α ≠ 0) (hΔE : Δ ≠ E)
    (hbd : β + δ ≠ 0) (A L τ : ℝ) :
    pde1BoundaryValue α E Δ β L (pde1SteadyState A (pde1DecayRate α E Δ β δ)) τ =
      (β / (β + δ)) * A * (1 - Real.exp (- pde1DecayRate α E Δ β δ * L)) := by
  set lam := pde1DecayRate α E Δ β δ
  have hden : α * (Real.exp Δ - Real.exp E) ≠ 0 :=
    mul_ne_zero hα (sub_ne_zero.mpr (Real.exp_injective.ne hΔE))
  have hlam_ne : lam ≠ 0 := by
    simp only [lam, pde1DecayRate_def]
    exact div_ne_zero hbd hden
  have hderiv : ∀ x ∈ Set.uIcc 0 L,
      HasDerivAt (fun y : ℝ ↦ - (A / lam) * Real.exp (- lam * y))
        (pde1SteadyState A lam τ x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ - lam * y) (- lam) x := by
      simpa using (hasDerivAt_id x).const_mul (- lam)
    convert (hlin.exp).const_mul (- (A / lam)) using 1
    rw [pde1SteadyState_def]
    field_simp
  have hint : IntervalIntegrable (pde1SteadyState A lam τ) volume 0 L := by
    have hcont : Continuous (pde1SteadyState A lam τ) := by
      unfold pde1SteadyState
      fun_prop
    exact hcont.intervalIntegrable 0 L
  rw [pde1BoundaryValue_def, integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : - (A / lam) * Real.exp (- lam * 0) = - (A / lam) := by simp
  rw [h0]
  have hfac : (β / (α * (Real.exp Δ - Real.exp E))) *
      (- (A / lam) * Real.exp (- lam * L) - - (A / lam)) =
      ((β / (α * (Real.exp Δ - Real.exp E))) * (A / lam)) * (1 - Real.exp (- lam * L)) := by
    ring
  have hpre : (β / (α * (Real.exp Δ - Real.exp E))) * (A / lam) = (β / (β + δ)) * A := by
    have hlam_eq : lam = (β + δ) / (α * (Real.exp Δ - Real.exp E)) :=
      pde1DecayRate_def _ _ _ _ _
    have hsub : Real.exp Δ - Real.exp E ≠ 0 := sub_ne_zero.mpr (Real.exp_injective.ne hΔE)
    rw [hlam_eq]
    field_simp [hα, hsub, hbd]
  rw [hfac, hpre]

/-- Lossless ($\delta = 0$) specialization of `pde1BoundaryValue_steadyState`. -/
theorem pde1BoundaryValue_steadyState_zero_loss {α E Δ : ℝ} (hα : α ≠ 0) (hΔE : Δ ≠ E)
    {β : ℝ} (hβ : β ≠ 0) (A L τ : ℝ) :
    pde1BoundaryValue α E Δ β L (pde1SteadyState A (pde1DecayRate α E Δ β 0)) τ =
      A * (1 - Real.exp (- pde1DecayRate α E Δ β 0 * L)) := by
  have hbd : β + 0 ≠ 0 := by simpa using hβ
  have h := pde1BoundaryValue_steadyState hα hΔE hbd A L τ
  simpa [div_self hβ] using h

/-- Half-line limit $L \to \infty$ of the nonlocal boundary integral of $A e^{-\lambda_1 x}$ for
general $\beta > 0$ and $\delta \ge 0$: the boundary integral converges to
$\frac{\beta}{\beta + \delta} A$. -/
theorem tendsto_pde1BoundaryValue_steadyState {α E Δ β δ : ℝ} (hα : 0 < α) (hΔE : E < Δ)
    (hβ : 0 < β) (hδ : 0 ≤ δ) (A τ : ℝ) :
    Tendsto (fun L : ℝ ↦ pde1BoundaryValue α E Δ β L
        (pde1SteadyState A (pde1DecayRate α E Δ β δ)) τ)
      atTop (𝓝 ((β / (β + δ)) * A)) := by
  set lam := pde1DecayRate α E Δ β δ
  have hbd : 0 < β + δ := add_pos_of_pos_of_nonneg hβ hδ
  have hden : 0 < α * (Real.exp Δ - Real.exp E) :=
    mul_pos hα (sub_pos.mpr (Real.exp_lt_exp.mpr hΔE))
  have hlam_pos : 0 < lam := by
    simp only [lam, pde1DecayRate_def]
    exact div_pos hbd hden
  have hcongr : (fun L : ℝ ↦ pde1BoundaryValue α E Δ β L (pde1SteadyState A lam) τ) =
      fun L : ℝ ↦ (β / (β + δ)) * A * (1 - Real.exp (- lam * L)) := by
    ext L
    exact pde1BoundaryValue_steadyState hα.ne' hΔE.ne' hbd.ne' A L τ
  rw [hcongr]
  have hlim : Tendsto (fun L : ℝ ↦ - lam * L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam_pos)
  have hexp : Tendsto (fun L : ℝ ↦ Real.exp (- lam * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlim
  have hres := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul ((β / (β + δ)) * A)
  simpa using hres

/-- In the lossless case $\delta = 0$, the half-line limit $L \to \infty$ of the nonlocal renewal
integral of $A e^{-\lambda_1 x}$ converges to the boundary value $A = f(\tau, 0)$. -/
theorem tendsto_pde1BoundaryValue_steadyState_zero_loss {α E Δ β : ℝ} (hα : 0 < α) (hΔE : E < Δ)
    (hβ : 0 < β) (A τ : ℝ) :
    Tendsto (fun L : ℝ ↦ pde1BoundaryValue α E Δ β L
        (pde1SteadyState A (pde1DecayRate α E Δ β 0)) τ)
      atTop (𝓝 (pde1SteadyState A (pde1DecayRate α E Δ β 0) τ 0)) := by
  have hlim := tendsto_pde1BoundaryValue_steadyState hα hΔE hβ le_rfl A τ
  have htarget : (β / (β + 0)) * A = pde1SteadyState A (pde1DecayRate α E Δ β 0) τ 0 := by
    rw [add_zero, div_self hβ.ne', one_mul, pde1SteadyState_def, mul_zero, Real.exp_zero, mul_one]
  rwa [htarget] at hlim

/-- Discrepancy at `main.tex:1874-1882`: when $\beta > 0$ and $\delta > 0$, no nonzero
exponential profile $A e^{-\lambda_1 x}$ satisfies `\eqref{PDE1bound}`, either for any finite
$L \ge 0$ or in the half-line limit $L \to \infty$ (where the boundary integral approaches
$\frac{\beta}{\beta + \delta} A \ne A$). -/
theorem pde1BoundaryValue_steadyState_ne_of_pos_loss {α E Δ β δ : ℝ} (hα : 0 < α)
    (hΔE : E < Δ) (hβ : 0 < β) (hδ : 0 < δ) {A : ℝ} (hA : A ≠ 0) (τ : ℝ) :
    ((β / (β + δ)) * A ≠ pde1SteadyState A (pde1DecayRate α E Δ β δ) τ 0) ∧
      ∀ L : ℝ, 0 ≤ L →
        pde1BoundaryValue α E Δ β L (pde1SteadyState A (pde1DecayRate α E Δ β δ)) τ ≠
          pde1SteadyState A (pde1DecayRate α E Δ β δ) τ 0 := by
  have hbd : 0 < β + δ := add_pos hβ hδ
  have hrat_lt : β / (β + δ) < 1 := (div_lt_one hbd).mpr (lt_add_of_pos_right β hδ)
  have hrat_pos : 0 < β / (β + δ) := div_pos hβ hbd
  have hf0 : pde1SteadyState A (pde1DecayRate α E Δ β δ) τ 0 = A := by
    simp [pde1SteadyState_def]
  rw [hf0]
  refine ⟨fun hEq ↦ hA ?_, fun L hL hEq ↦ hA ?_⟩
  · have h1 : (β / (β + δ) - 1) * A = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hrat_lt.ne)
  · rw [pde1BoundaryValue_steadyState hα.ne' hΔE.ne' hbd.ne' A L τ] at hEq
    have hden : 0 < α * (Real.exp Δ - Real.exp E) :=
      mul_pos hα (sub_pos.mpr (Real.exp_lt_exp.mpr hΔE))
    have hlam_pos : 0 < pde1DecayRate α E Δ β δ := by
      rw [pde1DecayRate_def]
      exact div_pos hbd hden
    have hexp_pos : 0 < Real.exp (- pde1DecayRate α E Δ β δ * L) := Real.exp_pos _
    have hexp_le : Real.exp (- pde1DecayRate α E Δ β δ * L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hfac_lt : (β / (β + δ)) * (1 - Real.exp (- pde1DecayRate α E Δ β δ * L)) < 1 := by
      have h1 : 1 - Real.exp (- pde1DecayRate α E Δ β δ * L) < 1 := by linarith
      calc
        (β / (β + δ)) * (1 - Real.exp (- pde1DecayRate α E Δ β δ * L))
          < (β / (β + δ)) * 1 := mul_lt_mul_of_pos_left h1 hrat_pos
        _ < 1 := by linarith
    have hfac_eq : ((β / (β + δ)) * (1 - Real.exp (- pde1DecayRate α E Δ β δ * L)) - 1) * A =
        0 := by
      linarith
    exact (mul_eq_zero.mp hfac_eq).resolve_left (sub_ne_zero.mpr hfac_lt.ne)

/-- Spatial integral identity for Renewal PDE 1 at any time $\tau$:
$\int_0^L \partial_\tau f(\tau, x)\,dx = -\alpha(e^\Delta - e^E) f(\tau, L) -
\delta \int_0^L f(\tau, x)\,dx$. -/
theorem pde1_spatial_integral_balance {α E Δ β δ L : ℝ} (hα : α ≠ 0) (hΔE : Δ ≠ E)
    (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ} {τ : ℝ}
    (hpde : ∀ x ∈ Set.Icc 0 L, pde1Residual α E Δ β δ f τ x = 0)
    (hbc : f τ 0 = pde1BoundaryValue α E Δ β L f τ)
    (hdiffx : ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y ↦ f τ y) (deriv (fun y ↦ f τ y) x) x)
    (hint_f : IntervalIntegrable (fun x ↦ f τ x) volume 0 L)
    (hint_dx : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f τ y) x) volume 0 L) :
    (∫ x in (0 : ℝ)..L, deriv (fun t ↦ f t x) τ) =
      - α * (Real.exp Δ - Real.exp E) * f τ L - δ * ∫ x in (0 : ℝ)..L, f τ x := by
  have hcongr : Set.EqOn (fun x ↦ deriv (fun t ↦ f t x) τ)
      (fun x ↦ - (β + δ) * f τ x - α * (Real.exp Δ - Real.exp E) * deriv (fun y ↦ f τ y) x)
      (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le hL] at hx
    have h0 := hpde x hx
    rw [pde1Residual_def] at h0
    linarith
  have hftc : (∫ x in (0 : ℝ)..L, deriv (fun y ↦ f τ y) x) = f τ L - f τ 0 := by
    refine integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) hint_dx
    rw [Set.uIcc_of_le hL] at hx
    exact hdiffx x hx
  have hΔE1 : Real.exp Δ - Real.exp E ≠ 0 := sub_ne_zero.mpr (Real.exp_injective.ne hΔE)
  have hbd : α * (Real.exp Δ - Real.exp E) * f τ 0 = β * ∫ x in (0 : ℝ)..L, f τ x := by
    rw [hbc, pde1BoundaryValue_def]
    field_simp
  rw [integral_congr hcongr, integral_sub (hint_f.const_mul _) (hint_dx.const_mul _),
    intervalIntegral.integral_const_mul (- (β + δ)) (fun x ↦ f τ x),
    intervalIntegral.integral_const_mul (α * (Real.exp Δ - Real.exp E))
      (fun x ↦ deriv (fun y ↦ f τ y) x),
    hftc]
  linarith

private lemma intervalIntegrable_of_continuousOn_box {g : ℝ → ℝ → ℝ} {τ₀ ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L)) :
    ∃ C : ℝ, ∀ t ∈ Metric.ball τ₀ ε, ∀ x ∈ Set.Icc 0 L, ‖g t x‖ ≤ C := by
  have hcomp : IsCompact (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L) :=
    (isCompact_closedBall τ₀ ε).prod isCompact_Icc
  have hne : (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L).Nonempty :=
    ⟨(τ₀, 0), Metric.mem_closedBall_self hε.le, Set.left_mem_Icc.mpr hL⟩
  obtain ⟨p, _, hpmax⟩ := hcomp.exists_isMaxOn hne hcont.norm
  refine ⟨‖g p.1 p.2‖, fun t ht x hx ↦ ?_⟩
  exact hpmax (Set.mk_mem_prod (Metric.ball_subset_closedBall ht) hx)

private lemma hasDerivAt_integral_box {f : ℝ → ℝ → ℝ} {τ₀ ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hderiv_t : ∀ t ∈ Metric.ball τ₀ ε, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t)
    (hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L))
    (hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L)) :
    IntervalIntegrable (fun x ↦ deriv (fun s ↦ f s x) τ₀) volume 0 L ∧
      IntervalIntegrable (fun x ↦ f τ₀ x) volume 0 L ∧
      HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, f τ x)
        (∫ x in (0 : ℝ)..L, deriv (fun s ↦ f s x) τ₀) τ₀ := by
  obtain ⟨C, hbound⟩ := intervalIntegrable_of_continuousOn_box
    (g := fun t x ↦ deriv (fun s ↦ f s x) t) hε hL hcont_t
  have hint_f : ∀ t ∈ Metric.ball τ₀ ε, IntervalIntegrable (fun x ↦ f t x) volume 0 L := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hL]
    exact hcont_f.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ Set.mk_mem_prod (Metric.ball_subset_closedBall ht) hx)
  have hint_t0 : IntervalIntegrable (fun x ↦ deriv (fun s ↦ f s x) τ₀) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hL]
    exact hcont_t.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ Set.mk_mem_prod (Metric.mem_closedBall_self hε.le) hx)
  have hF_meas : ∀ᶠ t in 𝓝 τ₀,
      AEStronglyMeasurable (fun x ↦ f t x) (volume.restrict (Set.uIoc 0 L)) := by
    rw [Set.uIoc_of_le hL]
    exact eventually_nhds_iff.mpr ⟨Metric.ball τ₀ ε,
      fun t ht ↦ (hint_f t ht).aestronglyMeasurable, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩
  have ht0_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ f s x) τ₀)
      (volume.restrict (Set.uIoc 0 L)) := by
    rw [Set.uIoc_of_le hL]
    exact hint_t0.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L →
      ∀ t ∈ Metric.ball τ₀ ε, ‖deriv (fun s ↦ f s x) t‖ ≤ C := by
    refine ae_of_all volume fun x hx t ht ↦ ?_
    rw [Set.uIoc_of_le hL] at hx
    exact hbound t ht x (Set.Ioc_subset_Icc_self hx)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L →
      ∀ t ∈ Metric.ball τ₀ ε, HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t := by
    refine ae_of_all volume fun x hx t ht ↦ ?_
    rw [Set.uIoc_of_le hL] at hx
    exact hderiv_t t ht x (Set.Ioc_subset_Icc_self hx)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ₀ hε) hF_meas (hint_f τ₀ (Metric.mem_ball_self hε))
    ht0_meas h_bound intervalIntegrable_const h_diff).2
  exact ⟨hint_t0, hint_f τ₀ (Metric.mem_ball_self hε), hleib⟩

/-- Full $C^1$ mass-balance theorem for Renewal PDE 1:
$\frac{d}{d\tau} \int_0^L f(\tau, x)\,dx = -\alpha(e^\Delta - e^E) f(\tau, L) -
\delta \int_0^L f(\tau, x)\,dx$. -/
theorem pde1_mass_balance {α E Δ β δ L : ℝ} (hα : α ≠ 0) (hΔE : Δ ≠ E) (hL : 0 ≤ L)
    {f : ℝ → ℝ → ℝ} {τ₀ ε : ℝ} (hε : 0 < ε)
    (hderiv_t : ∀ t ∈ Metric.ball τ₀ ε, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t)
    (hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L))
    (hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L))
    (hcont_x : ContinuousOn (fun x ↦ deriv (fun y ↦ f τ₀ y) x) (Set.Icc 0 L))
    (hdiff_x : ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y ↦ f τ₀ y) (deriv (fun y ↦ f τ₀ y) x) x)
    (hpde : ∀ x ∈ Set.Icc 0 L, pde1Residual α E Δ β δ f τ₀ x = 0)
    (hbc : f τ₀ 0 = pde1BoundaryValue α E Δ β L f τ₀) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, f τ x)
      (- α * (Real.exp Δ - Real.exp E) * f τ₀ L - δ * ∫ x in (0 : ℝ)..L, f τ₀ x) τ₀ := by
  obtain ⟨_, hint_f0, hleibniz⟩ :=
    hasDerivAt_integral_box hε hL hderiv_t hcont_t hcont_f
  have hint_dx : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f τ₀ y) x) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hL]
    exact hcont_x
  have hbal := pde1_spatial_integral_balance hα hΔE hL hpde hbc hdiff_x hint_f0 hint_dx
  rwa [hbal] at hleibniz

/-- When $\delta > 0$, any nonnegative steady state ($\partial_\tau f = 0$ on $[0, L]$) satisfying
`\eqref{PDE1}` and `\eqref{PDE1bound}` has zero total mass, zero boundary value $f(\tau, 0) = 0$,
and zero outflow value $f(\tau, L) = 0$. -/
theorem pde1_no_nonzero_nonneg_steadyState_of_pos_loss {α E Δ β δ L : ℝ} (hα : 0 < α)
    (hΔE : E < Δ) (hδ : 0 < δ) (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ} {τ : ℝ}
    (hpde : ∀ x ∈ Set.Icc 0 L, pde1Residual α E Δ β δ f τ x = 0)
    (hsteady : ∀ x ∈ Set.Icc 0 L, deriv (fun t ↦ f t x) τ = 0)
    (hbc : f τ 0 = pde1BoundaryValue α E Δ β L f τ)
    (hnonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ f τ x)
    (hdiffx : ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y ↦ f τ y) (deriv (fun y ↦ f τ y) x) x)
    (hint_f : IntervalIntegrable (fun x ↦ f τ x) volume 0 L)
    (hint_dx : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f τ y) x) volume 0 L) :
    (∫ x in (0 : ℝ)..L, f τ x) = 0 ∧ f τ 0 = 0 ∧ f τ L = 0 := by
  have hbal := pde1_spatial_integral_balance hα.ne' hΔE.ne' hL hpde hbc hdiffx hint_f hint_dx
  have hzero_int : (∫ x in (0 : ℝ)..L, deriv (fun t ↦ f t x) τ) = 0 := by
    have hcongr : Set.EqOn (fun x ↦ deriv (fun t ↦ f t x) τ) (fun _ ↦ (0 : ℝ))
        (Set.uIcc 0 L) := by
      intro x hx
      rw [Set.uIcc_of_le hL] at hx
      exact hsteady x hx
    rw [integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hzero_int] at hbal
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..L, f τ x :=
    intervalIntegral.integral_nonneg hL fun x hx ↦ hnonneg x hx
  have hΔE_pos : 0 < α * (Real.exp Δ - Real.exp E) :=
    mul_pos hα (sub_pos.mpr (Real.exp_lt_exp.mpr hΔE))
  have hfL_nn : 0 ≤ f τ L := hnonneg L (Set.right_mem_Icc.mpr hL)
  have h1 : 0 ≤ α * (Real.exp Δ - Real.exp E) * f τ L := mul_nonneg hΔE_pos.le hfL_nn
  have h2 : 0 ≤ δ * ∫ x in (0 : ℝ)..L, f τ x := mul_nonneg hδ.le hint_nn
  have hsum : α * (Real.exp Δ - Real.exp E) * f τ L + δ * ∫ x in (0 : ℝ)..L, f τ x = 0 := by
    linarith
  have hL0 : α * (Real.exp Δ - Real.exp E) * f τ L = 0 := by linarith
  have hi0 : δ * ∫ x in (0 : ℝ)..L, f τ x = 0 := by linarith
  have hint0 : (∫ x in (0 : ℝ)..L, f τ x) = 0 := (mul_eq_zero.mp hi0).resolve_left hδ.ne'
  have hfL0 : f τ L = 0 := (mul_eq_zero.mp hL0).resolve_left hΔE_pos.ne'
  have hf00 : f τ 0 = 0 := by rw [hbc, pde1BoundaryValue_def, hint0, mul_zero]
  exact ⟨hint0, hf00, hfL0⟩

end RenewalPDE1

/-! ### Renewal PDE 2: Operator, Steady State, Discrimination Threshold, and Mass Balance -/

section RenewalPDE2

/-- Exponential spatial decay rate $\lambda_2 = \frac{\beta + \delta}{\alpha(e^\Delta - 1)}$
for Renewal PDE 2. -/
noncomputable def pde2DecayRate (α Δ β δ : ℝ) : ℝ :=
  (β + δ) / (α * (Real.exp Δ - 1))

theorem pde2DecayRate_def (α Δ β δ : ℝ) :
    pde2DecayRate α Δ β δ = (β + δ) / (α * (Real.exp Δ - 1)) := rfl

/-- Nonlocal source coefficient $m(\tau) = \frac{\beta}{1 - e^{-L}} \int_0^L f(\tau, x)\,dx$
for Renewal PDE 2. -/
noncomputable def pde2SourceCoeff (β L : ℝ) (f : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  (β / (1 - Real.exp (-L))) * ∫ x in (0 : ℝ)..L, f τ x

theorem pde2SourceCoeff_def (β L : ℝ) (f : ℝ → ℝ → ℝ) (τ : ℝ) :
    pde2SourceCoeff β L f τ = (β / (1 - Real.exp (-L))) * ∫ x in (0 : ℝ)..L, f τ x := rfl

/-- Pointwise residual of Renewal PDE 2 with the physical rightward backward-difference transport
sign $-\alpha(e^\Delta - 1)\partial_x f$:
$\partial_\tau f(\tau, x) - \bigl(e^{-x} m(\tau) - \beta f(\tau, x) -
\alpha(e^\Delta - 1)\partial_x f(\tau, x) - \delta f(\tau, x)\bigr)$. -/
noncomputable def pde2Residual (α Δ β δ L : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun t ↦ f t x) τ -
    (Real.exp (-x) * pde2SourceCoeff β L f τ - β * f τ x -
      α * (Real.exp Δ - 1) * deriv (fun y ↦ f τ y) x - δ * f τ x)

theorem pde2Residual_def (α Δ β δ L : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    pde2Residual α Δ β δ L f τ x =
      deriv (fun t ↦ f t x) τ -
        (Real.exp (-x) * pde2SourceCoeff β L f τ - β * f τ x -
          α * (Real.exp Δ - 1) * deriv (fun y ↦ f τ y) x - δ * f τ x) := rfl

/-- Pointwise residual with the paper's written transport sign $-\alpha(1 - e^\Delta)
\partial_x f$. -/
noncomputable def pde2WrittenResidual (α Δ β δ L : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  deriv (fun t ↦ f t x) τ -
    (Real.exp (-x) * pde2SourceCoeff β L f τ - β * f τ x -
      α * (1 - Real.exp Δ) * deriv (fun y ↦ f τ y) x - δ * f τ x)

theorem pde2WrittenResidual_def (α Δ β δ L : ℝ) (f : ℝ → ℝ → ℝ) (τ x : ℝ) :
    pde2WrittenResidual α Δ β δ L f τ x =
      deriv (fun t ↦ f t x) τ -
        (Real.exp (-x) * pde2SourceCoeff β L f τ - β * f τ x -
          α * (1 - Real.exp Δ) * deriv (fun y ↦ f τ y) x - δ * f τ x) := rfl

/-- Fixed-source stationary operator for Renewal PDE 2:
$e^{-x} m - \beta g(x) - \alpha(e^\Delta - 1) g'(x) - \delta g(x)$. -/
noncomputable def pde2FixedSourceResidual (α Δ β δ m : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-x) * m - β * g x - α * (Real.exp Δ - 1) * deriv g x - δ * g x

theorem pde2FixedSourceResidual_def (α Δ β δ m : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pde2FixedSourceResidual α Δ β δ m g x =
      Real.exp (-x) * m - β * g x - α * (Real.exp Δ - 1) * deriv g x - δ * g x := rfl

/-- Stationary spatial profile
$g(x) = \frac{m}{\beta + \delta - \alpha(e^\Delta - 1)} e^{-x}
\bigl(1 - e^{(1 - \lambda_2) x}\bigr)$ with
$\lambda_2 = \frac{\beta + \delta}{\alpha(e^\Delta - 1)}$. -/
noncomputable def pde2SteadyStateProfile (α Δ β δ m : ℝ) (x : ℝ) : ℝ :=
  (m / (β + δ - α * (Real.exp Δ - 1))) * Real.exp (-x) *
    (1 - Real.exp ((1 - pde2DecayRate α Δ β δ) * x))

theorem pde2SteadyStateProfile_def (α Δ β δ m x : ℝ) :
    pde2SteadyStateProfile α Δ β δ m x =
      (m / (β + δ - α * (Real.exp Δ - 1))) * Real.exp (-x) *
        (1 - Real.exp ((1 - pde2DecayRate α Δ β δ) * x)) := rfl

/-- The stationary profile satisfies the Dirichlet boundary condition $g(0) = 0$. -/
@[simp]
theorem pde2SteadyStateProfile_zero (α Δ β δ m : ℝ) :
    pde2SteadyStateProfile α Δ β δ m 0 = 0 := by
  simp [pde2SteadyStateProfile_def]

/-- Algebraic expansion $g(x) = \frac{m}{\beta + \delta - \alpha(e^\Delta - 1)}
(e^{-x} - e^{-\lambda_2 x})$. -/
theorem pde2SteadyStateProfile_eq_sub (α Δ β δ m x : ℝ) :
    pde2SteadyStateProfile α Δ β δ m x =
      (m / (β + δ - α * (Real.exp Δ - 1))) *
        (Real.exp (-x) - Real.exp (- pde2DecayRate α Δ β δ * x)) := by
  rw [pde2SteadyStateProfile_def, mul_sub, mul_one, mul_assoc, ← Real.exp_add, ← mul_sub]
  have hexp : -x + (1 - pde2DecayRate α Δ β δ) * x = - pde2DecayRate α Δ β δ * x := by ring
  rw [hexp]

/-- Exact fixed-source stationary solution theorem for Renewal PDE 2: `pde2SteadyStateProfile`
satisfies `pde2FixedSourceResidual α Δ β δ m g x = 0` for all $x \in \mathbb{R}$. -/
theorem pde2FixedSourceResidual_steadyState {α Δ : ℝ} (hα : α ≠ 0) (hΔ : Δ ≠ 0)
    {β δ : ℝ} (hne : β + δ ≠ α * (Real.exp Δ - 1)) (m x : ℝ) :
    pde2FixedSourceResidual α Δ β δ m (pde2SteadyStateProfile α Δ β δ m) x = 0 := by
  set lam := pde2DecayRate α Δ β δ
  set A := m / (β + δ - α * (Real.exp Δ - 1))
  have hcongr : pde2SteadyStateProfile α Δ β δ m =
      fun y ↦ A * (Real.exp (-y) - Real.exp (-lam * y)) := by
    ext y
    exact pde2SteadyStateProfile_eq_sub α Δ β δ m y
  have hderiv : HasDerivAt (pde2SteadyStateProfile α Δ β δ m)
      (A * (- Real.exp (-x) - (- lam * Real.exp (-lam * x)))) x := by
    rw [hcongr]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (- Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y)) (-lam * Real.exp (-lam * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -lam * y) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      simpa [mul_comm] using hlin.exp
    exact (h1.sub h2).const_mul A
  have hΔ1 : Real.exp Δ - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hΔ (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hden2 : β + δ - α * (Real.exp Δ - 1) ≠ 0 := sub_ne_zero.mpr hne
  have hlam : α * (Real.exp Δ - 1) * lam = β + δ := by
    simp only [lam, pde2DecayRate_def]
    field_simp
  have hA : A * (β + δ - α * (Real.exp Δ - 1)) = m := by
    simp only [A]
    field_simp
  rw [pde2FixedSourceResidual_def, hderiv.deriv, pde2SteadyStateProfile_eq_sub]
  calc
    Real.exp (-x) * m - β * (A * (Real.exp (-x) - Real.exp (-lam * x))) -
        α * (Real.exp Δ - 1) * (A * (-Real.exp (-x) - -lam * Real.exp (-lam * x))) -
        δ * (A * (Real.exp (-x) - Real.exp (-lam * x)))
      = Real.exp (-x) * (m - A * (β + δ - α * (Real.exp Δ - 1))) +
          A * Real.exp (-lam * x) * (β + δ - α * (Real.exp Δ - 1) * lam) := by ring
    _ = 0 := by rw [hA, hlam, sub_self, sub_self, mul_zero, mul_zero, add_zero]

/-- Strong discrimination regime for Renewal PDE 2 ($\delta = 0$): the spatial decay exponent
$\lambda_2 = \frac{\beta}{\alpha(e^\Delta - 1)}$ satisfies $\lambda_2 < 1$ if and only if
$e^\Delta > 1 + \frac{\beta}{\alpha}$. -/
theorem pde2DecayRate_lt_one_iff {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (β : ℝ) :
    pde2DecayRate α Δ β 0 < 1 ↔ Real.exp Δ > 1 + β / α := by
  have hden : 0 < α * (Real.exp Δ - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ))
  rw [pde2DecayRate_def, add_zero, div_lt_one hden]
  constructor
  · intro h
    have h1 : β / α < Real.exp Δ - 1 := (div_lt_iff₀' hα).mpr h
    linarith
  · intro h
    have h1 : β / α < Real.exp Δ - 1 := by linarith
    exact (div_lt_iff₀' hα).mp h1

/-- Self-consistent half-line source limit for Renewal PDE 2 ($\delta = 0$): for any
$\alpha, \beta, \Delta > 0$ with $\beta \neq \alpha(e^\Delta - 1)$, the integral ratio
$\frac{\beta}{1 - e^{-L}} \int_0^L g(x)\,dx$ converges to $m$ as $L \to \infty$. -/
theorem tendsto_pde2SourceCoeff_steadyState {α Δ β : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hβ : 0 < β)
    (hne : β ≠ α * (Real.exp Δ - 1)) (m : ℝ) :
    Tendsto (fun L : ℝ ↦ (β / (1 - Real.exp (-L))) *
        ∫ x in (0 : ℝ)..L, pde2SteadyStateProfile α Δ β 0 m x)
      atTop (𝓝 m) := by
  set lam := pde2DecayRate α Δ β 0
  set A := m / (β - α * (Real.exp Δ - 1))
  have hden : 0 < α * (Real.exp Δ - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ))
  have hlam_pos : 0 < lam := by
    simp only [lam, pde2DecayRate_def, add_zero]
    exact div_pos hβ hden
  have hint_eval : ∀ L : ℝ,
      (∫ x in (0 : ℝ)..L, pde2SteadyStateProfile α Δ β 0 m x) =
        A * ((1 - Real.exp (-L)) - (1 - Real.exp (-lam * L)) / lam) := by
    intro L
    have hcongr : pde2SteadyStateProfile α Δ β 0 m =
        fun x ↦ A * (Real.exp (-x) - Real.exp (-lam * x)) := by
      ext x
      simpa [A, lam] using pde2SteadyStateProfile_eq_sub α Δ β 0 m x
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc 0 L,
        HasDerivAt (fun y : ℝ ↦ A * (- Real.exp (-y) + Real.exp (-lam * y) / lam))
          (A * (Real.exp (-x) - Real.exp (-lam * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ - Real.exp (-y)) (Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp.fun_neg
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * y) / lam) (- Real.exp (-lam * x)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ -lam * y) (-lam) x := by
          simpa using (hasDerivAt_id x).const_mul (-lam)
        convert (hlin.exp).div_const lam using 1
        field_simp [hlam_pos.ne']
      convert (h1.fun_add h2).const_mul A using 1
    have hint : IntervalIntegrable (fun x ↦ A * (Real.exp (-x) - Real.exp (-lam * x)))
        volume 0 L := by
      have hcont : Continuous (fun x : ℝ ↦ A * (Real.exp (-x) - Real.exp (-lam * x))) := by
        fun_prop
      exact hcont.intervalIntegrable 0 L
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [neg_zero, Real.exp_zero, mul_zero]
    ring
  simp_rw [hint_eval]
  have hexp1 : Tendsto (fun L : ℝ ↦ Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp2 : Tendsto (fun L : ℝ ↦ Real.exp (-lam * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam_pos))
  have h1m : Tendsto (fun L : ℝ ↦ 1 - Real.exp (-L)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp1
  have hint_lim : Tendsto (fun L : ℝ ↦ A * ((1 - Real.exp (-L)) - (1 - Real.exp (-lam * L)) / lam))
      atTop (𝓝 (A * ((1 - 0) - (1 - 0) / lam))) :=
    ((tendsto_const_nhds.sub hexp1).sub ((tendsto_const_nhds.sub hexp2).div_const lam)).const_mul A
  have hdiv_lim : Tendsto (fun L : ℝ ↦ (β / (1 - Real.exp (-L))) *
      (A * ((1 - Real.exp (-L)) - (1 - Real.exp (-lam * L)) / lam)))
      atTop (𝓝 ((β / (1 - 0)) * (A * ((1 - 0) - (1 - 0) / lam)))) := by
    refine Tendsto.mul (tendsto_const_nhds.div h1m (by norm_num)) hint_lim
  have htarget : (β / (1 - (0 : ℝ))) * (A * ((1 - (0 : ℝ)) - (1 - (0 : ℝ)) / lam)) = m := by
    have hlam_eq : lam = β / (α * (Real.exp Δ - 1)) := by
      simp [lam, pde2DecayRate_def]
    have hsub : β - α * (Real.exp Δ - 1) ≠ 0 := sub_ne_zero.mpr hne
    rw [hlam_eq]
    simp only [A]
    field_simp
  rwa [htarget] at hdiv_lim

/-- Spatial integral identity for Renewal PDE 2 at any time $\tau$ with $f(\tau, 0) = 0$:
$\int_0^L \partial_\tau f(\tau, x)\,dx = -\alpha(e^\Delta - 1) f(\tau, L) -
\delta \int_0^L f(\tau, x)\,dx$. -/
theorem pde2_spatial_integral_balance {α Δ β δ L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ → ℝ} {τ : ℝ}
    (hpde : ∀ x ∈ Set.Icc 0 L, pde2Residual α Δ β δ L f τ x = 0)
    (hbc : f τ 0 = 0)
    (hdiffx : ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y ↦ f τ y) (deriv (fun y ↦ f τ y) x) x)
    (hint_f : IntervalIntegrable (fun x ↦ f τ x) volume 0 L)
    (hint_dx : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f τ y) x) volume 0 L) :
    (∫ x in (0 : ℝ)..L, deriv (fun t ↦ f t x) τ) =
      - α * (Real.exp Δ - 1) * f τ L - δ * ∫ x in (0 : ℝ)..L, f τ x := by
  have hcongr : Set.EqOn (fun x ↦ deriv (fun t ↦ f t x) τ)
      (fun x ↦ Real.exp (-x) * pde2SourceCoeff β L f τ - (β + δ) * f τ x -
        α * (Real.exp Δ - 1) * deriv (fun y ↦ f τ y) x)
      (Set.uIcc 0 L) := by
    intro x hx
    rw [Set.uIcc_of_le hL.le] at hx
    have h0 := hpde x hx
    rw [pde2Residual_def] at h0
    linarith
  have hftc_dx : (∫ x in (0 : ℝ)..L, deriv (fun y ↦ f τ y) x) = f τ L - f τ 0 := by
    refine integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) hint_dx
    rw [Set.uIcc_of_le hL.le] at hx
    exact hdiffx x hx
  have hftc_exp : (∫ x in (0 : ℝ)..L, Real.exp (-x)) = 1 - Real.exp (-L) := by
    have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun y : ℝ ↦ - Real.exp (-y)) (Real.exp (-x)) x :=
      fun x _ ↦ by simpa using (hasDerivAt_neg x).exp.fun_neg
    have hint_e : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x)) volume 0 L :=
      (by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-x))).intervalIntegrable 0 L
    rw [integral_eq_sub_of_hasDerivAt hderiv hint_e]
    simp
    ring
  have hint_src : IntervalIntegrable (fun x ↦ Real.exp (-x) * pde2SourceCoeff β L f τ) volume 0 L :=
    ((by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-x))).intervalIntegrable 0 L).mul_const _
  have hsrc : (∫ x in (0 : ℝ)..L, Real.exp (-x) * pde2SourceCoeff β L f τ) =
      β * ∫ x in (0 : ℝ)..L, f τ x := by
    rw [intervalIntegral.integral_mul_const, hftc_exp, pde2SourceCoeff_def]
    have h1e : 1 - Real.exp (-L) ≠ 0 := sub_ne_zero.mpr (Ne.symm (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos hL)).ne)
    field_simp
  rw [integral_congr hcongr,
    integral_sub (hint_src.sub (hint_f.const_mul _)) (hint_dx.const_mul _),
    integral_sub hint_src (hint_f.const_mul _), hsrc,
    intervalIntegral.integral_const_mul (β + δ) (fun x ↦ f τ x),
    intervalIntegral.integral_const_mul (α * (Real.exp Δ - 1))
      (fun x ↦ deriv (fun y ↦ f τ y) x),
    hftc_dx, hbc]
  ring

/-- Full $C^1$ mass-balance theorem for Renewal PDE 2:
$\frac{d}{d\tau} \int_0^L f(\tau, x)\,dx = -\alpha(e^\Delta - 1) f(\tau, L) -
\delta \int_0^L f(\tau, x)\,dx$. -/
theorem pde2_mass_balance {α Δ β δ L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ → ℝ} {τ₀ ε : ℝ} (hε : 0 < ε)
    (hderiv_t : ∀ t ∈ Metric.ball τ₀ ε, ∀ x ∈ Set.Icc 0 L,
      HasDerivAt (fun s ↦ f s x) (deriv (fun s ↦ f s x) t) t)
    (hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f s p.2) p.1)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L))
    (hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Metric.closedBall τ₀ ε ×ˢ Set.Icc 0 L))
    (hcont_x : ContinuousOn (fun x ↦ deriv (fun y ↦ f τ₀ y) x) (Set.Icc 0 L))
    (hdiff_x : ∀ x ∈ Set.Icc 0 L, HasDerivAt (fun y ↦ f τ₀ y) (deriv (fun y ↦ f τ₀ y) x) x)
    (hpde : ∀ x ∈ Set.Icc 0 L, pde2Residual α Δ β δ L f τ₀ x = 0)
    (hbc : f τ₀ 0 = 0) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, f τ x)
      (- α * (Real.exp Δ - 1) * f τ₀ L - δ * ∫ x in (0 : ℝ)..L, f τ₀ x) τ₀ := by
  obtain ⟨_, hint_f0, hleibniz⟩ :=
    hasDerivAt_integral_box hε hL.le hderiv_t hcont_t hcont_f
  have hint_dx : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f τ₀ y) x) volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hL.le]
    exact hcont_x
  have hbal := pde2_spatial_integral_balance hL hpde hbc hdiff_x hint_f0 hint_dx
  rwa [hbal] at hleibniz

/-- Sign discrepancy witness for the written transport term $-\alpha(1 - e^\Delta)\partial_x f$:
substituting $f(x) = \overline{m} e^{-x}(1 + C e^{(1-\lambda)x})$ with $\lambda =
\frac{\beta}{\alpha(e^\Delta - 1)}$ leaves a nonzero residual $-2\beta \overline{m} C
e^{-\lambda x}$ on the homogeneous mode whenever $\beta = 1 - \alpha(e^\Delta - 1)$ and
$\beta, \overline{m}, C \neq 0$. -/
theorem pde2WrittenResidual_sign_erratum {α Δ : ℝ} (hα : α ≠ 0) (hΔ : Δ ≠ 0)
    {β m C : ℝ} (hbal : β + α * (Real.exp Δ - 1) = 1)
    (hβ : β ≠ 0) (hm : m ≠ 0) (hC : C ≠ 0) (x : ℝ) :
    let lam := pde2DecayRate α Δ β 0
    let g : ℝ → ℝ := fun y ↦ m * Real.exp (-y) * (1 + C * Real.exp ((1 - lam) * y))
    Real.exp (-x) * m - β * g x - α * (1 - Real.exp Δ) * deriv g x ≠ 0 := by
  intro lam g
  have hcongr : g = fun y ↦ m * Real.exp (-y) + m * C * Real.exp (-lam * y) := by
    ext y
    simp only [g]
    have hexp : Real.exp (-y) * Real.exp ((1 - lam) * y) = Real.exp (-lam * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      m * Real.exp (-y) * (1 + C * Real.exp ((1 - lam) * y))
        = m * Real.exp (-y) + m * C * (Real.exp (-y) * Real.exp ((1 - lam) * y)) := by ring
      _ = m * Real.exp (-y) + m * C * Real.exp (-lam * y) := by rw [hexp]
  have hderiv : HasDerivAt g (- m * Real.exp (-x) - m * C * lam * Real.exp (-lam * x)) x := by
    rw [hcongr]
    have h1 : HasDerivAt (fun y : ℝ ↦ m * Real.exp (-y)) (- m * Real.exp (-x)) x := by
      simpa [mul_comm] using (hasDerivAt_neg x).exp.const_mul m
    have h2 : HasDerivAt (fun y : ℝ ↦ m * C * Real.exp (-lam * y))
        (- (m * C * lam * Real.exp (-lam * x))) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -lam * y) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul (m * C)
    exact h1.fun_add h2
  have hΔ1 : Real.exp Δ - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hΔ (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hlam : α * (Real.exp Δ - 1) * lam = β := by
    simp only [lam, pde2DecayRate_def, add_zero]
    field_simp
  have hpart : 1 - β - α * (Real.exp Δ - 1) = 0 := by linarith
  rw [hderiv.deriv, hcongr]
  have hval : Real.exp (-x) * m - β * (m * Real.exp (-x) + m * C * Real.exp (-lam * x)) -
      α * (1 - Real.exp Δ) * (-m * Real.exp (-x) - m * C * lam * Real.exp (-lam * x)) =
      - (2 * β * m * C * Real.exp (-lam * x)) := by
    calc
      Real.exp (-x) * m - β * (m * Real.exp (-x) + m * C * Real.exp (-lam * x)) -
          α * (1 - Real.exp Δ) * (-m * Real.exp (-x) - m * C * lam * Real.exp (-lam * x))
        = m * Real.exp (-x) * (1 - β - α * (Real.exp Δ - 1)) -
            m * C * Real.exp (-lam * x) * (β + α * (Real.exp Δ - 1) * lam) := by ring
      _ = - (2 * β * m * C * Real.exp (-lam * x)) := by rw [hpart, hlam]; ring
  rw [hval]
  refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hm) hC) (Real.exp_ne_zero _))
  exact mul_ne_zero (by norm_num) hβ

end RenewalPDE2

/-! ### Boundary-Layer Matching Recurrence Solution -/

section BoundaryLayerRecurrence

/-- Exponential boundary-layer coefficient $B_1 = \frac{-1}{\alpha(e^E - 1)(e^\Delta - 1)}$. -/
noncomputable def boundaryLayerB1 (α E Δ : ℝ) : ℝ :=
  -1 / (α * (Real.exp E - 1) * (Real.exp Δ - 1))

theorem boundaryLayerB1_def (α E Δ : ℝ) :
    boundaryLayerB1 α E Δ = -1 / (α * (Real.exp E - 1) * (Real.exp Δ - 1)) := rfl

/-- Far-field plateau constant $B_2(n_S) = \frac{n_S}{\alpha(1 - e^{-E})(e^\Delta - e^E)}$. -/
noncomputable def boundaryLayerB2 (α E Δ nS : ℝ) : ℝ :=
  nS / (α * (1 - Real.exp (-E)) * (Real.exp Δ - Real.exp E))

theorem boundaryLayerB2_def (α E Δ nS : ℝ) :
    boundaryLayerB2 α E Δ nS = nS / (α * (1 - Real.exp (-E)) * (Real.exp Δ - Real.exp E)) := rfl

/-- Exact discrete boundary-layer matching sequence $n_k = B_1 n_S e^{-kE} + B_2(n_S)$. -/
noncomputable def boundaryLayerSol (α E Δ nS : ℝ) (k : ℕ) : ℝ :=
  boundaryLayerB1 α E Δ * nS * Real.exp (-(k : ℝ) * E) + boundaryLayerB2 α E Δ nS

theorem boundaryLayerSol_def (α E Δ nS : ℝ) (k : ℕ) :
    boundaryLayerSol α E Δ nS k =
      boundaryLayerB1 α E Δ * nS * Real.exp (-(k : ℝ) * E) + boundaryLayerB2 α E Δ nS := rfl

/-- Boundary equation at $k = 0$: $0 = n_S + \alpha e^E n_1 - \alpha e^\Delta n_0$. -/
theorem boundaryLayerSol_eq_zero {α E Δ : ℝ} (hα : α ≠ 0) (hE : E ≠ 0) (hΔ : Δ ≠ 0)
    (hΔE : Δ ≠ E) (nS : ℝ) :
    0 = nS + α * Real.exp E * boundaryLayerSol α E Δ nS 1 -
      α * Real.exp Δ * boundaryLayerSol α E Δ nS 0 := by
  simp only [boundaryLayerSol_def, boundaryLayerB1_def, boundaryLayerB2_def, Nat.cast_zero,
    neg_zero, zero_mul, Real.exp_zero, mul_one, Nat.cast_one, neg_mul, one_mul]
  have hE1 : Real.exp E - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hE (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hΔ1 : Real.exp Δ - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hΔ (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hΔE1 : Real.exp Δ - Real.exp E ≠ 0 := sub_ne_zero.mpr (Real.exp_injective.ne hΔE)
  have hmE : 1 - Real.exp (-E) ≠ 0 := by
    have h1 : Real.exp (-E) ≠ 1 :=
      fun h ↦ neg_ne_zero.mpr hE (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h)
    exact sub_ne_zero.mpr h1.symm
  have hE_ne : Real.exp E ≠ 0 := Real.exp_ne_zero E
  rw [Real.exp_neg E]
  symm
  field_simp
  ring

/-- Interior recurrence for all $k \ge 1$:
$0 = n_S e^{-kE} - \alpha(e^E + e^\Delta) n_k + \alpha e^E n_{k+1} + \alpha e^\Delta n_{k-1}$. -/
theorem boundaryLayerSol_recurrence {α E Δ : ℝ} (hα : α ≠ 0) (hE : E ≠ 0) (hΔ : Δ ≠ 0)
    (nS : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 = nS * Real.exp (-(k : ℝ) * E) -
      α * (Real.exp E + Real.exp Δ) * boundaryLayerSol α E Δ nS k +
      α * Real.exp E * boundaryLayerSol α E Δ nS (k + 1) +
      α * Real.exp Δ * boundaryLayerSol α E Δ nS (k - 1) := by
  simp only [boundaryLayerSol_def, boundaryLayerB1_def]
  have hE1 : Real.exp E - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hE (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hΔ1 : Real.exp Δ - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hΔ (by rwa [← Real.exp_zero, Real.exp_injective.eq_iff] at h))
  have hk1 : Real.exp (-((k + 1 : ℕ) : ℝ) * E) = Real.exp (-(k : ℝ) * E) * Real.exp (-E) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hkm1 : Real.exp (-((k - 1 : ℕ) : ℝ) * E) = Real.exp (-(k : ℝ) * E) * Real.exp E := by
    rw [← Real.exp_add]
    congr 1
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred hk
    rw [hcast]
    ring
  have hE_ne : Real.exp E ≠ 0 := Real.exp_ne_zero E
  rw [hk1, hkm1, Real.exp_neg E]
  symm
  field_simp
  ring

/-- Far-field plateau convergence $\lim_{k \to \infty} n_k = B_2(n_S)$ when $E > 0$. -/
theorem tendsto_boundaryLayerSol_atTop {E : ℝ} (hE : 0 < E) (α Δ nS : ℝ) :
    Tendsto (boundaryLayerSol α E Δ nS) atTop (𝓝 (boundaryLayerB2 α E Δ nS)) := by
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * (-E)) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (neg_neg_of_pos hE) tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun k : ℕ ↦ -(k : ℝ) * E) atTop atBot := by
    convert hlim using 1
    ext k
    ring
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlim'
  have hcongr : boundaryLayerSol α E Δ nS =
      fun k : ℕ ↦ (boundaryLayerB1 α E Δ * nS) * Real.exp (-(k : ℝ) * E) +
        boundaryLayerB2 α E Δ nS := by
    ext k
    simp [boundaryLayerSol_def]
  rw [hcongr]
  simpa using (hexp.const_mul (boundaryLayerB1 α E Δ * nS)).add_const (boundaryLayerB2 α E Δ nS)

end BoundaryLayerRecurrence

/-! ### Large-$N$ Continuum Scaling Limits -/

section ScalingLimits

private lemma tendsto_div_nat_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun N : ℕ ↦ c / (N : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_ne_zero hc hNpos.ne'

private lemma tendsto_mul_log_one_add_div {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (1 + c / (N : ℝ))) atTop (𝓝 c) := by
  have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  have hcomp := hslope.comp (tendsto_div_nat_nhdsWithin_zero hc)
  have hcongr : Tendsto (fun N : ℕ ↦ c⁻¹ * ((N : ℝ) * Real.log (1 + c / (N : ℝ))))
      atTop (𝓝 (1 : ℝ)⁻¹) := by
    refine hcomp.congr fun N ↦ ?_
    simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul, inv_div]
    ring
  rw [inv_one] at hcongr
  simpa [hc] using hcongr.const_mul c

/-- Scaling limit of the critical chemical potential $\Delta_c$ in Renewal PDE 1:
$\lim_{N \to \infty} N \Delta_c(\alpha, E, \log(\beta / N)) = \frac{\beta}{\alpha(e^E - 1)}$. -/
theorem tendsto_scaled_critDelta_pde1 {α E β : ℝ} (hα : 0 < α) (hE : 0 < E) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * critDelta α E (Real.log (β / (N : ℝ))))
      atTop (𝓝 (β / (α * (Real.exp E - 1)))) := by
  set c := β / (α * (Real.exp E - 1))
  have hden : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  have hc : c ≠ 0 := (div_pos hβ hden).ne'
  refine (tendsto_mul_log_one_add_div hc).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [critDelta_def, Real.exp_log (div_pos hβ hNpos)]
  congr 2
  simp only [c]
  ring

private lemma tendsto_scaled_psiExponent_aux {α β E_inf Δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hΔ : E_inf < Δ) {E_seq : ℕ → ℝ} (hE_lim : Tendsto E_seq atTop (𝓝 E_inf)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * psiExponent α (E_seq N) Δ (Real.log (β / (N : ℝ))))
      atTop (𝓝 (β / (α * (Real.exp Δ - Real.exp E_inf)))) := by
  let ε : ℕ → ℝ := fun N ↦ β / (N : ℝ)
  let u : ℕ → ℝ := fun N ↦ α * (Real.exp Δ - Real.exp (E_seq N))
  let S : ℕ → ℝ := fun N ↦ Real.sqrt (omegaDisc α (E_seq N) Δ (Real.log (ε N)))
  let q : ℕ → ℝ := fun N ↦
    ((2 * α * (Real.exp Δ + Real.exp (E_seq N)) + ε N) / (S N + u N) - 1) / (2 * α)
  let h : ℕ → ℝ := fun N ↦
    (phiRate α (E_seq N) Δ (Real.log (ε N)) - Real.exp (E_seq N)) / Real.exp (E_seq N)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexpE_lim : Tendsto (fun N ↦ Real.exp (E_seq N)) atTop (𝓝 (Real.exp E_inf)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hE_lim
  have hu_pos : 0 < α * (Real.exp Δ - Real.exp E_inf) :=
    mul_pos hα (sub_pos.mpr (Real.exp_lt_exp.mpr hΔ))
  have hu_lim : Tendsto u atTop (𝓝 (α * (Real.exp Δ - Real.exp E_inf))) :=
    ((tendsto_const_nhds.sub hexpE_lim).const_mul α)
  have hdisc_lim : Tendsto (fun N ↦ omegaDisc α (E_seq N) Δ (Real.log (ε N)))
      atTop (𝓝 ((α * (Real.exp Δ - Real.exp E_inf)) ^ 2)) := by
    have hcongr : (fun N ↦ omegaDisc α (E_seq N) Δ (Real.log (ε N))) =ᶠ[atTop]
        fun N ↦ u N ^ 2 + 2 * α * (Real.exp Δ + Real.exp (E_seq N)) * ε N + ε N ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [omegaDisc_def, omegaZero_def, Real.exp_log (div_pos hβ hNpos), Real.exp_add]
      simp only [u, ε]
      ring
    refine Tendsto.congr' hcongr.symm ?_
    have hlim : Tendsto (fun N ↦ u N ^ 2 + 2 * α * (Real.exp Δ + Real.exp (E_seq N)) * ε N +
        ε N ^ 2) atTop
        (𝓝 ((α * (Real.exp Δ - Real.exp E_inf)) ^ 2 +
          2 * α * (Real.exp Δ + Real.exp E_inf) * 0 + 0 ^ 2)) :=
      ((hu_lim.pow 2).add (((tendsto_const_nhds.add hexpE_lim).const_mul (2 * α)).mul hε_lim)).add
        (hε_lim.pow 2)
    simpa using hlim
  have hS_lim : Tendsto S atTop (𝓝 (α * (Real.exp Δ - Real.exp E_inf))) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hdisc_lim).trans
      (by rw [Real.sqrt_sq hu_pos.le])
  have hSu_ne : α * (Real.exp Δ - Real.exp E_inf) + α * (Real.exp Δ - Real.exp E_inf) ≠ 0 := by
    linarith
  have hq_lim : Tendsto q atTop (𝓝 (Real.exp E_inf / (α * (Real.exp Δ - Real.exp E_inf)))) := by
    have hraw : Tendsto q atTop
        (𝓝 (((2 * α * (Real.exp Δ + Real.exp E_inf) + 0) /
          (α * (Real.exp Δ - Real.exp E_inf) + α * (Real.exp Δ - Real.exp E_inf)) - 1) /
          (2 * α))) :=
      (((((tendsto_const_nhds.add hexpE_lim).const_mul (2 * α)).add hε_lim).div
        (hS_lim.add hu_lim) hSu_ne).sub_const 1).div_const (2 * α)
    have hval : ((2 * α * (Real.exp Δ + Real.exp E_inf) + 0) /
        (α * (Real.exp Δ - Real.exp E_inf) + α * (Real.exp Δ - Real.exp E_inf)) - 1) /
        (2 * α) = Real.exp E_inf / (α * (Real.exp Δ - Real.exp E_inf)) := by
      have hsub : Real.exp Δ - Real.exp E_inf ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_exp.mpr hΔ)).ne'
      field_simp [hα.ne', hsub]
      ring
    rwa [hval] at hraw
  have hh_eq : h =ᶠ[atTop] fun N ↦ - (ε N * q N) / Real.exp (E_seq N) := by
    filter_upwards [eventually_ge_atTop 1, (hS_lim.add hu_lim).eventually_ne hSu_ne] with
      N hN hSuN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hεpos : 0 < ε N := div_pos hβ hNpos
    have hdisc_nonneg : 0 ≤ omegaDisc α (E_seq N) Δ (Real.log (ε N)) :=
      (omegaDisc_pos hα (E_seq N) Δ (Real.log (ε N))).le
    have hS_sq : S N ^ 2 = u N ^ 2 + 2 * α * (Real.exp Δ + Real.exp (E_seq N)) * ε N + ε N ^ 2 := by
      simp only [S]
      rw [Real.sq_sqrt hdisc_nonneg, omegaDisc_def, omegaZero_def, Real.exp_log hεpos, Real.exp_add]
      simp only [u, ε]
      ring
    have hSu_diff : S N - u N =
        ε N * ((2 * α * (Real.exp Δ + Real.exp (E_seq N)) + ε N) / (S N + u N)) := by
      rw [← mul_div_assoc, eq_div_iff hSuN]
      nlinarith [hS_sq]
    have hphi_sub : phiRate α (E_seq N) Δ (Real.log (ε N)) - Real.exp (E_seq N) =
        - (ε N * q N) := by
      rw [phiRate_def, omegaZero_def, Real.exp_log hεpos]
      have h1 : (ε N + α * (Real.exp (E_seq N) + Real.exp Δ) - S N) / (2 * α) -
          Real.exp (E_seq N) = (ε N - (S N - u N)) / (2 * α) := by
        simp only [u]
        field_simp [hα.ne']
        ring
      rw [h1, hSu_diff]
      simp only [q]
      field_simp [hα.ne']
      ring
    simp only [h]
    rw [hphi_sub]
  have hh_lim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · refine Tendsto.congr' hh_eq.symm ?_
      have h0 : - ((0 : ℝ) * (Real.exp E_inf / (α * (Real.exp Δ - Real.exp E_inf)))) /
          Real.exp E_inf = 0 := by simp
      rw [← h0]
      exact ((hε_lim.mul hq_lim).neg).div hexpE_lim (Real.exp_ne_zero E_inf)
    · filter_upwards with N
      simp only [h, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero (sub_ne_zero.mpr (phiRate_lt_exp hα (E_seq N) Δ (Real.log (ε N))).ne)
        (Real.exp_ne_zero _)
  have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp hh_lim
  have hnh_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * h N) atTop
      (𝓝 (- (β / (α * (Real.exp Δ - Real.exp E_inf))))) := by
    have hcongr : (fun N : ℕ ↦ (N : ℝ) * h N) =ᶠ[atTop]
        fun N : ℕ ↦ - (β * q N) / Real.exp (E_seq N) := by
      filter_upwards [eventually_ge_atTop 1, hh_eq] with N hN hhN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hhN]
      simp only [ε]
      field_simp [hNpos.ne']
    refine Tendsto.congr' hcongr.symm ?_
    have hraw := ((hq_lim.const_mul β).neg).div hexpE_lim (Real.exp_ne_zero E_inf)
    have hval : - (β * (Real.exp E_inf / (α * (Real.exp Δ - Real.exp E_inf)))) / Real.exp E_inf =
        - (β / (α * (Real.exp Δ - Real.exp E_inf))) := by
      have hsub : Real.exp Δ - Real.exp E_inf ≠ 0 :=
        (sub_pos.mpr (Real.exp_lt_exp.mpr hΔ)).ne'
      field_simp [hα.ne', hsub, (Real.exp_pos E_inf).ne']
    rwa [hval] at hraw
  have hprod_lim := (hnh_lim.neg).mul hslope
  have hfinal_congr : Tendsto
      (fun N : ℕ ↦ (N : ℝ) * psiExponent α (E_seq N) Δ (Real.log (β / (N : ℝ))))
      atTop (𝓝 (- (- (β / (α * (Real.exp Δ - Real.exp E_inf)))) * (1 : ℝ)⁻¹)) := by
    refine hprod_lim.congr fun N ↦ ?_
    have h1h : 1 + h N = phiRate α (E_seq N) Δ (Real.log (ε N)) / Real.exp (E_seq N) := by
      simp only [h]
      field_simp [(Real.exp_pos (E_seq N)).ne']
      ring
    have hpsi : psiExponent α (E_seq N) Δ (Real.log (ε N)) = - Real.log (1 + h N) := by
      rw [h1h, psiExponent_def,
        Real.log_div (phiRate_pos hα (E_seq N) Δ (Real.log (ε N))).ne' (Real.exp_ne_zero _),
        Real.log_exp]
      ring
    have hh_ne : h N ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (phiRate_lt_exp hα (E_seq N) Δ (Real.log (ε N))).ne)
        (Real.exp_ne_zero _)
    simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul]
    rw [hpsi]
    change - ((N : ℝ) * h N) * ((h N)⁻¹ * Real.log (1 + h N)) =
      (N : ℝ) * (- Real.log (1 + h N))
    field_simp [hh_ne]
  simpa using hfinal_congr

/-- Scaling limit of the spatial decay exponent $\psi_\Delta$ in Renewal PDE 1:
for $\alpha > 0$, $\Delta > E$, and $\beta > 0$,
$\lim_{N \to \infty} N \psi_\Delta(\alpha, E, \Delta, \log(\beta / N)) =
\frac{\beta}{\alpha(e^\Delta - e^E)}$. -/
theorem tendsto_scaled_psiExponent_pde1 {α E Δ β : ℝ} (hα : 0 < α) (hΔ : E < Δ) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * psiExponent α E Δ (Real.log (β / (N : ℝ))))
      atTop (𝓝 (β / (α * (Real.exp Δ - Real.exp E)))) :=
  tendsto_scaled_psiExponent_aux hα hβ hΔ tendsto_const_nhds

/-- Scaling limit of the spatial decay exponent $\psi_\Delta$ in Renewal PDE 2 ($E = 1/N$):
for $\alpha > 0$, $\Delta > 0$, and $\beta > 0$,
$\lim_{N \to \infty} N \psi_\Delta(\alpha, 1/N, \Delta, \log(\beta / N)) =
\frac{\beta}{\alpha(e^\Delta - 1)}$. -/
theorem tendsto_scaled_psiExponent_pde2 {α Δ β : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hβ : 0 < β) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) * psiExponent α (1 / (N : ℝ)) Δ (Real.log (β / (N : ℝ))))
      atTop (𝓝 (β / (α * (Real.exp Δ - 1)))) := by
  have hE_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_scaled_psiExponent_aux hα hβ hΔ hE_lim

/-- Scaling limit of the critical threshold $e^{\Delta_c}$ in Renewal PDE 2 ($E = 1/N$):
$\lim_{N \to \infty} \bigl(1 + \frac{\beta}{N \alpha (e^{1/N} - 1)}\bigr) =
1 + \frac{\beta}{\alpha}$, and equivalently
$\lim_{N \to \infty} e^{\Delta_c(\alpha, 1/N, \log(\beta/N))} = 1 + \frac{\beta}{\alpha}$. -/
theorem tendsto_scaled_exp_critDelta_pde2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ 1 + β / ((N : ℝ) * α * (Real.exp (1 / (N : ℝ)) - 1)))
      atTop (𝓝 (1 + β / α)) ∧
    Tendsto (fun N : ℕ ↦ Real.exp (critDelta α (1 / (N : ℝ)) (Real.log (β / (N : ℝ)))))
      atTop (𝓝 (1 + β / α)) := by
  have hexp_slope : Tendsto (fun N : ℕ ↦ (N : ℝ) * (Real.exp (1 / (N : ℝ)) - 1))
      atTop (𝓝 1) := by
    have hslope := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have hcomp := hslope.comp (tendsto_div_nat_nhdsWithin_zero one_ne_zero)
    have hcongr : Tendsto (fun N : ℕ ↦ (N : ℝ) * (Real.exp (1 / (N : ℝ)) - 1))
        atTop (𝓝 (Real.exp 0)) := by
      refine hcomp.congr fun N ↦ ?_
      simp only [Function.comp_apply, zero_add, Real.exp_zero, smul_eq_mul, one_div, inv_inv]
    rwa [Real.exp_zero] at hcongr
  have h1 : Tendsto (fun N : ℕ ↦ 1 + β / ((N : ℝ) * α * (Real.exp (1 / (N : ℝ)) - 1)))
      atTop (𝓝 (1 + β / α)) := by
    have hcongr : (fun N : ℕ ↦ 1 + β / ((N : ℝ) * α * (Real.exp (1 / (N : ℝ)) - 1))) =
        fun N : ℕ ↦ 1 + β / (α * ((N : ℝ) * (Real.exp (1 / (N : ℝ)) - 1))) := by
      ext N
      ring
    rw [hcongr]
    have hden := hexp_slope.const_mul α
    rw [mul_one] at hden
    exact tendsto_const_nhds.add (tendsto_const_nhds.div hden hα.ne')
  refine ⟨h1, h1.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEpos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hNpos
  rw [exp_critDelta hα hEpos, Real.exp_log (div_pos hβ hNpos)]
  field_simp

end ScalingLimits

end Papers.arxiv_2508_19983
