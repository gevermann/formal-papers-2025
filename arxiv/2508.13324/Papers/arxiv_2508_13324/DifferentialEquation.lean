

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Lyra Braga Dognini, Constantino
   Tsallis, "Generalized Algebra Grounded on Nonadditive Entropies", arXiv:2508.13324v2,
   https://arxiv.org/abs/2508.13324v2, DOI: https://doi.org/10.1063/5.0297601. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13324.QDeltaCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonlinear $(q, \delta)$-Deformed Differential Equation (`arXiv:2508.13324v2`, §4 Footnote 6)

Lean 4 formalization of the nonlinear ordinary differential equation
$\frac{dy}{dx^\delta} = a y^q$ ($y(0) = y_0$, $a, q \in \mathbb{R}$, $\delta > 0$, $x \ge 0$)
from Section 4 Footnote 6 (`main.tex:497–503`) of Leandro Lyra Braga Dognini and
Constantino Tsallis, *Generalized Algebra Grounded on Nonadditive Entropies* (`arXiv:2508.13324v2`,
`main.tex`).

We define the canonical solutions `qdODEBaseSol` (in the base variable $t = x^\delta$) and
`qdODESol` (in $x$), prove explicit closed forms, zero-initial values for $q \ge 1$, positivity,
differentiability (at $x = 0$ for $\delta \ge 1$ and in the $x^\delta$-coordinate at $0$ for
all $\delta > 0$, including $0 < \delta < 1$), continuity, uniqueness of positive solutions and
of continuous nonnegative solutions from $y(0) = 0$ for $q \ge 1$, factored $q$-product and
$(q, 1)$-product / $(q, \delta^{-1})$-exponential representations, global regime
characterizations, and the biophysical application of Tsallis–Bemski–Mendes (1999), together with
explicit counterexamples to unguarded factored-product and uniqueness displays.

## Main declarations

- **Canonical solutions & API**: `qdODEBaseSol`, `qdODESol`, `qdODEBaseSol_def`, `qdODESol_def`,
  `qdODESol_one_right`, `qdODEBaseSol_zero`, `qdODESol_zero`, `qdODEBaseSol_zero_init_of_one_le`,
  `qdODESol_zero_init_of_one_le`, `qdODEBaseSol_one`, `qdODEBaseSol_of_ne_one`,
  `qdODEBaseSol_pos`, `qdODESol_pos`, `ofReal_qdODEBaseSol`, `ofReal_qdODESol`.
- **Differentiability & continuity**: `hasDerivAt_qdODEBaseSol`, `hasDerivAt_qdODESol_of_pos`,
  `hasDerivAt_qdODESol_one_right`, `hasDerivWithinAt_qdODESol_zero_of_one_le`,
  `qdODESol_comp_rpow_inv`, `hasDerivWithinAt_qdODESol_comp_rpow_inv_zero`,
  `continuousOn_qdODESol`.
- **Uniqueness of positive and zero-initial solutions**: `eq_qdODEBaseSol_of_hasDerivWithinAt`,
  `eq_qdODESol_of_hasDerivAt`, `eq_qdODEBaseSol_zero_of_one_le`, `eq_qdODESol_zero_of_one_le`.
- **Factored product representation & Tsallis–Bemski–Mendes (1999)**:
  `ofReal_qdODESol_eq_qProd`, `ofReal_qdODESol_eq_qProd_global`, `tsallisBemskiMendes_solution`,
  `tsallisBemskiMendes_unique`, `tsallisBemskiMendes_witness`.
- **Boundary and counterexample witnesses**: `erratum_ode_qdExp_exponent_mismatch_witness`,
  `erratum_ode_qdExp_exponent_mismatch_of_ne_one`, `erratum_ode_qProd_cutoff_lt_one_witness`,
  `erratum_ode_qProd_cutoff_one_lt_witness`, `erratum_ode_zero_nonuniqueness_witness`.

## Source correspondence

From `main.tex` (Section 4, Footnote 6, lines 497–503):
- ODE $\frac{dy}{dx^\delta} = a y^q$ (`main.tex:497`): `qdODEBaseSol`, `qdODESol`,
  `qdODEBaseSol_zero_init_of_one_le`, `qdODESol_zero_init_of_one_le`,
  `hasDerivAt_qdODEBaseSol`, `hasDerivAt_qdODESol_of_pos`, `hasDerivAt_qdODESol_one_right`,
  `hasDerivWithinAt_qdODESol_zero_of_one_le`, `qdODESol_comp_rpow_inv`,
  `hasDerivWithinAt_qdODESol_comp_rpow_inv_zero` (all $\delta > 0$, including $0 < \delta < 1$),
  `continuousOn_qdODESol`, `eq_qdODEBaseSol_of_hasDerivWithinAt`, `eq_qdODESol_of_hasDerivAt`,
  `eq_qdODEBaseSol_zero_of_one_le`, `eq_qdODESol_zero_of_one_le` (for $q \ge 1$ from $y(0) = 0$).
- Factored solution display (`main.tex:498–500`, line 499): `ofReal_qdODESol_eq_qProd`,
  `ofReal_qdODESol_eq_qProd_global`.
- Biophysical decay regime $y(0) = \delta = 1, q \ge 1, a < 0, x \ge 0$ (`main.tex:502–503`):
  `tsallisBemskiMendes_solution`, `tsallisBemskiMendes_unique`, `tsallisBemskiMendes_witness`.

## Formalization notes

Several formulas in Footnote 6 (`main.tex:497–503`) require side conditions or signed-power
adjustments; each case is documented by an explicit counterexample and formalized under sharp
hypotheses:

- **Factored $\exp_{q,\delta}$ exponent (`main.tex:499`)**: The second factored display writes
  $y(0) \otimes_{q,1} \exp_{q,\delta}(a^{1/\delta} x)$. Since $\exp_{q,\delta}(z) =
  \exp_q(|z|_\pm^{1/\delta})$, this yields exponent $x^{1/\delta}$ rather than $x^\delta$
  for every $\delta \ne 1$ (and omits the signed power $|\cdot|_\pm^{1/\delta}$ on $a$).
  Witnessed at `(q, δ, a, y₀, x) = (1, 2, 1, 1, 2)`
  (`erratum_ode_qdExp_exponent_mismatch_witness`) and for all `δ > 0, δ ≠ 1`
  (`erratum_ode_qdExp_exponent_mismatch_of_ne_one`); formalized via
  `qdExp q δ⁻¹ ((a : EReal).signedPow δ⁻¹ * (x : EReal))` in `ofReal_qdODESol_eq_qProd` and
  `ofReal_qdODESol_eq_qProd_global`.
- **Range cutoff for the $q$-product representation (`main.tex:499`)**: Even with the
  $\exp_{q,\delta^{-1}}$ argument, $y(x) = y(0) \otimes_q \exp_q(a x^\delta)$ requires
  $a x^\delta \in \mathrm{range}(\ln_q)$ whenever $y(x) > 0$. For $q < 1$, at
  `(q, δ, a, y₀, x) = (0, 1, -1, 2, 3/2)`, $y(3/2) = 1/2$ whereas $\exp_0(-3/2) = 0$ truncates
  the factored product to $2 \otimes_0 0 = 1$ (`erratum_ode_qProd_cutoff_lt_one_witness`). For
  $q > 1$, at `(q, δ, a, y₀, x) = (2, 1, 2, 1/4, 3/4)`, $y(3/4) = 2/5$ whereas $\exp_2(3/2) = \top$
  yields $(1/4) \otimes_2 \top = 1/3$ (`erratum_ode_qProd_cutoff_one_lt_witness`). Formalized
  under `((a * x ^ δ : ℝ) : EReal) ∈ Set.range (qLog q)` in `ofReal_qdODESol_eq_qProd` (and
  automatically satisfied in the global regimes of `ofReal_qdODESol_eq_qProd_global`).
- **Nonuniqueness at $y(0) = 0$ for $q < 1$ vs. uniqueness for $q \ge 1$ (`main.tex:497`)**:
  Footnote 6 permits $y(0) \ge 0$ without restricting to positive solutions or $q \ge 1$. For
  $y(0) = 0$ and $q = 1/2$, $\delta = 1$, $a = 1$, both $u_1(x) = 0$ and $u_2(x) = x^2 / 4$ are
  nonnegative solutions on $[0, \infty)$ with $u_1(0) = u_2(0) = 0$
  (`erratum_ode_zero_nonuniqueness_witness`). For arbitrary $y_0 > 0$, uniqueness holds for all
  $q, a \in \mathbb{R}$ (`eq_qdODEBaseSol_of_hasDerivWithinAt`, `eq_qdODESol_of_hasDerivAt`).
  Conversely, for $q \ge 1$, the canonical zero-initial solution vanishes identically
  (`qdODEBaseSol_zero_init_of_one_le`, `qdODESol_zero_init_of_one_le`) and is unique among
  continuous nonnegative solutions from $y(0) = 0$ for every $\delta > 0$
  (`eq_qdODEBaseSol_zero_of_one_le`, `eq_qdODESol_zero_of_one_le`), showing that $q < 1$ is
  sharp for nonuniqueness at zero.
- **Derivative at $x = 0$ for $0 < \delta < 1$ (`main.tex:497`)**: For $\delta \ge 1$, the
  classical right derivative $y'(0^+)$ exists (`hasDerivWithinAt_qdODESol_zero_of_one_le`). For
  $0 < \delta < 1$, $x^\delta$ has infinite $x$-slope at $0$, so the ODE $\frac{dy}{dx^\delta} =
  a y^q$ at $x = 0$ is captured in the $t = x^\delta$ coordinate via
  `qdODESol_comp_rpow_inv` and `hasDerivWithinAt_qdODESol_comp_rpow_inv_zero` for all
  $\delta > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13324

open scoped ENNReal Topology
open Filter InformationTheory

/-! ### 1. Canonical ODE solution definitions and explicit formulas -/

section CanonicalSolutions

/-- Canonical base-variable solution $u(t) = \exp_q(\ln_q(y_0) + a t)$ (in $\mathbb{R}$) to
$du/dt = a u^q$ with $u(0) = y_0$. -/
@[nolint defsWithUnderscore]
def qdODEBaseSol (q a y₀ t : ℝ) : ℝ :=
  (qExp q (qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal))).toReal

/-- Definitional unfolding of `qdODEBaseSol`. -/
lemma qdODEBaseSol_def (q a y₀ t : ℝ) :
    qdODEBaseSol q a y₀ t =
      (qExp q (qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal))).toReal := by
  unfold qdODEBaseSol; rfl

/-- Canonical solution $y(x) = u(x^\delta)$ to the $(q, \delta)$-deformed nonlinear ODE
$\frac{dy}{dx^\delta} = a y^q$ with $y(0) = y_0$. -/
@[nolint defsWithUnderscore]
def qdODESol (q δ a y₀ x : ℝ) : ℝ :=
  qdODEBaseSol q a y₀ (x ^ δ)

/-- Definitional unfolding of `qdODESol`. -/
lemma qdODESol_def (q δ a y₀ x : ℝ) : qdODESol q δ a y₀ x = qdODEBaseSol q a y₀ (x ^ δ) := by
  unfold qdODESol; rfl

/-- At $\delta = 1$, `qdODESol q 1 a y₀ x` reduces to `qdODEBaseSol q a y₀ x`. -/
@[simp, grind =] lemma qdODESol_one_right (q a y₀ x : ℝ) :
    qdODESol q 1 a y₀ x = qdODEBaseSol q a y₀ x := by
  simp [qdODESol_def]

/-- Initial value `qdODEBaseSol q a y₀ 0 = y₀` for all $q, a \in \mathbb{R}$ and $y_0 \ge 0$. -/
@[simp] lemma qdODEBaseSol_zero (q a : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    qdODEBaseSol q a y₀ 0 = y₀ := by
  rw [qdODEBaseSol_def, mul_zero, EReal.coe_zero, add_zero, qExp_qLog, ENNReal.toReal_ofReal hy₀]

/-- Initial value `qdODESol q δ a y₀ 0 = y₀` for all $q, a \in \mathbb{R}$, $\delta > 0$, and
$y_0 \ge 0$. -/
@[simp] lemma qdODESol_zero (q : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    qdODESol q δ a y₀ 0 = y₀ := by
  rw [qdODESol_def, Real.zero_rpow hδ.ne', qdODEBaseSol_zero q a hy₀]

/-- Zero-initial evaluation for $q \ge 1$: `qdODEBaseSol q a 0 t = 0` for all
$a, t \in \mathbb{R}$. -/
theorem qdODEBaseSol_zero_init_of_one_le {q : ℝ} (hq : 1 ≤ q) (a t : ℝ) :
    qdODEBaseSol q a 0 t = 0 := by
  rw [qdODEBaseSol_def, ENNReal.ofReal_zero]
  rcases hq.eq_or_lt with rfl | hgt
  · rw [qLog_one, ENNReal.log_zero, EReal.bot_add, qExp_one, EReal.exp_bot,
      ENNReal.toReal_zero]
  · rw [qLog_zero_of_one_lt hgt, EReal.bot_add, qExp_of_ne_one hgt.ne',
      EReal.coe_mul_bot_of_neg (sub_neg.mpr hgt), ← EReal.coe_one, EReal.coe_add_top,
      EReal.toENNReal_top, ENNReal.top_rpow_of_neg (inv_neg''.mpr (sub_neg.mpr hgt)),
      ENNReal.toReal_zero]

/-- Zero-initial evaluation for $q \ge 1$: `qdODESol q δ a 0 x = 0` for all
$\delta, a, x \in \mathbb{R}$. -/
theorem qdODESol_zero_init_of_one_le {q : ℝ} (hq : 1 ≤ q) (δ a x : ℝ) :
    qdODESol q δ a 0 x = 0 := by
  rw [qdODESol_def, qdODEBaseSol_zero_init_of_one_le hq a (x ^ δ)]

private lemma qExp_qLog_add_eq_of_one (a : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    qExp 1 (qLog 1 (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal)) =
      ENNReal.ofReal (y₀ * Real.exp (a * t)) := by
  rw [qLog_one, ENNReal.log_ofReal_of_pos hy₀, ← EReal.coe_add, qExp_one, EReal.exp_coe,
    Real.exp_add, Real.exp_log hy₀]

private lemma qExp_qLog_add_eq_of_ne_one {q : ℝ} (hq : q ≠ 1) (a : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀)
    {t : ℝ} (ht : 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    qExp q (qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal)) =
      ENNReal.ofReal ((y₀ ^ (1 - q) + (1 - q) * a * t) ^ (1 - q)⁻¹) := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hlin : 1 + (1 - q) * ((y₀ ^ (1 - q) - 1) / (1 - q) + a * t) =
      y₀ ^ (1 - q) + (1 - q) * a * t := by
    rw [mul_add, mul_div_cancel₀ _ hne]; ring
  rw [qLog_ofReal_of_pos hq hy₀, ← EReal.coe_add,
    qExp_coe_of_pos hq (by rw [hlin]; exact ht), hlin]

/-- Explicit exponential formula at $q = 1$: for $y_0 > 0$,
`qdODEBaseSol 1 a y₀ t = y₀ * Real.exp (a * t)`. -/
theorem qdODEBaseSol_one (a : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    qdODEBaseSol 1 a y₀ t = y₀ * Real.exp (a * t) := by
  rw [qdODEBaseSol_def, qExp_qLog_add_eq_of_one a hy₀ t,
    ENNReal.toReal_ofReal (mul_pos hy₀ (Real.exp_pos _)).le]

/-- Explicit power-law formula for $q \ne 1$: when $y_0 > 0$ and $y_0^{1-q} + (1 - q) a t > 0$,
`qdODEBaseSol q a y₀ t = (y₀ ^ (1 - q) + (1 - q) * a * t) ^ (1 - q)⁻¹`. -/
theorem qdODEBaseSol_of_ne_one {q : ℝ} (hq : q ≠ 1) (a : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) {t : ℝ}
    (ht : 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    qdODEBaseSol q a y₀ t = (y₀ ^ (1 - q) + (1 - q) * a * t) ^ (1 - q)⁻¹ := by
  rw [qdODEBaseSol_def, qExp_qLog_add_eq_of_ne_one hq a hy₀ ht,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]

/-- Positivity of `qdODEBaseSol q a y₀ t` when $y_0 > 0$ and either $q = 1$ or
$y_0^{1-q} + (1 - q) a t > 0$. -/
theorem qdODEBaseSol_pos {q a y₀ t : ℝ} (hy₀ : 0 < y₀)
    (ht : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    0 < qdODEBaseSol q a y₀ t := by
  by_cases hq : q = 1
  · subst hq
    rw [qdODEBaseSol_one a hy₀ t]
    exact mul_pos hy₀ (Real.exp_pos _)
  · have ht' : 0 < y₀ ^ (1 - q) + (1 - q) * a * t := ht.resolve_left hq
    rw [qdODEBaseSol_of_ne_one hq a hy₀ ht']
    exact Real.rpow_pos_of_pos ht' _

/-- Positivity of `qdODESol q δ a y₀ x` when $y_0 > 0$ and either $q = 1$ or
$y_0^{1-q} + (1 - q) a x^\delta > 0$. -/
theorem qdODESol_pos {q δ a y₀ x : ℝ} (hy₀ : 0 < y₀)
    (hx : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ) :
    0 < qdODESol q δ a y₀ x :=
  qdODEBaseSol_pos hy₀ hx

/-- Extended-nonnegative lifting of `qdODEBaseSol`: on the positive domain,
`ENNReal.ofReal (qdODEBaseSol q a y₀ t)` equals
`qExp q (qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal))`. -/
theorem ofReal_qdODEBaseSol {q a y₀ t : ℝ} (hy₀ : 0 < y₀)
    (ht : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    ENNReal.ofReal (qdODEBaseSol q a y₀ t) =
      qExp q (qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal)) := by
  by_cases hq : q = 1
  · subst hq
    rw [qdODEBaseSol_one a hy₀ t, qExp_qLog_add_eq_of_one a hy₀ t]
  · have ht' : 0 < y₀ ^ (1 - q) + (1 - q) * a * t := ht.resolve_left hq
    rw [qdODEBaseSol_of_ne_one hq a hy₀ ht', qExp_qLog_add_eq_of_ne_one hq a hy₀ ht']

/-- Extended-nonnegative lifting of `qdODESol`: on the positive domain,
`ENNReal.ofReal (qdODESol q δ a y₀ x)` equals
`qExp q (qLog q (ENNReal.ofReal y₀) + ((a * x ^ δ : ℝ) : EReal))`. -/
theorem ofReal_qdODESol {q δ a y₀ x : ℝ} (hy₀ : 0 < y₀)
    (hx : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ) :
    ENNReal.ofReal (qdODESol q δ a y₀ x) =
      qExp q (qLog q (ENNReal.ofReal y₀) + ((a * x ^ δ : ℝ) : EReal)) :=
  ofReal_qdODEBaseSol hy₀ hx

end CanonicalSolutions

/-! ### 2. Differentiability and continuity -/

section ExistenceAndContinuity

/-- Existence of the derivative of the base solution: for $y_0 > 0$ and
$q = 1 \lor y_0^{1-q} + (1 - q) a t > 0$,
`HasDerivAt (qdODEBaseSol q a y₀) (a * (qdODEBaseSol q a y₀ t) ^ q) t`. -/
theorem hasDerivAt_qdODEBaseSol {q a y₀ t : ℝ} (hy₀ : 0 < y₀)
    (ht : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    HasDerivAt (qdODEBaseSol q a y₀) (a * (qdODEBaseSol q a y₀ t) ^ q) t := by
  by_cases hq : q = 1
  · subst hq
    have hfun : qdODEBaseSol 1 a y₀ = fun s ↦ y₀ * Real.exp (a * s) :=
      funext (qdODEBaseSol_one a hy₀)
    rw [hfun]
    have hmul : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hexp : HasDerivAt (fun s : ℝ ↦ y₀ * Real.exp (a * s))
        (y₀ * (Real.exp (a * t) * a)) t :=
      hmul.exp.const_mul y₀
    have hval : y₀ * (Real.exp (a * t) * a) = a * (y₀ * Real.exp (a * t)) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; ring
    exact hval ▸ hexp
  · have ht' : 0 < y₀ ^ (1 - q) + (1 - q) * a * t := ht.resolve_left hq
    let f : ℝ → ℝ := fun s ↦ y₀ ^ (1 - q) + (1 - q) * a * s
    have hf_cont : Continuous f := by fun_prop
    have hev : qdODEBaseSol q a y₀ =ᶠ[𝓝 t] fun s ↦ (f s) ^ (1 - q)⁻¹ := by
      filter_upwards [hf_cont.continuousAt.eventually (lt_mem_nhds ht')] with s hs
      exact qdODEBaseSol_of_ne_one hq a hy₀ hs
    have hf_deriv : HasDerivAt f ((1 - q) * a) t := by
      have hmul := (hasDerivAt_id t).const_mul ((1 - q) * a)
      simpa only [id_eq, mul_one] using hmul.const_add (y₀ ^ (1 - q))
    have hrpow : HasDerivAt (fun s ↦ (f s) ^ (1 - q)⁻¹)
        (((1 - q) * a) * (1 - q)⁻¹ * (f t) ^ ((1 - q)⁻¹ - 1)) t :=
      hf_deriv.rpow_const (Or.inl ht'.ne')
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hexp_eq : (1 - q)⁻¹ - 1 = (1 - q)⁻¹ * q := by field_simp [hne]; ring
    have hderiv_eq : ((1 - q) * a) * (1 - q)⁻¹ * (f t) ^ ((1 - q)⁻¹ - 1) =
        a * (qdODEBaseSol q a y₀ t) ^ q := by
      rw [qdODEBaseSol_of_ne_one hq a hy₀ ht', ← Real.rpow_mul ht'.le, ← hexp_eq]
      calc ((1 - q) * a) * (1 - q)⁻¹ * (f t) ^ ((1 - q)⁻¹ - 1)
          = ((1 - q) * (1 - q)⁻¹) * a * (f t) ^ ((1 - q)⁻¹ - 1) := by ring
        _ = a * (f t) ^ ((1 - q)⁻¹ - 1) := by rw [mul_inv_cancel₀ hne, one_mul]
    exact (hrpow.congr_of_eventuallyEq hev).congr_deriv hderiv_eq

/-- Chain-rule derivative of `qdODESol q δ a y₀` for $x > 0$: when $y_0 > 0$ and
$q = 1 \lor y_0^{1-q} + (1 - q) a x^\delta > 0$,
`HasDerivAt (qdODESol q δ a y₀) (a * δ * x ^ (δ - 1) * (qdODESol q δ a y₀ x) ^ q) x`. -/
theorem hasDerivAt_qdODESol_of_pos {q δ a y₀ x : ℝ} (hy₀ : 0 < y₀) (hx : 0 < x)
    (hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ) :
    HasDerivAt (qdODESol q δ a y₀) (a * δ * x ^ (δ - 1) * (qdODESol q δ a y₀ x) ^ q) x := by
  have hbase : HasDerivAt (qdODEBaseSol q a y₀) (a * (qdODESol q δ a y₀ x) ^ q) (x ^ δ) :=
    hasDerivAt_qdODEBaseSol hy₀ hdom
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ δ) (δ * x ^ (δ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hcomp : HasDerivAt (qdODESol q δ a y₀)
      ((a * (qdODESol q δ a y₀ x) ^ q) * (δ * x ^ (δ - 1))) x :=
    hbase.comp x hpow
  exact hcomp.congr_deriv (by ring)

/-- Derivative of `qdODESol q 1 a y₀` at every $x \in \mathbb{R}$ where
$q = 1 \lor y_0^{1-q} + (1 - q) a x > 0$. -/
theorem hasDerivAt_qdODESol_one_right {q a y₀ x : ℝ} (hy₀ : 0 < y₀)
    (hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x) :
    HasDerivAt (qdODESol q 1 a y₀) (a * (qdODESol q 1 a y₀ x) ^ q) x := by
  have hfun : qdODESol q 1 a y₀ = qdODEBaseSol q a y₀ := funext (qdODESol_one_right q a y₀)
  rw [hfun]
  exact hasDerivAt_qdODEBaseSol hy₀ hdom

/-- Right derivative of `qdODESol q δ a y₀` at $x = 0$ for $\delta \ge 1$ and $y_0 > 0$: equals
$a y_0^q$ when $\delta = 1$ and $0$ when $\delta > 1$. -/
theorem hasDerivWithinAt_qdODESol_zero_of_one_le {q δ a y₀ : ℝ} (hδ : 1 ≤ δ) (hy₀ : 0 < y₀) :
    HasDerivWithinAt (qdODESol q δ a y₀) (if δ = 1 then a * y₀ ^ q else 0) (Set.Ici 0) 0 := by
  rcases hδ.eq_or_lt with rfl | hgt
  · simp only [↓reduceIte]
    have hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * 0 := by
      by_cases hq : q = 1
      · exact Or.inl hq
      · refine Or.inr ?_
        rw [mul_zero, add_zero]
        exact Real.rpow_pos_of_pos hy₀ _
    have hd := hasDerivAt_qdODESol_one_right (q := q) (a := a) hy₀ hdom
    rw [qdODESol_zero q one_pos a hy₀.le] at hd
    exact hd.hasDerivWithinAt
  · simp only [hgt.ne', ↓reduceIte]
    have hδ0 : 0 < δ := zero_lt_one.trans hgt
    have hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * (0 : ℝ) ^ δ := by
      by_cases hq : q = 1
      · exact Or.inl hq
      · refine Or.inr ?_
        rw [Real.zero_rpow hδ0.ne', mul_zero, add_zero]
        exact Real.rpow_pos_of_pos hy₀ _
    have hbase : HasDerivAt (qdODEBaseSol q a y₀)
        (a * (qdODEBaseSol q a y₀ ((0 : ℝ) ^ δ)) ^ q) ((0 : ℝ) ^ δ) :=
      hasDerivAt_qdODEBaseSol hy₀ hdom
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ δ) (δ * (0 : ℝ) ^ (δ - 1)) 0 :=
      Real.hasDerivAt_rpow_const (Or.inr hδ)
    have hzero : δ * (0 : ℝ) ^ (δ - 1) = 0 := by
      rw [Real.zero_rpow (sub_pos.mpr hgt).ne', mul_zero]
    rw [hzero] at hpow
    have hcomp := hbase.comp 0 hpow
    rw [mul_zero] at hcomp
    exact hcomp.hasDerivWithinAt

/-- Change-of-coordinate evaluation in the $t = x^\delta$ variable: for $\delta > 0$ and
$t \ge 0$, `qdODESol q δ a y₀ (t ^ δ⁻¹) = qdODEBaseSol q a y₀ t`. -/
theorem qdODESol_comp_rpow_inv {q δ a y₀ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    qdODESol q δ a y₀ (t ^ δ⁻¹) = qdODEBaseSol q a y₀ t := by
  rw [qdODESol_def, ← Real.rpow_mul ht, inv_mul_cancel₀ hδ.ne', Real.rpow_one]

/-- Right derivative of `t ↦ qdODESol q δ a y₀ (t ^ δ⁻¹)` (i.e., $dy/d(x^\delta)$) at $t = 0$
for all $\delta > 0$ (including $0 < \delta < 1$) and $y_0 > 0$: equals $a y_0^q$. -/
theorem hasDerivWithinAt_qdODESol_comp_rpow_inv_zero {q δ a y₀ : ℝ}
    (hδ : 0 < δ) (hy₀ : 0 < y₀) :
    HasDerivWithinAt (fun t : ℝ ↦ qdODESol q δ a y₀ (t ^ δ⁻¹)) (a * y₀ ^ q) (Set.Ici 0) 0 := by
  have hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * 0 := by
    by_cases hq : q = 1
    · exact Or.inl hq
    · refine Or.inr ?_
      rw [mul_zero, add_zero]
      exact Real.rpow_pos_of_pos hy₀ _
  have hbase := hasDerivAt_qdODEBaseSol (q := q) (a := a) hy₀ hdom
  rw [qdODEBaseSol_zero q a hy₀.le] at hbase
  refine hbase.hasDerivWithinAt.congr ?_ (qdODESol_comp_rpow_inv hδ le_rfl)
  intro t ht
  exact qdODESol_comp_rpow_inv hδ (Set.mem_Ici.mp ht)

/-- Continuity of `qdODESol q δ a y₀` on $[0, X]$ for $\delta > 0$, $y_0 > 0$, whenever
$q = 1 \lor y_0^{1-q} + (1 - q) a x^\delta > 0$ on $[0, X]$. -/
theorem continuousOn_qdODESol {q δ a y₀ X : ℝ} (hδ : 0 < δ) (hy₀ : 0 < y₀)
    (hdom : ∀ x ∈ Set.Icc 0 X, q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ) :
    ContinuousOn (qdODESol q δ a y₀) (Set.Icc 0 X) := by
  intro x hx
  have hbase : ContinuousAt (qdODEBaseSol q a y₀) (x ^ δ) :=
    (hasDerivAt_qdODEBaseSol hy₀ (hdom x hx)).continuousAt
  have hpow : ContinuousAt (fun s : ℝ ↦ s ^ δ) x :=
    continuousAt_id.rpow_const (Or.inr hδ.le)
  exact (ContinuousAt.comp (f := fun s : ℝ ↦ s ^ δ) hbase hpow).continuousWithinAt

end ExistenceAndContinuity

/-! ### 3. Uniqueness of positive solutions -/

section Uniqueness

/-- Uniqueness of positive solutions to the base ODE $u' = a u^q$, $u(0) = y_0$ on $[0, T]$:
every positive continuous solution on $[0, T]$ differentiable on $(0, T)$ satisfies the domain
positivity bound and agrees with `qdODEBaseSol q a y₀` on $[0, T]$. -/
theorem eq_qdODEBaseSol_of_hasDerivWithinAt {q a y₀ T : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hu0 : u 0 = y₀)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < u t)
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (a * (u t) ^ q) t) :
    ∀ t ∈ Set.Icc 0 T, (q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * t) ∧
      u t = qdODEBaseSol q a y₀ t := by
  have hy₀ : 0 < y₀ := hu0 ▸ hpos 0 ⟨le_rfl, hT⟩
  by_cases hq : q = 1
  · subst hq
    intro t ht
    refine ⟨Or.inl rfl, ?_⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hu0, qdODEBaseSol_zero 1 a hy₀.le]
    · let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-a * s)
      have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
        (hcont.mono (Set.Icc_subset_Icc_right ht.2)).mul (by fun_prop)
      have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
        intro s hs
        have hs' : s ∈ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2 hs
        have hu_d : HasDerivAt u (a * u s) s := by simpa [Real.rpow_one] using hderiv s hs'
        have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r))
            (Real.exp (-a * s) * (-a)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-a)).exp
        have hmul := hu_d.mul hexp_d
        exact hmul.congr_deriv (by ring)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
      have hg_eq : g t = g 0 := by
        have hnum : g t - g 0 = 0 := by
          have hmul := congrArg (· * (t - 0)) hc.symm
          rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_pos.ne'), zero_mul] at hmul
        linarith
      have hgt : u t * Real.exp (-a * t) = y₀ := by
        simpa [g, hu0] using hg_eq
      rw [qdODEBaseSol_one a hy₀ t]
      calc u t = u t * (Real.exp (-a * t) * Real.exp (a * t)) := by
            rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero, mul_one]
        _ = u t * Real.exp (-a * t) * Real.exp (a * t) := by ring
        _ = y₀ * Real.exp (a * t) := by rw [hgt]
  · have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    intro t ht
    have hpow_eq : (u t) ^ (1 - q) = y₀ ^ (1 - q) + (1 - q) * a * t := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [hu0]
      · let h : ℝ → ℝ := fun s ↦ (u s) ^ (1 - q) - (1 - q) * a * s
        have hh_cont : ContinuousOn h (Set.Icc 0 t) := by
          have huc : ContinuousOn u (Set.Icc 0 t) := hcont.mono (Set.Icc_subset_Icc_right ht.2)
          have hrpow : ContinuousOn (fun s ↦ (u s) ^ (1 - q)) (Set.Icc 0 t) :=
            huc.rpow_const fun s hs ↦ Or.inl (hpos s (Set.Icc_subset_Icc_right ht.2 hs)).ne'
          exact hrpow.sub (by fun_prop)
        have hh_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt h 0 s := by
          intro s hs
          have hs' : s ∈ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2 hs
          have hus_pos : 0 < u s := hpos s (Set.Ioo_subset_Icc_self hs')
          have hu_pow : HasDerivAt (fun r ↦ (u r) ^ (1 - q))
              ((a * (u s) ^ q) * (1 - q) * (u s) ^ ((1 - q) - 1)) s :=
            (hderiv s hs').rpow_const (Or.inl hus_pos.ne')
          have hpow1 : (u s) ^ ((1 - q) - 1) * (u s) ^ q = 1 := by
            rw [← Real.rpow_add hus_pos, show (1 - q) - 1 + q = 0 by ring, Real.rpow_zero]
          have hu_pow' : HasDerivAt (fun r ↦ (u r) ^ (1 - q)) ((1 - q) * a) s := by
            refine hu_pow.congr_deriv ?_
            calc (a * (u s) ^ q) * (1 - q) * (u s) ^ ((1 - q) - 1)
                = (1 - q) * a * ((u s) ^ ((1 - q) - 1) * (u s) ^ q) := by ring
              _ = (1 - q) * a := by rw [hpow1, mul_one]
          have hlin : HasDerivAt (fun r : ℝ ↦ (1 - q) * a * r) ((1 - q) * a) s := by
            simpa using (hasDerivAt_id s).const_mul ((1 - q) * a)
          exact (hu_pow'.sub hlin).congr_deriv (sub_self _)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) ht_pos hh_cont hh_deriv
        have hh_eq : h t = h 0 := by
          have hnum : h t - h 0 = 0 := by
            have hmul := congrArg (· * (t - 0)) hc.symm
            rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_pos.ne'), zero_mul] at hmul
          linarith
        dsimp only [h] at hh_eq
        rw [hu0, mul_zero, sub_zero] at hh_eq
        linarith
    have hdom : 0 < y₀ ^ (1 - q) + (1 - q) * a * t := by
      rw [← hpow_eq]
      exact Real.rpow_pos_of_pos (hpos t ht) _
    refine ⟨Or.inr hdom, ?_⟩
    rw [qdODEBaseSol_of_ne_one hq a hy₀ hdom, ← hpow_eq, ← Real.rpow_mul (hpos t ht).le,
      mul_inv_cancel₀ hne, Real.rpow_one]

/-- Uniqueness of positive solutions to $\frac{dy}{dx^\delta} = a y^q$, $y(0) = y_0$ on $[0, X]$
for $\delta > 0$: every positive continuous solution on $[0, X]$ satisfying the chain-rule ODE on
$(0, X)$ satisfies the domain positivity bound and agrees with `qdODESol q δ a y₀` on $[0, X]$.
-/
theorem eq_qdODESol_of_hasDerivAt {q δ a y₀ X : ℝ} {y : ℝ → ℝ}
    (hδ : 0 < δ) (hX : 0 ≤ X) (hy0 : y 0 = y₀)
    (hpos : ∀ x ∈ Set.Icc 0 X, 0 < y x)
    (hcont : ContinuousOn y (Set.Icc 0 X))
    (hderiv : ∀ x ∈ Set.Ioo 0 X, HasDerivAt y (a * δ * x ^ (δ - 1) * (y x) ^ q) x) :
    ∀ x ∈ Set.Icc 0 X, (q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ) ∧
      y x = qdODESol q δ a y₀ x := by
  let T : ℝ := X ^ δ
  have hT : 0 ≤ T := Real.rpow_nonneg hX δ
  let u : ℝ → ℝ := fun t ↦ y (t ^ δ⁻¹)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t ^ δ⁻¹) (Set.Icc 0 T) (Set.Icc 0 X) := by
    intro t ht
    refine ⟨Real.rpow_nonneg ht.1 _, ?_⟩
    calc t ^ δ⁻¹ ≤ (X ^ δ) ^ δ⁻¹ := Real.rpow_le_rpow ht.1 ht.2 (inv_pos.mpr hδ).le
      _ = X ^ (δ * δ⁻¹) := (Real.rpow_mul hX δ δ⁻¹).symm
      _ = X := by rw [mul_inv_cancel₀ hδ.ne', Real.rpow_one]
  have hu0 : u 0 = y₀ := by
    simp [u, Real.zero_rpow (inv_pos.mpr hδ).ne', hy0]
  have hu_pos : ∀ t ∈ Set.Icc 0 T, 0 < u t := fun t ht ↦ hpos _ (hmaps ht)
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
    have hpow_cont : Continuous (fun t : ℝ ↦ t ^ δ⁻¹) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hδ).le
    exact hcont.comp hpow_cont.continuousOn hmaps
  have hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (a * (u t) ^ q) t := by
    intro t ht
    have hx_pos : 0 < t ^ δ⁻¹ := Real.rpow_pos_of_pos ht.1 _
    have hx_lt : t ^ δ⁻¹ < X := by
      calc t ^ δ⁻¹ < (X ^ δ) ^ δ⁻¹ := Real.rpow_lt_rpow ht.1.le ht.2 (inv_pos.mpr hδ)
        _ = X ^ (δ * δ⁻¹) := (Real.rpow_mul hX δ δ⁻¹).symm
        _ = X := by rw [mul_inv_cancel₀ hδ.ne', Real.rpow_one]
    have hy_d := hderiv (t ^ δ⁻¹) ⟨hx_pos, hx_lt⟩
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ δ⁻¹) (δ⁻¹ * t ^ (δ⁻¹ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have hcomp := hy_d.comp t hpow_d
    refine hcomp.congr_deriv ?_
    have hpow_cancel : (t ^ δ⁻¹) ^ (δ - 1) * t ^ (δ⁻¹ - 1) = 1 := by
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1,
        show δ⁻¹ * (δ - 1) + (δ⁻¹ - 1) = δ⁻¹ * δ - 1 by ring,
        inv_mul_cancel₀ hδ.ne', sub_self, Real.rpow_zero]
    calc a * δ * (t ^ δ⁻¹) ^ (δ - 1) * (y (t ^ δ⁻¹)) ^ q * (δ⁻¹ * t ^ (δ⁻¹ - 1))
        = a * (δ * δ⁻¹) * ((t ^ δ⁻¹) ^ (δ - 1) * t ^ (δ⁻¹ - 1)) * (u t) ^ q := by ring
      _ = a * (u t) ^ q := by rw [mul_inv_cancel₀ hδ.ne', hpow_cancel, mul_one, mul_one]
  have huniq := eq_qdODEBaseSol_of_hasDerivWithinAt hT hu0 hu_pos hu_cont hu_deriv
  intro x hx
  have ht_mem : x ^ δ ∈ Set.Icc 0 T := ⟨Real.rpow_nonneg hx.1 δ, Real.rpow_le_rpow hx.1 hx.2 hδ.le⟩
  have hxy : u (x ^ δ) = y x := by
    dsimp only [u]
    rw [← Real.rpow_mul hx.1, mul_inv_cancel₀ hδ.ne', Real.rpow_one]
  simpa [hxy, qdODESol_def] using huniq (x ^ δ) ht_mem

/-- Uniqueness at $y(0) = 0$ for $q \ge 1$ in the base variable: every continuous nonnegative
solution on $[0, T]$ with $u(0) = 0$ satisfying $u'(t) = a u(t)^q$ on $(0, T)$ vanishes
identically, matching `qdODEBaseSol q a 0`. This contrasts with
`erratum_ode_zero_nonuniqueness_witness` for $0 < q < 1$. -/
theorem eq_qdODEBaseSol_zero_of_one_le {q a T : ℝ} {u : ℝ → ℝ}
    (hq : 1 ≤ q) (hT : 0 ≤ T) (hu0 : u 0 = 0)
    (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t)
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (a * (u t) ^ q) t) :
    ∀ t ∈ Set.Icc 0 T, u t = qdODEBaseSol q a 0 t := by
  intro t ht
  rw [qdODEBaseSol_zero_init_of_one_le hq a t]
  rcases hq.eq_or_lt with rfl | hgt
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact hu0
    · let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-a * s)
      have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
        (hcont.mono (Set.Icc_subset_Icc_right ht.2)).mul (by fun_prop)
      have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
        intro s hs
        have hs' : s ∈ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2 hs
        have hu_d : HasDerivAt u (a * u s) s := by simpa [Real.rpow_one] using hderiv s hs'
        have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r))
            (Real.exp (-a * s) * (-a)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-a)).exp
        exact (hu_d.mul hexp_d).congr_deriv (by ring)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
      have hg_eq : g t = g 0 := by
        have hnum : g t - g 0 = 0 := by
          have hmul := congrArg (· * (t - 0)) hc.symm
          rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_pos.ne'), zero_mul] at hmul
        linarith
      have hgt : u t * Real.exp (-a * t) = 0 := by
        simpa [g, hu0] using hg_eq
      exact (mul_eq_zero.mp hgt).resolve_right (Real.exp_pos _).ne'
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    let M' : ℝ := max M 0
    have hM' : ∀ s ∈ Set.Icc 0 T, u s ≤ M' := fun s hs ↦
      (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)
    let C : ℝ := |a| * M' ^ (q - 1)
    let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-C * s)
    let g' : ℝ → ℝ := fun s ↦ (a * (u s) ^ q - C * u s) * Real.exp (-C * s)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := hcont.mul (by fun_prop)
    have hg_deriv : ∀ s ∈ interior (Set.Icc 0 T),
        HasDerivWithinAt g (g' s) (interior (Set.Icc 0 T)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hu_d := hderiv s hs
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-C * r))
          (Real.exp (-C * s) * (-C)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-C)).exp
      exact ((hu_d.mul hexp_d).congr_deriv (by dsimp only [g']; ring)).hasDerivWithinAt
    have hg_nonpos : ∀ s ∈ interior (Set.Icc 0 T), g' s ≤ 0 := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
      have hus_nonneg : 0 ≤ u s := hnonneg s hs_cc
      have hfactor : a * (u s) ^ q - C * u s ≤ 0 := by
        rcases hus_nonneg.eq_or_lt with hu_zero | hu_pos
        · simp [← hu_zero, Real.zero_rpow (zero_lt_one.trans hgt).ne']
        · have hpow_split : (u s) ^ q = u s * (u s) ^ (q - 1) := by
            calc (u s) ^ q = (u s) ^ (1 + (q - 1)) := by congr 1; ring
              _ = (u s) ^ (1 : ℝ) * (u s) ^ (q - 1) := Real.rpow_add hu_pos 1 (q - 1)
              _ = u s * (u s) ^ (q - 1) := by rw [Real.rpow_one]
          have hpow_le : (u s) ^ (q - 1) ≤ M' ^ (q - 1) :=
            Real.rpow_le_rpow hus_nonneg (hM' s hs_cc) (sub_pos.mpr hgt).le
          have ha_bound : a * (u s) ^ (q - 1) ≤ C := by
            calc a * (u s) ^ (q - 1)
                ≤ |a| * (u s) ^ (q - 1) :=
                  mul_le_mul_of_nonneg_right (le_abs_self a) (Real.rpow_nonneg hus_nonneg _)
              _ ≤ |a| * M' ^ (q - 1) := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg a)
          rw [hpow_split]
          nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hfactor (Real.exp_pos _).le
    have hg_anti : AntitoneOn g (Set.Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv hg_nonpos
    have hgt_le : g t ≤ g 0 := hg_anti ⟨le_rfl, hT⟩ ht ht.1
    have hg0 : g 0 = 0 := by simp [g, hu0]
    rw [hg0] at hgt_le
    have hut_le : u t ≤ 0 := nonpos_of_mul_nonpos_left hgt_le (Real.exp_pos _)
    exact le_antisymm hut_le (hnonneg t ht)

/-- Uniqueness at $y(0) = 0$ for $q \ge 1$ and all $\delta > 0$ (including $0 < \delta < 1$):
every continuous nonnegative solution on $[0, X]$ with $y(0) = 0$ satisfying the chain-rule ODE
on $(0, X)$ vanishes identically, matching `qdODESol q δ a 0`. -/
theorem eq_qdODESol_zero_of_one_le {q δ a X : ℝ} {y : ℝ → ℝ}
    (hq : 1 ≤ q) (hδ : 0 < δ) (hX : 0 ≤ X) (hy0 : y 0 = 0)
    (hnonneg : ∀ x ∈ Set.Icc 0 X, 0 ≤ y x)
    (hcont : ContinuousOn y (Set.Icc 0 X))
    (hderiv : ∀ x ∈ Set.Ioo 0 X, HasDerivAt y (a * δ * x ^ (δ - 1) * (y x) ^ q) x) :
    ∀ x ∈ Set.Icc 0 X, y x = qdODESol q δ a 0 x := by
  let T : ℝ := X ^ δ
  have hT : 0 ≤ T := Real.rpow_nonneg hX δ
  let u : ℝ → ℝ := fun t ↦ y (t ^ δ⁻¹)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t ^ δ⁻¹) (Set.Icc 0 T) (Set.Icc 0 X) := by
    intro t ht
    refine ⟨Real.rpow_nonneg ht.1 _, ?_⟩
    calc t ^ δ⁻¹ ≤ (X ^ δ) ^ δ⁻¹ := Real.rpow_le_rpow ht.1 ht.2 (inv_pos.mpr hδ).le
      _ = X ^ (δ * δ⁻¹) := (Real.rpow_mul hX δ δ⁻¹).symm
      _ = X := by rw [mul_inv_cancel₀ hδ.ne', Real.rpow_one]
  have hu0 : u 0 = 0 := by
    simp [u, Real.zero_rpow (inv_pos.mpr hδ).ne', hy0]
  have hu_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ u t := fun t ht ↦ hnonneg _ (hmaps ht)
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
    have hpow_cont : Continuous (fun t : ℝ ↦ t ^ δ⁻¹) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hδ).le
    exact hcont.comp hpow_cont.continuousOn hmaps
  have hu_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (a * (u t) ^ q) t := by
    intro t ht
    have hx_pos : 0 < t ^ δ⁻¹ := Real.rpow_pos_of_pos ht.1 _
    have hx_lt : t ^ δ⁻¹ < X := by
      calc t ^ δ⁻¹ < (X ^ δ) ^ δ⁻¹ := Real.rpow_lt_rpow ht.1.le ht.2 (inv_pos.mpr hδ)
        _ = X ^ (δ * δ⁻¹) := (Real.rpow_mul hX δ δ⁻¹).symm
        _ = X := by rw [mul_inv_cancel₀ hδ.ne', Real.rpow_one]
    have hy_d := hderiv (t ^ δ⁻¹) ⟨hx_pos, hx_lt⟩
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ δ⁻¹) (δ⁻¹ * t ^ (δ⁻¹ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    have hcomp := hy_d.comp t hpow_d
    refine hcomp.congr_deriv ?_
    have hpow_cancel : (t ^ δ⁻¹) ^ (δ - 1) * t ^ (δ⁻¹ - 1) = 1 := by
      rw [← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1,
        show δ⁻¹ * (δ - 1) + (δ⁻¹ - 1) = δ⁻¹ * δ - 1 by ring,
        inv_mul_cancel₀ hδ.ne', sub_self, Real.rpow_zero]
    calc a * δ * (t ^ δ⁻¹) ^ (δ - 1) * (y (t ^ δ⁻¹)) ^ q * (δ⁻¹ * t ^ (δ⁻¹ - 1))
        = a * (δ * δ⁻¹) * ((t ^ δ⁻¹) ^ (δ - 1) * t ^ (δ⁻¹ - 1)) * (u t) ^ q := by ring
      _ = a * (u t) ^ q := by rw [mul_inv_cancel₀ hδ.ne', hpow_cancel, mul_one, mul_one]
  have huniq := eq_qdODEBaseSol_zero_of_one_le hq hT hu0 hu_nonneg hu_cont hu_deriv
  intro x hx
  have ht_mem : x ^ δ ∈ Set.Icc 0 T :=
    ⟨Real.rpow_nonneg hx.1 δ, Real.rpow_le_rpow hx.1 hx.2 hδ.le⟩
  have hxy : u (x ^ δ) = y x := by
    dsimp only [u]
    rw [← Real.rpow_mul hx.1, mul_inv_cancel₀ hδ.ne', Real.rpow_one]
  simpa [hxy, qdODESol_def] using huniq (x ^ δ) ht_mem

end Uniqueness

/-! ### 4. Factored $(q, \delta)$-product representation and Tsallis–Bemski–Mendes 1999 -/

section FactoredProductAndGlobal

private lemma mem_range_qLog_add_of_dom {q a y₀ t : ℝ} (hy₀ : 0 < y₀)
    (ht : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * t) :
    qLog q (ENNReal.ofReal y₀) + ((a * t : ℝ) : EReal) ∈ Set.range (qLog q) := by
  by_cases hq : q = 1
  · subst hq
    rw [range_qLog_eq_univ]
    trivial
  · have ht' : 0 < y₀ ^ (1 - q) + (1 - q) * a * t := ht.resolve_left hq
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hlin : 1 + (1 - q) * ((y₀ ^ (1 - q) - 1) / (1 - q) + a * t) =
        y₀ ^ (1 - q) + (1 - q) * a * t := by
      rw [mul_add, mul_div_cancel₀ _ hne]; ring
    rw [mem_range_qLog_iff, qLog_ofReal_of_pos hq hy₀, ← EReal.coe_add, ← EReal.coe_mul,
      ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonneg, hlin]
    exact ht'.le

private lemma qdExp_inv_signedPow_mul_coe {q δ a x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    qdExp q δ⁻¹ ((a : EReal).signedPow δ⁻¹ * (x : EReal)) =
      qExp q ((a * x ^ δ : ℝ) : EReal) := by
  rw [qdExp_def, inv_inv, EReal.signedPow_mul, EReal.signedPow_inv_signedPow _ hδ,
    EReal.signedPow_coe_of_nonneg hx hδ.ne', ← EReal.coe_mul]

/-- Factored $q$-product and $(q, 1)$-product representations (`main.tex:499`): whenever $y_0 > 0$,
$q = 1 \lor y_0^{1-q} + (1 - q) a x^\delta > 0$, and $a x^\delta \in \mathrm{range}(\ln_q)$,
`ENNReal.ofReal (qdODESol q δ a y₀ x)` equals both $y_0 \otimes_q \exp_q(a x^\delta)$ and (for
$\delta > 0$, $x \ge 0$) $y_0 \otimes_{q,1} \exp_{q,\delta^{-1}}(|a|_\pm^{\delta^{-1}} x)$. -/
theorem ofReal_qdODESol_eq_qProd {q δ a y₀ x : ℝ} (hy₀ : 0 < y₀)
    (hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ)
    (hmem : ((a * x ^ δ : ℝ) : EReal) ∈ Set.range (qLog q)) :
    ENNReal.ofReal (qdODESol q δ a y₀ x) =
        qProd q (ENNReal.ofReal y₀) (qExp q ((a * x ^ δ : ℝ) : EReal)) ∧
      (0 < δ → 0 ≤ x →
        ENNReal.ofReal (qdODESol q δ a y₀ x) =
          qdProd q 1 (ENNReal.ofReal y₀)
            (qdExp q δ⁻¹ ((a : EReal).signedPow δ⁻¹ * (x : EReal)))) := by
  have h1 : ENNReal.ofReal (qdODESol q δ a y₀ x) =
      qProd q (ENNReal.ofReal y₀) (qExp q ((a * x ^ δ : ℝ) : EReal)) := by
    have ha_mem : qLog q (ENNReal.ofReal y₀) ∈ Set.range (qLog q) := ⟨ENNReal.ofReal y₀, rfl⟩
    have hsum_mem : qLog q (ENNReal.ofReal y₀) + ((a * x ^ δ : ℝ) : EReal) ∈ Set.range (qLog q) :=
      mem_range_qLog_add_of_dom hy₀ hdom
    rw [ofReal_qdODESol hy₀ hdom, ← qProd_exp_add ha_mem hmem hsum_mem, qExp_qLog]
  refine ⟨h1, fun hδ hx ↦ ?_⟩
  rw [h1, qdProd_one_right_exp, qdExp_inv_signedPow_mul_coe hδ hx]

/-- Global factored representation across the three cutoff-free regimes ($q = 1$, $q < 1$ with
$a \ge 0$, and $q \ge 1$ with $a \le 0$): for all $y_0 > 0$, $\delta > 0$, and $x \ge 0$, both
factored product formulas hold unconditionally. -/
theorem ofReal_qdODESol_eq_qProd_global {q δ a y₀ x : ℝ} (hy₀ : 0 < y₀) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hreg : q = 1 ∨ (q < 1 ∧ 0 ≤ a) ∨ (1 ≤ q ∧ a ≤ 0)) :
    ENNReal.ofReal (qdODESol q δ a y₀ x) =
        qProd q (ENNReal.ofReal y₀) (qExp q ((a * x ^ δ : ℝ) : EReal)) ∧
      ENNReal.ofReal (qdODESol q δ a y₀ x) =
        qdProd q 1 (ENNReal.ofReal y₀) (qdExp q δ⁻¹ ((a : EReal).signedPow δ⁻¹ * (x : EReal))) := by
  have hxδ : 0 ≤ x ^ δ := Real.rpow_nonneg hx δ
  have hdom : q = 1 ∨ 0 < y₀ ^ (1 - q) + (1 - q) * a * x ^ δ := by
    rcases hreg with rfl | ⟨hq, ha⟩ | ⟨hq, ha⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hterm : 0 ≤ (1 - q) * a * x ^ δ :=
        mul_nonneg (mul_nonneg (sub_pos.mpr hq).le ha) hxδ
      linarith [Real.rpow_pos_of_pos hy₀ (1 - q)]
    · rcases hq.eq_or_lt with rfl | hqgt
      · exact Or.inl rfl
      · refine Or.inr ?_
        have hterm : 0 ≤ (1 - q) * a * x ^ δ :=
          mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hqgt).le ha) hxδ
        linarith [Real.rpow_pos_of_pos hy₀ (1 - q)]
  have hmem : ((a * x ^ δ : ℝ) : EReal) ∈ Set.range (qLog q) := by
    rcases hreg with rfl | ⟨hq, ha⟩ | ⟨hq, ha⟩
    · rw [range_qLog_eq_univ]; trivial
    · rw [mem_range_qLog_iff, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonneg]
      have hnonneg : 0 ≤ (1 - q) * (a * x ^ δ) :=
        mul_nonneg (sub_pos.mpr hq).le (mul_nonneg ha hxδ)
      linarith
    · rcases hq.eq_or_lt with rfl | hqgt
      · rw [range_qLog_eq_univ]; trivial
      · rw [mem_range_qLog_iff, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add,
          EReal.coe_nonneg]
        have hnonneg : 0 ≤ (1 - q) * (a * x ^ δ) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hqgt).le
            (mul_nonpos_of_nonpos_of_nonneg ha hxδ)
        linarith
  have hres := ofReal_qdODESol_eq_qProd hy₀ hdom hmem
  exact ⟨hres.1, hres.2 hδ hx⟩

/-- **Tsallis–Bemski–Mendes (1999) biophysical decay regime** (`main.tex:502–503`): for
$q \ge 1$ and $a < 0$, the solution $y(x) = \mathrm{qdODESol}\;q\;1\;a\;1\;x$ satisfies
$y(0) = 1$, $0 < y(x) \le 1$ on $[0, \infty)$, $y'(x) = a y(x)^q$ on $[0, \infty)$, strict
antitone decay on $[0, \infty)$, asymptotic decay $y(x) \to 0$ as $x \to \infty$, and
`ENNReal.ofReal (y x) = qExp q ((a * x : ℝ) : EReal)` for all $x \ge 0$. -/
theorem tsallisBemskiMendes_solution {q a : ℝ} (hq : 1 ≤ q) (ha : a < 0) :
    let y : ℝ → ℝ := qdODESol q 1 a 1
    y 0 = 1 ∧
      (∀ x ≥ 0, 0 < y x ∧ y x ≤ 1) ∧
      (∀ x ≥ 0, HasDerivAt y (a * (y x) ^ q) x) ∧
      StrictAntiOn y (Set.Ici 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      ∀ x ≥ 0, ENNReal.ofReal (y x) = qExp q ((a * x : ℝ) : EReal) := by
  intro y
  have hy0 : y 0 = 1 := qdODESol_zero q one_pos a zero_le_one
  have hdom : ∀ x ≥ 0, q = 1 ∨ 0 < (1 : ℝ) ^ (1 - q) + (1 - q) * a * x := fun x hx ↦ by
    rcases hq.eq_or_lt with rfl | hgt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [Real.one_rpow]
      have hterm : 0 ≤ (1 - q) * a * x :=
        mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hgt).le ha.le) hx
      linarith
  have hbounds : ∀ x ≥ 0, 0 < y x ∧ y x ≤ 1 := fun x hx ↦ by
    refine ⟨qdODESol_pos zero_lt_one (by simpa using hdom x hx), ?_⟩
    rcases hq.eq_or_lt with rfl | hgt
    · dsimp only [y]
      rw [qdODESol_one_right, qdODEBaseSol_one a zero_lt_one x, one_mul, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg ha.le hx
    · dsimp only [y]
      have hx' : 0 < (1 : ℝ) ^ (1 - q) + (1 - q) * a * x := (hdom x hx).resolve_left hgt.ne'
      rw [qdODESol_one_right, qdODEBaseSol_of_ne_one hgt.ne' a zero_lt_one hx', Real.one_rpow]
      have hbase_ge : 1 ≤ 1 + (1 - q) * a * x := by
        have hterm : 0 ≤ (1 - q) * a * x :=
          mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_neg.mpr hgt).le ha.le) hx
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase_ge (inv_neg''.mpr (sub_neg.mpr hgt)).le
  have hderiv : ∀ x ≥ 0, HasDerivAt y (a * (y x) ^ q) x := fun x hx ↦
    hasDerivAt_qdODESol_one_right zero_lt_one (hdom x hx)
  have hanti : StrictAntiOn y (Set.Ici 0) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    rcases hq.eq_or_lt with rfl | hgt
    · dsimp only [y]
      rw [qdODESol_one_right, qdODESol_one_right, qdODEBaseSol_one a zero_lt_one,
        qdODEBaseSol_one a zero_lt_one, one_mul, one_mul, Real.exp_lt_exp]
      exact mul_lt_mul_of_neg_left hlt ha
    · dsimp only [y]
      have hx1' : 0 < (1 : ℝ) ^ (1 - q) + (1 - q) * a * x₁ := (hdom x₁ hx₁).resolve_left hgt.ne'
      have hx2' : 0 < (1 : ℝ) ^ (1 - q) + (1 - q) * a * x₂ := (hdom x₂ hx₂).resolve_left hgt.ne'
      rw [qdODESol_one_right, qdODESol_one_right,
        qdODEBaseSol_of_ne_one hgt.ne' a zero_lt_one hx1',
        qdODEBaseSol_of_ne_one hgt.ne' a zero_lt_one hx2', Real.one_rpow]
      have hcoef : 0 < (1 - q) * a := mul_pos_of_neg_of_neg (sub_neg.mpr hgt) ha
      have hle : 1 ≤ 1 + (1 - q) * a * x₁ := by
        have hterm : 0 ≤ (1 - q) * a * x₁ := mul_nonneg hcoef.le hx₁
        linarith
      have hlt_base : 1 + (1 - q) * a * x₁ < 1 + (1 - q) * a * x₂ := by nlinarith
      exact Real.rpow_lt_rpow_of_neg (by linarith) hlt_base (inv_neg''.mpr (sub_neg.mpr hgt))
  have htend : Tendsto y atTop (𝓝 0) := by
    rcases hq.eq_or_lt with rfl | hgt
    · have hfun : y = fun x ↦ Real.exp (a * x) := funext fun x ↦ by
        simp [y, qdODEBaseSol_one a zero_lt_one]
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
    · have hcoef : 0 < (1 - q) * a := mul_pos_of_neg_of_neg (sub_neg.mpr hgt) ha
      have hexp_pos : 0 < (q - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      have hev : y =ᶠ[atTop] fun x ↦ (1 + (1 - q) * a * x) ^ (1 - q)⁻¹ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hx' : 0 < (1 : ℝ) ^ (1 - q) + (1 - q) * a * x := (hdom x hx).resolve_left hgt.ne'
        dsimp only [y]
        rw [qdODESol_one_right, qdODEBaseSol_of_ne_one hgt.ne' a zero_lt_one hx', Real.one_rpow]
      have hlin : Tendsto (fun x : ℝ ↦ 1 + (1 - q) * a * x) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hcoef)
      have hpow : Tendsto (fun t : ℝ ↦ t ^ (1 - q)⁻¹) atTop (𝓝 0) := by
        simpa [show -((q - 1)⁻¹) = (1 - q)⁻¹ by rw [← inv_neg]; congr 1; ring] using
          tendsto_rpow_neg_atTop hexp_pos
      exact (hpow.comp hlin).congr' hev.symm
  have hofReal : ∀ x ≥ 0, ENNReal.ofReal (y x) = qExp q ((a * x : ℝ) : EReal) := fun x hx ↦ by
    have hglob := (ofReal_qdODESol_eq_qProd_global (q := q) (δ := 1) (a := a) (y₀ := 1) (x := x)
      zero_lt_one one_pos hx (Or.inr (Or.inr ⟨hq, ha.le⟩))).1
    simpa [y, Real.rpow_one] using hglob
  exact ⟨hy0, hbounds, hderiv, hanti, htend, hofReal⟩

/-- Uniqueness for the Tsallis–Bemski–Mendes (1999) ODE (`main.tex:502–503`): any positive
continuous solution on $[0, X]$ with $y(0) = 1$ and $y'(x) = a y(x)^q$ on $(0, X)$ agrees
with `qdODESol q 1 a 1` on $[0, X]$. -/
theorem tsallisBemskiMendes_unique {q a X : ℝ} {y : ℝ → ℝ}
    (hX : 0 ≤ X) (hy0 : y 0 = 1)
    (hpos : ∀ x ∈ Set.Icc 0 X, 0 < y x)
    (hcont : ContinuousOn y (Set.Icc 0 X))
    (hderiv : ∀ x ∈ Set.Ioo 0 X, HasDerivAt y (a * (y x) ^ q) x) :
    ∀ x ∈ Set.Icc 0 X, y x = qdODESol q 1 a 1 x :=
  fun x hx ↦ (eq_qdODESol_of_hasDerivAt one_pos hX hy0 hpos hcont
    (fun z hz ↦ by simpa [sub_self, Real.rpow_zero] using hderiv z hz) x hx).2

/-- Concrete intended-domain witness for `tsallisBemskiMendes_solution` at $(q, a, x) = (2, -1, 3)$,
certifying `qdODESol 2 1 (-1) 1 3 = 1 / 4`, all bounds, ODE satisfaction, and `qExp` agreement. -/
theorem tsallisBemskiMendes_witness :
    let y : ℝ → ℝ := qdODESol 2 1 (-1) 1
    y 0 = 1 ∧ 0 < y 3 ∧ y 3 ≤ 1 ∧ y 3 = 1 / 4 ∧
      HasDerivAt y ((-1 : ℝ) * (y 3) ^ (2 : ℝ)) 3 ∧
      StrictAntiOn y (Set.Ici 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      ENNReal.ofReal (y 3) = qExp 2 (((-1 : ℝ) * 3 : ℝ) : EReal) := by
  intro y
  obtain ⟨hy0, hbounds, hderiv, hanti, htend, hofReal⟩ :=
    tsallisBemskiMendes_solution (q := 2) (a := -1) (by norm_num) (by norm_num)
  have hy3 : y 3 = 1 / 4 := by
    dsimp only [y]
    rw [qdODESol_one_right, qdODEBaseSol_of_ne_one (by norm_num) (-1) zero_lt_one (by norm_num)]
    norm_num [Real.rpow_neg_one]
  exact ⟨hy0, (hbounds 3 (by norm_num)).1, (hbounds 3 (by norm_num)).2, hy3,
    hderiv 3 (by norm_num), hanti, htend, hofReal 3 (by norm_num)⟩

end FactoredProductAndGlobal

/-! ### 5. Boundary regimes and counterexamples (`main.tex:497–503`) -/

section Counterexamples

/-- **Counterexample to the factored $\exp_{q,\delta}$ exponent** (`main.tex:499`): at
$(q, \delta, a, y_0, x) = (1, 2, 1, 1, 2)$, the true solution satisfies
$\mathrm{qdODESol}\;1\;2\;1\;1\;2 = e^4$, whereas the printed factored expression
$1 \otimes_{1,1} \exp_{1,2}(1^{1/2} \cdot 2) = \exp(\sqrt{2}) \ne e^4$. -/
theorem erratum_ode_qdExp_exponent_mismatch_witness :
    ENNReal.ofReal (qdODESol 1 2 1 1 2) = ENNReal.ofReal (Real.exp 4) ∧
      qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 2 (((1 : ℝ) ^ (2 : ℝ)⁻¹ * 2 : ℝ) : EReal)) =
        ENNReal.ofReal (Real.exp (Real.sqrt 2)) ∧
      qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 2 (((1 : ℝ) ^ (2 : ℝ)⁻¹ * 2 : ℝ) : EReal)) ≠
        ENNReal.ofReal (qdODESol 1 2 1 1 2) := by
  have hlhs : ENNReal.ofReal (qdODESol 1 2 1 1 2) = ENNReal.ofReal (Real.exp 4) := by
    rw [qdODESol_def, qdODEBaseSol_one 1 zero_lt_one, one_mul, one_mul,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have hrhs : qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 2 (((1 : ℝ) ^ (2 : ℝ)⁻¹ * 2 : ℝ) : EReal)) =
      ENNReal.ofReal (Real.exp (Real.sqrt 2)) := by
    rw [ENNReal.ofReal_one, qdProd_one_one, one_mul, qdExp_one_left, Real.one_rpow, one_mul,
      EReal.signedPow_coe_of_pos (by norm_num),
      show (2 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]; norm_num,
      EReal.exp_coe]
  have hne : qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 2 (((1 : ℝ) ^ (2 : ℝ)⁻¹ * 2 : ℝ) : EReal)) ≠
      ENNReal.ofReal (qdODESol 1 2 1 1 2) := by
    rw [hlhs, hrhs]
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.exp_eq_exp] at hreal
    have hsq : Real.sqrt 2 ^ 2 = 4 ^ 2 := congrArg (· ^ 2) hreal
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hlhs, hrhs, hne⟩

/-- **Parametric counterexample to the factored $\exp_{q,\delta}$ exponent** (`main.tex:499`):
for every $\delta > 0$ with $\delta \ne 1$, at $(q, a, y_0, x) = (1, 1, 1, 2)$, the printed
factored expression $1 \otimes_{1,1} \exp_{1,\delta}(1^{1/\delta} \cdot 2)$ (and likewise with
signed power $|1|_\pm^{1/\delta} \cdot 2$) differs from $\mathrm{qdODESol}\;1\;\delta\;1\;1\;2$. -/
theorem erratum_ode_qdExp_exponent_mismatch_of_ne_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≠ 1) :
    qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 δ (((1 : ℝ) ^ δ⁻¹ * 2 : ℝ) : EReal)) ≠
        ENNReal.ofReal (qdODESol 1 δ 1 1 2) ∧
      qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 δ ((1 : EReal).signedPow δ⁻¹ * (2 : EReal))) ≠
        ENNReal.ofReal (qdODESol 1 δ 1 1 2) := by
  have harg : (((1 : ℝ) ^ δ⁻¹ * 2 : ℝ) : EReal) = (1 : EReal).signedPow δ⁻¹ * (2 : EReal) := by
    rw [Real.one_rpow, one_mul, EReal.signedPow_one_base, one_mul]
    rfl
  have hne : qdProd 1 1 (ENNReal.ofReal 1) (qdExp 1 δ (((1 : ℝ) ^ δ⁻¹ * 2 : ℝ) : EReal)) ≠
      ENNReal.ofReal (qdODESol 1 δ 1 1 2) := by
    rw [ENNReal.ofReal_one, qdProd_one_one, one_mul, qdExp_one_left, Real.one_rpow, one_mul,
      EReal.signedPow_coe_of_pos (by norm_num), EReal.exp_coe,
      qdODESol_def, qdODEBaseSol_one 1 zero_lt_one, one_mul, one_mul]
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.exp_eq_exp] at hreal
    have hexp_eq : δ⁻¹ = δ := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hreal
    have hsq : δ ^ 2 = 1 := by
      calc δ ^ 2 = δ * δ := sq δ
        _ = δ * δ⁻¹ := by rw [hexp_eq]
        _ = 1 := mul_inv_cancel₀ hδ.ne'
    have hfac : (δ - 1) * (δ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hδ1 (sub_eq_zero.mp hsub)
    · linarith
  exact ⟨hne, harg ▸ hne⟩

/-- **Counterexample to unguarded $q$-product cutoff ($q < 1$)** (`main.tex:499`): at
$(q, \delta, a, y_0, x) = (0, 1, -1, 2, 3/2)$, $y = \mathrm{qdODESol}\;0\;1\;(-1)\;2$ solves
$y' = -y^0$ on $[0, 3/2]$ with $y(0) = 2$ and $y(3/2) = 1/2$, yet $a x^\delta = -3/2 < -1$ falls
below $\mathrm{range}(\ln_0) = [-1, \infty]$, truncating the factored product to
$2 \otimes_0 \exp_0(-3/2) = 2 \otimes_0 0 = 1 \ne 1/2$. -/
theorem erratum_ode_qProd_cutoff_lt_one_witness :
    (∀ x ∈ Set.Icc (0 : ℝ) (3 / 2),
      HasDerivAt (qdODESol 0 1 (-1) 2) ((-1 : ℝ) * (qdODESol 0 1 (-1) 2 x) ^ (0 : ℝ)) x) ∧
      qdODESol 0 1 (-1) 2 0 = 2 ∧
      qdODESol 0 1 (-1) 2 (3 / 2) = 1 / 2 ∧
      (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) ∉ Set.range (qLog 0) ∧
      qProd 0 (ENNReal.ofReal 2) (qExp 0 (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) = 1 ∧
      ENNReal.ofReal (qdODESol 0 1 (-1) 2 (3 / 2)) ≠
        qProd 0 (ENNReal.ofReal 2) (qExp 0 (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2),
      HasDerivAt (qdODESol 0 1 (-1) 2) ((-1 : ℝ) * (qdODESol 0 1 (-1) 2 x) ^ (0 : ℝ)) x :=
    fun x hx ↦ hasDerivAt_qdODESol_one_right (by norm_num) (Or.inr (by norm_num; linarith [hx.2]))
  have hy0 : qdODESol 0 1 (-1) 2 0 = 2 := qdODESol_zero 0 one_pos (-1) (by norm_num)
  have hy32 : qdODESol 0 1 (-1) 2 (3 / 2) = 1 / 2 := by
    rw [qdODESol_one_right, qdODEBaseSol_of_ne_one (by norm_num) (-1) (by norm_num) (by norm_num)]
    norm_num
  have hnot_mem : (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) ∉ Set.range (qLog 0) := by
    rw [range_qLog_eq_Ici (by norm_num), Set.mem_Ici, not_le, Real.rpow_one]
    norm_num [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
  have hexp0 : qExp 0 (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) = 0 := by
    rw [qExp_of_ne_one (by norm_num), Real.rpow_one]
    have hnonpos : 1 + ((1 - 0 : ℝ) : EReal) * (((-1 : ℝ) * (3 / 2 : ℝ) : ℝ) : EReal) ≤ 0 := by
      rw [← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonpos]
      norm_num
    rw [EReal.toENNReal_of_nonpos hnonpos]
    norm_num
  have hprod : qProd 0 (ENNReal.ofReal 2)
      (qExp 0 (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) = 1 := by
    rw [hexp0, qProd_of_lt_one (by norm_num)]
    norm_num
    nth_rw 1 [← one_add_one_eq_two]
    exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top
  have hne : ENNReal.ofReal (qdODESol 0 1 (-1) 2 (3 / 2)) ≠
      qProd 0 (ENNReal.ofReal 2) (qExp 0 (((-1 : ℝ) * (3 / 2 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) := by
    rw [hy32, hprod]
    intro heq
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h
    norm_num at h
  exact ⟨hderiv, hy0, hy32, hnot_mem, hprod, hne⟩

/-- **Counterexample to unguarded $q$-product cutoff ($q > 1$)** (`main.tex:499`): at
$(q, \delta, a, y_0, x) = (2, 1, 2, 1/4, 3/4)$, $y = \mathrm{qdODESol}\;2\;1\;2\;(1/4)$ solves
$y' = 2 y^2$ on $[0, 3/4]$ with $y(0) = 1/4$ and $y(3/4) = 2/5$, yet $a x^\delta = 3/2 > 1$
exceeds $\mathrm{range}(\ln_2) = [-\infty, 1]$, causing $\exp_2(3/2) = \top$ and
$(1/4) \otimes_2 \top = 1/3 \ne 2/5$. -/
theorem erratum_ode_qProd_cutoff_one_lt_witness :
    (∀ x ∈ Set.Icc (0 : ℝ) (3 / 4),
      HasDerivAt (qdODESol 2 1 2 (1 / 4)) (2 * (qdODESol 2 1 2 (1 / 4) x) ^ (2 : ℝ)) x) ∧
      qdODESol 2 1 2 (1 / 4) 0 = 1 / 4 ∧
      qdODESol 2 1 2 (1 / 4) (3 / 4) = 2 / 5 ∧
      (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) ∉ Set.range (qLog 2) ∧
      qProd 2 (ENNReal.ofReal (1 / 4))
        (qExp 2 (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) = ENNReal.ofReal (1 / 3) ∧
      ENNReal.ofReal (qdODESol 2 1 2 (1 / 4) (3 / 4)) ≠
        qProd 2 (ENNReal.ofReal (1 / 4))
          (qExp 2 (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 4),
      HasDerivAt (qdODESol 2 1 2 (1 / 4)) (2 * (qdODESol 2 1 2 (1 / 4) x) ^ (2 : ℝ)) x := by
    intro x hx
    refine hasDerivAt_qdODESol_one_right (by norm_num) (Or.inr ?_)
    have h4 : ((1 / 4 : ℝ) ^ (1 - 2 : ℝ)) = 4 := by norm_num [Real.rpow_neg_one]
    linarith [hx.2]
  have hy0 : qdODESol 2 1 2 (1 / 4) 0 = 1 / 4 := qdODESol_zero 2 one_pos 2 (by norm_num)
  have hy34 : qdODESol 2 1 2 (1 / 4) (3 / 4) = 2 / 5 := by
    have hpos : 0 < (1 / 4 : ℝ) ^ (1 - 2 : ℝ) + (1 - 2) * 2 * (3 / 4) := by
      norm_num [Real.rpow_neg_one]
    rw [qdODESol_one_right, qdODEBaseSol_of_ne_one (by norm_num) 2 (by norm_num) hpos]
    norm_num [Real.rpow_neg_one]
  have hnot_mem : (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) ∉ Set.range (qLog 2) := by
    rw [range_qLog_eq_Iic (by norm_num), Set.mem_Iic, not_le, Real.rpow_one]
    norm_num [← EReal.coe_one, EReal.coe_lt_coe_iff]
  have hexp_top : qExp 2 (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal) = ⊤ := by
    rw [qExp_of_ne_one (by norm_num), Real.rpow_one]
    have hnonpos : 1 + ((1 - 2 : ℝ) : EReal) * (((2 : ℝ) * (3 / 4 : ℝ) : ℝ) : EReal) ≤ 0 := by
      rw [← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add, EReal.coe_nonpos]
      norm_num
    rw [EReal.toENNReal_of_nonpos hnonpos]
    norm_num [ENNReal.zero_rpow_of_neg]
  have hprod : qProd 2 (ENNReal.ofReal (1 / 4))
      (qExp 2 (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) = ENNReal.ofReal (1 / 3) := by
    rw [hexp_top]
    have h14 : qLog 2 (ENNReal.ofReal (1 / 4)) = ((-3 : ℝ) : EReal) := by
      rw [qLog_ofReal_of_pos (by norm_num) (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have htop_log : qLog 2 ⊤ = ((1 : ℝ) : EReal) := by
      rw [qLog_top_of_one_lt (by norm_num)]
      norm_num
    have hsum : qLog 2 (ENNReal.ofReal (1 / 4)) + qLog 2 ⊤ = ((-2 : ℝ) : EReal) := by
      rw [h14, htop_log, ← EReal.coe_add]
      norm_num
    have ha_mem : qLog 2 (ENNReal.ofReal (1 / 4)) ∈ Set.range (qLog 2) :=
      ⟨ENNReal.ofReal (1 / 4), rfl⟩
    have hb_mem : qLog 2 ⊤ ∈ Set.range (qLog 2) := ⟨⊤, rfl⟩
    have hsum_mem : qLog 2 (ENNReal.ofReal (1 / 4)) + qLog 2 ⊤ ∈ Set.range (qLog 2) := by
      rw [hsum, range_qLog_eq_Iic (by norm_num), Set.mem_Iic]
      norm_num [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    calc qProd 2 (ENNReal.ofReal (1 / 4)) ⊤
        = qProd 2 (qExp 2 (qLog 2 (ENNReal.ofReal (1 / 4)))) (qExp 2 (qLog 2 ⊤)) := by
          rw [qExp_qLog, qExp_qLog]
      _ = qExp 2 (qLog 2 (ENNReal.ofReal (1 / 4)) + qLog 2 ⊤) :=
          qProd_exp_add ha_mem hb_mem hsum_mem
      _ = qExp 2 ((-2 : ℝ) : EReal) := by rw [hsum]
      _ = ENNReal.ofReal (1 / 3) := by
          rw [qExp_coe_of_pos (by norm_num) (by norm_num)]
          norm_num [Real.rpow_neg_one]
  have hne : ENNReal.ofReal (qdODESol 2 1 2 (1 / 4) (3 / 4)) ≠
      qProd 2 (ENNReal.ofReal (1 / 4))
        (qExp 2 (((2 : ℝ) * (3 / 4 : ℝ) ^ (1 : ℝ) : ℝ) : EReal)) := by
    rw [hy34, hprod]
    intro heq
    have h := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h
    norm_num at h
  exact ⟨hderiv, hy0, hy34, hnot_mem, hprod, hne⟩

/-- **Counterexample to uniqueness at $y(0) = 0$** (`main.tex:497`): at
$(q, \delta, a, y_0) = (1/2, 1, 1, 0)$, both $u_1(x) = 0$ and $u_2(x) = x^2 / 4$ (coinciding with
$\mathrm{qdODESol}\;(1/2)\;1\;1\;0$ on $[0, \infty)$) are continuous nonnegative solutions on
$[0, \infty)$ satisfying $u(0) = 0$ and $u'(x) = 1 \cdot u(x)^{1/2}$ on $[0, \infty)$, yet
$u_1(2) = 0 \ne 1 = u_2(2)$. -/
theorem erratum_ode_zero_nonuniqueness_witness :
    let u₁ : ℝ → ℝ := fun _ ↦ 0
    let u₂ : ℝ → ℝ := fun x ↦ x ^ 2 / 4
    u₁ 0 = 0 ∧ u₂ 0 = 0 ∧
      (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u₁ x ∧ 0 ≤ u₂ x) ∧
      ContinuousOn u₁ (Set.Ici 0) ∧ ContinuousOn u₂ (Set.Ici 0) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u₁ ((1 : ℝ) * (u₁ x) ^ (1 / 2 : ℝ)) x) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u₂ ((1 : ℝ) * (u₂ x) ^ (1 / 2 : ℝ)) x) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), u₂ x = qdODESol (1 / 2) 1 1 0 x) ∧
      u₁ 2 ≠ u₂ 2 := by
  intro u₁ u₂
  have hnonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ u₁ x ∧ 0 ≤ u₂ x := fun x _ ↦
    ⟨le_rfl, by positivity⟩
  have hderiv1 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u₁ ((1 : ℝ) * (u₁ x) ^ (1 / 2 : ℝ)) x := by
    intro x _
    simpa [u₁, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hasDerivAt_const x (0 : ℝ)
  have hderiv2 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u₂ ((1 : ℝ) * (u₂ x) ^ (1 / 2 : ℝ)) x := by
    intro x hx
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) ((2 * x ^ (2 - 1)) / 4) x :=
      ((hasDerivAt_pow 2 x).div_const 4)
    have hval : (2 * x ^ (2 - 1)) / 4 = (1 : ℝ) * (x ^ 2 / 4) ^ (1 / 2 : ℝ) := by
      have hsq : x ^ 2 / 4 = (x / 2) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast (x / 2) 2, ← Real.rpow_mul (by linarith [Set.mem_Ici.mp hx])]
      norm_num; ring
    exact hpow.congr_deriv hval
  have hqd : ∀ x ∈ Set.Ici (0 : ℝ), u₂ x = qdODESol (1 / 2) 1 1 0 x := by
    intro x hx
    rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
    · rw [qdODESol_zero _ one_pos _ le_rfl]
      norm_num [u₂]
    · have hlog0 : qLog (1 / 2) (ENNReal.ofReal 0) = ((-2 : ℝ) : EReal) := by
        rw [ENNReal.ofReal_zero, qLog_zero_of_lt_one (by norm_num)]
        norm_num
      have hpos_arg : 0 < 1 + (1 - (1 / 2 : ℝ)) * (-2 + x) := by linarith
      rw [qdODESol_one_right, qdODEBaseSol_def, hlog0, one_mul, ← EReal.coe_add,
        qExp_coe_of_pos (by norm_num) hpos_arg,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hpos_arg.le _)]
      have hlin : 1 + (1 - (1 / 2 : ℝ)) * (-2 + x) = x / 2 := by ring
      have hexp : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
      rw [hlin, hexp, Real.rpow_two]
      dsimp only [u₂]
      ring
  exact ⟨rfl, by norm_num [u₂], hnonneg, continuousOn_const, by fun_prop, hderiv1, hderiv2,
    hqd, by norm_num [u₁, u₂]⟩

end Counterexamples

end Papers.arxiv_2508_13324

end
