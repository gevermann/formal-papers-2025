module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.AdjointOperator
public import Papers.arxiv_2510_20781.SecondOrderMeanMode
public import Papers.arxiv_2510_20781.SecondOrderHarmonic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cubic Amplitude-Equation State-Space Integrals and Laplace Asymptotics

This module formalizes under standard Lean axioms the six state-space integrals $I_0, \dots, I_5$
governing the cubic Stuart–Landau amplitude equation, their leading-order asymptotic expressions,
strict positivity of $I_0$ and $I_0 + 1$ for $\mathcal{D}_{0*}' \le 0$, and rigorous
$\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansions on the localized Gaussian steady-state
and WKBJ carriers from Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.ampInt0`..`Papers.arxiv_2510_20781.ampInt5`:
  exact state-space integrals $I_0, \dots, I_5$ over $(0, \infty)$.
- `Papers.arxiv_2510_20781.ampInt0Lead`..`Papers.arxiv_2510_20781.ampInt5Lead`,
  `Papers.arxiv_2510_20781.ampInt1LeadGen`, `Papers.arxiv_2510_20781.ampInt0Lead_pos`,
  `Papers.arxiv_2510_20781.ampInt0Lead_add_one_pos`: leading-order formulas and positivity.
- `Papers.arxiv_2510_20781.ampInt0_isBigO`..`Papers.arxiv_2510_20781.ampInt5_isBigO`,
  `Papers.arxiv_2510_20781.ampInt1_gen_isBigO`: rigorous $\mathcal{O}(\varepsilon)$ asymptotics.

## Source correspondence

- `\label{sec:Odelta3}` (`main.tex`, lines 593–622):
  `\label{eqn:wna_Ceqn_mu_I_de}`, `\label{eqn:wna_C_ODE_simp}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Exact State-Space Integral Definitions -/

/-- State-space overlap integral $I_0 = \int_0^\infty \eta(u) W(u)\,\mathrm{d}u$. -/
def ampInt0 (η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), η u * W u
theorem ampInt0_def (η W : ℝ → ℝ) : ampInt0 η W = ∫ u in Ioi (0 : ℝ), η u * W u := by rfl
@[simp, grind =] theorem ampInt0_apply (η W : ℝ → ℝ) :
    ampInt0 η W = ∫ u in Ioi (0 : ℝ), η u * W u := by rfl

/-- Diffusivity-perturbation integral $I_1 = \int_0^\infty d(u) \eta(u) W(u)\,\mathrm{d}u$. -/
def ampInt1 (d η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), d u * η u * W u
theorem ampInt1_def (d η W : ℝ → ℝ) : ampInt1 d η W = ∫ u in Ioi (0 : ℝ), d u * η u * W u := by rfl
@[simp, grind =] theorem ampInt1_apply (d η W : ℝ → ℝ) :
    ampInt1 d η W = ∫ u in Ioi (0 : ℝ), d u * η u * W u := by rfl

/-- Steady-density gradient integral $I_2 = \int_0^\infty (n^*)'(u) W(u)\,\mathrm{d}u$. -/
def ampInt2 (nStar W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv nStar u * W u
theorem ampInt2_def (nStar W : ℝ → ℝ) :
    ampInt2 nStar W = ∫ u in Ioi (0 : ℝ), deriv nStar u * W u := by rfl
@[simp, grind =] theorem ampInt2_apply (nStar W : ℝ → ℝ) :
    ampInt2 nStar W = ∫ u in Ioi (0 : ℝ), deriv nStar u * W u := by rfl

/-- First-order density gradient integral $I_3 = \int_0^\infty \eta'(u) W(u)\,\mathrm{d}u$. -/
def ampInt3 (η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η u * W u
theorem ampInt3_def (η W : ℝ → ℝ) : ampInt3 η W = ∫ u in Ioi (0 : ℝ), deriv η u * W u := by rfl
@[simp, grind =] theorem ampInt3_apply (η W : ℝ → ℝ) :
    ampInt3 η W = ∫ u in Ioi (0 : ℝ), deriv η u * W u := by rfl

/-- Second-order mean-mode gradient integral
$I_4 = \int_0^\infty \eta_{20}'(u) W(u)\,\mathrm{d}u$. -/
def ampInt4 (η20 W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η20 u * W u
theorem ampInt4_def (η20 W : ℝ → ℝ) :
    ampInt4 η20 W = ∫ u in Ioi (0 : ℝ), deriv η20 u * W u := by rfl
@[simp, grind =] theorem ampInt4_apply (η20 W : ℝ → ℝ) :
    ampInt4 η20 W = ∫ u in Ioi (0 : ℝ), deriv η20 u * W u := by rfl

/-- Second-harmonic gradient integral $I_5 = \int_0^\infty \eta_{22}'(u) W(u)\,\mathrm{d}u$. -/
def ampInt5 (η22 W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η22 u * W u
theorem ampInt5_def (η22 W : ℝ → ℝ) :
    ampInt5 η22 W = ∫ u in Ioi (0 : ℝ), deriv η22 u * W u := by rfl
@[simp, grind =] theorem ampInt5_apply (η22 W : ℝ → ℝ) :
    ampInt5 η22 W = ∫ u in Ioi (0 : ℝ), deriv η22 u * W u := by rfl

/-! ### Part 2: Leading-Order Asymptotic Expressions and Positivity -/

/-- Leading-order Laplace asymptotic value of $I_0$ as $\varepsilon \to 0^+$. -/
def ampInt0Lead (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) : ℝ :=
  alpha0 * rhoStar * gp * (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star))
    / ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2))
theorem ampInt0Lead_def (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) :
    ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp = alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) /
      ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) := by rfl
@[simp, grind =] theorem ampInt0Lead_apply (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) :
    ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp = alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) /
      ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) := by rfl

/-- Leading-order Laplace asymptotic value of $I_1$ when $d(u^*) = 0$ and $d'(u^*) = d_*'$. -/
def ampInt1Lead (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) : ℝ :=
  alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam))
theorem ampInt1Lead_def (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' =
      alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam)) := by rfl
@[simp, grind =] theorem ampInt1Lead_apply (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' =
      alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam)) := by rfl

/-- General leading-order Laplace asymptotic value of $I_1$ allowing $d(u^*) = d_* \neq 0$. -/
def ampInt1LeadGen (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' : ℝ) : ℝ :=
  ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' +
    dStar * ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp
theorem ampInt1LeadGen_def (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' : ℝ) :
    ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' =
      ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' +
        dStar * ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp := by rfl
@[simp, grind =] theorem ampInt1LeadGen_zero
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp 0 dStar' =
      ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' := by
  rw [ampInt1LeadGen_def, zero_mul, add_zero]

/-- Leading-order Laplace asymptotic value of $I_2$ as $\varepsilon \to 0^+$. -/
def ampInt2Lead (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) : ℝ :=
  alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam)
theorem ampInt2Lead_def (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) :
    ampInt2Lead D0Star D0Star' k lam alpha0 rhoStar uStar =
      alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam) := by rfl
@[simp, grind =] theorem ampInt2Lead_apply (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) :
    ampInt2Lead D0Star D0Star' k lam alpha0 rhoStar uStar =
      alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam) := by rfl

/-- Leading-order Laplace asymptotic value of $I_3$ expressed in terms of `qCoeff` and `wCoeff`. -/
def ampInt3Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam) *
    ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 +
      (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 2)
theorem ampInt3Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) :
    ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp = -Real.sqrt (2 * Real.pi / lam) *
      ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 *
          wCoeff D0Jet k lam alpha0 uStar 0 2) := by rfl
@[simp, grind =] theorem ampInt3Lead_apply (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) :
    ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp = -Real.sqrt (2 * Real.pi / lam) *
      ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 *
          wCoeff D0Jet k lam alpha0 uStar 0 2) := by rfl

/-- Leading-order Laplace asymptotic value of $I_4$ in terms of `qCoeff`, `wCoeff`, and $c_{20}$. -/
def ampInt4Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
    ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
      wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 3) -
    (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2
theorem ampInt4Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) :
    ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20 =
      -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
        ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
          wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 *
            wCoeff D0Jet k lam alpha0 uStar 0 3) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2 := by rfl
@[simp, grind =] theorem ampInt4Lead_apply
    (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) :
    ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20 =
      -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
        ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
          wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 *
            wCoeff D0Jet k lam alpha0 uStar 0 3) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2 := by rfl

/-- Leading-order Laplace asymptotic value of $I_5$ expressed in terms of `sCoeff` and `wCoeff`. -/
def ampInt5Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam) *
    ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 + sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) *
      (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / lam) *
      (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 3)
theorem ampInt5Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) :
    ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 = -Real.sqrt (2 * Real.pi / lam) *
      ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 +
        sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 3) := by rfl
@[simp, grind =] theorem ampInt5Lead_apply
    (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) :
    ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 = -Real.sqrt (2 * Real.pi / lam) *
      ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 +
        sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 3) := by rfl

/-- Strict positivity of `ampInt0Lead` when $\mathcal{D}_{0*} > 0$, $\mathcal{D}_{0*}' \le 0$,
$k \neq 0$, and $\lambda, \alpha_0, \rho^*, u^*, g'_c > 0$. -/
theorem ampInt0Lead_pos {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hsub : (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hD0' hD0.le)
  have hbr : 0 < D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star) := by
    linarith [mul_pos hD0 hk2]
  rw [ampInt0Lead_def]; exact div_pos (by positivity) (by positivity)

/-- Strict positivity of `ampInt0Lead` under strict motility suppression $\mathcal{D}_{0*}' < 0$. -/
theorem ampInt0Lead_pos_of_neg {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' < 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp :=
  ampInt0Lead_pos hD0 hD0'.le hk hlam halpha0 hrho huStar hgp

/-- Strict positivity of $I_{0,\mathrm{lead}} + 1$ in the Stuart–Landau amplitude ODE. -/
theorem ampInt0Lead_add_one_pos {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1 := by
  linarith [ampInt0Lead_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp]

/-- Algebraic simplification of the linear Stuart–Landau growth-rate coefficient
$-(I_{1,\mathrm{lead}} / (I_{0,\mathrm{lead}} + 1)) k^2$. -/
theorem neg_ampInt1Lead_div_add_one_mul_sq {D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    -(ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' /
        (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * k ^ 2 =
      -alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * dStar' * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
          (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star))) := by
  have hDk : 0 < D0Star * k ^ 2 := mul_pos hD0 (sq_pos_of_ne_zero hk)
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  have hden := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hbig : 0 < D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) := by
    rw [show D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
        (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) =
      (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1) *
        ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) by
      rw [ampInt0Lead_def]; field_simp [hDk.ne', hDklam.ne']; ring]; positivity
  rw [ampInt1Lead_def, ampInt0Lead_def]; field_simp [hDk.ne', hDklam.ne', hbig.ne']; ring

/-! ### Part 3: Private Square-Root, Calculus, IBP, and Remainder Helpers -/

private lemma sqrt_two_pi_div_lam_eq' {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam) = Real.sqrt (2 * Real.pi / lam ^ 3) * lam := by
  rw [show 2 * Real.pi / lam = (2 * Real.pi / lam ^ 3) * lam ^ 2 by field_simp [hlam.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
private lemma sqrt_two_pi_div_lam_three_eq {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) = Real.sqrt (2 * Real.pi / lam ^ 5) * lam := by
  rw [show 2 * Real.pi / lam ^ 3 = (2 * Real.pi / lam ^ 5) * lam ^ 2 by field_simp [hlam.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
private lemma sqrt_two_pi_div_lam_mul_inv' {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show (2 * Real.pi / lam ^ 3) * (lam ^ 3 / (2 * Real.pi)) = 1
    by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_one]
private lemma sqrt_lam_div_two_pi_eq_inv {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (lam / (2 * Real.pi)) = 1 / (lam ^ 2 * Real.sqrt (2 * Real.pi / lam ^ 5)) := by
  have hs : 0 < Real.sqrt (2 * Real.pi / lam ^ 5) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hlam.ne') hs.ne'), mul_left_comm,
    ← Real.sqrt_mul (by positivity), show (lam / (2 * Real.pi)) * (2 * Real.pi / lam ^ 5) =
      (1 / lam ^ 2) ^ 2 by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_sq (by positivity)]
  field_simp [hlam.ne']
private lemma sqrt_lam_div_two_pi_eps_pow' {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (m : ℕ) :
    Real.sqrt (lam / (2 * Real.pi * ε ^ m)) =
      Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-((m : ℝ) / 2)) := by
  rw [show lam / (2 * Real.pi * ε ^ m) = (lam / (2 * Real.pi)) * (ε ^ m)⁻¹ by field_simp [hε.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((ε ^ m)⁻¹), ← rpow_natCast ε m,
    ← rpow_neg hε.le, ← rpow_mul hε.le]; congr 2; ring
private lemma integral_pow_zero_gaussKernel {lam uStar ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    (∫ u : ℝ, (u - uStar) ^ 0 * gaussKernel lam uStar ε u) =
      Real.sqrt (2 * Real.pi / lam ^ 3) * lam * ε ^ (1 / 2 : ℝ) := by
  have h0 : (∫ u : ℝ, (u - uStar) ^ 0 * gaussKernel lam uStar ε u) =
      Real.sqrt (2 * Real.pi * ε / lam) := by
    simpa only [pow_zero, one_mul] using integral_gaussKernel hlam hε uStar
  rw [h0, show 2 * Real.pi * ε / lam = (2 * Real.pi / lam) * ε by ring,
    Real.sqrt_mul (by positivity), sqrt_two_pi_div_lam_eq' hlam, Real.sqrt_eq_rpow ε]

private lemma isExpSmall_gaussKernel_zero' {lam uStar : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0) :=
  ⟨1, zero_lt_one, lam * uStar ^ 2 / 2, by positivity, Eventually.of_forall fun ε ↦ by
    dsimp only; rw [gaussKernel_def, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_of_eq (by congr 1; ring)⟩
private lemma isExpSmall_mul_of_isBigO_rpow {f r : ℝ → ℝ} {p : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) (hr : IsExpSmall r) :
    IsExpSmall (fun ε ↦ f ε * r ε) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ((hr.mul_rpow p).const_mul (max M 1)).of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin, hM] with ε (hε : 0 < ε) hMε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)] at hMε
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hε p),
    abs_of_nonneg (zero_le_one.trans (le_max_right M 1))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (hMε.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (rpow_pos_of_pos hε p).le))
    (abs_nonneg (r ε))

private lemma isBigO_rpow_zero_const (c : ℝ) :
    (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
  IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
private lemma isBigO_rpow_zero_mul {f g : ℝ → ℝ} {p : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) (hg : g =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ))) :
    (fun ε ↦ f ε * g ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p) :=
  (hf.mul hg).congr' EventuallyEq.rfl
    (Eventually.of_forall fun ε ↦ by dsimp only; rw [rpow_zero, mul_one])
private lemma isBigO_rpow_zero_lin (a b : ℝ) :
    (fun ε : ℝ ↦ a + ε * b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
  refine IsBigO.of_bound (|a| + |b|) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, _⟩
  rw [rpow_zero, norm_one, mul_one, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hε]; nlinarith [abs_nonneg b])
private lemma isBigO_rpow_zero_quad (a b c : ℝ) :
    (fun ε : ℝ ↦ a + ε * b + ε ^ 2 * c) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
  ((isBigO_rpow_zero_lin a b).add
    (isBigO_rpow_zero_mul (isBigO_rpow_zero_lin 0 1) (isBigO_rpow_zero_lin 0 c))).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
private lemma isBigO_id_mul_of_sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] id) (hg : (fun ε ↦ g ε - b) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε ↦ f ε * g ε - a * b) =O[𝓝[>] (0 : ℝ)] id := by
  have hfg : (fun ε ↦ (f ε - a) * (g ε - b)) =O[𝓝[>] (0 : ℝ)] id :=
    (hf.mul hg).trans <| IsBigO.of_bound 1 <| by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, _⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos hε]; nlinarith
  exact ((hfg.add (hg.const_mul_left a)).add (hf.const_mul_left b)).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
private lemma isBigO_rpow_zero_of_sub_id {f : ℝ → ℝ} {a : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] id) :
    f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
  have h1 : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
    hf.trans <| IsBigO.of_bound 1 <| by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, hε1⟩
      rw [rpow_zero, norm_one, mul_one, Real.norm_eq_abs, id_eq, abs_of_pos hε]; exact hε1.le
  exact (h1.add (isBigO_rpow_zero_const a)).congr'
    (Eventually.of_forall fun ε ↦ sub_add_cancel (f ε) a) EventuallyEq.rfl
private lemma isBigO_id_rpow_mul_integral_gaussKernel {lam uStar p : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hp : 1 / 2 ≤ p) (hψ_cd : ContDiffAt ℝ 2 ψ uStar)
    (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ioi (0 : ℝ))))
    (hψ_poly : IsPolyBoundedOnIoi ψ uStar) :
    (fun ε ↦ ε ^ p * ∫ u in Ioi (0 : ℝ), ψ u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)] id := by
  have hb := isBigO_rpow_zero_of_sub_id
    (laplace_Ioi_rpow_neg_one_half hlam huStar hψ_cd hψ_meas hψ_poly)
  have hr : (fun ε : ℝ ↦ ε ^ (p + 1 / 2)) =O[𝓝[>] (0 : ℝ)] id := IsBigO.of_bound 1 <| by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, hε1⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hε,
      abs_of_pos (rpow_pos_of_pos hε _)]
    exact (rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)).trans_eq (rpow_one ε)
  refine ((isBigO_rpow_zero_mul (isBigO_refl (fun ε : ℝ ↦ ε ^ (p + 1 / 2)) _) hb).congr' ?_
    EventuallyEq.rfl).trans hr
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← mul_assoc, ← rpow_add hε]; congr 2; ring

private lemma integral_gaussKernel_lin2 {lam uStar ε : ℝ} (f1 f2 : ℝ → ℝ) (c1 c2 : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hm1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ))))
    (hm2 : AEStronglyMeasurable f2 (volume.restrict (Ioi (0 : ℝ))))
    (hp1 : IsPolyBoundedOnIoi f1 uStar) (hp2 : IsPolyBoundedOnIoi f2 uStar) :
    c1 * (∫ u in Ioi (0 : ℝ), f1 u * gaussKernel lam uStar ε u) +
        c2 * (∫ u in Ioi (0 : ℝ), f2 u * gaussKernel lam uStar ε u) =
      ∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u) * gaussKernel lam uStar ε u := by
  have h1 : IntegrableOn (fun u ↦ f1 u * gaussKernel lam uStar ε u) (Ioi 0) :=
    integrableOn_mul_gaussKernel_Ioi hlam hε hm1 hp1
  have h2 : IntegrableOn (fun u ↦ f2 u * gaussKernel lam uStar ε u) (Ioi 0) :=
    integrableOn_mul_gaussKernel_Ioi hlam hε hm2 hp2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul c1) (h2.const_mul c2)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

private lemma integral_gaussKernel_lin3 {lam uStar ε : ℝ} (f1 f2 f3 : ℝ → ℝ) (c1 c2 c3 : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hm1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ))))
    (hm2 : AEStronglyMeasurable f2 (volume.restrict (Ioi (0 : ℝ))))
    (hm3 : AEStronglyMeasurable f3 (volume.restrict (Ioi (0 : ℝ))))
    (hp1 : IsPolyBoundedOnIoi f1 uStar) (hp2 : IsPolyBoundedOnIoi f2 uStar)
    (hp3 : IsPolyBoundedOnIoi f3 uStar) :
    c1 * (∫ u in Ioi (0 : ℝ), f1 u * gaussKernel lam uStar ε u) +
        c2 * (∫ u in Ioi (0 : ℝ), f2 u * gaussKernel lam uStar ε u) +
        c3 * (∫ u in Ioi (0 : ℝ), f3 u * gaussKernel lam uStar ε u) =
      ∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u + c3 * f3 u) * gaussKernel lam uStar ε u := by
  rw [integral_gaussKernel_lin2 f1 f2 c1 c2 hlam hε hm1 hm2 hp1 hp2,
    ← one_mul (∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u) * gaussKernel lam uStar ε u),
    integral_gaussKernel_lin2 (fun u ↦ c1 * f1 u + c2 * f2 u) f3 1 c3 hlam hε
      ((hm1.const_mul c1).add (hm2.const_mul c2)) hm3
      ((hp1.const_mul c1).add (hp2.const_mul c2)) hp3]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

private lemma integral_gaussKernel_lin4 {lam uStar ε : ℝ} (f1 f2 f3 f4 : ℝ → ℝ) (c1 c2 c3 c4 : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hm1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ))))
    (hm2 : AEStronglyMeasurable f2 (volume.restrict (Ioi (0 : ℝ))))
    (hm3 : AEStronglyMeasurable f3 (volume.restrict (Ioi (0 : ℝ))))
    (hm4 : AEStronglyMeasurable f4 (volume.restrict (Ioi (0 : ℝ))))
    (hp1 : IsPolyBoundedOnIoi f1 uStar) (hp2 : IsPolyBoundedOnIoi f2 uStar)
    (hp3 : IsPolyBoundedOnIoi f3 uStar) (hp4 : IsPolyBoundedOnIoi f4 uStar) :
    c1 * (∫ u in Ioi (0 : ℝ), f1 u * gaussKernel lam uStar ε u) +
        c2 * (∫ u in Ioi (0 : ℝ), f2 u * gaussKernel lam uStar ε u) +
        c3 * (∫ u in Ioi (0 : ℝ), f3 u * gaussKernel lam uStar ε u) +
        c4 * (∫ u in Ioi (0 : ℝ), f4 u * gaussKernel lam uStar ε u) =
      ∫ u in Ioi (0 : ℝ),
        (c1 * f1 u + c2 * f2 u + c3 * f3 u + c4 * f4 u) * gaussKernel lam uStar ε u := by
  rw [integral_gaussKernel_lin3 f1 f2 f3 c1 c2 c3 hlam hε hm1 hm2 hm3 hp1 hp2 hp3,
    ← one_mul (∫ u in Ioi (0 : ℝ),
      (c1 * f1 u + c2 * f2 u + c3 * f3 u) * gaussKernel lam uStar ε u),
    integral_gaussKernel_lin2 (fun u ↦ c1 * f1 u + c2 * f2 u + c3 * f3 u) f4 1 c4 hlam hε
      (((hm1.const_mul c1).add (hm2.const_mul c2)).add (hm3.const_mul c3)) hm4
      (((hp1.const_mul c1).add (hp2.const_mul c2)).add (hp3.const_mul c3)) hp4]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

private lemma reg_of_contDiffAt_one {f : ℝ → ℝ} (hf : ∀ u ≥ 0, ContDiffAt ℝ 1 f u) :
    (∀ u ≥ 0, HasDerivAt f (deriv f u) u) ∧
      AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
      AEStronglyMeasurable (deriv f) (volume.restrict (Ioi (0 : ℝ))) :=
  ⟨fun u hu ↦ ((hf u hu).differentiableAt one_ne_zero).hasDerivAt,
    ContinuousOn.aestronglyMeasurable
      (fun u (hu : 0 < u) ↦ (hf u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi,
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
      have h0 : ContDiffAt ℝ 0 (deriv f) u := by
        simpa only [iteratedDeriv_one] using (hf u hu.le).derivWithin (m := 0) (by norm_num)
      exact h0.continuousAt.continuousWithinAt) measurableSet_Ioi⟩

private lemma ibp_mul_gaussKernel {lam uStar ε : ℝ} {A A' W W' : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε)
    (hA : ∀ u ≥ 0, HasDerivAt A (A' u) u) (hW : ∀ u ≥ 0, HasDerivAt W (W' u) u)
    (hA_m : AEStronglyMeasurable A (volume.restrict (Ioi (0 : ℝ))))
    (hA'_m : AEStronglyMeasurable A' (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : AEStronglyMeasurable W (volume.restrict (Ioi (0 : ℝ))))
    (hW'_m : AEStronglyMeasurable W' (volume.restrict (Ioi (0 : ℝ))))
    (hA_p : IsPolyBoundedOnIoi A uStar) (hA'_p : IsPolyBoundedOnIoi A' uStar)
    (hW_p : IsPolyBoundedOnIoi W uStar) (hW'_p : IsPolyBoundedOnIoi W' uStar) :
    (∫ u in Ioi (0 : ℝ), deriv (fun v ↦ A v * gaussKernel lam uStar ε v) u * W u) =
      -(A 0 * gaussKernel lam uStar ε 0) * W 0 -
        ∫ u in Ioi (0 : ℝ), (A u * gaussKernel lam uStar ε u) * W' u := by
  let F : ℝ → ℝ := fun v ↦ A v * gaussKernel lam uStar ε v
  have hF : ∀ u ≥ 0, HasDerivAt F
      ((A' u - (lam / ε) * (u - uStar) * A u) * gaussKernel lam uStar ε u) u :=
    fun u hu ↦ ((hA u hu).fun_mul (hasDerivAt_gaussKernel lam uStar ε u)).congr_deriv (by ring)
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hint1 : IntegrableOn (fun u ↦ deriv F u * W u) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hA'_m.sub ((hsub_m.const_mul (lam / ε)).mul hA_m)).mul hW_m)
      ((hA'_p.sub ((hsub_p.const_mul (lam / ε)).mul hA_p)).mul hW_p)).congr_fun
      (fun u hu ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [(hF u hu.le).deriv]; ring)
      measurableSet_Ioi
  have hint2 : IntegrableOn (fun u ↦ F u * W' u) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε (hA_m.mul hW'_m) (hA_p.mul hW'_p)).congr_fun
      (fun u _ ↦ by dsimp only [F, Pi.mul_apply]; ring) measurableSet_Ioi
  have htop : Tendsto (fun u ↦ F u * W u) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε (hA_p.mul hW_p)).congr'
      (Eventually.of_forall fun u ↦ by dsimp only [F]; ring)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hF 0 le_rfl).differentiableAt.continuousAt.continuousWithinAt.mul
      (hW 0 le_rfl).differentiableAt.continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hF u hu.le).differentiableAt.hasDerivAt).fun_mul (hW u hu.le))
    (hint1.fun_add hint2) htop
  rw [integral_add hint1 hint2, Pi.mul_apply] at hFTC; linarith

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {uStar : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ)) f uStar) : ContDiffAt ℝ (n : ℕ) (deriv f) uStar := by
  simpa only [iteratedDeriv_one] using hf.derivWithin (m := (n : ℕ)) (by norm_cast)

private lemma contDiffAt_sub_const_fun (uStar : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun u : ℝ ↦ u - uStar) uStar := (contDiff_id.sub contDiff_const).contDiffAt

private lemma iteratedDeriv_two_mul {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 2 f uStar) (hg : ContDiffAt ℝ 2 g uStar) :
    iteratedDeriv 2 (fun u ↦ f u * g u) uStar = iteratedDeriv 2 f uStar * g uStar +
      2 * deriv f uStar * deriv g uStar + f uStar * iteratedDeriv 2 g uStar := by
  have h := iteratedDeriv_fun_mul (n := 2) hf hg
  change iteratedDeriv 2 (fun u ↦ f u * g u) uStar = _ at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl, iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma iteratedDeriv_four_mul {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 4 f uStar) (hg : ContDiffAt ℝ 4 g uStar) :
    iteratedDeriv 4 (fun u ↦ f u * g u) uStar =
      iteratedDeriv 4 f uStar * g uStar + 4 * iteratedDeriv 3 f uStar * deriv g uStar +
        6 * iteratedDeriv 2 f uStar * iteratedDeriv 2 g uStar +
        4 * deriv f uStar * iteratedDeriv 3 g uStar + f uStar * iteratedDeriv 4 g uStar := by
  have h := iteratedDeriv_fun_mul (n := 4) hf hg
  change iteratedDeriv 4 (fun u ↦ f u * g u) uStar = _ at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, hc2, hc3, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show (4 - 1 : ℕ) = 3 from rfl,
    show (4 - 2 : ℕ) = 2 from rfl, show (4 - 3 : ℕ) = 1 from rfl,
    iteratedDeriv_zero, iteratedDeriv_one]; ring

private lemma iteratedDeriv_two_sub_mul {g : ℝ → ℝ} {uStar : ℝ} (hg : ContDiffAt ℝ 2 g uStar) :
    iteratedDeriv 2 (fun u ↦ (u - uStar) * g u) uStar = 2 * deriv g uStar := by
  have hd1 : deriv (fun u : ℝ ↦ u - uStar) = fun _ ↦ 1 :=
    funext fun u ↦ by rw [deriv_sub_const, deriv_id'']
  rw [iteratedDeriv_two_mul (contDiffAt_sub_const_fun uStar 2) hg,
    show deriv (fun u : ℝ ↦ u - uStar) uStar = 1 by rw [hd1],
    show iteratedDeriv 2 (fun u : ℝ ↦ u - uStar) uStar = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const], sub_self]; ring

private lemma iteratedDeriv_succ_deriv_sub_const {W : ℝ → ℝ} (c : ℝ) {uStar : ℝ} (m : ℕ)
    (hW : ContDiffAt ℝ ((m + 2 : ℕ)) W uStar) :
    iteratedDeriv (m + 1) (fun u ↦ deriv W u - c) uStar = iteratedDeriv (m + 2) W uStar := by
  rw [iteratedDeriv_fun_sub (contDiffAt_deriv_of_succ hW) contDiffAt_const, iteratedDeriv_const,
    ite_eq_right_iff.mpr (Nat.succ_ne_zero m).elim, sub_zero, ← iteratedDeriv_succ']

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (u : ℝ) :
    deriv (deriv f) u = iteratedDeriv 2 f u := by rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_sub_sq (uStar : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ (u - uStar) ^ 2) uStar = 2 ∧
      iteratedDeriv 4 (fun u : ℝ ↦ (u - uStar) ^ 2) uStar = 0 := by
  have hd1 : deriv (fun u : ℝ ↦ (u - uStar) ^ 2) = fun u ↦ 2 * (u - uStar) := funext fun u ↦ by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id' u).sub_const uStar).fun_pow 2).deriv
  have hd2 : deriv (fun u : ℝ ↦ 2 * (u - uStar)) = fun _ ↦ 2 := funext fun u ↦ by
    simpa only [mul_one] using (((hasDerivAt_id' u).sub_const uStar).const_mul 2).deriv
  exact ⟨by rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2],
    by rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const]; simp⟩

private lemma laplace_wkbjEta_mul_twoTerm {q0 q1 G0 G1 : ℝ → ℝ} {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hG0_cd : ContDiffAt ℝ 4 G0 uStar) (hG1_cd : ContDiffAt ℝ 2 G1 uStar)
    (hq0_m : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_m : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hG0_m : AEStronglyMeasurable G0 (volume.restrict (Ioi (0 : ℝ))))
    (hG1_m : AEStronglyMeasurable G1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_p : IsPolyBoundedOnIoi q0 uStar) (hq1_p : IsPolyBoundedOnIoi q1 uStar)
    (hG0_p : IsPolyBoundedOnIoi G0 uStar) (hG1_p : IsPolyBoundedOnIoi G1 uStar)
    (hq0_0 : q0 uStar = 0) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ),
        wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u * (G0 u + ε * G1 u)) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 (fun u ↦ q0 u * G0 u) uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * (q1 uStar * G0 uStar))) =O[𝓝[>] (0 : ℝ)] id := by
  let ϕ₀ : ℝ → ℝ := fun u ↦ q0 u * G0 u
  let ϕ₁ : ℝ → ℝ := fun u ↦ q1 u * G0 u + q0 u * G1 u
  have hϕ₀_m := hq0_m.mul hG0_m; have hϕ₁_m := (hq1_m.mul hG0_m).add (hq0_m.mul hG1_m)
  have hϕ₀_p := hq0_p.mul hG0_p; have hϕ₁_p := (hq1_p.mul hG0_p).add (hq0_p.mul hG1_p)
  have hlap := laplace_Ioi_rpow_neg_three_halves (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) hlam huStar
    (hq0_cd.mul hG0_cd) ((hq1_cd.mul (hG0_cd.of_le (by norm_num))).add
      ((hq0_cd.of_le (by norm_num)).mul hG1_cd)) hϕ₀_m hϕ₁_m hϕ₀_p hϕ₁_p (by simp [ϕ₀, hq0_0])
  have hrem := isBigO_id_rpow_mul_integral_gaussKernel hlam huStar (le_refl (1 / 2))
    (hq1_cd.mul hG1_cd) (hq1_m.mul hG1_m) (hq1_p.mul hG1_p)
  refine (hlap.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrpow : ε ^ (-(3 / 2 : ℝ)) * ε ^ 2 = ε ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast ε 2, ← rpow_add hε]; congr 1; norm_num
  have hsplit : (∫ u in Ioi (0 : ℝ),
      wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u * (G0 u + ε * G1 u)) =
      ε ^ (-(3 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) +
      ε ^ (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), (q1 u * G1 u) * gaussKernel lam uStar ε u := by
    rw [integral_gaussKernel_lin2 (fun u ↦ ϕ₀ u + ε * ϕ₁ u) (fun u ↦ q1 u * G1 u) _ _ hlam hε
      (hϕ₀_m.add (hϕ₁_m.const_mul ε)) (hq1_m.mul hG1_m)
      (hϕ₀_p.add (hϕ₁_p.const_mul ε)) (hq1_p.mul hG1_p)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [wkbjEta_apply, ϕ₀, ϕ₁]
    linear_combination (q1 u * G1 u * gaussKernel lam uStar ε u) * hrpow
  change _ + _ = _ - _; rw [hsplit, show ϕ₁ uStar = q1 uStar * G0 uStar by simp [ϕ₁, hq0_0]]; ring

/-! ### Part 4: Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace Asymptotics for $I_0, \dots, I_5$ -/

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_0$. -/
theorem ampInt0_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt0 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp) =O[𝓝[>] (0 : ℝ)] id := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden1 : 0 < D0Jet 0 * k ^ 2 + lam := by positivity
  have hden2 : 0 < D0Jet 0 * k ^ 2 + 2 * lam := by positivity
  have hbase := laplace_wkbjEta_mul_twoTerm hlam huStar hq0_cd hq1_cd hW0_cd hW1_cd
    hq0_meas hq1_meas hW0_meas hW1_meas hq0_poly hq1_poly hW0_poly hW1_poly hq0_0
  have hval : Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * W0 u) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * W0 uStar) =
      ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) (hW0_cd.of_le (by norm_num)),
      hq0_0, hq0_1, hq0_2, hq1_0, hW0_0, hW0_1, sqrt_two_pi_div_lam_eq' hlam,
      show Real.sqrt (2 * Real.pi / lam ^ 3) *
          ((2 * qCoeff D0Jet k lam rhoStar gp 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 0 +
            2 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
            0 * iteratedDeriv 2 W0 uStar) / 2) + Real.sqrt (2 * Real.pi / lam ^ 3) * lam *
            (qCoeff D0Jet k lam rhoStar gp 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 0) =
        Real.sqrt (2 * Real.pi / lam ^ 3) *
          ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
            wCoeff D0Jet k lam alpha0 uStar 0 0 +
            qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 1) by ring,
      qCoeff_golden_identity D0Jet rhoStar gp hD0.ne' hk hden2.ne', qCoeff_zero_one,
      wCoeff_zero_zero, wCoeff_zero_one_closed D0Jet lam alpha0 uStar hD0.ne' hk, ampInt0Lead_def]
    field_simp [hD0.ne', hk, hden1.ne']
    linear_combination alpha0 * rhoStar * gp *
      (D0Jet 0 ^ 2 * k ^ 2 - (2 * D0Jet 0 * k ^ 2 + lam) * uStar * D0Jet 1) *
      sqrt_two_pi_div_lam_mul_inv' hlam
  exact hbase.congr' (Eventually.of_forall fun ε ↦ by dsimp only; rw [ampInt0_def, hval])
    EventuallyEq.rfl

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for $d(u^*) = 0$
and $d'(u^*) = d_*'$. -/
theorem ampInt1_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hd_cd : ContDiffAt ℝ 4 d uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hd_0 : d uStar = 0) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt1Lead (D0Jet 0) k lam alpha0 rhoStar uStar gp dStar') =O[𝓝[>] (0 : ℝ)] id := by
  have hbase := laplace_wkbjEta_mul_twoTerm (G0 := fun u ↦ d u * W0 u) (G1 := fun u ↦ d u * W1 u)
    hlam huStar hq0_cd hq1_cd (hd_cd.mul hW0_cd) ((hd_cd.of_le (by norm_num)).mul hW1_cd)
    hq0_meas hq1_meas (hd_meas.mul hW0_meas) (hd_meas.mul hW1_meas)
    hq0_poly hq1_poly (hd_poly.mul hW0_poly) (hd_poly.mul hW1_poly) hq0_0
  have hd_dW : deriv (fun u ↦ d u * W0 u) uStar = dStar' * wCoeff D0Jet k lam alpha0 uStar 0 0 := by
    rw [((hd_cd.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hW0_cd.differentiableAt (by norm_num)).hasDerivAt).deriv, hd_0, hd_1, hW0_0]; ring
  have hval : Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * (d u * W0 u)) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * (d uStar * W0 uStar)) =
      ampInt1Lead (D0Jet 0) k lam alpha0 rhoStar uStar gp dStar' := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) ((hd_cd.mul hW0_cd).of_le (by norm_num)),
      hq0_0, hq0_1, hd_0, hd_dW, qCoeff_zero_one, wCoeff_zero_zero, ampInt1Lead_def,
      show alpha0 * rhoStar * uStar * gp * dStar' / (D0Jet 0 * k ^ 2 * (D0Jet 0 * k ^ 2 + lam)) =
        (rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)) * (alpha0 * uStar * dStar' / (D0Jet 0 * k ^ 2)) by
        rw [div_mul_div_comm]; congr 1 <;> ring]
    linear_combination (rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)) *
      (alpha0 * uStar * dStar' / (D0Jet 0 * k ^ 2)) * sqrt_two_pi_div_lam_mul_inv' hlam
  refine hbase.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [ampInt1_def, hval]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

/-- General $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for arbitrary
$d(u^*) = d_*$ and $d'(u^*) = d_*'$. -/
theorem ampInt1_gen_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hd_cd : ContDiffAt ℝ 4 d uStar) (hq0_cd : ContDiffAt ℝ 4 q0 uStar)
    (hq1_cd : ContDiffAt ℝ 2 q1 uStar) (hW0_cd : ContDiffAt ℝ 4 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hd_0 : d uStar = dStar) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt1LeadGen (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp dStar dStar')
        =O[𝓝[>] (0 : ℝ)] id := by
  have hb1 := ampInt1_isBigO (d := fun u ↦ d u - dStar) hlam huStar (hd_cd.sub contDiffAt_const)
    hq0_cd hq1_cd hW0_cd hW1_cd (hd_meas.sub aestronglyMeasurable_const) hq0_meas hq1_meas
    hW0_meas hW1_meas (hd_poly.sub (IsPolyBoundedOnIoi.const dStar uStar)) hq0_poly hq1_poly
    hW0_poly hW1_poly (by simp [hd_0]) (by rw [deriv_sub_const, hd_1]) hq0_0 hq0_1 hW0_0
  have hb0 := (ampInt0_isBigO hlam huStar hD0 hk hq0_cd hq1_cd hW0_cd hW1_cd hq0_meas hq1_meas
    hW0_meas hW1_meas hq0_poly hq1_poly hW0_poly hW1_poly hq0_0 hq0_1 hq0_2 hq1_0 hW0_0
    hW0_1).const_mul_left dStar
  refine (hb1.add hb0).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let ηε := wkbjEta lam uStar ε (fun v ↦ q0 v + ε * q1 v); let Wε : ℝ → ℝ := fun u ↦ W0 u + ε * W1 u
  let g0 : ℝ → ℝ := fun u ↦ ε ^ (-(3 / 2 : ℝ)) * (q0 u + ε * q1 u) * (W0 u + ε * W1 u)
  have hg0_m := ((hq0_meas.add (hq1_meas.const_mul ε)).const_mul (ε ^ (-(3 / 2 : ℝ)))).mul
    (hW0_meas.add (hW1_meas.const_mul ε))
  have hg0_p := ((hq0_poly.add (hq1_poly.const_mul ε)).const_mul (ε ^ (-(3 / 2 : ℝ)))).mul
    (hW0_poly.add (hW1_poly.const_mul ε))
  have hsplit : ampInt1 d ηε Wε = ampInt1 (fun u ↦ d u - dStar) ηε Wε + dStar * ampInt0 ηε Wε := by
    rw [ampInt1_def, ampInt1_def, ampInt0_def,
      setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ show (d u - dStar) * ηε u * Wε u =
        ((d u - dStar) * g0 u) * gaussKernel lam uStar ε u by
        dsimp only [ηε, Wε, g0]; rw [wkbjEta_apply]; ring),
      setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ show ηε u * Wε u =
        g0 u * gaussKernel lam uStar ε u by dsimp only [ηε, Wε, g0]; rw [wkbjEta_apply]; ring),
      ← one_mul (∫ u in Ioi (0 : ℝ), ((d u - dStar) * g0 u) * gaussKernel lam uStar ε u),
      integral_gaussKernel_lin2 (fun u ↦ (d u - dStar) * g0 u) g0 1 dStar hlam hε
        ((hd_meas.sub aestronglyMeasurable_const).mul hg0_m) hg0_m
        ((hd_poly.sub (IsPolyBoundedOnIoi.const dStar uStar)).mul hg0_p) hg0_p]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [ηε, Wε, g0]; rw [wkbjEta_apply]; ring
  change _ + dStar * _ = ampInt1 d ηε Wε - _; rw [hsplit, ampInt1LeadGen_def]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_2$. -/
theorem ampInt2_isBigO {D0Jet : ℕ → ℝ} {W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt2 (steadyDensityLead rhoStar lam uStar ε) (fun u ↦ W0 u + ε * W1 u) -
      ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar) =O[𝓝[>] (0 : ℝ)] id := by
  let ϕ₀ : ℝ → ℝ := fun u ↦ (u - uStar) * W0 u; let ϕ₁ : ℝ → ℝ := fun u ↦ (u - uStar) * W1 u
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  let C : ℝ := -rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))
  have hlap := (laplace_Ioi_rpow_neg_three_halves (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) hlam huStar
    ((contDiffAt_sub_const_fun uStar 4).mul hW0_cd) ((contDiffAt_sub_const_fun uStar 2).mul hW1_cd)
    (hsub_m.mul hW0_meas) (hsub_m.mul hW1_meas)
    (hsub_p.mul hW0_poly) (hsub_p.mul hW1_poly) (by simp [ϕ₀])).const_mul_left C
  have hval : C * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar) =
      ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar := by
    rw [iteratedDeriv_two_sub_mul (hW0_cd.of_le (by norm_num)), hW0_1,
      show ϕ₁ uStar = 0 by simp [ϕ₁], mul_zero, add_zero,
      wCoeff_zero_one_closed D0Jet lam alpha0 uStar hD0 hk, ampInt2Lead_def]; dsimp only [C]
    linear_combination (alpha0 * rhoStar * (uStar * (D0Jet 1 / D0Jet 0) - 1) /
      (D0Jet 0 * k ^ 2 + lam)) * sqrt_two_pi_div_lam_mul_inv' hlam
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint : ampInt2 (steadyDensityLead rhoStar lam uStar ε) (fun u ↦ W0 u + ε * W1 u) =
      C * (ε ^ (-(3 / 2 : ℝ)) *
        ∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) := by
    rw [ampInt2_def, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [deriv_steadyDensityLead rhoStar hlam hε uStar u]; dsimp only [C, ϕ₀, ϕ₁]; ring
  change C * _ = ampInt2 _ _ - _; rw [hint, ← hval]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_3$ via IBP. -/
theorem ampInt3_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 q0 u) (hq1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 q1 u)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq0'_poly : IsPolyBoundedOnIoi (deriv q0) uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hq1'_poly : IsPolyBoundedOnIoi (deriv q1) uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 W0 uStar) (hW1_cd : ContDiffAt ℝ 3 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2) :
    (fun ε ↦ ampInt3 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hq0_hd, hq0_m, hq0'_m⟩ := reg_of_contDiffAt_one hq0_c1
  obtain ⟨hq1_hd, hq1_m, hq1'_m⟩ := reg_of_contDiffAt_one hq1_c1
  obtain ⟨hW0_hd, hW0_m, hW0'_m⟩ := reg_of_contDiffAt_one hW0_c1
  obtain ⟨hW1_hd, hW1_m, hW1'_m⟩ := reg_of_contDiffAt_one hW1_c1
  have hW0'_cd : ContDiffAt ℝ 4 (deriv W0) uStar := contDiffAt_deriv_of_succ hW0_cd
  have hbase := (laplace_wkbjEta_mul_twoTerm hlam huStar hq0_cd hq1_cd hW0'_cd
    (contDiffAt_deriv_of_succ hW1_cd) hq0_m hq1_m hW0'_m hW1'_m hq0_poly hq1_poly
    hW0'_poly hW1'_poly hq0_0).neg_left
  have hbdy := (isExpSmall_mul_of_isBigO_rpow
    (isBigO_rpow_zero_mul (isBigO_rpow_zero_lin (q0 0) (q1 0))
      (isBigO_rpow_zero_lin (W0 0) (W1 0))).neg_left
    ((isExpSmall_gaussKernel_zero' hlam huStar).mul_rpow (-(3 / 2 : ℝ)))).isBigO_id
  have hval : -(Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * deriv W0 u) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * deriv W0 uStar)) =
      ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      deriv_deriv_eq_iteratedDeriv_two, hq0_0, hq0_1, hq0_2, hq1_0, hW0_1, hW0_2,
      ampInt3Lead_def, sqrt_two_pi_div_lam_eq' hlam]; field_simp [hlam.ne']; ring
  refine (hbdy.add hbase).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let p3 := -(3 / 2 : ℝ)
  have hibp := ibp_mul_gaussKernel (A := fun u ↦ ε ^ p3 * (q0 u + ε * q1 u))
    (A' := fun u ↦ ε ^ p3 * (deriv q0 u + ε * deriv q1 u))
    (W := fun u ↦ W0 u + ε * W1 u) (W' := fun u ↦ deriv W0 u + ε * deriv W1 u) hlam hε
    (fun u hu ↦ ((hq0_hd u hu).fun_add ((hq1_hd u hu).const_mul ε)).const_mul _)
    (fun u hu ↦ (hW0_hd u hu).fun_add ((hW1_hd u hu).const_mul ε))
    ((hq0_m.add (hq1_m.const_mul ε)).const_mul _) ((hq0'_m.add (hq1'_m.const_mul ε)).const_mul _)
    (hW0_m.add (hW1_m.const_mul ε)) (hW0'_m.add (hW1'_m.const_mul ε))
    ((hq0_poly.add (hq1_poly.const_mul ε)).const_mul _)
    ((hq0'_poly.add (hq1'_poly.const_mul ε)).const_mul _)
    (hW0_poly.add (hW1_poly.const_mul ε)) (hW0'_poly.add (hW1'_poly.const_mul ε))
  have hamp3 : ampInt3 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) =
      -(ε ^ p3 * (q0 0 + ε * q1 0) * gaussKernel lam uStar ε 0) * (W0 0 + ε * W1 0) -
        ∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (fun v ↦ q0 v + ε * q1 v) u *
          (deriv W0 u + ε * deriv W1 u) := by
    rw [ampInt3_def, show deriv (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) =
      deriv (fun v ↦ (ε ^ p3 * (q0 v + ε * q1 v)) * gaussKernel lam uStar ε v) by
      rw [funext (wkbjEta_def lam uStar ε _)], hibp]; rfl
  change -((q0 0 + ε * q1 0) * (W0 0 + ε * W1 0)) * (ε ^ p3 * gaussKernel lam uStar ε 0) + -_ =
    ampInt3 _ _ - _
  rw [hamp3, ← hval]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_4$ for `wkbjEta20`
with zero-mass constant `exactRBar` and $c_{20}(\varepsilon) = c_{20,0} + \mathcal{O}(\varepsilon)$.
-/
theorem ampInt4_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 c20 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c20_0 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : (fun ε ↦ c20 ε - c20_0) =O[𝓝[>] (0 : ℝ)] id)
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq0_cd : ContDiffAt ℝ 5 q0 uStar) (hq1_cd : ContDiffAt ℝ 3 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 7 W0 uStar) (hW1_cd : ContDiffAt ℝ 5 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt4 (wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε)
          (exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (fun u ↦ q0 u + ε * q1 u))
          (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20_0) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hW0_hd, hW0_m, hW0'_m⟩ := reg_of_contDiffAt_one hW0_c1
  obtain ⟨hW1_hd, hW1_m, hW1'_m⟩ := reg_of_contDiffAt_one hW1_c1
  have hc20_0 := isBigO_rpow_zero_of_sub_id hc20
  let qFam : ℝ → ℝ → ℝ := fun ε u ↦ q0 u + ε * q1 u
  let rBar : ℝ → ℝ := fun ε ↦ exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (qFam ε)
  have hrBar_bigO := exactRBar_mul_eps_isBigO rhoStar gp gpp hlam huStar hc20_0 hq0_cont hq1_cont
    hq0_poly hq1_poly (hq0_cd.of_le (by norm_num)) (hq1_cd.of_le (by norm_num))
  let Z0 : ℝ → ℝ := fun u ↦ deriv W0 u - deriv W0 uStar
  let Z1 : ℝ → ℝ := fun u ↦ deriv W1 u - deriv W1 uStar
  have hZ0_cd : ContDiffAt ℝ 6 Z0 uStar := (contDiffAt_deriv_of_succ hW0_cd).sub contDiffAt_const
  have hZ1_cd : ContDiffAt ℝ 4 Z1 uStar := (contDiffAt_deriv_of_succ hW1_cd).sub contDiffAt_const
  have hZ0_m : AEStronglyMeasurable Z0 (volume.restrict (Ioi (0 : ℝ))) :=
    hW0'_m.sub aestronglyMeasurable_const
  have hZ1_m : AEStronglyMeasurable Z1 (volume.restrict (Ioi (0 : ℝ))) :=
    hW1'_m.sub aestronglyMeasurable_const
  have hZ0_p : IsPolyBoundedOnIoi Z0 uStar := hW0'_poly.sub (IsPolyBoundedOnIoi.const _ uStar)
  have hZ1_p : IsPolyBoundedOnIoi Z1 uStar := hW1'_poly.sub (IsPolyBoundedOnIoi.const _ uStar)
  have hZ0_1 : deriv Z0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [← iteratedDeriv_one, iteratedDeriv_succ_deriv_sub_const _ 0 (hW0_cd.of_le (by norm_num)),
      hW0_2]
  have hZ0_2 : iteratedDeriv 2 Z0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [iteratedDeriv_succ_deriv_sub_const _ 1 (hW0_cd.of_le (by norm_num)), hW0_3]
  let α₀ : ℝ → ℝ := fun u ↦ (u - uStar) * Z0 u; let α₁ : ℝ → ℝ := fun u ↦ (u - uStar) * Z1 u
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hα₀_2 : iteratedDeriv 2 α₀ uStar = 4 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [iteratedDeriv_two_sub_mul (hZ0_cd.of_le (by norm_num)), hZ0_1]; ring
  have hcA : (fun ε ↦ (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) -
      (c20_0 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi))) =O[𝓝[>] (0 : ℝ)] id :=
    (hc20.const_mul_left (gp * rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  have hPA := isBigO_id_mul_of_sub hcA (laplace_Ioi_rpow_neg_three_halves (ϕ₀ := α₀) (ϕ₁ := α₁)
    hlam huStar ((contDiffAt_sub_const_fun uStar 4).mul (hZ0_cd.of_le (by norm_num)))
    ((contDiffAt_sub_const_fun uStar 2).mul (hZ1_cd.of_le (by norm_num)))
    (hsub_m.mul hZ0_m) (hsub_m.mul hZ1_m) (hsub_p.mul hZ0_p) (hsub_p.mul hZ1_p) (by simp [α₀]))
  let Q0 := antiderivFrom uStar q0; let Q1 := antiderivFrom uStar q1
  have hQ0_cd : ContDiffAt ℝ 6 Q0 uStar := contDiffAt_antiderivFrom uStar hq0_cont hq0_cd
  have hQ1_cd : ContDiffAt ℝ 4 Q1 uStar := contDiffAt_antiderivFrom uStar hq1_cont hq1_cd
  have hQ0_m : AEStronglyMeasurable Q0 (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_antiderivFrom uStar hq0_cont).aestronglyMeasurable
  have hQ1_m : AEStronglyMeasurable Q1 (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_antiderivFrom uStar hq1_cont).aestronglyMeasurable
  have hQ0_p := isPolyBoundedOnIoi_antiderivFrom uStar hq0_cont hq0_poly
  have hQ1_p := isPolyBoundedOnIoi_antiderivFrom uStar hq1_cont hq1_poly
  let β₀ : ℝ → ℝ := fun u ↦ Q0 u * Z0 u
  let β₁ : ℝ → ℝ := fun u ↦ Q1 u * Z0 u + Q0 u * Z1 u
  let β₂ : ℝ → ℝ := fun u ↦ Q1 u * Z1 u
  have hβ₀_m := hQ0_m.mul hZ0_m; have hβ₁_m := (hQ1_m.mul hZ0_m).add (hQ0_m.mul hZ1_m)
  have hβ₂_m := hQ1_m.mul hZ1_m; have hβ₀_p := hQ0_p.mul hZ0_p
  have hβ₁_p := (hQ1_p.mul hZ0_p).add (hQ0_p.mul hZ1_p); have hβ₂_p := hQ1_p.mul hZ1_p
  have hQ0_0 : Q0 uStar = 0 := antiderivFrom_self uStar q0
  have hQ1_0 : Q1 uStar = 0 := antiderivFrom_self uStar q1
  have hQ0_1 : deriv Q0 uStar = 0 := by rw [deriv_antiderivFrom uStar hq0_cont, hq0_0]
  have hβ₀_2 : iteratedDeriv 2 β₀ uStar = 0 := by
    rw [iteratedDeriv_two_mul (hQ0_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)),
      hQ0_0, hQ0_1, show Z0 uStar = 0 by simp [Z0]]; ring
  have hβ₀_4 : iteratedDeriv 4 β₀ uStar =
      16 * qCoeff D0Jet k lam rhoStar gp 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        36 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [iteratedDeriv_four_mul (hQ0_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)), hQ0_0,
      hQ0_1, show iteratedDeriv 2 Q0 uStar = _ by
        rw [iteratedDeriv_succ_antiderivFrom uStar hq0_cont 1 uStar, iteratedDeriv_one, hq0_1],
      show iteratedDeriv 3 Q0 uStar = _ by
        rw [iteratedDeriv_succ_antiderivFrom uStar hq0_cont 2 uStar, hq0_2],
      show Z0 uStar = 0 by simp [Z0], hZ0_1, hZ0_2]; ring
  have hβ₁_2 : iteratedDeriv 2 β₁ uStar =
      4 * qCoeff D0Jet k lam rhoStar gp 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    change iteratedDeriv 2 (fun u ↦ Q1 u * Z0 u + Q0 u * Z1 u) uStar = _
    rw [iteratedDeriv_fun_add ((hQ1_cd.of_le (by norm_num)).mul (hZ0_cd.of_le (by norm_num)))
        ((hQ0_cd.of_le (by norm_num)).mul (hZ1_cd.of_le (by norm_num))),
      iteratedDeriv_two_mul (hQ1_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)),
      iteratedDeriv_two_mul (hQ0_cd.of_le (by norm_num)) (hZ1_cd.of_le (by norm_num)),
      hQ1_0, show deriv Q1 uStar = _ by rw [deriv_antiderivFrom uStar hq1_cont, hq1_0],
      hQ0_0, hQ0_1, show Z0 uStar = 0 by simp [Z0], show Z1 uStar = 0 by simp [Z1], hZ0_1]; ring
  have hPB := (laplace_Ioi_rpow_neg_five_halves (ϕ₀ := β₀) (ϕ₁ := β₁) (ϕ₂ := β₂) hlam huStar
    (hQ0_cd.mul hZ0_cd) ((hQ1_cd.mul (hZ0_cd.of_le (by norm_num))).add
      ((hQ0_cd.of_le (by norm_num)).mul hZ1_cd))
    ((hQ1_cd.of_le (by norm_num)).mul (hZ1_cd.of_le (by norm_num)))
    hβ₀_m hβ₁_m hβ₂_m hβ₀_p hβ₁_p hβ₂_p
    (by simp [β₀, hQ0_0]) hβ₀_2 (by simp [β₁, hQ0_0, hQ1_0])).const_mul_left (gp / 2)
  have hPC := (isBigO_id_mul_of_sub hrBar_bigO (laplace_Ioi_rpow_neg_three_halves (ϕ₀ := Z0)
    (ϕ₁ := Z1) hlam huStar (hZ0_cd.of_le (by norm_num)) (hZ1_cd.of_le (by norm_num))
    hZ0_m hZ1_m hZ0_p hZ1_p (by simp [Z0]))).const_mul_left (Real.sqrt (lam / (2 * Real.pi)))
  have hrBar_rpow : rBar =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-1 : ℝ)) :=
    (isBigO_rpow_zero_mul (isBigO_refl (fun ε : ℝ ↦ ε ^ (-1 : ℝ)) _)
      (isBigO_rpow_zero_of_sub_id hrBar_bigO)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [rpow_neg_one, inv_mul_cancel_left₀ hε.ne']) EventuallyEq.rfl
  have hbdy : (fun ε ↦ -wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (qFam ε) 0 *
      (W0 0 + ε * W1 0)) =O[𝓝[>] (0 : ℝ)] id := by
    have hW_0 := isBigO_rpow_zero_lin (W0 0) (W1 0)
    have hK0 := isExpSmall_gaussKernel_zero' hlam huStar
    have ht1 := isExpSmall_mul_of_isBigO_rpow
      ((isBigO_rpow_zero_mul ((hc20_0.const_mul_left gp).add (isBigO_rpow_zero_const (gpp / 4)))
        hW_0).const_mul_left (-(rhoStar * Real.sqrt (lam / (2 * Real.pi)) * (0 - uStar))))
      (hK0.mul_rpow (-(3 / 2 : ℝ)))
    have ht2 := isExpSmall_mul_of_isBigO_rpow
      ((isBigO_rpow_zero_mul (isBigO_rpow_zero_lin (Q0 0) (Q1 0)) hW_0).const_mul_left (-(gp / 2)))
      (hK0.mul_rpow (-(5 / 2 : ℝ)))
    have ht3 := isExpSmall_mul_of_isBigO_rpow
      ((isBigO_rpow_zero_mul hrBar_rpow hW_0).const_mul_left (-Real.sqrt (lam / (2 * Real.pi))))
      (hK0.mul_rpow (-(1 / 2 : ℝ)))
    refine ((ht1.add ht2).add ht3).isBigO_id.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs3 := sqrt_lam_div_two_pi_eps_pow' hlam hε 3
    have hs1 := sqrt_lam_div_two_pi_eps_pow' hlam hε 1
    simp only [Nat.cast_ofNat, pow_one, Nat.cast_one] at hs3 hs1; dsimp only [qFam, Q0, Q1]
    rw [wkbjEta20_def, eta20Amp_def, antiderivFrom_add uStar hq0_cont (hq1_cont.const_mul ε),
      antiderivFrom_const_mul, hs3, hs1]; ring
  have hval : -(((c20_0 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) *
        (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 α₀ uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * α₁ uStar)) +
      (gp / 2) * (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 β₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 β₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * β₂ uStar) +
      Real.sqrt (lam / (2 * Real.pi)) *
        ((-(gp / 4) * deriv q0 uStar * Real.sqrt (2 * Real.pi / lam ^ 3)) *
          (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 Z0 uStar / 2) +
            Real.sqrt (2 * Real.pi / lam) * Z1 uStar))) =
      ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20_0 := by
    have hs5 : 0 < Real.sqrt (2 * Real.pi / lam ^ 5) := Real.sqrt_pos.mpr (by positivity)
    rw [hα₀_2, show α₁ uStar = 0 by simp [α₁], hβ₀_4, hβ₁_2,
      show β₂ uStar = 0 by simp [β₂, hQ1_0], hq0_1, hZ0_2, show Z1 uStar = 0 by simp [Z1],
      ampInt4Lead_def, sqrt_lam_div_two_pi_eq_inv hlam, sqrt_two_pi_div_lam_three_eq hlam]
    field_simp [hlam.ne', hs5.ne']; ring
  refine (hbdy.sub ((hPA.add hPB).add hPC)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let η20ε := wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (qFam ε)
  let A20 := eta20Amp rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (qFam ε)
  let Wε : ℝ → ℝ := fun u ↦ W0 u + ε * W1 u
  have hqε_cont : Continuous (qFam ε) := hq0_cont.add (hq1_cont.const_mul ε)
  have hqε_p : IsPolyBoundedOnIoi (qFam ε) uStar := hq0_poly.add (hq1_poly.const_mul ε)
  let cA1 := (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3))
  let cA2 := ε ^ (-(5 / 2 : ℝ)) * (gp / 2)
  have hA20_eq : A20 = fun u ↦ cA1 * (u - uStar) + cA2 * antiderivFrom uStar (qFam ε) u +
      rBar ε * Real.sqrt (lam / (2 * Real.pi * ε)) :=
    funext (eta20Amp_def rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (qFam ε))
  have hA20_hd : ∀ u ≥ 0, HasDerivAt A20 (cA1 + cA2 * qFam ε u) u := fun u _ ↦ by
    rw [hA20_eq]; exact ((((hasDerivAt_id' u).sub_const uStar).const_mul cA1).fun_add
      ((hasDerivAt_antiderivFrom uStar hqε_cont u).const_mul cA2)).add_const _ |>.congr_deriv
      (by ring)
  have hA20_m : AEStronglyMeasurable A20 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hA20_eq]; exact (((continuous_const.mul (continuous_id.sub continuous_const)).add
      (continuous_const.mul (continuous_antiderivFrom uStar hqε_cont))).add
      continuous_const).aestronglyMeasurable
  have hA20_p : IsPolyBoundedOnIoi A20 uStar := by
    rw [hA20_eq]; exact ((hsub_p.const_mul _).add
      ((isPolyBoundedOnIoi_antiderivFrom uStar hqε_cont hqε_p).const_mul _)).add
      (IsPolyBoundedOnIoi.const _ uStar)
  have hibp : ampInt4 η20ε Wε =
      -η20ε 0 * Wε 0 - ∫ u in Ioi (0 : ℝ), η20ε u * (deriv W0 u + ε * deriv W1 u) := by
    rw [ampInt4_def, show η20ε = fun v ↦ A20 v * gaussKernel lam uStar ε v from
      funext (wkbjEta20_def rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (qFam ε))]
    exact ibp_mul_gaussKernel hlam hε hA20_hd
      (fun u hu ↦ (hW0_hd u hu).fun_add ((hW1_hd u hu).const_mul ε)) hA20_m
      (aestronglyMeasurable_const.add (hqε_cont.aestronglyMeasurable.const_mul cA2))
      (hW0_m.add (hW1_m.const_mul ε)) (hW0'_m.add (hW1'_m.const_mul ε)) hA20_p
      ((IsPolyBoundedOnIoi.const cA1 uStar).add (hqε_p.const_mul cA2))
      (hW0_poly.add (hW1_poly.const_mul ε)) (hW0'_poly.add (hW1'_poly.const_mul ε))
  have hshift : (∫ u in Ioi (0 : ℝ), η20ε u * (deriv W0 u + ε * deriv W1 u)) =
      ∫ u in Ioi (0 : ℝ), (Z0 u + ε * Z1 u) * η20ε u := by
    let cW := deriv W0 uStar + ε * deriv W1 uStar
    have hη20_int : IntegrableOn η20ε (Ioi 0) :=
      integrableOn_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) (rBar ε) hlam hε hqε_cont hqε_p
    have hintZ : IntegrableOn (fun u ↦ (Z0 u + ε * Z1 u) * η20ε u) (Ioi 0) :=
      integrableOn_mul_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) (rBar ε) hlam hε
        (hZ0_m.add (hZ1_m.const_mul ε)) (hZ0_p.add (hZ1_p.const_mul ε)) hqε_cont hqε_p
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
        η20ε u * (deriv W0 u + ε * deriv W1 u) = (Z0 u + ε * Z1 u) * η20ε u + cW * η20ε u by
        dsimp only [Z0, Z1, cW]; ring,
      integral_add hintZ (hη20_int.const_mul cW), integral_const_mul,
      integral_wkbjEta20_exactRBar_eq_zero rhoStar gp gpp (c20 ε) hlam hε hqε_cont hqε_p,
      mul_zero, add_zero]
  have hs3 := sqrt_lam_div_two_pi_eps_pow' hlam hε 3
  have hs1 := sqrt_lam_div_two_pi_eps_pow' hlam hε 1
  simp only [Nat.cast_ofNat, pow_one, Nat.cast_one] at hs3 hs1
  have hrpow1 : ε * ε ^ (-(3 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
  let kA := (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(3 / 2 : ℝ))
  let kB := (gp / 2) * ε ^ (-(5 / 2 : ℝ))
  let kC := Real.sqrt (lam / (2 * Real.pi)) * (ε * rBar ε) * ε ^ (-(3 / 2 : ℝ))
  have hsplit3 : (∫ u in Ioi (0 : ℝ), (Z0 u + ε * Z1 u) * η20ε u) =
      kA * (∫ u in Ioi (0 : ℝ), (α₀ u + ε * α₁ u) * gaussKernel lam uStar ε u) +
      kB * (∫ u in Ioi (0 : ℝ), (β₀ u + ε * β₁ u + ε ^ 2 * β₂ u) * gaussKernel lam uStar ε u) +
      kC * ∫ u in Ioi (0 : ℝ), (Z0 u + ε * Z1 u) * gaussKernel lam uStar ε u := by
    rw [integral_gaussKernel_lin3 (fun u ↦ α₀ u + ε * α₁ u)
      (fun u ↦ β₀ u + ε * β₁ u + ε ^ 2 * β₂ u) (fun u ↦ Z0 u + ε * Z1 u) kA kB kC hlam hε
      ((hsub_m.mul hZ0_m).add ((hsub_m.mul hZ1_m).const_mul ε))
      ((hβ₀_m.add (hβ₁_m.const_mul ε)).add (hβ₂_m.const_mul (ε ^ 2)))
      (hZ0_m.add (hZ1_m.const_mul ε))
      ((hsub_p.mul hZ0_p).add ((hsub_p.mul hZ1_p).const_mul ε))
      ((hβ₀_p.add (hβ₁_p.const_mul ε)).add (hβ₂_p.const_mul (ε ^ 2)))
      (hZ0_p.add (hZ1_p.const_mul ε))]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [η20ε, qFam, α₀, α₁, β₀, β₁, β₂, Q0, Q1, kA, kB, kC]
    rw [wkbjEta20_def, eta20Amp_def, antiderivFrom_add uStar hq0_cont (hq1_cont.const_mul ε),
      antiderivFrom_const_mul, hs3, hs1]
    linear_combination -(rBar ε * Real.sqrt (lam / (2 * Real.pi)) * (Z0 u + ε * Z1 u) *
      gaussKernel lam uStar ε u) * hrpow1
  change (-η20ε 0 * Wε 0) - ((_ + _) + _) = ampInt4 η20ε Wε - _
  rw [hibp, hshift, hsplit3, ← hval]; dsimp only [kA, kB, kC, rBar, qFam]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_5$ for the
three-term second-harmonic WKBJ ansatz `wkbjEta22`. -/
theorem ampInt5_isBigO {D0Jet : ℕ → ℝ} {s0 s1 s2 W0 W1 W2 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c22 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hs0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s0 u) (hs1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s1 u)
    (hs2_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s2 u) (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u)
    (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u) (hW2_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W2 u)
    (hs0_poly : IsPolyBoundedOnIoi s0 uStar) (hs0'_poly : IsPolyBoundedOnIoi (deriv s0) uStar)
    (hs1_poly : IsPolyBoundedOnIoi s1 uStar) (hs1'_poly : IsPolyBoundedOnIoi (deriv s1) uStar)
    (hs2_poly : IsPolyBoundedOnIoi s2 uStar) (hs2'_poly : IsPolyBoundedOnIoi (deriv s2) uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hW2_poly : IsPolyBoundedOnIoi W2 uStar) (hW2'_poly : IsPolyBoundedOnIoi (deriv W2) uStar)
    (hs0_cd : ContDiffAt ℝ 6 s0 uStar) (hs1_cd : ContDiffAt ℝ 4 s1 uStar)
    (hs2_cd : ContDiffAt ℝ 2 s2 uStar) (hW0_cd : ContDiffAt ℝ 7 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 5 W1 uStar) (hW2_cd : ContDiffAt ℝ 3 W2 uStar)
    (hs0_0 : s0 uStar = 0) (hs0_1 : deriv s0 uStar = 0)
    (hs0_2 : iteratedDeriv 2 s0 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2)
    (hs0_3 : iteratedDeriv 3 s0 uStar = 6 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3)
    (hs0_4 : iteratedDeriv 4 s0 uStar = 24 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4)
    (hs1_0 : s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 0)
    (hs1_1 : deriv s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 1)
    (hs1_2 : iteratedDeriv 2 s1 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 2)
    (hs2_0 : s2 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 2 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt5 (wkbjEta22 lam uStar ε (fun u ↦ s0 u + ε * s1 u + ε ^ 2 * s2 u))
        (fun u ↦ W0 u + ε * W1 u + ε ^ 2 * W2 u) -
      ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨hs0_hd, hs0_m, hs0'_m⟩ := reg_of_contDiffAt_one hs0_c1
  obtain ⟨hs1_hd, hs1_m, hs1'_m⟩ := reg_of_contDiffAt_one hs1_c1
  obtain ⟨hs2_hd, hs2_m, hs2'_m⟩ := reg_of_contDiffAt_one hs2_c1
  obtain ⟨hW0_hd, hW0_m, hW0'_m⟩ := reg_of_contDiffAt_one hW0_c1
  obtain ⟨hW1_hd, hW1_m, hW1'_m⟩ := reg_of_contDiffAt_one hW1_c1
  obtain ⟨hW2_hd, hW2_m, hW2'_m⟩ := reg_of_contDiffAt_one hW2_c1
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden_s : 0 < 4 * D0Jet 0 * k ^ 2 + 2 * lam := by positivity
  have hW0'_cd : ContDiffAt ℝ 6 (deriv W0) uStar := contDiffAt_deriv_of_succ hW0_cd
  have hW1'_cd : ContDiffAt ℝ 4 (deriv W1) uStar := contDiffAt_deriv_of_succ hW1_cd
  have hW2'_cd : ContDiffAt ℝ 2 (deriv W2) uStar := contDiffAt_deriv_of_succ hW2_cd
  let c₀ : ℝ := sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 1
  let c₁ : ℝ := sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 1
  let ψ₀ : ℝ → ℝ := fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2
  let ψ₁ : ℝ → ℝ := fun u ↦ s1 u * deriv W0 u + s0 u * deriv W1 u - c₁
  let ϕ₂ : ℝ → ℝ := fun u ↦ s2 u * deriv W0 u + s1 u * deriv W1 u + s0 u * deriv W2 u
  let ϕ₃ : ℝ → ℝ := fun u ↦ s2 u * deriv W1 u + s1 u * deriv W2 u
  let ϕ₄ : ℝ → ℝ := fun u ↦ s2 u * deriv W2 u
  have hsq_m : AEStronglyMeasurable (fun u ↦ (u - uStar) ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
  have hsq_p := IsPolyBoundedOnIoi.sub_pow 2 uStar
  have hsq_cd : ∀ n : ℕ, ContDiffAt ℝ n (fun u : ℝ ↦ c₀ * (u - uStar) ^ 2) uStar := fun n ↦
    contDiffAt_const.mul ((contDiffAt_sub_const_fun uStar n).pow 2)
  have hψ₀_m := (hs0_m.mul hW0'_m).sub (hsq_m.const_mul c₀)
  have hψ₁_m : AEStronglyMeasurable ψ₁ (volume.restrict (Ioi (0 : ℝ))) :=
    ((hs1_m.mul hW0'_m).add (hs0_m.mul hW1'_m)).sub aestronglyMeasurable_const
  have hϕ₂_m := ((hs2_m.mul hW0'_m).add (hs1_m.mul hW1'_m)).add (hs0_m.mul hW2'_m)
  have hϕ₃_m := (hs2_m.mul hW1'_m).add (hs1_m.mul hW2'_m); have hϕ₄_m := hs2_m.mul hW2'_m
  have hψ₀_p := (hs0_poly.mul hW0'_poly).sub (hsq_p.const_mul c₀)
  have hψ₁_p := ((hs1_poly.mul hW0'_poly).add (hs0_poly.mul hW1'_poly)).sub
    (IsPolyBoundedOnIoi.const c₁ uStar)
  have hϕ₂_p := ((hs2_poly.mul hW0'_poly).add (hs1_poly.mul hW1'_poly)).add (hs0_poly.mul hW2'_poly)
  have hϕ₃_p := (hs2_poly.mul hW1'_poly).add (hs1_poly.mul hW2'_poly)
  have hϕ₄_p := hs2_poly.mul hW2'_poly
  have hdW0_1 : deriv (deriv W0) uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [deriv_deriv_eq_iteratedDeriv_two, hW0_2]
  have hdW0_2 : iteratedDeriv 2 (deriv W0) uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [← iteratedDeriv_succ', hW0_3]
  obtain ⟨hsq2, hsq4⟩ := iteratedDeriv_sub_sq uStar
  have hψ₀_2 : iteratedDeriv 2 ψ₀ uStar = 0 := by
    change iteratedDeriv 2 (fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2) uStar = 0
    rw [iteratedDeriv_fun_sub ((hs0_cd.mul hW0'_cd).of_le (by norm_num)) (hsq_cd 2),
      iteratedDeriv_two_mul (hs0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_const_mul_field c₀ (fun u ↦ (u - uStar) ^ 2), hsq2, hs0_0, hs0_1, hs0_2, hW0_1]
    dsimp only [c₀]; ring
  have hψ₀_4 : iteratedDeriv 4 ψ₀ uStar =
      24 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        48 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        72 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    change iteratedDeriv 4 (fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2) uStar = _
    rw [iteratedDeriv_fun_sub ((hs0_cd.mul hW0'_cd).of_le (by norm_num)) (hsq_cd 4),
      iteratedDeriv_four_mul (hs0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_const_mul_field c₀ (fun u ↦ (u - uStar) ^ 2), hsq4,
      hs0_0, hs0_1, hs0_2, hs0_3, hs0_4, hW0_1, hdW0_1, hdW0_2]; ring
  have hψ₁_2 : iteratedDeriv 2 ψ₁ uStar =
      2 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        4 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        6 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 3 +
        2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * deriv W1 uStar := by
    have h1a := (hs1_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).mul
      (hW0'_cd.of_le (by norm_num))
    have h1b := (hs0_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)).mul
      (hW1'_cd.of_le (by norm_num))
    change iteratedDeriv 2 (fun u ↦ (s1 u * deriv W0 u + s0 u * deriv W1 u) - c₁) uStar = _
    rw [iteratedDeriv_fun_sub (h1a.add h1b) contDiffAt_const, iteratedDeriv_const,
      ite_eq_right_iff.mpr (by intro h; cases h), sub_zero, iteratedDeriv_fun_add h1a h1b,
      iteratedDeriv_two_mul (hs1_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_two_mul (hs0_cd.of_le (by norm_num)) (hW1'_cd.of_le (by norm_num)),
      hs1_0, hs1_1, hs1_2, hs0_0, hs0_1, hs0_2, hW0_1, hdW0_1, hdW0_2]; ring
  have hlap := (laplace_Ioi_rpow_neg_five_halves (ϕ₀ := ψ₀) (ϕ₁ := ψ₁) (ϕ₂ := ϕ₂) hlam huStar
    ((hs0_cd.mul hW0'_cd).sub (hsq_cd 6))
    (((hs1_cd.mul (hW0'_cd.of_le (by norm_num))).add
      ((hs0_cd.of_le (by norm_num)).mul hW1'_cd)).sub contDiffAt_const)
    (((hs2_cd.mul (hW0'_cd.of_le (by norm_num))).add
      ((hs1_cd.of_le (by norm_num)).mul (hW1'_cd.of_le (by norm_num)))).add
      ((hs0_cd.of_le (by norm_num)).mul hW2'_cd))
    hψ₀_m hψ₁_m hϕ₂_m hψ₀_p hψ₁_p hϕ₂_p
    (by simp [ψ₀, hs0_0]) hψ₀_2 (by simp [ψ₁, c₁, hs0_0, hs1_0, hW0_1])).neg_left
  have hs_canc := lam_mul_sCoeff_one_zero_add_zero_two (D0Jet := D0Jet) (k := k) (lam := lam)
    (rhoStar := rhoStar) (gp := gp) (gpp := gpp) (c22 := c22) hD0.ne' hk hden_s.ne'
  have hcancel_exp : IsExpSmall (fun ε ↦ -(ε ^ (-(5 / 2 : ℝ)) *
      ∫ u in Ioi (0 : ℝ), (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u)) := by
    refine ((((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 2).mul_rpow
      (-(5 / 2 : ℝ))).const_mul c₀).add
      (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).mul_rpow
      (-(3 / 2 : ℝ))).const_mul c₁)).neg.congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi2 := (integrable_sub_pow_gaussKernel hlam hε uStar 2).integrableOn (s := Ioi (0 : ℝ))
    have hi0 := (integrable_sub_pow_gaussKernel hlam hε uStar 0).integrableOn (s := Ioi (0 : ℝ))
    have hsplit_c : (∫ u in Ioi (0 : ℝ),
        (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u) =
        c₀ * (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u) +
          (ε * c₁) * ∫ u in Ioi (0 : ℝ), (u - uStar) ^ 0 * gaussKernel lam uStar ε u := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi2.const_mul c₀) (hi0.const_mul (ε * c₁))]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [pow_zero]; ring
    have hrp1 : ε * ε ^ (1 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
    have hrp2 : ε ^ (-(5 / 2 : ℝ)) * ε = ε ^ (-(3 / 2 : ℝ)) := by
      nth_rw 2 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
    rw [hsplit_c, integral_sub_sq_gaussKernel hlam hε uStar, integral_pow_zero_gaussKernel hlam hε]
    dsimp only [c₀, c₁]
    linear_combination c₁ * ((∫ u in Ioi (0 : ℝ), (u - uStar) ^ 0 * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 3) * lam * ε ^ (1 / 2 : ℝ)) * hrp2 +
      ε ^ (-(5 / 2 : ℝ)) * c₁ * Real.sqrt (2 * Real.pi / lam ^ 3) * lam * hrp1 +
      ε ^ (-(5 / 2 : ℝ)) * Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 * hs_canc
  have hrem3 := (isBigO_id_rpow_mul_integral_gaussKernel hlam huStar (le_refl (1 / 2))
    ((hs2_cd.mul (hW1'_cd.of_le (by norm_num))).add ((hs1_cd.of_le (by norm_num)).mul hW2'_cd))
    hϕ₃_m hϕ₃_p).neg_left
  have hrem4 := (isBigO_id_rpow_mul_integral_gaussKernel hlam huStar
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (hs2_cd.mul hW2'_cd) hϕ₄_m hϕ₄_p).neg_left
  have hbdy := (isExpSmall_mul_of_isBigO_rpow
    (isBigO_rpow_zero_mul (isBigO_rpow_zero_quad (s0 0) (s1 0) (s2 0))
      (isBigO_rpow_zero_quad (W0 0) (W1 0) (W2 0))).neg_left
    ((isExpSmall_gaussKernel_zero' hlam huStar).mul_rpow (-(5 / 2 : ℝ)))).isBigO_id
  have hval : -(Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ψ₀ uStar / 8) +
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ψ₁ uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar) =
      ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 := by
    dsimp only [ϕ₂]
    rw [hψ₀_4, hψ₁_2, hs0_0, hs1_0, hs2_0, hW0_1, ampInt5Lead_def,
      sqrt_two_pi_div_lam_eq' hlam, sqrt_two_pi_div_lam_three_eq hlam]
    field_simp [hlam.ne']; linear_combination -16 * lam * deriv W1 uStar * hs_canc
  refine ((((hbdy.add hlap).add hcancel_exp.isBigO_id).add hrem3).add hrem4).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let sε : ℝ → ℝ := fun u ↦ s0 u + ε * s1 u + ε ^ 2 * s2 u
  let sε' : ℝ → ℝ := fun u ↦ deriv s0 u + ε * deriv s1 u + ε ^ 2 * deriv s2 u
  let Wε : ℝ → ℝ := fun u ↦ W0 u + ε * W1 u + ε ^ 2 * W2 u
  let Wε' : ℝ → ℝ := fun u ↦ deriv W0 u + ε * deriv W1 u + ε ^ 2 * deriv W2 u
  let p5 := -(5 / 2 : ℝ)
  have hibp := ibp_mul_gaussKernel (A := fun u ↦ ε ^ p5 * sε u) (A' := fun u ↦ ε ^ p5 * sε' u)
    (W := Wε) (W' := Wε') hlam hε
    (fun u hu ↦ (((hs0_hd u hu).fun_add ((hs1_hd u hu).const_mul ε)).fun_add
      ((hs2_hd u hu).const_mul (ε ^ 2))).const_mul _)
    (fun u hu ↦ ((hW0_hd u hu).fun_add ((hW1_hd u hu).const_mul ε)).fun_add
      ((hW2_hd u hu).const_mul (ε ^ 2)))
    (((hs0_m.add (hs1_m.const_mul ε)).add (hs2_m.const_mul (ε ^ 2))).const_mul _)
    (((hs0'_m.add (hs1'_m.const_mul ε)).add (hs2'_m.const_mul (ε ^ 2))).const_mul _)
    ((hW0_m.add (hW1_m.const_mul ε)).add (hW2_m.const_mul (ε ^ 2)))
    ((hW0'_m.add (hW1'_m.const_mul ε)).add (hW2'_m.const_mul (ε ^ 2)))
    (((hs0_poly.add (hs1_poly.const_mul ε)).add (hs2_poly.const_mul (ε ^ 2))).const_mul _)
    (((hs0'_poly.add (hs1'_poly.const_mul ε)).add (hs2'_poly.const_mul (ε ^ 2))).const_mul _)
    ((hW0_poly.add (hW1_poly.const_mul ε)).add (hW2_poly.const_mul (ε ^ 2)))
    ((hW0'_poly.add (hW1'_poly.const_mul ε)).add (hW2'_poly.const_mul (ε ^ 2)))
  have hrp3 : ε ^ p5 * ε ^ 3 = ε ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast ε 3, ← rpow_add hε]; congr 1; norm_num [p5]
  have hrp4 : ε ^ p5 * ε ^ 4 = ε ^ (3 / 2 : ℝ) := by
    rw [← rpow_natCast ε 4, ← rpow_add hε]; congr 1; norm_num [p5]
  have hsplit : (∫ u in Ioi (0 : ℝ), (ε ^ p5 * sε u * gaussKernel lam uStar ε u) * Wε' u) =
      (ε ^ p5 *
        ∫ u in Ioi (0 : ℝ), (ψ₀ u + ε * ψ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) +
      (ε ^ p5 *
        ∫ u in Ioi (0 : ℝ), (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u) +
      (ε ^ (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), ϕ₃ u * gaussKernel lam uStar ε u) +
      (ε ^ (3 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), ϕ₄ u * gaussKernel lam uStar ε u) := by
    rw [integral_gaussKernel_lin4 (fun u ↦ ψ₀ u + ε * ψ₁ u + ε ^ 2 * ϕ₂ u)
      (fun u ↦ c₀ * (u - uStar) ^ 2 + ε * c₁) ϕ₃ ϕ₄ _ _ _ _ hlam hε
      ((hψ₀_m.add (hψ₁_m.const_mul ε)).add (hϕ₂_m.const_mul (ε ^ 2)))
      ((hsq_m.const_mul c₀).add aestronglyMeasurable_const) hϕ₃_m hϕ₄_m
      ((hψ₀_p.add (hψ₁_p.const_mul ε)).add (hϕ₂_p.const_mul (ε ^ 2)))
      ((hsq_p.const_mul c₀).add (IsPolyBoundedOnIoi.const (ε * c₁) uStar)) hϕ₃_p hϕ₄_p]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [sε, Wε', ψ₀, ψ₁, ϕ₂, ϕ₃, ϕ₄]
    linear_combination (ϕ₃ u * gaussKernel lam uStar ε u) * hrp3 +
      (ϕ₄ u * gaussKernel lam uStar ε u) * hrp4
  have hamp5 : ampInt5 (wkbjEta22 lam uStar ε sε) Wε =
      -(ε ^ p5 * sε 0 * gaussKernel lam uStar ε 0) * Wε 0 -
        ∫ u in Ioi (0 : ℝ), (ε ^ p5 * sε u * gaussKernel lam uStar ε u) * Wε' u := by
    rw [ampInt5_def, show wkbjEta22 lam uStar ε sε =
        fun v ↦ (ε ^ p5 * sε v) * gaussKernel lam uStar ε v from
      funext (wkbjEta22_def lam uStar ε sε), hibp]
  change (((-((s0 0 + ε * s1 0 + ε ^ 2 * s2 0) * (W0 0 + ε * W1 0 + ε ^ 2 * W2 0)) *
        (ε ^ p5 * gaussKernel lam uStar ε 0) + -_) + -_) + -_) + -_ = ampInt5 _ _ - _
  rw [hamp5, hsplit, ← hval]; dsimp only [sε, Wε]; ring

end Papers.arxiv_2510_20781
