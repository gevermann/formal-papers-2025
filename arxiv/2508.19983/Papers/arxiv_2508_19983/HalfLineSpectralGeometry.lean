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

public import Papers.arxiv_2508_19983.HalfLineEllEvaluation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Rescaling, Phase Function $\Phi_\theta$, and Saddle-Point Geometry

This module formalizes the Section 5 spectral rescaling $w(z)$, the rescaled pole locations
$w_0, w_S, w_A$, the real spatial multiplier $\varphi_{\mathbb{R}}(x)$ on $[z_2, \infty)$, the
steepest-descent phase $\Phi_\theta(w) = w - \theta \log(w + \sqrt{w^2 - 1})$, and the saddle-point
envelope $\Psi_M(\theta) = \Phi_\theta(w_\theta) + \theta \frac{E+\Delta}{2}$ from E. Franco and
J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic proofreading*
(`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.halfTau`, `Papers.arxiv_2508_19983.halfStepIndex`,
  `Papers.arxiv_2508_19983.halfSaddleW`, `Papers.arxiv_2508_19983.halfSaddleX`,
  `Papers.arxiv_2508_19983.halfRescaledWReal`, `Papers.arxiv_2508_19983.halfRescaledWZero`,
  `Papers.arxiv_2508_19983.halfRescaledWS`, `Papers.arxiv_2508_19983.halfRescaledWA`:
  rescaled time, index $k = \lfloor \theta \tau \rfloor$, saddle coordinate $w_\theta =
  \sqrt{1 + \theta^2}$, and rescaled poles `\eqref{poles in new variables}`.
- `Papers.arxiv_2508_19983.halfPhiReal_strictAntiOn`,
  `Papers.arxiv_2508_19983.halfPhiReal_halfPoleA`: strict monotonicity and unit threshold
  $z = z_A$ of $\varphi_{\mathbb{R}}$ on $[z_2, \infty)$.
- `Papers.arxiv_2508_19983.halfPhasePhi`, `Papers.arxiv_2508_19983.halfPhasePhi_strictAntiOn`,
  `Papers.arxiv_2508_19983.halfPhasePhi_strictMonoOn`,
  `Papers.arxiv_2508_19983.halfPhaseMax`, `Papers.arxiv_2508_19983.halfThetaM`,
  `Papers.arxiv_2508_19983.halfPhaseMax_lt_wA_of_ne`: steepest-descent phase monotonicity and
  strict global maximization of $\Psi_M(\theta)$ at $\theta_M = \sinh((E+\Delta)/2)$.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 5 (lines 1320,
1357–1384, 1410–1424, 1460–1485, 1658–1686): rescaled spectral geometry and phase comparisons.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_19983

section RescaledVariables

/-- Rescaled time variable $\tau = 2\alpha e^{(E+\Delta)/2} t$ (line 1320 of `main.tex`). -/
@[expose] noncomputable def halfTau (α E Δ t : ℝ) : ℝ := 2 * α * Real.exp ((E + Δ) / 2) * t

theorem halfTau_def (α E Δ t : ℝ) :
    halfTau α E Δ t = 2 * α * Real.exp ((E + Δ) / 2) * t := rfl

/-- Rescaled spatial index $k = \lfloor \theta \tau \rfloor$ (line 1320 of `main.tex`). -/
@[expose] noncomputable def halfStepIndex (α E Δ θ t : ℝ) : ℕ := Nat.floor (θ * halfTau α E Δ t)

theorem halfStepIndex_def (α E Δ θ t : ℝ) :
    halfStepIndex α E Δ θ t = Nat.floor (θ * halfTau α E Δ t) := rfl

/-- Steepest-descent saddle coordinate $w_\theta = \sqrt{1 + \theta^2}$ (line 1399). -/
@[expose] noncomputable def halfSaddleW (θ : ℝ) : ℝ := Real.sqrt (1 + θ ^ 2)

theorem halfSaddleW_def (θ : ℝ) : halfSaddleW θ = Real.sqrt (1 + θ ^ 2) := rfl

/-- Real spectral rescaling $w(x) = \frac{x + e^\sigma + \alpha(e^E + e^\Delta)}{2\alpha
e^{(E+\Delta)/2}}$. -/
@[expose] noncomputable def halfRescaledWReal (α E Δ σ x : ℝ) : ℝ :=
  (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) / (2 * α * Real.exp ((E + Δ) / 2))

theorem halfRescaledWReal_def (α E Δ σ x : ℝ) :
    halfRescaledWReal α E Δ σ x =
      (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) /
        (2 * α * Real.exp ((E + Δ) / 2)) := rfl

/-- Inverse of `halfRescaledWReal`:
$x(w) = 2\alpha e^{(E+\Delta)/2} w - e^\sigma - \alpha(e^E + e^\Delta)$. -/
@[expose] noncomputable def halfUnscaledX (α E Δ σ w : ℝ) : ℝ :=
  2 * α * Real.exp ((E + Δ) / 2) * w - Real.exp σ - α * (Real.exp E + Real.exp Δ)

theorem halfUnscaledX_def (α E Δ σ w : ℝ) :
    halfUnscaledX α E Δ σ w =
      2 * α * Real.exp ((E + Δ) / 2) * w - Real.exp σ - α * (Real.exp E + Real.exp Δ) := rfl

/-- Saddle point in the original spectral plane: $x_\theta = x(w_\theta)$. -/
@[expose] noncomputable def halfSaddleX (α E Δ σ θ : ℝ) : ℝ :=
  halfUnscaledX α E Δ σ (halfSaddleW θ)

theorem halfSaddleX_def (α E Δ σ θ : ℝ) :
    halfSaddleX α E Δ σ θ = halfUnscaledX α E Δ σ (halfSaddleW θ) := rfl

/-- Rescaled pole $w_0 = w(0)$ (`\eqref{poles in new variables}`). -/
@[expose] noncomputable def halfRescaledWZero (α E Δ σ : ℝ) : ℝ := halfRescaledWReal α E Δ σ 0

theorem halfRescaledWZero_def (α E Δ σ : ℝ) :
    halfRescaledWZero α E Δ σ = halfRescaledWReal α E Δ σ 0 := rfl

/-- Rescaled pole $w_S = w(z_S)$ (`\eqref{poles in new variables}`). -/
@[expose] noncomputable def halfRescaledWS (α E Δ σ : ℝ) : ℝ :=
  halfRescaledWReal α E Δ σ (halfPoleS E σ)

theorem halfRescaledWS_def (α E Δ σ : ℝ) :
    halfRescaledWS α E Δ σ = halfRescaledWReal α E Δ σ (halfPoleS E σ) := rfl

/-- Rescaled pole $w_A = w(z_A) = \cosh((E+\Delta)/2)$ (line 1368 of `main.tex`). -/
@[expose] noncomputable def halfRescaledWA (α E Δ σ : ℝ) : ℝ :=
  halfRescaledWReal α E Δ σ (halfPoleA α E Δ σ)

theorem halfRescaledWA_def (α E Δ σ : ℝ) :
    halfRescaledWA α E Δ σ = halfRescaledWReal α E Δ σ (halfPoleA α E Δ σ) := rfl

/-- Steepest-descent phase $\Phi_\theta(w) = w - \theta \log(w + \sqrt{w^2 - 1})$
(`\eqref{Phi}`). -/
@[expose] noncomputable def halfPhasePhi (θ w : ℝ) : ℝ :=
  w - θ * Real.log (w + Real.sqrt (w ^ 2 - 1))

theorem halfPhasePhi_def (θ w : ℝ) :
    halfPhasePhi θ w = w - θ * Real.log (w + Real.sqrt (w ^ 2 - 1)) := rfl

/-- Saddle-point phase envelope $\Psi_M(\theta) = \Phi_\theta(w_\theta) + \theta \frac{E+\Delta}{2}$
(line 1475 of `main.tex`). -/
@[expose] noncomputable def halfPhaseMax (E Δ θ : ℝ) : ℝ :=
  halfPhasePhi θ (halfSaddleW θ) + θ * ((E + Δ) / 2)

theorem halfPhaseMax_def (E Δ θ : ℝ) :
    halfPhaseMax E Δ θ = halfPhasePhi θ (halfSaddleW θ) + θ * ((E + Δ) / 2) := rfl

/-- Maximizing ratio $\theta_M = \sinh((E+\Delta)/2)$ (line 1477 of `main.tex`). -/
@[expose] noncomputable def halfThetaM (E Δ : ℝ) : ℝ := Real.sinh ((E + Δ) / 2)

theorem halfThetaM_def (E Δ : ℝ) : halfThetaM E Δ = Real.sinh ((E + Δ) / 2) := rfl

private lemma exp_half_sq_sg (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

private lemma exp_half_sub_sq_sg (E Δ : ℝ) :
    (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2 =
      Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
  have hmul : Real.exp (E / 2) * Real.exp (Δ / 2) = Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (E / 2) - Real.exp (Δ / 2)) ^ 2
      = Real.exp (E / 2) ^ 2 + Real.exp (Δ / 2) ^ 2 -
          2 * (Real.exp (E / 2) * Real.exp (Δ / 2)) := by ring
    _ = Real.exp E + Real.exp Δ - 2 * Real.exp ((E + Δ) / 2) := by
          rw [exp_half_sq_sg, exp_half_sq_sg, hmul]

private lemma one_le_cosh_sg (s : ℝ) : 1 ≤ Real.cosh s := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  rw [le_div_iff₀ two_pos, one_mul]
  have hprod : Real.exp s * 2 ≤ Real.exp s * (Real.exp s + (Real.exp s)⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hexp.ne']; nlinarith [sq_nonneg (Real.exp s - 1)]
  exact le_of_mul_le_mul_left hprod hexp

theorem halfRescaledW_ofReal (α E Δ σ x : ℝ) :
    halfRescaledW α E Δ σ (x : ℂ) = (halfRescaledWReal α E Δ σ x : ℂ) := by
  rw [halfRescaledW_def, halfOmega_def, halfRescaledWReal_def]
  push_cast [Complex.ofReal_exp]; ring

theorem halfRescaledWReal_halfUnscaledX {α : ℝ} (hα : α ≠ 0) (E Δ σ w : ℝ) :
    halfRescaledWReal α E Δ σ (halfUnscaledX α E Δ σ w) = w := by
  rw [halfRescaledWReal_def, halfUnscaledX_def]
  have hden : 2 * α * Real.exp ((E + Δ) / 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hα) (Real.exp_ne_zero _)
  field_simp [hden]; ring

theorem halfUnscaledX_halfRescaledWReal {α : ℝ} (hα : α ≠ 0) (E Δ σ x : ℝ) :
    halfUnscaledX α E Δ σ (halfRescaledWReal α E Δ σ x) = x := by
  rw [halfUnscaledX_def, halfRescaledWReal_def]
  have hden : 2 * α * Real.exp ((E + Δ) / 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hα) (Real.exp_ne_zero _)
  field_simp [hden]; ring

theorem halfRescaledWReal_halfSaddleX {α : ℝ} (hα : α ≠ 0) (E Δ σ θ : ℝ) :
    halfRescaledWReal α E Δ σ (halfSaddleX α E Δ σ θ) = halfSaddleW θ :=
  halfRescaledWReal_halfUnscaledX hα E Δ σ _

theorem halfRescaledWReal_z2 {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) :
    halfRescaledWReal α E Δ σ (halfBranchZ2 α E Δ σ) = 1 := by
  rw [halfRescaledWReal_def, halfBranchZ2_def, exp_half_sub_sq_sg]
  have hden : 2 * α * Real.exp ((E + Δ) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hα) (Real.exp_ne_zero _)
  field_simp [hden]; ring

theorem halfRescaledWReal_strictMono {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    StrictMono (halfRescaledWReal α E Δ σ) := fun a b hab ↦ by
  rw [halfRescaledWReal_def, halfRescaledWReal_def]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem halfUnscaledX_strictMono {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    StrictMono (halfUnscaledX α E Δ σ) := fun a b hab ↦ by
  rw [halfUnscaledX_def, halfUnscaledX_def]
  have hc : 0 < 2 * α * Real.exp ((E + Δ) / 2) := by positivity
  linarith [mul_lt_mul_of_pos_left hab hc]

theorem halfSaddleX_lt_iff {α : ℝ} (hα : 0 < α) (E Δ σ θ x : ℝ) :
    halfSaddleX α E Δ σ θ < x ↔ halfSaddleW θ < halfRescaledWReal α E Δ σ x := by
  have heq : halfSaddleW θ = halfRescaledWReal α E Δ σ (halfSaddleX α E Δ σ θ) :=
    (halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ).symm
  rw [heq]
  exact ((halfRescaledWReal_strictMono hα E Δ σ).lt_iff_lt).symm

theorem lt_halfSaddleX_iff {α : ℝ} (hα : 0 < α) (E Δ σ θ x : ℝ) :
    x < halfSaddleX α E Δ σ θ ↔ halfRescaledWReal α E Δ σ x < halfSaddleW θ := by
  have heq : halfSaddleW θ = halfRescaledWReal α E Δ σ (halfSaddleX α E Δ σ θ) :=
    (halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ).symm
  rw [heq]
  exact ((halfRescaledWReal_strictMono hα E Δ σ).lt_iff_lt).symm

theorem halfSaddleX_eq_iff {α : ℝ} (hα : 0 < α) (E Δ σ θ x : ℝ) :
    halfSaddleX α E Δ σ θ = x ↔ halfSaddleW θ = halfRescaledWReal α E Δ σ x := by
  have heq : halfSaddleW θ = halfRescaledWReal α E Δ σ (halfSaddleX α E Δ σ θ) :=
    (halfRescaledWReal_halfSaddleX hα.ne' E Δ σ θ).symm
  rw [heq]
  exact ((halfRescaledWReal_strictMono hα E Δ σ).injective.eq_iff).symm

private lemma exp_add_exp_div_exp_half (E Δ : ℝ) :
    (Real.exp E + Real.exp Δ) / (2 * Real.exp ((E + Δ) / 2)) = Real.cosh ((E - Δ) / 2) := by
  rw [Real.cosh_eq]
  have h1 : Real.exp E = Real.exp ((E + Δ) / 2) * Real.exp ((E - Δ) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp Δ = Real.exp ((E + Δ) / 2) * Real.exp (-((E - Δ) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]
  have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [he]

/-- Closed form `\eqref{poles in new variables}` for $w_0$. -/
theorem halfRescaledWZero_eq {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) :
    halfRescaledWZero α E Δ σ =
      Real.exp (σ - (E + Δ) / 2) / (2 * α) + Real.cosh ((E - Δ) / 2) := by
  rw [halfRescaledWZero_def, halfRescaledWReal_def, zero_add, ← exp_add_exp_div_exp_half E Δ,
    Real.exp_sub]
  have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hα, he]; ring

/-- Closed form `\eqref{poles in new variables}` for $w_S$. -/
theorem halfRescaledWS_eq {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) :
    halfRescaledWS α E Δ σ =
      -(Real.exp (-((E + Δ) / 2)) / (2 * α * (1 - Real.exp (-E)))) +
        Real.cosh ((E - Δ) / 2) := by
  rw [halfRescaledWS_def, halfRescaledWReal_def, halfPoleS_def, ← exp_add_exp_div_exp_half E Δ,
    Real.exp_neg, Real.exp_neg]
  have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
  by_cases hE1 : 1 - (Real.exp E)⁻¹ = 0
  · simp [hE1]; field_simp [hα, he]; ring
  · field_simp [hα, he, hE1]; ring

/-- Closed form $w_A = \cosh((E+\Delta)/2)$ (line 1368 of `main.tex`). -/
theorem halfRescaledWA_eq {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) :
    halfRescaledWA α E Δ σ = Real.cosh ((E + Δ) / 2) := by
  rw [halfRescaledWA_def, halfRescaledWReal_def, halfPoleA_def, Real.cosh_eq]
  have hexp : Real.exp E * Real.exp Δ = Real.exp ((E + Δ) / 2) * Real.exp ((E + Δ) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-((E + Δ) / 2)) * Real.exp ((E + Δ) / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
  have hnum : α * (Real.exp E - 1) * (Real.exp Δ - 1) - Real.exp σ +
      Real.exp σ + α * Real.exp Δ + α * Real.exp E =
      α * (Real.exp E * Real.exp Δ + 1) := by ring
  rw [hnum, hexp, ← hneg]
  field_simp [hα, he]

theorem one_le_halfSaddleW (θ : ℝ) : 1 ≤ halfSaddleW θ := by
  rw [halfSaddleW_def]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + θ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg θ])

theorem one_lt_halfSaddleW {θ : ℝ} (hθ : θ ≠ 0) : 1 < halfSaddleW θ := by
  rw [halfSaddleW_def]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + θ ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_ne_zero hθ])

theorem one_lt_halfRescaledWZero {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    1 < halfRescaledWZero α E Δ σ := by
  rw [halfRescaledWZero_def, ← halfRescaledWReal_z2 hα.ne' E Δ σ]
  exact halfRescaledWReal_strictMono hα E Δ σ (halfBranchZ2_neg hα.le E Δ σ)

theorem halfRescaledWS_lt_w0 {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfRescaledWS α E Δ σ < halfRescaledWZero α E Δ σ :=
  halfRescaledWReal_strictMono hα E Δ σ (halfPoleS_neg hE σ)

theorem one_le_halfRescaledWA {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    1 ≤ halfRescaledWA α E Δ σ := by
  rw [halfRescaledWA_eq hα.ne']; exact one_le_cosh_sg _

theorem one_lt_halfRescaledWA {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : E + Δ ≠ 0) (σ : ℝ) :
    1 < halfRescaledWA α E Δ σ := by
  rw [halfRescaledWA_def, ← halfRescaledWReal_z2 hα.ne' E Δ σ]
  exact halfRescaledWReal_strictMono hα E Δ σ (halfBranchZ2_lt_halfPoleA hα hED σ)

theorem halfRescaledWA_lt_w0_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfRescaledWA α E Δ σ < halfRescaledWZero α E Δ σ ↔ Δ < critDelta α E σ := by
  rw [halfRescaledWA_def, halfRescaledWZero_def,
    (halfRescaledWReal_strictMono hα E Δ σ).lt_iff_lt, halfPoleA_lt_zero_iff hα hE]

theorem halfRescaledWA_eq_w0_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfRescaledWA α E Δ σ = halfRescaledWZero α E Δ σ ↔ Δ = critDelta α E σ := by
  rw [halfRescaledWA_def, halfRescaledWZero_def,
    (halfRescaledWReal_strictMono hα E Δ σ).injective.eq_iff, halfPoleA_eq_zero_iff hα hE]

theorem w0_lt_halfRescaledWA_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    halfRescaledWZero α E Δ σ < halfRescaledWA α E Δ σ ↔ critDelta α E σ < Δ := by
  rw [halfRescaledWA_def, halfRescaledWZero_def,
    (halfRescaledWReal_strictMono hα E Δ σ).lt_iff_lt, halfPoleA_pos_iff hα hE]

theorem halfBranchZ2_lt_halfSaddleX {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    halfBranchZ2 α E Δ σ < halfSaddleX α E Δ σ θ := by
  rw [halfSaddleX_def, ← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ (halfBranchZ2 α E Δ σ),
    halfRescaledWReal_z2 hα.ne']
  exact halfUnscaledX_strictMono hα E Δ σ (one_lt_halfSaddleW hθ)

theorem halfBranchZ2_le_halfSaddleX {α : ℝ} (hα : 0 < α) (E Δ σ θ : ℝ) :
    halfBranchZ2 α E Δ σ ≤ halfSaddleX α E Δ σ θ := by
  rw [halfSaddleX_def, ← halfUnscaledX_halfRescaledWReal hα.ne' E Δ σ (halfBranchZ2 α E Δ σ),
    halfRescaledWReal_z2 hα.ne']
  exact (halfUnscaledX_strictMono hα E Δ σ).monotone (one_le_halfSaddleW θ)

end RescaledVariables

section RealPhiAndPhase

private lemma exp_half_sq_real (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add, add_halves]

theorem one_le_halfRescaledWReal_iff {α : ℝ} (hα : 0 < α) (E Δ σ x : ℝ) :
    1 ≤ halfRescaledWReal α E Δ σ x ↔ halfBranchZ2 α E Δ σ ≤ x := by
  rw [← halfRescaledWReal_z2 hα.ne' E Δ σ]
  exact (halfRescaledWReal_strictMono hα E Δ σ).le_iff_le

/-- Rationalized real spatial multiplier
$\varphi_{\mathbb{R}}(x) = \frac{e^{(E+\Delta)/2}}{w(x) + \sqrt{w(x)^2 - 1}}$ for $x \ge z_2$. -/
theorem halfPhiReal_eq_exp_div {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {x : ℝ}
    (hx : halfBranchZ2 α E Δ σ ≤ x) :
    halfPhiReal α E Δ σ x =
      Real.exp ((E + Δ) / 2) /
        (halfRescaledWReal α E Δ σ x + Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1)) := by
  have hw1 : 1 ≤ halfRescaledWReal α E Δ σ x :=
    (one_le_halfRescaledWReal_iff hα E Δ σ x).mpr hx
  have hsqrt_pos : 0 ≤ Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) := Real.sqrt_nonneg _
  have hw_pos : 0 < halfRescaledWReal α E Δ σ x +
      Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) := by linarith
  have hsq : Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) ^ 2 =
      halfRescaledWReal α E Δ σ x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hmul : (halfRescaledWReal α E Δ σ x + Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1)) *
      (halfRescaledWReal α E Δ σ x - Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1)) = 1 := by
    linear_combination -hsq
  have heq_sub : Real.exp ((E + Δ) / 2) /
        (halfRescaledWReal α E Δ σ x + Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1)) =
      Real.exp ((E + Δ) / 2) *
        (halfRescaledWReal α E Δ σ x - Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1)) := by
    rw [div_eq_iff hw_pos.ne', mul_assoc, mul_comm (_ - _), hmul, mul_one]
  rw [heq_sub, halfPhiReal_def]
  set c : ℝ := 2 * α * Real.exp ((E + Δ) / 2)
  have hc_pos : 0 < c := by positivity
  set s : ℝ := x + Real.exp σ + α * Real.exp Δ + α * Real.exp E
  have hcsq : c ^ 2 = 4 * α ^ 2 * Real.exp (E + Δ) := by
    calc c ^ 2 = 4 * α ^ 2 * Real.exp ((E + Δ) / 2) ^ 2 := by dsimp [c]; ring
      _ = 4 * α ^ 2 * Real.exp (E + Δ) := by rw [exp_half_sq_real]
  have hsc : halfRescaledWReal α E Δ σ x = s / c := by rw [halfRescaledWReal_def]
  have hsqrt_eq : c * Real.sqrt ((s / c) ^ 2 - 1) =
      Real.sqrt (s ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ)) := by
    calc c * Real.sqrt ((s / c) ^ 2 - 1)
        = Real.sqrt (c ^ 2) * Real.sqrt ((s / c) ^ 2 - 1) := by rw [Real.sqrt_sq hc_pos.le]
      _ = Real.sqrt (c ^ 2 * ((s / c) ^ 2 - 1)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ = Real.sqrt (s ^ 2 - 4 * α ^ 2 * Real.exp (E + Δ)) := by
            rw [mul_sub, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hc_pos).ne', mul_one, hcsq]
  rw [hsc, ← hsqrt_eq]
  calc (s - c * Real.sqrt ((s / c) ^ 2 - 1)) / (2 * α)
      = Real.exp ((E + Δ) / 2) * (c * (s / c - Real.sqrt ((s / c) ^ 2 - 1))) / c := by
          dsimp [c]; field_simp [hα.ne', (Real.exp_pos ((E + Δ) / 2)).ne']
    _ = Real.exp ((E + Δ) / 2) * (s / c - Real.sqrt ((s / c) ^ 2 - 1)) := by
          field_simp [hc_pos.ne']

theorem halfPhiReal_pos_of_le {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {x : ℝ}
    (hx : halfBranchZ2 α E Δ σ ≤ x) : 0 < halfPhiReal α E Δ σ x := by
  rw [halfPhiReal_eq_exp_div hα E Δ σ hx]
  have hw1 : 1 ≤ halfRescaledWReal α E Δ σ x :=
    (one_le_halfRescaledWReal_iff hα E Δ σ x).mpr hx
  exact div_pos (Real.exp_pos _)
    (by linarith [Real.sqrt_nonneg (halfRescaledWReal α E Δ σ x ^ 2 - 1)])

theorem halfPhiReal_halfBranchZ2 {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    halfPhiReal α E Δ σ (halfBranchZ2 α E Δ σ) = Real.exp ((E + Δ) / 2) := by
  rw [halfPhiReal_eq_exp_div hα E Δ σ le_rfl, halfRescaledWReal_z2 hα.ne']
  norm_num

theorem halfPhiReal_halfPoleA {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ) :
    halfPhiReal α E Δ σ (halfPoleA α E Δ σ) = 1 := by
  have hz2A : halfBranchZ2 α E Δ σ ≤ halfPoleA α E Δ σ := by
    rw [← one_le_halfRescaledWReal_iff hα E Δ σ, ← halfRescaledWA_def]
    exact one_le_halfRescaledWA hα E Δ σ
  rw [halfPhiReal_eq_exp_div hα E Δ σ hz2A, ← halfRescaledWA_def, halfRescaledWA_eq hα.ne']
  have hsinh_nn : 0 ≤ Real.sinh ((E + Δ) / 2) := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) two_pos.le
  have hsq : Real.cosh ((E + Δ) / 2) ^ 2 - 1 = Real.sinh ((E + Δ) / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((E + Δ) / 2)]
  rw [hsq, Real.sqrt_sq hsinh_nn, Real.cosh_add_sinh, div_self (Real.exp_pos _).ne']

theorem halfPhiReal_strictAntiOn {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    StrictAntiOn (halfPhiReal α E Δ σ) (Ici (halfBranchZ2 α E Δ σ)) := by
  intro x hx y hy hxy
  rw [halfPhiReal_eq_exp_div hα E Δ σ hx, halfPhiReal_eq_exp_div hα E Δ σ hy]
  have hwx : 1 ≤ halfRescaledWReal α E Δ σ x :=
    (one_le_halfRescaledWReal_iff hα E Δ σ x).mpr hx
  have hwy : halfRescaledWReal α E Δ σ x < halfRescaledWReal α E Δ σ y :=
    halfRescaledWReal_strictMono hα E Δ σ hxy
  have hsx : Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) <
      Real.sqrt (halfRescaledWReal α E Δ σ y ^ 2 - 1) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hden_pos : 0 < halfRescaledWReal α E Δ σ x +
      Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (halfRescaledWReal α E Δ σ x ^ 2 - 1)]
  exact div_lt_div_of_pos_left (Real.exp_pos _) hden_pos (by linarith)

theorem halfPhiReal_lt_one_iff {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ)
    {x : ℝ} (hx : halfBranchZ2 α E Δ σ ≤ x) :
    halfPhiReal α E Δ σ x < 1 ↔ halfPoleA α E Δ σ < x := by
  have hz2A : halfBranchZ2 α E Δ σ ≤ halfPoleA α E Δ σ := by
    rw [← one_le_halfRescaledWReal_iff hα E Δ σ, ← halfRescaledWA_def]
    exact one_le_halfRescaledWA hα E Δ σ
  have hA := halfPhiReal_halfPoleA hα hED σ
  constructor
  · intro hlt
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · linarith
    · linarith [halfPhiReal_strictAntiOn hα E Δ σ hx hz2A hlt']
  · intro hgt
    rw [← hA]
    exact halfPhiReal_strictAntiOn hα E Δ σ hz2A hx hgt

theorem one_lt_halfPhiReal_iff {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ)
    {x : ℝ} (hx : halfBranchZ2 α E Δ σ ≤ x) :
    1 < halfPhiReal α E Δ σ x ↔ x < halfPoleA α E Δ σ := by
  have hz2A : halfBranchZ2 α E Δ σ ≤ halfPoleA α E Δ σ := by
    rw [← one_le_halfRescaledWReal_iff hα E Δ σ, ← halfRescaledWA_def]
    exact one_le_halfRescaledWA hα E Δ σ
  have hA := halfPhiReal_halfPoleA hα hED σ
  constructor
  · intro hgt
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · linarith
    · linarith [halfPhiReal_strictAntiOn hα E Δ σ hz2A hx hlt']
  · intro hlt
    rw [← hA]
    exact halfPhiReal_strictAntiOn hα E Δ σ hx hz2A hlt

theorem continuousOn_halfPhiReal (α E Δ σ : ℝ) :
    ContinuousOn (halfPhiReal α E Δ σ) (Ici (halfBranchZ2 α E Δ σ)) := by
  have heq : halfPhiReal α E Δ σ = fun x : ℝ ↦
      (x + Real.exp σ + α * Real.exp Δ + α * Real.exp E -
        Real.sqrt ((x + Real.exp σ + α * Real.exp Δ + α * Real.exp E) ^ 2 -
          4 * α ^ 2 * Real.exp (E + Δ))) / (2 * α) :=
    funext (halfPhiReal_def α E Δ σ)
  rw [heq]
  fun_prop

/-- Exact exponent conversion identity connecting $x t + \theta \tau \log \varphi_{\mathbb{R}}(x)$
to the steepest-descent phase $\Phi_\theta(w(x))$. -/
theorem mul_add_log_halfPhiReal_eq {α : ℝ} (hα : 0 < α) (E Δ σ θ t : ℝ) {x : ℝ}
    (hx : halfBranchZ2 α E Δ σ ≤ x) :
    x * t + θ * halfTau α E Δ t * Real.log (halfPhiReal α E Δ σ x) =
      halfTau α E Δ t *
        (halfPhasePhi θ (halfRescaledWReal α E Δ σ x) + θ * ((E + Δ) / 2) -
          halfRescaledWZero α E Δ σ) := by
  rw [halfPhiReal_eq_exp_div hα E Δ σ hx, halfPhasePhi_def]
  have hw1 : 1 ≤ halfRescaledWReal α E Δ σ x :=
    (one_le_halfRescaledWReal_iff hα E Δ σ x).mpr hx
  have hden_pos : 0 < halfRescaledWReal α E Δ σ x +
      Real.sqrt (halfRescaledWReal α E Δ σ x ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (halfRescaledWReal α E Δ σ x ^ 2 - 1)]
  rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
  have hx_eq : x * t =
      halfTau α E Δ t * (halfRescaledWReal α E Δ σ x - halfRescaledWZero α E Δ σ) := by
    rw [halfTau_def, halfRescaledWReal_def, halfRescaledWZero_def, halfRescaledWReal_def]
    have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
    field_simp [hα.ne', he]; ring
  rw [hx_eq]; ring

theorem halfPhasePhi_w0_eq_log_phiRate {α : ℝ} (hα : 0 < α) (E Δ σ θ : ℝ) :
    halfPhasePhi θ (halfRescaledWZero α E Δ σ) + θ * ((E + Δ) / 2) -
        halfRescaledWZero α E Δ σ =
      θ * Real.log (phiRate α E Δ σ) := by
  have hz2 : halfBranchZ2 α E Δ σ ≤ 0 := (halfBranchZ2_neg hα.le E Δ σ).le
  have h := mul_add_log_halfPhiReal_eq hα E Δ σ θ 1 hz2
  rw [zero_mul, zero_add, halfPhiReal_zero, ← halfRescaledWZero_def] at h
  have hrew : θ * halfTau α E Δ 1 * Real.log (phiRate α E Δ σ) =
      halfTau α E Δ 1 * (θ * Real.log (phiRate α E Δ σ)) := by ring
  rw [hrew] at h
  have htau : halfTau α E Δ 1 ≠ 0 := by rw [halfTau_def]; positivity
  exact (mul_left_cancel₀ htau h).symm

theorem halfPhasePhi_wA_eq {α : ℝ} (hα : 0 < α) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ θ : ℝ) :
    halfPhasePhi θ (halfRescaledWA α E Δ σ) + θ * ((E + Δ) / 2) = halfRescaledWA α E Δ σ := by
  have hz2 : halfBranchZ2 α E Δ σ ≤ halfPoleA α E Δ σ := by
    rw [← one_le_halfRescaledWReal_iff hα E Δ σ, ← halfRescaledWA_def]
    exact one_le_halfRescaledWA hα E Δ σ
  have h := mul_add_log_halfPhiReal_eq hα E Δ σ θ 1 hz2
  rw [halfPhiReal_halfPoleA hα hED σ, Real.log_one, mul_zero, add_zero, mul_one,
    ← halfRescaledWA_def] at h
  have hA_eq : halfPoleA α E Δ σ =
      halfTau α E Δ 1 * (halfRescaledWA α E Δ σ - halfRescaledWZero α E Δ σ) := by
    rw [halfTau_def, halfRescaledWA_def, halfRescaledWZero_def, halfRescaledWReal_def,
      halfRescaledWReal_def]
    have he : Real.exp ((E + Δ) / 2) ≠ 0 := Real.exp_ne_zero _
    field_simp [hα.ne', he]; ring
  rw [hA_eq] at h
  have htau : halfTau α E Δ 1 ≠ 0 := by rw [halfTau_def]; positivity
  linarith [mul_left_cancel₀ htau h]

theorem continuousOn_halfPhasePhi (θ : ℝ) : ContinuousOn (halfPhasePhi θ) (Ici 1) := by
  rw [show halfPhasePhi θ = fun w ↦ w - θ * Real.log (w + Real.sqrt (w ^ 2 - 1)) from
    funext (halfPhasePhi_def θ)]
  refine continuousOn_id.sub (continuousOn_const.mul (ContinuousOn.log ?_ fun w hw ↦ ?_))
  · fun_prop
  · have hw1 : 1 ≤ w := hw
    exact ne_of_gt (by linarith [Real.sqrt_nonneg (w ^ 2 - 1)])

theorem hasDerivAt_halfPhasePhi (θ : ℝ) {w : ℝ} (hw : 1 < w) :
    HasDerivAt (halfPhasePhi θ) (1 - θ / Real.sqrt (w ^ 2 - 1)) w := by
  have hw2 : w ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  have hs_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsum_pos : 0 < w + Real.sqrt (w ^ 2 - 1) := by linarith
  have hsq_deriv :
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 1)) (w / Real.sqrt (w ^ 2 - 1)) w := by
    have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * w) w := by
      simpa using ((hasDerivAt_pow 2 w).sub_const 1)
    have hsqrt := hinner.sqrt hw2
    have heq : (2 * w) / (2 * Real.sqrt (w ^ 2 - 1)) = w / Real.sqrt (w ^ 2 - 1) := by ring
    rwa [heq] at hsqrt
  have hsum_deriv : HasDerivAt (fun x : ℝ ↦ x + Real.sqrt (x ^ 2 - 1))
      (1 + w / Real.sqrt (w ^ 2 - 1)) w := (hasDerivAt_id w).add hsq_deriv
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (x + Real.sqrt (x ^ 2 - 1)))
      ((1 + w / Real.sqrt (w ^ 2 - 1)) / (w + Real.sqrt (w ^ 2 - 1))) w :=
    hsum_deriv.log hsum_pos.ne'
  have hsimp : (1 + w / Real.sqrt (w ^ 2 - 1)) / (w + Real.sqrt (w ^ 2 - 1)) =
      (Real.sqrt (w ^ 2 - 1))⁻¹ := by
    field_simp [hs_pos.ne', hsum_pos.ne']; ring
  rw [hsimp] at hlog_deriv
  have hall := (hasDerivAt_id w).sub (hlog_deriv.const_mul θ)
  have hrew : (1 : ℝ) - θ * (Real.sqrt (w ^ 2 - 1))⁻¹ = 1 - θ / Real.sqrt (w ^ 2 - 1) := by ring
  rwa [hrew] at hall

theorem halfPhasePhi_strictAntiOn {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (halfPhasePhi θ) (Icc 1 (halfSaddleW θ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 1 (halfSaddleW θ))
    ((continuousOn_halfPhasePhi θ).mono Icc_subset_Ici_self) fun w hw ↦ ?_
  rw [interior_Icc] at hw
  have hw1 : 1 < w := hw.1
  have hw_lt : w < halfSaddleW θ := hw.2
  have hs_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hderiv : deriv (halfPhasePhi θ) w = 1 - θ / Real.sqrt (w ^ 2 - 1) :=
    (hasDerivAt_halfPhasePhi θ hw1).deriv
  rw [hderiv]
  have hlt_sq : w ^ 2 - 1 < θ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hw_lt (by linarith) two_ne_zero
    rw [halfSaddleW_def, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hlt_sqrt : Real.sqrt (w ^ 2 - 1) < θ := by
    rw [← Real.sqrt_sq hθ.le]
    exact Real.sqrt_lt_sqrt (by nlinarith) hlt_sq
  have hgt1 : 1 < θ / Real.sqrt (w ^ 2 - 1) := (one_lt_div hs_pos).mpr hlt_sqrt
  linarith

theorem halfPhasePhi_strictMonoOn {θ : ℝ} (hθ : 0 ≤ θ) :
    StrictMonoOn (halfPhasePhi θ) (Ici (halfSaddleW θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (halfSaddleW θ))
    ((continuousOn_halfPhasePhi θ).mono (Ici_subset_Ici.mpr (one_le_halfSaddleW θ))) fun w hw ↦ ?_
  rw [interior_Ici] at hw
  have h1le : 1 ≤ halfSaddleW θ := one_le_halfSaddleW θ
  have hw1 : 1 < w := h1le.trans_lt hw
  have hs_pos : 0 < Real.sqrt (w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hderiv : deriv (halfPhasePhi θ) w = 1 - θ / Real.sqrt (w ^ 2 - 1) :=
    (hasDerivAt_halfPhasePhi θ hw1).deriv
  rw [hderiv]
  have hgt_sq : θ ^ 2 < w ^ 2 - 1 := by
    have hsq := pow_lt_pow_left₀ hw (by linarith) two_ne_zero
    rw [halfSaddleW_def, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hgt_sqrt : θ < Real.sqrt (w ^ 2 - 1) := by
    rw [← Real.sqrt_sq hθ]
    exact Real.sqrt_lt_sqrt (sq_nonneg θ) hgt_sq
  have hlt1 : θ / Real.sqrt (w ^ 2 - 1) < 1 := (div_lt_one hs_pos).mpr hgt_sqrt
  linarith

private lemma halfSaddleW_add_id_pos (θ : ℝ) : 0 < halfSaddleW θ + θ := by
  have h1 : |θ| < halfSaddleW θ := by
    rw [halfSaddleW_def, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg θ) (by linarith)
  linarith [neg_abs_le θ]

private noncomputable def halfPhaseMaxAux (E Δ θ : ℝ) : ℝ :=
  halfSaddleW θ - θ * Real.log (halfSaddleW θ + θ) + θ * ((E + Δ) / 2)

private lemma halfPhaseMaxAux_eq_of_nonneg (E Δ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    halfPhaseMaxAux E Δ θ = halfPhaseMax E Δ θ := by
  have hsq : halfSaddleW θ ^ 2 - 1 = θ ^ 2 := by
    rw [halfSaddleW_def, Real.sq_sqrt (by positivity)]; ring
  simp only [halfPhaseMaxAux, halfPhaseMax_def, halfPhasePhi_def]
  rw [hsq, Real.sqrt_sq hθ]

private lemma hasDerivAt_halfPhaseMaxAux (E Δ θ : ℝ) :
    HasDerivAt (halfPhaseMaxAux E Δ) ((E + Δ) / 2 - Real.log (halfSaddleW θ + θ)) θ := by
  have hw_pos : 0 < 1 + θ ^ 2 := by positivity
  have hs_pos : 0 < halfSaddleW θ := Real.sqrt_pos.mpr hw_pos
  have hu_pos : 0 < halfSaddleW θ + θ := halfSaddleW_add_id_pos θ
  have hs_deriv : HasDerivAt halfSaddleW (θ / halfSaddleW θ) θ := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * θ) θ := by
      simpa using ((hasDerivAt_pow 2 θ).const_add 1)
    have hsqrt := hinner.sqrt hw_pos.ne'
    have heq : 2 * θ / (2 * Real.sqrt (1 + θ ^ 2)) = θ / halfSaddleW θ := by
      rw [halfSaddleW_def]; ring
    rwa [heq] at hsqrt
  have hu_deriv : HasDerivAt (fun x : ℝ ↦ halfSaddleW x + x) (θ / halfSaddleW θ + 1) θ :=
    hs_deriv.add (hasDerivAt_id θ)
  have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (halfSaddleW x + x))
      ((θ / halfSaddleW θ + 1) / (halfSaddleW θ + θ)) θ := hu_deriv.log hu_pos.ne'
  have hsimp : (θ / halfSaddleW θ + 1) / (halfSaddleW θ + θ) = (halfSaddleW θ)⁻¹ := by
    field_simp [hs_pos.ne', hu_pos.ne']; ring
  rw [hsimp] at hlog_deriv
  have hmul_deriv := (hasDerivAt_id θ).fun_mul hlog_deriv
  have hlin_deriv : HasDerivAt (fun x : ℝ ↦ x * ((E + Δ) / 2)) ((E + Δ) / 2) θ := by
    simpa using (hasDerivAt_id θ).mul_const ((E + Δ) / 2)
  have hall : HasDerivAt (halfPhaseMaxAux E Δ)
      (θ / halfSaddleW θ - (1 * Real.log (halfSaddleW θ + θ) + θ * (halfSaddleW θ)⁻¹) +
        (E + Δ) / 2) θ :=
    (hs_deriv.fun_sub hmul_deriv).fun_add hlin_deriv
  have hderiv_eq : θ / halfSaddleW θ - (1 * Real.log (halfSaddleW θ + θ) + θ * (halfSaddleW θ)⁻¹) +
      (E + Δ) / 2 = (E + Δ) / 2 - Real.log (halfSaddleW θ + θ) := by ring
  exact hall.congr_deriv hderiv_eq

theorem hasDerivAt_halfPhaseMax (E Δ : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (halfPhaseMax E Δ) ((E + Δ) / 2 - Real.log (halfSaddleW θ + θ)) θ := by
  have hev : halfPhaseMax E Δ =ᶠ[𝓝 θ] halfPhaseMaxAux E Δ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hθ) fun _ hx ↦
      (halfPhaseMaxAux_eq_of_nonneg E Δ (le_of_lt hx)).symm
  exact (hasDerivAt_halfPhaseMaxAux E Δ θ).congr_of_eventuallyEq hev

theorem halfSaddleW_halfThetaM {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) :
    halfSaddleW (halfThetaM E Δ) = halfRescaledWA α E Δ σ := by
  rw [halfSaddleW_def, halfThetaM_def, halfRescaledWA_eq hα]
  have hcs : 1 + Real.sinh ((E + Δ) / 2) ^ 2 = Real.cosh ((E + Δ) / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((E + Δ) / 2)]
  rw [hcs, Real.sqrt_sq (by linarith [one_le_cosh_sg ((E + Δ) / 2)])]

private lemma halfSaddleW_add_strictMono : StrictMono (fun θ : ℝ ↦ halfSaddleW θ + θ) := by
  refine strictMono_of_deriv_pos fun θ ↦ ?_
  have hs_pos : 0 < halfSaddleW θ := Real.sqrt_pos.mpr (by positivity)
  have hu_pos : 0 < halfSaddleW θ + θ := halfSaddleW_add_id_pos θ
  have hw_pos : 0 < 1 + θ ^ 2 := by positivity
  have hs_deriv : HasDerivAt halfSaddleW (θ / halfSaddleW θ) θ := by
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * θ) θ := by
      simpa using ((hasDerivAt_pow 2 θ).const_add 1)
    have hsqrt := hinner.sqrt hw_pos.ne'
    have heq : 2 * θ / (2 * Real.sqrt (1 + θ ^ 2)) = θ / halfSaddleW θ := by
      rw [halfSaddleW_def]; ring
    rwa [heq] at hsqrt
  have hu := hs_deriv.add (hasDerivAt_id θ)
  have heq : θ / halfSaddleW θ + 1 = (halfSaddleW θ + θ) / halfSaddleW θ := by
    field_simp [hs_pos.ne']; ring
  rw [heq] at hu
  exact hu.deriv.symm ▸ div_pos hu_pos hs_pos

private lemma halfSaddleW_add_halfThetaM (E Δ : ℝ) :
    halfSaddleW (halfThetaM E Δ) + halfThetaM E Δ = Real.exp ((E + Δ) / 2) := by
  rw [halfSaddleW_def, halfThetaM_def]
  have hcs : 1 + Real.sinh ((E + Δ) / 2) ^ 2 = Real.cosh ((E + Δ) / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((E + Δ) / 2)]
  rw [hcs, Real.sqrt_sq (by linarith [one_le_cosh_sg ((E + Δ) / 2)])]
  exact Real.cosh_add_sinh _

private lemma halfPhaseMaxAux_strictMonoOn (E Δ : ℝ) :
    StrictMonoOn (halfPhaseMaxAux E Δ) (Iic (halfThetaM E Δ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun θ _ ↦ (hasDerivAt_halfPhaseMaxAux E Δ θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [interior_Iic] at hθ
  rw [(hasDerivAt_halfPhaseMaxAux E Δ θ).deriv]
  have hlt : halfSaddleW θ + θ < halfSaddleW (halfThetaM E Δ) + halfThetaM E Δ :=
    halfSaddleW_add_strictMono hθ
  rw [halfSaddleW_add_halfThetaM] at hlt
  have hlog : Real.log (halfSaddleW θ + θ) < (E + Δ) / 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (halfSaddleW_add_id_pos θ) hlt
  linarith

private lemma halfPhaseMaxAux_strictAntiOn (E Δ : ℝ) :
    StrictAntiOn (halfPhaseMaxAux E Δ) (Ici (halfThetaM E Δ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun θ _ ↦ (hasDerivAt_halfPhaseMaxAux E Δ θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [interior_Ici] at hθ
  rw [(hasDerivAt_halfPhaseMaxAux E Δ θ).deriv]
  have hlt : halfSaddleW (halfThetaM E Δ) + halfThetaM E Δ < halfSaddleW θ + θ :=
    halfSaddleW_add_strictMono hθ
  rw [halfSaddleW_add_halfThetaM] at hlt
  have hlog : (E + Δ) / 2 < Real.log (halfSaddleW θ + θ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
  linarith

private lemma halfThetaM_nonneg {E Δ : ℝ} (hED : 0 ≤ E + Δ) : 0 ≤ halfThetaM E Δ := by
  rw [halfThetaM_def, Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) two_pos.le

theorem halfPhaseMax_strictMonoOn (E Δ : ℝ) :
    StrictMonoOn (halfPhaseMax E Δ) (Icc 0 (halfThetaM E Δ)) := fun a ha b hb hab ↦ by
  rw [← halfPhaseMaxAux_eq_of_nonneg E Δ ha.1, ← halfPhaseMaxAux_eq_of_nonneg E Δ hb.1]
  exact halfPhaseMaxAux_strictMonoOn E Δ ha.2 hb.2 hab

theorem halfPhaseMax_strictAntiOn {E Δ : ℝ} (hED : 0 ≤ E + Δ) :
    StrictAntiOn (halfPhaseMax E Δ) (Ici (halfThetaM E Δ)) := fun a ha b hb hab ↦ by
  have hm := halfThetaM_nonneg hED
  rw [← halfPhaseMaxAux_eq_of_nonneg E Δ (hm.trans ha),
    ← halfPhaseMaxAux_eq_of_nonneg E Δ (hm.trans hb)]
  exact halfPhaseMaxAux_strictAntiOn E Δ ha hb hab

theorem halfPhaseMax_at_halfThetaM {α : ℝ} (hα : α ≠ 0) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ) :
    halfPhaseMax E Δ (halfThetaM E Δ) = halfRescaledWA α E Δ σ := by
  have hm := halfThetaM_nonneg hED
  rw [← halfPhaseMaxAux_eq_of_nonneg E Δ hm, halfPhaseMaxAux, halfSaddleW_halfThetaM hα E Δ σ]
  have hsum : halfSaddleW (halfThetaM E Δ) + halfThetaM E Δ = Real.exp ((E + Δ) / 2) :=
    halfSaddleW_add_halfThetaM E Δ
  rw [halfSaddleW_halfThetaM hα E Δ σ] at hsum
  rw [hsum, Real.log_exp]; ring

theorem halfPhaseMax_le_wA {α : ℝ} (hα : α ≠ 0) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) : halfPhaseMax E Δ θ ≤ halfRescaledWA α E Δ σ := by
  rw [← halfPhaseMax_at_halfThetaM hα hED σ]
  have hm := halfThetaM_nonneg hED
  rcases le_total θ (halfThetaM E Δ) with hle | hge
  · exact (halfPhaseMax_strictMonoOn E Δ).monotoneOn ⟨hθ, hle⟩ ⟨hm, le_rfl⟩ hle
  · exact (halfPhaseMax_strictAntiOn hED).antitoneOn le_rfl hge hge

theorem halfPhaseMax_lt_wA_of_ne {α : ℝ} (hα : α ≠ 0) {E Δ : ℝ} (hED : 0 ≤ E + Δ) (σ : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≠ halfThetaM E Δ) :
    halfPhaseMax E Δ θ < halfRescaledWA α E Δ σ := by
  rw [← halfPhaseMax_at_halfThetaM hα hED σ]
  have hm := halfThetaM_nonneg hED
  rcases hθ.lt_or_gt with hlt | hgt
  · exact halfPhaseMax_strictMonoOn E Δ ⟨hθ0, hlt.le⟩ ⟨hm, le_rfl⟩ hlt
  · exact halfPhaseMax_strictAntiOn hED le_rfl hgt.le hgt

end RealPhiAndPhase

end Papers.arxiv_2508_19983
