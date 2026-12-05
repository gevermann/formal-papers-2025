module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_07940.BeamODE
public import Papers.arxiv_2501_07940.ThetaMin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Function `L`, Matching Reduction, and Analytic Bounds

This module formalizes the counting function $L(c, \xi, \theta)$ (and its rescaled form
$L(c, p, \theta)$ with $\xi = p c^4 / 4$), the discontinuity slopes $\theta_1(c, p)$ and
$\theta_2(c, p)$, the parameter curve $p_0(c)$, the matching formulas for $\gamma^2$, $\delta^2$,
and $t_1$, the exact reduction from `IsEvenOneTroughedWave` to integer level sets of $L$, and the
derivative, strict anti-monotonicity, endpoint limits, and range bounds of $L$.

## Main declarations

* `num1`, `denom1`, `num2`, `denom2`, `L1Term`, `L2Term`, `Lxi`, `Lfun`: components and rescaled
  form of the counting function $L$.
* `theta1`, `theta2`, `p0`, `gammaSq`, `deltaSq`, `t1Param`: discontinuity slopes, threshold curve
  $p_0(c) = 4(c^2 - 1)/c^4$, inner amplitudes, and negative crossing time $t_1$.
* `matching_system_of_wave`, `wave_to_theta_injective`, `gluedWave_matching_of_L_eq`: exact
  matching reduction and uniqueness of even one-troughed waves by their interface slope $\theta$.
* `hasDerivAt_L2Term`, `hasDerivAt_Lfun`: exact derivative formulas via Wronskian cancellation.
* `Lfun_strictAntiOn_Iio_theta1`, `Lfun_strictAntiOn_Ioo_theta1_theta2`,
  `Lfun_strictAntiOn_Iio_theta2`, `L2Term_strictAntiOn_Iio_theta2`: strict anti-monotonicity on
  each continuity branch.
* `Lfun_tendsto_atBot`, `Lfun_tendsto_theta1_left`, `Lfun_tendsto_theta1_right`,
  `Lfun_tendsto_theta2_left`, `L2Term_at_theta1_mem_Ioo`, `Lfun_mem_Ioo_of_lt_theta1`,
  `Lfun_mem_Ioo_of_mem_Ioo_theta1_theta2`, `Lfun_mem_Ioo_of_p_le_p0`: endpoint limits and range
  inclusions on each branch.

## Source correspondence

* Section 2 and Section 3 of `arXiv:2501.07940v1`: derivation of the matching system, elimination
  of $\gamma$, $\delta$, and $t_1$ into $L(c, \xi, \theta) = k$, discontinuity analysis at
  $\theta_1, \theta_2$, anti-monotonicity of $L$, and branch range bounds.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2501_07940

/-! ### 1. Counting Function `L`, Thresholds `theta1`/`theta2`, and Parameters -/

/-- Numerator of the arctangent argument in `L1Term`. -/
noncomputable def num1 (c ξ θ : ℝ) : ℝ :=
  kappa2 c ξ * (-(kappa1 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2))

/-- Defining formula for `num1`. -/
theorem num1_def (c ξ θ : ℝ) :
    num1 c ξ θ = kappa2 c ξ * (-(kappa1 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) := rfl

/-- Denominator of the arctangent argument in `L1Term`. -/
noncomputable def denom1 (c ξ θ : ℝ) : ℝ :=
  ξ * (θ * (kappa1 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))

/-- Defining formula for `denom1`. -/
theorem denom1_def (c ξ θ : ℝ) :
    denom1 c ξ θ = ξ * (θ * (kappa1 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) := rfl

/-- Numerator of the arctangent argument in `L2Term` and `t1Param`. -/
noncomputable def num2 (c ξ θ : ℝ) : ℝ :=
  kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2))

/-- Defining formula for `num2`. -/
theorem num2_def (c ξ θ : ℝ) :
    num2 c ξ θ = kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) := rfl

/-- Denominator of the arctangent argument in `L2Term` and `t1Param`. -/
noncomputable def denom2 (c ξ θ : ℝ) : ℝ :=
  ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))

/-- Defining formula for `denom2`. -/
theorem denom2_def (c ξ θ : ℝ) :
    denom2 c ξ θ = ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) := rfl

/-- First summand of the counting function $L(c, \xi, \theta)$. -/
noncomputable def L1Term (c ξ θ : ℝ) : ℝ :=
  1 / 2 + Real.arctan
    (kappa2 c ξ * (-(kappa1 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
      (ξ * (θ * (kappa1 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / Real.pi

/-- Defining formula for `L1Term`. -/
theorem L1Term_def (c ξ θ : ℝ) : L1Term c ξ θ = 1 / 2 + Real.arctan
    (kappa2 c ξ * (-(kappa1 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
      (ξ * (θ * (kappa1 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / Real.pi := rfl

/-- Second summand of the counting function $L(c, \xi, \theta)$. -/
noncomputable def L2Term (c ξ θ : ℝ) : ℝ :=
  (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - Real.arctan
    (kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
      (ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / Real.pi)

/-- Defining formula for `L2Term`. -/
theorem L2Term_def (c ξ θ : ℝ) : L2Term c ξ θ = (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - Real.arctan
    (kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
      (ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / Real.pi) := rfl

/-- Unrescaled counting function $L(c, \xi, \theta) = \mathrm{L1Term} + \mathrm{L2Term}$. -/
noncomputable def Lxi (c ξ θ : ℝ) : ℝ := L1Term c ξ θ + L2Term c ξ θ

/-- Defining formula for `Lxi`. -/
theorem Lxi_def (c ξ θ : ℝ) : Lxi c ξ θ = L1Term c ξ θ + L2Term c ξ θ := rfl

/-- Rescaled counting function $L(c, p, \theta) = L(c, p c^4 / 4, \theta)$. -/
noncomputable def Lfun (c p θ : ℝ) : ℝ := Lxi c (p * c ^ 4 / 4) θ

/-- Defining formula for `Lfun`. -/
theorem Lfun_def (c p θ : ℝ) : Lfun c p θ = Lxi c (p * c ^ 4 / 4) θ := rfl

private lemma L1Term_eq_num1_div_denom1 (c ξ θ : ℝ) :
    L1Term c ξ θ = 1 / 2 + Real.arctan (num1 c ξ θ / denom1 c ξ θ) / Real.pi := rfl

private lemma L1Term_eq_fun (c ξ : ℝ) :
    L1Term c ξ = fun θ ↦ 1 / 2 + Real.arctan (num1 c ξ θ / denom1 c ξ θ) / Real.pi := rfl

private lemma L2Term_eq_num2_div_denom2 (c ξ θ : ℝ) : L2Term c ξ θ =
    (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - Real.arctan (num2 c ξ θ / denom2 c ξ θ) / Real.pi) := rfl

private lemma L2Term_eq_fun (c ξ : ℝ) : L2Term c ξ = fun θ ↦
    (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - Real.arctan (num2 c ξ θ / denom2 c ξ θ) / Real.pi) := rfl

/-- Equivalence between `Lfun c p θ` and the expanded formula in Section 2 of the source
paper. -/
theorem Lfun_eq_paper_form (c p θ : ℝ) :
    Lfun c p θ = (1 + kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4)) / 2 +
      Real.arctan (kappa2 c (p * c ^ 4 / 4) * (-(kappa1 c (p * c ^ 4 / 4)) ^ 2 + p * c ^ 4 / 4 +
        p * c ^ 4 / 4 * θ * Real.sqrt (2 - c ^ 2)) / (p * c ^ 4 / 4 *
        (θ * (kappa1 c (p * c ^ 4 / 4)) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) /
        Real.pi -
      (kappa2 c (p * c ^ 4 / 4) / (kappa1 c (p * c ^ 4 / 4) * Real.pi)) *
        Real.arctan (kappa1 c (p * c ^ 4 / 4) * (-(kappa2 c (p * c ^ 4 / 4)) ^ 2 + p * c ^ 4 / 4 +
          p * c ^ 4 / 4 * θ * Real.sqrt (2 - c ^ 2)) / (p * c ^ 4 / 4 *
          (θ * (kappa2 c (p * c ^ 4 / 4)) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) := by
  rw [Lfun_def, Lxi_def, L1Term_eq_num1_div_denom1, L2Term_eq_num2_div_denom2,
    num1_def, denom1_def, num2_def, denom2_def]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- First discontinuity slope $\theta_1(c, p)$ of the counting function $L$. -/
noncomputable def theta1 (c p : ℝ) : ℝ :=
  -2 * Real.sqrt (2 - c ^ 2) / (2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p))

/-- Defining formula for `theta1`. -/
theorem theta1_def (c p : ℝ) :
    theta1 c p = -2 * Real.sqrt (2 - c ^ 2) / (2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p)) := rfl

/-- Second discontinuity slope $\theta_2(c, p)$ of the counting function $L$. -/
noncomputable def theta2 (c p : ℝ) : ℝ :=
  -2 * Real.sqrt (2 - c ^ 2) / (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p))

/-- Defining formula for `theta2`. -/
theorem theta2_def (c p : ℝ) :
    theta2 c p = -2 * Real.sqrt (2 - c ^ 2) / (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p)) := rfl

/-- Threshold curve $p_0(c) = 4(c^2 - 1)/c^4$ separating the sign of $\theta_1(c, p)$. -/
noncomputable def p0 (c : ℝ) : ℝ := 4 / c ^ 4 * (c ^ 2 - 1)

/-- Defining formula for `p0`. -/
theorem p0_def (c : ℝ) : p0 c = 4 / c ^ 4 * (c ^ 2 - 1) := rfl

/-- Squared amplitude $\gamma^2$ of the $\cos(\kappa_1 t)$ mode in the inner profile $z_2$. -/
noncomputable def gammaSq (c ξ θ : ℝ) : ℝ :=
  ((ξ - 1) * (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) + 2 * θ ^ 2 * ξ)) /
    (ξ * (c ^ 4 - 4 * ξ) * (-c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)))

/-- Defining formula for `gammaSq`. -/
theorem gammaSq_def (c ξ θ : ℝ) :
    gammaSq c ξ θ = ((ξ - 1) * (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) + 2 * θ ^ 2 * ξ)) /
      (ξ * (c ^ 4 - 4 * ξ) * (-c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ))) := rfl

/-- Squared amplitude $\delta^2$ of the $\cos(\kappa_2 t)$ mode in the inner profile $z_2$. -/
noncomputable def deltaSq (c ξ θ : ℝ) : ℝ :=
  ((ξ - 1) * (-c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) - 2 * θ ^ 2 * ξ)) /
    (ξ * (c ^ 4 - 4 * ξ) * (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)))

/-- Defining formula for `deltaSq`. -/
theorem deltaSq_def (c ξ θ : ℝ) :
    deltaSq c ξ θ = ((ξ - 1) * (-c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) - 2 * θ ^ 2 * ξ)) /
      (ξ * (c ^ 4 - 4 * ξ) * (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ))) := rfl

/-- Explicit negative crossing time $t_1(c, \xi, \theta) \in (-\pi / \kappa_1, 0)$ determined by
the matching equations. -/
noncomputable def t1Param (c ξ θ : ℝ) : ℝ :=
  Real.arctan (kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
    (ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / kappa1 c ξ -
    Real.pi / (2 * kappa1 c ξ)

/-- Defining formula for `t1Param`. -/
theorem t1Param_def (c ξ θ : ℝ) : t1Param c ξ θ =
    Real.arctan (kappa1 c ξ * (-(kappa2 c ξ) ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) /
      (ξ * (θ * (kappa2 c ξ) ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)))) / kappa1 c ξ -
      Real.pi / (2 * kappa1 c ξ) := rfl

private lemma t1Param_eq_num2_div_denom2 (c ξ θ : ℝ) : t1Param c ξ θ =
    Real.arctan (num2 c ξ θ / denom2 c ξ θ) / kappa1 c ξ - Real.pi / (2 * kappa1 c ξ) := rfl

/-! ### 2. Basic Inequalities, Factorizations, and Wronskian Identities -/

private lemma xi_pos_of_p {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) : 0 < p * c ^ 4 / 4 := by
  positivity

private lemma xi_lt_of_p {c p : ℝ} (hc0 : 0 < c) (hp1 : p < 1) : p * c ^ 4 / 4 < c ^ 4 / 4 := by
  nlinarith [show (0 : ℝ) < c ^ 4 by positivity]

private lemma xi_lt_one {c ξ : ℝ} (hc2 : c ^ 2 < 2) (hξ : ξ < c ^ 4 / 4) : ξ < 1 := by
  linarith [show c ^ 4 < 4 by nlinarith [sq_nonneg c]]

private lemma c_ne_zero_of_xi {c ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) : c ≠ 0 := by
  intro h; rw [h] at hξ; norm_num at hξ; linarith

private lemma disc_pos {c ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    0 < kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2 := by
  rw [kappa2_sq_sub_kappa1_sq hξ0.le]; exact Real.sqrt_pos.mpr (by linarith)

private lemma kappa1_sq_eq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    kappa1 c ξ ^ 2 = (c ^ 2 - Real.sqrt (c ^ 4 - 4 * ξ)) / 2 := by
  linarith [kappa1_sq_add_kappa2_sq (c := c) hξ0, kappa2_sq_sub_kappa1_sq (c := c) hξ0]

private lemma kappa2_sq_eq {c ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    kappa2 c ξ ^ 2 = (c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ)) / 2 := by
  linarith [kappa1_sq_add_kappa2_sq (c := c) hξ0, kappa2_sq_sub_kappa1_sq (c := c) hξ0]

private lemma sqrt_disc_eq_p (c p : ℝ) :
    Real.sqrt (c ^ 4 - 4 * (p * c ^ 4 / 4)) = c ^ 2 * Real.sqrt (1 - p) := by
  rw [show c ^ 4 - 4 * (p * c ^ 4 / 4) = (c ^ 2) ^ 2 * (1 - p) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]

private lemma denom1_factor {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (θ : ℝ) :
    denom1 c (p * c ^ 4 / 4) θ = (p * c ^ 4 / 4) / 2 *
      ((2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p)) * θ + 2 * Real.sqrt (2 - c ^ 2)) := by
  rw [denom1_def, kappa1_sq_eq (xi_pos_of_p hc0 hp0).le, sqrt_disc_eq_p]; ring

private lemma denom2_factor {c p : ℝ} (hc0 : 0 < c) (hp0 : 0 < p) (θ : ℝ) :
    denom2 c (p * c ^ 4 / 4) θ = (p * c ^ 4 / 4) / 2 *
      ((2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p)) * θ + 2 * Real.sqrt (2 - c ^ 2)) := by
  rw [denom2_def, kappa2_sq_eq (xi_pos_of_p hc0 hp0).le, sqrt_disc_eq_p]; ring

private lemma denom2_coeff_pos {c : ℝ} (hc2 : c ^ 2 < 2) (p : ℝ) :
    0 < 2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p) := by
  linarith [show 0 ≤ c ^ 2 * Real.sqrt (1 - p) by positivity]

private lemma denom1_coeff_sign {c p : ℝ} (hc0 : 0 < c) (hp1 : p ≤ 1) :
    (2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p)) * (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p)) =
      c ^ 4 * (p - p0 c) := by
  have hsq : (2 - c ^ 2) ^ 2 - (c ^ 2 * Real.sqrt (1 - p)) ^ 2 = c ^ 4 * (p - p0 c) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), p0_def]; field_simp [(by positivity : c ^ 4 ≠ 0)]; ring
  nlinarith

private lemma denom1_coeff_pos_iff {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp1 : p ≤ 1) :
    0 < 2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p) ↔ p0 c < p := by
  have hA := denom2_coeff_pos hc2 p; have hd := denom1_coeff_sign hc0 hp1
  exact ⟨fun h ↦ by have : 0 < c ^ 4 * (p - p0 c) := hd ▸ mul_pos h hA; nlinarith [pow_pos hc0 4],
    fun hp ↦ pos_of_mul_pos_left (hd.symm ▸ mul_pos (pow_pos hc0 4) (sub_pos.mpr hp)) hA.le⟩

private lemma denom1_coeff_neg_iff {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp1 : p ≤ 1) :
    2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p) < 0 ↔ p < p0 c := by
  have hA := denom2_coeff_pos hc2 p; have hd := denom1_coeff_sign hc0 hp1
  exact ⟨fun h ↦ by nlinarith [mul_neg_of_neg_of_pos h hA, pow_pos hc0 4],
    fun hp ↦ by nlinarith [mul_neg_of_pos_of_neg (pow_pos hc0 4) (sub_neg.mpr hp)]⟩

private lemma denom1_coeff_eq_zero_iff {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp1 : p ≤ 1) :
    2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p) = 0 ↔ p = p0 c := by
  have hA := denom2_coeff_pos hc2 p; have hd := denom1_coeff_sign hc0 hp1
  exact ⟨fun h ↦ by linarith [(mul_eq_zero.mp (by rw [← hd, h, zero_mul] :
      c ^ 4 * (p - p0 c) = 0)).resolve_left (pow_pos hc0 4).ne'],
    fun hp ↦ (mul_eq_zero.mp (by rw [hd, hp, sub_self, mul_zero])).resolve_right hA.ne'⟩

/-- Upper bound $\theta_2(c, p) < -\sqrt{2 - c^2}$ for $0 < c$, $c^2 < 2$, and $0 < p$. -/
theorem theta2_lt_neg_sqrt {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) :
    theta2 c p < -Real.sqrt (2 - c ^ 2) := by
  rw [theta2_def]; have hden_pos := denom2_coeff_pos hc2 p
  have hsqrt_lt : Real.sqrt (1 - p) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hden_lt : 2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p) < 2 := by
    nlinarith [sq_pos_of_ne_zero hc0.ne']
  rw [div_lt_iff₀ hden_pos]; nlinarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 - c ^ 2)]

/-- Negativity $\theta_2(c, p) < 0$ for $c^2 < 2$. -/
theorem theta2_neg {c p : ℝ} (hc2 : c ^ 2 < 2) : theta2 c p < 0 := by
  rw [theta2_def]
  exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 - c ^ 2)])
    (denom2_coeff_pos hc2 p)

/-- Strict ordering $\theta_1(c, p) < \theta_2(c, p)$ when $p > p_0(c)$. -/
theorem theta1_lt_theta2_of_p_gt_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp1 : p < 1) (hp : p0 c < p) : theta1 c p < theta2 c p := by
  rw [theta1_def, theta2_def]
  have h1 := (denom1_coeff_pos_iff hc0 hc2 hp1.le).mpr hp; have h2 := denom2_coeff_pos hc2 p
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2 - c ^ 2))
    (mul_pos (sq_pos_of_ne_zero hc0.ne') (Real.sqrt_pos.mpr (by linarith : 0 < 1 - p)))]

/-- Positivity $\theta_1(c, p) > 0$ when $p < p_0(c)$. -/
theorem theta1_pos_of_p_lt_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp1 : p ≤ 1) (hp : p < p0 c) : 0 < theta1 c p := by
  rw [theta1_def]
  exact div_pos_of_neg_of_neg (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 - c ^ 2)])
    ((denom1_coeff_neg_iff hc0 hc2 hp1).mpr hp)

/-- Vanishing characterization of `denom1 c (p * c ^ 4 / 4) θ` when $p \ne p_0(c)$. -/
theorem denom1_eq_zero_iff {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p ≠ p0 c) (θ : ℝ) : denom1 c (p * c ^ 4 / 4) θ = 0 ↔ θ = theta1 c p := by
  rw [denom1_factor hc0 hp0, theta1_def]
  have hξ_half : 0 < (p * c ^ 4 / 4) / 2 := div_pos (xi_pos_of_p hc0 hp0) two_pos
  have hA_ne := mt (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mp hp
  exact ⟨fun h ↦ eq_div_of_mul_eq hA_ne (by linarith [(mul_eq_zero.mp h).resolve_left hξ_half.ne']),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hA_ne]; ring⟩

private lemma denom1_ne_zero_of_ne_theta1 {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ ≠ theta1 c p) : denom1 c (p * c ^ 4 / 4) θ ≠ 0 := by
  by_cases hp : p = p0 c
  · rw [denom1_factor hc0 hp0, (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mpr hp, zero_mul, zero_add]
    have hξ0 := xi_pos_of_p hc0 hp0
    have hs_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith); positivity
  · exact mt (denom1_eq_zero_iff hc0 hc2 hp0 hp1 hp θ).mp hθ

private lemma denom1_neg_of_lt_theta1 {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) (hθ : θ < theta1 c p) :
    denom1 c (p * c ^ 4 / 4) θ < 0 := by
  rw [denom1_factor hc0 hp0]; have hA := (denom1_coeff_pos_iff hc0 hc2 hp1.le).mpr hp
  rw [theta1_def, lt_div_iff₀ hA] at hθ
  exact mul_neg_of_pos_of_neg (div_pos (xi_pos_of_p hc0 hp0) two_pos) (by linarith)

private lemma denom1_pos_of_gt_theta1 {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) (hθ : theta1 c p < θ) :
    0 < denom1 c (p * c ^ 4 / 4) θ := by
  rw [denom1_factor hc0 hp0]; have hA := (denom1_coeff_pos_iff hc0 hc2 hp1.le).mpr hp
  rw [theta1_def, div_lt_iff₀ hA] at hθ
  exact mul_pos (div_pos (xi_pos_of_p hc0 hp0) two_pos) (by linarith)

private lemma denom2_eq_zero_iff {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (θ : ℝ) : denom2 c (p * c ^ 4 / 4) θ = 0 ↔ θ = theta2 c p := by
  rw [denom2_factor hc0 hp0, theta2_def]
  have hξ_half : 0 < (p * c ^ 4 / 4) / 2 := div_pos (xi_pos_of_p hc0 hp0) two_pos
  have hA := denom2_coeff_pos hc2 p; exact ⟨fun h ↦ eq_div_of_mul_eq hA.ne'
      (by linarith [(mul_eq_zero.mp h).resolve_left hξ_half.ne']),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hA.ne']; ring⟩

/-- Strict negativity of `denom2` for $\theta < \theta_2(c, p)$. -/
theorem denom2_lt_zero {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    {θ : ℝ} (hθ : θ < theta2 c p) : denom2 c (p * c ^ 4 / 4) θ < 0 := by
  rw [denom2_factor hc0 hp0]; have hA := denom2_coeff_pos hc2 p
  rw [theta2_def, lt_div_iff₀ hA] at hθ
  exact mul_neg_of_pos_of_neg (div_pos (xi_pos_of_p hc0 hp0) two_pos) (by linarith)

private lemma gammaSq_eq_kappa {c ξ θ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    gammaSq c ξ θ = kappa2 c ξ ^ 2 * (1 - ξ) * (1 + kappa1 c ξ ^ 2 * θ ^ 2) /
      (ξ * kappa1 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) := by
  have hk1 := kappa1_pos hξ0 hξ.le; have hdisc := disc_pos hξ0 hξ
  have h4 := (kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ.le).symm
  rw [gammaSq_def, show c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) = 2 * kappa2 c ξ ^ 2 by
      rw [kappa2_sq_eq hξ0.le]; ring, show -c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) =
      -2 * kappa1 c ξ ^ 2 by rw [kappa1_sq_eq hξ0.le]; ring, show c ^ 4 - 4 * ξ =
      (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2 by rw [kappa2_sq_sub_kappa1_sq hξ0.le,
        Real.sq_sqrt (by linarith)]]
  field_simp [hξ0.ne', hk1.ne', hdisc.ne']; linear_combination (ξ - 1) * θ ^ 2 * (-h4)

private lemma deltaSq_eq_kappa {c ξ θ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    deltaSq c ξ θ = kappa1 c ξ ^ 2 * (1 - ξ) * (1 + kappa2 c ξ ^ 2 * θ ^ 2) /
      (ξ * kappa2 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) := by
  have hk2 := kappa2_pos (ξ := ξ) (c_ne_zero_of_xi hξ0 hξ); have hdisc := disc_pos hξ0 hξ
  have h4 := (kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ.le).symm
  rw [deltaSq_def, show c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) = 2 * kappa2 c ξ ^ 2 by
      rw [kappa2_sq_eq hξ0.le]; ring, show -c ^ 2 + Real.sqrt (c ^ 4 - 4 * ξ) =
      -2 * kappa1 c ξ ^ 2 by rw [kappa1_sq_eq hξ0.le]; ring, show c ^ 4 - 4 * ξ =
      (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2 by rw [kappa2_sq_sub_kappa1_sq hξ0.le,
        Real.sq_sqrt (by linarith)]]
  field_simp [hξ0.ne', hk2.ne', hdisc.ne']; linear_combination (1 - ξ) * θ ^ 2 * h4

private lemma num_sq_add_denom_sq_aux {c ξ θ a b : ℝ} (hc2 : c ^ 2 ≤ 2)
    (hsum : a ^ 2 + b ^ 2 = c ^ 2) (hmul : a ^ 2 * b ^ 2 = ξ) :
    (a * (-b ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2))) ^ 2 +
        (ξ * (θ * b ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))) ^ 2 =
      ξ * b ^ 2 * (1 - ξ) * (1 + a ^ 2 * θ ^ 2) := by
  have hs : Real.sqrt (2 - c ^ 2) ^ 2 = 2 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hbc : b ^ 2 + (1 - c ^ 2) = 1 - a ^ 2 := by linarith
  have ha_char : a ^ 4 - c ^ 2 * a ^ 2 + ξ = 0 := by
    rw [show a ^ 4 - c ^ 2 * a ^ 2 + ξ = a ^ 4 - (a ^ 2 + b ^ 2) * a ^ 2 + a ^ 2 * b ^ 2 by
      rw [hsum, hmul]]; ring
  have h_th2 : a ^ 2 * ξ ^ 2 * Real.sqrt (2 - c ^ 2) ^ 2 +
      ξ ^ 2 * (b ^ 2 + (1 - c ^ 2)) ^ 2 - ξ * b ^ 2 * (1 - ξ) * a ^ 2 = 0 := by
    rw [hs, hbc, show ξ * b ^ 2 * (1 - ξ) * a ^ 2 = ξ * (a ^ 2 * b ^ 2) * (1 - ξ) by ring, hmul,
      show a ^ 2 * ξ ^ 2 * (2 - c ^ 2) + ξ ^ 2 * (1 - a ^ 2) ^ 2 - ξ * ξ * (1 - ξ) =
        ξ ^ 2 * (a ^ 4 - c ^ 2 * a ^ 2 + ξ) by ring, ha_char, mul_zero]
  have h_th1 : 2 * a ^ 2 * (-b ^ 2 + ξ) * ξ * Real.sqrt (2 - c ^ 2) +
      2 * ξ ^ 2 * Real.sqrt (2 - c ^ 2) * (b ^ 2 + (1 - c ^ 2)) = 0 := by
    rw [hbc, show 2 * a ^ 2 * (-b ^ 2 + ξ) * ξ * Real.sqrt (2 - c ^ 2) +
      2 * ξ ^ 2 * Real.sqrt (2 - c ^ 2) * (1 - a ^ 2) =
      2 * ξ * Real.sqrt (2 - c ^ 2) * (-(a ^ 2 * b ^ 2) + ξ) by ring, hmul]; ring
  have h_th0 : a ^ 2 * (-b ^ 2 + ξ) ^ 2 + ξ ^ 2 * Real.sqrt (2 - c ^ 2) ^ 2 -
      ξ * b ^ 2 * (1 - ξ) = 0 := by
    rw [hs, show a ^ 2 * (-b ^ 2 + ξ) ^ 2 + ξ ^ 2 * (2 - c ^ 2) - ξ * b ^ 2 * (1 - ξ) =
      (a ^ 2 * b ^ 2) * b ^ 2 - 2 * (a ^ 2 * b ^ 2) * ξ + ξ ^ 2 * (a ^ 2 + 2 - c ^ 2) -
        ξ * b ^ 2 + ξ ^ 2 * b ^ 2 by ring, hmul,
      show ξ * b ^ 2 - 2 * ξ * ξ + ξ ^ 2 * (a ^ 2 + 2 - c ^ 2) - ξ * b ^ 2 + ξ ^ 2 * b ^ 2 =
        ξ ^ 2 * ((a ^ 2 + b ^ 2) - c ^ 2) by ring, hsum, sub_self, mul_zero]
  linear_combination θ ^ 2 * h_th2 + θ * h_th1 + h_th0

private lemma num1_sq_add_denom1_sq {c ξ θ : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ c ^ 4 / 4) : num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2 =
      ξ * kappa1 c ξ ^ 2 * (1 - ξ) * (1 + kappa2 c ξ ^ 2 * θ ^ 2) := by
  rw [num1_def, denom1_def]
  exact num_sq_add_denom_sq_aux hc2 (by linarith [kappa1_sq_add_kappa2_sq (c := c) hξ0])
    (by linarith [kappa1_sq_mul_kappa2_sq hξ0 hξ])

private lemma num2_sq_add_denom2_sq {c ξ θ : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ c ^ 4 / 4) : num2 c ξ θ ^ 2 + denom2 c ξ θ ^ 2 =
      ξ * kappa2 c ξ ^ 2 * (1 - ξ) * (1 + kappa1 c ξ ^ 2 * θ ^ 2) := by
  rw [num2_def, denom2_def]
  exact num_sq_add_denom_sq_aux hc2 (kappa1_sq_add_kappa2_sq hξ0) (kappa1_sq_mul_kappa2_sq hξ0 hξ)

/-- Strict positivity $\delta^2 > 0$ for $c^2 < 2$ and $0 < \xi < c^4 / 4$. -/
theorem deltaSq_pos {c ξ : ℝ} (hc2 : c ^ 2 < 2) (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) (θ : ℝ) :
    0 < deltaSq c ξ θ := by
  rw [deltaSq_eq_kappa hξ0 hξ]; have hξ1 : 0 < 1 - ξ := sub_pos.mpr (xi_lt_one hc2 hξ)
  have hk1 := kappa1_pos hξ0 hξ.le; have hk2 := kappa2_pos (ξ := ξ) (c_ne_zero_of_xi hξ0 hξ)
  have hdisc := disc_pos hξ0 hξ; positivity

/-- Strict amplitude dominance $\gamma^2 > \delta^2$ ($|\gamma| > |\delta| > 0$) for
$c^2 < 2$ and $0 < \xi < c^4 / 4$. -/
theorem gammaSq_gt_deltaSq {c ξ : ℝ} (hc2 : c ^ 2 < 2) (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4)
    (θ : ℝ) : deltaSq c ξ θ < gammaSq c ξ θ := by
  rw [deltaSq_eq_kappa hξ0 hξ, gammaSq_eq_kappa hξ0 hξ]
  have hξ1 : 0 < 1 - ξ := sub_pos.mpr (xi_lt_one hc2 hξ)
  have hc0 := c_ne_zero_of_xi hξ0 hξ; have hk1 := kappa1_pos hξ0 hξ.le
  have hk2 := kappa2_pos (ξ := ξ) hc0; have hdisc := disc_pos hξ0 hξ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : kappa2 c ξ ^ 2 * (1 - ξ) * (1 + kappa1 c ξ ^ 2 * θ ^ 2) *
        (ξ * kappa2 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) -
      kappa1 c ξ ^ 2 * (1 - ξ) * (1 + kappa2 c ξ ^ 2 * θ ^ 2) *
        (ξ * kappa1 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) =
      ξ * (1 - ξ) * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 3 * (c ^ 2 + ξ * θ ^ 2) := by
    rw [show kappa2 c ξ ^ 2 * (1 - ξ) * (1 + kappa1 c ξ ^ 2 * θ ^ 2) *
          (ξ * kappa2 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) -
        kappa1 c ξ ^ 2 * (1 - ξ) * (1 + kappa2 c ξ ^ 2 * θ ^ 2) *
          (ξ * kappa1 c ξ ^ 2 * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 2) =
        ξ * (1 - ξ) * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 3 *
          ((kappa1 c ξ ^ 2 + kappa2 c ξ ^ 2) + kappa1 c ξ ^ 2 * kappa2 c ξ ^ 2 * θ ^ 2) by ring,
      kappa1_sq_add_kappa2_sq hξ0.le, kappa1_sq_mul_kappa2_sq hξ0.le hξ.le]
  linarith [show 0 < ξ * (1 - ξ) * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ^ 3 * (c ^ 2 + ξ * θ ^ 2) by
    have : 0 < c ^ 2 := sq_pos_of_ne_zero hc0; positivity]

/-- Crossing time localization $t_1(c, \xi, \theta) \in (-\pi / \kappa_1(c, \xi), 0)$ for
$0 < \xi \le c^4 / 4$. -/
theorem t1Param_mem_Ioo {c ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ c ^ 4 / 4) (θ : ℝ) :
    t1Param c ξ θ ∈ Set.Ioo (-Real.pi / kappa1 c ξ) 0 := by
  have hk1 := kappa1_pos hξ0 hξ
  obtain ⟨hlo, hhi⟩ := Real.arctan_mem_Ioo (num2 c ξ θ / denom2 c ξ θ)
  rw [t1Param_eq_num2_div_denom2]; refine ⟨?_, ?_⟩
  · rw [← sub_pos, show Real.arctan (num2 c ξ θ / denom2 c ξ θ) / kappa1 c ξ -
      Real.pi / (2 * kappa1 c ξ) - -Real.pi / kappa1 c ξ =
      (Real.arctan (num2 c ξ θ / denom2 c ξ θ) + Real.pi / 2) / kappa1 c ξ by
      field_simp [hk1.ne']; ring]; exact div_pos (by linarith) hk1
  · rw [show Real.arctan (num2 c ξ θ / denom2 c ξ θ) / kappa1 c ξ - Real.pi / (2 * kappa1 c ξ) =
      (Real.arctan (num2 c ξ θ / denom2 c ξ θ) - Real.pi / 2) / kappa1 c ξ by
      field_simp [hk1.ne']]; exact div_neg_of_neg_of_pos (by linarith) hk1

private lemma L2Term_eq_neg_kappa2_mul_t1Param {c ξ θ : ℝ} (hk1 : kappa1 c ξ ≠ 0) :
    L2Term c ξ θ = -(kappa2 c ξ * t1Param c ξ θ / Real.pi) := by
  rw [L2Term_eq_num2_div_denom2, t1Param_eq_num2_div_denom2]
  field_simp [hk1, Real.pi_ne_zero]; ring

/-! ### 3. Exact Matching Reduction and Slope Injectivity -/

private lemma eqOn_iteratedDerivWithin {s : Set ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g s) :
    ∀ k : ℕ, Set.EqOn (iteratedDerivWithin k f s) (iteratedDerivWithin k g s) s
  | 0 => fun _ hx ↦ by simp [hfg hx]
  | k + 1 => fun _ hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    exact derivWithin_congr (eqOn_iteratedDerivWithin hfg k) (eqOn_iteratedDerivWithin hfg k hx)

private lemma eqOn_iteratedDeriv_of_uniqueDiffOn {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (hfg : Set.EqOn f g s)
    {x : ℝ} (hx : x ∈ s) {k : ℕ} (hk : k ≤ 4) : iteratedDeriv k f x = iteratedDeriv k g x := by
  have hk' : (k : WithTop ℕ∞) ≤ (4 : ℕ) := by exact_mod_cast hk
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs (hf.contDiffAt.of_le hk') hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hs (hg.contDiffAt.of_le hk') hx]
  exact eqOn_iteratedDerivWithin hfg k hx

private lemma wave_crossing_data {c ξ : ℝ} (hc2 : c ^ 2 < 2) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c ξ z) {t₁ : ℝ} (ht₁_neg : t₁ < 0) (ht₁ : z t₁ = -1) :
    (∀ t < t₁, -1 < z t) ∧ (∀ t ∈ Set.Ioo t₁ (-t₁), z t < -1) ∧
      (∀ t ≤ t₁, z t = z1Profile c t₁ (deriv z t₁) t) ∧
      (∀ t ∈ Set.Icc t₁ (-t₁),
        iteratedDeriv 4 z t + c ^ 2 * iteratedDeriv 2 z t + ξ * z t = 1 - ξ) := by
  obtain ⟨t₀, ⟨_, ht₀_set, ht₀_lt, ht₀_mid, _⟩, _⟩ :=
    evenOneTroughed_crossing_structure hz hc2
  have ht₁_eq : t₁ = t₀ := by
    have hmem : t₁ ∈ ({t₀, -t₀} : Set ℝ) := by rw [← ht₀_set]; exact ht₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.elim id fun h ↦ by linarith
  subst ht₁_eq; obtain ⟨⟨hz_cd, hz_ode, hz_lim, _⟩, hz_even, _⟩ := hz
  refine ⟨ht₀_lt, ht₀_mid, eq_z1Profile_of_ode_decay hc2 hz_cd (fun t ht ↦ ?_)
      (hz_lim.mono_left atBot_le_cocompact) ht₁, fun t ht ↦ ?_⟩
  · have hge : -1 ≤ z t := ht.eq_or_lt.elim (fun h ↦ h ▸ ht₁.ge) fun h ↦ (ht₀_lt t h).le
    have h := hz_ode t
    rw [max_eq_left (by linarith), max_eq_right (by linarith), mul_zero, sub_zero] at h; linarith
  · have hle : z t ≤ -1 := ht.1.eq_or_lt.elim (fun h ↦ h ▸ ht₁.le) fun h1 ↦
      ht.2.eq_or_lt.elim (fun h2 ↦ by rw [h2, hz_even, ht₁]) fun h2 ↦ (ht₀_mid t ⟨h1, h2⟩).le
    have h := hz_ode t; rw [max_eq_right (by linarith), max_eq_left (by linarith)] at h; linarith

private lemma deriv_neg_of_left_gt_right_lt {c t₁ : ℝ} (hc2 : c ^ 2 < 2) (ht₁ : t₁ < 0)
    {z : ℝ → ℝ} (hz_cd : ContDiff ℝ 4 z) (hzt₁ : z t₁ = -1)
    (hz_left : ∀ t ≤ t₁, z t = z1Profile c t₁ (deriv z t₁) t)
    (hz_mid : ∀ t ∈ Set.Ioo t₁ (-t₁), z t < -1) : deriv z t₁ < 0 := by
  let θ := deriv z t₁; have hle : θ ≤ 0 := by
    let u : ℕ → ℝ := fun n ↦ t₁ + (-t₁) / ((n : ℝ) + 2)
    have hdiv : Tendsto (fun n : ℕ ↦ (-t₁) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_lim : Tendsto u atTop (nhds t₁) := by simpa [u] using tendsto_const_nhds.add hdiv
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo t₁ (-t₁) := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 := div_pos (neg_pos.mpr ht₁) hn
      have h2 : (-t₁) / ((n : ℝ) + 2) < -t₁ := (div_lt_iff₀ hn).mpr (by nlinarith)
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have hslope_lim : Tendsto (fun n : ℕ ↦ (z (u n) - z t₁) / (u n - t₁)) atTop (nhds θ) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hz_cd.differentiable (by norm_num) t₁).hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
          (Eventually.of_forall fun n ↦ (hu_mem n).1.ne'))).congr
        fun n ↦ by simp [Function.comp_apply, slope_def_field]
    exact le_of_tendsto hslope_lim (Eventually.of_forall fun n ↦ (div_neg_of_neg_of_pos
      (by linarith [hz_mid (u n) (hu_mem n)]) (sub_pos.mpr (hu_mem n).1)).le)
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hz2_eq : iteratedDeriv 2 z t₁ = 1 := by
    have h2 := eqOn_iteratedDeriv_of_uniqueDiffOn (uniqueDiffOn_Iic t₁) hz_cd
      (contDiff_z1Profile c t₁ θ) hz_left (Set.mem_Iic.mpr le_rfl) (k := 2) (by norm_num)
    rw [h2, iteratedDeriv_two_z1Profile_self hc2.le]; dsimp only [θ]; rw [hzero, zero_mul, add_zero]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hz_cd.continuous_iteratedDeriv 2 (by norm_num)).continuousAt.eventually
      (Ioi_mem_nhds (by linarith : 0 < iteratedDeriv 2 z t₁)))
  let r : ℝ := min (δ / 2) ((-t₁) / 2)
  have hr_pos := lt_min (half_pos hδ_pos) (half_pos (neg_pos.mpr ht₁))
  have htr : t₁ ≤ t₁ + r := by linarith
  have hderiv_mono : StrictMonoOn (deriv z) (Set.Icc t₁ (t₁ + r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ (t₁ + r))
      ((hz_cd.continuous_iteratedDeriv 1 (by norm_num)).congr fun x ↦ by
        simp [iteratedDeriv_one]).continuousOn fun x hx ↦ ?_
    rw [show deriv (deriv z) x = iteratedDeriv 2 z x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    apply hδ_ball; rw [Real.dist_eq, abs_of_nonneg (by linarith [(interior_subset hx).1])]
    linarith [(interior_subset hx).2, min_le_left (δ / 2) ((-t₁) / 2)]
  have hz_mono : StrictMonoOn z (Set.Icc t₁ (t₁ + r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₁ (t₁ + r))
      (hz_cd.continuous_iteratedDeriv 0 (by norm_num)).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx; linarith [hzero, hderiv_mono ⟨le_rfl, htr⟩ ⟨hx.1.le, hx.2.le⟩ hx.1]
  linarith [hz_mono ⟨le_rfl, htr⟩ ⟨htr, le_rfl⟩ (by linarith),
    hz_mid (t₁ + r) ⟨by linarith, by linarith [min_le_right (δ / 2) ((-t₁) / 2)]⟩]

private lemma z1Profile_sub_div_om_eq_neg_tailProfile (c t₁ θ u : ℝ) :
    z1Profile c t₁ θ (t₁ - u / om c) = -tailProfile c θ u := by
  have hom_ne := (om_pos c).ne'; rw [z1Profile_apply, tailProfile_def, ← lam_def, ← om_def]
  rw [show om c * (t₁ - u / om c - t₁) = -u by field_simp [hom_ne]; ring,
    show lam c * (t₁ - u / om c - t₁) =
      -(Real.sqrt (2 - c ^ 2) / Real.sqrt (2 + c ^ 2)) * u by
      rw [lam_def, om_def]; field_simp [hom_ne]; ring, Real.cos_neg, Real.sin_neg]; ring

private lemma matching_eqs_to_trig {c ξ t₁ θ γ δ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4)
    (hm0 : z2Profile c ξ γ δ t₁ = -1) (hm1 : deriv (z2Profile c ξ γ δ) t₁ = θ)
    (hm2 : iteratedDeriv 2 (z2Profile c ξ γ δ) t₁ = 1 + θ * Real.sqrt (2 - c ^ 2))
    (hm3 : iteratedDeriv 3 (z2Profile c ξ γ δ) t₁ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) :
    γ * Real.cos (kappa1 c ξ * t₁) =
        num2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) ∧
      γ * Real.sin (kappa1 c ξ * t₁) =
        -denom2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) ∧
      δ * Real.cos (kappa2 c ξ * t₁) =
        -num1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) ∧
      δ * Real.sin (kappa2 c ξ * t₁) =
        denom1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) := by
  have hk1 := kappa1_pos hξ0 hξ.le; have hk2 := kappa2_pos (ξ := ξ) (c_ne_zero_of_xi hξ0 hξ)
  have hdisc := disc_pos hξ0 hξ
  rw [z2Profile_apply] at hm0; rw [deriv_z2Profile] at hm1
  rw [iteratedDeriv_two_z2Profile] at hm2; rw [iteratedDeriv_three_z2Profile] at hm3
  rw [num1_def, denom1_def, num2_def, denom2_def]
  have heq0 : ξ * (γ * Real.cos (kappa1 c ξ * t₁) + δ * Real.cos (kappa2 c ξ * t₁)) = -1 := by
    have : ξ * ((1 - ξ) / ξ) = 1 - ξ := mul_div_cancel₀ _ hξ0.ne'
    linarith [congrArg (· * ξ) hm0, show (γ * Real.cos (kappa1 c ξ * t₁) +
      δ * Real.cos (kappa2 c ξ * t₁) + (1 - ξ) / ξ) * ξ = ξ * (γ * Real.cos (kappa1 c ξ * t₁) +
      δ * Real.cos (kappa2 c ξ * t₁)) + ξ * ((1 - ξ) / ξ) by ring]
  have heq2 : γ * kappa1 c ξ ^ 2 * Real.cos (kappa1 c ξ * t₁) +
      δ * kappa2 c ξ ^ 2 * Real.cos (kappa2 c ξ * t₁) = -(1 + θ * Real.sqrt (2 - c ^ 2)) := by
    linarith
  have heq1 : γ * kappa1 c ξ * Real.sin (kappa1 c ξ * t₁) +
      δ * kappa2 c ξ * Real.sin (kappa2 c ξ * t₁) = -θ := by linarith
  have hden1 : kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  have hden2 : kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  refine ⟨eq_div_of_mul_eq hden1 (by
      linear_combination kappa1 c ξ * kappa2 c ξ ^ 2 * heq0 - kappa1 c ξ * ξ * heq2),
    eq_div_of_mul_eq hden1 (by linear_combination ξ * kappa2 c ξ ^ 2 * heq1 - ξ * hm3),
    eq_div_of_mul_eq hden2 (by
      linear_combination -(kappa2 c ξ * kappa1 c ξ ^ 2) * heq0 + kappa2 c ξ * ξ * heq2),
    eq_div_of_mul_eq hden2 (by linear_combination -ξ * kappa1 c ξ ^ 2 * heq1 + ξ * hm3)⟩

private lemma trig_to_matching_eqs {c ξ t₁ θ γ δ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4)
    (h1 : γ * Real.cos (kappa1 c ξ * t₁) =
      num2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)))
    (h2 : γ * Real.sin (kappa1 c ξ * t₁) =
      -denom2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)))
    (h3 : δ * Real.cos (kappa2 c ξ * t₁) =
      -num1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)))
    (h4 : δ * Real.sin (kappa2 c ξ * t₁) =
      denom1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) :
    z2Profile c ξ γ δ t₁ = -1 ∧ deriv (z2Profile c ξ γ δ) t₁ = θ ∧
      iteratedDeriv 2 (z2Profile c ξ γ δ) t₁ = 1 + θ * Real.sqrt (2 - c ^ 2) ∧
      iteratedDeriv 3 (z2Profile c ξ γ δ) t₁ = Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) := by
  have hk1 := kappa1_pos hξ0 hξ.le; have hk2 := kappa2_pos (ξ := ξ) (c_ne_zero_of_xi hξ0 hξ)
  have hdisc := disc_pos hξ0 hξ
  rw [z2Profile_apply, deriv_z2Profile, iteratedDeriv_two_z2Profile, iteratedDeriv_three_z2Profile]
  rw [num2_def] at h1; rw [denom2_def] at h2; rw [num1_def] at h3; rw [denom1_def] at h4
  have hne1 : kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  have hne2 : kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  have h1' := (eq_div_iff hne1).mp h1; have h2' := (eq_div_iff hne1).mp h2
  have h3' := (eq_div_iff hne2).mp h3; have h4' := (eq_div_iff hne2).mp h4
  have hden : kappa1 c ξ * kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  have hden' : ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
  refine ⟨mul_right_cancel₀ hden ?_, mul_right_cancel₀ hden' (by linear_combination -h2' - h4'),
    mul_right_cancel₀ hden (by
      linear_combination -(kappa1 c ξ ^ 2 * kappa2 c ξ) * h1' - kappa1 c ξ * kappa2 c ξ ^ 2 * h3'),
    mul_right_cancel₀ hden' (by linear_combination kappa1 c ξ ^ 2 * h2' + kappa2 c ξ ^ 2 * h4')⟩
  have hlin : (γ * Real.cos (kappa1 c ξ * t₁) + δ * Real.cos (kappa2 c ξ * t₁) + (1 - ξ) / ξ) *
        (kappa1 c ξ * kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) =
      kappa2 c ξ * (γ * Real.cos (kappa1 c ξ * t₁) *
          (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) +
        kappa1 c ξ * (δ * Real.cos (kappa2 c ξ * t₁) *
          (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) +
        kappa1 c ξ * kappa2 c ξ * (1 - ξ) * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) := by
    field_simp [hξ0.ne']
  rw [hlin, h1', h3']; ring

private lemma trig_gamma_sq {c ξ θ : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    (num2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) ^ 2 +
        (-denom2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) ^ 2 =
      gammaSq c ξ θ := by
  have hk1 := kappa1_pos hξ0 hξ.le; have hdisc := disc_pos hξ0 hξ
  rw [div_pow, div_pow, ← add_div, neg_sq, num2_sq_add_denom2_sq hc2 hξ0.le hξ.le,
    gammaSq_eq_kappa hξ0 hξ]; field_simp [hξ0.ne', hk1.ne', hdisc.ne']

private lemma trig_delta_sq {c ξ θ : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) :
    (-num1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) ^ 2 +
        (denom1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))) ^ 2 =
      deltaSq c ξ θ := by
  have hk2 := kappa2_pos (ξ := ξ) (c_ne_zero_of_xi hξ0 hξ); have hdisc := disc_pos hξ0 hξ
  rw [div_pow, div_pow, ← add_div, neg_sq, num1_sq_add_denom1_sq hc2 hξ0.le hξ.le,
    deltaSq_eq_kappa hξ0 hξ]; field_simp [hξ0.ne', hk2.ne', hdisc.ne']

private lemma pos_nat_of_neg_int_mul_pi {m : ℤ} (hm_real : (m : ℝ) < 0) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) = -(m : ℝ) := by
  have hm_neg : m < 0 := by
    by_contra hge; push Not at hge; exact absurd hm_real (not_lt.mpr (by exact_mod_cast hge))
  refine ⟨(-m).toNat, by lia, ?_⟩; exact_mod_cast Int.toNat_of_nonneg (by lia : (0 : ℤ) ≤ -m)

private lemma sq_eq_of_cos_sin_sq {x a b θ : ℝ} (h1 : x * Real.cos θ = a)
    (h2 : x * Real.sin θ = b) : x ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← h1, ← h2]; linear_combination x ^ 2 * (Real.cos_sq_add_sin_sq θ).symm

/-- Exact matching reduction: every even one-troughed travelling wave $z$ with negative crossing
$t_1 < 0$ and slope $\theta = z'(t_1)$ satisfies $\theta \in (\theta_{\min}(c), \theta_2(c, p))$,
$t_1 = t_1(c, \xi, \theta)$, and either $\theta \ne \theta_1(c, p)$ with $L(c, p, \theta) = k$
for some positive integer $k$, or $\theta = \theta_1(c, p)$ with
$-\kappa_2 t_1 / \pi = \mathrm{L2Term}(c, \xi, \theta_1) = k$. -/
theorem matching_system_of_wave {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) {z : ℝ → ℝ}
    (hz : IsEvenOneTroughedWave c (p * c ^ 4 / 4) z)
    {t₁ : ℝ} (ht₁_neg : t₁ < 0) (ht₁ : z t₁ = -1) :
    deriv z t₁ ∈ Set.Ioo (thetaMin c) (theta2 c p) ∧
      t₁ = t1Param c (p * c ^ 4 / 4) (deriv z t₁) ∧
      ((deriv z t₁ ≠ theta1 c p ∧ ∃ k : ℕ, 0 < k ∧ Lfun c p (deriv z t₁) = k) ∨
        (deriv z t₁ = theta1 c p ∧ ∃ k : ℕ, 0 < k ∧
          -(kappa2 c (p * c ^ 4 / 4) * t1Param c (p * c ^ 4 / 4) (deriv z t₁) / Real.pi) = k ∧
          L2Term c (p * c ^ 4 / 4) (theta1 c p) = k)) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1; have hξ1 : ξ < 1 := xi_lt_one hc2 hξ_lt
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have hdisc := disc_pos hξ0 hξ_lt
  obtain ⟨ht₀_lt, ht₀_mid, hz_left, hode_mid⟩ := wave_crossing_data hc2 hz ht₁_neg ht₁
  obtain ⟨⟨hz_cd, _, _, _⟩, hz_even, _⟩ := hz; let θ := deriv z t₁
  have hθ_neg : θ < 0 := deriv_neg_of_left_gt_right_lt hc2 ht₁_neg hz_cd ht₁ hz_left ht₀_mid
  have hθ_gt_min : thetaMin c < θ := (tailProfile_lt_one_iff hc0 hc2 hθ_neg).mp fun u hu ↦ by
    have h1 := ht₀_lt (t₁ - u / om c) (by linarith [div_pos hu (om_pos c)])
    rw [hz_left _ (by linarith [div_pos hu (om_pos c)]),
      z1Profile_sub_div_om_eq_neg_tailProfile] at h1; linarith
  obtain ⟨γ, δ, hz_mid⟩ := eq_z2Profile_of_even_ode ht₁_neg hξ0 hξ_lt hz_cd hz_even hode_mid
  have hm_k : ∀ k ≤ 3, iteratedDeriv k (z2Profile c ξ γ δ) t₁ =
      iteratedDeriv k (z1Profile c t₁ θ) t₁ := fun k hk ↦
    (eqOn_iteratedDeriv_of_uniqueDiffOn (uniqueDiffOn_Icc (by linarith : t₁ < -t₁)) hz_cd
      (contDiff_z2Profile c ξ γ δ) hz_mid ⟨le_rfl, (by linarith : t₁ ≤ -t₁)⟩
      (Nat.le_succ_of_le hk)).symm.trans (eqOn_iteratedDeriv_of_uniqueDiffOn (uniqueDiffOn_Iic t₁)
      hz_cd (contDiff_z1Profile c t₁ θ) hz_left (Set.mem_Iic.mpr le_rfl) (Nat.le_succ_of_le hk))
  obtain ⟨hgc, hgs, hdc, hds⟩ := matching_eqs_to_trig hξ0 hξ_lt
    (by simpa only [iteratedDeriv_zero, z1Profile_self] using hm_k 0 (by norm_num))
    (by simpa only [iteratedDeriv_one, deriv_z1Profile_self] using hm_k 1 (by norm_num))
    (by simpa only [iteratedDeriv_two_z1Profile_self hc2.le] using hm_k 2 (by norm_num))
    (by simpa only [iteratedDeriv_three_z1Profile_self hc2.le] using hm_k 3 (by norm_num))
  have hγ_sq : γ ^ 2 = gammaSq c ξ θ :=
    (sq_eq_of_cos_sin_sq hgc hgs).trans (trig_gamma_sq hc2.le hξ0 hξ_lt)
  have hδ_sq : δ ^ 2 = deltaSq c ξ θ :=
    (sq_eq_of_cos_sin_sq hdc hds).trans (trig_delta_sq hc2.le hξ0 hξ_lt)
  have hδ_ne : δ ≠ 0 := sq_pos_iff.mp (hδ_sq ▸ deltaSq_pos hc2 hξ0 hξ_lt θ)
  have hγ_gt_δ : δ ^ 2 < γ ^ 2 := by rw [hγ_sq, hδ_sq]; exact gammaSq_gt_deltaSq hc2 hξ0 hξ_lt θ
  have hγδ_neg : γ + δ < 0 := by
    have hz0 : z 0 = γ + δ + (1 - ξ) / ξ := by
      rw [hz_mid 0 ⟨ht₁_neg.le, (neg_pos.mpr ht₁_neg).le⟩, z2Profile_apply, mul_zero, mul_zero,
        Real.cos_zero]; ring
    linarith [ht₀_mid 0 ⟨ht₁_neg, neg_pos.mpr ht₁_neg⟩, div_pos (sub_pos.mpr hξ1) hξ0]
  have hγ_neg : γ < 0 := by
    by_contra hnonneg; push Not at hnonneg
    nlinarith [mul_pos (by linarith : 0 < -δ - γ) (by linarith : 0 < γ - δ)]
  have ht₁_gt_neg_pi : -Real.pi / kappa1 c ξ < t₁ := by
    have h_abs_sq : |δ| ^ 2 < (-γ) ^ 2 := by simpa [sq_abs] using hγ_gt_δ
    have h_abs_gt : |δ| < -γ := by nlinarith [abs_nonneg δ]
    have hcos_abs : |δ * Real.cos (kappa2 c ξ * (-Real.pi / kappa1 c ξ))| ≤ |δ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h_val_pi : 0 < z2Profile c ξ γ δ (-Real.pi / kappa1 c ξ) := by
      rw [z2Profile_apply, show kappa1 c ξ * (-Real.pi / kappa1 c ξ) = -Real.pi by
        rw [mul_div_cancel₀ _ hk1.ne'], Real.cos_neg, Real.cos_pi, mul_neg_one]
      linarith [(abs_le.mp hcos_abs).1, div_pos (sub_pos.mpr hξ1) hξ0]
    by_contra hle; push Not at hle
    have hneg_pi_neg : -Real.pi / kappa1 c ξ < 0 :=
      div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hk1
    have hz_val := hz_mid _ ⟨hle, by linarith⟩
    linarith [hle.eq_or_lt.elim (fun heq ↦ by rw [← heq, ht₁])
      fun hlt ↦ (ht₀_mid _ ⟨hlt, by linarith⟩).le]
  have hsin1_neg : Real.sin (kappa1 c ξ * t₁) < 0 := by
    have h1 : 0 < -(kappa1 c ξ * t₁) := by rw [← mul_neg]; exact mul_pos hk1 (neg_pos.mpr ht₁_neg)
    have h2 : -(kappa1 c ξ * t₁) < Real.pi := by
      have := mul_lt_mul_of_pos_left ht₁_gt_neg_pi hk1
      rw [mul_div_cancel₀ _ hk1.ne'] at this; linarith
    have := Real.sin_pos_of_pos_of_lt_pi h1 h2; rw [Real.sin_neg] at this; linarith
  have hdenom2_neg : denom2 c ξ θ < 0 := by
    have hpos_lhs : 0 < γ * Real.sin (kappa1 c ξ * t₁) := mul_pos_of_neg_of_neg hγ_neg hsin1_neg
    rw [hgs] at hpos_lhs; by_contra hle; push Not at hle
    exact absurd hpos_lhs
      (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have hθ_lt_theta2 : θ < theta2 c p := by
    by_contra hge; push Not at hge; rw [denom2_factor hc0 hp0] at hdenom2_neg
    rw [theta2_def, div_le_iff₀ (denom2_coeff_pos hc2 p)] at hge
    nlinarith [div_pos hξ0 two_pos, show (p * c ^ 4 / 4) / 2 = ξ / 2 by rfl]
  have ht₁_param : t₁ = t1Param c ξ θ := by
    rw [t1Param_eq_num2_div_denom2]
    have h1 : -Real.pi < kappa1 c ξ * t₁ := by
      have := mul_lt_mul_of_pos_left ht₁_gt_neg_pi hk1; rwa [mul_div_cancel₀ _ hk1.ne'] at this
    have h2 : kappa1 c ξ * t₁ < 0 := mul_neg_of_pos_of_neg hk1 ht₁_neg
    have htan : Real.tan (kappa1 c ξ * t₁ + Real.pi / 2) = num2 c ξ θ / denom2 c ξ θ := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      have hden_ne : kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2) ≠ 0 := by positivity
      rw [show Real.cos (kappa1 c ξ * t₁) / -Real.sin (kappa1 c ξ * t₁) =
          (γ * Real.cos (kappa1 c ξ * t₁)) / -(γ * Real.sin (kappa1 c ξ * t₁)) by
        field_simp [hγ_neg.ne], hgc, hgs]; field_simp [hden_ne, hdenom2_neg.ne]
    rw [Real.arctan_eq_of_tan_eq htan ⟨by linarith, by linarith⟩, add_div,
      mul_div_cancel_left₀ _ hk1.ne']; ring
  refine ⟨⟨hθ_gt_min, hθ_lt_theta2⟩, ht₁_param, ?_⟩
  by_cases hθ_eq1 : θ = theta1 c p
  · right; have hden1_zero : denom1 c ξ θ = 0 := by
      rw [hθ_eq1]; by_cases hp : p = p0 c
      · exfalso; rw [theta1_def, (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mpr hp,
          div_zero] at hθ_eq1; linarith
      · exact (denom1_eq_zero_iff hc0 hc2 hp0 hp1 hp (theta1 c p)).mpr rfl
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp
      ((mul_eq_zero.mp (by rw [hden1_zero, zero_div] at hds; exact hds)).resolve_left hδ_ne)
    obtain ⟨k, hk_pos, hk_eq⟩ := pos_nat_of_neg_int_mul_pi
      (neg_of_mul_neg_left (hm.symm ▸ mul_neg_of_pos_of_neg hk2 ht₁_neg) Real.pi_pos.le)
    exact ⟨hθ_eq1, k, hk_pos, by rw [← ht₁_param, ← hm, hk_eq]; field_simp [Real.pi_ne_zero],
      by rw [L2Term_eq_neg_kappa2_mul_t1Param hk1.ne', ← hθ_eq1, ← ht₁_param, ← hm, hk_eq]
         field_simp [Real.pi_ne_zero]⟩
  · left; have hden1_ne : denom1 c ξ θ ≠ 0 := denom1_ne_zero_of_ne_theta1 hc0 hc2 hp0 hp1 hθ_eq1
    set α := Real.arctan (num1 c ξ θ / denom1 c ξ θ)
    have hsin_zero : Real.sin (kappa2 c ξ * t₁ - Real.pi / 2 - α) = 0 := by
      have htan : Real.sin α = (num1 c ξ θ / denom1 c ξ θ) * Real.cos α := by
        rw [← Real.tan_arctan (num1 c ξ θ / denom1 c ξ θ), Real.tan_eq_sin_div_cos,
          div_mul_cancel₀ _ (Real.cos_arctan_pos _).ne']
      apply mul_left_cancel₀ hδ_ne
      rw [mul_zero, Real.sin_sub, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, htan,
        show δ * (-Real.cos (kappa2 c ξ * t₁) * Real.cos α -
          Real.sin (kappa2 c ξ * t₁) * (num1 c ξ θ / denom1 c ξ θ * Real.cos α)) =
        -(Real.cos α * ((δ * Real.cos (kappa2 c ξ * t₁)) +
          (δ * Real.sin (kappa2 c ξ * t₁)) * (num1 c ξ θ / denom1 c ξ θ))) by ring, hdc, hds]
      field_simp [hden1_ne]; ring
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_zero
    have hL_eq : Lfun c p θ = -(m : ℝ) := by
      rw [Lfun_def, Lxi_def, L1Term_eq_num1_div_denom1,
        L2Term_eq_neg_kappa2_mul_t1Param hk1.ne', ← ht₁_param,
        show kappa2 c ξ * t₁ = (m : ℝ) * Real.pi + Real.pi / 2 + α by linarith]
      field_simp [Real.pi_ne_zero]; ring
    have hL_pos : 0 < Lfun c p θ := by
      rw [Lfun_def, Lxi_def, L1Term_eq_num1_div_denom1, L2Term_eq_neg_kappa2_mul_t1Param hk1.ne',
        ← ht₁_param]
      have hα_mem := Real.arctan_mem_Ioo (num1 c ξ θ / denom1 c ξ θ)
      have hterm1 : 0 < 1 / 2 + α / Real.pi := by
        rw [← mul_pos_iff_of_pos_right Real.pi_pos, add_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
        linarith [hα_mem.1]
      linarith [neg_pos.mpr
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk2 ht₁_neg) Real.pi_pos)]
    obtain ⟨k, hk_pos, hk_eq⟩ :=
      pos_nat_of_neg_int_mul_pi (by linarith [hL_eq ▸ hL_pos] : (m : ℝ) < 0)
    exact ⟨hθ_eq1, k, hk_pos, hL_eq.trans hk_eq.symm⟩

/-- Slope injectivity for even one-troughed travelling waves: two waves with the same
parameters `(c, p)` whose slopes at their negative crossings coincide must be identical. -/
theorem wave_to_theta_injective {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsEvenOneTroughedWave c (p * c ^ 4 / 4) z₁)
    (hz₂ : IsEvenOneTroughedWave c (p * c ^ 4 / 4) z₂)
    {t₁ t₂ : ℝ} (ht₁_neg : t₁ < 0) (ht₁ : z₁ t₁ = -1)
    (ht₂_neg : t₂ < 0) (ht₂ : z₂ t₂ = -1) (hθ : deriv z₁ t₁ = deriv z₂ t₂) : z₁ = z₂ := by
  let ξ := p * c ^ 4 / 4
  obtain ⟨_, ht₁_param, _⟩ := matching_system_of_wave hc0 hc2 hp0 hp1 hz₁ ht₁_neg ht₁
  obtain ⟨_, ht₂_param, _⟩ := matching_system_of_wave hc0 hc2 hp0 hp1 hz₂ ht₂_neg ht₂
  have ht_eq : t₁ = t₂ := by rw [ht₁_param, ht₂_param, hθ]
  subst ht_eq
  obtain ⟨_, _, hz1_left, hode1_mid⟩ := wave_crossing_data hc2 hz₁ ht₁_neg ht₁
  obtain ⟨_, _, hz2_left', hode2_mid⟩ := wave_crossing_data hc2 hz₂ ht₁_neg ht₂
  have hz2_left : ∀ t ≤ t₁, z₂ t = z1Profile c t₁ (deriv z₁ t₁) t := by rw [hθ]; exact hz2_left'
  obtain ⟨⟨hz1_cd, _, _, _⟩, hz1_even, _⟩ := hz₁
  obtain ⟨⟨hz2_cd, _, _, _⟩, hz2_even, _⟩ := hz₂
  have hjet : ∀ k ≤ 3, iteratedDeriv k z₁ t₁ = iteratedDeriv k z₂ t₁ := fun k hk ↦
    (eqOn_iteratedDeriv_of_uniqueDiffOn (uniqueDiffOn_Iic t₁) hz1_cd
      (contDiff_z1Profile c t₁ (deriv z₁ t₁)) hz1_left (Set.mem_Iic.mpr le_rfl)
      (Nat.le_succ_of_le hk)).trans (eqOn_iteratedDeriv_of_uniqueDiffOn (uniqueDiffOn_Iic t₁)
      hz2_cd (contDiff_z1Profile c t₁ (deriv z₁ t₁)) hz2_left (Set.mem_Iic.mpr le_rfl)
      (Nat.le_succ_of_le hk)).symm
  have hmid_eq : Set.EqOn z₁ z₂ (Set.Icc t₁ (-t₁)) :=
    eqOn_of_fourthOrder_ode (a₂ := c ^ 2) (a₀ := ξ) (b₀ := 1 - ξ) (convex_Icc t₁ (-t₁))
      ⟨le_rfl, (by linarith : t₁ ≤ -t₁)⟩ hz1_cd hz2_cd hode1_mid hode2_mid
      (by simpa using hjet 0 (by norm_num))
      (by simpa [iteratedDeriv_one] using hjet 1 (by norm_num))
      (hjet 2 (by norm_num)) (hjet 3 (by norm_num))
  ext t; rcases le_or_gt t t₁ with ht | ht
  · exact (hz1_left t ht).trans (hz2_left t ht).symm
  · rcases le_or_gt t (-t₁) with ht2 | ht2
    · exact hmid_eq ⟨ht.le, ht2⟩
    · rw [← hz1_even t, ← hz2_even t]
      exact (hz1_left (-t) (by linarith)).trans (hz2_left (-t) (by linarith)).symm

private lemma cancel_sign_sq {a b d : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hd : d ≠ 0)
    (x y : ℝ) : (a * b * (d / y)) * (a * (b * x / d)) = x / y := by
  calc _ = (a ^ 2 * b ^ 2) * (x / y) := by field_simp [hd]
    _ = x / y := by rw [ha, hb, one_mul, one_mul]

/-- Reconstruction of matching parameters `γ` and `δ` from a root `Lfun c p θ = k`: gives
`γ = -√(gammaSq c ξ θ)` and `δ = ±√(deltaSq c ξ θ)` satisfying the four $C^3$ matching conditions
at `t₁ = t1Param c ξ θ` and strict tail positivity `z₁(t) > -1` for `t < t₁`. -/
theorem gluedWave_matching_of_L_eq {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ_mem : θ ∈ Set.Ioo (thetaMin c) (theta2 c p))
    (hθ_ne : θ ≠ theta1 c p) {k : ℕ} (hL : Lfun c p θ = k) :
    ∃ γ δ : ℝ,
      γ = -Real.sqrt (gammaSq c (p * c ^ 4 / 4) θ) ∧
      (δ = Real.sqrt (deltaSq c (p * c ^ 4 / 4) θ) ∨
        δ = -Real.sqrt (deltaSq c (p * c ^ 4 / 4) θ)) ∧
      z2Profile c (p * c ^ 4 / 4) γ δ (t1Param c (p * c ^ 4 / 4) θ) = -1 ∧
      deriv (z2Profile c (p * c ^ 4 / 4) γ δ) (t1Param c (p * c ^ 4 / 4) θ) = θ ∧
      iteratedDeriv 2 (z2Profile c (p * c ^ 4 / 4) γ δ) (t1Param c (p * c ^ 4 / 4) θ) =
        1 + θ * Real.sqrt (2 - c ^ 2) ∧
      iteratedDeriv 3 (z2Profile c (p * c ^ 4 / 4) γ δ) (t1Param c (p * c ^ 4 / 4) θ) =
        Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) ∧
      (∀ t < t1Param c (p * c ^ 4 / 4) θ, -1 < z1Profile c (t1Param c (p * c ^ 4 / 4) θ) θ t) := by
  let ξ := p * c ^ 4 / 4; let t₁ := t1Param c ξ θ
  have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0; have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hξ1 : 0 < 1 - ξ := sub_pos.mpr (xi_lt_one hc2 hξ_lt)
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have hdisc := disc_pos hξ0 hξ_lt
  have hden2 : denom2 c ξ θ < 0 := denom2_lt_zero hc0 hc2 hp0 hθ_mem.2
  have hden1_ne : denom1 c ξ θ ≠ 0 := denom1_ne_zero_of_ne_theta1 hc0 hc2 hp0 hp1 hθ_ne
  let γ := -Real.sqrt (gammaSq c ξ θ); let δ0 := Real.sqrt (deltaSq c ξ θ)
  let sgnD : ℝ := if 0 < denom1 c ξ θ then 1 else -1; let δ := (-1 : ℝ) ^ k * sgnD * δ0
  have hδ_cases : δ = δ0 ∨ δ = -δ0 := by
    dsimp only [δ, sgnD]; rcases Nat.even_or_odd k with hk_even | hk_odd
    · rw [hk_even.neg_one_pow]; split_ifs <;> [exact Or.inl (by ring); exact Or.inr (by ring)]
    · rw [hk_odd.neg_one_pow]; split_ifs <;> [exact Or.inr (by ring); exact Or.inl (by ring)]
  have hden1_abs : |denom1 c ξ θ| = sgnD * denom1 c ξ θ := by
    dsimp only [sgnD]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hden1_ne)]; ring
  have hsgnD_sq : sgnD ^ 2 = 1 := by dsimp only [sgnD]; split_ifs <;> norm_num
  have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let S1 := -denom2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2))
  have harg1 : kappa1 c ξ * t₁ = Real.arctan (num2 c ξ θ / denom2 c ξ θ) - Real.pi / 2 := by
    dsimp only [t₁]; rw [t1Param_eq_num2_div_denom2]; field_simp [hk1.ne']
  have hsin1_neg : Real.sin (kappa1 c ξ * t₁) < 0 := by
    rw [harg1, Real.sin_sub_pi_div_two]; exact neg_lt_zero.mpr (Real.cos_arctan_pos _)
  have hnsq2_pos : 0 < num2 c ξ θ ^ 2 + denom2 c ξ θ ^ 2 := by
    rw [num2_sq_add_denom2_sq hc2.le hξ0.le hξ_lt.le]; positivity
  have hnsq1_pos : 0 < num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2 := by
    rw [num1_sq_add_denom1_sq hc2.le hξ0.le hξ_lt.le]; positivity
  have hγ_pos : 0 < gammaSq c ξ θ :=
    (deltaSq_pos hc2 hξ0 hξ_lt θ).trans (gammaSq_gt_deltaSq hc2 hξ0 hξ_lt θ)
  have hγsin : γ * Real.sin (kappa1 c ξ * t₁) = S1 := by
    have hsin1_sq : Real.sin (kappa1 c ξ * t₁) ^ 2 =
        denom2 c ξ θ ^ 2 / (num2 c ξ θ ^ 2 + denom2 c ξ θ ^ 2) := by
      rw [harg1, Real.sin_sub_pi_div_two, neg_sq, Real.cos_sq_arctan, div_pow,
        one_add_div (pow_ne_zero 2 hden2.ne), one_div_div, add_comm]
    have hsq_eq : (γ * Real.sin (kappa1 c ξ * t₁)) ^ 2 = S1 ^ 2 := by
      rw [mul_pow, hsin1_sq]; dsimp only [γ, S1]
      rw [neg_sq, Real.sq_sqrt hγ_pos.le, ← trig_gamma_sq hc2.le hξ0 hξ_lt,
        div_pow, div_pow, ← add_div, neg_sq]; field_simp [hnsq2_pos.ne']
    have hlhs_pos := mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr hγ_pos)) hsin1_neg
    have hS1_pos : 0 < S1 := div_pos (neg_pos.mpr hden2) (by positivity); nlinarith
  have hγcos : γ * Real.cos (kappa1 c ξ * t₁) =
      num2 c ξ θ / (kappa1 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) := by
    have hcot : Real.cos (kappa1 c ξ * t₁) =
        -(num2 c ξ θ / denom2 c ξ θ) * Real.sin (kappa1 c ξ * t₁) := by
      rw [harg1, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
      have htan := Real.tan_arctan (num2 c ξ θ / denom2 c ξ θ); rw [Real.tan_eq_sin_div_cos] at htan
      field_simp [(Real.cos_arctan_pos _).ne'] at htan ⊢; linarith
    rw [hcot, mul_left_comm, hγsin]; dsimp only [S1]; field_simp [hden2.ne]
  set α := Real.arctan (num1 c ξ θ / denom1 c ξ θ)
  have harg2 : kappa2 c ξ * t₁ = α + Real.pi / 2 - (k : ℝ) * Real.pi := by
    rw [Lfun_def, Lxi_def, L1Term_eq_num1_div_denom1,
      L2Term_eq_neg_kappa2_mul_t1Param hk1.ne'] at hL
    have hmul := congrArg (· * Real.pi) hL; field_simp [Real.pi_ne_zero] at hmul; linarith
  have hsin2 : Real.sin (kappa2 c ξ * t₁) = (-1 : ℝ) ^ k * Real.cos α := by
    rw [harg2, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]; ring
  have hcos2 : Real.cos (kappa2 c ξ * t₁) = -((-1 : ℝ) ^ k * Real.sin α) := by
    rw [harg2, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]; ring
  have h_norm1_sq : Real.sqrt (1 + (num1 c ξ θ / denom1 c ξ θ) ^ 2) =
      Real.sqrt (num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2) / |denom1 c ξ θ| := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hden1_ne), add_comm, Real.sqrt_div (by positivity),
      Real.sqrt_sq_eq_abs]
  have hδ0_eq : δ0 = Real.sqrt (num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2) /
      (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) := by
    dsimp only [δ0]; rw [← trig_delta_sq hc2.le hξ0 hξ_lt, div_pow, div_pow, ← add_div, neg_sq,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hcosα : Real.cos α = |denom1 c ξ θ| / Real.sqrt (num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2) := by
    dsimp only [α]; rw [Real.cos_arctan, h_norm1_sq, one_div_div]
  have hsinα : Real.sin α =
      (num1 c ξ θ * sgnD) / Real.sqrt (num1 c ξ θ ^ 2 + denom1 c ξ θ ^ 2) := by
    dsimp only [α]; rw [Real.sin_arctan, h_norm1_sq, hden1_abs, div_div_div_eq]
    field_simp [hden1_ne, (Real.sqrt_pos.mpr hnsq1_pos).ne']
  have hsqrt1_ne := (Real.sqrt_pos.mpr hnsq1_pos).ne'
  have hδsin : δ * Real.sin (kappa2 c ξ * t₁) =
      denom1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) := by
    rw [hsin2]; dsimp only [δ]; rw [hδ0_eq, hcosα, hden1_abs]
    exact cancel_sign_sq hpow2 hsgnD_sq hsqrt1_ne _ _
  have hδcos : δ * Real.cos (kappa2 c ξ * t₁) =
      -num1 c ξ θ / (kappa2 c ξ * ξ * (kappa2 c ξ ^ 2 - kappa1 c ξ ^ 2)) := by
    rw [hcos2]; dsimp only [δ]; rw [hδ0_eq, hsinα, mul_neg, mul_comm (num1 c ξ θ) sgnD,
      cancel_sign_sq hpow2 hsgnD_sq hsqrt1_ne _ _]; ring
  obtain ⟨hm0, hm1, hm2, hm3⟩ := trig_to_matching_eqs hξ0 hξ_lt hγcos hγsin hδcos hδsin
  refine ⟨γ, δ, rfl, hδ_cases, hm0, hm1, hm2, hm3, fun t ht ↦ ?_⟩
  let u := om c * (t₁ - t)
  rw [show t = t₁ - u / om c by dsimp only [u]; field_simp [(om_pos c).ne']; ring,
    z1Profile_sub_div_om_eq_neg_tailProfile]
  linarith [(tailProfile_lt_one_iff hc0 hc2 (lt_trans hθ_mem.2 (theta2_neg hc2))).mpr
    hθ_mem.1 u (mul_pos (om_pos c) (sub_pos.mpr ht))]

/-! ### 4. Derivatives, Strict Anti-Monotonicity, Limits, and Range Bounds -/

private lemma wronskian_aux {c ξ θ a b : ℝ} (hc2 : c ^ 2 ≤ 2)
    (hsum : a ^ 2 + b ^ 2 = c ^ 2) (hmul : a ^ 2 * b ^ 2 = ξ) :
    (a * ξ * Real.sqrt (2 - c ^ 2)) *
          (ξ * (θ * b ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2))) -
        (a * (-b ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2))) * (ξ * (b ^ 2 + (1 - c ^ 2))) =
      a * ξ * b ^ 2 * (1 - ξ) := by
  have hs : Real.sqrt (2 - c ^ 2) ^ 2 = 2 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hbc : b ^ 2 + (1 - c ^ 2) = 1 - a ^ 2 := by linarith
  rw [show θ * b ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2) =
      θ * (b ^ 2 + (1 - c ^ 2)) + Real.sqrt (2 - c ^ 2) by ring, hbc,
    show (a * ξ * Real.sqrt (2 - c ^ 2)) * (ξ * (θ * (1 - a ^ 2) + Real.sqrt (2 - c ^ 2))) -
      (a * (-b ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2))) * (ξ * (1 - a ^ 2)) =
      a * ξ * (ξ * Real.sqrt (2 - c ^ 2) ^ 2 - (-b ^ 2 + ξ) * (1 - a ^ 2)) by ring,
    hs, show a * ξ * (ξ * (2 - c ^ 2) - (-b ^ 2 + ξ) * (1 - a ^ 2)) =
      a * ξ * (ξ * (2 - c ^ 2) - (-b ^ 2 + ξ + a ^ 2 * b ^ 2 - a ^ 2 * ξ)) by ring, hmul,
    show a * ξ * (ξ * (2 - c ^ 2) - (-b ^ 2 + ξ + ξ - a ^ 2 * ξ)) =
      a * ξ * (b ^ 2 + ξ * (a ^ 2 - c ^ 2)) by ring,
    show a ^ 2 - c ^ 2 = -b ^ 2 by linarith]; ring

private lemma hasDerivAt_arctan_affine_ratio {c ξ : ℝ} (hc2 : c ^ 2 < 2)
    (hξ0 : 0 < ξ) (hξ : ξ < c ^ 4 / 4) {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a ^ 2 + b ^ 2 = c ^ 2) (hmul : a ^ 2 * b ^ 2 = ξ)
    (hD : ξ * (θ * b ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) ≠ 0) :
    HasDerivAt (fun t ↦ Real.arctan
        ((a * (-b ^ 2 + ξ + ξ * t * Real.sqrt (2 - c ^ 2))) /
          (ξ * (t * b ^ 2 + Real.sqrt (2 - c ^ 2) + t * (1 - c ^ 2)))))
      (a / (1 + a ^ 2 * θ ^ 2)) θ := by
  let N : ℝ → ℝ := fun t ↦ a * (-b ^ 2 + ξ + ξ * t * Real.sqrt (2 - c ^ 2))
  let D : ℝ → ℝ := fun t ↦ ξ * (t * b ^ 2 + Real.sqrt (2 - c ^ 2) + t * (1 - c ^ 2))
  let N' : ℝ := a * ξ * Real.sqrt (2 - c ^ 2); let D' : ℝ := ξ * (b ^ 2 + (1 - c ^ 2))
  have hN : HasDerivAt N N' θ := by
    rw [show N = fun t ↦ a * (-b ^ 2 + ξ) + N' * t by ext t; dsimp only [N, N']; ring]
    simpa using (hasDerivAt_id θ |>.const_mul N').const_add (a * (-b ^ 2 + ξ))
  have hD' : HasDerivAt D D' θ := by
    rw [show D = fun t ↦ ξ * Real.sqrt (2 - c ^ 2) + D' * t by ext t; dsimp only [D, D']; ring]
    simpa using (hasDerivAt_id θ |>.const_mul D').const_add (ξ * Real.sqrt (2 - c ^ 2))
  refine (hN.div hD' hD).arctan.congr_deriv ?_
  have hwr := wronskian_aux (θ := θ) hc2.le hsum hmul
  have hnsq := num_sq_add_denom_sq_aux (θ := θ) hc2.le hsum hmul
  have hξ1 : 0 < 1 - ξ := sub_pos.mpr (xi_lt_one hc2 hξ)
  have hnonzero : ξ * b ^ 2 * (1 - ξ) ≠ 0 := by positivity
  have hnsq_ne : N θ ^ 2 + D θ ^ 2 ≠ 0 := by rw [hnsq]; positivity
  have h1a : 1 + a ^ 2 * θ ^ 2 ≠ 0 := by positivity
  have h1D : 1 + (N θ / D θ) ^ 2 = (N θ ^ 2 + D θ ^ 2) / D θ ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hD), add_comm]
  change 1 / (1 + (N θ / D θ) ^ 2) * ((N' * D θ - N θ * D') / D θ ^ 2) = _
  rw [h1D, one_div_div, div_mul_div_comm, mul_comm (D θ ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD), hwr, hnsq]; field_simp [hnonzero, h1a]

private lemma hasDerivAt_L1Term {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ ≠ theta1 c p) :
    HasDerivAt (L1Term c (p * c ^ 4 / 4)) ((kappa2 c (p * c ^ 4 / 4) / Real.pi) /
      (1 + kappa2 c (p * c ^ 4 / 4) ^ 2 * θ ^ 2)) θ := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hbase := hasDerivAt_arctan_affine_ratio hc2 hξ0 hξ_lt (kappa2_pos (ξ := ξ) hc0.ne')
    (kappa1_pos hξ0 hξ_lt.le) (by linarith [kappa1_sq_add_kappa2_sq (c := c) hξ0.le])
    (by linarith [kappa1_sq_mul_kappa2_sq hξ0.le hξ_lt.le])
    (denom1_ne_zero_of_ne_theta1 hc0 hc2 hp0 hp1 hθ)
  rw [L1Term_eq_fun]; exact ((hbase.div_const Real.pi).const_add (1 / 2)).congr_deriv (by ring)

private lemma hasDerivAt_L2Term_of_ne {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ ≠ theta2 c p) :
    HasDerivAt (L2Term c (p * c ^ 4 / 4)) (-(kappa2 c (p * c ^ 4 / 4) / Real.pi) /
      (1 + kappa1 c (p * c ^ 4 / 4) ^ 2 * θ ^ 2)) θ := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1; have hk1 := kappa1_pos hξ0 hξ_lt.le
  have hbase := hasDerivAt_arctan_affine_ratio hc2 hξ0 hξ_lt hk1 (kappa2_pos (ξ := ξ) hc0.ne')
    (kappa1_sq_add_kappa2_sq hξ0.le) (kappa1_sq_mul_kappa2_sq hξ0.le hξ_lt.le)
    (mt (denom2_eq_zero_iff hc0 hc2 hp0 θ).mp hθ)
  rw [L2Term_eq_fun]; refine (((hbase.div_const Real.pi).const_sub (1 / 2)).const_mul
    (kappa2 c ξ / kappa1 c ξ)).congr_deriv ?_
  have hval : (kappa2 c ξ / kappa1 c ξ) * -(kappa1 c ξ / (1 + kappa1 c ξ ^ 2 * θ ^ 2) / Real.pi) =
      -(kappa2 c ξ / Real.pi) / (1 + kappa1 c ξ ^ 2 * θ ^ 2) := by
    field_simp [hk1.ne', Real.pi_ne_zero]
  simpa only [zero_sub] using hval

/-- Derivative of `L2Term` for $\theta < \theta_2(c, p)$. -/
theorem hasDerivAt_L2Term {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ < theta2 c p) :
    HasDerivAt (L2Term c (p * c ^ 4 / 4)) (-(kappa2 c (p * c ^ 4 / 4) / Real.pi) /
      (1 + kappa1 c (p * c ^ 4 / 4) ^ 2 * θ ^ 2)) θ :=
  hasDerivAt_L2Term_of_ne hc0 hc2 hp0 hp1 hθ.ne

/-- Exact derivative of the counting function `Lfun c p` away from the discontinuities
$\theta_1(c, p)$ and $\theta_2(c, p)$. -/
theorem hasDerivAt_Lfun {c p θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hθ1 : θ ≠ theta1 c p) (hθ2 : θ ≠ theta2 c p) :
    HasDerivAt (Lfun c p) ((kappa2 c (p * c ^ 4 / 4) / Real.pi) *
      (1 / (1 + kappa2 c (p * c ^ 4 / 4) ^ 2 * θ ^ 2) -
        1 / (1 + kappa1 c (p * c ^ 4 / 4) ^ 2 * θ ^ 2))) θ := by
  change HasDerivAt (fun t ↦ L1Term c (p * c ^ 4 / 4) t + L2Term c (p * c ^ 4 / 4) t) _ θ
  exact ((hasDerivAt_L1Term hc0 hc2 hp0 hp1 hθ1).add
    (hasDerivAt_L2Term_of_ne hc0 hc2 hp0 hp1 hθ2)).congr_deriv (by ring)

private lemma Lfun_strictAntiOn_of_ne {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) {s : Set ℝ} (hs_conv : Convex ℝ s) (hs_open : IsOpen s)
    (hs_neg : ∀ x ∈ s, x < 0) (hs1 : ∀ x ∈ s, x ≠ theta1 c p)
    (hs2 : ∀ x ∈ s, x ≠ theta2 c p) : StrictAntiOn (Lfun c p) s := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have h12 : kappa1 c ξ ^ 2 < kappa2 c ξ ^ 2 := sq_lt_sq' (by linarith) (kappa1_lt_kappa2 hξ_lt)
  let f' : ℝ → ℝ := fun θ ↦ (kappa2 c ξ / Real.pi) *
    (1 / (1 + kappa2 c ξ ^ 2 * θ ^ 2) - 1 / (1 + kappa1 c ξ ^ 2 * θ ^ 2))
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') hs_conv
    (fun x hx ↦ (hasDerivAt_Lfun hc0 hc2 hp0 hp1 (hs1 x hx)
      (hs2 x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [hs_open.interior_eq] at hx
      exact (hasDerivAt_Lfun hc0 hc2 hp0 hp1 (hs1 x hx) (hs2 x hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [hs_open.interior_eq] at hx; have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (hs_neg x hx).ne
      exact mul_neg_of_pos_of_neg (div_pos hk2 Real.pi_pos)
        (sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))))

/-- Strict anti-monotonicity of `Lfun c p` on $(-\infty, \theta_1(c, p))$ when $p > p_0(c)$. -/
theorem Lfun_strictAntiOn_Iio_theta1 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) : StrictAntiOn (Lfun c p) (Set.Iio (theta1 c p)) :=
  have h12 := theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp
  Lfun_strictAntiOn_of_ne hc0 hc2 hp0 hp1 (convex_Iio _) isOpen_Iio
    (fun _ hx ↦ lt_trans hx (lt_trans h12 (theta2_neg hc2)))
    (fun _ hx ↦ hx.ne) (fun _ hx ↦ (lt_trans hx h12).ne)

/-- Strict anti-monotonicity of `Lfun c p` on $(\theta_1(c, p), \theta_2(c, p))$ when
$p > p_0(c)$. -/
theorem Lfun_strictAntiOn_Ioo_theta1_theta2 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) : StrictAntiOn (Lfun c p) (Set.Ioo (theta1 c p) (theta2 c p)) :=
  Lfun_strictAntiOn_of_ne hc0 hc2 hp0 hp1 (convex_Ioo _ _) isOpen_Ioo
    (fun _ hx ↦ lt_trans hx.2 (theta2_neg hc2)) (fun _ hx ↦ hx.1.ne') (fun _ hx ↦ hx.2.ne)

/-- Strict anti-monotonicity of `Lfun c p` on $(-\infty, \theta_2(c, p))$ when $p \le p_0(c)$. -/
theorem Lfun_strictAntiOn_Iio_theta2 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p ≤ p0 c) : StrictAntiOn (Lfun c p) (Set.Iio (theta2 c p)) :=
  Lfun_strictAntiOn_of_ne hc0 hc2 hp0 hp1 (convex_Iio _) isOpen_Iio
    (fun _ hx ↦ lt_trans hx (theta2_neg hc2))
    (fun x hx ↦ hp.eq_or_lt.elim
      (fun heq ↦ by
        rw [theta1_def, (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mpr heq, div_zero]
        exact (lt_trans hx (theta2_neg hc2)).ne)
      (fun hlt ↦ by
        have hpos := theta1_pos_of_p_lt_p0 hc0 hc2 hp1.le hlt
        have hneg : x < 0 := lt_trans hx (theta2_neg hc2); linarith))
    (fun _ hx ↦ hx.ne)

/-- Strict anti-monotonicity of `L2Term` on $(-\infty, \theta_2(c, p))$. -/
theorem L2Term_strictAntiOn_Iio_theta2 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (L2Term c (p * c ^ 4 / 4)) (Set.Iio (theta2 c p)) := by
  let ξ := p * c ^ 4 / 4; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  let f' : ℝ → ℝ := fun θ ↦ -(kappa2 c ξ / Real.pi) / (1 + kappa1 c ξ ^ 2 * θ ^ 2)
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Iio _)
    (fun x hx ↦ (hasDerivAt_L2Term hc0 hc2 hp0 hp1 hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [isOpen_Iio.interior_eq] at hx
      exact (hasDerivAt_L2Term hc0 hc2 hp0 hp1 hx).hasDerivWithinAt)
    (fun x _ ↦ div_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hk2 Real.pi_pos)) (by positivity))

private lemma tendsto_affine_ratio_atBot {a b d e : ℝ} (hd : d ≠ 0) :
    Tendsto (fun θ : ℝ ↦ (a * θ + b) / (d * θ + e)) atBot (nhds (a / d)) := by
  have hev : (fun θ : ℝ ↦ (a * θ + b) / (d * θ + e)) =ᶠ[atBot]
      (fun θ ↦ (a + b / θ) / (d + e / θ)) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with θ hθ; field_simp [hθ.ne]
  refine Tendsto.congr' hev.symm ?_
  have hb0 : Tendsto (fun θ : ℝ ↦ b / θ) atBot (nhds 0) := tendsto_const_nhds.div_atBot tendsto_id
  have he0 : Tendsto (fun θ : ℝ ↦ e / θ) atBot (nhds 0) := tendsto_const_nhds.div_atBot tendsto_id
  have hlim := ((tendsto_const_nhds (x := a)).add hb0).div
    ((tendsto_const_nhds (x := d)).add he0) (by simpa using hd)
  rw [add_zero, add_zero] at hlim; exact hlim

private lemma tendsto_num1_div_denom1_atBot {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ p0 c) :
    Tendsto (fun θ ↦ num1 c (p * c ^ 4 / 4) θ / denom1 c (p * c ^ 4 / 4) θ) atBot
      (nhds (-theta1 c p * kappa2 c (p * c ^ 4 / 4))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hA_ne := mt (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mp hp
  have hd_ne := mul_ne_zero (div_pos hξ0 two_pos).ne' hA_ne
  rw [show -theta1 c p * kappa2 c ξ = (kappa2 c ξ * ξ * Real.sqrt (2 - c ^ 2)) /
      (ξ / 2 * (2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p))) by
      rw [theta1_def]; field_simp [hξ0.ne', hA_ne],
    show (fun θ ↦ num1 c ξ θ / denom1 c ξ θ) = fun θ ↦
      (kappa2 c ξ * ξ * Real.sqrt (2 - c ^ 2) * θ + kappa2 c ξ * (-kappa1 c ξ ^ 2 + ξ)) /
        (ξ / 2 * (2 - c ^ 2 - c ^ 2 * Real.sqrt (1 - p)) * θ + ξ * Real.sqrt (2 - c ^ 2)) by
      ext θ; rw [num1_def, denom1_factor hc0 hp0]; ring]
  exact tendsto_affine_ratio_atBot hd_ne

private lemma tendsto_num2_div_denom2_atBot {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) : Tendsto (fun θ ↦ num2 c (p * c ^ 4 / 4) θ / denom2 c (p * c ^ 4 / 4) θ) atBot
      (nhds (-theta2 c p * kappa1 c (p * c ^ 4 / 4))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hA_pos := denom2_coeff_pos hc2 p
  have hd_ne := mul_ne_zero (div_pos hξ0 two_pos).ne' hA_pos.ne'
  rw [show -theta2 c p * kappa1 c ξ = (kappa1 c ξ * ξ * Real.sqrt (2 - c ^ 2)) /
      (ξ / 2 * (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p))) by
      rw [theta2_def]; field_simp [hξ0.ne', hA_pos.ne'],
    show (fun θ ↦ num2 c ξ θ / denom2 c ξ θ) = fun θ ↦
      (kappa1 c ξ * ξ * Real.sqrt (2 - c ^ 2) * θ + kappa1 c ξ * (-kappa2 c ξ ^ 2 + ξ)) /
        (ξ / 2 * (2 - c ^ 2 + c ^ 2 * Real.sqrt (1 - p)) * θ + ξ * Real.sqrt (2 - c ^ 2)) by
      ext θ; rw [num2_def, denom2_factor hc0 hp0]; ring]
  exact tendsto_affine_ratio_atBot hd_ne

private lemma tendsto_L2Term_atBot {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p) :
    Tendsto (L2Term c (p * c ^ 4 / 4)) atBot
      (nhds ((kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4)) *
        (1 / 2 - Real.arctan (-theta2 c p * kappa1 c (p * c ^ 4 / 4)) / Real.pi))) := by
  rw [L2Term_eq_fun]; exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
    ((Real.continuous_arctan.continuousAt.tendsto.comp
      (tendsto_num2_div_denom2_atBot hc0 hc2 hp0)).div_const Real.pi))

/-- Limit of `Lfun c p` as $\theta \to -\infty$ when $p \ne p_0(c)$. -/
theorem Lfun_tendsto_atBot {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ p0 c) : Tendsto (Lfun c p) atBot
      (nhds (1 / 2 * (1 + kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4)) +
        Real.arctan (-theta1 c p * kappa2 c (p * c ^ 4 / 4)) / Real.pi -
        (kappa2 c (p * c ^ 4 / 4) / (kappa1 c (p * c ^ 4 / 4) * Real.pi)) *
          Real.arctan (-theta2 c p * kappa1 c (p * c ^ 4 / 4)))) := by
  let ξ := p * c ^ 4 / 4
  have h1 : Tendsto (L1Term c ξ) atBot
      (nhds (1 / 2 + Real.arctan (-theta1 c p * kappa2 c ξ) / Real.pi)) := by
    rw [L1Term_eq_fun]
    exact tendsto_const_nhds.add ((Real.continuous_arctan.continuousAt.tendsto.comp
      (tendsto_num1_div_denom1_atBot hc0 hc2 hp0 hp1 hp)).div_const Real.pi)
  have hsum : (1 / 2 + Real.arctan (-theta1 c p * kappa2 c ξ) / Real.pi) +
      (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - Real.arctan (-theta2 c p * kappa1 c ξ) / Real.pi) =
      1 / 2 * (1 + kappa2 c ξ / kappa1 c ξ) + Real.arctan (-theta1 c p * kappa2 c ξ) / Real.pi -
        (kappa2 c ξ / (kappa1 c ξ * Real.pi)) * Real.arctan (-theta2 c p * kappa1 c ξ) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  change Tendsto (fun θ ↦ L1Term c ξ θ + L2Term c ξ θ) atBot _
  rw [← hsum]; exact h1.add (tendsto_L2Term_atBot hc0 hc2 hp0)

private lemma Lfun_tendsto_atBot_of_p_eq_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p = p0 c) : Tendsto (Lfun c p) atBot
      (nhds ((kappa2 c (p * c ^ 4 / 4) / kappa1 c (p * c ^ 4 / 4)) *
        (1 / 2 - Real.arctan (-theta2 c p * kappa1 c (p * c ^ 4 / 4)) / Real.pi))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have hs_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hratio1 : Tendsto (fun θ ↦ num1 c ξ θ / denom1 c ξ θ) atBot atBot := by
    rw [show (fun θ ↦ num1 c ξ θ / denom1 c ξ θ) = fun θ ↦
        kappa2 c ξ * θ + kappa2 c ξ * (-kappa1 c ξ ^ 2 + ξ) / (ξ * Real.sqrt (2 - c ^ 2)) by
      ext θ; rw [num1_def, denom1_factor hc0 hp0,
        (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mpr hp, zero_mul, zero_add]
      dsimp only [ξ]; field_simp [hξ0.ne', hs_pos.ne']; ring]
    exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hk2)
  have h1 : Tendsto (L1Term c ξ) atBot (nhds 0) := by
    rw [L1Term_eq_fun]; have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hratio1).div_const Real.pi)
    rwa [show (1 / 2 + -(Real.pi / 2) / Real.pi : ℝ) = 0 by
      field_simp [Real.pi_ne_zero]; ring] at hlim
  change Tendsto (fun θ ↦ L1Term c ξ θ + L2Term c ξ θ) atBot _
  simpa using h1.add (tendsto_L2Term_atBot hc0 hc2 hp0)

private lemma num_at_root_neg {c ξ θ a b : ℝ} (hc2 : c ^ 2 ≤ 2) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (ha : 0 < a) (hb : 0 < b) (hsum : a ^ 2 + b ^ 2 = c ^ 2) (hmul : a ^ 2 * b ^ 2 = ξ)
    (hD0 : ξ * (θ * b ^ 2 + Real.sqrt (2 - c ^ 2) + θ * (1 - c ^ 2)) = 0)
    (hcoeff : 0 < b ^ 2 + (1 - c ^ 2)) :
    a * (-b ^ 2 + ξ + ξ * θ * Real.sqrt (2 - c ^ 2)) < 0 := by
  have hwr := wronskian_aux (θ := θ) hc2 hsum hmul
  rw [hD0, mul_zero, zero_sub] at hwr
  have hpos := mul_pos (mul_pos ha (mul_pos hξ0 (pow_pos hb 2))) (sub_pos.mpr hξ1)
  have hcpos : 0 < ξ * (b ^ 2 + (1 - c ^ 2)) := mul_pos hξ0 hcoeff
  exact neg_pos.mp (pos_of_mul_pos_left (by rw [neg_mul, hwr]; linarith) hcpos.le)

private lemma num1_at_theta1_neg {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) : num1 c (p * c ^ 4 / 4) (theta1 c p) < 0 := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  exact num_at_root_neg hc2.le hξ0 (xi_lt_one hc2 hξ_lt) (kappa2_pos hc0.ne')
    (kappa1_pos hξ0 hξ_lt.le) (by linarith [kappa1_sq_add_kappa2_sq (c := c) hξ0.le])
    (by rw [mul_comm]; exact kappa1_sq_mul_kappa2_sq hξ0.le hξ_lt.le)
    ((denom1_eq_zero_iff hc0 hc2 hp0 hp1 hp.ne' (theta1 c p)).mpr rfl)
    (by linarith [kappa1_sq_eq (c := c) hξ0.le, sqrt_disc_eq_p c p,
      (denom1_coeff_pos_iff hc0 hc2 hp1.le).mpr hp])

private lemma num2_at_theta2_neg {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) : num2 c (p * c ^ 4 / 4) (theta2 c p) < 0 := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  exact num_at_root_neg hc2.le hξ0 (xi_lt_one hc2 hξ_lt) (kappa1_pos hξ0 hξ_lt.le)
    (kappa2_pos hc0.ne') (kappa1_sq_add_kappa2_sq hξ0.le) (kappa1_sq_mul_kappa2_sq hξ0.le hξ_lt.le)
    ((denom2_eq_zero_iff hc0 hc2 hp0 (theta2 c p)).mpr rfl)
    (by linarith [kappa2_sq_eq (c := c) hξ0.le, sqrt_disc_eq_p c p, denom2_coeff_pos hc2 p])

private lemma tendsto_arctan_div_atTop_of_neg {s : Set ℝ} {N D : ℝ → ℝ} {a : ℝ}
    (hN : Continuous N) (hNa : N a < 0) (hD : Continuous D) (hDa : D a = 0)
    (hD_neg : ∀ᶠ x in 𝓝[s] a, D x < 0) :
    Tendsto (fun x ↦ Real.arctan (N x / D x)) (𝓝[s] a) (nhds (Real.pi / 2)) := by
  have hg_pos : ∀ᶠ x in 𝓝[s] a, 0 < -D x := hD_neg.mono fun _ hx ↦ neg_pos.mpr hx
  have hg : Tendsto (fun x ↦ -D x) (𝓝[s] a) (nhds 0) := by
    rw [← neg_zero, ← hDa]; exact hD.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x ↦ N x / D x) (𝓝[s] a) atTop := by
    rw [show (fun x ↦ N x / D x) = fun x ↦ (-N x) / (-D x) by ext x; ring]
    exact (hN.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds).pos_mul_atTop
      (neg_pos.mpr hNa) (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg hg_pos))
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hratio

private lemma tendsto_arctan_div_atBot_of_pos {s : Set ℝ} {N D : ℝ → ℝ} {a : ℝ}
    (hN : Continuous N) (hNa : N a < 0) (hD : Continuous D) (hDa : D a = 0)
    (hD_pos : ∀ᶠ x in 𝓝[s] a, 0 < D x) :
    Tendsto (fun x ↦ Real.arctan (N x / D x)) (𝓝[s] a) (nhds (-(Real.pi / 2))) := by
  have hg : Tendsto D (𝓝[s] a) (nhds 0) := by
    rw [← hDa]; exact hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos_div : Tendsto (fun x ↦ (-N x) / D x) (𝓝[s] a) atTop :=
    (hN.continuousAt.tendsto.neg.mono_left nhdsWithin_le_nhds).pos_mul_atTop
      (neg_pos.mpr hNa) (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg hD_pos))
  have hratio : Tendsto (fun x ↦ N x / D x) (𝓝[s] a) atBot := by
    rw [show (fun x ↦ N x / D x) = fun x ↦ -((-N x) / D x) by ext x; ring]
    exact tendsto_neg_atTop_atBot.comp hpos_div
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hratio

private lemma Lfun_tendsto_theta1_aux {c p a L1 : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) {s : Set ℝ}
    (hs : 𝓝[s] (theta1 c p) ≤ 𝓝 (theta1 c p))
    (harc : Tendsto (fun θ ↦ Real.arctan (num1 c (p * c ^ 4 / 4) θ /
        denom1 c (p * c ^ 4 / 4) θ)) (𝓝[s] (theta1 c p)) (nhds a))
    (ha : 1 / 2 + a / Real.pi = L1) : Tendsto (Lfun c p) (𝓝[s] (theta1 c p))
      (nhds (L1 + L2Term c (p * c ^ 4 / 4) (theta1 c p))) := by
  let ξ := p * c ^ 4 / 4; have h12 := theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp
  have hL1 : Tendsto (L1Term c ξ) (𝓝[s] (theta1 c p)) (nhds L1) := by
    rw [L1Term_eq_fun]; have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      (harc.div_const Real.pi); rwa [ha] at hlim
  have hL2 := (hasDerivAt_L2Term hc0 hc2 hp0 hp1 h12).continuousAt.tendsto.mono_left hs
  change Tendsto (fun θ ↦ L1Term c ξ θ + L2Term c ξ θ) (𝓝[s] (theta1 c p)) _; exact hL1.add hL2

/-- Left-hand limit of `Lfun c p` at $\theta_1(c, p)$ when $p > p_0(c)$ is
$1 + \mathrm{L2Term}(c, \xi, \theta_1)$. -/
theorem Lfun_tendsto_theta1_left {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) : Tendsto (Lfun c p) (𝓝[<] (theta1 c p))
      (nhds (1 + L2Term c (p * c ^ 4 / 4) (theta1 c p))) :=
  Lfun_tendsto_theta1_aux (s := Set.Iio (theta1 c p)) (a := Real.pi / 2) (L1 := 1)
    hc0 hc2 hp0 hp1 hp nhdsWithin_le_nhds
    (tendsto_arctan_div_atTop_of_neg (by unfold num1; fun_prop)
      (num1_at_theta1_neg hc0 hc2 hp0 hp1 hp) (by unfold denom1; fun_prop)
      ((denom1_eq_zero_iff hc0 hc2 hp0 hp1 hp.ne' (theta1 c p)).mpr rfl)
      (Eventually.mono self_mem_nhdsWithin fun _ hθ ↦
        denom1_neg_of_lt_theta1 hc0 hc2 hp0 hp1 hp hθ))
    (by field_simp [Real.pi_ne_zero]; ring)

/-- Right-hand limit of `Lfun c p` at $\theta_1(c, p)$ when $p > p_0(c)$ is
$\mathrm{L2Term}(c, \xi, \theta_1)$ (so the jump across $\theta_1$ equals $1$). -/
theorem Lfun_tendsto_theta1_right {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) : Tendsto (Lfun c p) (𝓝[>] (theta1 c p))
      (nhds (L2Term c (p * c ^ 4 / 4) (theta1 c p))) := by
  have h := Lfun_tendsto_theta1_aux (s := Set.Ioi (theta1 c p)) (a := -(Real.pi / 2)) (L1 := 0)
    hc0 hc2 hp0 hp1 hp nhdsWithin_le_nhds
    (tendsto_arctan_div_atBot_of_pos (by unfold num1; fun_prop)
      (num1_at_theta1_neg hc0 hc2 hp0 hp1 hp) (by unfold denom1; fun_prop)
      ((denom1_eq_zero_iff hc0 hc2 hp0 hp1 hp.ne' (theta1 c p)).mpr rfl)
      (Eventually.mono self_mem_nhdsWithin fun _ hθ ↦
        denom1_pos_of_gt_theta1 hc0 hc2 hp0 hp1 hp hθ))
    (by field_simp [Real.pi_ne_zero]; ring)
  rwa [zero_add] at h

/-- Left-hand limit of `Lfun c p` at $\theta_2(c, p)$ is $\mathrm{L1Term}(c, \xi, \theta_2)$. -/
theorem Lfun_tendsto_theta2_left {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) : Tendsto (Lfun c p) (𝓝[<] (theta2 c p))
      (nhds (L1Term c (p * c ^ 4 / 4) (theta2 c p))) := by
  let ξ := p * c ^ 4 / 4; have h2neg := theta2_neg hc2 (c := c) (p := p)
  have hne1 : theta2 c p ≠ theta1 c p := by
    rcases lt_trichotomy p (p0 c) with hp | rfl | hp
    · linarith [theta1_pos_of_p_lt_p0 hc0 hc2 hp1.le hp]
    · rw [theta1_def, (denom1_coeff_eq_zero_iff hc0 hc2 hp1.le).mpr rfl, div_zero]; exact h2neg.ne
    · exact (theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp).ne'
  have hL1 := (hasDerivAt_L1Term hc0 hc2 hp0 hp1 hne1).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] (theta2 c p) ≤ 𝓝 (theta2 c p))
  have harc := tendsto_arctan_div_atTop_of_neg (by unfold num2; fun_prop)
    (num2_at_theta2_neg hc0 hc2 hp0 hp1) (by unfold denom2; fun_prop)
    ((denom2_eq_zero_iff hc0 hc2 hp0 (theta2 c p)).mpr rfl)
    (Eventually.mono self_mem_nhdsWithin fun θ hθ ↦ denom2_lt_zero hc0 hc2 hp0 hθ)
  have hL2 : Tendsto (L2Term c ξ) (𝓝[<] (theta2 c p)) (nhds 0) := by
    rw [L2Term_eq_fun]; have hlim := (tendsto_const_nhds (x := kappa2 c ξ / kappa1 c ξ)).mul
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (harc.div_const Real.pi))
    rwa [show (kappa2 c ξ / kappa1 c ξ) * (1 / 2 - (Real.pi / 2) / Real.pi) = 0 by
      field_simp [Real.pi_ne_zero]; ring] at hlim
  change Tendsto (fun θ ↦ L1Term c ξ θ + L2Term c ξ θ) (𝓝[<] (theta2 c p)) _
  simpa using hL1.add hL2

/-- Range inclusion $\mathrm{L2Term}(c, \xi, \theta_1(c, p)) \in (0, \kappa_2 / (2 \kappa_1))$ when
$p > p_0(c)$. -/
theorem L2Term_at_theta1_mem_Ioo {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) : L2Term c (p * c ^ 4 / 4) (theta1 c p) ∈
      Set.Ioo 0 (kappa2 c (p * c ^ 4 / 4) / (2 * kappa1 c (p * c ^ 4 / 4))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have h12 := theta1_lt_theta2_of_p_gt_p0 hc0 hc2 hp1 hp
  have hN2_neg : num2 c ξ (theta1 c p) < 0 := by
    rw [num2_def]; have hmul := kappa1_sq_mul_kappa2_sq (c := c) hξ0.le hξ_lt.le
    have hA : -kappa2 c ξ ^ 2 + ξ < 0 := by
      rw [show -kappa2 c ξ ^ 2 + ξ = -kappa2 c ξ ^ 2 * (1 - kappa1 c ξ ^ 2) by
        linear_combination -hmul]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hk2))
        (sub_pos.mpr (kappa1_sq_lt_one hc2 hξ0.le))
    have hB := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hξ0 (lt_trans h12 (theta2_neg hc2)))
      (Real.sqrt_pos.mpr (by linarith : 0 < 2 - c ^ 2))
    exact mul_neg_of_pos_of_neg hk1 (by linarith)
  have harc_pos := Real.arctan_pos.mpr
    (div_pos_of_neg_of_neg hN2_neg (denom2_lt_zero hc0 hc2 hp0 h12))
  have harc_lt := Real.arctan_lt_pi_div_two (num2 c ξ (theta1 c p) / denom2 c ξ (theta1 c p))
  rw [L2Term_eq_num2_div_denom2]; have hratio_pos : 0 < kappa2 c ξ / kappa1 c ξ := div_pos hk2 hk1
  have hpos_arc : 0 < Real.arctan (num2 c ξ (theta1 c p) / denom2 c ξ (theta1 c p)) / Real.pi :=
    div_pos harc_pos Real.pi_pos
  have hlt1 : 1 / 2 - Real.arctan (num2 c ξ (theta1 c p) / denom2 c ξ (theta1 c p)) / Real.pi <
      1 / 2 := by linarith
  have hlt2 := mul_lt_mul_of_pos_left hlt1 hratio_pos
  refine ⟨mul_pos hratio_pos (by linarith [(div_lt_iff₀ Real.pi_pos).mpr (by linarith :
      Real.arctan (num2 c ξ (theta1 c p) / denom2 c ξ (theta1 c p)) < 1 / 2 * Real.pi)]), ?_⟩
  linarith [show (kappa2 c ξ / kappa1 c ξ) * (1 / 2) = kappa2 c ξ / (2 * kappa1 c ξ) by ring]

/-- Lower bound $1 + \mathrm{L2Term}(c, \xi, \theta_1) < L(c, p, \theta)$ on
$(-\infty, \theta_1(c, p))$ when $p > p_0(c)$. -/
theorem Lfun_lt_at_theta1 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) {θ : ℝ} (hθ : θ < theta1 c p) :
    1 + L2Term c (p * c ^ 4 / 4) (theta1 c p) < Lfun c p θ := by
  let θ₀ := (θ + theta1 c p) / 2; have hθ₀_gt : θ < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < theta1 c p := by dsimp only [θ₀]; linarith
  have hanti := Lfun_strictAntiOn_Iio_theta1 hc0 hc2 hp0 hp1 hp
  linarith [hanti hθ hθ₀_lt hθ₀_gt, le_of_tendsto (Lfun_tendsto_theta1_left hc0 hc2 hp0 hp1 hp)
    (Eventually.mono (Ioo_mem_nhdsLT hθ₀_lt) fun x hx ↦ (hanti hθ₀_lt hx.2 hx.1).le)]

/-- Upper bound $L(c, p, \theta) < \mathrm{L2Term}(c, \xi, \theta_1)$ on
$(\theta_1(c, p), \theta_2(c, p))$ when $p > p_0(c)$. -/
theorem Lfun_gt_at_theta1 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p0 c < p) {θ : ℝ} (hθ1 : theta1 c p < θ) (hθ2 : θ < theta2 c p) :
    Lfun c p θ < L2Term c (p * c ^ 4 / 4) (theta1 c p) := by
  let θ₀ := (theta1 c p + θ) / 2; have hθ₀_gt : theta1 c p < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < θ := by dsimp only [θ₀]; linarith
  have hθ₀_lt2 : θ₀ < theta2 c p := lt_trans hθ₀_lt hθ2
  have hanti := Lfun_strictAntiOn_Ioo_theta1_theta2 hc0 hc2 hp0 hp1
  linarith [hanti ⟨hθ₀_gt, hθ₀_lt2⟩ ⟨hθ1, hθ2⟩ hθ₀_lt,
    ge_of_tendsto (Lfun_tendsto_theta1_right hc0 hc2 hp0 hp1 hp)
      (Eventually.mono (Ioo_mem_nhdsGT hθ₀_gt) fun x hx ↦
        (hanti ⟨hx.1, lt_trans hx.2 hθ₀_lt2⟩ ⟨hθ₀_gt, hθ₀_lt2⟩ hx.2).le)]

private lemma L1Term_pos (c ξ θ : ℝ) : 0 < L1Term c ξ θ := by
  rw [L1Term_eq_num1_div_denom1]
  have harc := Real.neg_pi_div_two_lt_arctan (num1 c ξ θ / denom1 c ξ θ)
  have h1 : -(1 / 2) * Real.pi < Real.arctan (num1 c ξ θ / denom1 c ξ θ) := by linarith
  linarith [(lt_div_iff₀ Real.pi_pos).mpr h1]

private lemma Lfun_lt_lim_atBot {c p b θ L : ℝ} (hanti : StrictAntiOn (Lfun c p) (Set.Iio b))
    (hθ : θ < b) (htend : Tendsto (Lfun c p) atBot (nhds L)) : Lfun c p θ < L := by
  have hle : Lfun c p (θ - 1) ≤ L := by
    refine ge_of_tendsto htend ?_; filter_upwards [eventually_lt_atBot (θ - 1)] with x hx
    exact (hanti (lt_trans hx (by linarith : θ - 1 < b)) (by linarith : θ - 1 < b) hx).le
  linarith [hanti (by linarith : θ - 1 < b) hθ (by linarith)]

private lemma Lfun_pos_of_tendsto_theta2 {c p a θ : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (ha : a < θ) (hθ : θ < theta2 c p)
    (hanti : StrictAntiOn (Lfun c p) (Set.Ioo a (theta2 c p))) : 0 < Lfun c p θ := by
  let θ₀ := (θ + theta2 c p) / 2; have hθ₀_gt : θ < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < theta2 c p := by dsimp only [θ₀]; linarith
  linarith [hanti ⟨ha, hθ⟩ ⟨lt_trans ha hθ₀_gt, hθ₀_lt⟩ hθ₀_gt,
    le_of_tendsto (Lfun_tendsto_theta2_left hc0 hc2 hp0 hp1)
      (Eventually.mono (Ioo_mem_nhdsLT hθ₀_lt) fun x hx ↦ (hanti ⟨lt_trans ha hθ₀_gt, hθ₀_lt⟩
        ⟨lt_trans (lt_trans ha hθ₀_gt) hx.1, hx.2⟩ hx.1).le),
    L1Term_pos c (p * c ^ 4 / 4) (theta2 c p)]

/-- Range inclusion on the first continuity branch $(-\infty, \theta_1(c, p))$ when
$p > p_0(c)$: $L(c, p, \theta) \in (1, 1 + \kappa_2 / (2 \kappa_1))$. -/
theorem Lfun_mem_Ioo_of_lt_theta1 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) {θ : ℝ} (hθ : θ < theta1 c p) :
    Lfun c p θ ∈ Set.Ioo 1 (1 + kappa2 c (p * c ^ 4 / 4) / (2 * kappa1 c (p * c ^ 4 / 4))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have hlt := Lfun_lt_lim_atBot (Lfun_strictAntiOn_Iio_theta1 hc0 hc2 hp0 hp1 hp) hθ
    (Lfun_tendsto_atBot hc0 hc2 hp0 hp1 hp.ne')
  have harc1 : Real.arctan (-theta1 c p * kappa2 c ξ) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two (-theta1 c p * kappa2 c ξ)]
  have hmul2 : 0 < (kappa2 c ξ / (kappa1 c ξ * Real.pi)) *
      Real.arctan (-theta2 c p * kappa1 c ξ) :=
    mul_pos (by positivity) (Real.arctan_pos.mpr (mul_pos (neg_pos.mpr (theta2_neg hc2)) hk1))
  exact ⟨by linarith [Lfun_lt_at_theta1 hc0 hc2 hp0 hp1 hp hθ,
    (L2Term_at_theta1_mem_Ioo hc0 hc2 hp0 hp1 hp).1],
    by linarith [show 1 / 2 * (1 + kappa2 c ξ / kappa1 c ξ) + 1 / 2 =
      1 + kappa2 c ξ / (2 * kappa1 c ξ) by ring]⟩

/-- Range inclusion on the second continuity branch $(\theta_1(c, p), \theta_2(c, p))$ when
$p > p_0(c)$: $L(c, p, \theta) \in (0, \kappa_2 / (2 \kappa_1))$. -/
theorem Lfun_mem_Ioo_of_mem_Ioo_theta1_theta2 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : p0 c < p) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (theta1 c p) (theta2 c p)) :
    Lfun c p θ ∈ Set.Ioo 0 (kappa2 c (p * c ^ 4 / 4) / (2 * kappa1 c (p * c ^ 4 / 4))) :=
  ⟨Lfun_pos_of_tendsto_theta2 hc0 hc2 hp0 hp1 hθ.1 hθ.2
      (Lfun_strictAntiOn_Ioo_theta1_theta2 hc0 hc2 hp0 hp1),
    lt_trans (Lfun_gt_at_theta1 hc0 hc2 hp0 hp1 hp hθ.1 hθ.2)
      (L2Term_at_theta1_mem_Ioo hc0 hc2 hp0 hp1 hp).2⟩

/-- Range inclusion on $(-\infty, \theta_2(c, p))$ when $p \le p_0(c)$:
$L(c, p, \theta) \in (0, 1/2 + \kappa_2 / (2 \kappa_1))$. -/
theorem Lfun_mem_Ioo_of_p_le_p0 {c p : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p ≤ p0 c) {θ : ℝ} (hθ : θ < theta2 c p) : Lfun c p θ ∈
      Set.Ioo 0 (1 / 2 + kappa2 c (p * c ^ 4 / 4) / (2 * kappa1 c (p * c ^ 4 / 4))) := by
  let ξ := p * c ^ 4 / 4; have hξ0 : 0 < ξ := xi_pos_of_p hc0 hp0
  have hξ_lt : ξ < c ^ 4 / 4 := xi_lt_of_p hc0 hp1
  have hk1 := kappa1_pos hξ0 hξ_lt.le; have hk2 := kappa2_pos (ξ := ξ) hc0.ne'
  have hanti := Lfun_strictAntiOn_Iio_theta2 hc0 hc2 hp0 hp1 hp
  have hlo : 0 < Lfun c p θ := Lfun_pos_of_tendsto_theta2 hc0 hc2 hp0 hp1 (sub_one_lt θ) hθ
    (hanti.mono fun _ hx ↦ hx.2)
  have harc2 := Real.arctan_pos.mpr (mul_pos (neg_pos.mpr (theta2_neg hc2 (p := p))) hk1)
  rcases eq_or_lt_of_le hp with hp_eq | hp_lt
  · have hlt := Lfun_lt_lim_atBot hanti hθ (Lfun_tendsto_atBot_of_p_eq_p0 hc0 hc2 hp0 hp1 hp_eq)
    have hlt_half := mul_lt_mul_of_pos_left (by linarith [div_pos harc2 Real.pi_pos] :
      1 / 2 - Real.arctan (-theta2 c p * kappa1 c ξ) / Real.pi < 1 / 2) (div_pos hk2 hk1)
    have hsum : (kappa2 c ξ / kappa1 c ξ) * (1 / 2) = kappa2 c ξ / (2 * kappa1 c ξ) := by ring
    exact ⟨hlo, by linarith⟩
  · have hlt := Lfun_lt_lim_atBot hanti hθ (Lfun_tendsto_atBot hc0 hc2 hp0 hp1 hp_lt.ne)
    have hterm1 : Real.arctan (-theta1 c p * kappa2 c ξ) / Real.pi < 0 :=
      div_neg_of_neg_of_pos (Real.arctan_lt_zero.mpr (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (theta1_pos_of_p_lt_p0 hc0 hc2 hp1.le hp_lt)) hk2)) Real.pi_pos
    have hterm2 : 0 < (kappa2 c ξ / (kappa1 c ξ * Real.pi)) *
        Real.arctan (-theta2 c p * kappa1 c ξ) := mul_pos (by positivity) harc2
    exact ⟨hlo, by linarith [show 1 / 2 * (1 + kappa2 c ξ / kappa1 c ξ) =
      1 / 2 + kappa2 c ξ / (2 * kappa1 c ξ) by ring]⟩

end Papers.arxiv_2501_07940
