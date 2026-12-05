module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09209.LoopBlowUp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Regular Solutions and Equivalence with the Unregularized Delay Equation

This module formalizes the direct transformation between the regularized second-order delay
equation for blown-up loops, the unregularized second-order delay equation for planar curves, and
the second-order Stark-Zeeman periodic orbit ODE in Urs Frauenfelder, *Periodic orbits in
time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

Rather than dividing by the auxiliary function $\beta(t)$ or differentiating the magnetic field $B$,
we establish the conservation law $\frac{d}{dt}\bigl(|q(t)|^3\,\mathrm{Re}\,\beta(t)\bigr) = 0$
directly from the smooth right-hand side of the unregularized delay identity, deduce
$\beta(t) = \mu / |q(t)|^3$, and integrate over one period via integration by parts to obtain
$\mu = -1$. We also prove the converse implication from the second-order Stark-Zeeman ODE to the
unregularized delay equation, establishing full equivalence in the regular regime.

## Main declarations

* `Papers.arxiv_2503_09209.epsilonField1_reparamInvLift_div`,
  `Papers.arxiv_2503_09209.epsilonField2_reparamInvLift_div`,
  `Papers.arxiv_2503_09209.epsilonField3_reparamInvLift_div`,
  `Papers.arxiv_2503_09209.magneticTerm_reparamInvLift_blownUpCurve`: pointwise quotient and
  Lorentz reparametrization identities outside collision times.
* `Papers.arxiv_2503_09209.blownUpCurve_unregularizedDelayEq_iff_at`,
  `Papers.arxiv_2503_09209.blownUpCurve_unregularizedDelayEq_at`: pointwise transformation from
  the regularized delay equation for $z$ to the unregularized delay equation for $q_z$ at any
  non-collision time $t$ with $z(\tau_z(t)) \neq 0$.
* `Papers.arxiv_2503_09209.satisfiesUnregularizedDelayEq_loopBlowUp`,
  `Papers.arxiv_2503_09209.satisfiesUnregularizedDelayEq_twistedLoopBlowUp`: regular untwisted
  and twisted blow-up solutions satisfy the unregularized delay equation.
* `Papers.arxiv_2503_09209.betaFunc`,
  `Papers.arxiv_2503_09209.betaFunc_mul_norm_sq_eq`,
  `Papers.arxiv_2503_09209.betaFunc_im_eq_zero`,
  `Papers.arxiv_2503_09209.deriv_norm_cube_mul_betaFunc_eq_zero`,
  `Papers.arxiv_2503_09209.exists_const_betaFunc_eq`: the auxiliary function $\beta$, its real
  values, conservation of $|q(t)|^3\,\mathrm{Re}\,\beta(t)$, and reduction to a $\mu$-Coulomb
  Stark-Zeeman ODE.
* `Papers.arxiv_2503_09209.isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq`,
  `Papers.arxiv_2503_09209.satisfiesUnregularizedDelayEq_of_isStarkZeemanPeriodicOrbit`,
  `Papers.arxiv_2503_09209.satisfiesUnregularizedDelayEq_iff_isStarkZeemanPeriodicOrbit`:
  determination of $\mu = -1$ and equivalence between the unregularized delay equation and periodic
  Stark-Zeeman orbits on $\mathfrak{LQ}$.
* `Papers.arxiv_2503_09209.isStarkZeemanPeriodicOrbit_loopBlowUp_of_satisfiesDelayEq`,
  `Papers.arxiv_2503_09209.isStarkZeemanPeriodicOrbit_twistedLoopBlowUp_of_satisfiesDelayEq`,
  `Papers.arxiv_2503_09209.satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_loopBlowUp`,
  `Papers.arxiv_2503_09209.satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp`:
  direct ODE correspondence for untwisted and twisted regular blown-up loops.

## Source correspondence

* Section 5 (`\label{regular}`, eqs. `\label{t1}`–`\label{t4}`):
  `epsilonField1_reparamInvLift_div`, `epsilonField2_reparamInvLift_div`,
  `epsilonField3_reparamInvLift_div`, and `magneticTerm_reparamInvLift_blownUpCurve` (alongside
  `\label{t5}` `loopElectricMean_blownUpCurve` and `\label{t6}` `loopElectricMoment_blownUpCurve`
  in `LoopBlowUp.lean`).
* Section 5 (`\label{regular}`, eq. `\label{delayq}`): `blownUpCurve_unregularizedDelayEq_iff_at`,
  `blownUpCurve_unregularizedDelayEq_at`, `satisfiesUnregularizedDelayEq_loopBlowUp`,
  `satisfiesUnregularizedDelayEq_twistedLoopBlowUp`, `satisfiesUnregularizedDelayEq_loopBlowUp_iff`,
  and `satisfiesUnregularizedDelayEq_twistedLoopBlowUp_iff`.
* Section 5 (`\label{regular}`, eqs. `\label{bet}`–`\label{mode}`): `betaFunc`,
  `betaFunc_mul_norm_sq_eq`, `betaFunc_im_eq_zero`, `betaFunc_re_mul_norm_sq_eq`,
  `deriv_norm_cube_mul_betaFunc_eq_zero`, and `exists_const_betaFunc_eq`.
* Section 5 (`\label{regular}`, determination of $\mu = -1$ and equivalence with `\label{ode2}`):
  `betaFunc_eq_neg_inv_norm_cube`, `isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq`,
  `satisfiesUnregularizedDelayEq_of_isStarkZeemanPeriodicOrbit`,
  `satisfiesUnregularizedDelayEq_iff_isStarkZeemanPeriodicOrbit`,
  `isStarkZeemanPeriodicOrbit_loopBlowUp_of_satisfiesDelayEq`,
  `isStarkZeemanPeriodicOrbit_twistedLoopBlowUp_of_satisfiesDelayEq`,
  `satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_loopBlowUp`,
  `satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp`, and
  `satisfiesDelayEq_keplerTwistedSqrtLoop`.

## Formalization Notes

None.
-/

public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-! ### 1. Pointwise Reparametrization Identities and Transformation to Unregularized Delay Eq -/

/-- Quotient form of the first electric auxiliary field along `blownUpCurve z` outside collisions:
$\frac{\varepsilon_1(z)(\tau_z(t))}{z(\tau_z(t))} = \int_t^1 \dot{E}_s(q_z(s))\,ds$. -/
theorem epsilonField1_reparamInvLift_div {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    epsilonField1 E z (reparamInvLift z t) / z (reparamInvLift z t) =
      ((∫ s in t..1, timeDerivElectric E s (blownUpCurve z s) : ℝ) : ℂ) := by
  rw [epsilonField1_reparamInvLift hQ₀ hE hz hper hpos hfin hm t, mul_div_cancel_right₀ _ hne]

/-- Quotient form of the second electric auxiliary field along `blownUpCurve z` outside collisions:
$\frac{\varepsilon_2(z)(\tau_z(t))}{\overline{q_z(t)}\,z(\tau_z(t))} = \nabla E_t(q_z(t))$. -/
theorem epsilonField2_reparamInvLift_div {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ)
    {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    epsilonField2 E z (reparamInvLift z t) /
        (starRingEnd ℂ (blownUpCurve z t) * z (reparamInvLift z t)) =
      complexGrad (electricPotentialAt E (t : UnitAddCircle)) (blownUpCurve z t) := by
  have hq_ne : blownUpCurve z t ≠ 0 := by
    rw [blownUpCurve_apply]
    exact pow_ne_zero 2 hne
  have hconj_ne : starRingEnd ℂ (blownUpCurve z t) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hq_ne
  rw [epsilonField2_reparamInvLift hz hper hpos hfin E t]
  field_simp [hne, hconj_ne]

/-- Quotient form of the third electric auxiliary field along `blownUpCurve z` outside collisions:
$\frac{\varepsilon_3(z)(\tau_z(t))}{z(\tau_z(t))} = E_t(q_z(t))$. -/
theorem epsilonField3_reparamInvLift_div {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (E : ℂ → UnitAddCircle → ℝ)
    {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    epsilonField3 E z (reparamInvLift z t) / z (reparamInvLift z t) =
      (E (blownUpCurve z t) (t : UnitAddCircle) : ℂ) := by
  rw [epsilonField3_reparamInvLift hz hper hpos hfin E t, mul_div_cancel_right₀ _ hne]

/-- Transformation of the magnetic Lorentz term along `blownUpCurve z` outside collisions:
$\frac{2\|z\|_{L^2}^4 |z(\tau_z(t))|^2 B(q_z(t))}{\overline{q_z(t)}\,z(\tau_z(t))\,\|z\|_{L^2}^2}
\,i\,z'(\tau_z(t)) = B(q_z(t))\,i\,\dot{q}_z(t)$. -/
theorem magneticTerm_reparamInvLift_blownUpCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖) (hpos : 0 < normSqIntegral z)
    (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite) (B : ℂ → ℝ)
    {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    (2 * (normSqIntegral z : ℂ) ^ 2 * ((‖z (reparamInvLift z t)‖ ^ 2 : ℝ) : ℂ) *
        (B (blownUpCurve z t) : ℂ)) /
      (starRingEnd ℂ (blownUpCurve z t) * z (reparamInvLift z t) * (normSqIntegral z : ℂ)) *
      Complex.I * deriv z (reparamInvLift z t) =
      (B (blownUpCurve z t) : ℂ) * Complex.I * deriv (blownUpCurve z) t := by
  rw [deriv_blownUpCurve hz hper hpos hfin hne]
  set τ₀ := reparamInvLift z t
  have hconj_z_ne : starRingEnd ℂ (z τ₀) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hn_ne : (normSqIntegral z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hnorm_z : ((‖z τ₀‖ ^ 2 : ℝ) : ℂ) = z τ₀ * starRingEnd ℂ (z τ₀) := by
    rw [← normSq_eq_norm_sq, mul_conj]
  have hconj_q : starRingEnd ℂ (blownUpCurve z t) = (starRingEnd ℂ (z τ₀)) ^ 2 := by
    rw [blownUpCurve_apply, map_pow]
  rw [hnorm_z, hconj_q]
  field_simp [hne, hconj_z_ne, hn_ne]

private lemma delayEqRHS_scaled_blownUpCurve {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    (1 / starRingEnd ℂ (blownUpCurve z t)) *
        (2 * (normSqIntegral z : ℂ) ^ 2 * delayEqRHS B E z (reparamInvLift z t) /
          z (reparamInvLift z t) - ((‖deriv (blownUpCurve z) t‖ ^ 2 / 2 : ℝ) : ℂ)) =
      unregularizedDelayRHS E (blownUpCurve z) t -
        (B (blownUpCurve z t) : ℂ) * Complex.I * deriv (blownUpCurve z) t -
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (blownUpCurve z t) := by
  have ht1 := epsilonField1_reparamInvLift_div hQ₀ hE hz hper hpos hfin hm hne
  have ht2 := epsilonField2_reparamInvLift_div hz hper hpos hfin E hne
  have ht3 := epsilonField3_reparamInvLift_div hz hper hpos hfin E hne
  have hmag := magneticTerm_reparamInvLift_blownUpCurve hz hper hpos hfin B hne
  have hq_eq_raw : (z (reparamInvLift z t)) ^ 2 = blownUpCurve z t :=
    (blownUpCurve_apply z t).symm
  set τ₀ := reparamInvLift z t
  set q := blownUpCurve z
  have hq_ne : q t ≠ 0 := by rw [← hq_eq_raw]; exact pow_ne_zero 2 hne
  have hconj_q_ne : starRingEnd ℂ (q t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hq_ne
  have hn_ne : normSqIntegral z ≠ 0 := hpos.ne'
  have hn_c_ne : (normSqIntegral z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn_ne
  have hkin : normSqIntegral (deriv q) = 4 * normSqIntegral z * normSqIntegral (deriv z) := by
    rw [normSqIntegral_def, (integral_norm_deriv_blownUpCurve_sq hz hper hpos hfin).2,
      ← normSqIntegral_def]
  have hcoul : (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) = (normSqIntegral z)⁻¹ :=
    (integral_inv_norm_blownUpCurve hz hper hpos hfin).2
  have hmean : electricPart E z = loopElectricMean E q :=
    (loopElectricMean_blownUpCurve hz hper hpos hfin E).symm
  have hmom : electricAuxPart E z = loopElectricMoment E q :=
    (loopElectricMoment_blownUpCurve hz hper hpos hfin E).symm
  have heps :
      -(1 / starRingEnd ℂ (q t)) * (epsilonField E z τ₀ / z τ₀) =
        -(1 / starRingEnd ℂ (q t)) *
          (((∫ s in t..1, timeDerivElectric E s (q s)) +
            E (q t) (t : UnitAddCircle) : ℝ) : ℂ) -
          complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t) := by
    rw [epsilonField_def, add_div, add_div, ht1, ht3, ← ht2]
    push_cast
    field_simp [hne, hconj_q_ne]
    ring
  have hconst_real :
      2 * normSqIntegral z ^ 2 *
          (normSqIntegral (deriv z) / normSqIntegral z +
            (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
            1 / (2 * normSqIntegral z ^ 3)) =
        loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
          ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹ := by
    rw [hmean, hmom, hkin, hcoul]
    field_simp [hn_ne]
    ring
  have hconst :
      (2 * (normSqIntegral z : ℂ) ^ 2 *
          (((normSqIntegral (deriv z) / normSqIntegral z +
            (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
            1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ₀) / z τ₀ =
        (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
          ∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹ : ℝ)) : ℂ) := by
    rw [mul_div_cancel_right₀ _ hne, ← hconst_real]
    push_cast
    ring
  rw [delayEqRHS_def, hq_eq_raw, unregularizedDelayRHS_def]
  have hsplit :
      (1 / starRingEnd ℂ (q t)) *
          (2 * (normSqIntegral z : ℂ) ^ 2 *
              (-epsilonField E z τ₀ / (2 * (normSqIntegral z : ℂ) ^ 2) -
                ((‖z τ₀‖ ^ 2 * B (q t) / normSqIntegral z : ℝ) : ℂ) * Complex.I * deriv z τ₀ +
                (((normSqIntegral (deriv z) / normSqIntegral z +
                  (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
                  1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ₀) / z τ₀ -
            ((‖deriv q t‖ ^ 2 / 2 : ℝ) : ℂ)) =
        -(1 / starRingEnd ℂ (q t)) * (epsilonField E z τ₀ / z τ₀) -
          ((2 * (normSqIntegral z : ℂ) ^ 2 * ((‖z τ₀‖ ^ 2 : ℝ) : ℂ) * (B (q t) : ℂ)) /
            (starRingEnd ℂ (q t) * z τ₀ * (normSqIntegral z : ℂ)) * Complex.I * deriv z τ₀) +
          (1 / starRingEnd ℂ (q t)) *
            ((2 * (normSqIntegral z : ℂ) ^ 2 *
              (((normSqIntegral (deriv z) / normSqIntegral z +
                (electricPart E z + electricAuxPart E z) / (2 * normSqIntegral z ^ 2) -
                1 / (2 * normSqIntegral z ^ 3) : ℝ)) : ℂ) * z τ₀) / z τ₀ -
              ((‖deriv q t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    push_cast
    field_simp [hne, hconj_q_ne, hn_c_ne]
    ring
  rw [hsplit, heps, hmag, hconst]
  push_cast
  ring

/-- Pointwise equivalence at any non-collision time $t \in \mathbb{R}$ ($z(\tau_z(t)) \neq 0$)
between the unregularized delay equation for $q_z = \mathrm{blownUpCurve}(z)$ at $t$ and the
regularized delay equation for $z$ at $\tau_z(t)$. -/
theorem blownUpCurve_unregularizedDelayEq_iff_at {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    deriv (deriv (blownUpCurve z)) t +
        (B (blownUpCurve z t) : ℂ) * Complex.I * deriv (blownUpCurve z) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (blownUpCurve z t) =
      unregularizedDelayRHS E (blownUpCurve z) t ↔
      deriv (deriv z) (reparamInvLift z t) = delayEqRHS B E z (reparamInvLift z t) := by
  have hd2 := deriv_deriv_blownUpCurve hz hper hpos hfin hne
  have hrhs := delayEqRHS_scaled_blownUpCurve hQ₀ B hE hz hper hpos hfin hm hne
  have hq_ne : blownUpCurve z t ≠ 0 := by rw [blownUpCurve_apply]; exact pow_ne_zero 2 hne
  set τ₀ := reparamInvLift z t
  set q := blownUpCurve z
  have hconj_q_ne : starRingEnd ℂ (q t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hq_ne
  have hn_c_ne : (normSqIntegral z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  have hdiff :
      deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
          complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t) -
          unregularizedDelayRHS E q t =
        (2 * (normSqIntegral z : ℂ) ^ 2 / (starRingEnd ℂ (q t) * z τ₀)) *
          (deriv (deriv z) τ₀ - delayEqRHS B E z τ₀) := by
    rw [hd2]
    have halg :
        (1 / starRingEnd ℂ (q t)) *
            (2 * (normSqIntegral z : ℂ) ^ 2 * deriv (deriv z) τ₀ / z τ₀ -
              ((‖deriv q t‖ ^ 2 / 2 : ℝ) : ℂ)) -
          (1 / starRingEnd ℂ (q t)) *
            (2 * (normSqIntegral z : ℂ) ^ 2 * delayEqRHS B E z τ₀ / z τ₀ -
              ((‖deriv q t‖ ^ 2 / 2 : ℝ) : ℂ)) =
          (2 * (normSqIntegral z : ℂ) ^ 2 / (starRingEnd ℂ (q t) * z τ₀)) *
            (deriv (deriv z) τ₀ - delayEqRHS B E z τ₀) := by
      field_simp [hne, hconj_q_ne]
      ring
    linear_combination hrhs + halg
  have hfac_ne : 2 * (normSqIntegral z : ℂ) ^ 2 / (starRingEnd ℂ (q t) * z τ₀) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn_c_ne)) (mul_ne_zero hconj_q_ne hne)
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hfac_ne, sub_eq_zero]

/-- **Pointwise transformation from the regularized delay equation to the unregularized delay
equation**: at any non-collision time $t \in \mathbb{R}$ where $z(\tau_z(t)) \neq 0$, if $z$
solves the regularized second-order delay equation, then $q_z = \mathrm{blownUpCurve}(z)$
satisfies the unregularized delay equation at $t$. -/
theorem blownUpCurve_unregularizedDelayEq_at {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : ∀ s, ‖z (s + 1)‖ = ‖z s‖)
    (hpos : 0 < normSqIntegral z) (hfin : (Icc (0 : ℝ) 1 ∩ {τ | z τ = 0}).Finite)
    (hm : ∀ τ, (z τ) ^ 2 ∈ Q₀) (hdelay : SatisfiesDelayEq B E z)
    {t : ℝ} (hne : z (reparamInvLift z t) ≠ 0) :
    deriv (deriv (blownUpCurve z)) t +
        (B (blownUpCurve z t) : ℂ) * Complex.I * deriv (blownUpCurve z) t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (blownUpCurve z t) =
      unregularizedDelayRHS E (blownUpCurve z) t :=
  (blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin hm hne).mpr
    ((satisfiesDelayEq_def B E z).mp hdelay (reparamInvLift z t))

/-- Equivalence between the regularized delay equation on an untwisted noncollisional loop
$z \in \mathfrak{LZ}$ and the unregularized delay equation on $\Sigma(z) \in \mathfrak{LQ}$. -/
theorem satisfiesUnregularizedDelayEq_loopBlowUp_iff {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : FreeLoop (squaringDomain Q₀)) :
    SatisfiesUnregularizedDelayEq B E (loopBlowUp z).periodicLift ↔
      SatisfiesDelayEq B E z.periodicLift := by
  have hz := z.contDiff_periodicLift
  have hper : ∀ s, ‖z.periodicLift (s + 1)‖ = ‖z.periodicLift s‖ :=
    fun s ↦ by rw [z.periodic_periodicLift s]
  have hm : ∀ τ, (z.periodicLift τ) ^ 2 ∈ Q₀ :=
    fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).1
  have hne : ∀ τ, z.periodicLift τ ≠ 0 :=
    fun τ ↦ (mem_squaringDomain_iff.mp (z.periodicLift_mem τ)).2
  have hpos := normSqIntegral_pos_of_ne_zero hz.continuous hne
  have hfin := finite_zeros_of_ne_zero hne
  rw [periodicLift_loopBlowUp, satisfiesUnregularizedDelayEq_def, satisfiesDelayEq_def]
  constructor
  · intro hq τ
    have hiff := blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin hm
      (t := reparamLift z.periodicLift τ) (hne _)
    rw [reparamInvLift_reparamLift hz hper hpos hfin τ] at hiff
    exact hiff.mp (hq (reparamLift z.periodicLift τ))
  · intro hdelay t
    exact (blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin hm (hne _)).mpr
      (hdelay _)

/-- Every untwisted noncollisional loop $z \in \mathfrak{LZ}$ solving the regularized delay
equation maps under $\Sigma$ to a solution of the unregularized delay equation. -/
theorem satisfiesUnregularizedDelayEq_loopBlowUp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : FreeLoop (squaringDomain Q₀)} (hdelay : SatisfiesDelayEq B E z.periodicLift) :
    SatisfiesUnregularizedDelayEq B E (loopBlowUp z).periodicLift :=
  (satisfiesUnregularizedDelayEq_loopBlowUp_iff hQ₀ B hE z).mpr hdelay

/-- Equivalence between the regularized delay equation on a twisted noncollisional loop
$z \in \mathfrak{L}_-\mathfrak{Z}$ and the unregularized delay equation on
$\Sigma(z) \in \mathfrak{LQ}$. -/
theorem satisfiesUnregularizedDelayEq_twistedLoopBlowUp_iff {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    (z : TwistedLoop (squaringDomain Q₀)) :
    SatisfiesUnregularizedDelayEq B E (twistedLoopBlowUp z).periodicLift ↔
      SatisfiesDelayEq B E z := by
  have hz := z.contDiff_toFun
  have hper := z.norm_add_one
  have hm : ∀ τ, (z τ) ^ 2 ∈ Q₀ := fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).1
  have hne : ∀ τ, z τ ≠ 0 := fun τ ↦ (mem_squaringDomain_iff.mp (z.apply_mem τ)).2
  have hpos := normSqIntegral_pos_of_ne_zero z.continuous hne
  have hfin := finite_zeros_of_ne_zero hne
  rw [periodicLift_twistedLoopBlowUp, satisfiesUnregularizedDelayEq_def, satisfiesDelayEq_def]
  constructor
  · intro hq τ
    have hiff := blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin hm
      (t := reparamLift z τ) (hne _)
    rw [reparamInvLift_reparamLift hz hper hpos hfin τ] at hiff
    exact hiff.mp (hq (reparamLift z τ))
  · intro hdelay t
    exact (blownUpCurve_unregularizedDelayEq_iff_at hQ₀ B hE hz hper hpos hfin hm (hne _)).mpr
      (hdelay _)

/-- Every twisted noncollisional loop $z \in \mathfrak{L}_-\mathfrak{Z}$ solving the regularized
delay equation maps under $\Sigma$ to a solution of the unregularized delay equation. -/
theorem satisfiesUnregularizedDelayEq_twistedLoopBlowUp {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {z : TwistedLoop (squaringDomain Q₀)} (hdelay : SatisfiesDelayEq B E z) :
    SatisfiesUnregularizedDelayEq B E (twistedLoopBlowUp z).periodicLift :=
  (satisfiesUnregularizedDelayEq_twistedLoopBlowUp_iff hQ₀ B hE z).mpr hdelay

/-! ### 2. Auxiliary Function $\beta$ and Conservation of $|q(t)|^3\,\mathrm{Re}\,\beta(t)$ -/

/-- The auxiliary function
$\beta(t) = \frac{\ddot{q}(t) + B(q(t))\,i\,\dot{q}(t) + \nabla E_t(q(t))}{q(t)}$
associated to a planar curve $q : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def betaFunc (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  (deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
    complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t)) / q t

/-- Defining formula for `betaFunc`. -/
theorem betaFunc_def (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) :
    betaFunc B E q t =
      (deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t)) / q t := by rfl

@[simp, grind =]
theorem betaFunc_apply (B : ℂ → ℝ) (E : ℂ → UnitAddCircle → ℝ) (q : ℝ → ℂ) (t : ℝ) :
    betaFunc B E q t =
      (deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t)) / q t := by rfl

private lemma betaFunc_mul_norm_sq_eq_of_at {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} {q : ℝ → ℂ}
    {t : ℝ}
    (hat : deriv (deriv q) t + (B (q t) : ℂ) * Complex.I * deriv q t +
        complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t) =
      unregularizedDelayRHS E q t)
    (hq : q t ≠ 0) :
    betaFunc B E q t * (‖q t‖ ^ 2 : ℂ) =
      (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
        (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
        (∫ s in t..1, timeDerivElectric E s (q s)) -
        E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 : ℝ)) : ℂ) := by
  have hconj_ne : starRingEnd ℂ (q t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hq
  have hnorm_sq : (‖q t‖ ^ 2 : ℂ) = q t * starRingEnd ℂ (q t) := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
  rw [betaFunc_def, hat, unregularizedDelayRHS_def, hnorm_sq]
  field_simp [hq, hconj_ne]

/-- Along any solution $q$ of the unregularized delay equation at a non-collision point
$q(t) \neq 0$, $\beta(t)\,|q(t)|^2$ equals the real delay-energy bracket. -/
theorem betaFunc_mul_norm_sq_eq {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} {q : ℝ → ℂ}
    (hdelay : SatisfiesUnregularizedDelayEq B E q) {t : ℝ} (hq : q t ≠ 0) :
    betaFunc B E q t * (‖q t‖ ^ 2 : ℂ) =
      (((loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
        (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
        (∫ s in t..1, timeDerivElectric E s (q s)) -
        E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 : ℝ)) : ℂ) :=
  betaFunc_mul_norm_sq_eq_of_at ((satisfiesUnregularizedDelayEq_def B E q).mp hdelay t) hq

/-- For any solution $q$ of the unregularized delay equation, $\beta(t)$ has zero imaginary part
whenever $q(t) \neq 0$. -/
theorem betaFunc_im_eq_zero {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} {q : ℝ → ℂ}
    (hdelay : SatisfiesUnregularizedDelayEq B E q) {t : ℝ} (hq : q t ≠ 0) :
    (betaFunc B E q t).im = 0 := by
  have h := congrArg Complex.im (betaFunc_mul_norm_sq_eq hdelay hq)
  simp only [← ofReal_pow, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))

/-- Real-part form of the identity $\mathrm{Re}\,\beta(t)\,|q(t)|^2 = \dots$ for a solution $q$ of
the unregularized delay equation at $q(t) \neq 0$. -/
theorem betaFunc_re_mul_norm_sq_eq {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} {q : ℝ → ℂ}
    (hdelay : SatisfiesUnregularizedDelayEq B E q) {t : ℝ} (hq : q t ≠ 0) :
    (betaFunc B E q t).re * ‖q t‖ ^ 2 =
      loopElectricMean E q + loopElectricMoment E q + normSqIntegral (deriv q) / 2 -
        (∫ s in (0 : ℝ)..1, (‖q s‖)⁻¹) -
        (∫ s in t..1, timeDerivElectric E s (q s)) -
        E (q t) (t : UnitAddCircle) - ‖deriv q t‖ ^ 2 / 2 := by
  have h := congrArg Complex.re (betaFunc_mul_norm_sq_eq hdelay hq)
  simp only [← ofReal_pow, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at h
  exact h

private lemma continuous_timeDerivElectric_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : ℝ → ℂ} (hq_cont : Continuous q) (hq_mem : ∀ s, q s ∈ Q₀) :
    Continuous (fun s : ℝ ↦ timeDerivElectric E s (q s)) := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2)) (Q₀ ×ˢ univ) :=
    hElift.fderiv_of_isOpen (hQ₀.prod isOpen_univ) (by simp)
  have htd_eq : ∀ s : ℝ,
      timeDerivElectric E s (q s) = fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q s, s) (0, 1) := by
    intro s
    have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q s, s) :=
      (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq_mem s, trivial⟩)).differentiableAt
        (by simp)
    have hinj : HasDerivAt (fun u : ℝ ↦ (q s, u)) (0, 1) s :=
      (hasDerivAt_const s (q s)).prodMk (hasDerivAt_id s)
    rw [timeDerivElectric_def]
    exact (hd_pair.hasFDerivAt.comp_hasDerivAt s hinj).deriv
  rw [funext htd_eq]
  exact (hfd_cd.continuousOn.comp_continuous (hq_cont.prodMk continuous_id)
    fun s ↦ ⟨hq_mem s, trivial⟩).clm_apply continuous_const

private lemma hasDerivAt_integral_to_one {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ u in s..(1 : ℝ), g u) (-g t) t := by
  have heq : (fun s : ℝ ↦ ∫ u in s..(1 : ℝ), g u) = fun s : ℝ ↦ -∫ u in (1 : ℝ)..s, g u :=
    funext fun s ↦ intervalIntegral.integral_symm (1 : ℝ) s
  rw [heq]
  exact ((hg.integral_hasStrictDerivAt (1 : ℝ) t).hasDerivAt).neg

private lemma hasDerivAt_electric_along {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : ℝ → ℂ} {t : ℝ} (hq_mem : q t ∈ Q₀) (hdq : HasDerivAt q (deriv q t) t) :
    HasDerivAt (fun s : ℝ ↦ E (q s) (s : UnitAddCircle))
      ((deriv q t *
          conj (complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t))).re +
        timeDerivElectric E t (q t)) t := by
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have hd_pair : DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q t, t) :=
    (hElift.contDiffAt ((hQ₀.prod isOpen_univ).mem_nhds ⟨hq_mem, trivial⟩)).differentiableAt
      (by simp)
  have hcurve : HasDerivAt (fun s : ℝ ↦ (q s, s)) (deriv q t, 1) t :=
    hdq.prodMk (hasDerivAt_id t)
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (q s, s)) t
    hd_pair.hasFDerivAt hcurve
  have hinj₁ : HasFDerivAt (fun z : ℂ ↦ (z, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) (q t) :=
    (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const t (q t))
  have hpart_q : fderiv ℝ (electricPotentialAt E (t : UnitAddCircle)) (q t) (deriv q t) =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q t, t) (deriv q t, 0) := by
    have hfn : electricPotentialAt E (t : UnitAddCircle) = fun z : ℂ ↦ E z (t : UnitAddCircle) :=
      funext (electricPotentialAt_apply E (t : UnitAddCircle))
    rw [hfn]
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (deriv q t))
      (hd_pair.hasFDerivAt.comp (q t) hinj₁).fderiv
  have hinj₂ : HasDerivAt (fun u : ℝ ↦ (q t, u)) (0, 1) t :=
    (hasDerivAt_const t (q t)).prodMk (hasDerivAt_id t)
  have hpart_t : timeDerivElectric E t (q t) =
      fderiv ℝ (fun p : ℂ × ℝ ↦ E p.1 p.2) (q t, t) (0, 1) := by
    rw [timeDerivElectric_def]
    exact (hd_pair.hasFDerivAt.comp_hasDerivAt t hinj₂).deriv
  refine hcomp.congr_deriv ?_
  have hdecomp : ((deriv q t, (1 : ℝ)) : ℂ × ℝ) = (deriv q t, 0) + (0, 1) := by ext <;> simp
  rw [hdecomp, map_add, ← hpart_q, ← hpart_t, re_mul_conj_complexGrad]

private lemma hasDerivAt_norm_sq_curve {f : ℝ → ℂ} {t : ℝ} (hf : HasDerivAt f (deriv f t) t) :
    HasDerivAt (fun s : ℝ ↦ ‖f s‖ ^ 2) (2 * (f t * conj (deriv f t)).re) t := by
  have h := (hasStrictFDerivAt_norm_sq (f t)).hasFDerivAt.comp_hasDerivAt t hf
  refine h.congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, Complex.inner, nsmul_eq_mul,
    Nat.cast_ofNat, mul_re, conj_re, conj_im]
  ring

private lemma hasDerivAt_norm_curve {f : ℝ → ℂ} {t : ℝ} (hf : HasDerivAt f (deriv f t) t)
    (hne : f t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖f s‖) ((f t * conj (deriv f t)).re / ‖f t‖) t := by
  have hsq_pos : 0 < ‖f t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have h := (hasDerivAt_norm_sq_curve hf).sqrt hsq_pos.ne'
  have heq : (fun s : ℝ ↦ √(‖f s‖ ^ 2)) = fun s : ℝ ↦ ‖f s‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg (f t))] at h
  refine h.congr_deriv ?_
  have hnorm_ne : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  field_simp [hnorm_ne]

private lemma hasDerivAt_energyDelayTerm {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hq_mem : ∀ s, q s ∈ Q₀) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ‖deriv q s‖ ^ 2 / 2 + E (q s) (s : UnitAddCircle) +
          ∫ u in s..(1 : ℝ), timeDerivElectric E u (q u))
      ((deriv q t *
          conj (deriv (deriv q) t +
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q t))).re) t := by
  have hdq : HasDerivAt q (deriv q t) t := (hq.differentiable (by simp) t).hasDerivAt
  have hcd_dq : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hddq : HasDerivAt (deriv q) (deriv (deriv q) t) t :=
    (hcd_dq.differentiable (by simp) t).hasDerivAt
  have hkin : HasDerivAt (fun s : ℝ ↦ ‖deriv q s‖ ^ 2 / 2)
      ((deriv q t * conj (deriv (deriv q) t)).re) t :=
    ((hasDerivAt_norm_sq_curve hddq).div_const 2).congr_deriv (by ring)
  have helec := hasDerivAt_electric_along hQ₀ hE (hq_mem t) hdq
  have hint := hasDerivAt_integral_to_one (continuous_timeDerivElectric_along hQ₀ hE hq.continuous
    hq_mem) t
  refine ((hkin.add helec).add hint).congr_deriv ?_
  rw [map_add, mul_add, add_re]
  ring

private lemma re_mul_conj_lorentz_eq_zero (b : ℝ) (v : ℂ) :
    (v * conj ((b : ℂ) * Complex.I * v)).re = 0 := by
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

private lemma hasDerivAt_norm_cube_mul_betaFunc {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : FreeLoop (puncturedDomain Q₀)}
    (hdelay : SatisfiesUnregularizedDelayEq B E q.periodicLift) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖q.periodicLift s‖ ^ 3 * (betaFunc B E q.periodicLift s).re) 0 t := by
  let qL := q.periodicLift
  have hq_sm : ContDiff ℝ ∞ qL := q.contDiff_periodicLift
  have hq_mem : ∀ s, qL s ∈ Q₀ := fun s ↦ (q.periodicLift_mem s).1
  have hq_ne : ∀ s, qL s ≠ 0 := fun s ↦ (q.periodicLift_mem s).2
  let C : ℝ :=
    loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
      ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  let f : ℝ → ℝ := fun s ↦ (betaFunc B E qL s).re * ‖qL s‖ ^ 2
  have hf_eq : f = fun s ↦
      C - (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
        ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) := by
    ext s
    dsimp only [f, C]
    rw [betaFunc_re_mul_norm_sq_eq hdelay (hq_ne s)]
    ring
  have hf_deriv : HasDerivAt f
      (-(betaFunc B E qL t).re * (qL t * conj (deriv qL t)).re) t := by
    rw [hf_eq]
    have hsub := (hasDerivAt_const t C).sub (hasDerivAt_energyDelayTerm hQ₀ hE hq_sm hq_mem t)
    refine hsub.congr_deriv ?_
    have hbeta_im : (betaFunc B E qL t).im = 0 := betaFunc_im_eq_zero hdelay (hq_ne t)
    have hbeta_real : betaFunc B E qL t = ((betaFunc B E qL t).re : ℂ) :=
      Complex.ext rfl (by rw [hbeta_im, ofReal_im])
    have hbeta_mul :
        deriv (deriv qL) t +
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
          ((betaFunc B E qL t).re : ℂ) * qL t -
            (B (qL t) : ℂ) * Complex.I * deriv qL t := by
      have hb := betaFunc_def B E qL t
      rw [hbeta_real, eq_div_iff (hq_ne t)] at hb
      linear_combination hb.symm
    have hre_inner : (deriv qL t * conj (((betaFunc B E qL t).re : ℂ) * qL t)).re =
        (betaFunc B E qL t).re * (qL t * conj (deriv qL t)).re := by
      simp only [map_mul, conj_ofReal, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    rw [hbeta_mul, map_sub, mul_sub, sub_re, hre_inner,
      re_mul_conj_lorentz_eq_zero (B (qL t)) (deriv qL t)]
    ring
  have hnorm_deriv :=
    hasDerivAt_norm_curve (hq_sm.differentiable (by simp) t).hasDerivAt (hq_ne t)
  have hprod := hnorm_deriv.mul hf_deriv
  have hfn : ((fun s : ℝ ↦ ‖qL s‖) * f) = fun s : ℝ ↦ ‖qL s‖ ^ 3 * (betaFunc B E qL s).re := by
    ext s; dsimp only [Pi.mul_apply, f]; ring
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  dsimp only [f]
  have hnorm_ne : ‖qL t‖ ≠ 0 := norm_ne_zero_iff.mpr (hq_ne t)
  field_simp [hnorm_ne]
  ring

/-- Conservation law $\frac{d}{dt}\bigl(|q(t)|^3\,\mathrm{Re}\,\beta(t)\bigr) = 0$ along any smooth
noncollisional loop solving the unregularized second-order delay equation, proved without dividing
by $\beta(t)$ or differentiating $B$. -/
theorem deriv_norm_cube_mul_betaFunc_eq_zero {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : FreeLoop (puncturedDomain Q₀)}
    (hdelay : SatisfiesUnregularizedDelayEq B E q.periodicLift) (t : ℝ) :
    deriv (fun s : ℝ ↦ ‖q.periodicLift s‖ ^ 3 * (betaFunc B E q.periodicLift s).re) t = 0 :=
  (hasDerivAt_norm_cube_mul_betaFunc hQ₀ hE hdelay t).deriv

/-- Along any smooth noncollisional loop $q \in \mathfrak{LQ}$ solving the unregularized delay
equation, there exists a constant $\mu \in \mathbb{R}$ such that $\beta(t) = \mu / |q(t)|^3$ and
$\ddot{q}(t) = \frac{\mu\,q(t)}{|q(t)|^3} - B(q(t))\,i\,\dot{q}(t) - \nabla E_t(q(t))$ for all
$t \in \mathbb{R}$. -/
theorem exists_const_betaFunc_eq {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : FreeLoop (puncturedDomain Q₀)}
    (hdelay : SatisfiesUnregularizedDelayEq B E q.periodicLift) :
    ∃ μ : ℝ, ∀ t : ℝ,
      betaFunc B E q.periodicLift t = ((μ / ‖q.periodicLift t‖ ^ 3 : ℝ) : ℂ) ∧
        deriv (deriv q.periodicLift) t =
          ((μ : ℂ) * q.periodicLift t) / (‖q.periodicLift t‖ : ℂ) ^ 3 -
            (B (q.periodicLift t) : ℂ) * Complex.I * deriv q.periodicLift t -
            complexGrad (electricPotentialAt E (t : UnitAddCircle)) (q.periodicLift t) := by
  let qL := q.periodicLift
  let g : ℝ → ℝ := fun s ↦ ‖qL s‖ ^ 3 * (betaFunc B E qL s).re
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero
      (fun s ↦ (hasDerivAt_norm_cube_mul_betaFunc hQ₀ hE hdelay s).differentiableAt)
      (deriv_norm_cube_mul_betaFunc_eq_zero hQ₀ hE hdelay) t 0
  refine ⟨g 0, fun t ↦ ?_⟩
  have hq_ne : qL t ≠ 0 := (q.periodicLift_mem t).2
  have hnorm_ne : ‖qL t‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
  have hcube_ne : ‖qL t‖ ^ 3 ≠ 0 := pow_ne_zero 3 hnorm_ne
  have hre_eq : (betaFunc B E qL t).re = g 0 / ‖qL t‖ ^ 3 :=
    (eq_div_iff hcube_ne).mpr (by rw [mul_comm]; exact hg_const t)
  have him_eq : (betaFunc B E qL t).im = 0 := betaFunc_im_eq_zero hdelay hq_ne
  have hbeta : betaFunc B E qL t = ((g 0 / ‖qL t‖ ^ 3 : ℝ) : ℂ) :=
    Complex.ext (by rw [hre_eq, ofReal_re]) (by rw [him_eq, ofReal_im])
  refine ⟨hbeta, ?_⟩
  have hb := betaFunc_def B E qL t
  rw [hbeta, eq_div_iff hq_ne] at hb
  have hcast : ((g 0 / ‖qL t‖ ^ 3 : ℝ) : ℂ) * qL t = ((g 0 : ℂ) * qL t) / (‖qL t‖ : ℂ) ^ 3 := by
    push_cast
    ring
  rw [hcast] at hb
  linear_combination hb.symm

/-! ### 3. Integration by Parts, $\mu = -1$, and Equivalence with Periodic Stark-Zeeman Orbits -/

private lemma integral_integral_to_one_eq_moment {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, ∫ s in t..(1 : ℝ), g s) = ∫ s in (0 : ℝ)..1, s * g s := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1) (u := id) (u' := fun _ ↦ 1)
    (v := fun t ↦ ∫ s in t..(1 : ℝ), g s) (v' := fun t ↦ -g t)
    (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hasDerivAt_integral_to_one hg t)
    intervalIntegrable_const (hg.neg.intervalIntegrable 0 1)
  simp only [id_eq, mul_neg, intervalIntegral.integral_neg, intervalIntegral.integral_same,
    mul_zero, zero_mul, sub_self, zero_sub, one_mul, neg_inj] at hibp
  exact hibp.symm

private lemma integral_energyDelayTerm {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hq_mem : ∀ s, q s ∈ Q₀) :
    (∫ t in (0 : ℝ)..1,
      (‖deriv q t‖ ^ 2 / 2 + E (q t) (t : UnitAddCircle) +
        ∫ s in t..(1 : ℝ), timeDerivElectric E s (q s))) =
      normSqIntegral (deriv q) / 2 + loopElectricMean E q + loopElectricMoment E q := by
  have hcd_dq : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hkin_cont : Continuous (fun t : ℝ ↦ ‖deriv q t‖ ^ 2 / 2) :=
    (hcd_dq.continuous.norm.pow 2).div_const 2
  have hElift := (isSmoothElectricPotential_iff_contDiffOn hQ₀ E).mp hE
  have helec_cont : Continuous (fun t : ℝ ↦ E (q t) (t : UnitAddCircle)) :=
    hElift.continuousOn.comp_continuous (hq.continuous.prodMk continuous_id)
      fun t ↦ ⟨hq_mem t, trivial⟩
  have hg_cont := continuous_timeDerivElectric_along hQ₀ hE hq.continuous hq_mem
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ s in t..(1 : ℝ), timeDerivElectric E s (q s)) :=
    (Differentiable.continuous fun t ↦ (hasDerivAt_integral_to_one hg_cont t).differentiableAt)
  have hi1 := hkin_cont.intervalIntegrable (μ := volume) 0 1
  have hi2 := helec_cont.intervalIntegrable (μ := volume) 0 1
  have hi3 := hint_cont.intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_div, ← normSqIntegral_def, ← loopElectricMean_def,
    integral_integral_to_one_eq_moment hg_cont, ← loopElectricMoment_def]

/-- Along any smooth noncollisional loop $q \in \mathfrak{LQ}$ solving the unregularized delay
equation, the auxiliary function satisfies $\beta(t) = -1 / |q(t)|^3$ (identifying $\mu = -1$). -/
theorem betaFunc_eq_neg_inv_norm_cube {Q₀ : Set ℂ} (hQ₀ : IsOpen Q₀)
    {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ} (hE : IsSmoothElectricPotential Q₀ E)
    {q : FreeLoop (puncturedDomain Q₀)}
    (hdelay : SatisfiesUnregularizedDelayEq B E q.periodicLift) (t : ℝ) :
    betaFunc B E q.periodicLift t = ((-1 / ‖q.periodicLift t‖ ^ 3 : ℝ) : ℂ) := by
  let qL := q.periodicLift
  obtain ⟨μ, hμ⟩ := exists_const_betaFunc_eq hQ₀ hE hdelay
  have hq_sm : ContDiff ℝ ∞ qL := q.contDiff_periodicLift
  have hq_mem : ∀ s, qL s ∈ Q₀ := fun s ↦ (q.periodicLift_mem s).1
  have hq_ne : ∀ s, qL s ≠ 0 := fun s ↦ (q.periodicLift_mem s).2
  let C : ℝ :=
    loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
      ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹
  let Ψ : ℝ → ℝ := fun s ↦
    ‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
      ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)
  have hpt : (fun s : ℝ ↦ μ * (‖qL s‖)⁻¹) = fun s : ℝ ↦ C - Ψ s := by
    ext s
    have hre := betaFunc_re_mul_norm_sq_eq hdelay (hq_ne s)
    rw [(hμ s).1, ofReal_re] at hre
    have hnorm_ne : ‖qL s‖ ≠ 0 := norm_ne_zero_iff.mpr (hq_ne s)
    have hmul : μ / ‖qL s‖ ^ 3 * ‖qL s‖ ^ 2 = μ * (‖qL s‖)⁻¹ := by
      field_simp [hnorm_ne]
    rw [hmul] at hre
    dsimp only [C, Ψ]
    linarith
  have hΨ_cont : Continuous Ψ :=
    Differentiable.continuous fun s ↦
      (hasDerivAt_energyDelayTerm hQ₀ hE hq_sm hq_mem s).differentiableAt
  have hint_eq : (∫ s in (0 : ℝ)..1, μ * (‖qL s‖)⁻¹) = ∫ s in (0 : ℝ)..1, (C - Ψ s) := by
    rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hΨ_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, one_smul,
    integral_energyDelayTerm hQ₀ hE hq_sm hq_mem] at hint_eq
  have hcoul_cont : Continuous (fun s : ℝ ↦ (‖qL s‖)⁻¹) :=
    hq_sm.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hq_ne s)
  have hcoul_pos : 0 < ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ :=
    intervalIntegral.integral_pos zero_lt_one hcoul_cont.continuousOn
      (fun s _ ↦ inv_nonneg.mpr (norm_nonneg _))
      ⟨0, ⟨le_rfl, zero_le_one⟩, inv_pos.mpr (norm_pos_iff.mpr (hq_ne 0))⟩
  have hμ_int : (μ + 1) * ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ = 0 := by
    dsimp only [C] at hint_eq
    linarith
  have hμ_val : μ = -1 := by
    linarith [(mul_eq_zero.mp hμ_int).resolve_right hcoul_pos.ne']
  rw [(hμ t).1, hμ_val]

/-- Every smooth noncollisional loop $q \in \mathfrak{LQ}$ solving the unregularized second-order
delay equation has Coulomb constant $\mu = -1$ and hence is a periodic Stark-Zeeman orbit. -/
theorem isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : FreeLoop (puncturedDomain Q₀)}
    (hdelay : SatisfiesUnregularizedDelayEq B E q.periodicLift) :
    IsStarkZeemanPeriodicOrbit Q₀ B E q := by
  rw [isStarkZeemanPeriodicOrbit_iff_coulomb hQ₀ B hE q]
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hq_ne : q.periodicLift t ≠ 0 := (q.periodicLift_mem t).2
  have hb := betaFunc_def B E q.periodicLift t
  rw [betaFunc_eq_neg_inv_norm_cube hQ₀ hE hdelay t, eq_div_iff hq_ne] at hb
  rw [loopSecondDeriv_coe, loopDeriv_coe, ← FreeLoop.periodicLift_apply]
  have hcast :
      ((-1 / ‖q.periodicLift t‖ ^ 3 : ℝ) : ℂ) * q.periodicLift t =
        -q.periodicLift t / (‖q.periodicLift t‖ : ℂ) ^ 3 := by
    push_cast
    ring
  rw [hcast] at hb
  linear_combination hb.symm

/-- Every smooth periodic Stark-Zeeman orbit $q \in \mathfrak{LQ}$ satisfies the unregularized
second-order delay equation. -/
theorem satisfiesUnregularizedDelayEq_of_isStarkZeemanPeriodicOrbit {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {q : FreeLoop (puncturedDomain Q₀)}
    (hode : IsStarkZeemanPeriodicOrbit Q₀ B E q) :
    SatisfiesUnregularizedDelayEq B E q.periodicLift := by
  let qL := q.periodicLift
  have hq_sm : ContDiff ℝ ∞ qL := q.contDiff_periodicLift
  have hq_mem : ∀ s, qL s ∈ Q₀ := fun s ↦ (q.periodicLift_mem s).1
  have hq_ne : ∀ s, qL s ≠ 0 := fun s ↦ (q.periodicLift_mem s).2
  have hcoul_ode := (isStarkZeemanPeriodicOrbit_iff_coulomb hQ₀ B hE q).mp hode
  let Φ : ℝ → ℝ := fun s ↦
    (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
      ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) - (‖qL s‖)⁻¹
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ 0 s := by
    intro s
    have hΨ_d := hasDerivAt_energyDelayTerm hQ₀ hE hq_sm hq_mem s
    have hdq : HasDerivAt qL (deriv qL s) s := (hq_sm.differentiable (by simp) s).hasDerivAt
    have hinv_d : HasDerivAt (fun u : ℝ ↦ (‖qL u‖)⁻¹)
        (-(deriv qL s * conj (qL s / (‖qL s‖ : ℂ) ^ 3)).re) s := by
      have hcomp := (hasFDerivAt_inv_norm (hq_ne s)).comp_hasDerivAt s hdq
      refine hcomp.congr_deriv ?_
      have hdiv : qL s / (‖qL s‖ : ℂ) ^ 3 = (((‖qL s‖ ^ 3)⁻¹ : ℝ) : ℂ) * qL s := by
        push_cast; ring
      rw [hdiv]
      simp only [smul_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul,
        map_mul, conj_ofReal, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    refine (hΨ_d.sub hinv_d).congr_deriv ?_
    have hs_ode := hcoul_ode (s : UnitAddCircle)
    rw [loopSecondDeriv_coe, loopDeriv_coe, ← FreeLoop.periodicLift_apply] at hs_ode
    have hsum :
        deriv (deriv qL) s +
            complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) +
            qL s / (‖qL s‖ : ℂ) ^ 3 =
          -((B (qL s) : ℂ) * Complex.I * deriv qL s) := by
      linear_combination hs_ode
    have hlin :
        (deriv qL s *
            conj (deriv (deriv qL) s +
              complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s))).re -
          -(deriv qL s * conj (qL s / (‖qL s‖ : ℂ) ^ 3)).re =
          (deriv qL s *
            conj (deriv (deriv qL) s +
              complexGrad (electricPotentialAt E (s : UnitAddCircle)) (qL s) +
              qL s / (‖qL s‖ : ℂ) ^ 3)).re := by
      simp only [map_add, mul_add, add_re]
      ring
    rw [hlin, hsum, map_neg, mul_neg, neg_re,
      re_mul_conj_lorentz_eq_zero (B (qL s)) (deriv qL s), neg_zero]
  have hΦ_const : ∀ t : ℝ, Φ t = Φ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) t 0
  have hΨ_cont : Continuous (fun s : ℝ ↦
      ‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
        ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u)) :=
    Differentiable.continuous fun s ↦
      (hasDerivAt_energyDelayTerm hQ₀ hE hq_sm hq_mem s).differentiableAt
  have hcoul_cont : Continuous (fun s : ℝ ↦ (‖qL s‖)⁻¹) :=
    hq_sm.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (hq_ne s)
  have hΦ_val : Φ 0 =
      normSqIntegral (deriv qL) / 2 + loopElectricMean E qL + loopElectricMoment E qL -
        ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ := by
    calc Φ 0
        = ∫ s in (0 : ℝ)..1, Φ 0 := by simp
      _ = ∫ s in (0 : ℝ)..1, Φ s :=
          intervalIntegral.integral_congr fun s _ ↦ (hΦ_const s).symm
      _ = (∫ s in (0 : ℝ)..1,
            (‖deriv qL s‖ ^ 2 / 2 + E (qL s) (s : UnitAddCircle) +
              ∫ u in s..(1 : ℝ), timeDerivElectric E u (qL u))) -
            ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ :=
          intervalIntegral.integral_sub (hΨ_cont.intervalIntegrable 0 1)
            (hcoul_cont.intervalIntegrable 0 1)
      _ = normSqIntegral (deriv qL) / 2 + loopElectricMean E qL + loopElectricMoment E qL -
            ∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹ := by
          rw [integral_energyDelayTerm hQ₀ hE hq_sm hq_mem]
  rw [satisfiesUnregularizedDelayEq_def]
  intro t
  have ht_ode := hcoul_ode (t : UnitAddCircle)
  rw [loopSecondDeriv_coe, loopDeriv_coe, ← FreeLoop.periodicLift_apply] at ht_ode
  have hlhs :
      deriv (deriv qL) t + (B (qL t) : ℂ) * Complex.I * deriv qL t +
          complexGrad (electricPotentialAt E (t : UnitAddCircle)) (qL t) =
        -qL t / (‖qL t‖ : ℂ) ^ 3 := by
    linear_combination ht_ode
  have hbracket :
      -(‖qL t‖)⁻¹ =
        loopElectricMean E qL + loopElectricMoment E qL + normSqIntegral (deriv qL) / 2 -
          (∫ s in (0 : ℝ)..1, (‖qL s‖)⁻¹) -
          (∫ s in t..1, timeDerivElectric E s (qL s)) -
          E (qL t) (t : UnitAddCircle) - ‖deriv qL t‖ ^ 2 / 2 := by
    have ht_const := (hΦ_const t).trans hΦ_val
    dsimp only [Φ] at ht_const
    linarith
  have hconj_ne : starRingEnd ℂ (qL t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hq_ne t)
  have hnorm_ne : (‖qL t‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq_ne t))
  have hnorm_sq : (‖qL t‖ : ℂ) ^ 2 = qL t * starRingEnd ℂ (qL t) := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
  rw [hlhs, unregularizedDelayRHS_def, ← hbracket]
  push_cast
  have hcoul_conj : -qL t / (‖qL t‖ : ℂ) ^ 3 = (1 / starRingEnd ℂ (qL t)) * -(‖qL t‖ : ℂ)⁻¹ := by
    have hpow3 : (‖qL t‖ : ℂ) ^ 3 = (qL t * starRingEnd ℂ (qL t)) * (‖qL t‖ : ℂ) := by
      rw [← hnorm_sq]; ring
    rw [hpow3]
    field_simp [hq_ne t, hconj_ne, hnorm_ne]
  exact hcoul_conj

/-- **Equivalence between the unregularized second-order delay equation and the second-order
Stark-Zeeman periodic orbit ODE** on $\mathfrak{LQ}$. -/
theorem satisfiesUnregularizedDelayEq_iff_isStarkZeemanPeriodicOrbit {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (q : FreeLoop (puncturedDomain Q₀)) :
    SatisfiesUnregularizedDelayEq B E q.periodicLift ↔ IsStarkZeemanPeriodicOrbit Q₀ B E q :=
  ⟨isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq hQ₀ hE,
    satisfiesUnregularizedDelayEq_of_isStarkZeemanPeriodicOrbit hQ₀ hE⟩

/-- Direct ODE correspondence for untwisted noncollisional loops: if $z \in \mathfrak{LZ}$ solves
the regularized delay equation, then $\Sigma(z) \in \mathfrak{LQ}$ is a periodic Stark-Zeeman
orbit. -/
theorem isStarkZeemanPeriodicOrbit_loopBlowUp_of_satisfiesDelayEq {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : FreeLoop (squaringDomain Q₀)}
    (hdelay : SatisfiesDelayEq B E z.periodicLift) :
    IsStarkZeemanPeriodicOrbit Q₀ B E (loopBlowUp z) :=
  isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq hQ₀ hE
    (satisfiesUnregularizedDelayEq_loopBlowUp hQ₀ hE hdelay)

/-- Direct ODE correspondence for twisted noncollisional loops: if
$z \in \mathfrak{L}_-\mathfrak{Z}$ solves the regularized delay equation, then
$\Sigma(z) \in \mathfrak{LQ}$ is a periodic Stark-Zeeman orbit. -/
theorem isStarkZeemanPeriodicOrbit_twistedLoopBlowUp_of_satisfiesDelayEq {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) {B : ℂ → ℝ} {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) {z : TwistedLoop (squaringDomain Q₀)}
    (hdelay : SatisfiesDelayEq B E z) :
    IsStarkZeemanPeriodicOrbit Q₀ B E (twistedLoopBlowUp z) :=
  isStarkZeemanPeriodicOrbit_of_satisfiesUnregularizedDelayEq hQ₀ hE
    (satisfiesUnregularizedDelayEq_twistedLoopBlowUp hQ₀ hE hdelay)

/-- Full equivalence between the regularized delay equation on an untwisted noncollisional loop
$z \in \mathfrak{LZ}$ and the periodic Stark-Zeeman ODE on $\Sigma(z) \in \mathfrak{LQ}$. -/
theorem satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_loopBlowUp {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (z : FreeLoop (squaringDomain Q₀)) :
    SatisfiesDelayEq B E z.periodicLift ↔ IsStarkZeemanPeriodicOrbit Q₀ B E (loopBlowUp z) :=
  (satisfiesUnregularizedDelayEq_loopBlowUp_iff hQ₀ B hE z).symm.trans
    (satisfiesUnregularizedDelayEq_iff_isStarkZeemanPeriodicOrbit hQ₀ B hE (loopBlowUp z))

/-- Full equivalence between the regularized delay equation on a twisted noncollisional loop
$z \in \mathfrak{L}_-\mathfrak{Z}$ and the periodic Stark-Zeeman ODE on
$\Sigma(z) \in \mathfrak{LQ}$. -/
theorem satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp {Q₀ : Set ℂ}
    (hQ₀ : IsOpen Q₀) (B : ℂ → ℝ) {E : ℂ → UnitAddCircle → ℝ}
    (hE : IsSmoothElectricPotential Q₀ E) (z : TwistedLoop (squaringDomain Q₀)) :
    SatisfiesDelayEq B E z ↔ IsStarkZeemanPeriodicOrbit Q₀ B E (twistedLoopBlowUp z) :=
  (satisfiesUnregularizedDelayEq_twistedLoopBlowUp_iff hQ₀ B hE z).symm.trans
    (satisfiesUnregularizedDelayEq_iff_isStarkZeemanPeriodicOrbit hQ₀ B hE (twistedLoopBlowUp z))

/-! ### 4. Non-Vacuity Benchmark on the Circular Kepler Periodic Orbit -/

/-- Non-vacuity benchmark: the circular Kepler periodic orbit `keplerPeriodicOrbit` satisfies the
unregularized delay equation, and its `1`-antiperiodic square-root lift `keplerTwistedSqrtLoop`
satisfies the regularized delay equation. -/
theorem satisfiesDelayEq_keplerTwistedSqrtLoop :
    SatisfiesUnregularizedDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0) keplerPeriodicOrbit.periodicLift ∧
      SatisfiesDelayEq (fun _ ↦ 0) (fun _ _ ↦ 0) keplerTwistedSqrtLoop := by
  obtain ⟨hE, hode, _⟩ := isCriticalPoint_and_periodicOrbit_kepler
  have hunreg := satisfiesUnregularizedDelayEq_of_isStarkZeemanPeriodicOrbit isOpen_univ hE hode
  have hode_blow :
      IsStarkZeemanPeriodicOrbit (univ : Set ℂ) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (twistedLoopBlowUp keplerTwistedSqrtLoop) := by
    rwa [twistedLoopBlowUp_keplerTwistedSqrtLoop]
  have hreg := (satisfiesDelayEq_iff_isStarkZeemanPeriodicOrbit_twistedLoopBlowUp
    isOpen_univ (fun _ ↦ 0) hE keplerTwistedSqrtLoop).mpr hode_blow
  exact ⟨hunreg, hreg⟩

end Papers.arxiv_2503_09209
