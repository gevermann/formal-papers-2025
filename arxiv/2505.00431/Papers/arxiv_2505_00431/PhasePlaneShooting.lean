module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Quadrature
public import Papers.arxiv_2505_00431.Basic
public import Papers.arxiv_2505_00431.PhasePlane
public import Papers.arxiv_2505_00431.Solutions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Shooting Orbits and Solution Construction for the Moore–Nehari Problem

Canonical phase-plane shooting trajectories `nonlinearOrbit`,
`nonlinearOrbitByPeak`, and `nonlinearOrbitByPeakDeriv` solving
`-u'' = λ u + u |u|^{p - 1}` via `ODE.asymmPeriodicSol`, together with the generic symmetric
shooting gluing lemma `isSymmPosMooreNehariSol_of_symm_glue`, exact `λ = 0`
symmetric existence (`exists_isSymmPosMooreNehariSol_of_zero_lam`), and interior
velocity-time evaluation (`nonlinearOrbitByPeak_eval_at_velTime`). Symmetric
shooting for `λ ∈ (0, π²)` and `λ < 0` lives in
`Papers.arxiv_2505_00431.PhasePlaneShootingSymm`.

## Main declarations

* **Nonlinear potential & quadrature bridge**: `nonlinearPotential`,
  `nonlinearForce`,
  `quadratureTime_nonlinearPotential_eq_nonlinearHalfTime`,
  `nonlinearOrbitByPeak`, `nonlinearOrbitByPeakDeriv`,
  `nonlinearOrbit`.
* **Symmetric shooting core & `λ = 0` existence**:
  `nonlinearOrbitByPeak_properties`,
  `isSymmPosMooreNehariSol_of_symm_glue`,
  `exists_isSymmPosMooreNehariSol_of_zero_lam`,
  `nonlinearOrbitByPeak_eval_at_velTime`.

## Source correspondence

- `LGMHZ_25.tex`:
  - Section 2.1 (`\label{sec2.1}`, eqs. `(2.1)`–`(2.4)`): symmetric shooting existence at
    `λ = 0` via `nonlinearHalfTime p 0 u₀ = (1 - h) / 2` and `nonlinearOrbitByPeak`.
  - Section 2.2 (`\label{sec2.2}`, eqs. `(2.10)`–`(ii.16)`): `nonlinearOrbitByPeak` interior
    matching along `nonlinearVelTime`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Potential, Quadrature Bridge, and Nonlinear Shooting Orbits -/

/-- Twice the autonomous potential `2 * (lam * u^2 / 2 + |u|^(p+1) / (p+1))` written in
the `ODE.asymmPeriodicSol` sign convention `w'' = Q(w)` where `U' = -2 Q`. For `u ≥ 0`,
`U(u) = lam * u^2 + 2 * u^(p + 1) / (p + 1)`. -/
def nonlinearPotential (p lam u : ℝ) : ℝ :=
  lam * u ^ 2 + 2 / (p + 1) * |u| ^ (p + 1)

theorem nonlinearPotential_def (p lam u : ℝ) :
    nonlinearPotential p lam u = lam * u ^ 2 + 2 / (p + 1) * |u| ^ (p + 1) := rfl

@[simp, grind =]
theorem nonlinearPotential_apply (p lam u : ℝ) :
    nonlinearPotential p lam u = lam * u ^ 2 + 2 / (p + 1) * |u| ^ (p + 1) := rfl

/-- Autonomous force `Q(u) = -(lam * u + superlinearPow p u)` for `u'' = Q(u)`. -/
def nonlinearForce (p lam u : ℝ) : ℝ :=
  -(lam * u + superlinearPow p u)

theorem nonlinearForce_def (p lam u : ℝ) :
    nonlinearForce p lam u = -(lam * u + superlinearPow p u) := rfl

@[simp, grind =]
theorem nonlinearForce_apply (p lam u : ℝ) :
    nonlinearForce p lam u = -(lam * u + superlinearPow p u) := rfl

theorem hasDerivAt_nonlinearPotential {p : ℝ} (hp : 1 < p) (lam u : ℝ) :
    HasDerivAt (nonlinearPotential p lam) (-2 * nonlinearForce p lam u) u := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2) (lam * (2 * u)) u :=
    ((hasDerivAt_pow 2 u).const_mul lam).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ |x| ^ (p + 1)) ((p + 1) * superlinearPow p u) u := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have h_abs : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p + 1))
          ((p + 1) * (-u) ^ ((p + 1) - 1) * (-1)) u :=
        ((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hu).ne')).comp u
          ((hasDerivAt_id u).neg)).congr_deriv (by ring)
      have hev : (fun x : ℝ ↦ |x| ^ (p + 1)) =ᶠ[𝓝 u] fun x ↦ (-x) ^ (p + 1) :=
        Eventually.mono (Iio_mem_nhds hu) fun x hx ↦ by dsimp; rw [abs_of_neg hx]
      refine (h_abs.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [show (p + 1) - 1 = p by ring, superlinearPow_def, abs_of_neg hu]
      have hpow : (-u) ^ p = (-u) ^ (p - 1) * (-u) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add (neg_pos.mpr hu), Real.rpow_one]
      rw [hpow]; ring
    · have h0 : HasDerivAt (fun x : ℝ ↦ |x| ^ (p + 1)) 0 0 := by
        refine hasDerivAt_iff_tendsto_slope.mpr ?_
        have h_eq : slope (fun x : ℝ ↦ |x| ^ (p + 1)) 0 =ᶠ[𝓝[≠] 0]
            fun x ↦ |x| ^ p * (if 0 ≤ x then 1 else -1) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [slope_def_field, abs_zero, Real.zero_rpow hp1, sub_zero, sub_zero]
          have hpow : |x| ^ (p + 1) = |x| ^ p * |x| := by
            rw [Real.rpow_add (abs_pos.mpr hx), Real.rpow_one]
          rw [hpow]
          by_cases hx0 : 0 ≤ x
          · rw [abs_of_nonneg hx0]
            simp only [hx0, ↓reduceIte, mul_one]
            rw [mul_div_cancel_right₀ _ hx]
          · have hxn : x < 0 := lt_of_not_ge hx0
            rw [abs_of_neg hxn]
            simp only [hx0, ↓reduceIte]
            rw [show (-x) ^ p * -x / x = (-x) ^ p * -(x / x) by ring, div_self hx]
        rw [tendsto_congr' h_eq]
        have hnorm : Tendsto (fun x : ℝ ↦ ‖|x| ^ p * (if 0 ≤ x then 1 else -1)‖)
            (𝓝[≠] 0) (𝓝 0) := by
          have hcont : Continuous (fun x : ℝ ↦ |x| ^ p) :=
            Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by linarith)
          have ht : Tendsto (fun x : ℝ ↦ |x| ^ p) (𝓝[≠] 0) (𝓝 0) := by
            simpa [Real.zero_rpow (by linarith : p ≠ 0)] using
              (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
          refine ht.congr fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
          split_ifs <;> simp
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      simpa using h0
    · have h_abs : HasDerivAt (fun x : ℝ ↦ x ^ (p + 1)) ((p + 1) * u ^ ((p + 1) - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      have hev : (fun x : ℝ ↦ |x| ^ (p + 1)) =ᶠ[𝓝 u] fun x ↦ x ^ (p + 1) :=
        Eventually.mono (Ioi_mem_nhds hu) fun x hx ↦ by dsimp; rw [abs_of_pos hx]
      refine (h_abs.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [show (p + 1) - 1 = p by ring, superlinearPow_of_nonneg hp hu.le]
  have h3 := h1.add (h2.const_mul (2 / (p + 1)))
  refine h3.congr_deriv ?_
  rw [nonlinearForce_apply]
  field_simp [hp1]

theorem continuous_nonlinearForce {p : ℝ} (hp : 1 ≤ p) (lam : ℝ) :
    Continuous (nonlinearForce p lam) :=
  ((continuous_const.mul continuous_id).add (continuous_superlinearPow hp)).neg

/-- Relation between `ODE.quadratureTime (nonlinearPotential p lam) E 0 u₀` and
`nonlinearHalfTime p lam u₀` for `u₀ > 0` and `E = nonlinearPotential p lam u₀`. -/
theorem quadratureTime_nonlinearPotential_eq_nonlinearHalfTime {p lam u₀ : ℝ} (hp : 1 < p)
    (hu₀ : 0 < u₀) :
    ODE.quadratureTime (nonlinearPotential p lam) (nonlinearPotential p lam u₀) 0 u₀ =
      nonlinearHalfTime p lam u₀ := by
  rw [ODE.quadratureTime_def, nonlinearHalfTime_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x ↦ (Real.sqrt (nonlinearPotential p lam u₀ - nonlinearPotential p lam x))⁻¹)
    (a := (0 : ℝ)) (b := 1) (c := u₀) hu₀.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hm := congrArg (u₀ * ·) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hu₀.ne', one_mul] at hm
  rw [← hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hp1 : p + 1 ≠ 0 := by linarith
  have hu₀_pow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu₀, Real.rpow_two]
  have hdiff : nonlinearPotential p lam u₀ - nonlinearPotential p lam (u₀ * s) =
      u₀ ^ 2 * nonlinearKernel p lam u₀ s := by
    rw [nonlinearPotential_apply, nonlinearPotential_apply, nonlinearKernel_apply,
      abs_of_pos hu₀, abs_of_nonneg (mul_nonneg hu₀.le hs.1),
      Real.mul_rpow hu₀.le hs.1, hu₀_pow]
    ring
  rw [hdiff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu₀.le, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hu₀.ne', one_mul]

/-- Canonical symmetric nonlinear shooting orbit `u` of `-u'' = λ u + u |u|^{p - 1}` with turning
points `-u₀ < 0 < u₀` (`u(0) = -u₀`, `u(T) = u₀` where `T = 2 * nonlinearHalfTime p lam u₀`),
shifted to start at `u(0) = 0`, `u'(0) > 0` by evaluating at `x + nonlinearHalfTime p lam u₀`. -/
def nonlinearOrbitByPeak (p lam u₀ x : ℝ) : ℝ :=
  ODE.asymmPeriodicSol (nonlinearPotential p lam) (nonlinearPotential p lam u₀)
    (-u₀) u₀ (x + nonlinearHalfTime p lam u₀)

/-- Derivative (velocity) of `nonlinearOrbitByPeak`. -/
def nonlinearOrbitByPeakDeriv (p lam u₀ x : ℝ) : ℝ :=
  ODE.asymmPeriodicSolDeriv (nonlinearPotential p lam) (nonlinearPotential p lam u₀)
    (-u₀) u₀ (x + nonlinearHalfTime p lam u₀)

/-- Initial-velocity-parametrized nonlinear shooting orbit of `-u'' = λ u + u |u|^{p - 1}`
solving `u(0) = 0`, `u'(0) = v₀` for `v₀ > 0`, defined via the unique positive peak `u₀ > 0`
with `nonlinearEnergy p lam u₀ 0 = v₀^2 / 2`. -/
def nonlinearOrbit (p lam v₀ x : ℝ) : ℝ :=
  let u₀ := sSup {u : ℝ | 0 ≤ u ∧ nonlinearEnergy p lam u 0 ≤ v₀ ^ 2 / 2}
  nonlinearOrbitByPeak p lam u₀ x

theorem nonlinearOrbitByPeak_def (p lam u₀ x : ℝ) :
    nonlinearOrbitByPeak p lam u₀ x =
      ODE.asymmPeriodicSol (nonlinearPotential p lam) (nonlinearPotential p lam u₀)
        (-u₀) u₀ (x + nonlinearHalfTime p lam u₀) := rfl

private lemma nonlinearPotential_lt_at_turning {p lam u₀ x : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) (hx : x ∈ Ioo (-u₀) u₀) :
    nonlinearPotential p lam x < nonlinearPotential p lam u₀ := by
  have hp1 : 0 < p + 1 := by linarith
  have habs : |x| < u₀ := abs_lt.mpr hx
  let g : ℝ → ℝ := fun r ↦ lam * r ^ 2 + 2 / (p + 1) * r ^ (p + 1)
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hp1.ne']
  have hgu₀_pos : 0 < g u₀ := by
    have hu₀_pow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
      conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hu₀, Real.rpow_two]
    have hcoef := nonlinearKernel_peak_coeff_pos hp hu₀ hdom
    dsimp [g]
    rw [hu₀_pow]
    nlinarith [sq_pos_of_pos hu₀]
  have hsub_lt : g |x| < g u₀ := by
    rcases hdom with hlam | hho
    · have h1 : |x| ^ 2 < u₀ ^ 2 := by nlinarith [abs_nonneg x]
      have hpow : |x| ^ (p + 1) < u₀ ^ (p + 1) := Real.rpow_lt_rpow (abs_nonneg x) habs hp1
      dsimp [g]
      nlinarith [mul_nonneg hlam (by linarith : 0 ≤ u₀ ^ 2 - |x| ^ 2),
        mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) hp1)
          (by linarith : 0 < u₀ ^ (p + 1) - |x| ^ (p + 1))]
    · rcases le_or_gt 0 lam with hlam | hlam
      · have h1 : |x| ^ 2 < u₀ ^ 2 := by nlinarith [abs_nonneg x]
        have hpow : |x| ^ (p + 1) < u₀ ^ (p + 1) := Real.rpow_lt_rpow (abs_nonneg x) habs hp1
        dsimp [g]
        nlinarith [mul_nonneg hlam (by linarith : 0 ≤ u₀ ^ 2 - |x| ^ 2),
          mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) hp1)
            (by linarith : 0 < u₀ ^ (p + 1) - |x| ^ (p + 1))]
      · rcases le_or_gt |x| (nonlinearCenter p lam) with hle_om | hgt_om
        · have hgle : g |x| ≤ 0 := by
            by_cases hx0 : |x| = 0
            · rw [hx0, hg0]
            · have hx_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx0)
              have hx_pow : |x| ^ (p + 1) = |x| ^ 2 * |x| ^ (p - 1) := by
                conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
                rw [Real.rpow_add hx_pos, Real.rpow_two]
              have hle_p : |x| ^ (p - 1) ≤ nonlinearCenter p lam ^ (p - 1) :=
                Real.rpow_le_rpow hx_pos.le hle_om (sub_pos.mpr hp).le
              rw [nonlinearCenter_rpow_sub_one hp hlam] at hle_p
              have hle_coef : lam + 2 / (p + 1) * |x| ^ (p - 1) ≤ 0 := by
                have h2p : (2 : ℝ) / (p + 1) ≤ 1 := by
                  rw [div_le_one hp1]; linarith
                have h2p_mul : 2 / (p + 1) * |x| ^ (p - 1) ≤ 1 * (-lam) :=
                  mul_le_mul h2p hle_p (Real.rpow_nonneg hx_pos.le _) zero_le_one
                linarith
              dsimp [g]
              rw [hx_pow]
              nlinarith [sq_nonneg |x|]
          exact hgle.trans_lt hgu₀_pos
        · have h_cont : ContinuousOn g (Icc |x| u₀) :=
            (continuousOn_const.mul (continuousOn_id.pow 2)).add
              (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le))
          have h_deriv : ∀ r ∈ Ioo |x| u₀,
              HasDerivAt g (2 * r * (lam + r ^ (p - 1))) r := fun r hr ↦ by
            have hr0 : 0 < r := (abs_nonneg x).trans_lt hr.1
            have hd1 : HasDerivAt (fun t : ℝ ↦ lam * t ^ 2) (2 * r * lam) r :=
              ((hasDerivAt_pow 2 r).const_mul lam).congr_deriv (by ring)
            have hd2 : HasDerivAt (fun t : ℝ ↦ 2 / (p + 1) * t ^ (p + 1))
                (2 * r * r ^ (p - 1)) r := by
              have hpow := Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hr0.ne')
              rw [show (p + 1) - 1 = p by ring] at hpow
              have hpow_eq : r ^ p = r * r ^ (p - 1) := by
                conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
                rw [Real.rpow_add hr0, Real.rpow_one]
              refine (hpow.const_mul (2 / (p + 1))).congr_deriv ?_
              rw [hpow_eq]; field_simp [hp1.ne']
            exact (hd1.add hd2).congr_deriv (by ring)
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
            (fun r ↦ 2 * r * (lam + r ^ (p - 1))) habs h_cont h_deriv
          have hξ_pos : 0 < ξ := (abs_nonneg x).trans_lt hξ.1
          have hξ_pow : nonlinearCenter p lam ^ (p - 1) < ξ ^ (p - 1) :=
            Real.rpow_lt_rpow (nonlinearCenter_pos hlam).le (hgt_om.trans hξ.1) (sub_pos.mpr hp)
          rw [nonlinearCenter_rpow_sub_one hp hlam] at hξ_pow
          have hd_pos : 0 < 2 * ξ * (lam + ξ ^ (p - 1)) := by nlinarith
          have hsub : 0 < g u₀ - g |x| := by
            have h1 := (div_eq_iff (sub_pos.mpr habs).ne').mp hslope.symm
            nlinarith [sub_pos.mpr habs]
          linarith
  have h_eq' : nonlinearPotential p lam u₀ - nonlinearPotential p lam x = g u₀ - g |x| := by
    dsimp [g, nonlinearPotential]
    rw [abs_of_pos hu₀, sq_abs]
  linarith

private lemma nonlinearForce_turning_signs {p lam u₀ : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) :
    0 < nonlinearForce p lam (-u₀) ∧ nonlinearForce p lam u₀ < 0 := by
  have hQ_pos : 0 < lam * u₀ + u₀ ^ p := by
    have hu₀_pow : u₀ ^ p = u₀ * u₀ ^ (p - 1) := by
      conv_lhs => rw [show p = (1 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hu₀, Real.rpow_one]
    have hcoef := nonlinearKernel_peak_coeff_pos hp hu₀ hdom
    have h2p : (2 : ℝ) / (p + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hu_pow_pos : 0 < u₀ ^ (p - 1) := Real.rpow_pos_of_pos hu₀ _
    rw [hu₀_pow]
    nlinarith [mul_lt_mul_of_pos_right h2p hu_pow_pos]
  have hR : nonlinearForce p lam u₀ < 0 := by
    rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hu₀.le]
    linarith
  have hL : 0 < nonlinearForce p lam (-u₀) := by
    rw [nonlinearForce_apply, superlinearPow_neg, mul_neg,
      superlinearPow_of_nonneg hp hu₀.le]
    linarith
  exact ⟨hL, hR⟩

/-- `nonlinearOrbitByPeak p lam u₀` is a global `C²` classical solution of
`-u'' = λ u + |u|^{p-1} u`, is `4 * T`-periodic with `T = nonlinearHalfTime p lam u₀`,
satisfies `u(0) = 0`, `u(T) = u₀`, `u(2T) = 0`, and stays positive on `(0, 2T)`. -/
theorem nonlinearOrbitByPeak_properties {p lam u₀ : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) :
    let T := nonlinearHalfTime p lam u₀
    (∀ x, HasDerivAt (nonlinearOrbitByPeak p lam u₀) (nonlinearOrbitByPeakDeriv p lam u₀ x) x ∧
      HasDerivAt (nonlinearOrbitByPeakDeriv p lam u₀)
        (nonlinearForce p lam (nonlinearOrbitByPeak p lam u₀ x)) x) ∧
    (∀ x, nonlinearOrbitByPeak p lam u₀ x ∈ Icc (-u₀) u₀) ∧
    nonlinearOrbitByPeak p lam u₀ 0 = 0 ∧
    nonlinearOrbitByPeak p lam u₀ T = u₀ ∧
    nonlinearOrbitByPeak p lam u₀ (2 * T) = 0 ∧
    nonlinearOrbitByPeakDeriv p lam u₀ T = 0 ∧
    (∀ x ∈ Ioo 0 (2 * T), 0 < nonlinearOrbitByPeak p lam u₀ x) ∧
    (∀ x, nonlinearOrbitByPeak p lam u₀ (2 * T - x) = nonlinearOrbitByPeak p lam u₀ x) := by
  dsimp only
  set Q := nonlinearForce p lam
  set U := nonlinearPotential p lam
  set E := U u₀
  have hU : ∀ x, HasDerivAt U (-2 * Q x) x := hasDerivAt_nonlinearPotential hp lam
  have hQ : Continuous Q := continuous_nonlinearForce hp.le lam
  have hlt : ∀ x ∈ Ioo (-u₀) u₀, U x < E :=
    fun x hx ↦ nonlinearPotential_lt_at_turning hp hu₀ hdom hx
  have hy : U (-u₀) = E := by simp [E, U, nonlinearPotential_apply, abs_neg]
  have hz : U u₀ = E := rfl
  obtain ⟨hQy, hQz⟩ := nonlinearForce_turning_signs hp hu₀ hdom
  have hyz : -u₀ < u₀ := by linarith
  have hUcont : Continuous U :=
    (continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by linarith)))
  have hint := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hlt hy hz hQy hQz
  have hQT_left : ODE.quadratureTime U E (-u₀) 0 = nonlinearHalfTime p lam u₀ := by
    rw [← quadratureTime_nonlinearPotential_eq_nonlinearHalfTime hp hu₀]
    rw [ODE.quadratureTime_def, ODE.quadratureTime_def]
    have hc := intervalIntegral.integral_comp_neg
      (fun x ↦ (Real.sqrt (E - U x))⁻¹) (a := (0 : ℝ)) (b := u₀)
    simp only [neg_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [U, E, nonlinearPotential_apply, abs_neg]
  have hQT_total : ODE.quadratureTime U E (-u₀) u₀ = 2 * nonlinearHalfTime p lam u₀ := by
    have hsub1 : uIcc (-u₀) 0 ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le (by linarith : -u₀ ≤ 0)]
      exact Icc_subset_Icc_right hu₀.le
    have hsub2 : uIcc 0 u₀ ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le hu₀.le]
      exact Icc_subset_Icc_left (by linarith : -u₀ ≤ 0)
    have hsplit := ODE.quadratureTime_add (U := U) (E := E) (a := -u₀) (b := 0) (c := u₀)
      (hint.mono_set hsub1) (hint.mono_set hsub2)
    rw [hQT_left, quadratureTime_nonlinearPotential_eq_nonlinearHalfTime hp hu₀] at hsplit
    exact hsplit.symm.trans (by ring)
  have hT_pos : 0 < nonlinearHalfTime p lam u₀ := by
    have hq := ODE.quadratureTime_pos hyz hUcont hint hlt
    linarith
  have h_ode := ODE.asymmPeriodicSol_hasDerivAt hyz hU hlt hy hz hQy hQz hQ
  have h_mem := ODE.asymmPeriodicSol_mem_Icc hyz hUcont hint hlt
  have h_per := ODE.asymmPeriodicSol_periodic (U := U) (E := E) (y := -u₀) (z := u₀)
    (by linarith [hT_pos])
  have h_neg := ODE.asymmPeriodicSol_neg (U := U) (E := E) (y := -u₀) (z := u₀)
    (by linarith [hT_pos])
  have h_inv_mid : ODE.asymmPeriodicSol U E (-u₀) u₀ (nonlinearHalfTime p lam u₀) = 0 := by
    rw [ODE.asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith [hT_pos])
      ⟨hT_pos.le, by linarith [hT_pos]⟩, ← hQT_left]
    exact ODE.quadratureInv_quadratureTime hyz.le hUcont hint hlt ⟨by linarith, hu₀.le⟩
  refine ⟨fun x ↦ ?_, fun x ↦ h_mem _, ?_, ?_, ?_, ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hd := h_ode (x + nonlinearHalfTime p lam u₀)
    exact ⟨(hd.1.comp x ((hasDerivAt_id x).add_const _)).congr_deriv (by
        rw [nonlinearOrbitByPeakDeriv]; ring),
      (hd.2.comp x ((hasDerivAt_id x).add_const _)).congr_deriv (by
        rw [nonlinearOrbitByPeak_def]; ring)⟩
  · rw [nonlinearOrbitByPeak_def, zero_add]
    exact h_inv_mid
  · rw [nonlinearOrbitByPeak_def,
      show nonlinearHalfTime p lam u₀ + nonlinearHalfTime p lam u₀ =
        ODE.quadratureTime U E (-u₀) u₀ by linarith [hQT_total]]
    exact ODE.asymmPeriodicSol_half hyz hUcont hint hlt
  · rw [nonlinearOrbitByPeak_def,
      show 2 * nonlinearHalfTime p lam u₀ + nonlinearHalfTime p lam u₀ =
        2 * ODE.quadratureTime U E (-u₀) u₀ - nonlinearHalfTime p lam u₀ by linarith [hQT_total],
      show 2 * ODE.quadratureTime U E (-u₀) u₀ - nonlinearHalfTime p lam u₀ =
        -(nonlinearHalfTime p lam u₀) + 2 * ODE.quadratureTime U E (-u₀) u₀ by ring,
      h_per, h_neg, h_inv_mid]
  · rw [nonlinearOrbitByPeakDeriv,
      show nonlinearHalfTime p lam u₀ + nonlinearHalfTime p lam u₀ =
        ODE.quadratureTime U E (-u₀) u₀ by linarith [hQT_total]]
    exact ODE.asymmPeriodicSolDeriv_half hyz hUcont hint hlt hy hz
  · have h_sm := ODE.strictMonoOn_quadratureInv hyz.le hUcont hint hlt
    have hx_mem : x + nonlinearHalfTime p lam u₀ ∈
        Ioo (nonlinearHalfTime p lam u₀) (3 * nonlinearHalfTime p lam u₀) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases le_or_gt (x + nonlinearHalfTime p lam u₀) (2 * nonlinearHalfTime p lam u₀) with hle | hgt
    · have ht1 : nonlinearHalfTime p lam u₀ ∈ Icc 0 (ODE.quadratureTime U E (-u₀) u₀) :=
        ⟨hT_pos.le, by linarith [hQT_total]⟩
      have ht2 : x + nonlinearHalfTime p lam u₀ ∈ Icc 0 (ODE.quadratureTime U E (-u₀) u₀) :=
        ⟨by linarith [hx.1, hT_pos], by linarith [hQT_total]⟩
      rw [nonlinearOrbitByPeak_def,
        ODE.asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith [hT_pos]) ht2, ← h_inv_mid,
        ODE.asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith [hT_pos]) ht1]
      exact h_sm ht1 ht2 hx_mem.1
    · have ht1 : nonlinearHalfTime p lam u₀ ∈ Icc 0 (ODE.quadratureTime U E (-u₀) u₀) :=
        ⟨hT_pos.le, by linarith [hQT_total]⟩
      have ht2_r : x + nonlinearHalfTime p lam u₀ ∈
          Icc (ODE.quadratureTime U E (-u₀) u₀) (2 * ODE.quadratureTime U E (-u₀) u₀) :=
        ⟨by linarith [hQT_total], by linarith [hQT_total, hx.2]⟩
      have ht_ref : 2 * ODE.quadratureTime U E (-u₀) u₀ - (x + nonlinearHalfTime p lam u₀) ∈
          Icc 0 (ODE.quadratureTime U E (-u₀) u₀) :=
        ⟨by linarith [hQT_total, hx.2], by linarith [hQT_total]⟩
      rw [nonlinearOrbitByPeak_def,
        ODE.asymmPeriodicSol_eq_inv_of_mem_Icc_right (by linarith [hT_pos]) ht2_r, ← h_inv_mid,
        ODE.asymmPeriodicSol_eq_inv_of_mem_Icc (by linarith [hT_pos]) ht1]
      exact h_sm ht1 ht_ref (by linarith [hQT_total, hx.2])
  · rw [nonlinearOrbitByPeak_def, nonlinearOrbitByPeak_def]
    have heq : 2 * nonlinearHalfTime p lam u₀ - x + nonlinearHalfTime p lam u₀ =
        -(x + nonlinearHalfTime p lam u₀) + 2 * ODE.quadratureTime U E (-u₀) u₀ := by
      linarith [hQT_total]
    rw [heq, h_per, h_neg]

/-! ### 2. Symmetric Shooting Constructions (`λ = 0`, `λ ∈ (0, π²)`, `λ < 0`) -/

theorem isSymmPosMooreNehariSol_of_symm_glue {p lam h u₀ T : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) (hu₀ : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀)
    (hT : T = nonlinearHalfTime p lam u₀)
    (h_reach : (1 - h) / 2 < 2 * T)
    (uM : ℝ → ℝ) (hM_c1 : ContDiff ℝ 1 uM)
    (hM_ode : ∀ x ∈ Ioo ((1 - h) / 2) ((1 + h) / 2),
      HasDerivAt (deriv uM) (-(lam * uM x)) x)
    (hM_pos : ∀ x ∈ Icc ((1 - h) / 2) ((1 + h) / 2), 0 < uM x)
    (hM_sym : ∀ x ∈ Icc ((1 - h) / 2) ((1 + h) / 2), uM (1 - x) = uM x)
    (ha : nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2) = uM ((1 - h) / 2))
    (hb : uM ((1 + h) / 2) = nonlinearOrbitByPeak p lam u₀ ((1 - h) / 2))
    (hda : nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2) = deriv uM ((1 - h) / 2))
    (hdb : deriv uM ((1 + h) / 2) = -nonlinearOrbitByPeakDeriv p lam u₀ ((1 - h) / 2)) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p lam h u := by
  subst hT
  obtain ⟨hode, _, huL0, _, _, _, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀ hdom
  let uL : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam u₀ x
  let uR : ℝ → ℝ := fun x ↦ nonlinearOrbitByPeak p lam u₀ (1 - x)
  have hL_c1 : ContDiff ℝ 1 uL :=
    contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hode x).1.differentiableAt,
      by
        have heq : deriv uL = nonlinearOrbitByPeakDeriv p lam u₀ :=
          funext fun x ↦ (hode x).1.deriv
        rw [heq]
        exact continuous_iff_continuousAt.mpr fun x ↦ (hode x).2.continuousAt⟩
  have hR_c1 : ContDiff ℝ 1 uR := hL_c1.comp (contDiff_const.sub contDiff_id)
  have hb' : uM ((1 + h) / 2) = uR ((1 + h) / 2) := by
    dsimp [uR]; rwa [show 1 - (1 + h) / 2 = (1 - h) / 2 by ring]
  have hda' : deriv uL ((1 - h) / 2) = deriv uM ((1 - h) / 2) := by
    dsimp [uL]; rw [(hode ((1 - h) / 2)).1.deriv]; exact hda
  have hdb' : deriv uM ((1 + h) / 2) = deriv uR ((1 + h) / 2) := by
    have hcomp : HasDerivAt uR (-nonlinearOrbitByPeakDeriv p lam u₀ (1 - (1 + h) / 2))
        ((1 + h) / 2) :=
      ((hode (1 - (1 + h) / 2)).1.comp ((1 + h) / 2)
        ((hasDerivAt_id ((1 + h) / 2)).const_sub 1)).congr_deriv (by ring)
    rw [hcomp.deriv, show 1 - (1 + h) / 2 = (1 - h) / 2 by ring]; exact hdb
  have hsol : IsMooreNehariSol p lam h
      (ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR) := by
    refine isMooreNehariSol_glueThreePiece hp ⟨hh.1, hh.2.le⟩ hL_c1 hM_c1 hR_c1 huL0
      (by simp [uR, huL0]) ha hb' hda' hdb' ?_ hM_ode ?_
    · intro x hx
      have hev : deriv uL = nonlinearOrbitByPeakDeriv p lam u₀ :=
        funext fun t ↦ (hode t).1.deriv
      rw [hev]
      have hpos_x : 0 ≤ uL x := (hpos_oo x ⟨hx.1, hx.2.trans h_reach⟩).le
      have hd := (hode x).2
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hpos_x] at hd
      simpa [uL, superlinearPow_of_nonneg hp hpos_x] using hd
    · intro x hx
      have hev : deriv uR = fun t ↦ -nonlinearOrbitByPeakDeriv p lam u₀ (1 - t) := funext fun t ↦
        (((hode (1 - t)).1.comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv (by ring)).deriv
      rw [hev]
      have hd2 : HasDerivAt (fun t ↦ -nonlinearOrbitByPeakDeriv p lam u₀ (1 - t))
          (nonlinearForce p lam (uL (1 - x))) x :=
        (((hode (1 - x)).2.comp x ((hasDerivAt_id x).const_sub 1)).neg).congr_deriv (by ring)
      have hpos_x : 0 ≤ uL (1 - x) :=
        (hpos_oo (1 - x) ⟨by linarith [hx.2], by linarith [hx.1, h_reach]⟩).le
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hpos_x] at hd2
      simpa [uR, uL, superlinearPow_of_nonneg hp hpos_x] using hd2
  let u := ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR
  have hab : (1 - h) / 2 ≤ (1 + h) / 2 := by linarith [hh.1]
  have hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := fun x hx ↦ by
    rcases le_or_gt x ((1 - h) / 2) with hxL | hxL
    · rw [show u x = uL x from ODE.glueThreePiece_of_le_left hab ha hxL]
      rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · simp [uL, huL0]
      · exact (hpos_oo x ⟨hx0, hxL.trans_lt h_reach⟩).le
    · rcases le_or_gt x ((1 + h) / 2) with hxM | hxR
      · change ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR x ≥ 0
        rw [ODE.glueThreePiece_of_mem_Icc ⟨hxL.le, hxM⟩]
        exact (hM_pos x ⟨hxL.le, hxM⟩).le
      · change ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR x ≥ 0
        rw [ODE.glueThreePiece_of_gt_right hab hxR]
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp [uR, huL0]
        · exact (hpos_oo (1 - x) ⟨by linarith, by linarith [h_reach]⟩).le
  have hu_pos : ∃ x ∈ Icc (0 : ℝ) 1, 0 < u x := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hmem : (1 / 2 : ℝ) ∈ Icc ((1 - h) / 2) ((1 + h) / 2) :=
      ⟨by linarith [hh.1], by linarith [hh.1]⟩
    change 0 < ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR (1 / 2)
    rw [ODE.glueThreePiece_of_mem_Icc hmem]
    exact hM_pos (1 / 2) hmem
  refine ⟨u, ⟨hsol, hu_nn, hu_pos⟩, fun x _ ↦ ?_⟩
  change ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR (1 - x) =
    ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR x
  rcases lt_trichotomy x ((1 - h) / 2) with hxL | rfl | hxM
  · rw [ODE.glueThreePiece_of_gt_right hab (by linarith : (1 + h) / 2 < 1 - x),
      ODE.glueThreePiece_of_lt_left hxL]
    simp [uR, uL]
  · rw [ODE.glueThreePiece_of_mem_Icc ⟨by linarith [hh.1], by linarith [hh.1]⟩,
      ODE.glueThreePiece_of_le_left hab ha le_rfl,
      show (1 : ℝ) - (1 - h) / 2 = (1 + h) / 2 by ring]
    exact hb
  · rcases lt_trichotomy x ((1 + h) / 2) with hxM' | rfl | hxR
    · rw [ODE.glueThreePiece_of_mem_Icc ⟨by linarith, by linarith⟩,
        ODE.glueThreePiece_of_mem_Icc ⟨hxM.le, hxM'.le⟩]
      exact hM_sym x ⟨hxM.le, hxM'.le⟩
    · rw [ODE.glueThreePiece_of_le_left hab ha (by linarith [hh.1]),
        ODE.glueThreePiece_of_mem_Icc ⟨by linarith [hh.1], le_rfl⟩,
        show 1 - (1 + h) / 2 = (1 - h) / 2 by ring, ha]
      have h_sym_pt := hM_sym ((1 + h) / 2) ⟨by linarith [hh.1], le_rfl⟩
      rw [show 1 - (1 + h) / 2 = (1 - h) / 2 by ring] at h_sym_pt
      exact h_sym_pt
    · rw [ODE.glueThreePiece_of_lt_left (by linarith : 1 - x < (1 - h) / 2),
        ODE.glueThreePiece_of_gt_right hab hxR]

/-- Exact symmetric nonlinear shooting solution when `lam = 0` and `h ∈ [0, 1)` (`LGMHZ_25`
Theorems 1.1–1.2 at `λ = 0`): solved via `nonlinearHalfTime p 0 u₀ = (1 - h) / 2` and gluing
`nonlinearOrbitByPeak p 0 u₀` across `[(1 - h)/2, (1 + h)/2]` where `u` is constant `u₀`. -/
theorem exists_isSymmPosMooreNehariSol_of_zero_lam {p h : ℝ} (hp : 1 < p)
    (hh : h ∈ Ico (0 : ℝ) 1) :
    ∃ u : ℝ → ℝ, IsSymmPosMooreNehariSol p 0 h u := by
  have hT_target : 0 < (1 - h) / 2 := by linarith [hh.2]
  have himg : (1 - h) / 2 ∈ nonlinearHalfTime p 0 '' Ioi 0 := by
    have hcont : ContinuousOn (nonlinearHalfTime p 0) (Ioi 0) :=
      (continuousOn_nonlinearHalfTime hp).mono fun _ hu ↦ ⟨hu, Or.inl le_rfl⟩
    have h1 : ∃ u₁ ∈ Ioi (0 : ℝ), (1 - h) / 2 ≤ nonlinearHalfTime p 0 u₁ := by
      obtain ⟨u₁, hu₁_gt, hu₁_lt⟩ :=
        (((tendsto_nonlinearHalfTime_zero_nhdsGT_zero hp).eventually
          (eventually_ge_atTop ((1 - h) / 2))).and self_mem_nhdsWithin).exists
      exact ⟨u₁, hu₁_lt, hu₁_gt⟩
    have h2 : ∃ u₂ ∈ Ioi (0 : ℝ), nonlinearHalfTime p 0 u₂ ≤ (1 - h) / 2 := by
      obtain ⟨u₂, hu₂_le, hu₂_gt⟩ :=
        (((tendsto_nonlinearHalfTime_atTop (lam := 0) hp).eventually
          (gt_mem_nhds hT_target)).and (eventually_gt_atTop 0)).exists
      exact ⟨u₂, hu₂_gt, hu₂_le.le⟩
    obtain ⟨u₁, hu₁, hge⟩ := h1
    obtain ⟨u₂, hu₂, hle⟩ := h2
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨u₀, hu₀, hu₀_eq⟩ := intermediate_value_Icc' h12
        (hcont.mono (fun _ hx ↦ hu₁.trans_le hx.1)) ⟨hle, hge⟩
      exact ⟨u₀, hu₁.trans_le hu₀.1, hu₀_eq⟩
    · obtain ⟨u₀, hu₀, hu₀_eq⟩ := intermediate_value_Icc h21
        (hcont.mono (fun _ hx ↦ hu₂.trans_le hx.1)) ⟨hle, hge⟩
      exact ⟨u₀, hu₂.trans_le hu₀.1, hu₀_eq⟩
  obtain ⟨u₀, hu₀, hT_eq⟩ := himg
  obtain ⟨_, _, _, huLT, _, hduT, _, _⟩ :=
    nonlinearOrbitByPeak_properties (lam := 0) hp hu₀ (Or.inl le_rfl)
  let uM : ℝ → ℝ := fun _ ↦ u₀
  have hM_c1 : ContDiff ℝ 1 uM := contDiff_const
  refine isSymmPosMooreNehariSol_of_symm_glue hp hh hu₀ (Or.inl le_rfl) rfl
    (by linarith [hT_eq, hh.2]) uM hM_c1
    (fun x _ ↦ by
      have hev : deriv uM = fun _ ↦ (0 : ℝ) := funext fun _ ↦ deriv_const _ _
      rw [hev]; simpa using hasDerivAt_const x (0 : ℝ))
    (fun _ _ ↦ hu₀) (fun _ _ ↦ rfl)
    (by change nonlinearOrbitByPeak p 0 u₀ ((1 - h) / 2) = u₀; rw [← hT_eq, huLT])
    (by change u₀ = nonlinearOrbitByPeak p 0 u₀ ((1 - h) / 2); rw [← hT_eq, huLT])
    (by change nonlinearOrbitByPeakDeriv p 0 u₀ ((1 - h) / 2) = deriv (fun _ ↦ u₀) ((1 - h) / 2)
        rw [deriv_const, ← hT_eq, hduT])
    (by change deriv (fun _ ↦ u₀) ((1 + h) / 2) = -nonlinearOrbitByPeakDeriv p 0 u₀ ((1 - h) / 2)
        rw [deriv_const, ← hT_eq, hduT, neg_zero])

theorem nonlinearOrbitByPeak_eval_at_velTime {p lam u₀ uEll vEll : ℝ} (hp : 1 < p)
    (hu₀ : 0 < u₀) (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀)
    (huEll : 0 < uEll) (hle : uEll < u₀) (hvEll : 0 < vEll)
    (hE : nonlinearEnergy p lam uEll vEll = nonlinearEnergy p lam u₀ 0) :
    let xEll := nonlinearVelTime p lam uEll vEll
    xEll ∈ Ioo 0 (nonlinearHalfTime p lam u₀) ∧
      nonlinearOrbitByPeak p lam u₀ xEll = uEll ∧
      nonlinearOrbitByPeakDeriv p lam u₀ xEll = vEll := by
  dsimp only
  set xEll := nonlinearVelTime p lam uEll vEll
  set T := nonlinearHalfTime p lam u₀
  have h_half_eq := nonlinearVelTime_add_nonlinearArcTime_eq_nonlinearHalfTime hp hu₀ hdom
    huEll hle.le hE
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s := fun s hs ↦ by
    have hv : 0 < vEll ^ 2 / uEll ^ 2 := div_pos (sq_pos_of_pos hvEll) (sq_pos_of_pos huEll)
    have hsum_pos : 0 < vEll ^ 2 / uEll ^ 2 + lam + 2 / (p + 1) * uEll ^ (p - 1) := by
      have hp1 : p + 1 ≠ 0 := by linarith
      have hu₀_pow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add hu₀, Real.rpow_two]
      have huEll_pow : uEll ^ (p + 1) = uEll ^ 2 * uEll ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add huEll, Real.rpow_two]
      have hE' := hE
      simp only [nonlinearEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add] at hE'
      have h1 : vEll ^ 2 / uEll ^ 2 + lam + 2 / (p + 1) * uEll ^ (p - 1) =
          (u₀ ^ 2 / uEll ^ 2) * (lam + 2 / (p + 1) * u₀ ^ (p - 1)) := by
        have := congrArg (2 * ·) hE'
        rw [hu₀_pow, huEll_pow] at this
        field_simp [huEll.ne', hp1] at this ⊢
        linarith
      rw [h1]
      exact mul_pos (div_pos (sq_pos_of_pos hu₀) (sq_pos_of_pos huEll))
        (nonlinearKernel_peak_coeff_pos hp hu₀ hdom)
    have h_diff_k : vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s =
        (vEll ^ 2 / uEll ^ 2 + lam + 2 / (p + 1) * uEll ^ (p - 1)) * (1 - s ^ 2) +
          vEll ^ 2 / uEll ^ 2 * s ^ 2 +
          2 / (p + 1) * uEll ^ (p - 1) * ((1 - s ^ (p + 1)) - (1 - s ^ 2)) := by
      rw [nonlinearKernel_apply]; ring
    have h_poly : 0 ≤ (1 - s ^ (p + 1)) - (1 - s ^ 2) := by
      have : s ^ (p + 1) ≤ s ^ 2 := Real.rpow_two s ▸
        Real.rpow_le_rpow_of_exponent_ge' hs.1 hs.2 (by norm_num) (by linarith)
      linarith
    have h_last : 0 ≤ 2 / (p + 1) * uEll ^ (p - 1) * ((1 - s ^ (p + 1)) - (1 - s ^ 2)) :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith))
        (Real.rpow_nonneg huEll.le _)) h_poly
    rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
    · have hs1_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs_lt]
      have h_first : 0 < (vEll ^ 2 / uEll ^ 2 + lam + 2 / (p + 1) * uEll ^ (p - 1)) * (1 - s ^ 2) :=
        mul_pos hsum_pos hs1_pos
      nlinarith [mul_nonneg (div_nonneg (sq_nonneg vEll) (sq_nonneg uEll)) (sq_nonneg s)]
    · rw [h_diff_k]; simp only [one_pow, mul_one, sub_self, mul_zero, zero_add]; linarith
  have h_vel_pos : 0 < xEll := by
    dsimp [xEll]
    rw [nonlinearVelTime_def]
    have hi : IntervalIntegrable (fun s ↦ (Real.sqrt (vEll ^ 2 / uEll ^ 2 +
        nonlinearKernel p lam uEll s))⁻¹) volume 0 1 := by
      have h_cont : ContinuousOn (fun s ↦ vEll ^ 2 / uEll ^ 2 +
          nonlinearKernel p lam uEll s) (Icc 0 1) := by
        have h_eq : (fun s ↦ vEll ^ 2 / uEll ^ 2 + nonlinearKernel p lam uEll s) =
            fun s ↦ vEll ^ 2 / uEll ^ 2 + (lam * (1 - s ^ 2) +
              2 / (p + 1) * uEll ^ (p - 1) * (1 - s ^ (p + 1))) := by
          ext s; simp [nonlinearKernel_apply]
        rw [h_eq]
        refine continuousOn_const.add
          ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).add
            (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
      refine (ContinuousOn.inv₀ (ContinuousOn.sqrt h_cont) fun s hs ↦
        (Real.sqrt_pos.mpr (hD_pos s hs)).ne').intervalIntegrable_of_Icc zero_le_one
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi
      (fun s hs ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hD_pos s (Ioo_subset_Icc_self hs)))) zero_lt_one
  have h_arc_pos : 0 < nonlinearArcTime p lam u₀ uEll := by
    rw [nonlinearArcTime_def]
    have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀ hdom
      (div_nonneg huEll.le hu₀.le) ((div_le_one hu₀).mpr hle.le)
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ ?_)
      ((div_lt_one hu₀).mpr hle)
    have hs0 : 0 ≤ s := (div_nonneg huEll.le hu₀.le).trans hs.1.le
    have hK : 0 < nonlinearKernel p lam u₀ s :=
      (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀ hdom)
        (by nlinarith [hs0, hs.1, hs.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₀ ⟨hs0, hs.2.le⟩)
    exact inv_pos.mpr (Real.sqrt_pos.mpr hK)
  have hxEll_lt_T : xEll < T := by linarith
  set U := nonlinearPotential p lam
  set E := U u₀
  have hU : ∀ x, HasDerivAt U (-2 * nonlinearForce p lam x) x :=
    hasDerivAt_nonlinearPotential hp lam
  have hUcont : Continuous U :=
    (continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by linarith)))
  have hltU : ∀ x ∈ Ioo (-u₀) u₀, U x < E :=
    fun x hx ↦ nonlinearPotential_lt_at_turning hp hu₀ hdom hx
  have hy : U (-u₀) = E := by simp [E, U, nonlinearPotential_apply, abs_neg]
  have hz : U u₀ = E := rfl
  obtain ⟨hQy, hQz⟩ := nonlinearForce_turning_signs hp hu₀ hdom
  have hyz : -u₀ < u₀ := by linarith
  have hint := ODE.intervalIntegrable_inv_sqrt_two_turning hyz hU hltU hy hz hQy hQz
  have hQT_left : ODE.quadratureTime U E (-u₀) 0 = T := by
    change ODE.quadratureTime U E (-u₀) 0 = nonlinearHalfTime p lam u₀
    rw [← quadratureTime_nonlinearPotential_eq_nonlinearHalfTime hp hu₀]
    rw [ODE.quadratureTime_def, ODE.quadratureTime_def]
    have hc := intervalIntegral.integral_comp_neg
      (fun x ↦ (Real.sqrt (E - U x))⁻¹) (a := (0 : ℝ)) (b := u₀)
    simp only [neg_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [U, E, nonlinearPotential_apply, abs_neg]
  have hQT_uEll : ODE.quadratureTime U E (-u₀) uEll = T + xEll := by
    have hsub1 : uIcc (-u₀) 0 ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le (by linarith : -u₀ ≤ 0)]
      exact Icc_subset_Icc_right hu₀.le
    have hsub2 : uIcc 0 uEll ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le huEll.le]
      exact Icc_subset_Icc (by linarith) hle.le
    have hsplit := ODE.quadratureTime_add (U := U) (E := E) (a := -u₀) (b := 0) (c := uEll)
      (hint.mono_set hsub1) (hint.mono_set hsub2)
    have h0uEll : ODE.quadratureTime U E 0 uEll = xEll := by
      have h_diff_t : ODE.quadratureTime U E 0 u₀ - ODE.quadratureTime U E uEll u₀ =
          ODE.quadratureTime U E 0 uEll := by
        have hsubA : uIcc 0 uEll ⊆ uIcc (-u₀) u₀ := hsub2
        have hsubB : uIcc uEll u₀ ⊆ uIcc (-u₀) u₀ := by
          rw [uIcc_of_le hyz.le, uIcc_of_le hle.le]
          exact Icc_subset_Icc (by linarith) le_rfl
        have hadd := ODE.quadratureTime_add (U := U) (E := E) (a := 0) (b := uEll) (c := u₀)
          (hint.mono_set hsubA) (hint.mono_set hsubB)
        linarith
      have h_arc_eq : ODE.quadratureTime U E uEll u₀ = nonlinearArcTime p lam u₀ uEll := by
        rw [ODE.quadratureTime_def, nonlinearArcTime_def]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun x ↦ (Real.sqrt (E - U x))⁻¹) (a := uEll / u₀) (b := 1) (c := u₀) hu₀.ne'
        simp only [mul_div_cancel₀ _ hu₀.ne', mul_one, smul_eq_mul] at hcomp
        have hm := congrArg (u₀ * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hu₀.ne', one_mul] at hm
        rw [← hm, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ((div_le_one hu₀).mpr hle.le)] at hs
        have hs0 : 0 ≤ s := (div_nonneg huEll.le hu₀.le).trans hs.1
        have hp1 : p + 1 ≠ 0 := by linarith
        have hu₀_pow : u₀ ^ (p + 1) = u₀ ^ 2 * u₀ ^ (p - 1) := by
          conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
          rw [Real.rpow_add hu₀, Real.rpow_two]
        have hdiff : E - U (u₀ * s) = u₀ ^ 2 * nonlinearKernel p lam u₀ s := by
          change nonlinearPotential p lam u₀ - nonlinearPotential p lam (u₀ * s) =
            u₀ ^ 2 * nonlinearKernel p lam u₀ s
          rw [nonlinearPotential_apply, nonlinearPotential_apply, nonlinearKernel_apply,
            abs_of_pos hu₀, abs_of_nonneg (mul_nonneg hu₀.le hs0),
            Real.mul_rpow hu₀.le hs0, hu₀_pow]
          ring
        rw [hdiff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu₀.le, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ hu₀.ne', one_mul]
      rw [quadratureTime_nonlinearPotential_eq_nonlinearHalfTime hp hu₀, h_arc_eq] at h_diff_t
      linarith
    rw [hQT_left, h0uEll] at hsplit
    exact hsplit.symm
  have hT_pos : 0 < T := by linarith
  have hQT_T : ODE.quadratureTime U E (-u₀) 0 = T := hQT_left
  have hQT_total : ODE.quadratureTime U E (-u₀) u₀ = 2 * T := by
    have hsub1 : uIcc (-u₀) 0 ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le (by linarith : -u₀ ≤ 0)]
      exact Icc_subset_Icc_right hu₀.le
    have hsub2 : uIcc 0 u₀ ⊆ uIcc (-u₀) u₀ := by
      rw [uIcc_of_le hyz.le, uIcc_of_le hu₀.le]
      exact Icc_subset_Icc_left (by linarith : -u₀ ≤ 0)
    have hsplit := ODE.quadratureTime_add (U := U) (E := E) (a := -u₀) (b := 0) (c := u₀)
      (hint.mono_set hsub1) (hint.mono_set hsub2)
    rw [hQT_left, quadratureTime_nonlinearPotential_eq_nonlinearHalfTime hp hu₀] at hsplit
    exact hsplit.symm.trans (by linarith)
  have hQT_pos : 0 < ODE.quadratureTime U E (-u₀) u₀ := by linarith
  have h_u_val : nonlinearOrbitByPeak p lam u₀ xEll = uEll := by
    rw [nonlinearOrbitByPeak_def, add_comm xEll T, ← hQT_uEll,
      ODE.asymmPeriodicSol_eq_inv_of_mem_Icc hQT_pos
        ⟨by linarith [hQT_uEll], by linarith [hQT_uEll, hQT_total]⟩]
    exact ODE.quadratureInv_quadratureTime hyz.le hUcont hint hltU ⟨by linarith, hle.le⟩
  have h_v_pos : 0 < nonlinearOrbitByPeakDeriv p lam u₀ xEll := by
    have hxEll_mem : xEll + T ∈ Ioo 0 (ODE.quadratureTime U E (-u₀) u₀) :=
      ⟨by linarith, by linarith⟩
    rw [nonlinearOrbitByPeakDeriv]
    exact ODE.asymmPeriodicSolDeriv_pos_of_mem_Ioo hyz hUcont hint hltU hxEll_mem
  obtain ⟨hode, _, _, huLT, _, hdT, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀ hdom
  have h_v_sq : nonlinearOrbitByPeakDeriv p lam u₀ xEll ^ 2 = vEll ^ 2 := by
    have h_e : nonlinearEnergy p lam (nonlinearOrbitByPeak p lam u₀ xEll)
        (nonlinearOrbitByPeakDeriv p lam u₀ xEll) = nonlinearEnergy p lam u₀ 0 := by
      have hconst := nonlinearEnergy_eq_const_of_ode hp (a := xEll) (b := T)
        (fun t ht ↦ by
          have hd := hode t
          have hu_nn : 0 ≤ nonlinearOrbitByPeak p lam u₀ t :=
            (hpos_oo t ⟨h_vel_pos.trans ht.1, by linarith [ht.2]⟩).le
          have hd2 := hd.2
          rw [nonlinearForce_apply, superlinearPow_of_nonneg hp hu_nn] at hd2
          exact ⟨hd.1, by convert hd2 using 1; ring⟩)
        (continuous_iff_continuousAt.mpr fun t ↦ (hode t).1.continuousAt).continuousOn
        (continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.continuousAt).continuousOn
        xEll ⟨le_rfl, hxEll_lt_T.le⟩ T ⟨hxEll_lt_T.le, le_rfl⟩
      rwa [huLT, hdT] at hconst
    rw [h_u_val, ← hE] at h_e
    simp only [nonlinearEnergy_apply] at h_e
    linarith
  have h_v_val : nonlinearOrbitByPeakDeriv p lam u₀ xEll = vEll :=
    (sq_eq_sq₀ h_v_pos.le hvEll.le).mp h_v_sq
  exact ⟨⟨h_vel_pos, hxEll_lt_T⟩, h_u_val, h_v_val⟩

end Papers.arxiv_2505_00431
