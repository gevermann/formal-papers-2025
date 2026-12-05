module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Lifetime Approximate Peak Time and Asymptotic Expansion

This module formalizes the zero-lifetime critical-point equation and its asymptotic expansion for
time-domain fluorescence diffuse optical tomography (FDOT) from Chen, Eom, Nakamura, and
Nishimura (`arXiv:2502.01037`, CC BY 4.0), in Lean with standard axioms.

## Main declarations

- Sign & uniqueness of the zero-lifetime critical point (`\eqref{cubicpoly}`):
  `Papers.«arxiv-2502.01037».mul_sq_asymptoticLogDeriv_eq`,
  `Papers.«arxiv-2502.01037».mul_deriv_asymptoticLogDeriv_add_two_mul`,
  `Papers.«arxiv-2502.01037».strictAntiOn_sq_mul_asymptoticLogDeriv`,
  `Papers.«arxiv-2502.01037».asymptoticLogDeriv_strictAnti_of_nonneg`,
  `Papers.«arxiv-2502.01037».existsUnique_asymptoticLogDeriv_eq_zero`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_isPeakTime`.
- Quadratic auxiliary root (`\eqref{betazeroasymp}`):
  `Papers.«arxiv-2502.01037».zeroLifetimeQuadraticRoot`,
  `Papers.«arxiv-2502.01037».zeroLifetimeQuadraticRoot_equation`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_lt_quadraticRoot`.
- Asymptotic expansion & counterexample (Proposition 2.4, `\eqref{ellzeroasymp}`):
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_asymp_general`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_asymp`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_asymp_of_horiz_bound`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_asymp_fixed_depth_gap`,
  `Papers.«arxiv-2502.01037».zeroLifetimeApproxPeakTime_asymp_counterexample_fixed_depth`.

## Source correspondence (`arXiv.tex`)

- Section 2.1 (`\eqref{cubicpoly}`, lines 344–352): `strictAntiOn_sq_mul_asymptoticLogDeriv`,
  `asymptoticLogDeriv_strictAnti_of_nonneg`, `existsUnique_asymptoticLogDeriv_eq_zero`,
  `zeroLifetimeApproxPeakTime`, `zeroLifetimeApproxPeakTime_isPeakTime`.
- Section 2.1 (Proposition 2.4 `\label{ellzero}`, `\eqref{betazeroeq}`, `\eqref{ellzeroasymp}`,
  `\eqref{betazeroasymp}`, lines 373–433): `zeroLifetimeQuadraticRoot`,
  `zeroLifetimeApproxPeakTime_asymp_general`, `zeroLifetimeApproxPeakTime_asymp`,
  `zeroLifetimeApproxPeakTime_asymp_of_horiz_bound`, and the fixed-depth counterexample.

## Formalization notes

- Proposition 2.4 (`\eqref{ellzeroasymp}`): the source proof assumes `x_{c3} ∼ √(v D) λ`, which
  does not follow from `x_c ∈ Ω` alone. When `x_{c3} = 1` is held fixed as `λ → ∞`, the `k⁻¹`
  correction changes from `√k / (√k + β √(v D)) k⁻¹` to `0`, leaving a persistent `1 / 2` gap
  (strictly `> 1 / 4` for `λ ≥ 11`). Adding `|x_{c3} - √(v D) λ| ≤ M` (which holds
  automatically for bounded horizontal offsets) restores `\eqref{ellzeroasymp}`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Monotonicity, sign, and unique positive root of `asymptoticLogDeriv` -/

/-- Rational polynomial representation of `t² P(t)` for `t ≠ 0`. -/
theorem mul_sq_asymptoticLogDeriv_eq (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * asymptoticLogDeriv v D k β lam xc3 t =
      -k * t ^ 2 - (3 / 2 : ℝ) * t + lam ^ 2 - 2 * (β * v * D) * t ^ 2 / (xc3 + β * v * D * t) := by
  rw [asymptoticLogDeriv_def]
  ring_nf
  have h1 : t ^ 2 * t⁻¹ = t := by field_simp [ht]
  have h2 : t ^ 2 * (t ^ 2)⁻¹ = 1 := by field_simp [ht]
  linear_combination (-3 / 2 : ℝ) * h1 + lam ^ 2 * h2

/-- Differential identity `t P'(t) + 2 P(t)` away from `t = 0` and `xc3 + β v D t = 0`. -/
theorem mul_deriv_asymptoticLogDeriv_add_two_mul (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) :
    t * deriv (asymptoticLogDeriv v D k β lam xc3) t +
        2 * asymptoticLogDeriv v D k β lam xc3 t =
      -2 * k - (3 / 2 : ℝ) * t⁻¹ -
        (4 * (β * v * D) * xc3 + 2 * (β * v * D) ^ 2 * t) / (xc3 + β * v * D * t) ^ 2 := by
  rw [deriv_asymptoticLogDeriv v D k β lam xc3 ht hden, asymptoticLogDeriv_def]
  set u := xc3 + β * v * D * t
  have hu : u ≠ 0 := hden
  field_simp [ht, hu]; ring

/-- Strict negativity of `t P'(t) + 2 P(t)` for `t > 0`, `xc3 > 0`, and nonnegative physical
parameters. -/
theorem mul_deriv_asymptoticLogDeriv_add_two_mul_lt_zero {v D k β lam xc3 t : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hk : 0 ≤ k) (hβ : 0 ≤ β) (hxc3 : 0 < xc3) (ht : 0 < t) :
    t * deriv (asymptoticLogDeriv v D k β lam xc3) t +
      2 * asymptoticLogDeriv v D k β lam xc3 t < 0 := by
  have hden : xc3 + β * v * D * t ≠ 0 := (by positivity : 0 < xc3 + β * v * D * t).ne'
  rw [mul_deriv_asymptoticLogDeriv_add_two_mul v D k β lam xc3 ht.ne' hden]
  have h1 : 0 < (3 / 2 : ℝ) * t⁻¹ := by positivity
  have h2 : 0 ≤ (4 * (β * v * D) * xc3 + 2 * (β * v * D) ^ 2 * t) /
      (xc3 + β * v * D * t) ^ 2 := by positivity
  linarith

/-- Strict antitonicity of `t ↦ t² P(t)` on `(0, ∞)`. -/
theorem strictAntiOn_sq_mul_asymptoticLogDeriv {v D k β lam xc3 : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hk : 0 ≤ k) (hβ : 0 ≤ β) (hxc3 : 0 < xc3) :
    StrictAntiOn (fun t ↦ t ^ 2 * asymptoticLogDeriv v D k β lam xc3 t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  dsimp only
  rw [mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht₁_pos.ne',
    mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht₂_pos.ne']
  set a := β * v * D
  have ha : 0 ≤ a := by positivity
  have hden₁ : 0 < xc3 + a * t₁ := by positivity
  have hden₂ : 0 < xc3 + a * t₂ := by positivity
  have hrat : 2 * a * t₁ ^ 2 / (xc3 + a * t₁) ≤ 2 * a * t₂ ^ 2 / (xc3 + a * t₂) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hdiff : 2 * a * t₂ ^ 2 * (xc3 + a * t₁) - 2 * a * t₁ ^ 2 * (xc3 + a * t₂) =
        2 * a * (t₂ - t₁) * (xc3 * (t₂ + t₁) + a * t₁ * t₂) := by ring
    have hnn : 0 ≤ 2 * a * (t₂ - t₁) * (xc3 * (t₂ + t₁) + a * t₁ * t₂) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁₂.le)) (by positivity)
    linarith
  have hk_sq : k * t₁ ^ 2 ≤ k * t₂ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hk
  linarith

/-- Strict antitonicity of `asymptoticLogDeriv` where it is nonnegative: if `0 < t₁ < t₂` and
`0 ≤ P(t₁)`, then `P(t₂) < P(t₁)`. -/
theorem asymptoticLogDeriv_strictAnti_of_nonneg {v D k β lam xc3 t₁ t₂ : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hk : 0 ≤ k) (hβ : 0 ≤ β) (hxc3 : 0 < xc3)
    (ht₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (hP₁ : 0 ≤ asymptoticLogDeriv v D k β lam xc3 t₁) :
    asymptoticLogDeriv v D k β lam xc3 t₂ < asymptoticLogDeriv v D k β lam xc3 t₁ := by
  by_cases hP₂ : 0 ≤ asymptoticLogDeriv v D k β lam xc3 t₂
  · have hanti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv hD hk hβ hxc3
      ht₁ (lt_trans ht₁ h₁₂) h₁₂
    dsimp only at hanti
    have hsq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
    have hmul : t₁ ^ 2 * asymptoticLogDeriv v D k β lam xc3 t₂ ≤
        t₂ ^ 2 * asymptoticLogDeriv v D k β lam xc3 t₂ :=
      mul_le_mul_of_nonneg_right hsq.le hP₂
    have hlt : t₁ ^ 2 * asymptoticLogDeriv v D k β lam xc3 t₂ <
        t₁ ^ 2 * asymptoticLogDeriv v D k β lam xc3 t₁ := lt_of_le_of_lt hmul hanti
    exact lt_of_mul_lt_mul_left hlt (sq_nonneg t₁)
  · linarith [not_le.mp hP₂]

/-- Unique existence of the positive root `t₀ > 0` of `asymptoticLogDeriv v D k β lam xc3 t = 0`
under positivity of all parameters. -/
theorem existsUnique_asymptoticLogDeriv_eq_zero {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃! t : ℝ, 0 < t ∧ asymptoticLogDeriv v D k β lam xc3 t = 0 := by
  let a : ℝ := β * v * D
  let Q : ℝ → ℝ := fun t ↦ -k * t ^ 2 - (3 / 2 : ℝ) * t + lam ^ 2 - 2 * a * t ^ 2 / (xc3 + a * t)
  let T : ℝ := lam / Real.sqrt k + 1
  have ha : 0 < a := by positivity
  have hT : 0 < T := by positivity
  have hQ0 : 0 < Q 0 := by dsimp [Q]; norm_num; positivity
  have hQT : Q T < 0 := by
    have hkT : lam ^ 2 < k * T ^ 2 := by
      dsimp [T]
      have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
      have hne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
      have hexp : k * (lam / Real.sqrt k + 1) ^ 2 = lam ^ 2 + 2 * k * lam / Real.sqrt k + k := by
        calc k * (lam / Real.sqrt k + 1) ^ 2
            = k * (lam ^ 2 / Real.sqrt k ^ 2 + 2 * lam / Real.sqrt k + 1) := by ring
          _ = k * (lam ^ 2 / k + 2 * lam / Real.sqrt k + 1) := by rw [hsq]
          _ = lam ^ 2 + 2 * k * lam / Real.sqrt k + k := by field_simp [hk.ne', hne]
      rw [hexp]
      have hpos : 0 < 2 * k * lam / Real.sqrt k + k := by positivity
      linarith
    have hrob : 0 ≤ 2 * a * T ^ 2 / (xc3 + a * T) := by positivity
    dsimp [Q]; linarith
  have hcont : ContinuousOn Q (Set.Icc 0 T) := by
    refine ((Continuous.continuousOn (by fun_prop)).sub ?_)
    exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ by have : 0 ≤ t := ht.1; positivity
  have hmem : (0 : ℝ) ∈ Set.Icc (Q T) (Q 0) := ⟨hQT.le, hQ0.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' hT.le hcont hmem
  have ht_pos : 0 < t := by
    rcases ht_icc.1.eq_or_lt with rfl | ht_lt
    · linarith
    · exact ht_lt
  have hroot : asymptoticLogDeriv v D k β lam xc3 t = 0 := by
    have hmul : t ^ 2 * asymptoticLogDeriv v D k β lam xc3 t = Q t :=
      mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht_pos.ne'
    rw [ht_eq, mul_eq_zero] at hmul
    rcases hmul with h0 | hP
    · exfalso; exact pow_ne_zero 2 ht_pos.ne' h0
    · exact hP
  refine ⟨t, ⟨ht_pos, hroot⟩, ?_⟩
  rintro s ⟨hs_pos, hs_root⟩
  have hanti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv.le hD.le hk.le hβ.le hxc3
  refine hanti.injOn hs_pos ht_pos ?_
  rw [hs_root, hroot, mul_zero, mul_zero]

/-! ### Definition and peak properties of `zeroLifetimeApproxPeakTime` -/

/-- Unique positive root `t₀ > 0` of `asymptoticLogDeriv v D k β lam xc3 t = 0`, returned as `0`
when any parameter fails to be positive. -/
def zeroLifetimeApproxPeakTime (v D k β lam xc3 : ℝ) : ℝ :=
  if h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 < β ∧ 0 < lam ∧ 0 < xc3 then
    Classical.choose (existsUnique_asymptoticLogDeriv_eq_zero
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).exists
  else 0

/-- Defining formula for `zeroLifetimeApproxPeakTime`. -/
theorem zeroLifetimeApproxPeakTime_def (v D k β lam xc3 : ℝ) :
    zeroLifetimeApproxPeakTime v D k β lam xc3 =
      if h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 < β ∧ 0 < lam ∧ 0 < xc3 then
        Classical.choose (existsUnique_asymptoticLogDeriv_eq_zero
          h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).exists
      else 0 := by rfl

/-- Strict positivity of `zeroLifetimeApproxPeakTime` for positive parameters. -/
theorem zeroLifetimeApproxPeakTime_pos {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    0 < zeroLifetimeApproxPeakTime v D k β lam xc3 := by
  have h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 < β ∧ 0 < lam ∧ 0 < xc3 :=
    ⟨hv, hD, hk, hβ, hlam, hxc3⟩
  rw [zeroLifetimeApproxPeakTime_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_asymptoticLogDeriv_eq_zero
    hv hD hk hβ hlam hxc3).exists).1

/-- `zeroLifetimeApproxPeakTime` solves `asymptoticLogDeriv v D k β lam xc3 t = 0`. -/
theorem asymptoticLogDeriv_zeroLifetimeApproxPeakTime {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    asymptoticLogDeriv v D k β lam xc3 (zeroLifetimeApproxPeakTime v D k β lam xc3) = 0 := by
  have h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 < β ∧ 0 < lam ∧ 0 < xc3 :=
    ⟨hv, hD, hk, hβ, hlam, hxc3⟩
  rw [zeroLifetimeApproxPeakTime_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_asymptoticLogDeriv_eq_zero
    hv hD hk hβ hlam hxc3).exists).2

/-- Uniqueness characterization of `zeroLifetimeApproxPeakTime`: any positive root equals
`zeroLifetimeApproxPeakTime`. -/
theorem zeroLifetimeApproxPeakTime_eq {v D k β lam xc3 t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (ht : 0 < t) (hroot : asymptoticLogDeriv v D k β lam xc3 t = 0) :
    zeroLifetimeApproxPeakTime v D k β lam xc3 = t :=
  (existsUnique_asymptoticLogDeriv_eq_zero hv hD hk hβ hlam hxc3).unique
    ⟨zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3,
      asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3⟩
    ⟨ht, hroot⟩

/-- `asymptoticLogDeriv` is strictly positive to the left of `zeroLifetimeApproxPeakTime`. -/
theorem asymptoticLogDeriv_pos_of_lt_zeroLifetimeApproxPeakTime {v D k β lam xc3 t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (ht : 0 < t) (hlt : t < zeroLifetimeApproxPeakTime v D k β lam xc3) :
    0 < asymptoticLogDeriv v D k β lam xc3 t := by
  set t₀ := zeroLifetimeApproxPeakTime v D k β lam xc3
  have ht₀_pos : 0 < t₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  have hanti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv.le hD.le hk.le hβ.le hxc3
    ht ht₀_pos hlt
  dsimp only at hanti
  rw [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3, mul_zero] at hanti
  exact pos_of_mul_pos_right hanti (sq_nonneg t)

/-- `asymptoticLogDeriv` is strictly negative to the right of `zeroLifetimeApproxPeakTime`. -/
theorem asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime {v D k β lam xc3 t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hgt : zeroLifetimeApproxPeakTime v D k β lam xc3 < t) :
    asymptoticLogDeriv v D k β lam xc3 t < 0 := by
  set t₀ := zeroLifetimeApproxPeakTime v D k β lam xc3
  have ht₀_pos : 0 < t₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  have ht_pos : 0 < t := lt_trans ht₀_pos hgt
  have hanti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv.le hD.le hk.le hβ.le hxc3
    ht₀_pos ht_pos hgt
  dsimp only at hanti
  rw [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3, mul_zero] at hanti
  exact neg_of_mul_neg_right hanti (sq_nonneg t)

/-- Any `t` with `P(t) > 0` lies strictly below `zeroLifetimeApproxPeakTime`. -/
theorem lt_zeroLifetimeApproxPeakTime_of_pos {v D k β lam xc3 t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hP : 0 < asymptoticLogDeriv v D k β lam xc3 t) :
    t < zeroLifetimeApproxPeakTime v D k β lam xc3 := by
  rcases lt_trichotomy t (zeroLifetimeApproxPeakTime v D k β lam xc3) with hlt | heq | hgt
  · exact hlt
  · rw [heq, asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3] at hP
    exact absurd hP (lt_irrefl 0)
  · linarith [asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 hgt]

/-- Any `t > 0` with `P(t) < 0` lies strictly above `zeroLifetimeApproxPeakTime`. -/
theorem zeroLifetimeApproxPeakTime_lt_of_neg {v D k β lam xc3 t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (ht : 0 < t) (hP : asymptoticLogDeriv v D k β lam xc3 t < 0) :
    zeroLifetimeApproxPeakTime v D k β lam xc3 < t := by
  rcases lt_trichotomy t (zeroLifetimeApproxPeakTime v D k β lam xc3) with hlt | heq | hgt
  · linarith [asymptoticLogDeriv_pos_of_lt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 ht hlt]
  · rw [heq, asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3] at hP
    exact absurd hP (lt_irrefl 0)
  · exact hgt

/-- Negative derivative of `asymptoticLogDeriv` at `zeroLifetimeApproxPeakTime`. -/
theorem deriv_asymptoticLogDeriv_zeroLifetimeApproxPeakTime_neg {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    deriv (asymptoticLogDeriv v D k β lam xc3)
      (zeroLifetimeApproxPeakTime v D k β lam xc3) < 0 := by
  have ht₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  have hneg := mul_deriv_asymptoticLogDeriv_add_two_mul_lt_zero (lam := lam)
    hv.le hD.le hk.le hβ.le hxc3 ht₀
  rw [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3, mul_zero, add_zero]
    at hneg
  exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (lt_asymm ht₀))

private lemma continuousOn_asymptoticResponse_Ioi (v D μa β c : ℝ) (hβ : 0 ≤ β) (hv : 0 < v)
    (hD : 0 < D) {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxc : xc ∈ upperHalfSpace) :
    ContinuousOn (asymptoticResponse v D μa β c xd xs xc) (Set.Ioi 0) := by
  intro t (ht : 0 < t)
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hden : xc 2 + β * v * D * t ≠ 0 := by
    have : 0 ≤ β * v * D * t := mul_nonneg (mul_nonneg (mul_nonneg hβ hv.le) hD.le) ht.le
    linarith
  exact (hasDerivAt_asymptoticResponse v D μa β c xd xs xc ht hden).continuousAt.continuousWithinAt

/-- Strict monotonicity of the asymptotic profile `u_m^a(t)` on `(0, t₀]`. -/
theorem strictMonoOn_asymptoticResponse_Ioc {v D μa β c : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 < β) (hc : 0 < c)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) :
    StrictMonoOn (asymptoticResponse v D μa β c xd xs xc)
      (Set.Ioc 0 (zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
        (distParam v D xd xs xc) (xc 2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    ((continuousOn_asymptoticResponse_Ioi v D μa β c hβ.le hv hD hxc).mono
      Set.Ioc_subset_Ioi_self) ?_
  intro t ht
  rw [interior_Ioc] at ht
  have hk : 0 < absorptionRate v μa := absorptionRate_pos hv hμa
  have hlam : 0 < distParam v D xd xs xc := distParam_pos hv hD hxd hxs hxc
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hden : xc 2 + β * v * D * t ≠ 0 := by
    have : 0 < β * v * D * t := mul_pos (mul_pos (mul_pos hβ hv) hD) ht.1
    linarith
  rw [deriv_asymptoticResponse v D μa β c xd xs xc ht.1 hden]
  exact mul_pos
    (asymptoticLogDeriv_pos_of_lt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc2 ht.1 ht.2)
    (asymptoticResponse_pos hv hD hβ.le hc ht.1 hxd hxs hxc)

/-- Strict antitonicity of the asymptotic profile `u_m^a(t)` on `[t₀, ∞)`. -/
theorem strictAntiOn_asymptoticResponse_Ici {v D μa β c : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 < β) (hc : 0 < c)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) :
    StrictAntiOn (asymptoticResponse v D μa β c xd xs xc)
      (Set.Ici (zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
        (distParam v D xd xs xc) (xc 2))) := by
  have hk : 0 < absorptionRate v μa := absorptionRate_pos hv hμa
  have hlam : 0 < distParam v D xd xs xc := distParam_pos hv hD hxd hxs hxc
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have ht₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc2
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_asymptoticResponse_Ioi v D μa β c hβ.le hv hD hxc).mono
      (fun t (ht : _ ≤ t) ↦ lt_of_lt_of_le ht₀ ht)) ?_
  intro t ht
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := lt_trans ht₀ ht
  have hden : xc 2 + β * v * D * t ≠ 0 := by
    have : 0 < β * v * D * t := by positivity
    linarith
  rw [deriv_asymptoticResponse v D μa β c xd xs xc ht_pos hden]
  exact mul_neg_of_neg_of_pos
    (asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc2 ht)
    (asymptoticResponse_pos hv hD hβ.le hc ht_pos hxd hxs hxc)

/-- Strict uniqueness of the global peak of `u_m^a(t)` at `zeroLifetimeApproxPeakTime`. -/
theorem asymptoticResponse_lt_at_zeroLifetimeApproxPeakTime {v D μa β c t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 < β) (hc : 0 < c)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) (ht : 0 < t)
    (hne : t ≠ zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
      (distParam v D xd xs xc) (xc 2)) :
    asymptoticResponse v D μa β c xd xs xc t <
      asymptoticResponse v D μa β c xd xs xc
        (zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
          (distParam v D xd xs xc) (xc 2)) := by
  have hk : 0 < absorptionRate v μa := absorptionRate_pos hv hμa
  have hlam : 0 < distParam v D xd xs xc := distParam_pos hv hD hxd hxs hxc
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have ht₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_asymptoticResponse_Ioc hv hD hμa hβ hc hxd hxs hxc ⟨ht, hlt.le⟩
      ⟨ht₀, le_rfl⟩ hlt
  · exact strictAntiOn_asymptoticResponse_Ici hv hD hμa hβ hc hxd hxs hxc le_rfl hgt.le hgt

/-- Global peak-time property of `zeroLifetimeApproxPeakTime` for the asymptotic profile
`asymptoticResponse`. -/
theorem zeroLifetimeApproxPeakTime_isPeakTime {v D μa β c : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hμa : 0 < μa) (hβ : 0 < β) (hc : 0 < c)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) :
    IsPeakTime (asymptoticResponse v D μa β c xd xs xc)
      (zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
        (distParam v D xd xs xc) (xc 2)) := by
  have hk : 0 < absorptionRate v μa := absorptionRate_pos hv hμa
  have hlam : 0 < distParam v D xd xs xc := distParam_pos hv hD hxd hxs hxc
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  rw [isPeakTime_iff]
  refine ⟨zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc2, fun t ht ↦ ?_⟩
  by_cases heq : t = zeroLifetimeApproxPeakTime v D (absorptionRate v μa) β
      (distParam v D xd xs xc) (xc 2)
  · rw [heq]
  · exact (asymptoticResponse_lt_at_zeroLifetimeApproxPeakTime hv hD hμa hβ hc hxd hxs hxc
      ht heq).le

/-! ### Auxiliary quadratic root and elementary bounds -/

/-- Positive root `t̃` of `-k - (3 / 2) t⁻¹ + λ² t⁻² = 0`. -/
def zeroLifetimeQuadraticRoot (k lam : ℝ) : ℝ :=
  (Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) - 3 / 2) / (2 * k)

/-- Defining formula for `zeroLifetimeQuadraticRoot`. -/
theorem zeroLifetimeQuadraticRoot_def (k lam : ℝ) :
    zeroLifetimeQuadraticRoot k lam =
      (Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) - 3 / 2) / (2 * k) := by rfl

/-- Positivity of `zeroLifetimeQuadraticRoot` when `k > 0` and `lam > 0`. -/
theorem zeroLifetimeQuadraticRoot_pos {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    0 < zeroLifetimeQuadraticRoot k lam := by
  rw [zeroLifetimeQuadraticRoot_def]
  have hsq : (3 / 2 : ℝ) ^ 2 < 4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2 := by
    have : 0 < 4 * k * lam ^ 2 := by positivity
    linarith
  have hlt : (3 / 2 : ℝ) < Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr hsq
  exact div_pos (sub_pos.mpr hlt) (by positivity)

/-- Exact cleared quadratic identity satisfied by `zeroLifetimeQuadraticRoot`. -/
theorem zeroLifetimeQuadraticRoot_sq_eq {k lam : ℝ} (hk : 0 < k) :
    k * (zeroLifetimeQuadraticRoot k lam) ^ 2 + (3 / 2 : ℝ) * zeroLifetimeQuadraticRoot k lam -
      lam ^ 2 = 0 := by
  rw [zeroLifetimeQuadraticRoot_def]
  set Δ := 4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  calc k * ((Real.sqrt Δ - 3 / 2) / (2 * k)) ^ 2 +
        (3 / 2 : ℝ) * ((Real.sqrt Δ - 3 / 2) / (2 * k)) - lam ^ 2
      = (Real.sqrt Δ ^ 2 - 4 * k * lam ^ 2 - 9 / 4) / (4 * k) := by
          field_simp [hk.ne']; ring
    _ = (Δ - 4 * k * lam ^ 2 - 9 / 4) / (4 * k) := by rw [hsq]
    _ = 0 := by dsimp [Δ]; ring

/-- Exact reciprocal quadratic equation `-k - (3 / 2) t̃⁻¹ + λ² t̃⁻² = 0`. -/
theorem zeroLifetimeQuadraticRoot_equation {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    -k - (3 / 2 : ℝ) * (zeroLifetimeQuadraticRoot k lam)⁻¹ +
      lam ^ 2 * ((zeroLifetimeQuadraticRoot k lam) ^ 2)⁻¹ = 0 := by
  have ht := (zeroLifetimeQuadraticRoot_pos hk hlam).ne'
  have hsq := zeroLifetimeQuadraticRoot_sq_eq (lam := lam) hk
  calc -k - (3 / 2 : ℝ) * (zeroLifetimeQuadraticRoot k lam)⁻¹ +
        lam ^ 2 * ((zeroLifetimeQuadraticRoot k lam) ^ 2)⁻¹
      = -(k * (zeroLifetimeQuadraticRoot k lam) ^ 2 +
          (3 / 2 : ℝ) * zeroLifetimeQuadraticRoot k lam - lam ^ 2) /
          (zeroLifetimeQuadraticRoot k lam) ^ 2 := by
          field_simp [ht]; ring
    _ = 0 := by rw [hsq, neg_zero, zero_div]

private lemma rpow_neg_half_eq {k : ℝ} (hk : 0 < k) : k ^ (-(1 / 2 : ℝ)) = (Real.sqrt k)⁻¹ := by
  rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {k : ℝ} (hk : 0 < k) :
    k ^ (-(3 / 2 : ℝ)) = k⁻¹ * (Real.sqrt k)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hk,
    Real.rpow_neg_one, rpow_neg_half_eq hk]

private lemma inv_sqrt_eq_sqrt_div {k : ℝ} (hk : 0 < k) : (Real.sqrt k)⁻¹ = Real.sqrt k / k := by
  have hne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  rw [eq_div_iff hk.ne', inv_mul_eq_iff_eq_mul₀ hne, ← sq, Real.sq_sqrt hk.le]

/-- Lower bound `k^{-1/2} λ - 3 / (4 k) < t̃`. -/
theorem zeroLifetimeQuadraticRoot_gt_sub {k lam : ℝ} (hk : 0 < k) :
    k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k) < zeroLifetimeQuadraticRoot k lam := by
  rw [zeroLifetimeQuadraticRoot_def, rpow_neg_half_eq hk]
  have hΔ : (2 * Real.sqrt k * lam) ^ 2 < 4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hk.le]; linarith [show (0 : ℝ) < (3 / 2 : ℝ) ^ 2 by norm_num]
  have hsqrt : 2 * Real.sqrt k * lam < Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) := by
    have habs : |2 * Real.sqrt k * lam| < Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by positivity), sq_abs]; exact hΔ
    exact lt_of_le_of_lt (le_abs_self _) habs
  rw [show (Real.sqrt k)⁻¹ * lam - 3 / (4 * k) = (2 * Real.sqrt k * lam - 3 / 2) / (2 * k) by
    rw [inv_sqrt_eq_sqrt_div hk]; field_simp [hk.ne']; ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Upper bound `t̃ < k^{-1/2} λ` for `k > 0`, `λ > 0`. -/
theorem zeroLifetimeQuadraticRoot_lt_div_sqrt {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    zeroLifetimeQuadraticRoot k lam < k ^ (-(1 / 2 : ℝ)) * lam := by
  rw [zeroLifetimeQuadraticRoot_def, rpow_neg_half_eq hk]
  have hΔ : 4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2 < (2 * Real.sqrt k * lam + 3 / 2) ^ 2 := by
    have hsq : (2 * Real.sqrt k * lam) ^ 2 = 4 * k * lam ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk.le]; ring
    nlinarith [Real.sqrt_pos.mpr hk]
  have hsqrt : Real.sqrt (4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2) < 2 * Real.sqrt k * lam + 3 / 2 :=
    (Real.sqrt_lt' (by positivity)).mpr hΔ
  rw [show (Real.sqrt k)⁻¹ * lam = (2 * Real.sqrt k * lam) / (2 * k) by
    rw [inv_sqrt_eq_sqrt_div hk]; ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Quantitative `O(λ⁻¹)` refinement bound for `zeroLifetimeQuadraticRoot` around
`k^{-1/2} λ - 3 / (4 k)`. -/
theorem zeroLifetimeQuadraticRoot_sub_bound {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    0 < zeroLifetimeQuadraticRoot k lam - (k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k)) ∧
      zeroLifetimeQuadraticRoot k lam - (k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k)) ≤
        9 / (32 * k ^ (3 / 2 : ℝ) * lam) := by
  refine ⟨sub_pos.mpr (zeroLifetimeQuadraticRoot_gt_sub hk), ?_⟩
  rw [zeroLifetimeQuadraticRoot_def, rpow_neg_half_eq hk]
  set Δ := 4 * k * lam ^ 2 + (3 / 2 : ℝ) ^ 2
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsqrt_gt : 2 * Real.sqrt k * lam < Real.sqrt Δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt k * lam)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hk.le]; dsimp [Δ]
    linarith [show (0 : ℝ) < (3 / 2 : ℝ) ^ 2 by norm_num]
  have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (by dsimp [Δ]; positivity)
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hprod : (Real.sqrt Δ - 2 * Real.sqrt k * lam) * (Real.sqrt Δ + 2 * Real.sqrt k * lam) =
      9 / 4 := by
    calc (Real.sqrt Δ - 2 * Real.sqrt k * lam) * (Real.sqrt Δ + 2 * Real.sqrt k * lam)
        = Real.sqrt Δ ^ 2 - 4 * Real.sqrt k ^ 2 * lam ^ 2 := by ring
      _ = Δ - 4 * k * lam ^ 2 := by rw [hsqΔ, hsqk]
      _ = 9 / 4 := by dsimp [Δ]; ring
  have hsum : 0 < Real.sqrt Δ + 2 * Real.sqrt k * lam := by positivity
  have hdiff_id : (Real.sqrt Δ - 3 / 2) / (2 * k) - ((Real.sqrt k)⁻¹ * lam - 3 / (4 * k)) =
      (9 / 4 : ℝ) / (2 * k * (Real.sqrt Δ + 2 * Real.sqrt k * lam)) := by
    rw [inv_sqrt_eq_sqrt_div hk]
    calc (Real.sqrt Δ - 3 / 2) / (2 * k) - (Real.sqrt k / k * lam - 3 / (4 * k))
        = (Real.sqrt Δ - 2 * Real.sqrt k * lam) / (2 * k) := by field_simp [hk.ne']; ring
      _ = ((Real.sqrt Δ - 2 * Real.sqrt k * lam) * (Real.sqrt Δ + 2 * Real.sqrt k * lam)) /
            (2 * k * (Real.sqrt Δ + 2 * Real.sqrt k * lam)) := by
            field_simp [hk.ne', hsum.ne']
      _ = (9 / 4 : ℝ) / (2 * k * (Real.sqrt Δ + 2 * Real.sqrt k * lam)) := by rw [hprod]
  have hrpow32 : k ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hdiff_id, hrpow32, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hsqrt_gt, hk]

/-- The zero-lifetime peak time `t₀` lies strictly below the quadratic root `t̃`. -/
theorem zeroLifetimeApproxPeakTime_lt_quadraticRoot {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    zeroLifetimeApproxPeakTime v D k β lam xc3 < zeroLifetimeQuadraticRoot k lam := by
  have ht_pos : 0 < zeroLifetimeQuadraticRoot k lam := zeroLifetimeQuadraticRoot_pos hk hlam
  refine zeroLifetimeApproxPeakTime_lt_of_neg hv hD hk hβ hlam hxc3 ht_pos ?_
  have hsq0 := zeroLifetimeQuadraticRoot_sq_eq (lam := lam) hk
  have hP : (zeroLifetimeQuadraticRoot k lam) ^ 2 *
      asymptoticLogDeriv v D k β lam xc3 (zeroLifetimeQuadraticRoot k lam) =
      -(2 * (β * v * D) * (zeroLifetimeQuadraticRoot k lam) ^ 2 /
        (xc3 + β * v * D * zeroLifetimeQuadraticRoot k lam)) := by
    rw [mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht_pos.ne']
    have hpoly : -k * (zeroLifetimeQuadraticRoot k lam) ^ 2 -
        (3 / 2 : ℝ) * zeroLifetimeQuadraticRoot k lam + lam ^ 2 = 0 := by linarith [hsq0]
    rw [hpoly, zero_sub]
  have hneg : (zeroLifetimeQuadraticRoot k lam) ^ 2 *
      asymptoticLogDeriv v D k β lam xc3 (zeroLifetimeQuadraticRoot k lam) < 0 := by
    rw [hP, neg_lt_zero]
    positivity
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

/-- Immediate upper bound `t₀ < k^{-1/2} λ`. -/
theorem zeroLifetimeApproxPeakTime_lt_rpow_mul {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    zeroLifetimeApproxPeakTime v D k β lam xc3 < k ^ (-(1 / 2 : ℝ)) * lam :=
  lt_trans (zeroLifetimeApproxPeakTime_lt_quadraticRoot hv hD hk hβ hlam hxc3)
    (zeroLifetimeQuadraticRoot_lt_div_sqrt hk hlam)

/-! ### Unconditional and depth-controlled asymptotic expansions (Proposition 2.4) -/

private lemma sq_mul_logDeriv_near_eq {v D k β lam xc3 u δ t η : ℝ}
    (hk : k ≠ 0) (ht : t ≠ 0) (hlam_sq : lam ^ 2 = k * u ^ 2)
    (hden1 : xc3 + β * v * D * u ≠ 0) (hden2 : xc3 + β * v * D * t ≠ 0)
    (hη : η = δ - 3 / (4 * k) - β * v * D * u / (k * (xc3 + β * v * D * u)))
    (ht_eq : t = u + η) :
    t ^ 2 * asymptoticLogDeriv v D k β lam xc3 t + 2 * k * u * δ =
      -k * η ^ 2 - (3 / 2 : ℝ) * η +
        (-2 * (β * v * D) * (2 * xc3 * u + (β * v * D) * u ^ 2) * η -
          2 * (β * v * D) * (xc3 + (β * v * D) * u) * η ^ 2) /
          ((xc3 + (β * v * D) * u) * (xc3 + (β * v * D) * t)) := by
  set a := β * v * D
  have h2kuδ : 2 * k * u * δ = 2 * k * u * η + (3 / 2 : ℝ) * u + 2 * a * u ^ 2 / (xc3 + a * u) := by
    have hδ : δ = η + 3 / (4 * k) + a * u / (k * (xc3 + a * u)) := by linarith
    rw [hδ]; field_simp [hk, hden1]; ring
  have hrob_diff : 2 * a * u ^ 2 / (xc3 + a * u) - 2 * a * t ^ 2 / (xc3 + a * t) =
      (-2 * a * (2 * xc3 * u + a * u ^ 2) * η - 2 * a * (xc3 + a * u) * η ^ 2) /
        ((xc3 + a * u) * (xc3 + a * t)) := by
    rw [div_sub_div _ _ hden1 hden2]; congr 1; rw [ht_eq]; ring
  rw [mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht, hlam_sq, h2kuδ]
  have hpoly : -k * t ^ 2 - (3 / 2 : ℝ) * t + k * u ^ 2 + (2 * k * u * η + (3 / 2 : ℝ) * u) =
      -k * η ^ 2 - (3 / 2 : ℝ) * η := by
    rw [ht_eq]; ring
  linarith [hrob_diff, hpoly]

private lemma sq_mul_logDeriv_near_bound {v D k β lam xc3 u δ t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hxc3 : 0 < xc3)
    (hu_eq : u = (Real.sqrt k)⁻¹ * lam)
    (hu_lo : max 1 (6 / k) ≤ u) (hδ : |δ| ≤ 1 / k)
    (ht_def : t = u - 3 / (4 * k) - (β * v * D) * u / (k * (xc3 + (β * v * D) * u)) + δ) :
    0 < t ∧
      |t ^ 2 * asymptoticLogDeriv v D k β lam xc3 t + 2 * k * u * δ| ≤
        539 / (16 * k) + 121 / (4 * k ^ 2) := by
  set a := β * v * D
  have ha : 0 < a := by positivity
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu_lo
  have hu_pos : 0 < u := by linarith only [hu1]
  have hu6 : 6 / k ≤ u := le_trans (le_max_right _ _) hu_lo
  have hd_lt : a * u / (xc3 + a * u) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set η : ℝ := δ - 3 / (4 * k) - a * u / (k * (xc3 + a * u))
  have hη_bd : |η| ≤ 11 / (4 * k) := by
    have hδ_raw := abs_le.mp hδ
    have hfrac_lo : 0 ≤ a * u / (k * (xc3 + a * u)) := by positivity
    have hfrac_hi : a * u / (k * (xc3 + a * u)) ≤ 1 / k := by
      have hrew : a * u / (k * (xc3 + a * u)) = (a * u / (xc3 + a * u)) / k := by
        field_simp [hk.ne', (by positivity : xc3 + a * u ≠ 0)]
      rw [hrew]
      exact div_le_div_of_nonneg_right hd_lt.le hk.le
    have hsum_k : 1 / k + 3 / (4 * k) + 1 / k = 11 / (4 * k) := by field_simp [hk.ne']; ring
    rw [abs_le]; dsimp [η]
    refine ⟨by linarith only [hδ_raw.1, hfrac_hi, hsum_k], ?_⟩
    calc δ - 3 / (4 * k) - a * u / (k * (xc3 + a * u))
        ≤ 1 / k - 0 - 0 := sub_le_sub (sub_le_sub hδ_raw.2 (by positivity)) hfrac_lo
      _ ≤ 1 / k + 3 / (4 * k) + 1 / k := by
          linarith [show (0 : ℝ) < 3 / (4 * k) by positivity, show (0 : ℝ) < 1 / k by positivity]
      _ = 11 / (4 * k) := hsum_k
  have hη_abs := abs_le.mp hη_bd
  have ht_eq : t = u + η := by rw [ht_def]; dsimp [η, a]; ring
  have h11_le : 11 / (4 * k) ≤ u / 2 := by
    have h1 : 11 / (4 * k) ≤ 3 / k := by
      rw [div_le_div_iff₀ (by positivity) hk]; linarith
    have h36 : 3 / k = (6 / k) / 2 := by ring
    linarith only [h1, hu6, h36]
  have ht_lo : u / 2 ≤ t := by rw [ht_eq]; linarith only [hη_abs.1, h11_le]
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  refine ⟨ht_pos, ?_⟩
  have hlam_sq : lam ^ 2 = k * u ^ 2 := by
    rw [hu_eq, mul_pow, inv_pow, Real.sq_sqrt hk.le]; field_simp [hk.ne']
  have hden1 : xc3 + a * u ≠ 0 := by positivity
  have hden2 : xc3 + a * t ≠ 0 := by positivity
  have hexact := sq_mul_logDeriv_near_eq (v := v) (D := D) (k := k) (β := β) (lam := lam)
    (xc3 := xc3) (u := u) (δ := δ) (t := t) (η := η) hk.ne' ht_pos.ne' hlam_sq hden1 hden2
    rfl ht_eq
  have hden_pos : 0 < (xc3 + a * u) * (xc3 + a * t) := by positivity
  have hrob_c1 : 2 * a * (2 * xc3 * u + a * u ^ 2) / ((xc3 + a * u) * (xc3 + a * t)) ≤ 8 := by
    rw [div_le_iff₀ hden_pos]
    have hsub : 2 * xc3 * u + a * u ^ 2 ≤ 2 * u * (xc3 + a * u) := by
      have hau2 : a * u ^ 2 ≤ 2 * a * u ^ 2 := by
        have : 0 ≤ a * u ^ 2 := by positivity
        linarith only [this]
      linarith only [hau2, show 2 * u * (xc3 + a * u) = 2 * xc3 * u + 2 * a * u ^ 2 by ring]
    have hden_t : a * (u / 2) ≤ xc3 + a * t := by
      have hmul := mul_le_mul_of_nonneg_left ht_lo ha.le
      linarith only [hxc3, hmul]
    calc 2 * a * (2 * xc3 * u + a * u ^ 2)
        ≤ 2 * a * (2 * u * (xc3 + a * u)) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 8 * (xc3 + a * u) * (a * (u / 2)) := by ring
      _ ≤ 8 * ((xc3 + a * u) * (xc3 + a * t)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hden_t (by positivity)) (by norm_num)
  have hrob_c2 : 2 * a * (xc3 + a * u) / ((xc3 + a * u) * (xc3 + a * t)) ≤ 4 := by
    rw [div_le_iff₀ hden_pos]
    have hden_t : a / 2 ≤ xc3 + a * t := by
      have hu_half : 1 / 2 ≤ u / 2 := by linarith only [hu1]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hu_half ht_lo) ha.le
      linarith only [hxc3, hmul, show a * (1 / 2) = a / 2 by ring]
    calc 2 * a * (xc3 + a * u) = 4 * (xc3 + a * u) * (a / 2) := by ring
      _ ≤ 4 * ((xc3 + a * u) * (xc3 + a * t)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hden_t (by positivity)) (by norm_num)
  have hrob_bd :
      |(-2 * a * (2 * xc3 * u + a * u ^ 2) * η - 2 * a * (xc3 + a * u) * η ^ 2) /
          ((xc3 + a * u) * (xc3 + a * t))| ≤
        8 * |η| + 4 * η ^ 2 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hpos1 : 0 < 2 * a * (2 * xc3 * u + a * u ^ 2) :=
      mul_pos (mul_pos two_pos ha)
        (add_pos_of_pos_of_nonneg (mul_pos (mul_pos two_pos hxc3) hu_pos)
          (mul_nonneg ha.le (sq_nonneg u)))
    have hpos2 : 0 < 2 * a * (xc3 + a * u) :=
      mul_pos (mul_pos two_pos ha)
        (add_pos_of_pos_of_nonneg hxc3 (mul_nonneg ha.le hu_pos.le))
    have htri : |-2 * a * (2 * xc3 * u + a * u ^ 2) * η - 2 * a * (xc3 + a * u) * η ^ 2| ≤
        2 * a * (2 * xc3 * u + a * u ^ 2) * |η| + 2 * a * (xc3 + a * u) * η ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, show -2 * a * (2 * xc3 * u + a * u ^ 2) =
            -(2 * a * (2 * xc3 * u + a * u ^ 2)) by ring, abs_neg, abs_of_pos hpos1]
      · rw [abs_mul, abs_of_pos hpos2, abs_of_nonneg (sq_nonneg η)]
    have hc1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden_pos).mp hrob_c1) (abs_nonneg η)
    have hc2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden_pos).mp hrob_c2) (sq_nonneg η)
    linarith only [htri, hc1, hc2,
      show 8 * ((xc3 + a * u) * (xc3 + a * t)) * |η| + 4 * ((xc3 + a * u) * (xc3 + a * t)) * η ^ 2 =
        (8 * |η| + 4 * η ^ 2) * ((xc3 + a * u) * (xc3 + a * t)) by ring]
  have hη_sq : η ^ 2 ≤ (11 / (4 * k)) ^ 2 := by
    rw [← sq_abs η]
    exact sq_le_sq' (by linarith [abs_nonneg η, show (0 : ℝ) < 11 / (4 * k) by positivity]) hη_bd
  have htri_all :
      |-k * η ^ 2 - (3 / 2 : ℝ) * η +
          (-2 * a * (2 * xc3 * u + a * u ^ 2) * η - 2 * a * (xc3 + a * u) * η ^ 2) /
            ((xc3 + a * u) * (xc3 + a * t))| ≤
        k * η ^ 2 + (3 / 2 : ℝ) * |η| + (8 * |η| + 4 * η ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hrob_bd)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [show -k * η ^ 2 = -(k * η ^ 2) by ring, abs_neg, abs_mul, abs_of_pos hk,
        abs_of_nonneg (sq_nonneg η)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hpoly : k * η ^ 2 + (3 / 2 : ℝ) * |η| + (8 * |η| + 4 * η ^ 2) ≤
      539 / (16 * k) + 121 / (4 * k ^ 2) := by
    have hk_sq : k * η ^ 2 ≤ k * (11 / (4 * k)) ^ 2 := mul_le_mul_of_nonneg_left hη_sq hk.le
    have h4_sq : 4 * η ^ 2 ≤ 4 * (11 / (4 * k)) ^ 2 := mul_le_mul_of_nonneg_left hη_sq (by norm_num)
    have halg : k * (11 / (4 * k)) ^ 2 + (3 / 2 : ℝ) * (11 / (4 * k)) +
        (8 * (11 / (4 * k)) + 4 * (11 / (4 * k)) ^ 2) = 539 / (16 * k) + 121 / (4 * k ^ 2) := by
      field_simp [hk.ne']; ring
    linarith only [hk_sq, h4_sq, hη_bd, halg]
  rw [hexact]; exact htri_all.trans hpoly

/-- General unconditional asymptotic expansion of the zero-lifetime approximate peak time `t₀`
for arbitrary depth `x_{c3} > 0` as `λ → ∞`. -/
theorem zeroLifetimeApproxPeakTime_asymp_general {v D k β : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) :
    ∃ (C : ℝ) (Λ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧
      ∀ lam xc3 : ℝ, 0 < xc3 → Λ₀ ≤ lam →
        |zeroLifetimeApproxPeakTime v D k β lam xc3 -
          (k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k) -
            (β * v * D * lam * k ^ (-(3 / 2 : ℝ))) /
              (xc3 + β * v * D * k ^ (-(1 / 2 : ℝ)) * lam))| ≤ C / lam := by
  let M₀ : ℝ := 539 / (16 * k) + 121 / (4 * k ^ 2)
  let C : ℝ := (M₀ + 1) / (2 * Real.sqrt k)
  let Λ₀ : ℝ := max (Real.sqrt k * max 1 (6 / k)) (C * k)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hΛ₀ : 0 < Λ₀ := by dsimp [Λ₀]; positivity
  refine ⟨C, Λ₀, hC, hΛ₀, fun lam xc3 hxc3 hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  have hu_lo : max 1 (6 / k) ≤ (Real.sqrt k)⁻¹ * lam := by
    have h1 : Real.sqrt k * max 1 (6 / k) ≤ lam := le_trans (le_max_left _ _) hlam
    rwa [← div_eq_inv_mul, le_div_iff₀ hsk, mul_comm]
  have hC_lam : C / lam ≤ 1 / k := by
    have h1 : C * k ≤ lam := le_trans (le_max_right _ _) hlam
    rw [div_le_div_iff₀ hlam_pos hk, one_mul]; exact h1
  set u := (Real.sqrt k)⁻¹ * lam
  set a := β * v * D
  set t_star := u - 3 / (4 * k) - a * u / (k * (xc3 + a * u))
  have ht_star_eq : t_star = k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k) -
      (β * v * D * lam * k ^ (-(3 / 2 : ℝ))) /
        (xc3 + β * v * D * k ^ (-(1 / 2 : ℝ)) * lam) := by
    rw [rpow_neg_half_eq hk, rpow_neg_three_halves_eq hk]
    have hden1 : xc3 + a * u ≠ 0 := by positivity
    dsimp [t_star, a, u]
    field_simp [hk.ne', hsk.ne', hden1]
  rw [← ht_star_eq]
  have hlo := sq_mul_logDeriv_near_bound (v := v) (D := D) (k := k) (β := β) (lam := lam)
    (xc3 := xc3) (u := u) (δ := -(C / lam)) (t := t_star + -(C / lam))
    hv hD hk hβ hxc3 rfl hu_lo (by rw [abs_neg, abs_of_pos (by positivity)]; exact hC_lam) rfl
  have hhi := sq_mul_logDeriv_near_bound (v := v) (D := D) (k := k) (β := β) (lam := lam)
    (xc3 := xc3) (u := u) (δ := C / lam) (t := t_star + C / lam)
    hv hD hk hβ hxc3 rfl hu_lo (by rw [abs_of_pos (by positivity)]; exact hC_lam) rfl
  have hstep : 2 * k * u * (C / lam) = M₀ + 1 := by
    dsimp [u, C]
    field_simp [hsk.ne', hlam_pos.ne']
    rw [Real.sq_sqrt hk.le]
  have hP_lo : 0 < asymptoticLogDeriv v D k β lam xc3 (t_star + -(C / lam)) := by
    have hq_lo : 1 ≤ (t_star + -(C / lam)) ^ 2 *
        asymptoticLogDeriv v D k β lam xc3 (t_star + -(C / lam)) := by
      have habs := (abs_le.mp hlo.2).1
      have hneg_step : 2 * k * u * -(C / lam) = -(M₀ + 1) := by linarith only [hstep]
      dsimp [M₀] at hneg_step
      linarith only [habs, hneg_step]
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hq_lo) (sq_nonneg _)
  have hP_hi : asymptoticLogDeriv v D k β lam xc3 (t_star + C / lam) < 0 := by
    have hq_hi : (t_star + C / lam) ^ 2 *
        asymptoticLogDeriv v D k β lam xc3 (t_star + C / lam) ≤ -1 := by
      have habs := (abs_le.mp hhi.2).2
      have hpos_step : 2 * k * u * (C / lam) = M₀ + 1 := hstep
      dsimp [M₀] at hpos_step
      linarith only [habs, hpos_step]
    exact neg_of_mul_neg_right (lt_of_le_of_lt hq_hi (by norm_num)) (sq_nonneg _)
  have ht_gt := lt_zeroLifetimeApproxPeakTime_of_pos hv hD hk hβ hlam_pos hxc3 hP_lo
  have ht_lt := zeroLifetimeApproxPeakTime_lt_of_neg hv hD hk hβ hlam_pos hxc3 hhi.1 hP_hi
  exact abs_le.mpr ⟨by linarith only [ht_gt], by linarith only [ht_lt]⟩

/-- Paper asymptotic expansion of `zeroLifetimeApproxPeakTime` under depth control
`|x_{c3} - √(v D) λ| ≤ M` as `λ → ∞`. -/
theorem zeroLifetimeApproxPeakTime_asymp {v D k β M : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hM : 0 ≤ M) :
    ∃ (C : ℝ) (Λ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧
      ∀ lam xc3 : ℝ, 0 < xc3 → |xc3 - Real.sqrt (v * D) * lam| ≤ M → Λ₀ ≤ lam →
        |zeroLifetimeApproxPeakTime v D k β lam xc3 -
          (k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
            Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k)| ≤ C / lam := by
  obtain ⟨C₀, Λ₀, hC₀, hΛ₀, hgen⟩ := zeroLifetimeApproxPeakTime_asymp_general hv hD hk hβ
  let C : ℝ := C₀ + M / (k * Real.sqrt (v * D))
  refine ⟨C, Λ₀, by dsimp [C]; positivity, hΛ₀, fun lam xc3 hxc3 hdepth hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  have h1 := hgen lam xc3 hxc3 hlam
  set a := β * v * D
  set s := (Real.sqrt k)⁻¹
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsvd : 0 < Real.sqrt (v * D) := Real.sqrt_pos.mpr (by positivity)
  set approx₁ := k ^ (-(1 / 2 : ℝ)) * lam - 3 / (4 * k) -
    (β * v * D * lam * k ^ (-(3 / 2 : ℝ))) / (xc3 + β * v * D * k ^ (-(1 / 2 : ℝ)) * lam)
  set approx₂ := k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
    Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k
  have hdiff_eq : approx₁ - approx₂ =
      (a * s * lam * (xc3 - Real.sqrt (v * D) * lam)) /
        (k * (Real.sqrt (v * D) * lam + a * s * lam) * (xc3 + a * s * lam)) := by
    dsimp [approx₁, approx₂]
    rw [rpow_neg_half_eq hk, rpow_neg_three_halves_eq hk]
    have hden1 : xc3 + a * s * lam ≠ 0 := by dsimp [a, s]; positivity
    have hden2 : Real.sqrt k + β * Real.sqrt (v * D) ≠ 0 := by positivity
    have hden3 : Real.sqrt (v * D) * lam + a * s * lam ≠ 0 := by dsimp [a, s]; positivity
    have hsqvd : Real.sqrt (v * D) ^ 2 = v * D := Real.sq_sqrt (by positivity)
    have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    dsimp [a, s]
    field_simp [hk.ne', hsk.ne', hden1, hden2, hden3]
    generalize Real.sqrt k = q at hsqk ⊢
    generalize Real.sqrt (v * D) = r at hsqvd ⊢
    linear_combination (lam * q ^ 2 * β ^ 2 * v * D * 4 + q ^ 3 * xc3 * β * 4) * hsqvd
  have h2 : |approx₁ - approx₂| ≤ M / (k * Real.sqrt (v * D)) / lam := by
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hnum_pos : 0 < a * s * lam := by positivity
    have hden_pos : 0 < k * (Real.sqrt (v * D) * lam + a * s * lam) * (xc3 + a * s * lam) := by
      positivity
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hnum_pos, abs_of_pos hden_pos]
    have hden_ge : k * (Real.sqrt (v * D) * lam) * (a * s * lam) ≤
        k * (Real.sqrt (v * D) * lam + a * s * lam) * (xc3 + a * s * lam) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hk.le) ?_ (by positivity) (by positivity)
      · linarith [show 0 < a * s * lam by positivity]
      · linarith
    calc a * s * lam * |xc3 - Real.sqrt (v * D) * lam| /
          (k * (Real.sqrt (v * D) * lam + a * s * lam) * (xc3 + a * s * lam))
        ≤ (a * s * lam * M) / (k * (Real.sqrt (v * D) * lam) * (a * s * lam)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdepth (by positivity))
            (by positivity) hden_ge
      _ = M / (k * Real.sqrt (v * D)) / lam := by
          field_simp [hk.ne', hsvd.ne', hlam_pos.ne', ha_pos.ne', hs_pos.ne']
  calc |zeroLifetimeApproxPeakTime v D k β lam xc3 - approx₂|
      ≤ |zeroLifetimeApproxPeakTime v D k β lam xc3 - approx₁| + |approx₁ - approx₂| :=
        abs_sub_le _ _ _
    _ ≤ C₀ / lam + M / (k * Real.sqrt (v * D)) / lam := add_le_add h1 h2
    _ = C / lam := by dsimp [C]; ring

/-- Bounded-horizontal corollary: when `(x_d 0 - x_c 0)² + (x_d 1 - x_c 1)² +
(x_s 0 - x_c 0)² + (x_s 1 - x_c 1)² ≤ R²`, the depth control condition `|x_{c3} - √(v D) λ| ≤ M`
holds automatically for large `λ`, yielding the asymptotic peak-time expansion. -/
theorem zeroLifetimeApproxPeakTime_asymp_of_horiz_bound {v D k β R : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ (C : ℝ) (Λ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧
      ∀ xd xs xc : EuclideanSpace ℝ (Fin 3),
        xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        (xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 + (xs 0 - xc 0) ^ 2 + (xs 1 - xc 1) ^ 2 ≤ R ^ 2 →
        Λ₀ ≤ distParam v D xd xs xc →
        |zeroLifetimeApproxPeakTime v D k β (distParam v D xd xs xc) (xc 2) -
          (k ^ (-(1 / 2 : ℝ)) * distParam v D xd xs xc - 7 / (4 * k) +
            Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k)| ≤
          C / distParam v D xd xs xc := by
  let M : ℝ := R ^ 2 / (2 * Real.sqrt (v * D))
  have hM : 0 ≤ M := div_nonneg (pow_nonneg hR 2) (by positivity)
  obtain ⟨C, Λ₁, hC, hΛ₁, hasymp⟩ := zeroLifetimeApproxPeakTime_asymp hv hD hk hβ hM
  refine ⟨C, max 1 Λ₁, hC, by positivity, fun xd xs xc hxd hxs hxc hhoriz hΛ ↦ ?_⟩
  set lam := distParam v D xd xs xc
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hΛ
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hdiff := mul_distParam_sq_sub_xc_two_sq hv hD hxd hxs xc
  have hle : xc 2 ≤ Real.sqrt (v * D) * lam := xc_two_le_sqrt_mul_distParam hv hD hxd hxs xc
  have hsq_eq : (Real.sqrt (v * D) * lam - xc 2) * (Real.sqrt (v * D) * lam + xc 2) =
      v * D * lam ^ 2 - (xc 2) ^ 2 := by
    calc (Real.sqrt (v * D) * lam - xc 2) * (Real.sqrt (v * D) * lam + xc 2)
        = Real.sqrt (v * D) ^ 2 * lam ^ 2 - (xc 2) ^ 2 := by ring
      _ = v * D * lam ^ 2 - (xc 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hsum_ge : Real.sqrt (v * D) ≤ Real.sqrt (v * D) * lam + xc 2 := by
    linarith [le_mul_of_one_le_right (Real.sqrt_nonneg (v * D)) hlam1]
  have hdepth : |xc 2 - Real.sqrt (v * D) * lam| ≤ M := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hprod_le : (Real.sqrt (v * D) * lam - xc 2) * Real.sqrt (v * D) ≤ R ^ 2 / 2 := by
      linarith [mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hle)]
    exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hprod_le).trans_eq
      (by dsimp [M]; ring)
  exact hasymp lam (xc 2) hxc2 hdepth (le_trans (le_max_right _ _) hΛ)

/-- Quantitative failure of the depth-controlled expansion when `v = D = k = β = 1` and `x_{c3} = 1`
is held fixed for `λ ≥ 11`: the discrepancy from `k^{-1/2} λ - 7 / (4 k) + √k / (√k + β √(v D)) / k`
is strictly greater than `1 / 4`. -/
theorem zeroLifetimeApproxPeakTime_asymp_fixed_depth_gap {lam : ℝ} (hlam : 11 ≤ lam) :
    (1 / 4 : ℝ) < |zeroLifetimeApproxPeakTime 1 1 1 1 lam 1 -
      ((1 : ℝ) ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * 1) +
        Real.sqrt 1 / (Real.sqrt 1 + 1 * Real.sqrt (1 * 1)) / 1)| := by
  have hform : (1 : ℝ) ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * 1) +
      Real.sqrt 1 / (Real.sqrt 1 + 1 * Real.sqrt (1 * 1)) / 1 = lam - 5 / 4 := by norm_num; ring
  rw [hform]
  set t1 : ℝ := lam - 3 / 2
  have ht1_pos : 0 < t1 := by dsimp [t1]; linarith
  have hQ : t1 ^ 2 * asymptoticLogDeriv 1 1 1 1 lam 1 t1 < 0 := by
    rw [mul_sq_asymptoticLogDeriv_eq 1 1 1 1 lam 1 ht1_pos.ne']
    have hpoly : -1 * t1 ^ 2 - (3 / 2 : ℝ) * t1 + lam ^ 2 -
        2 * (1 * 1 * 1) * t1 ^ 2 / (1 + 1 * 1 * 1 * t1) =
        (-lam ^ 2 / 2 + 21 * lam / 4 - 9 / 2) / (lam - 1 / 2) := by
      rw [eq_div_iff (by linarith : lam - 1 / 2 ≠ 0)]
      have hmul : (2 * (1 * 1 * 1) * t1 ^ 2 / (1 + 1 * 1 * 1 * t1)) * (lam - 1 / 2) =
          2 * t1 ^ 2 := by
        have heq : 1 + 1 * 1 * 1 * t1 = lam - 1 / 2 := by dsimp [t1]; ring
        rw [heq]; field_simp [(by linarith : lam - 1 / 2 ≠ 0)]; exact div_self (by linarith)
      calc (-1 * t1 ^ 2 - (3 / 2 : ℝ) * t1 + lam ^ 2 -
              2 * (1 * 1 * 1) * t1 ^ 2 / (1 + 1 * 1 * 1 * t1)) * (lam - 1 / 2)
          = (-1 * t1 ^ 2 - (3 / 2 : ℝ) * t1 + lam ^ 2) * (lam - 1 / 2) -
              (2 * (1 * 1 * 1) * t1 ^ 2 / (1 + 1 * 1 * 1 * t1)) * (lam - 1 / 2) := by ring
        _ = (-1 * t1 ^ 2 - (3 / 2 : ℝ) * t1 + lam ^ 2) * (lam - 1 / 2) - 2 * t1 ^ 2 := by
            rw [hmul]
        _ = -lam ^ 2 / 2 + 21 * lam / 4 - 9 / 2 := by dsimp [t1]; ring
    rw [hpoly]
    exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have ht₀_lt := zeroLifetimeApproxPeakTime_lt_of_neg one_pos one_pos one_pos one_pos
    (by linarith) one_pos ht1_pos (neg_of_mul_neg_right hQ (sq_nonneg t1))
  have hlt : (1 / 4 : ℝ) < (lam - 5 / 4) - zeroLifetimeApproxPeakTime 1 1 1 1 lam 1 := by
    dsimp [t1] at ht₀_lt; linarith
  exact lt_of_lt_of_le hlt (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Counterexample showing that the asymptotic peak-time expansion fails without depth control:
fixing `x_c = (0, 0, 1)` (`x_{c3} = 1`) and taking `x_d = x_s = (L, 0, 0)` with `L → ∞` sends
`λ → ∞` while the error remains bounded away from `0` (exceeding `1 / 4 > C / λ`). -/
theorem zeroLifetimeApproxPeakTime_asymp_counterexample_fixed_depth :
    ∀ C Λ₀ : ℝ, ∃ xd xs xc : EuclideanSpace ℝ (Fin 3),
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧ xc 2 = 1 ∧
      Λ₀ ≤ distParam 1 1 xd xs xc ∧
      C / distParam 1 1 xd xs xc < |zeroLifetimeApproxPeakTime 1 1 1 1 (distParam 1 1 xd xs xc)
          (xc 2) -
        ((1 : ℝ) ^ (-(1 / 2 : ℝ)) * distParam 1 1 xd xs xc - 7 / (4 * 1) +
          Real.sqrt 1 / (Real.sqrt 1 + 1 * Real.sqrt (1 * 1)) / 1)| := by
  intro C Λ₀
  let L : ℝ := max (max Λ₀ (4 * C)) 11 + 1
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hL_ge : (11 : ℝ) ≤ L := by
    have := le_max_right (max Λ₀ (4 * C)) 11; dsimp [L]; linarith
  have hlam_gt : L < distParam 1 1 xd xs xc := by
    have hsq : L ^ 2 < (distParam 1 1 xd xs xc) ^ 2 := by
      rw [distParam_sq one_pos one_pos, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [xd, xc, sq_abs]
    nlinarith [distParam_nonneg 1 1 xd xs xc]
  refine ⟨xd, xs, xc, by simp [mem_boundaryPlane_iff, xd], by simp [mem_boundaryPlane_iff, xs],
    by simp [xc], by simp [xc], ?_, ?_⟩
  · have := le_trans (le_max_left Λ₀ (4 * C)) (le_max_left _ 11); dsimp [L] at *; linarith
  rw [show xc 2 = 1 by simp [xc]]
  have hC_lt : C / distParam 1 1 xd xs xc < 1 / 4 := by
    have := le_trans (le_max_right Λ₀ (4 * C)) (le_max_left _ 11)
    rw [div_lt_iff₀ (by linarith)]; dsimp [L] at *; linarith
  exact hC_lt.trans (zeroLifetimeApproxPeakTime_asymp_fixed_depth_gap (by linarith))

end Papers.arxiv_2502_01037
