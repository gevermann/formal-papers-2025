module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.SingleNeuronAsymptotics
public import Papers.arxiv_2508_17323.GlobalExpansion
public import Papers.arxiv_2508_17323.GradientDynamics

import Mathlib.Analysis.Complex.RealDeriv

/-!
# Frequency Principle Analysis on $\mathbb{S}^2$ with Fixed Polar-Aligned Directions

Formalizes polar-aligned modal error evolution, zero-feedback FP failure (Theorem 3.1,
`\label{thm:fp-fails-zeroD-new}`), active-hemisphere gradient vanishing (Remark 2), refutations
and sharp characterizations for Theorem 3.2 (`\label{thm:FPviolationSphere}`) and
Theorem 3.3 (`\label{thm:FPholdSphere}`), $O(\ell^{-2})$ decay versus exponential rates
(Remark 3), and joint non-vacuity witnesses on $h(\tau, \phi) = \cos\tau$ from Section 3.3 of
`arXiv:2508.17323v1` (*Is the Frequency Principle always valid?* by Qijia Zhai). All proofs rely
only on standard Lean axioms.

## Main declarations

* **Modal evolution**: `polarHarmonicCoeffReal_polarError_northPole`,
  `polarHarmonicCoeffReal_polarError_rate_northPole`,
  `hasDerivAt_polarHarmonicCoeffReal_polarError_northPole`.
* **Zero-feedback failure & active-hemisphere vanishing**: `fixedPolarModeCoeff_eq_zero_of_sum_eq`,
  `violatesFP_fixedPolarModeCoeff_of_sum_eq`,
  `deriv_sphereL2Loss_weight_eq_zero_of_eqOn_activeHemisphere`,
  `fixedPolarModeCoeff_eq_zero_of_eqOn_upperHemisphere`.
* **Below-critical regime errata & partial violations**: `not_forall_reluHarmonicCoeff_pos`,
  `reluHarmonicCoeff_four_lt_zero`, `fixedPolarModeCoeff_tendsto_zero_of_lt`,
  `violatesFP_fixedPolar_zero_one`, `violatesFP_fixedPolar_two_mul_add_three`,
  `not_violatesFP_fixedPolar_zero_two`, `not_violatesFP_fixedPolar_two_four`,
  `not_forall_violatesFP_fixedPolar_of_sum_lt`, `adheresFPSigned_fixedPolar_of_sum_lt_iff`,
  `not_adheresFPSigned_fixedPolar_of_sum_lt`.
* **Above-critical regime errata & sharp iff**: `not_adheresFPMagnitude_fixedPolar_zero_one`,
  `not_adheresFPMagnitude_fixedPolar_three_four`, `not_adheresFPSigned_fixedPolar_two_four`,
  `neg_fixedPolarModeCoeff_four_pos_of_gt`, `not_forall_adheresFPMagnitude_fixedPolar`,
  `not_forall_adheresFPSigned_fixedPolar`, `adheresFPMagnitude_fixedPolar_iff`,
  `adheresFPSigned_fixedPolar_iff`, `adheresFPMagnitude_fixedPolar_even_of_two_le`,
  `adheresFPSigned_fixedPolar_four_mul_add_two`.
* **Asymptotics & non-vacuity**: `abs_fixedPolarModeCoeff_le`, `isBigO_fixedPolarModeCoeff`,
  `not_isBigO_fixedPolarModeCoeff_exp`, `hemisphereTargetMoment_cos`,
  `fixedPolar_nonvacuity_cos`, `fixedPolar_gradientFlow_nonvacuity_cos`.

## Source correspondence

* Section 3.3 (`\label{Sec:ImplicationsFP}`): `\eqref{eq:DupdateNew}`, `\eqref{D_ellfixed}`,
  Theorem 3.1 (`\label{thm:fp-fails-zeroD-new}`), Remark 2, Theorem 3.2
  (`\label{thm:FPviolationSphere}`), Theorem 3.3 (`\label{thm:FPholdSphere}`), and Remark 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open Asymptotics Filter MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Polar-Aligned Fixed-Weight Modal Evolution -/

private lemma reluHarmonicCoeff_mul_wignerZonal_northPole (ℓ : ℕ) (j : ℤ) :
    (reluHarmonicCoeff ℓ : ℂ) * wignerZonal ℓ j northPole =
      if j = 0 then (reluHarmonicCoeff ℓ : ℂ) else 0 := by
  let a1 : Fin 1 → ℝ := fun _ ↦ 1
  have h1 := polarHarmonicCoeffReal_shallowReluPolar a1 (fun _ ↦ northPole) ℓ j
  have h2 := polarHarmonicCoeffReal_shallowReluPolar_northPole a1 ℓ j
  have hsum : (∑ _i : Fin 1, a1 _i) = 1 := by simp [a1]
  rw [hsum, one_mul] at h2
  simp only [a1, one_mul, norm_northPole, mul_one, Finset.univ_unique,
    Finset.sum_singleton] at h1
  exact h1.symm.trans h2

/-- Modal error coefficient of a polar-aligned shallow ReLU network:
`polarHarmonicCoeffReal (polarError a (fun _ ↦ northPole) h) ℓ j` equals
`(∑ i, a i) * c_ℓ * δ_{j, 0} - ĥ_{ℓ, j}`. -/
theorem polarHarmonicCoeffReal_polarError_northPole {m : ℕ} (a : Fin m → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal (polarError a (fun _ ↦ northPole) h) ℓ j =
      (if j = 0 then (((∑ i : Fin m, a i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) else 0) -
        polarHarmonicCoeffReal h ℓ j := by
  rw [polarHarmonicCoeffReal_polarError a (fun _ ↦ northPole) hh ℓ j]
  congr 1
  have hterm : ∀ i : Fin m,
      ((a i * ‖northPole‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j northPole =
        (a i : ℂ) * (if j = 0 then (reluHarmonicCoeff ℓ : ℂ) else 0) := fun i ↦ by
    rw [norm_northPole, mul_one, Complex.ofReal_mul, mul_assoc,
      reluHarmonicCoeff_mul_wignerZonal_northPole]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hj : j = 0 <;> simp [hj, Complex.ofReal_mul]

/-- Polar-aligned error-rate modal expansion: the spherical harmonic coefficient of
`-\sum_{i=1}^m ((2\pi/3) \sum_k a_k - C(h)) \mathrm{ReLU}(\cos\tau)` equals `-D_ℓ` for `j = 0`
and `0` for `j ≠ 0`. -/
theorem polarHarmonicCoeffReal_polarError_rate_northPole {m : ℕ} (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal
        (fun τ _ ↦ -∑ _i : Fin m,
          ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) *
            Real.relu (Real.cos τ)) ℓ j =
      if j = 0 then -(fixedPolarModeCoeff a h ℓ : ℂ) else 0 := by
  have hfun : (fun (τ : ℝ) (_ : ℝ) ↦ -∑ _i : Fin m,
        ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) *
          Real.relu (Real.cos τ)) =
      fun τ _ ↦ (-((m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h))) *
        Real.relu (Real.cos τ) := by
    ext τ φ; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hfun, polarHarmonicCoeffReal_const_mul, polarHarmonicCoeffReal_relu_cos]
  by_cases hj : j = 0 <;> simp [hj, fixedPolarModeCoeff_apply, mul_assoc]

/-- Time derivative of the modal error coefficient under polar-aligned outer-weight gradient flow:
`d/dt (D̂_{ℓ, j}) = -D_ℓ δ_{j, 0}`. -/
theorem hasDerivAt_polarHarmonicCoeffReal_polarError_northPole {m : ℕ} {a : ℝ → Fin m → ℝ}
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h)) {t : ℝ}
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-((2 * π / 3) * (∑ k : Fin m, a t k) - hemisphereTargetMoment h)) t)
    (ℓ : ℕ) (j : ℤ) :
    HasDerivAt (fun s ↦ polarHarmonicCoeffReal (polarError (a s) (fun _ ↦ northPole) h) ℓ j)
      (if j = 0 then -(fixedPolarModeCoeff (a t) h ℓ : ℂ) else 0) t := by
  have heq : (fun s ↦ polarHarmonicCoeffReal (polarError (a s) (fun _ ↦ northPole) h) ℓ j) =
      fun s ↦
        (if j = 0 then (((∑ i : Fin m, a s i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) else 0) -
          polarHarmonicCoeffReal h ℓ j :=
    funext fun s ↦ polarHarmonicCoeffReal_polarError_northPole (a s) hh ℓ j
  rw [heq]
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin m, a s i)
        (-((m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a t k) - hemisphereTargetMoment h))) t := by
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ha i).congr_deriv ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hprod : HasDerivAt (fun s ↦ (∑ i : Fin m, a s i) * reluHarmonicCoeff ℓ)
        (-fixedPolarModeCoeff (a t) h ℓ) t :=
      (hsum.mul_const (reluHarmonicCoeff ℓ)).congr_deriv (by rw [fixedPolarModeCoeff_apply]; ring)
    exact (hprod.ofReal_comp.sub_const (polarHarmonicCoeffReal h ℓ 0)).congr_deriv (by simp)
  · simp only [hj, ↓reduceIte, zero_sub]
    exact hasDerivAt_const t (-polarHarmonicCoeffReal h ℓ j)

/-! ### 2. Theorem 3.1 (Zero-Feedback Failure) and Remark 2 (Active-Hemisphere Vanishing) -/

/-- Vanishing of `fixedPolarModeCoeff` at the critical outer-weight sum
`\sum_k a_k = \frac{3}{2\pi} C(h)`. -/
theorem fixedPolarModeCoeff_eq_zero_of_sum_eq {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hsum : ∑ k : Fin m, a k = (3 / (2 * π)) * hemisphereTargetMoment h) (ℓ : ℕ) :
    fixedPolarModeCoeff a h ℓ = 0 := by
  have hzero : (2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h = 0 := by
    rw [hsum]; field_simp [Real.two_pi_pos.ne']; ring
  rw [fixedPolarModeCoeff_apply, hzero, mul_zero, zero_mul]

/-- Theorem 3.1: when `\sum_k a_k = \frac{3}{2\pi} C(h)`, every modal evolution rate vanishes and
the Frequency Principle is violated across all degree pairs `ℓ₁ < ℓ₂`. -/
theorem violatesFP_fixedPolarModeCoeff_of_sum_eq {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hsum : ∑ k : Fin m, a k = (3 / (2 * π)) * hemisphereTargetMoment h)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) :
    ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ := by
  rw [violatesFP_iff]
  exact ⟨hℓ, by simp only [↓reduceIte, fixedPolarModeCoeff_eq_zero_of_sum_eq a h hsum, neg_zero,
    Complex.ofReal_zero, norm_zero, le_refl]⟩

/-- Remark 2 (intrinsic $\mathbb{S}^2$ form): if the residual `sphereError a w h` vanishes
everywhere on `{ω : S2 | 0 < ⟪w i, ω⟫}`, then `\partial L / \partial a_i = 0`. -/
theorem deriv_sphereL2Loss_weight_eq_zero_of_eqOn_activeHemisphere {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → E3) {h : S2 → ℝ} (hh : Continuous h) (i : Fin m)
    (hD : ∀ ω : S2, 0 < inner ℝ (w i) (ω : E3) → sphereError a w h ω = 0) :
    deriv (fun s : ℝ ↦ sphereL2Loss (Function.update a i s) w h) (a i) = 0 := by
  rw [(hasDerivAt_sphereL2Loss_weight a w hh i).deriv]
  have hzero : (fun ω : S2 ↦ sphereError a w h ω * Real.relu (inner ℝ (w i) (ω : E3))) =
      fun _ ↦ 0 := by
    ext ω
    by_cases hpos : 0 < inner ℝ (w i) (ω : E3)
    · rw [hD ω hpos, zero_mul]
    · rw [Real.relu_of_nonpos (not_lt.mp hpos), mul_zero]
  rw [hzero, integral_zero]

/-- Remark 2 (polar-aligned form): if `polarError a (fun _ ↦ northPole) h` vanishes on
`[0, \pi/2] \times [0, 2\pi]`, then `\sum_k a_k = \frac{3}{2\pi} C(h)` and
`fixedPolarModeCoeff a h ℓ = 0` for every `ℓ`. -/
theorem fixedPolarModeCoeff_eq_zero_of_eqOn_upperHemisphere {m : ℕ} (a : Fin m → ℝ)
    {h : ℝ → ℝ → ℝ} (hh : Continuous (Function.uncurry h))
    (hD : ∀ τ ∈ Set.Icc (0 : ℝ) (π / 2), ∀ φ ∈ Set.Icc (0 : ℝ) (2 * π),
      polarError a (fun _ ↦ northPole) h τ φ = 0) :
    ∑ k : Fin m, a k = (3 / (2 * π)) * hemisphereTargetMoment h ∧
      ∀ ℓ : ℕ, fixedPolarModeCoeff a h ℓ = 0 := by
  have hzero : (∫ τ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        polarError a (fun _ ↦ northPole) h τ φ * Real.relu (Real.cos τ)) * Real.sin τ) = 0 := by
    refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le Real.pi_nonneg] at hτ
    rcases le_or_gt τ (π / 2) with hτ_up | hτ_dn
    · have hinner : (∫ φ in (0 : ℝ)..(2 * π),
          polarError a (fun _ ↦ northPole) h τ φ * Real.relu (Real.cos τ)) = 0 :=
        (intervalIntegral.integral_congr fun φ hφ ↦ by
          rw [Set.uIcc_of_le (by positivity)] at hφ
          rw [hD τ ⟨hτ.1, hτ_up⟩ φ hφ, zero_mul]).trans intervalIntegral.integral_zero
      rw [hinner, zero_mul]
    · have hcos : Real.cos τ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hτ_dn.le (by linarith [hτ.2, Real.pi_pos])
      simp [Real.relu_of_nonpos hcos]
  have h1 : (2 * π / 3) * (∑ k : Fin m, a k) = hemisphereTargetMoment h :=
    sub_eq_zero.mp ((integral_polarError_relu_northPole a hh).symm.trans hzero)
  have hsum : ∑ k : Fin m, a k = (3 / (2 * π)) * hemisphereTargetMoment h := by
    rw [← h1]; field_simp [Real.two_pi_pos.ne']
  exact ⟨hsum, fixedPolarModeCoeff_eq_zero_of_sum_eq a h hsum⟩

/-! ### 3. Theorem 3.2 Errata Disproofs and Valid Partial Violations -/

/-- Erratum disproof for the proof of Theorem 3.2: it is false that `c_ℓ > 0` for all `ℓ`
(`c_3 = 0` and `c_4 = -\sqrt{\pi} / 16 < 0`). -/
theorem not_forall_reluHarmonicCoeff_pos : ¬ ∀ ℓ : ℕ, 0 < reluHarmonicCoeff ℓ := by
  intro hpos; have h3 := hpos 3; rw [reluHarmonicCoeff_three] at h3; exact lt_irrefl 0 h3

/-- Explicit witness at `ℓ = 4` showing `reluHarmonicCoeff 4 < 0`. -/
theorem reluHarmonicCoeff_four_lt_zero : reluHarmonicCoeff 4 < 0 := by
  rw [reluHarmonicCoeff_four]; linarith [Real.sqrt_pos.mpr Real.pi_pos]

/-- Erratum disproof for the non-convergence claim in Theorem 3.2: under polar-aligned gradient
flow (`1 ≤ m`), even when `\sum_k a_k(0) < \frac{3}{2\pi} C(h)` (so the flow remains strictly in
that regime for all `t`), `\sum_k a_k(t) \to \frac{3}{2\pi} C(h)` and every modal rate
`fixedPolarModeCoeff (a t) h ℓ \to 0` exponentially as `t \to \infty`. -/
theorem fixedPolarModeCoeff_tendsto_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {a : ℝ → Fin m → ℝ}
    {h : ℝ → ℝ → ℝ}
    (ha : ∀ i : Fin m, ∀ t : ℝ, HasDerivAt (fun s ↦ a s i)
      (-((2 * π / 3) * (∑ k : Fin m, a t k) - hemisphereTargetMoment h)) t)
    (hlt : ∑ k : Fin m, a 0 k < (3 / (2 * π)) * hemisphereTargetMoment h) :
    (∀ t : ℝ, ∑ k : Fin m, a t k < (3 / (2 * π)) * hemisphereTargetMoment h) ∧
      Filter.Tendsto (fun t : ℝ ↦ ∑ k : Fin m, a t k) Filter.atTop
        (nhds ((3 / (2 * π)) * hemisphereTargetMoment h)) ∧
      (∀ (ℓ : ℕ) (t : ℝ), fixedPolarModeCoeff (a t) h ℓ =
        fixedPolarModeCoeff (a 0) h ℓ * Real.exp (-(2 * π * (m : ℝ) / 3) * t)) ∧
      (∀ ℓ : ℕ, Filter.Tendsto (fun t : ℝ ↦ fixedPolarModeCoeff (a t) h ℓ)
        Filter.atTop (nhds 0)) := by
  obtain ⟨hsol, htend⟩ := polarAligned_weight_sum_exp_decay ha
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstay : ∀ t : ℝ,
      ∑ k : Fin m, a t k < (3 / (2 * π)) * hemisphereTargetMoment h := fun t ↦ by
    have hdiff : ∑ k : Fin m, a 0 k - (3 / (2 * π)) * hemisphereTargetMoment h < 0 := by linarith
    linarith [hsol t, mul_neg_of_neg_of_pos hdiff (Real.exp_pos (-(2 * π * (m : ℝ) / 3) * t))]
  have hmode : ∀ (ℓ : ℕ) (t : ℝ), fixedPolarModeCoeff (a t) h ℓ =
      fixedPolarModeCoeff (a 0) h ℓ * Real.exp (-(2 * π * (m : ℝ) / 3) * t) := fun ℓ t ↦ by
    have hcancel : (2 * π / 3) * ((3 / (2 * π)) * hemisphereTargetMoment h) =
        hemisphereTargetMoment h := by field_simp [Real.two_pi_pos.ne']
    have hst := congrArg ((2 * π / 3) * ·) (hsol t)
    rw [mul_sub, hcancel, ← mul_assoc, mul_sub, hcancel] at hst
    simp only [fixedPolarModeCoeff_apply, hst]; ring
  have htend_mode : ∀ ℓ : ℕ, Filter.Tendsto (fun t : ℝ ↦ fixedPolarModeCoeff (a t) h ℓ)
      Filter.atTop (nhds 0) := fun ℓ ↦ by
    have hr_neg : -(2 * π * (m : ℝ) / 3) < 0 := by linarith [mul_pos Real.two_pi_pos hm_pos]
    have h0 : Filter.Tendsto (fun t : ℝ ↦
        fixedPolarModeCoeff (a 0) h ℓ * Real.exp (-(2 * π * (m : ℝ) / 3) * t))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg hr_neg)).const_mul _
    exact h0.congr fun t ↦ (hmode ℓ t).symm
  exact ⟨hstay, htend hm, hmode, htend_mode⟩

private lemma scalar_factor_eq_mul_diff {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) =
      (m : ℝ) * (2 * π / 3) *
        ((∑ k : Fin m, a k) - (3 / (2 * π)) * hemisphereTargetMoment h) := by
  field_simp [Real.two_pi_pos.ne']

private lemma scalar_factor_ne_zero {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h) :
    (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) ≠ 0 := by
  rw [scalar_factor_eq_mul_diff]; have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)

private lemma scalar_factor_neg_of_lt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hlt : ∑ k : Fin m, a k < (3 / (2 * π)) * hemisphereTargetMoment h) :
    (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) < 0 := by
  rw [scalar_factor_eq_mul_diff]; have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)

private lemma scalar_factor_pos_of_gt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hgt : (3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin m, a k) :
    0 < (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) := by
  rw [scalar_factor_eq_mul_diff]; have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mul_pos (by positivity) (sub_pos.mpr hgt)

private lemma norm_ite_neg_fixedPolarModeCoeff {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (ℓ : ℕ) :
    ‖if (0 : ℤ) = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0‖ =
      |(m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h)| *
        |reluHarmonicCoeff ℓ| := by
  simp only [↓reduceIte, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    fixedPolarModeCoeff_apply, abs_mul]

private lemma abs_neg_fixedPolarModeCoeff_eq {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) (ℓ : ℕ) :
    |-fixedPolarModeCoeff a h ℓ| =
      |(m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h)| *
        |reluHarmonicCoeff ℓ| := by
  rw [abs_neg, fixedPolarModeCoeff_apply, abs_mul]

private lemma reluHarmonicCoeff_neg_iff (ℓ : ℕ) :
    reluHarmonicCoeff ℓ < 0 ↔ ∃ r : ℕ, 1 ≤ r ∧ ℓ = 4 * r := by
  constructor
  · intro hc
    have hnp := not_lt_of_gt hc; have hnz := hc.ne
    rw [reluHarmonicCoeff_pos_iff] at hnp
    rw [ne_eq, reluHarmonicCoeff_eq_zero_iff] at hnz
    rcases Nat.even_or_odd' ℓ with ⟨n, rfl | rfl⟩
    · rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
      · exact ⟨r, by omega, by omega⟩
      · exact absurd (Or.inr (Or.inr ⟨r, by omega⟩)) hnp
    · exfalso
      rcases eq_or_ne n 0 with rfl | hn
      · exact hnp (Or.inr (Or.inl rfl))
      · exact hnz ⟨n - 1, by omega⟩
  · rintro ⟨r, hr, rfl⟩; exact reluHarmonicCoeff_neg_of_four_mul hr

private lemma abs_reluHarmonicCoeff_lt_iff {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) :
    |reluHarmonicCoeff ℓ₂| < |reluHarmonicCoeff ℓ₁| ↔
      (ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ Even ℓ₁) ∧ ¬ (ℓ₁ = 0 ∧ ℓ₂ = 1) := by
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · by_contra hbad
      have h1 : ℓ₁ ≠ 1 := fun h ↦ hbad (Or.inr (Or.inl h))
      have hneven : ¬ Even ℓ₁ := fun h ↦ hbad (Or.inr (Or.inr h))
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hneven
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
      rw [hr, show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reluHarmonicCoeff_two_mul_add_three,
        abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (abs_nonneg _))
    · rintro ⟨rfl, rfl⟩
      exact absurd hlt (not_lt_of_gt abs_reluHarmonicCoeff_zero_lt_one)
  · rintro ⟨h1, h01⟩
    rcases h1 with rfl | rfl | heven
    · exact abs_reluHarmonicCoeff_lt_zero_of_two_le (by omega)
    · exact abs_reluHarmonicCoeff_lt_one_of_two_le (by omega)
    · rcases Nat.even_or_odd' ℓ₁ with ⟨m₁, hm₁ | hodd⟩
      · rcases eq_or_ne m₁ 0 with rfl | hm₁0
        · rw [hm₁, mul_zero]; exact abs_reluHarmonicCoeff_lt_zero_of_two_le (by omega)
        · obtain ⟨k₁, rfl⟩ : ∃ k₁ : ℕ, m₁ = k₁ + 1 := ⟨m₁ - 1, by omega⟩
          rcases Nat.even_or_odd' ℓ₂ with ⟨m₂, rfl | rfl⟩
          · obtain ⟨k₂, rfl⟩ : ∃ k₂ : ℕ, m₂ = k₂ + 1 := ⟨m₂ - 1, by omega⟩
            rw [hm₁]; simpa using abs_reluHarmonicCoeff_even_strictAnti (by omega : k₁ < k₂)
          · obtain ⟨k₂, rfl⟩ : ∃ k₂ : ℕ, m₂ = k₂ + 1 := ⟨m₂ - 1, by omega⟩
            rw [show 2 * (k₂ + 1) + 1 = 2 * k₂ + 3 by omega, reluHarmonicCoeff_two_mul_add_three,
              abs_zero, abs_pos]
            intro hzero; obtain ⟨k, hk⟩ := (reluHarmonicCoeff_eq_zero_iff ℓ₁).mp hzero; omega
      · exact absurd heven (Nat.not_even_iff_odd.mpr ⟨m₁, hodd⟩)

/-- Valid partial FP violation at `(0, 1)`: `‖D_{0, 0}‖ ≤ ‖D_{1, 0}‖` holds unconditionally for
all `a, h`. -/
theorem violatesFP_fixedPolar_zero_one {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 0 1 := by
  rw [violatesFP_iff, norm_ite_neg_fixedPolarModeCoeff, norm_ite_neg_fixedPolarModeCoeff]
  exact ⟨by omega, mul_le_mul_of_nonneg_left abs_reluHarmonicCoeff_zero_lt_one.le (abs_nonneg _)⟩

/-- Valid partial FP violation from vanishing odd modes: for every `k : ℕ` and `ℓ₂ > 2k + 3`,
`‖D_{2k+3, 0}‖ = 0 ≤ ‖D_{ℓ₂, 0}‖`. -/
theorem violatesFP_fixedPolar_two_mul_add_three {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (k : ℕ) {ℓ₂ : ℕ} (hℓ : 2 * k + 3 < ℓ₂) :
    ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0)
      0 (2 * k + 3) ℓ₂ := by
  rw [violatesFP_iff, norm_ite_neg_fixedPolarModeCoeff, norm_ite_neg_fixedPolarModeCoeff,
    reluHarmonicCoeff_two_mul_add_three, abs_zero, mul_zero]
  exact ⟨hℓ, mul_nonneg (abs_nonneg _) (abs_nonneg _)⟩

private lemma not_violatesFP_fixedPolar_of_lt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h)
    {ℓ₁ ℓ₂ : ℕ} (hlt : |reluHarmonicCoeff ℓ₂| < |reluHarmonicCoeff ℓ₁|) :
    ¬ ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ := by
  rw [violatesFP_iff]; rintro ⟨_, hle⟩
  rw [norm_ite_neg_fixedPolarModeCoeff, norm_ite_neg_fixedPolarModeCoeff] at hle
  have hκ := abs_pos.mpr (scalar_factor_ne_zero hm a h hne)
  exact not_lt_of_ge ((mul_le_mul_iff_of_pos_left hκ).mp hle) hlt

/-- When `1 ≤ m` and `\sum_k a_k ≠ \frac{3}{2\pi} C(h)`, FP is NOT violated at `(0, 2)`:
`‖D_{2, 0}‖ < ‖D_{0, 0}‖`. -/
theorem not_violatesFP_fixedPolar_zero_two {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h) :
    ¬ ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 0 2 :=
  not_violatesFP_fixedPolar_of_lt hm a h hne abs_reluHarmonicCoeff_two_lt_zero

/-- When `1 ≤ m` and `\sum_k a_k ≠ \frac{3}{2\pi} C(h)`, FP is NOT violated at `(2, 4)`:
`‖D_{4, 0}‖ < ‖D_{2, 0}‖`. -/
theorem not_violatesFP_fixedPolar_two_four {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h) :
    ¬ ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 2 4 :=
  not_violatesFP_fixedPolar_of_lt hm a h hne
    (by simpa using abs_reluHarmonicCoeff_even_strictAnti (show (0 : ℕ) < 1 by omega))

/-- Even when `1 ≤ m` and `\sum_k a_k < \frac{3}{2\pi} C(h)`, universal FP violation across all
`ℓ₁ < ℓ₂` is false (disproved at `(0, 2)` and `(2, 4)`). -/
theorem not_forall_violatesFP_fixedPolar_of_sum_lt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hlt : ∑ k : Fin m, a k < (3 / (2 * π)) * hemisphereTargetMoment h) :
    ¬ ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ →
      ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ :=
  fun hall ↦ not_violatesFP_fixedPolar_zero_two hm a h hlt.ne (hall 0 2 (by omega))

private lemma neg_fixedPolarModeCoeff_lt_of_neg_factor {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ)
    (hκ_neg : (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h) < 0)
    (ℓ : ℕ) :
    -fixedPolarModeCoeff a h ℓ < 0 ↔ ∃ r : ℕ, 1 ≤ r ∧ ℓ = 4 * r := by
  rw [fixedPolarModeCoeff_apply, ← reluHarmonicCoeff_neg_iff, neg_lt_zero, mul_pos_iff]
  simp [hκ_neg, not_lt_of_gt hκ_neg]

/-- Exact signed FP adherence characterization when `\sum_k a_k < \frac{3}{2\pi} C(h)`:
`AdheresFPSigned` holds iff `ℓ₁ < ℓ₂` and both `ℓ₁, ℓ₂` are positive multiples of `4`. -/
theorem adheresFPSigned_fixedPolar_of_sum_lt_iff {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hlt : ∑ k : Fin m, a k < (3 / (2 * π)) * hemisphereTargetMoment h)
    (ℓ₁ ℓ₂ : ℕ) :
    AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0) 0 ℓ₁ ℓ₂ ↔
      ℓ₁ < ℓ₂ ∧ (∃ r₁ : ℕ, 1 ≤ r₁ ∧ ℓ₁ = 4 * r₁) ∧ (∃ r₂ : ℕ, 1 ≤ r₂ ∧ ℓ₂ = 4 * r₂) := by
  have hκ_neg := scalar_factor_neg_of_lt hm a h hlt
  rw [adheresFPSigned_iff]
  simp only [↓reduceIte, neg_fixedPolarModeCoeff_lt_of_neg_factor a h hκ_neg]
  constructor
  · rintro ⟨hℓ, hr₁, hr₂, _⟩; exact ⟨hℓ, hr₁, hr₂⟩
  · rintro ⟨hℓ, ⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, rfl⟩⟩
    refine ⟨hℓ, ⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, rfl⟩, ?_⟩
    rw [abs_neg_fixedPolarModeCoeff_eq, abs_neg_fixedPolarModeCoeff_eq,
      mul_lt_mul_iff_of_pos_left (abs_pos.mpr hκ_neg.ne)]
    exact (abs_reluHarmonicCoeff_lt_iff hℓ).mpr ⟨Or.inr (Or.inr ⟨2 * r₁, by ring⟩), by omega⟩

/-- Signed FP failure when `1 ≤ m` and `\sum_k a_k < \frac{3}{2\pi} C(h)`: positive-coefficient
modes `ℓ ∈ {0, 1, 2}` or `4r + 2` fail `AdheresFPSigned`. -/
theorem not_adheresFPSigned_fixedPolar_of_sum_lt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hlt : ∑ k : Fin m, a k < (3 / (2 * π)) * hemisphereTargetMoment h)
    {ℓ₁ ℓ₂ : ℕ}
    (hmodes : ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ ℓ₁ = 2 ∨ (∃ r : ℕ, ℓ₁ = 4 * r + 2) ∨
      (∃ r : ℕ, ℓ₂ = 4 * r + 2)) :
    ¬ AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0) 0 ℓ₁ ℓ₂ := by
  rw [adheresFPSigned_fixedPolar_of_sum_lt_iff hm a h hlt]
  rintro ⟨_, ⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩⟩
  rcases hmodes with rfl | rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> omega

/-! ### 4. Above-Critical Regime Errata Disproofs and Sharp Adherence Iff Characterizations -/

/-- Unconditional failure of magnitude FP adherence at `(0, 1)`:
`‖D_{0, 0}‖ ≤ ‖D_{1, 0}‖` holds for all `a, h`. -/
theorem not_adheresFPMagnitude_fixedPolar_zero_one {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ¬ AdheresFPMagnitude
      (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 0 1 :=
  not_adheresFPMagnitude_of_violatesFP (violatesFP_fixedPolar_zero_one a h)

/-- Unconditional failure of magnitude FP adherence at `(3, 4)` because `c_3 = 0`. -/
theorem not_adheresFPMagnitude_fixedPolar_three_four {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ¬ AdheresFPMagnitude
      (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 3 4 :=
  not_adheresFPMagnitude_of_violatesFP (violatesFP_fixedPolar_two_mul_add_three a h 0 (by omega))

/-- When `1 ≤ m` and `\frac{3}{2\pi} C(h) < \sum_k a_k`, degree `4` moves positively
(`0 < -fixedPolarModeCoeff a h 4`) since `c_4 < 0`. -/
theorem neg_fixedPolarModeCoeff_four_pos_of_gt {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hgt : (3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin m, a k) :
    0 < -fixedPolarModeCoeff a h 4 := by
  rw [fixedPolarModeCoeff_apply, ← mul_neg]
  exact mul_pos (scalar_factor_pos_of_gt hm a h hgt)
    (neg_pos.mpr reluHarmonicCoeff_four_lt_zero)

/-- Unconditional failure of signed FP adherence at `(2, 4)` because `c_2 > 0` and `c_4 < 0` have
opposite signs. -/
theorem not_adheresFPSigned_fixedPolar_two_four {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ¬ AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0) 0 2 4 := by
  rw [adheresFPSigned_iff]; rintro ⟨_, h2, h4, _⟩
  simp only [↓reduceIte, fixedPolarModeCoeff_apply] at h2 h4
  set κ : ℝ := (m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h)
  have hprod : κ ^ 2 * (reluHarmonicCoeff 2 * reluHarmonicCoeff 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ)
      (mul_nonpos_of_nonneg_of_nonpos (reluHarmonicCoeff_pos_of_four_mul_add_two 0).le
        reluHarmonicCoeff_four_lt_zero.le)
  have heq : (-κ * reluHarmonicCoeff 2) * (-κ * reluHarmonicCoeff 4) =
      κ ^ 2 * (reluHarmonicCoeff 2 * reluHarmonicCoeff 4) := by ring
  exact absurd (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (not_lt_of_ge (heq ▸ hprod))

/-- Disproof of universal magnitude FP adherence across all `ℓ₁ < ℓ₂`. -/
theorem not_forall_adheresFPMagnitude_fixedPolar {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ¬ ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → AdheresFPMagnitude
      (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ :=
  fun hall ↦ not_adheresFPMagnitude_fixedPolar_zero_one a h (hall 0 1 (by omega))

/-- Disproof of universal signed FP adherence across all `ℓ₁ < ℓ₂`. -/
theorem not_forall_adheresFPSigned_fixedPolar {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    ¬ ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → AdheresFPSigned
      (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0) 0 ℓ₁ ℓ₂ :=
  fun hall ↦ not_adheresFPSigned_fixedPolar_two_four a h (hall 2 4 (by omega))

/-- Sharp iff characterization of magnitude FP adherence for polar-aligned fixed weights when
`1 ≤ m` and `\sum_k a_k ≠ \frac{3}{2\pi} C(h)`: `AdheresFPMagnitude ... 0 ℓ₁ ℓ₂` holds iff
`ℓ₁ < ℓ₂`, `ℓ₁ ∈ {0, 1}` or `Even ℓ₁`, and `(ℓ₁, ℓ₂) ≠ (0, 1)`. -/
theorem adheresFPMagnitude_fixedPolar_iff {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h)
    (ℓ₁ ℓ₂ : ℕ) :
    AdheresFPMagnitude
        (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ ↔
      ℓ₁ < ℓ₂ ∧ (ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ Even ℓ₁) ∧ ¬ (ℓ₁ = 0 ∧ ℓ₂ = 1) := by
  have hκ := abs_pos.mpr (scalar_factor_ne_zero hm a h hne)
  rw [adheresFPMagnitude_iff, norm_ite_neg_fixedPolarModeCoeff,
    norm_ite_neg_fixedPolarModeCoeff, mul_lt_mul_iff_of_pos_left hκ]
  exact ⟨fun ⟨hℓ, hlt⟩ ↦ ⟨hℓ, (abs_reluHarmonicCoeff_lt_iff hℓ).mp hlt⟩,
    fun ⟨hℓ, hcond⟩ ↦ ⟨hℓ, (abs_reluHarmonicCoeff_lt_iff hℓ).mpr hcond⟩⟩

/-- Sharp iff characterization of signed FP adherence in the decay regime
`\frac{3}{2\pi} C(h) < \sum_k a_k` (`1 ≤ m`): `AdheresFPSigned ... 0 ℓ₁ ℓ₂` holds iff
`ℓ₁ < ℓ₂`, `ℓ₁ ∈ {0, 1} ∪ {4r + 2}`, `ℓ₂ ∈ {1} ∪ {4r + 2}`, and `(ℓ₁, ℓ₂) ≠ (0, 1)`. -/
theorem adheresFPSigned_fixedPolar_iff {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hgt : (3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin m, a k)
    (ℓ₁ ℓ₂ : ℕ) :
    AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0) 0 ℓ₁ ℓ₂ ↔
      ℓ₁ < ℓ₂ ∧ (ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ ∃ r : ℕ, ℓ₁ = 4 * r + 2) ∧
        (ℓ₂ = 1 ∨ ∃ r : ℕ, ℓ₂ = 4 * r + 2) ∧ ¬ (ℓ₁ = 0 ∧ ℓ₂ = 1) := by
  have hκ_pos := scalar_factor_pos_of_gt hm a h hgt
  have hneg_iff : ∀ ℓ : ℕ, -fixedPolarModeCoeff a h ℓ < 0 ↔
      ℓ = 0 ∨ ℓ = 1 ∨ ∃ r : ℕ, ℓ = 4 * r + 2 := fun ℓ ↦ by
    rw [fixedPolarModeCoeff_apply, ← reluHarmonicCoeff_pos_iff, neg_lt_zero, mul_pos_iff]
    simp [hκ_pos, not_lt_of_gt hκ_pos]
  rw [adheresFPSigned_iff]
  simp only [↓reduceIte, hneg_iff]
  constructor
  · rintro ⟨hℓ, h1, h2, hmag⟩
    rw [abs_neg_fixedPolarModeCoeff_eq, abs_neg_fixedPolarModeCoeff_eq,
      mul_lt_mul_iff_of_pos_left (abs_pos.mpr hκ_pos.ne')] at hmag
    exact ⟨hℓ, h1, h2.elim (fun h0 ↦ by omega) id,
      ((abs_reluHarmonicCoeff_lt_iff hℓ).mp hmag).2⟩
  · rintro ⟨hℓ, h1, h2, h01⟩
    refine ⟨hℓ, h1, Or.inr h2, ?_⟩
    rw [abs_neg_fixedPolarModeCoeff_eq, abs_neg_fixedPolarModeCoeff_eq,
      mul_lt_mul_iff_of_pos_left (abs_pos.mpr hκ_pos.ne')]
    have h1_even : ℓ₁ = 0 ∨ ℓ₁ = 1 ∨ Even ℓ₁ :=
      h1.imp_right (·.imp_right fun ⟨r, hr⟩ ↦ ⟨2 * r + 1, by omega⟩)
    exact (abs_reluHarmonicCoeff_lt_iff hℓ).mpr ⟨h1_even, h01⟩

/-- Convenient magnitude FP corollary: when `1 ≤ m` and `\sum_k a_k ≠ \frac{3}{2\pi} C(h)`,
magnitude FP adherence holds for any even `ℓ₁ ≥ 2` and any `ℓ₂ > ℓ₁`. -/
theorem adheresFPMagnitude_fixedPolar_even_of_two_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h)
    {ℓ₁ ℓ₂ : ℕ} (h2 : 2 ≤ ℓ₁) (heven : Even ℓ₁) (hℓ : ℓ₁ < ℓ₂) :
    AdheresFPMagnitude
      (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a h ℓ : ℂ) else 0) 0 ℓ₁ ℓ₂ :=
  (adheresFPMagnitude_fixedPolar_iff hm a h hne ℓ₁ ℓ₂).mpr
    ⟨hℓ, Or.inr (Or.inr heven), by omega⟩

/-- Convenient signed FP corollary: when `1 ≤ m` and `\frac{3}{2\pi} C(h) < \sum_k a_k`, signed
FP adherence holds along all modes `ℓ ≡ 2 \pmod 4`, i.e., for `(4r₁ + 2, 4r₂ + 2)` with `r₁ < r₂`.
-/
theorem adheresFPSigned_fixedPolar_four_mul_add_two {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hgt : (3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin m, a k)
    {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a h ℓ else 0)
      0 (4 * r₁ + 2) (4 * r₂ + 2) :=
  (adheresFPSigned_fixedPolar_iff hm a h hgt (4 * r₁ + 2) (4 * r₂ + 2)).mpr
    ⟨by omega, Or.inr (Or.inr ⟨r₁, rfl⟩), Or.inr ⟨r₂, rfl⟩, by omega⟩

/-! ### 5. Asymptotic Decay Rates and Joint Non-Vacuity Witnesses -/

/-- Explicit inverse-square upper bound `|D_ℓ| \le m |(2\pi/3)\sum a_k - C(h)| \sqrt{5\pi} / ℓ^2`
for all `ℓ ≥ 1`. -/
theorem abs_fixedPolarModeCoeff_le {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    |fixedPolarModeCoeff a h ℓ| ≤
      (m : ℝ) * |(2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h| *
        Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2 := by
  rw [fixedPolarModeCoeff_apply, abs_mul, abs_mul, Nat.abs_cast]
  have h0 : 0 ≤ (m : ℝ) * |(2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h| := by
    positivity
  simpa [mul_div_assoc'] using mul_le_mul_of_nonneg_left (abs_reluHarmonicCoeff_le hℓ) h0

/-- Big-$O$ decay `fixedPolarModeCoeff a h =O[atTop] (ℓ ↦ (ℓ^2)⁻¹)`. -/
theorem isBigO_fixedPolarModeCoeff {m : ℕ} (a : Fin m → ℝ) (h : ℝ → ℝ → ℝ) :
    fixedPolarModeCoeff a h =O[Filter.atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) := by
  rw [fixedPolarModeCoeff_def]; exact isBigO_reluHarmonicCoeff.const_mul_left _

/-- Disproof of the exponential decay bound `O(ℓ^{5/2} / 2^ℓ)` for `fixedPolarModeCoeff` whenever
`1 ≤ m` and `\sum_k a_k ≠ \frac{3}{2\pi} C(h)`. -/
theorem not_isBigO_fixedPolarModeCoeff_exp {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (h : ℝ → ℝ → ℝ) (hne : ∑ k : Fin m, a k ≠ (3 / (2 * π)) * hemisphereTargetMoment h) :
    ¬ (fixedPolarModeCoeff a h =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro hO; apply not_isBigO_reluHarmonicCoeff_exp
  have hκ := scalar_factor_ne_zero hm a h hne
  have heq : reluHarmonicCoeff = fun ℓ : ℕ ↦
      ((m : ℝ) * ((2 * π / 3) * (∑ k : Fin m, a k) - hemisphereTargetMoment h))⁻¹ *
        fixedPolarModeCoeff a h ℓ :=
    funext fun ℓ ↦ by rw [fixedPolarModeCoeff_apply, inv_mul_cancel_left₀ hκ]
  exact heq ▸ hO.const_mul_left _

/-- Exact upper-hemisphere target moment of the genuine non-constant function
`h(\tau, \phi) = \cos\tau`: `C(\cos) = 2\pi / 3`. -/
theorem hemisphereTargetMoment_cos :
    hemisphereTargetMoment (fun τ _ ↦ Real.cos τ) = 2 * π / 3 := by
  rw [hemisphereTargetMoment_def]
  exact (intervalIntegral.integral_congr fun τ _ ↦ by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring).trans
    integral_cos_sq_sin_upperHemisphere

/-- Concrete joint non-vacuity witness on the non-constant continuous target `h(τ, φ) = cos τ`
with `m = 2`, exhibiting all three regimes (`<`, `=`, `>`) and their sharp FP behaviors. -/
theorem fixedPolar_nonvacuity_cos :
    let h : ℝ → ℝ → ℝ := fun τ _ ↦ Real.cos τ
    let a_lt : Fin 2 → ℝ := ![0, 0]
    let a_eq : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a_gt : Fin 2 → ℝ := ![1, 1]
    Continuous (Function.uncurry h) ∧
      hemisphereTargetMoment h = 2 * π / 3 ∧
      (∑ k : Fin 2, a_lt k < (3 / (2 * π)) * hemisphereTargetMoment h ∧
        ¬ ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a_lt h ℓ : ℂ) else 0) 0 0 2 ∧
        ¬ AdheresFPSigned (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a_lt h ℓ else 0) 0 0 2) ∧
      (∑ k : Fin 2, a_eq k = (3 / (2 * π)) * hemisphereTargetMoment h ∧
        (∀ ℓ : ℕ, fixedPolarModeCoeff a_eq h ℓ = 0) ∧
        ViolatesFP (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a_eq h ℓ : ℂ) else 0) 0 0 2) ∧
      ((3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin 2, a_gt k ∧
        AdheresFPMagnitude
          (fun ℓ j ↦ if j = 0 then (-fixedPolarModeCoeff a_gt h ℓ : ℂ) else 0) 0 2 4 ∧
        ¬ AdheresFPSigned
          (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a_gt h ℓ else 0) 0 2 4 ∧
        AdheresFPSigned
          (fun ℓ j ↦ if j = 0 then -fixedPolarModeCoeff a_gt h ℓ else 0) 0 2 6 ∧
        ¬ (fixedPolarModeCoeff a_gt h =O[Filter.atTop]
          fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ)) := by
  intro h a_lt a_eq a_gt
  have hC : hemisphereTargetMoment h = 2 * π / 3 := hemisphereTargetMoment_cos
  have hcrit : (3 / (2 * π)) * hemisphereTargetMoment h = 1 := by
    rw [hC]; field_simp [Real.two_pi_pos.ne']
  have hlt : ∑ k : Fin 2, a_lt k < (3 / (2 * π)) * hemisphereTargetMoment h := by
    simp [a_lt, hcrit]
  have heq : ∑ k : Fin 2, a_eq k = (3 / (2 * π)) * hemisphereTargetMoment h := by
    simp [a_eq, hcrit]; norm_num
  have hgt : (3 / (2 * π)) * hemisphereTargetMoment h < ∑ k : Fin 2, a_gt k := by
    simp [a_gt, hcrit]
  refine ⟨Real.continuous_cos.comp continuous_fst, hC,
    ⟨hlt, not_violatesFP_fixedPolar_zero_two (by omega) a_lt h hlt.ne,
      not_adheresFPSigned_fixedPolar_of_sum_lt (by omega) a_lt h hlt (Or.inl rfl)⟩,
    ⟨heq, fixedPolarModeCoeff_eq_zero_of_sum_eq a_eq h heq,
      violatesFP_fixedPolarModeCoeff_of_sum_eq a_eq h heq (by omega)⟩,
    ⟨hgt, adheresFPMagnitude_fixedPolar_even_of_two_le (by omega) a_gt h hgt.ne'
        (by omega) ⟨1, rfl⟩ (by omega),
      not_adheresFPSigned_fixedPolar_two_four a_gt h,
      adheresFPSigned_fixedPolar_four_mul_add_two (by omega) a_gt h hgt (r₁ := 0) (r₂ := 1)
        (by omega),
      not_isBigO_fixedPolarModeCoeff_exp (by omega) a_gt h hgt.ne'⟩⟩

/-- Explicit gradient-flow trajectory on `h(τ, φ) = cos τ`, `m = 2`, jointly satisfying the
polar-aligned ODE and initial `<` hypothesis of `fixedPolarModeCoeff_tendsto_zero_of_lt`. -/
theorem fixedPolar_gradientFlow_nonvacuity_cos :
    let h : ℝ → ℝ → ℝ := fun τ _ ↦ Real.cos τ
    let a : ℝ → Fin 2 → ℝ := fun t _ ↦ (1 - Real.exp (-(4 * π / 3) * t)) / 2
    (∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (fun s ↦ a s i)
      (-((2 * π / 3) * (∑ k : Fin 2, a t k) - hemisphereTargetMoment h)) t) ∧
      ∑ k : Fin 2, a 0 k < (3 / (2 * π)) * hemisphereTargetMoment h ∧
      (∀ ℓ : ℕ, Filter.Tendsto (fun t : ℝ ↦ fixedPolarModeCoeff (a t) h ℓ)
        Filter.atTop (nhds 0)) := by
  intro h a
  have hC : hemisphereTargetMoment h = 2 * π / 3 := hemisphereTargetMoment_cos
  have ha : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (fun s ↦ a s i)
      (-((2 * π / 3) * (∑ k : Fin 2, a t k) - hemisphereTargetMoment h)) t := fun _ t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(4 * π / 3) * s))
        (-(4 * π / 3) * Real.exp (-(4 * π / 3) * t)) t :=
      ((Real.hasDerivAt_exp (-(4 * π / 3) * t)).comp t
        ((hasDerivAt_id t).const_mul (-(4 * π / 3)))).congr_deriv (by ring)
    refine (((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const 2).congr_deriv ?_
    simp only [a, Fin.sum_univ_two, hC]; ring
  have hlt : ∑ k : Fin 2, a 0 k < (3 / (2 * π)) * hemisphereTargetMoment h := by
    have hcrit : (3 / (2 * π)) * hemisphereTargetMoment h = 1 := by
      rw [hC]; field_simp [Real.two_pi_pos.ne']
    simp [a, hcrit]
  exact ⟨ha, hlt, (fixedPolarModeCoeff_tendsto_zero_of_lt (by omega) ha hlt).2.2.2⟩

end Papers.arxiv_2508_17323
