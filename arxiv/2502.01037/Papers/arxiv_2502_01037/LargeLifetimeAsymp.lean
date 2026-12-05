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

public import Papers.arxiv_2502_01037.LargeLifetimePeak

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Lifetime Asymptotic Expansion and Counterexamples

This module formalizes the two-term and sharp three-term asymptotic expansions of the
large-fluorescence-lifetime approximate peak time `t^p_\infty` together with counterexamples to
Theorem 2.7 (`\label{thm_linfty}`, `\eqref{asympofpeak2}`) from Section 2.2 of Chen, Eom,
Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0), in Lean with standard Lean axioms,
building on `Papers.«arxiv-2502.01037».LargeLifetimePeak`.

## Main declarations

- Sharp two-term and three-term asymptotic bounds (`\eqref{asymptotic2}`, `\eqref{asympofpeak2}`):
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_asymp_two_term`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_asymp_three_term`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_asymp_three_term_of_alpha_le`.
- Counterexamples to `\eqref{asympofpeak2}` in Theorem 2.7:
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_asymp_counterexample_unbounded_alpha`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_asymp_counterexample_bounded_alpha`.

## Source correspondence (`arXiv.tex`)

- Section 2.2 (Theorem 2.7 `\label{thm_linfty}`, `\eqref{asympofpeak2}`, `\eqref{defalpha}`,
  lines 579–645) & Section 3 (`\eqref{asymptotic2}`, lines 685–690):
  `largeLifetimeApproxPeakTime_asymp_two_term`, `largeLifetimeApproxPeakTime_asymp_three_term`,
  `largeLifetimeApproxPeakTime_asymp_three_term_of_alpha_le`,
  `largeLifetimeApproxPeakTime_asymp_counterexample_unbounded_alpha`,
  `largeLifetimeApproxPeakTime_asymp_counterexample_bounded_alpha`.

## Formalization notes

- Theorem 2.7 (`\eqref{asympofpeak2}`): the source proof drops `O(\alpha_\lambda \lambda^{-1/2})`
  terms when expanding `\log` and `((k - \ell^{-1})^{-1/2}\lambda + \varepsilon)^{-1}` in
  `\varepsilon^2`, omitting an `O(1)` shift `(1/2)(k - \ell^{-1})^{-1}\alpha_\lambda^2 -
  (1/2)(k - \ell^{-1})^{-1} c_R` (`c_R = 3/2 + 2\beta v D t_0 / (x_{c3} + \beta v D t_0)`). Thus
  `t^p_\infty - t_{peak}^l` fails to be `O(\lambda^{-1/2})` both when `\alpha_\lambda \to \infty`
  (`\ell = \lambda`) and when `\alpha_\lambda` is bounded away from `0` and `\infty`
  (`\ell = 4 \sqrt{\pi} \lambda^{1/2}`). Restoring the `O(1)` shift yields an
  `O((1 + \alpha_\lambda^3) \lambda^{-1/2})` remainder uniformly for all `x_{c3} > 0`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Auxiliary elementary estimates -/

private lemma rpow_neg_three_quarters_le_two {x : ℝ} (hx : 1 / 2 ≤ x) :
    x ^ (-(3 / 4 : ℝ)) ≤ 2 := by
  have h1 : x ^ (-(3 / 4 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by norm_num)
  have h2 : ((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ 2 ^ 4 := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (((1 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)]
  nlinarith

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : 0 < 1 + x := by linarith
  have hlog : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1.ne']; ring
  have hpoly : x - x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1]
    have : 0 ≤ x ^ 3 := pow_nonneg hx 3
    linarith [show (x - x ^ 2) * (1 + x) = x - x ^ 3 by ring]
  rw [abs_le]
  exact ⟨by linarith, by linarith [log_one_add_le_self hx, sq_nonneg x]⟩

/-! ### Moderate- and large-`\alpha_\lambda` regime bounds -/

private lemma largeLifetime_moderate_alpha_step {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let ε := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀
    let α := largeLifetimeAlpha k lam ℓ
    let ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
    ε ≤ 2 * ε₀ ∧ ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) ∧
      |ε - ε₀| ≤ 21 * κ⁻¹ * (1 + α ^ 2) := by
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = k - ℓ⁻¹ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκ_def]; exact largeLifetimeCondition_sub_inv_pos hk hcond
  obtain ⟨t₀, ht₀_def⟩ : ∃ x : ℝ, x = lam * κ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have ht₀ : 0 < t₀ := by rw [ht₀_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀ := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = largeLifetimeAlpha k lam ℓ := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hα_def]; exact largeLifetimeAlpha_pos hk hlam hcond
  have hε₀ : 0 < ε₀ := by rw [hε₀_def]; positivity
  obtain ⟨hε, hR_nn, hR_le, hlog, hquad⟩ :=
    largeLifetime_eps_bounds hv hD hk hβ hlam hxc3 hcond
  rw [← hκ_def, ← ht₀_def, ← hε_def] at hε hR_nn hR_le hlog hquad
  rw [← hα_def] at hlog hquad
  rw [← hε₀_def] at hquad
  dsimp only
  rw [← hκ_def, ← ht₀_def, ← hε_def, ← hα_def, ← hε₀_def]
  have hmod_κ : α ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam := by rw [hκ_def, hα_def]; exact hmod
  have hκt₀ : κ * t₀ = κ ^ (1 / 2 : ℝ) * lam := by
    rw [ht₀_def]
    calc κ * (lam * κ ^ (-(1 / 2 : ℝ)))
        = lam * (κ ^ (1 : ℝ) * κ ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = κ ^ (1 / 2 : ℝ) * lam := by rw [← Real.rpow_add hκ]; norm_num; ring
  have hquad_le : κ * ε ^ 2 / (t₀ + ε) ≤ α ^ 2 := by linarith only [hlog, hR_nn]
  have hε_le_2t₀ : ε ≤ 2 * t₀ := by
    by_contra hgt; push Not at hgt
    have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
    rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
    have h1 : ε ^ 2 ≤ t₀ * (t₀ + ε) := le_of_mul_le_mul_left (by
      calc κ * ε ^ 2 ≤ α ^ 2 * (t₀ + ε) := hmul
        _ ≤ (κ ^ (1 / 2 : ℝ) * lam) * (t₀ + ε) := mul_le_mul_of_nonneg_right hmod_κ (by positivity)
        _ = κ * (t₀ * (t₀ + ε)) := by rw [← hκt₀]; ring) hκ
    nlinarith only [h1, hgt, ht₀]
  have hε₀_sq : ε₀ ^ 2 = t₀ * κ⁻¹ * α ^ 2 := by
    rw [hε₀_def, ht₀_def]
    have hκ_sq : (κ ^ (-(3 / 4 : ℝ))) ^ 2 = κ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]; norm_num
    rw [mul_pow, mul_pow, hκ_sq]
    have hlam_sq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]; norm_num
    have hκ_pow : κ ^ (-(3 / 2 : ℝ)) = κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num
    rw [hlam_sq, hκ_pow]; ring
  have hε_sq_le : ε ^ 2 ≤ 3 * ε₀ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
    rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
    have h2 : κ * ε ^ 2 ≤ 3 * t₀ * α ^ 2 := by nlinarith only [hmul, hε_le_2t₀, sq_nonneg α]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h3
    rw [hε₀_sq]; linarith only [h3]
  have hε_le_2ε₀ : ε ≤ 2 * ε₀ := by nlinarith only [hε_sq_le, hε, hε₀]
  have hε_div_t₀ : ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by
    have hκ_div : κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hκ]; norm_num
    have hlam_div : lam ^ (1 / 2 : ℝ) / lam = lam ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num
    calc ε / t₀ ≤ (2 * ε₀) / t₀ := div_le_div_of_nonneg_right hε_le_2ε₀ ht₀.le
      _ = 2 * (κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) * α * (lam ^ (1 / 2 : ℝ) / lam) := by
          rw [hε₀_def, ht₀_def]; ring
      _ = 2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by rw [hκ_div, hlam_div]
  have hsum_pos : 0 < ε + ε₀ := by positivity
  have hdiff_eq : ε - ε₀ = (ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ *
      ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
        2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀)))) / (ε + ε₀) := by
    rw [eq_div_iff hsum_pos.ne']
    linarith only [hquad, show (ε - ε₀) * (ε + ε₀) = ε ^ 2 - ε₀ ^ 2 by ring]
  have hterm1 : ε * κ⁻¹ * α ^ 2 / (ε + ε₀) ≤ 2 * κ⁻¹ * α ^ 2 := by
    rw [div_le_iff₀ hsum_pos]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_le_2ε₀
      (inv_nonneg.mpr hκ.le)) (sq_nonneg α)
    nlinarith only [h1, hε, show 0 ≤ κ⁻¹ * α ^ 2 by positivity]
  have hterm2 : (t₀ + ε) * κ⁻¹ * ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
      2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀))) / (ε + ε₀) ≤ 21 * κ⁻¹ := by
    rw [div_le_iff₀ hsum_pos]
    have hR_ub : (3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
        2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀)) ≤
        7 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by linarith only [hR_le, hε_div_t₀]
    have hnum := mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith only [hε_le_2t₀] : t₀ + ε ≤ 3 * t₀)
        (by positivity : 0 ≤ κ⁻¹))
      hR_ub hR_nn (by positivity)
    have hκ_comb : κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hκ]; norm_num
    have hlam_comb : lam * lam ^ (-(1 / 2 : ℝ)) = lam ^ (1 / 2 : ℝ) := by
      calc lam * lam ^ (-(1 / 2 : ℝ)) = lam ^ (1 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_one]
        _ = lam ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hlam]; norm_num
    have hprod_eq : (3 * t₀) * κ⁻¹ * (7 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) =
        21 * κ⁻¹ * ε₀ := by
      calc (3 * t₀) * κ⁻¹ * (7 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)))
          = 21 * κ⁻¹ * ((κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ))) * α *
              (lam * lam ^ (-(1 / 2 : ℝ)))) := by rw [ht₀_def]; ring
        _ = 21 * κ⁻¹ * ε₀ := by rw [hκ_comb, hlam_comb, ← hε₀_def]
    have hκ_inv_nn : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
    have hstep_le : 21 * κ⁻¹ * ε₀ ≤ 21 * κ⁻¹ * (ε + ε₀) := by nlinarith only [hε, hκ_inv_nn]
    exact hnum.trans (hprod_eq.le.trans hstep_le)
  have habs_diff : |ε - ε₀| ≤ 21 * κ⁻¹ * (1 + α ^ 2) := by
    rw [hdiff_eq, sub_div, abs_le]
    have hnn1 : 0 ≤ ε * κ⁻¹ * α ^ 2 / (ε + ε₀) := by positivity
    have hnn2 : 0 ≤ (t₀ + ε) * κ⁻¹ * ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
        2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀))) / (ε + ε₀) := by positivity
    have hκ_inv_nn : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
    have hκ_α_nn : 0 ≤ κ⁻¹ * α ^ 2 := by positivity
    have hexp : 21 * κ⁻¹ * (1 + α ^ 2) = 21 * κ⁻¹ + 21 * (κ⁻¹ * α ^ 2) := by ring
    have hterm1' : ε * κ⁻¹ * α ^ 2 / (ε + ε₀) ≤ 2 * (κ⁻¹ * α ^ 2) := by
      linarith only [hterm1, show 2 * κ⁻¹ * α ^ 2 = 2 * (κ⁻¹ * α ^ 2) by ring]
    rw [hexp]
    exact ⟨by linarith only [hnn1, hterm2, hκ_α_nn],
      by linarith only [hterm1', hnn2, hκ_inv_nn, hκ_α_nn]⟩
  exact ⟨hε_le_2ε₀, hε_div_t₀, habs_diff⟩

private lemma largeLifetime_large_alpha_step {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hlarge : (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam < (largeLifetimeAlpha k lam ℓ) ^ 2) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let ε := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀
    let α := largeLifetimeAlpha k lam ℓ
    let ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
    ε ≤ 2 * κ⁻¹ * α ^ 2 ∧ ε₀ ≤ κ⁻¹ * α ^ 2 ∧
      lam ^ (1 / 2 : ℝ) ≤ κ ^ (-(1 / 4 : ℝ)) * α := by
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = k - ℓ⁻¹ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκ_def]; exact largeLifetimeCondition_sub_inv_pos hk hcond
  obtain ⟨t₀, ht₀_def⟩ : ∃ x : ℝ, x = lam * κ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have ht₀ : 0 < t₀ := by rw [ht₀_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀ := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = largeLifetimeAlpha k lam ℓ := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; exact largeLifetimeAlpha_pos hk hlam hcond
  obtain ⟨hε, hR_nn, _, hlog, _⟩ := largeLifetime_eps_bounds hv hD hk hβ hlam hxc3 hcond
  rw [← hκ_def, ← ht₀_def, ← hε_def] at hε hR_nn hlog
  rw [← hα_def] at hlog
  dsimp only
  rw [← hκ_def, ← ht₀_def, ← hε_def, ← hα_def, ← hε₀_def]
  have hlarge_κ : κ ^ (1 / 2 : ℝ) * lam < α ^ 2 := by rw [hκ_def, hα_def]; exact hlarge
  have hκt₀ : κ * t₀ = κ ^ (1 / 2 : ℝ) * lam := by
    rw [ht₀_def]
    calc κ * (lam * κ ^ (-(1 / 2 : ℝ)))
        = lam * (κ ^ (1 : ℝ) * κ ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = κ ^ (1 / 2 : ℝ) * lam := by rw [← Real.rpow_add hκ]; norm_num; ring
  have hε_le : ε ≤ 2 * κ⁻¹ * α ^ 2 := by
    by_cases hε_t₀ : ε ≤ t₀
    · have h0 : κ * ε ≤ α ^ 2 := by nlinarith only [hε_t₀, hκt₀, hlarge_κ, hκ]
      have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h1
      linarith only [h1, show 0 ≤ κ⁻¹ * α ^ 2 by positivity]
    · push Not at hε_t₀
      have hquad_le : κ * ε ^ 2 / (t₀ + ε) ≤ α ^ 2 := by linarith only [hlog, hR_nn]
      have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
      rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
      have h2 : κ * ε ≤ 2 * α ^ 2 := by nlinarith only [hmul, hε_t₀, hε, sq_nonneg α]
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h3
      linarith only [h3]
  have hlam12 : lam ^ (1 / 2 : ℝ) ≤ κ ^ (-(1 / 4 : ℝ)) * α := by
    have hsq : (lam ^ (1 / 2 : ℝ)) ^ 2 ≤ (κ ^ (-(1 / 4 : ℝ)) * α) ^ 2 := by
      have hlam_sq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
        rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]; norm_num
      have hκ_sq : (κ ^ (-(1 / 4 : ℝ))) ^ 2 = κ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]; norm_num
      rw [hlam_sq, mul_pow, hκ_sq]
      have h1 := mul_le_mul_of_nonneg_left hlarge_κ.le (Real.rpow_nonneg hκ.le (-(1 / 2 : ℝ)))
      rw [← mul_assoc, ← Real.rpow_add hκ] at h1
      norm_num at h1; exact h1
    have hnn1 : 0 ≤ lam ^ (1 / 2 : ℝ) := Real.rpow_nonneg hlam.le (1 / 2 : ℝ)
    have hnn2 : 0 ≤ κ ^ (-(1 / 4 : ℝ)) * α :=
      mul_nonneg (Real.rpow_nonneg hκ.le (-(1 / 4 : ℝ))) hα_pos.le
    nlinarith only [hsq, hnn1, hnn2]
  have hε₀_le : ε₀ ≤ κ⁻¹ * α ^ 2 := by
    have hnonneg : 0 ≤ κ ^ (-(3 / 4 : ℝ)) * α :=
      mul_nonneg (Real.rpow_nonneg hκ.le (-(3 / 4 : ℝ))) hα_pos.le
    calc ε₀ = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := hε₀_def
      _ ≤ κ ^ (-(3 / 4 : ℝ)) * α * (κ ^ (-(1 / 4 : ℝ)) * α) :=
          mul_le_mul_of_nonneg_left hlam12 hnonneg
      _ = (κ ^ (-(3 / 4 : ℝ)) * κ ^ (-(1 / 4 : ℝ))) * α ^ 2 := by ring
      _ = κ⁻¹ * α ^ 2 := by rw [← Real.rpow_add hκ]; norm_num [Real.rpow_neg_one]
  exact ⟨hε_le, hε₀_le, hlam12⟩

/-! ### Two-term and sharp three-term asymptotic expansions (Theorem 2.7) -/

/-- Sharp two-term bound on `t^p_\infty - t_{\mathrm{peak}}^l` for large fluorescence lifetime:
uniformly over all `x_{c3} > 0`, `λ > 0`, and `ℓ` satisfying `LargeLifetimeCondition k lam ℓ` with
`k - ℓ⁻¹ ≥ k₀ > 0`, the discrepancy `|t^p_\infty - t_{\mathrm{peak}}^l|` is bounded by
`21 * k₀⁻¹ * (1 + \alpha_\lambda^2)`. -/
theorem largeLifetimeApproxPeakTime_asymp_two_term {v D k β lam xc3 ℓ k₀ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hk₀ : 0 < k₀) (hκ : k₀ ≤ k - ℓ⁻¹) (hcond : LargeLifetimeCondition k lam ℓ) :
    |largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - largeLifetimeAsympProfile k lam ℓ| ≤
      21 * k₀⁻¹ * (1 + (largeLifetimeAlpha k lam ℓ) ^ 2) := by
  set κ := k - ℓ⁻¹
  have hinv_le : κ⁻¹ ≤ k₀⁻¹ := inv_anti₀ hk₀ hκ
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set ε := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀
  set α := largeLifetimeAlpha k lam ℓ
  set ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
  have hε : 0 < ε := sub_pos.mpr (largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond)
  have hε₀ : 0 < ε₀ := mul_pos (mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hk₀ hκ) _)
    (largeLifetimeAlpha_pos hk hlam hcond)) (Real.rpow_pos_of_pos hlam _)
  have hdiff_id : largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
      largeLifetimeAsympProfile k lam ℓ = ε - ε₀ := by
    rw [largeLifetimeAsympProfile_apply]; dsimp [ε, ε₀, t₀, κ]; ring
  rw [hdiff_id]
  by_cases hmod : α ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam
  · obtain ⟨_, _, habs⟩ := largeLifetime_moderate_alpha_step hv hD hk hβ hlam hxc3 hcond hmod
    exact habs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity))
  · push Not at hmod
    obtain ⟨hε_le, hε₀_le, _⟩ := largeLifetime_large_alpha_step hv hD hk hβ hlam hxc3 hcond hmod
    rw [abs_le]
    have hα_inv := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg α)
    exact ⟨by linarith [show 0 ≤ k₀⁻¹ by positivity],
      by linarith [show 0 ≤ k₀⁻¹ by positivity, sq_nonneg α]⟩

private lemma largeLifetime_three_term_alg_decomp
    {κ t₀ ε α ε₀ cR c₃ R δR : ℝ}
    (hκ_pos : 0 < κ) (ht₀ : 0 < t₀) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hc₃_def : c₃ = (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 - (1 / 2 : ℝ) * κ⁻¹ * cR)
    (hR_split : R = cR * (ε / t₀) + δR)
    (hquad : ε ^ 2 - ε₀ ^ 2 = ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ * R) :
    ε - ε₀ - c₃ =
      ((1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))) -
      ((t₀ + ε) * κ⁻¹ * δR / (ε + ε₀) +
        κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀)) +
        (1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))) := by
  have hsum_pos : 0 < ε + ε₀ := add_pos hε hε₀
  have h1 : (ε - ε₀) * (ε + ε₀) = ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ * R := by
    linarith only [hquad, show (ε - ε₀) * (ε + ε₀) = ε ^ 2 - ε₀ ^ 2 by ring]
  rw [hR_split] at h1
  rw [hc₃_def]
  field_simp [hsum_pos.ne', ht₀.ne', hκ_pos.ne'] at h1 ⊢
  linarith only [h1]

private lemma largeLifetime_three_term_remainder_bound
    {k₀ α₀ lam κ t₀ ε α ε₀ cR δR : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hlam : 0 < lam) (hκ_pos : 0 < κ) (hκ : k₀ ≤ κ)
    (hα_ge : α₀ ≤ α) (hmod : α ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam)
    (ht₀_def : t₀ = lam * κ ^ (-(1 / 2 : ℝ)))
    (hε₀_def : ε₀ = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ))
    (hε : 0 < ε) (hcR_nn : 0 ≤ cR) (hcR_hi : cR ≤ 7 / 2)
    (hε_le_2ε₀ : ε ≤ 2 * ε₀)
    (hε_div_t₀ : ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)))
    (habs_2 : |ε - ε₀| ≤ 21 * κ⁻¹ * (1 + α ^ 2))
    (hδR_abs : |δR| ≤ (7 / 2 : ℝ) * (ε / t₀) ^ 2) :
    |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| +
      (|(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀)| +
        |κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))| +
        |(1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))|) ≤
      (77 + 37 * (α₀⁻¹ + 1)) * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  have ht₀ : 0 < t₀ := by rw [ht₀_def]; positivity
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα_ge
  have hε₀ : 0 < ε₀ := by rw [hε₀_def]; positivity
  have hsum_pos : 0 < ε + ε₀ := add_pos hε hε₀
  have hk_neg54 : κ ^ (-(5 / 4 : ℝ)) ≤ k₀ ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk₀ hκ (by norm_num)
  have hα_le_cube : α ≤ 1 + α ^ 3 := by
    by_cases hα1 : α ≤ 1 <;> nlinarith [pow_nonneg hα.le 3]
  have hα_mul_le : α * (1 + α ^ 2) ≤ 2 * (1 + α ^ 3) := by
    have h1 : 0 ≤ (α - 1) ^ 2 * (α + 2) := by positivity
    nlinarith only [h1, hα]
  have hκ_comb54 : κ⁻¹ * κ⁻¹ / κ ^ (-(3 / 4 : ℝ)) = κ ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hκ_pos, ← Real.rpow_sub hκ_pos]; norm_num
  have hlam_inv12 : (lam ^ (1 / 2 : ℝ))⁻¹ = lam ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hlam.le]
  have hT1 : |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| ≤
      21 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * κ⁻¹ * α ^ 2),
      abs_of_pos hsum_pos]
    have hquot : |ε - ε₀| / (ε + ε₀) ≤ 21 * κ⁻¹ * (1 + α ^ 2) / ε₀ :=
      div_le_div₀ (by positivity) habs_2 hε₀ (by linarith only [hε])
    calc (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * (|ε - ε₀| / (ε + ε₀))
        ≤ (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * (21 * κ⁻¹ * (1 + α ^ 2) / ε₀) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = (21 / 2 : ℝ) * (κ⁻¹ * κ⁻¹ / κ ^ (-(3 / 4 : ℝ))) *
            (α * (1 + α ^ 2)) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hε₀_def, div_eq_mul_inv (21 * κ⁻¹ * (1 + α ^ 2)), mul_inv, mul_inv, hlam_inv12]
          have hα_cancel : α ^ 2 * α⁻¹ = α := by rw [sq]; exact mul_inv_cancel_right₀ hα.ne' α
          calc (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * (21 * κ⁻¹ * (1 + α ^ 2) *
                ((κ ^ (-(3 / 4 : ℝ)))⁻¹ * α⁻¹ * lam ^ (-(1 / 2 : ℝ))))
              = (21 / 2 : ℝ) * (κ⁻¹ * κ⁻¹ / κ ^ (-(3 / 4 : ℝ))) *
                  ((α ^ 2 * α⁻¹) * (1 + α ^ 2)) * lam ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv (κ⁻¹ * κ⁻¹)]; ring
            _ = (21 / 2 : ℝ) * (κ⁻¹ * κ⁻¹ / κ ^ (-(3 / 4 : ℝ))) *
                  (α * (1 + α ^ 2)) * lam ^ (-(1 / 2 : ℝ)) := by rw [hα_cancel]
      _ ≤ 21 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb54]
          have h1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hk_neg54 (by norm_num : (0 : ℝ) ≤ 21 / 2))
            hα_mul_le (by positivity) (by positivity)
          calc (21 / 2 : ℝ) * κ ^ (-(5 / 4 : ℝ)) * (α * (1 + α ^ 2)) * lam ^ (-(1 / 2 : ℝ))
              ≤ (21 / 2 : ℝ) * k₀ ^ (-(5 / 4 : ℝ)) * (2 * (1 + α ^ 3)) * lam ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 21 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
  have hu₁_sq_le : (ε / t₀) ^ 2 ≤ 4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹ := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε / t₀) hε_div_t₀ 2
    have hκ_sq : (κ ^ (-(1 / 4 : ℝ))) ^ 2 = κ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ_pos.le]; norm_num
    have hlam_sq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]; norm_num [Real.rpow_neg_one]
    have hpow_eq : (2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) ^ 2 =
        4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹ := by
      rw [mul_pow, mul_pow, mul_pow, hκ_sq, hlam_sq]; ring
    linarith only [hsq, hpow_eq]
  have hT2a : |(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀)| ≤
      42 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (t₀ + ε) * κ⁻¹), abs_of_pos hsum_pos]
    have ht₀_ε : t₀ + ε ≤ 3 * t₀ := by
      have hlt : κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        have hκ_sq : (κ ^ (-(1 / 4 : ℝ))) ^ 2 = κ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ_pos.le]; norm_num
        have hlam_sq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
          rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]; norm_num [Real.rpow_neg_one]
        have hsq : (κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
          rw [mul_pow, mul_pow, hκ_sq, hlam_sq]
          have h1 := mul_le_mul_of_nonneg_left hmod (Real.rpow_nonneg hκ_pos.le (-(1 / 2 : ℝ)))
          rw [← mul_assoc, ← Real.rpow_add hκ_pos] at h1; norm_num at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlam.le)
          rw [mul_inv_cancel₀ hlam.ne'] at h2; linarith only [h2]
        nlinarith only [hsq, show 0 ≤ κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) by positivity]
      have h1 := mul_le_mul_of_nonneg_right hε_div_t₀ ht₀.le
      rw [div_mul_cancel₀ _ ht₀.ne'] at h1; nlinarith only [h1, hlt, ht₀]
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_right ht₀_ε (by positivity : 0 ≤ κ⁻¹))
      (hδR_abs.trans (mul_le_mul_of_nonneg_left hu₁_sq_le (by norm_num)))
      (abs_nonneg _) (by positivity)
    have hκ_comb54' : κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ * κ ^ (-(1 / 2 : ℝ)) / κ ^ (-(3 / 4 : ℝ)) =
        κ ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ_pos, ← Real.rpow_add hκ_pos,
        ← Real.rpow_sub hκ_pos]; norm_num
    have hlam_comb : lam * lam⁻¹ / lam ^ (1 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [mul_inv_cancel₀ hlam.ne', one_div, hlam_inv12]
    calc (t₀ + ε) * κ⁻¹ * |δR| / (ε + ε₀)
        ≤ (3 * t₀) * κ⁻¹ * ((7 / 2 : ℝ) * (4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹)) / ε₀ :=
          div_le_div₀ (by positivity) hnum hε₀ (by linarith only [hε])
      _ = 42 * (κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ * κ ^ (-(1 / 2 : ℝ)) / κ ^ (-(3 / 4 : ℝ))) *
            α * (lam * lam⁻¹ / lam ^ (1 / 2 : ℝ)) := by
          rw [ht₀_def, hε₀_def, div_eq_mul_inv, mul_inv, mul_inv]
          have hα_cancel : α ^ 2 * α⁻¹ = α := by rw [sq]; exact mul_inv_cancel_right₀ hα.ne' α
          calc 3 * (lam * κ ^ (-(1 / 2 : ℝ))) * κ⁻¹ *
                (7 / 2 * (4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹)) *
                ((κ ^ (-(3 / 4 : ℝ)))⁻¹ * α⁻¹ * (lam ^ (1 / 2 : ℝ))⁻¹)
              = 42 * (κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ * κ ^ (-(1 / 2 : ℝ)) / κ ^ (-(3 / 4 : ℝ))) *
                  (α ^ 2 * α⁻¹) * (lam * lam⁻¹ / lam ^ (1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]; ring
            _ = 42 * (κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ * κ ^ (-(1 / 2 : ℝ)) / κ ^ (-(3 / 4 : ℝ))) *
                  α * (lam * lam⁻¹ / lam ^ (1 / 2 : ℝ)) := by rw [hα_cancel]
      _ ≤ 42 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb54', hlam_comb]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_neg54 (by norm_num))
            hα_le_cube (by positivity) (by positivity)
  have hT2b : |κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))| ≤
      14 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_nonneg (by positivity)]
    have hnum : κ⁻¹ * cR * ε ^ 2 ≤ κ⁻¹ * (7 / 2 : ℝ) * (4 * ε₀ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcR_hi (by positivity : 0 ≤ κ⁻¹))
        (by nlinarith only [hε, hε_le_2ε₀]) (sq_nonneg ε) (by positivity)
    have hκ_comb54' : κ⁻¹ * κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ_pos, ← Real.rpow_sub hκ_pos]; norm_num
    have hlam_comb : lam ^ (1 / 2 : ℝ) / lam = lam ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num
    calc κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))
        ≤ κ⁻¹ * (7 / 2 : ℝ) * (4 * ε₀ ^ 2) / (t₀ * ε₀) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith only [hε]) ht₀.le)
      _ = 14 * (κ⁻¹ * κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) *
            α * (lam ^ (1 / 2 : ℝ) / lam) := by
          rw [ht₀_def, hε₀_def]; field_simp [hα.ne', (Real.rpow_pos_of_pos hκ_pos _).ne',
            (Real.rpow_pos_of_pos hlam _).ne']; ring
      _ ≤ 14 * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb54', hlam_comb]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_neg54 (by norm_num))
            hα_le_cube (by positivity) (by positivity)
  have hT2c : |(1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))| ≤
      37 * (α₀⁻¹ + 1) * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * κ⁻¹ * cR),
      abs_of_pos hsum_pos]
    have hquot : |ε - ε₀| / (ε + ε₀) ≤ 21 * κ⁻¹ * (1 + α ^ 2) / ε₀ :=
      div_le_div₀ (by positivity) habs_2 hε₀ (by linarith only [hε])
    have hα_frac : (1 + α ^ 2) / α ≤ (α₀⁻¹ + 1) * (1 + α ^ 3) := by
      rw [add_div, one_div, sq, mul_div_cancel_right₀ _ hα.ne']
      have hinv_α : α⁻¹ ≤ α₀⁻¹ := inv_anti₀ hα₀ hα_ge
      nlinarith [hinv_α, inv_nonneg.mpr hα₀.le, pow_nonneg hα.le 3]
    calc (1 / 2 : ℝ) * κ⁻¹ * cR * (|ε - ε₀| / (ε + ε₀))
        ≤ (1 / 2 : ℝ) * κ⁻¹ * (7 / 2 : ℝ) * (21 * κ⁻¹ * (1 + α ^ 2) / ε₀) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcR_hi (by positivity : 0 ≤ (1 / 2 : ℝ) * κ⁻¹))
            hquot (by positivity) (by positivity)
      _ = (147 / 4 : ℝ) * (κ⁻¹ * κ⁻¹ / κ ^ (-(3 / 4 : ℝ))) *
            ((1 + α ^ 2) / α) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hε₀_def, div_eq_mul_inv (21 * κ⁻¹ * (1 + α ^ 2)), mul_inv, mul_inv, hlam_inv12]
          rw [div_eq_mul_inv (κ⁻¹ * κ⁻¹), div_eq_mul_inv (1 + α ^ 2)]; ring
      _ ≤ 37 * k₀ ^ (-(5 / 4 : ℝ)) * ((α₀⁻¹ + 1) * (1 + α ^ 3)) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb54]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h147 : (147 / 4 : ℝ) * κ ^ (-(5 / 4 : ℝ)) ≤ 37 * k₀ ^ (-(5 / 4 : ℝ)) := by
            nlinarith only [hk_neg54, Real.rpow_nonneg hk₀.le (-(5 / 4 : ℝ))]
          exact mul_le_mul h147 hα_frac (by positivity) (by positivity)
      _ = 37 * (α₀⁻¹ + 1) * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
  linarith only [hT1, hT2a, hT2b, hT2c,
    show (21 + (42 + 14 + 37 * (α₀⁻¹ + 1))) * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) *
        lam ^ (-(1 / 2 : ℝ)) =
      (77 + 37 * (α₀⁻¹ + 1)) * k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) by ring]

private lemma largeLifetime_three_term_moderate {k₀ α₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β)
    (hlam : 0 < lam) (hxc3 : 0 < xc3) (hκ : k₀ ≤ k - ℓ⁻¹)
    (hα_ge : α₀ ≤ largeLifetimeAlpha k lam ℓ) (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam) :
    |largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
      (largeLifetimeAsympProfile k lam ℓ +
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
          (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
            (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam))))| ≤
      (77 + 37 * (α₀⁻¹ + 1)) * k₀ ^ (-(5 / 4 : ℝ)) *
        (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = k - ℓ⁻¹ := ⟨_, rfl⟩
  have hκ_pos : 0 < κ := by rw [hκ_def]; exact lt_of_lt_of_le hk₀ hκ
  obtain ⟨t₀, ht₀_def⟩ : ∃ x : ℝ, x = lam * κ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have ht₀ : 0 < t₀ := by rw [ht₀_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀ := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = largeLifetimeAlpha k lam ℓ := ⟨_, rfl⟩
  rw [← hα_def] at hα_ge
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα_ge
  have hε₀ : 0 < ε₀ := by rw [hε₀_def]; positivity
  obtain ⟨cR, hcR_def⟩ :
      ∃ x : ℝ, x = 3 / 2 + 2 * β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam)) := ⟨_, rfl⟩
  have hcR_nn : 0 ≤ cR := by rw [hcR_def]; positivity
  have hcR_hi : cR ≤ 7 / 2 := by
    have hfrac : β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hcR_eq : cR = 3 / 2 + 2 * (β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam))) := by rw [hcR_def]; ring
    linarith only [hfrac, hcR_eq]
  obtain ⟨c₃, hc₃_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 - (1 / 2 : ℝ) * κ⁻¹ * cR := ⟨_, rfl⟩
  have hdiff_id : largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
      (largeLifetimeAsympProfile k lam ℓ +
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
          (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
            (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam)))) = ε - ε₀ - c₃ := by
    rw [largeLifetimeAsympProfile_apply, ← hκ_def, ← hα_def, ← hcR_def,
      hε_def, hc₃_def, hε₀_def, ht₀_def]; ring
  rw [hdiff_id, ← hα_def]
  obtain ⟨hε_le_2ε₀, hε_div_t₀, habs_2⟩ :=
    largeLifetime_moderate_alpha_step hv hD hk hβ hlam hxc3 hcond hmod
  rw [← hκ_def, ← ht₀_def, ← hε_def, ← hα_def] at hε_le_2ε₀ hε_div_t₀ habs_2
  rw [← hε₀_def] at hε_le_2ε₀ habs_2
  obtain ⟨hε, _, _, _, hquad⟩ :=
    largeLifetime_eps_bounds hv hD hk hβ hlam hxc3 hcond
  rw [← hκ_def, ← ht₀_def, ← hε_def] at hε hquad
  rw [← hα_def] at hquad
  rw [← hε₀_def] at hquad
  obtain ⟨u₁, hu₁_def⟩ : ∃ x : ℝ, x = ε / t₀ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂_def⟩ : ∃ x : ℝ, x = β * v * D * ε / (xc3 + β * v * D * t₀) := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ x : ℝ, x = (3 / 2 : ℝ) * Real.log (1 + u₁) + 2 * Real.log (1 + u₂) :=
    ⟨_, rfl⟩
  rw [← hu₁_def, ← hu₂_def, ← hR_def] at hquad
  have hcR_u₁ : cR * u₁ = (3 / 2 : ℝ) * u₁ + 2 * u₂ := by
    rw [hcR_def, hu₁_def, hu₂_def, ht₀_def]
    field_simp [ht₀.ne', (by positivity : xc3 + β * v * D * (lam * κ ^ (-(1 / 2 : ℝ))) ≠ 0)]
  obtain ⟨δR, hδR_def⟩ : ∃ x : ℝ, x = R - cR * u₁ := ⟨_, rfl⟩
  have hδR_abs : |δR| ≤ (7 / 2 : ℝ) * (ε / t₀) ^ 2 := by
    have hid : δR = (3 / 2 : ℝ) * (Real.log (1 + u₁) - u₁) + 2 * (Real.log (1 + u₂) - u₂) := by
      rw [hδR_def, hR_def]; linarith only [hcR_u₁]
    have hu₂_le : u₂ ≤ u₁ := by
      rw [hu₁_def, hu₂_def, div_le_div_iff₀ (by positivity) ht₀]
      have hprod_nn : 0 ≤ β * v * D := by positivity
      nlinarith only [hε, hxc3, hprod_nn]
    have hu₁_nn : 0 ≤ u₁ := by rw [hu₁_def]; positivity
    have hu₂_nn : 0 ≤ u₂ := by rw [hu₂_def]; positivity
    have hsq : u₂ ^ 2 ≤ u₁ ^ 2 := by nlinarith only [hu₂_le, hu₂_nn]
    rw [hid, ← hu₁_def]
    calc |(3 / 2 : ℝ) * (Real.log (1 + u₁) - u₁) + 2 * (Real.log (1 + u₂) - u₂)|
        ≤ (3 / 2 : ℝ) * |Real.log (1 + u₁) - u₁| + 2 * |Real.log (1 + u₂) - u₂| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (3 / 2 : ℝ) * u₁ ^ 2 + 2 * u₁ ^ 2 := by
          linarith only [abs_log_one_add_sub_self_le hu₁_nn,
            abs_log_one_add_sub_self_le hu₂_nn, hsq]
      _ = (7 / 2 : ℝ) * u₁ ^ 2 := by ring
  have hR_split : R = cR * (ε / t₀) + δR := by rw [hδR_def, hu₁_def]; ring
  rw [largeLifetime_three_term_alg_decomp hκ_pos ht₀ hε hε₀ hc₃_def hR_split hquad]
  have htri : |((1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))) -
      ((t₀ + ε) * κ⁻¹ * δR / (ε + ε₀) +
        κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀)) +
        (1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀)))| ≤
      |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| +
      (|(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀)| +
        |κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))| +
        |(1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))|) := by
    calc |((1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))) -
          ((t₀ + ε) * κ⁻¹ * δR / (ε + ε₀) +
            κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀)) +
            (1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀)))|
        ≤ |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| +
            |(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀) +
              κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀)) +
              (1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))| := abs_sub _ _
      _ ≤ |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| +
            (|(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀) + κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))| +
              |(1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))|) :=
            add_le_add_right (abs_add_le _ _) _
      _ ≤ |(1 / 2 : ℝ) * κ⁻¹ * α ^ 2 * ((ε - ε₀) / (ε + ε₀))| +
            (|(t₀ + ε) * κ⁻¹ * δR / (ε + ε₀)| +
              |κ⁻¹ * cR * ε ^ 2 / (t₀ * (ε + ε₀))| +
              |(1 / 2 : ℝ) * κ⁻¹ * cR * ((ε - ε₀) / (ε + ε₀))|) :=
            add_le_add_right (add_le_add_left (abs_add_le _ _) _) _
  have hmod_κ : α ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam := by rw [hκ_def, hα_def]; exact hmod
  exact htri.trans (largeLifetime_three_term_remainder_bound hk₀ hα₀ hlam hκ_pos
    (by rw [hκ_def]; exact hκ) hα_ge hmod_κ ht₀_def hε₀_def hε hcR_nn hcR_hi
    hε_le_2ε₀ hε_div_t₀ habs_2 hδR_abs)

private lemma largeLifetime_three_term_large {k₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β)
    (hlam_ge : 1 ≤ lam) (hxc3 : 0 < xc3) (hκ : k₀ ≤ k - ℓ⁻¹)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam < (largeLifetimeAlpha k lam ℓ) ^ 2) :
    |largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
      (largeLifetimeAsympProfile k lam ℓ +
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
          (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
            (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam))))| ≤
      ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀ ^ (-(5 / 4 : ℝ)) *
        (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ, x = k - ℓ⁻¹ := ⟨_, rfl⟩
  have hκ_pos : 0 < κ := by rw [hκ_def]; exact lt_of_lt_of_le hk₀ hκ
  have hinv_le : κ⁻¹ ≤ k₀⁻¹ := by rw [hκ_def]; exact inv_anti₀ hk₀ hκ
  have hk_neg14 : κ ^ (-(1 / 4 : ℝ)) ≤ k₀ ^ (-(1 / 4 : ℝ)) := by
    rw [hκ_def]; exact Real.rpow_le_rpow_of_nonpos hk₀ hκ (by norm_num)
  obtain ⟨t₀, ht₀_def⟩ : ∃ x : ℝ, x = lam * κ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀ := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = largeLifetimeAlpha k lam ℓ := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hα_def]; exact largeLifetimeAlpha_pos hk hlam hcond
  have hε₀ : 0 < ε₀ := by rw [hε₀_def]; positivity
  have hε : 0 < ε := by
    rw [hε_def, ht₀_def, hκ_def]
    exact sub_pos.mpr (largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond)
  obtain ⟨cR, hcR_def⟩ :
      ∃ x : ℝ, x = 3 / 2 + 2 * β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam)) := ⟨_, rfl⟩
  have hcR_nn : 0 ≤ cR := by rw [hcR_def]; positivity
  have hcR_hi : cR ≤ 7 / 2 := by
    have hfrac : β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hcR_eq : cR = 3 / 2 + 2 * (β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam) /
        (xc3 + β * v * D * (κ ^ (-(1 / 2 : ℝ)) * lam))) := by rw [hcR_def]; ring
    linarith only [hfrac, hcR_eq]
  obtain ⟨c₃, hc₃_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 - (1 / 2 : ℝ) * κ⁻¹ * cR := ⟨_, rfl⟩
  have hdiff_id : largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
      (largeLifetimeAsympProfile k lam ℓ +
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
        (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
          (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
            (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam)))) = ε - ε₀ - c₃ := by
    rw [largeLifetimeAsympProfile_apply, ← hκ_def, ← hα_def, ← hcR_def,
      hε_def, hc₃_def, hε₀_def, ht₀_def]; ring
  rw [hdiff_id, ← hα_def]
  obtain ⟨hε_le, hε₀_le, hlam12⟩ :=
    largeLifetime_large_alpha_step hv hD hk hβ hlam hxc3 hcond hmod
  rw [← hκ_def] at hε_le hε₀_le hlam12
  rw [← ht₀_def, ← hε_def] at hε_le
  rw [← hα_def] at hε_le hε₀_le hlam12
  rw [← hε₀_def] at hε₀_le
  have hα_sq_bd : α ^ 2 ≤ k₀ ^ (-(1 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    have h1 : 1 ≤ κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hlam12 (Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ)))
      rw [← Real.rpow_add hlam] at hmul; norm_num at hmul; exact hmul
    calc α ^ 2 = α ^ 2 * 1 := (mul_one _).symm
      _ ≤ α ^ 2 * (κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
      _ = κ ^ (-(1 / 4 : ℝ)) * α ^ 3 * lam ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ k₀ ^ (-(1 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hk_neg14 (by linarith) (by positivity) (by positivity)) (by positivity)
  have h1_le : 1 ≤ k₀ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by
    have hk12 : k₀ ^ (1 / 2 : ℝ) ≤ κ ^ (1 / 2 : ℝ) := by
      rw [hκ_def]; exact Real.rpow_le_rpow hk₀.le hκ (by norm_num)
    have hmod_κ : κ ^ (1 / 2 : ℝ) * lam < α ^ 2 := by rw [hκ_def, hα_def]; exact hmod
    have hmul : k₀ ^ (1 / 2 : ℝ) ≤ α ^ 2 := by
      calc k₀ ^ (1 / 2 : ℝ) = k₀ ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ κ ^ (1 / 2 : ℝ) * lam :=
            mul_le_mul hk12 hlam_ge zero_le_one (Real.rpow_nonneg hκ_pos.le _)
        _ ≤ α ^ 2 := hmod_κ.le
    have h2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hk₀.le (-(1 / 2 : ℝ)))
    rw [← Real.rpow_add hk₀] at h2; norm_num at h2; exact h2
  have hc₃_abs : |c₃| ≤ (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 + (7 / 4 : ℝ) * κ⁻¹ := by
    have hcr_bd : (1 / 2 : ℝ) * κ⁻¹ * cR ≤ (7 / 4 : ℝ) * κ⁻¹ := by
      nlinarith only [hcR_hi, inv_nonneg.mpr hκ_pos.le]
    have hcr_nn : 0 ≤ (1 / 2 : ℝ) * κ⁻¹ * cR := by positivity
    have ha_nn : 0 ≤ (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 := by positivity
    rw [hc₃_def, abs_le]
    exact ⟨by linarith only [hcr_bd, hcr_nn, ha_nn], by linarith only [hcr_bd, hcr_nn, ha_nn]⟩
  have hκ_comb54' : k₀⁻¹ * k₀ ^ (-(1 / 4 : ℝ)) = k₀ ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hk₀]; norm_num
  have hε_abs : |ε - ε₀| ≤ ε + ε₀ := by
    rw [abs_le]; constructor <;> linarith only [hε, hε₀]
  have hstep1 : |ε - ε₀ - c₃| ≤
      (ε + ε₀) + ((1 / 2 : ℝ) * κ⁻¹ * α ^ 2 + (7 / 4 : ℝ) * κ⁻¹) := by
    linarith only [abs_sub (ε - ε₀) c₃, hε_abs, hc₃_abs]
  have hstep2 : (ε + ε₀) + ((1 / 2 : ℝ) * κ⁻¹ * α ^ 2 + (7 / 4 : ℝ) * κ⁻¹) ≤
      (7 / 2 : ℝ) * κ⁻¹ * α ^ 2 + (7 / 4 : ℝ) * κ⁻¹ := by
    linarith only [hε_le, hε₀_le]
  have hstep3 : (7 / 2 : ℝ) * κ⁻¹ * α ^ 2 + (7 / 4 : ℝ) * κ⁻¹ ≤
      ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹ * α ^ 2 := by
    have hinv_α := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg α)
    have hinv_1 := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ (7 / 4 : ℝ) * k₀⁻¹)
    have hinv_k : (7 / 4 : ℝ) * κ⁻¹ ≤ (7 / 4 : ℝ) * k₀⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    linarith only [hinv_α, hinv_1, hinv_k,
      show (7 / 4 : ℝ) * k₀⁻¹ * 1 = (7 / 4 : ℝ) * k₀⁻¹ by ring,
      show ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹ * α ^ 2 =
        (7 / 2 : ℝ) * k₀⁻¹ * α ^ 2 + (7 / 4 : ℝ) * k₀⁻¹ * (k₀ ^ (-(1 / 2 : ℝ)) * α ^ 2) by ring]
  have hstep4 : ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹ * α ^ 2 ≤
      ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) *
        k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hα_sq_bd
      (by positivity : 0 ≤ ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹)
    calc ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹ * α ^ 2
        ≤ ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) * k₀⁻¹ *
            (k₀ ^ (-(1 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ))) := h1
      _ = ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) *
            (k₀⁻¹ * k₀ ^ (-(1 / 4 : ℝ))) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
      _ = ((7 / 2 : ℝ) + (7 / 4 : ℝ) * k₀ ^ (-(1 / 2 : ℝ))) *
            k₀ ^ (-(5 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by rw [hκ_comb54']
  linarith only [hstep1, hstep2, hstep3, hstep4]

/-- Sharp three-term asymptotic expansion of `t^p_\infty` for large fluorescence lifetime: when
`k - ℓ⁻¹ ≥ k₀ > 0`, `α_λ ≥ α₀ > 0`, and `λ ≥ 1`, expanding the logarithmic and Robin terms of
`\eqref{NonlinearScheme}` to `O(α_λ λ^{-1/2})` yields an `O(1)` shift
`(1/2)(k - ℓ⁻¹)^{-1} α_λ^2 - (1/2)(k - ℓ⁻¹)^{-1} c_R`, leaving a remainder bounded by
`C (1 + α_λ^3) λ^{-1/2}` uniformly in `x_{c3} > 0`. -/
theorem largeLifetimeApproxPeakTime_asymp_three_term {k₀ α₀ : ℝ} (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ {v D k β lam xc3 ℓ : ℝ},
      0 < v → 0 < D → 0 < k → 0 ≤ β → 1 ≤ lam → 0 < xc3 →
      k₀ ≤ k - ℓ⁻¹ → α₀ ≤ largeLifetimeAlpha k lam ℓ →
      LargeLifetimeCondition k lam ℓ →
      |largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
        (largeLifetimeAsympProfile k lam ℓ +
          (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
          (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
            (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
              (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam))))| ≤
        C * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  refine ⟨(77 + 37 * (α₀⁻¹ + 1) + 2 * k₀ ^ (-(1 / 2 : ℝ))) * k₀ ^ (-(5 / 4 : ℝ)),
    by positivity, ?_⟩
  intro v D k β lam xc3 ℓ hv hD hk hβ hlam_ge hxc3 hκ hα_ge hcond
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge
  have hα_cub_nn : 0 ≤ 1 + (largeLifetimeAlpha k lam ℓ) ^ 3 :=
    add_nonneg zero_le_one (pow_nonneg (largeLifetimeAlpha_pos hk hlam hcond).le 3)
  by_cases hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam
  · refine
      (largeLifetime_three_term_moderate hk₀ hα₀ hv hD hk hβ hlam hxc3 hκ hα_ge hcond hmod).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hα_cub_nn)
      (by positivity)
    linarith only [show 0 ≤ k₀ ^ (-(1 / 2 : ℝ)) by positivity]
  · push Not at hmod
    refine (largeLifetime_three_term_large hk₀ hv hD hk hβ hlam_ge hxc3 hκ hcond hmod).trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hα_cub_nn)
      (by positivity)
    linarith only [show 0 ≤ α₀⁻¹ by positivity, show 0 ≤ k₀ ^ (-(1 / 2 : ℝ)) by positivity]

/-- Bounded-`\alpha_\lambda` corollary of `largeLifetimeApproxPeakTime_asymp_three_term`: when
`\alpha_0 \le \alpha_\lambda \le A`, the three-term remainder is `O(\lambda^{-1/2})`. -/
theorem largeLifetimeApproxPeakTime_asymp_three_term_of_alpha_le {k₀ α₀ A : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ {v D k β lam xc3 ℓ : ℝ},
      0 < v → 0 < D → 0 < k → 0 ≤ β → 1 ≤ lam → 0 < xc3 →
      k₀ ≤ k - ℓ⁻¹ → α₀ ≤ largeLifetimeAlpha k lam ℓ →
      largeLifetimeAlpha k lam ℓ ≤ A →
      LargeLifetimeCondition k lam ℓ →
      |largeLifetimeApproxPeakTime v D k β lam xc3 ℓ -
        (largeLifetimeAsympProfile k lam ℓ +
          (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 -
          (1 / 2 : ℝ) * (k - ℓ⁻¹)⁻¹ *
            (3 / 2 + 2 * β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam) /
              (xc3 + β * v * D * ((k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam))))| ≤
        C * lam ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hmain⟩ := largeLifetimeApproxPeakTime_asymp_three_term hk₀ hα₀
  refine ⟨C₀ * (1 + A ^ 3), by positivity, ?_⟩
  intro v D k β lam xc3 ℓ hv hD hk hβ hlam hxc3 hκ hα_lo hα_hi hcond
  have h1 := hmain hv hD hk hβ hlam hxc3 hκ hα_lo hcond
  have hcube : 1 + (largeLifetimeAlpha k lam ℓ) ^ 3 ≤ 1 + A ^ 3 := by
    linarith [pow_le_pow_left₀ (le_trans hα₀.le hα_lo) hα_hi 3]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcube hC₀.le) (by positivity))

/-! ### Exact counterexamples to `\eqref{asympofpeak2}` -/

/-- Counterexample showing that `\eqref{asympofpeak2}` fails when `ℓ = λ`
(`\alpha_\lambda \to \infty`): setting `v = D = k = \beta = 1` and `x_{c3} = ℓ = \lambda`,
we have `\alpha_\lambda^2 \sim \frac{1}{2}\log \lambda \to \infty` and
`|t^p_\infty - t_{\mathrm{peak}}^l| \to \infty > C \lambda^{-1/2}`. -/
theorem largeLifetimeApproxPeakTime_asymp_counterexample_unbounded_alpha :
    ∀ C Λ₀ : ℝ, ∃ lam : ℝ, 0 < lam ∧ Λ₀ ≤ lam ∧ LargeLifetimeCondition 1 lam lam ∧
      C * lam ^ (-(1 / 2 : ℝ)) <
        |largeLifetimeApproxPeakTime 1 1 1 1 lam lam lam -
          largeLifetimeAsympProfile 1 lam lam| := by
  intro C Λ₀
  have hpi_lt4 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp Real.tendsto_log_atTop
    (2 * (max (max C 0) 120 + Real.log 4)))
  obtain ⟨lam, hlam100, hlam_Λ₀, hlam_L₁⟩ :
      ∃ lam : ℝ, 100 ≤ lam ∧ Λ₀ ≤ lam ∧ L₁ ≤ lam :=
    ⟨max (max Λ₀ 100) L₁, le_trans (le_max_right Λ₀ 100) (le_max_left _ L₁),
      le_trans (le_max_left Λ₀ 100) (le_max_left _ L₁), le_max_right _ L₁⟩
  have hlam_pos : 0 < lam := by linarith
  have hκ_ge : (1 / 2 : ℝ) ≤ 1 - lam⁻¹ := by
    have : lam⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hlam100
    linarith
  have hκ_pos : 0 < 1 - lam⁻¹ := by linarith
  have hκ_le1 : 1 - lam⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr hlam_pos.le]
  have hκ_rpow_le : (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) ≤ 2 := rpow_neg_three_quarters_le_two hκ_ge
  have hlam_neg12 : lam ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 := by
    have h1 : lam ^ (-(1 / 2 : ℝ)) ≤ (100 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hlam100 (by norm_num)
    have h2 : ((100 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((100 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (-(1 / 2 : ℝ))]
  have hq_eq : Real.sqrt Real.pi * lam⁻¹ * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
      Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) := by
    have hlam_pow : lam⁻¹ * lam ^ (1 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; norm_num
    calc Real.sqrt Real.pi * lam⁻¹ * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
        = Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * (lam⁻¹ * lam ^ (1 / 2 : ℝ)) := by ring
      _ = Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hlam_pow]
  have hprod_lt4 : Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) < 4 := by
    nlinarith only [hpi_lt4, hκ_rpow_le, Real.sqrt_nonneg Real.pi,
      Real.rpow_nonneg hκ_pos.le (-(3 / 4 : ℝ))]
  have hq_lt : Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) <
      4 * lam ^ (-(1 / 2 : ℝ)) := mul_lt_mul_of_pos_right hprod_lt4 (by positivity)
  have hcond : LargeLifetimeCondition 1 lam lam := by
    rw [largeLifetimeCondition_iff]
    refine ⟨by norm_num; linarith, ?_⟩
    have h1 : Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) ≤
        4 * (1 / 10 : ℝ) := by nlinarith [show 0 ≤ lam ^ (-(1 / 2 : ℝ)) by positivity]
    have h2 : (Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) * lam ≤
        (2 / 5 : ℝ) * lam := mul_le_mul_of_nonneg_right (by linarith) hlam_pos.le
    have h3 : Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
        (Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) * lam := by
      rw [← hq_eq]; field_simp [hlam_pos.ne']
    linarith
  have hα_sq_ge : (1 / 2 : ℝ) * Real.log lam - Real.log 4 ≤ (largeLifetimeAlpha 1 lam lam) ^ 2 := by
    have hlog_lt := Real.log_lt_log (by positivity) hq_lt
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hκ_rpow_ne : (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hκ_pos _).ne'
    have hlam_rpow_ne : lam ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
    rw [Real.log_mul (mul_ne_zero hpi_ne hκ_rpow_ne) hlam_rpow_ne,
      Real.log_mul hpi_ne hκ_rpow_ne, Real.log_rpow hlam_pos,
      Real.log_mul (by norm_num) hlam_rpow_ne, Real.log_rpow hlam_pos] at hlog_lt
    have hsq := sq_largeLifetimeAlpha one_pos hlam_pos hcond
    rw [hq_eq, Real.log_mul (mul_ne_zero hpi_ne hκ_rpow_ne) hlam_rpow_ne,
      Real.log_mul hpi_ne hκ_rpow_ne, Real.log_rpow hlam_pos] at hsq
    linarith only [hlog_lt, hsq]
  have hα_sq_big : max (max C 0) 120 ≤ (largeLifetimeAlpha 1 lam lam) ^ 2 := by
    linarith [hL₁ lam hlam_L₁]
  have hα_sq_120 : 120 ≤ (largeLifetimeAlpha 1 lam lam) ^ 2 :=
    le_trans (le_max_right _ 120) hα_sq_big
  set κ := (1 : ℝ) - lam⁻¹
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = largeLifetimeApproxPeakTime 1 1 1 1 lam lam lam - t₀ :=
    ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = largeLifetimeAlpha 1 lam lam := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀_def⟩ : ∃ ε₀ : ℝ, ε₀ = κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hα_sq_120' : 120 ≤ α ^ 2 := by rw [hα_def]; exact hα_sq_120
  have hC_le1 : C ≤ α ^ 2 := by
    rw [hα_def]; exact le_trans (le_max_left C 0) (le_trans (le_max_left _ 120) hα_sq_big)
  have hα_pos : 0 < α := by rw [hα_def]; exact largeLifetimeAlpha_pos one_pos hlam_pos hcond
  have hε₀_pos : 0 < ε₀ := by rw [hε₀_def]; positivity
  obtain ⟨hε_pos, hR_nn, hR_le, hlog, hquad⟩ :=
    largeLifetime_eps_bounds one_pos one_pos one_pos zero_le_one hlam_pos hlam_pos hcond
  have ht₀_eq : lam * (1 - lam⁻¹) ^ (-(1 / 2 : ℝ)) = t₀ := rfl
  simp only [ht₀_eq, ← hε_def, ← hα_def] at hε_pos hR_nn hR_le hlog hquad
  rw [← hε₀_def] at hquad
  have ht₀_pos : 0 < t₀ := by positivity
  have hmod : α ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam := by
    have hq_ge : lam⁻¹ ≤
        Real.sqrt Real.pi * lam⁻¹ * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
      have hpi1 : 1 ≤ Real.sqrt Real.pi := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have hκ1 : 1 ≤ (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hκ_pos hκ_le1 (by norm_num)
      have hlam1 : 1 ≤ lam ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hprod : 1 ≤ Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpi1 hκ1) hlam1
      calc lam⁻¹ = 1 * lam⁻¹ := (one_mul _).symm
        _ ≤ Real.sqrt Real.pi * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) * lam⁻¹ :=
          mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hlam_pos.le)
        _ = Real.sqrt Real.pi * lam⁻¹ * (1 - lam⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by ring
    have hα_upper : α ^ 2 ≤ Real.log lam := by
      rw [hα_def, sq_largeLifetimeAlpha one_pos hlam_pos hcond]
      have hlog_le := Real.log_le_log (inv_pos.mpr hlam_pos) hq_ge
      rw [Real.log_inv] at hlog_le; linarith
    have hlog_half : Real.log lam ≤ (1 / 2 : ℝ) * lam := by
      set s := lam ^ (1 / 2 : ℝ)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hlam_pos _
      have hs_sq : s ^ 2 = lam := by
        dsimp [s]; rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le]; norm_num
      have hlog_s : Real.log lam = 2 * Real.log s := by
        rw [← hs_sq, Real.log_pow]; push_cast; ring
      have hlog_le_s := Real.log_le_sub_one_of_pos hs_pos
      have hquad_nn : 0 ≤ (s - 2) ^ 2 := sq_nonneg (s - 2)
      nlinarith only [hlog_s, hlog_le_s, hquad_nn, hs_sq]
    have hκ12 : (1 / 2 : ℝ) ≤ κ ^ (1 / 2 : ℝ) := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ (κ ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (κ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hκ_pos.le]; norm_num; linarith
      nlinarith [Real.rpow_nonneg hκ_pos.le (1 / 2 : ℝ)]
    have hκ12_lam : (1 / 2 : ℝ) * lam ≤ κ ^ (1 / 2 : ℝ) * lam :=
      mul_le_mul_of_nonneg_right hκ12 hlam_pos.le
    linarith only [hα_upper, hlog_half, hκ12_lam]
  have hmod' : (largeLifetimeAlpha 1 lam lam) ^ 2 ≤ (1 - lam⁻¹) ^ (1 / 2 : ℝ) * lam := by
    rw [← hα_def]; exact hmod
  obtain ⟨_, hε_div_t₀, _⟩ :=
    largeLifetime_moderate_alpha_step one_pos one_pos one_pos zero_le_one
      hlam_pos hlam_pos hcond hmod'
  simp only [ht₀_eq, ← hε_def, ← hα_def] at hε_div_t₀
  clear hmod'
  have hε_le_2t₀ : ε ≤ 2 * t₀ := by
    have hlt : κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have hκ_sq : (κ ^ (-(1 / 4 : ℝ))) ^ 2 = κ ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ_pos.le]; norm_num
      have hlam_sq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
        rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le]
        norm_num [Real.rpow_neg_one]
      have hsq : (κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
        rw [mul_pow, mul_pow, hκ_sq, hlam_sq]
        have h1 := mul_le_mul_of_nonneg_left hmod (Real.rpow_nonneg hκ_pos.le (-(1 / 2 : ℝ)))
        rw [← mul_assoc, ← Real.rpow_add hκ_pos] at h1; norm_num at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlam_pos.le)
        rw [mul_inv_cancel₀ hlam_pos.ne'] at h2; linarith
      have hnonneg : 0 ≤ κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [hsq, hnonneg]
    have h1 := mul_le_mul_of_nonneg_right hε_div_t₀ ht₀_pos.le
    rw [div_mul_cancel₀ _ ht₀_pos.ne'] at h1
    nlinarith only [h1, hlt, ht₀_pos]
  have hinv_ge : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ_pos).mpr hκ_le1
  have hinv_le : κ⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hκ_ge; norm_num at this; exact this
  have hε_gt_ε₀ : ε₀ < ε := by
    by_contra hle; push Not at hle
    have hsq : ε ^ 2 - ε₀ ^ 2 ≤ 0 := by nlinarith only [hle, hε_pos, hε₀_pos]
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hε_le_2t₀] : t₀ + ε ≤ 3 * t₀)
      (by positivity : 0 ≤ κ⁻¹)
    have h3 := mul_le_mul h2 hR_le hR_nn (by positivity)
    have h4 : (3 * t₀) * κ⁻¹ * ((7 / 2 : ℝ) * (ε / t₀)) = (ε * κ⁻¹) * (21 / 2 : ℝ) := by
      field_simp [ht₀_pos.ne']; ring
    have hmul_le : (ε * κ⁻¹) * α ^ 2 ≤ (ε * κ⁻¹) * (21 / 2 : ℝ) := by
      calc (ε * κ⁻¹) * α ^ 2
          = (ε ^ 2 - ε₀ ^ 2) + (t₀ + ε) * κ⁻¹ *
              ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
                2 * Real.log (1 + 1 * 1 * 1 * ε / (lam + 1 * 1 * 1 * t₀))) := by
            rw [hquad]; ring
        _ ≤ 0 + (3 * t₀) * κ⁻¹ * ((7 / 2 : ℝ) * (ε / t₀)) := add_le_add hsq h3
        _ = (ε * κ⁻¹) * (21 / 2 : ℝ) := by rw [zero_add, h4]
    have h5 : α ^ 2 ≤ 21 / 2 := le_of_mul_le_mul_left hmul_le (by positivity)
    linarith only [h5, hα_sq_120']
  have hsum_pos : 0 < ε + ε₀ := add_pos hε_pos hε₀_pos
  have hε_sub_gt : (1 / 2 : ℝ) * α ^ 2 - 42 < ε - ε₀ := by
    have h1 : ε - ε₀ = (ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ *
        ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
          2 * Real.log (1 + 1 * 1 * 1 * ε / (lam + 1 * 1 * 1 * t₀)))) / (ε + ε₀) := by
      rw [eq_div_iff hsum_pos.ne', show (ε - ε₀) * (ε + ε₀) = ε ^ 2 - ε₀ ^ 2 by ring, hquad]
    have h2 : (1 / 2 : ℝ) * α ^ 2 < ε * κ⁻¹ * α ^ 2 / (ε + ε₀) := by
      rw [lt_div_iff₀ hsum_pos]
      have hκ_α : α ^ 2 ≤ κ⁻¹ * α ^ 2 := le_mul_of_one_le_left (sq_nonneg α) hinv_ge
      have h1_lt : (1 / 2 : ℝ) * α ^ 2 * (ε + ε₀) < ε * α ^ 2 := by
        have hpos : 0 < (1 / 2 : ℝ) * (ε - ε₀) * α ^ 2 := by
          have : 0 < ε - ε₀ := sub_pos.mpr hε_gt_ε₀
          have : 0 < α ^ 2 := sq_pos_of_pos hα_pos
          positivity
        linarith only [hpos,
          show ε * α ^ 2 - (1 / 2 : ℝ) * α ^ 2 * (ε + ε₀) =
            (1 / 2 : ℝ) * (ε - ε₀) * α ^ 2 by ring]
      have h2_le : ε * α ^ 2 ≤ ε * κ⁻¹ * α ^ 2 := by
        calc ε * α ^ 2 ≤ ε * (κ⁻¹ * α ^ 2) := mul_le_mul_of_nonneg_left hκ_α hε_pos.le
          _ = ε * κ⁻¹ * α ^ 2 := by ring
      exact lt_of_lt_of_le h1_lt h2_le
    have h3 : (t₀ + ε) * κ⁻¹ *
        ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
          2 * Real.log (1 + 1 * 1 * 1 * ε / (lam + 1 * 1 * 1 * t₀))) / (ε + ε₀) ≤ 42 := by
      rw [div_le_iff₀ hsum_pos]
      have hnum := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith only [hε_le_2t₀] : t₀ + ε ≤ 3 * t₀)
          (by positivity : 0 ≤ κ⁻¹))
        hR_le hR_nn (by positivity)
      have heq : (3 * t₀) * κ⁻¹ * ((7 / 2 : ℝ) * (ε / t₀)) = (21 / 2 : ℝ) * κ⁻¹ * ε := by
        field_simp [ht₀_pos.ne']; ring
      have hκ_nn : 0 ≤ κ⁻¹ := by positivity
      have hε_nn : 0 ≤ ε := hε_pos.le
      have hrhs : (21 / 2 : ℝ) * κ⁻¹ * ε ≤ 42 * (ε + ε₀) := by
        nlinarith only [hinv_le, hε_gt_ε₀, hε_pos, hε₀_pos, hκ_nn, hε_nn]
      exact le_trans (le_trans hnum (le_of_eq heq)) hrhs
    calc (1 / 2 : ℝ) * α ^ 2 - 42
        < ε * κ⁻¹ * α ^ 2 / (ε + ε₀) +
            (-((t₀ + ε) * κ⁻¹ * ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
              2 * Real.log (1 + 1 * 1 * 1 * ε / (lam + 1 * 1 * 1 * t₀))) / (ε + ε₀))) :=
          add_lt_add_of_lt_of_le h2 (neg_le_neg h3)
      _ = (ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ *
            ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
              2 * Real.log (1 + 1 * 1 * 1 * ε / (lam + 1 * 1 * 1 * t₀)))) / (ε + ε₀) := by
          rw [← sub_eq_add_neg, sub_div]
      _ = ε - ε₀ := h1.symm
  refine ⟨lam, hlam_pos, hlam_Λ₀, hcond, ?_⟩
  have hdiff_id : largeLifetimeApproxPeakTime 1 1 1 1 lam lam lam -
      largeLifetimeAsympProfile 1 lam lam = ε - ε₀ := by
    rw [largeLifetimeAsympProfile_apply, hε_def, hε₀_def, ← hα_def]; dsimp [t₀, κ]; ring
  rw [hdiff_id]
  have hC_bd : C * lam ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * α ^ 2 - 42 := by
    have hC_le := mul_le_mul hC_le1 hlam_neg12 (by positivity) (sq_nonneg α)
    linarith only [hC_le, hα_sq_120']
  exact lt_of_le_of_lt hC_bd (lt_of_lt_of_le hε_sub_gt (le_abs_self _))

/-- Counterexample showing that `\eqref{asympofpeak2}` fails even when `\alpha_\lambda` is bounded
away from `0` and `\infty`: taking `\ell = 4 \sqrt{\pi} \lambda^{1/2}` and
`v = D = k = \beta = 1, x_{c3} = \lambda`, we have `4/5 \le \alpha_\lambda \le 6/5` while
`|t^p_\infty - t_{\mathrm{peak}}^l| > 1/4 > C \lambda^{-1/2}` for large `\lambda`. -/
theorem largeLifetimeApproxPeakTime_asymp_counterexample_bounded_alpha :
    ∀ C Λ₀ : ℝ, ∃ lam : ℝ,
      let ℓ := 4 * Real.sqrt Real.pi * lam ^ (1 / 2 : ℝ)
      0 < lam ∧ Λ₀ ≤ lam ∧ LargeLifetimeCondition 1 lam ℓ ∧
        (4 / 5 : ℝ) ≤ largeLifetimeAlpha 1 lam ℓ ∧
        largeLifetimeAlpha 1 lam ℓ ≤ (6 / 5 : ℝ) ∧
        C * lam ^ (-(1 / 2 : ℝ)) <
          |largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ -
            largeLifetimeAsympProfile 1 lam ℓ| := by
  intro C Λ₀
  obtain ⟨C₃, hC₃, hasymp⟩ :=
    largeLifetimeApproxPeakTime_asymp_three_term (k₀ := 1 / 2) (α₀ := 4 / 5)
      (by norm_num) (by norm_num)
  obtain ⟨K, hK_pos, hK_def⟩ :
      ∃ K : ℝ, 0 < K ∧ K = 4 * C₃ * (1 + (6 / 5 : ℝ) ^ 3) + 4 * max C 0 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨lam, hlam100, hlam_Λ₀, hlam_gt⟩ :
      ∃ lam : ℝ, 100 ≤ lam ∧ Λ₀ ≤ lam ∧ K ^ 2 < lam :=
    ⟨max (max Λ₀ 100) (K ^ 2 + 1), le_trans (le_max_right Λ₀ 100) (le_max_left _ _),
      le_trans (le_max_left Λ₀ 100) (le_max_left _ _),
      by linarith [le_max_right (max Λ₀ 100) (K ^ 2 + 1)]⟩
  have hlam_pos : 0 < lam := by linarith
  let ℓ : ℝ := 4 * Real.sqrt Real.pi * lam ^ (1 / 2 : ℝ)
  have hpi_gt1 : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hlam12_ge10 : (10 : ℝ) ≤ lam ^ (1 / 2 : ℝ) := by
    have h1 : (100 : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hlam100 (by norm_num)
    have h2 : ((100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 10 ^ 2 := by
      rw [← Real.rpow_natCast ((100 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (1 / 2 : ℝ)]
  have hℓ_gt40 : (40 : ℝ) < ℓ := by dsimp [ℓ]; nlinarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ_inv_lt : ℓ⁻¹ < 1 / 40 := inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  set κ := (1 : ℝ) - ℓ⁻¹
  have hκ_gt : 39 / 40 < κ := by dsimp [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  have hκ_lt1 : κ < 1 := by dsimp [κ]; linarith [inv_pos.mpr hℓ_pos]
  have hκ_rpow_gt1 : 1 < κ ^ (-(3 / 4 : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
  have hκ_rpow_le2 : κ ^ (-(3 / 4 : ℝ)) ≤ 2 := rpow_neg_three_quarters_le_two (by linarith)
  have hq_eq : Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
      (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) := by
    dsimp [ℓ]; field_simp [(by positivity : Real.sqrt Real.pi ≠ 0),
      (by positivity : lam ^ (1 / 2 : ℝ) ≠ 0)]
  have hcond : LargeLifetimeCondition 1 lam ℓ := by
    rw [largeLifetimeCondition_iff]
    refine ⟨by norm_num; linarith, ?_⟩
    have hmul := mul_lt_mul_of_pos_right (show (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) < 1 by linarith)
      hℓ_pos
    rw [one_mul, ← hq_eq] at hmul
    calc Real.sqrt Real.pi * (1 - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
        = (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) * ℓ := by
            dsimp [κ]; field_simp [hℓ_pos.ne']
      _ < ℓ := hmul
  have hα_sq_eq :
      (largeLifetimeAlpha 1 lam ℓ) ^ 2 = -Real.log ((1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ))) := by
    rw [sq_largeLifetimeAlpha one_pos hlam_pos hcond, hq_eq]
  have hα_sq_lo : Real.log 2 ≤ (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by
    rw [hα_sq_eq]
    have hlog := Real.log_le_log (by positivity)
      (show (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) ≤ 2⁻¹ by
        norm_num; linarith only [hκ_rpow_le2])
    rw [Real.log_inv] at hlog; linarith only [hlog]
  have hα_sq_hi : (largeLifetimeAlpha 1 lam ℓ) ^ 2 < 2 * Real.log 2 := by
    rw [hα_sq_eq]
    have hlog := Real.log_lt_log (by norm_num)
      (show (4 : ℝ)⁻¹ < (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) by linarith only [hκ_rpow_gt1])
    rw [Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  have hα_pos : 0 < largeLifetimeAlpha 1 lam ℓ := largeLifetimeAlpha_pos one_pos hlam_pos hcond
  have hα_lo : (4 / 5 : ℝ) ≤ largeLifetimeAlpha 1 lam ℓ := by
    have : (4 / 5 : ℝ) ^ 2 < (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hα_hi : largeLifetimeAlpha 1 lam ℓ ≤ (6 / 5 : ℝ) := by
    have : (largeLifetimeAlpha 1 lam ℓ) ^ 2 < (6 / 5 : ℝ) ^ 2 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have h3 := hasymp one_pos one_pos one_pos zero_le_one (by linarith) hlam_pos
    (by linarith) hα_lo hcond
  set t₀ := κ ^ (-(1 / 2 : ℝ)) * lam
  set cR := 3 / 2 + 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀)
  have ht₀_gt_lam : lam < t₀ := by
    have h1 : 1 < κ ^ (-(1 / 2 : ℝ)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hκ_pos hκ_lt1 (by norm_num)
    nlinarith
  have hcR_gt : 5 / 2 < cR := by
    dsimp [cR]
    have hfrac : 1 / 2 < t₀ / (lam + t₀) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith [show 2 * 1 * 1 * 1 * t₀ / (lam + 1 * 1 * 1 * t₀) = 2 * (t₀ / (lam + t₀)) by ring]
  have hinv_gt1 : 1 < κ⁻¹ := (one_lt_inv₀ hκ_pos).mpr hκ_lt1
  have hinv_lt : κ⁻¹ < 21 / 20 := by rw [inv_lt_comm₀ hκ_pos (by norm_num)]; linarith
  have hshift_gt : (1 / 2 : ℝ) < (1 / 2 : ℝ) * κ⁻¹ * cR -
      (1 / 2 : ℝ) * κ⁻¹ * (largeLifetimeAlpha 1 lam ℓ) ^ 2 := by
    have h1 : (5 / 4 : ℝ) < (1 / 2 : ℝ) * κ⁻¹ * cR := by nlinarith
    have h2 : (1 / 2 : ℝ) * κ⁻¹ * (largeLifetimeAlpha 1 lam ℓ) ^ 2 < (3 / 4 : ℝ) := by
      have : (largeLifetimeAlpha 1 lam ℓ) ^ 2 < 2 * (0.6931471808 : ℝ) := by
        linarith [Real.log_two_lt_d9]
      nlinarith [sq_nonneg (largeLifetimeAlpha 1 lam ℓ)]
    linarith
  have hlam_rpow_lt : lam ^ (-(1 / 2 : ℝ)) < K⁻¹ := by
    have hsq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 < (K⁻¹) ^ 2 := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le, inv_pow]
      norm_num [Real.rpow_neg_one]
      exact inv_strictAnti₀ (by positivity) hlam_gt
    nlinarith only [hsq, Real.rpow_nonneg hlam_pos.le (-(1 / 2 : ℝ)), inv_nonneg.mpr hK_pos.le]
  have hrem_lt : C₃ * (1 + (largeLifetimeAlpha 1 lam ℓ) ^ 3) * lam ^ (-(1 / 2 : ℝ)) < 1 / 4 := by
    have hcube : 1 + (largeLifetimeAlpha 1 lam ℓ) ^ 3 ≤ 1 + (6 / 5 : ℝ) ^ 3 := by
      linarith [pow_le_pow_left₀ hα_pos.le hα_hi 3]
    have h1 : C₃ * (1 + (largeLifetimeAlpha 1 lam ℓ) ^ 3) * lam ^ (-(1 / 2 : ℝ)) <
        C₃ * (1 + (6 / 5 : ℝ) ^ 3) * K⁻¹ :=
      mul_lt_mul_of_pos_of_nonneg (mul_le_mul_of_nonneg_left hcube hC₃.le) hlam_rpow_lt
        (by positivity) (by positivity)
    have h2 : C₃ * (1 + (6 / 5 : ℝ) ^ 3) * K⁻¹ ≤ 1 / 4 := by
      rw [mul_inv_le_iff₀ hK_pos, hK_def]; linarith only [le_max_right C 0]
    linarith only [h1, h2]
  have hC_lt : C * lam ^ (-(1 / 2 : ℝ)) < 1 / 4 := by
    by_cases hC_le0 : C ≤ 0
    · have h1 : C * lam ^ (-(1 / 2 : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC_le0 (by positivity)
      linarith only [h1]
    · push Not at hC_le0
      have h1 : C * lam ^ (-(1 / 2 : ℝ)) < C * K⁻¹ :=
        mul_lt_mul_of_pos_left hlam_rpow_lt hC_le0
      have h2 : C * K⁻¹ ≤ 1 / 4 := by
        rw [mul_inv_le_iff₀ hK_pos, hK_def]
        have : C ≤ max C 0 := le_max_left C 0
        linarith only [this, show 0 ≤ C₃ * (1 + (6 / 5 : ℝ) ^ 3) by positivity]
      linarith only [h1, h2]
  have hgap : (1 / 4 : ℝ) < |largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ -
      largeLifetimeAsympProfile 1 lam ℓ| := by
    obtain ⟨shift, hshift_eq⟩ : ∃ shift : ℝ, shift =
        (1 / 2 : ℝ) * κ⁻¹ * cR - (1 / 2 : ℝ) * κ⁻¹ * (largeLifetimeAlpha 1 lam ℓ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨diff, hdiff_eq⟩ : ∃ diff : ℝ, diff =
        largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ - largeLifetimeAsympProfile 1 lam ℓ :=
      ⟨_, rfl⟩
    have htri : |shift| ≤ |shift + diff| + |diff| := by
      have h := abs_add_le (shift + diff) (-diff)
      rwa [add_neg_cancel_right, abs_neg] at h
    have habs_shift : |shift| = shift := abs_of_pos (by linarith only [hshift_gt, hshift_eq])
    have hsum_eq : shift + diff =
        largeLifetimeApproxPeakTime 1 1 1 1 lam lam ℓ -
          (largeLifetimeAsympProfile 1 lam ℓ +
            (1 / 2 : ℝ) * (1 - ℓ⁻¹)⁻¹ * (largeLifetimeAlpha 1 lam ℓ) ^ 2 -
            (1 / 2 : ℝ) * (1 - ℓ⁻¹)⁻¹ * cR) := by
      rw [hshift_eq, hdiff_eq]; dsimp [κ]; ring
    rw [habs_shift, hsum_eq, hdiff_eq] at htri
    linarith only [htri, h3, hrem_lt, hshift_gt, hshift_eq]
  exact ⟨lam, hlam_pos, hlam_Λ₀, hcond, hα_lo, hα_hi, lt_trans hC_lt hgap⟩

end Papers.arxiv_2502_01037
