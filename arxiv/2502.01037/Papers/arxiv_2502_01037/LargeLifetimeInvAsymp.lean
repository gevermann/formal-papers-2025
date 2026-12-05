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

public import Papers.arxiv_2502_01037.DistanceInversion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Large-Lifetime Distance Inversion Asymptotics

Formalization of the sharp three-term and target-independent two-term large-lifetime distance
inversion theorems in Lean with standard axioms, correcting `\eqref{lambda_expan2}` and
`\eqref{expanforlambda}` from Sections 1 and 4 of Chen, Eom, Nakamura, and Nishimura
(`arXiv:2502.01037`, CC BY 4.0). Counterexamples showing failure of `\eqref{lambda_expan2}` live
in `Papers.«arxiv-2502.01037».LargeLifetimeInvCounterexamples`.

## Main declarations

- `Papers.«arxiv-2502.01037».largeLifetimeInvDistSharp_asymp`: sharp three-term inversion achieving
  `O((1 + \tilde\alpha_t^3) t^{-1/2})` error uniformly across all target depths `x_{c3} > 0`.
- `Papers.«arxiv-2502.01037».largeLifetimeInvDistSharp_asymp_of_alpha_le`: `O(t^{-1/2})` sharp
  inversion corollary when `\alpha_\lambda \le A`.
- `Papers.«arxiv-2502.01037».largeLifetimeInvDistTwoTerm_asymp`: target-independent inversion
  centered at the midpoint of the Robin shift, achieving `(1/2)(k - \ell^{-1})^{-1/2} +
  O((1 + \tilde\alpha_t^3) t^{-1/2})`.

## Source correspondence & errata (`arXiv.tex`)

- Section 1 (`\eqref{expanforlambda}`, lines 215–233) & Section 4 (`\eqref{lambda_expan2}`,
  `\eqref{lambdaexpansion}`, `\eqref{defalphatilde}`, lines 763–805):
  `largeLifetimeInvDistSharp_asymp`, `largeLifetimeInvDistSharp_asymp_of_alpha_le`, and
  `largeLifetimeInvDistTwoTerm_asymp`.
- Erratum: canceling `(1/2)(k - \ell^{-1})^{-1/2} \alpha_\lambda^2` between
  `(k - \ell^{-1})^{1/2} t` and `-\alpha_\lambda t^{1/2}` leaves no `+(1/2) \tilde\alpha_t^2
  (k - \ell^{-1})^{-1/2}` term, while `(\alpha_\lambda - \tilde\alpha_t) t^{1/2} =
  (1/4)(k - \ell^{-1})^{-1/2} + O(...)` and the Robin term contribute `(k - \ell^{-1})^{-1/2}
  (c_R / 2 - 1 / 4)`. Restoring this exact constant yields `O((1 + \tilde\alpha_t^3) t^{-1/2})`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Elementary algebraic and logarithmic helpers -/

private lemma rpow_half_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_add hx]; norm_num

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma rpow_neg_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hgt
  push Not at hgt
  have h1 : 0 < a - b := sub_pos.mpr hgt
  have h2 : 0 < a + b := by linarith only [hb, hgt]
  have h3 : 0 < (a - b) * (a + b) := mul_pos h1 h2
  linarith only [h, h3, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma le_one_add_cube {α : ℝ} (hα : 0 ≤ α) : α ≤ 1 + α ^ 3 := by
  by_cases h1 : α ≤ 1
  · nlinarith [pow_nonneg hα 3]
  · have hgt : 1 < α := lt_of_not_ge h1
    have hsq : 1 ≤ α ^ 2 := by nlinarith only [hgt]
    nlinarith only [hgt, hsq]

private lemma mul_one_add_sq_le {α : ℝ} (hα : 0 ≤ α) : α * (1 + α ^ 2) ≤ 2 * (1 + α ^ 3) := by
  have h1 : 0 ≤ (α - 1) ^ 2 * (α + 2) := by positivity
  nlinarith only [h1, hα]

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

/-! ### Moderate-`α_λ` remainder decomposition -/

private lemma moderate_T2_bound {k₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hxc3 : 0 < xc3) (hκ_ge : k₀ ≤ k - ℓ⁻¹) (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam) :
    let κ := k - ℓ⁻¹
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    let α := largeLifetimeAlpha k lam ℓ
    |κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 - α * t ^ (1 / 2 : ℝ)| ≤
      22 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  intro κ t α
  have hκ : 0 < κ := lt_of_lt_of_le hk₀ hκ_ge
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀ : 0 < t₀ := by positivity
  have ht_gt : t₀ < t := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond
  have ht : 0 < t := lt_trans ht₀ ht_gt
  have hα : 0 < α := largeLifetimeAlpha_pos hk hlam hcond
  set ε := t - t₀
  set ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
  set st := t ^ (1 / 2 : ℝ)
  set st₀ := t₀ ^ (1 / 2 : ℝ)
  have hst : 0 < st := Real.rpow_pos_of_pos ht _
  have hst₀ : 0 < st₀ := Real.rpow_pos_of_pos ht₀ _
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨hε, _, hε_le_2ε₀, _, _⟩ :=
    largeLifetime_moderate_bounds hv hD hk hβ hlam hxc3 hcond hmod
  change 0 < ε at hε
  change ε ≤ 2 * ε₀ at hε_le_2ε₀
  have hε_ε₀ : |ε - ε₀| ≤ 21 * κ⁻¹ * (1 + α ^ 2) := by
    have h2 := largeLifetimeApproxPeakTime_asymp_two_term (k₀ := κ)
      hv hD hk hβ hlam hxc3 hκ le_rfl hcond
    have heq : t - largeLifetimeAsympProfile k lam ℓ = ε - ε₀ := by
      rw [largeLifetimeAsympProfile_apply]; dsimp [ε, ε₀, t₀, α, κ]; ring
    rwa [heq] at h2
  have ht₀_rpow : st₀ = κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
    dsimp [st₀, t₀]
    rw [Real.mul_rpow hlam.le (Real.rpow_nonneg hκ.le _), ← Real.rpow_mul hκ.le]
    norm_num; ring
  have hst_sq : st ^ 2 = t := rpow_half_sq ht.le
  have hst₀_sq : st₀ ^ 2 = t₀ := rpow_half_sq ht₀.le
  have hst_gt : st₀ < st := Real.rpow_lt_rpow ht₀.le ht_gt (by norm_num)
  have hst_diff : st - st₀ = ε / (st + st₀) := by
    rw [eq_div_iff (by positivity : st + st₀ ≠ 0), mul_comm, ← sq_sub_sq, hst_sq, hst₀_sq]
  have hε₀_st₀ : ε₀ = κ ^ (-(1 / 2 : ℝ)) * α * st₀ := by
    rw [ht₀_rpow]
    dsimp [ε₀]
    rw [← mul_assoc, mul_right_comm (κ ^ (-(1 / 2 : ℝ))) α, ← Real.rpow_add hκ]
    norm_num
  have hid :
      κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 - α * st =
        -(α * ((ε - ε₀) / (st + st₀) -
          ε₀ * (st - st₀) / (2 * st₀ * (st + st₀)))) := by
    have h1 : κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) = α * st₀ := by
      rw [ht₀_rpow]; ring
    have h2 : (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 = α * ε₀ / (2 * st₀) := by
      rw [hε₀_st₀]; field_simp [hst₀.ne']
    have hε_eq : ε = (st - st₀) * (st + st₀) := by
      dsimp [ε]; rw [← hst_sq, ← hst₀_sq]; ring
    rw [h1, h2, hε_eq]
    field_simp [(by positivity : st + st₀ ≠ 0), hst₀.ne']
    ring
  have hk_neg34 : κ ^ (-(3 / 4 : ℝ)) ≤ k₀ ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk₀ hκ_ge (by norm_num)
  have hlam_inv12 : (lam ^ (1 / 2 : ℝ))⁻¹ = lam ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hlam.le]
  have hκ_comb34 : κ⁻¹ / κ ^ (-(1 / 4 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ]
    norm_num
  have hQ1 : |α * ((ε - ε₀) / (st + st₀))| ≤
      21 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos hα, abs_of_pos (by positivity : 0 < st + st₀)]
    have hquot : |ε - ε₀| / (st + st₀) ≤
        21 * κ⁻¹ * (1 + α ^ 2) / (2 * (κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ))) := by
      refine div_le_div₀ (by positivity) hε_ε₀ (by positivity) ?_
      rw [← ht₀_rpow]; linarith only [hst_gt]
    have hma : α * (1 + α ^ 2) ≤ 2 * (1 + α ^ 3) := mul_one_add_sq_le hα.le
    calc α * (|ε - ε₀| / (st + st₀))
        ≤ α * (21 * κ⁻¹ * (1 + α ^ 2) / (2 * (κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hquot hα.le
      _ = (21 / 2 : ℝ) * (κ⁻¹ / κ ^ (-(1 / 4 : ℝ))) *
            (α * (1 + α ^ 2)) * (lam ^ (1 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv]; ring
      _ = (21 / 2 : ℝ) * κ ^ (-(3 / 4 : ℝ)) * (α * (1 + α ^ 2)) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb34, hlam_inv12]
      _ ≤ (21 / 2 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (2 * (1 + α ^ 3)) * lam ^ (-(1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hk_neg34 (by positivity)) hma
            (by positivity) (by positivity)
      _ = 21 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
  have hQ2 : |α * (ε₀ * (st - st₀) / (2 * st₀ * (st + st₀)))| ≤
      (1 / 4 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    have hst_diff_nn : 0 ≤ st - st₀ := sub_nonneg.mpr hst_gt.le
    rw [abs_of_nonneg (by positivity)]
    have hst_diff_ub : st - st₀ ≤ ε₀ / st₀ := by
      rw [hst_diff]
      calc ε / (st + st₀) ≤ (2 * ε₀) / (2 * st₀) :=
            div_le_div₀ (by positivity) hε_le_2ε₀ (by positivity) (by linarith only [hst_gt])
        _ = ε₀ / st₀ := by ring
    have hden_ge : 4 * t₀ ≤ 2 * st₀ * (st + st₀) := by
      have h1 : 4 * st₀ ^ 2 ≤ 2 * st₀ * (st + st₀) := by nlinarith only [hst_gt, hst₀]
      rwa [hst₀_sq] at h1
    have hnum_le : α * (ε₀ * (st - st₀)) ≤ α * (ε₀ * (ε₀ / st₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst_diff_ub hε₀.le) hα.le
    have hε₀_sq : ε₀ ^ 2 = κ ^ (-(3 / 2 : ℝ)) * α ^ 2 * lam := by
      dsimp [ε₀]
      have hκ_sq : (κ ^ (-(3 / 4 : ℝ))) ^ 2 = κ ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]; norm_num
      rw [mul_pow, mul_pow, hκ_sq, rpow_half_sq hlam.le]
    have hcomb_κ : κ ^ (-(3 / 2 : ℝ)) / (κ ^ (-(1 / 4 : ℝ)) * κ ^ (-(1 / 2 : ℝ))) =
        κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hκ, ← Real.rpow_sub hκ]; norm_num
    have hcomb_lam : lam / (lam ^ (1 / 2 : ℝ) * lam) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, mul_inv, mul_comm (lam ^ (1 / 2 : ℝ))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hlam.ne', one_mul, ← Real.rpow_neg hlam.le]
    calc α * (ε₀ * (st - st₀) / (2 * st₀ * (st + st₀)))
        = α * (ε₀ * (st - st₀)) / (2 * st₀ * (st + st₀)) := by ring
      _ ≤ α * (ε₀ * (ε₀ / st₀)) / (4 * t₀) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (1 / 4 : ℝ) * α * ε₀ ^ 2 / (st₀ * t₀) := by ring
      _ = (1 / 4 : ℝ) * (κ ^ (-(3 / 2 : ℝ)) / (κ ^ (-(1 / 4 : ℝ)) * κ ^ (-(1 / 2 : ℝ)))) *
            α ^ 3 * (lam / (lam ^ (1 / 2 : ℝ) * lam)) := by
          rw [hε₀_sq, ht₀_rpow]; dsimp [t₀]; ring
      _ = (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) * α ^ 3 * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hcomb_κ, hcomb_lam]
      _ ≤ (1 / 4 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          gcongr; linarith only [pow_nonneg hα.le 3]
  have hsplit : α * ((ε - ε₀) / (st + st₀) - ε₀ * (st - st₀) / (2 * st₀ * (st + st₀))) =
      α * ((ε - ε₀) / (st + st₀)) - α * (ε₀ * (st - st₀) / (2 * st₀ * (st + st₀))) := by ring
  rw [hid, abs_neg, hsplit]
  calc |α * ((ε - ε₀) / (st + st₀)) - α * (ε₀ * (st - st₀) / (2 * st₀ * (st + st₀)))|
      ≤ |α * ((ε - ε₀) / (st + st₀))| + |α * (ε₀ * (st - st₀) / (2 * st₀ * (st + st₀)))| :=
        abs_sub _ _
    _ ≤ 21 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) +
          (1 / 4 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) :=
        add_le_add hQ1 hQ2
    _ = (85 / 4 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ 22 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by gcongr; norm_num

private lemma moderate_T3_bound {k₀ α₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β)
    (hlam : max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2) ≤ lam)
    (hxc3 : 0 < xc3) (hκ_ge : k₀ ≤ k - ℓ⁻¹) (hα_ge : α₀ ≤ largeLifetimeAlpha k lam ℓ)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam) :
    let κ := k - ℓ⁻¹
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    let α := largeLifetimeAlpha k lam ℓ
    let αtilde := largeLifetimeAlphaTilde k ℓ t
    |(α - αtilde) * t ^ (1 / 2 : ℝ) - (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ))| ≤
      (5 + 22 * (α₀⁻¹ + 1)) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
  intro κ t α αtilde
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hκ : 0 < κ := lt_of_lt_of_le hk₀ hκ_ge
  have hα : 0 < α := lt_of_lt_of_le hα₀ hα_ge
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀ : 0 < t₀ := by positivity
  have ht_gt : t₀ < t := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam_pos hxc3 hcond
  have ht : 0 < t := lt_trans ht₀ ht_gt
  set ε := t - t₀
  set ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
  set st := t ^ (1 / 2 : ℝ)
  set st₀ := t₀ ^ (1 / 2 : ℝ)
  have hst : 0 < st := Real.rpow_pos_of_pos ht _
  have hst₀ : 0 < st₀ := Real.rpow_pos_of_pos ht₀ _
  obtain ⟨hε, _, _, hε_div_t₀, ht_le⟩ :=
    largeLifetime_moderate_bounds hv hD hk hβ hlam_pos hxc3 hcond hmod
  change 0 < ε at hε
  have hε_div : ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := hε_div_t₀
  change t ≤ 3 * κ ^ (-(1 / 2 : ℝ)) * lam at ht_le
  have hε_ε₀ : |ε - ε₀| ≤ 21 * κ⁻¹ * (1 + α ^ 2) := by
    have h2 := largeLifetimeApproxPeakTime_asymp_two_term (k₀ := κ)
      hv hD hk hβ hlam_pos hxc3 hκ le_rfl hcond
    have heq : t - largeLifetimeAsympProfile k lam ℓ = ε - ε₀ := by
      rw [largeLifetimeAsympProfile_apply]; dsimp [ε, ε₀, t₀, α, κ]; ring
    rwa [heq] at h2
  obtain ⟨hℓ_gt, hαt_pos, _, hαt_sq_le⟩ :=
    largeLifetimeAlphaTilde_bounds hk₀ hα₀ hv hD hk hβ hlam hxc3 hκ_ge hα_ge hcond
  change 0 < αtilde at hαt_pos
  change αtilde ^ 2 ≤ α ^ 2 at hαt_sq_le
  have hαt_le_α : αtilde ≤ α := le_of_sq_le_sq_of_nonneg hα.le hαt_sq_le
  have hα_sub_nn : 0 ≤ α - αtilde := sub_nonneg.mpr hαt_le_α
  have hsum_ge : α ≤ α + αtilde := by linarith only [hαt_pos]
  have hneg_log := neg_log_tilde_ratio_eq hv hD hk hβ hlam_pos hxc3 hcond
  dsimp only at hneg_log
  have hαt_sq_eq : αtilde ^ 2 = α ^ 2 - (1 / 2 : ℝ) * Real.log (t / t₀) := by
    have h1 : αtilde ^ 2 =
        -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
      dsimp [αtilde]; rw [largeLifetimeAlphaTilde_apply]
      have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
      have harg_pos :
          0 < -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
        have hlt1 : Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < 1 := by
          calc Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)
              = (Real.sqrt Real.pi * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) * ℓ⁻¹ := by ring
            _ < ℓ * ℓ⁻¹ := mul_lt_mul_of_pos_right hℓ_gt (inv_pos.mpr hℓ)
            _ = 1 := mul_inv_cancel₀ hℓ.ne'
        exact neg_pos.mpr (Real.log_neg (by positivity) hlt1)
      exact Real.sq_sqrt harg_pos.le
    rw [h1]; exact hneg_log
  have hdiv_eq : t / t₀ = 1 + ε / t₀ := by dsimp [ε]; field_simp [ht₀.ne']; ring
  have hsq_diff : α ^ 2 - αtilde ^ 2 = (1 / 2 : ℝ) * Real.log (1 + ε / t₀) := by
    rw [← hdiv_eq, hαt_sq_eq]; ring
  have hα_sub_eq : α - αtilde = (1 / 2 : ℝ) * Real.log (1 + ε / t₀) / (α + αtilde) := by
    rw [eq_div_iff (by positivity : α + αtilde ≠ 0), mul_comm (α - αtilde), ← sq_sub_sq, hsq_diff]
  have ht₀_rpow : st₀ = κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
    dsimp [st₀, t₀]
    rw [Real.mul_rpow hlam_pos.le (Real.rpow_nonneg hκ.le _), ← Real.rpow_mul hκ.le]
    norm_num; ring
  have hst_sq : st ^ 2 = t := rpow_half_sq ht.le
  have hst₀_sq : st₀ ^ 2 = t₀ := rpow_half_sq ht₀.le
  have hst_gt : st₀ < st := Real.rpow_lt_rpow ht₀.le ht_gt (by norm_num)
  have hst_ub : st ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
    have h1 : st ^ 2 ≤ (2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [hst_sq, mul_pow, mul_pow, rpow_neg_quarter_sq hκ.le, rpow_half_sq hlam_pos.le]
      nlinarith only [ht_le, show 0 ≤ κ ^ (-(1 / 2 : ℝ)) * lam by positivity]
    exact le_of_sq_le_sq_of_nonneg (by positivity) h1
  have hε₀_div_st₀ : ε₀ / t₀ * st₀ = κ ^ (-(1 / 2 : ℝ)) * α := by
    rw [ht₀_rpow]; dsimp [ε₀, t₀]
    have hκ_comb : κ ^ (-(3 / 4 : ℝ)) * κ ^ (-(1 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)) =
        κ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hκ, ← Real.rpow_sub hκ]; norm_num
    calc κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) / (lam * κ ^ (-(1 / 2 : ℝ))) *
          (κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ))
        = (κ ^ (-(3 / 4 : ℝ)) * κ ^ (-(1 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) *
            α * ((lam ^ (1 / 2 : ℝ)) ^ 2 / lam) := by ring
      _ = κ ^ (-(1 / 2 : ℝ)) * α := by
          rw [hκ_comb, rpow_half_sq hlam_pos.le, div_self hlam_pos.ne', mul_one]
  let P₁ : ℝ := (1 / 2 : ℝ) * (Real.log (1 + ε / t₀) - ε / t₀) * st / (α + αtilde)
  let P₂ : ℝ := (1 / 2 : ℝ) * ((ε - ε₀) / t₀) * st / (α + αtilde)
  let P₃ : ℝ := (1 / 2 : ℝ) * (ε₀ / t₀) * (st - st₀) / (α + αtilde)
  let P₄ : ℝ := (1 / 2 : ℝ) * (ε₀ / t₀) * st₀ * (1 / (α + αtilde) - 1 / (2 * α))
  have hdecomp : (α - αtilde) * st - (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ)) = P₁ + P₂ + P₃ + P₄ := by
    have hid_base : (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * (ε₀ / t₀) * st₀ * (1 / (2 * α)) := by
      rw [show (1 / 2 : ℝ) * (ε₀ / t₀) * st₀ * (1 / (2 * α)) =
        (1 / 2 : ℝ) * (ε₀ / t₀ * st₀) * (1 / (2 * α)) by ring, hε₀_div_st₀]
      field_simp [hα.ne']; norm_num
    rw [hα_sub_eq, hid_base]
    dsimp [P₁, P₂, P₃, P₄]
    field_simp [(by positivity : α + αtilde ≠ 0), hα.ne', ht₀.ne']
    ring
  have hk_neg34 : κ ^ (-(3 / 4 : ℝ)) ≤ k₀ ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk₀ hκ_ge (by norm_num)
  have hP1 : |P₁| ≤ 4 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    dsimp [P₁]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos hst, abs_of_pos (by positivity : 0 < α + αtilde)]
    have hlog_err := abs_log_one_add_sub_self_le (by positivity : 0 ≤ ε / t₀)
    have hsq_le : (ε / t₀) ^ 2 ≤ 4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹ := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ε / t₀) hε_div 2
      have hlam_sq : (lam ^ (-(1 / 2 : ℝ))) ^ 2 = lam⁻¹ := by
        rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam_pos.le]
        norm_num [Real.rpow_neg_one]
      calc (ε / t₀) ^ 2 ≤ (2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) ^ 2 := hsq
        _ = 4 * (κ ^ (-(1 / 4 : ℝ))) ^ 2 * α ^ 2 * (lam ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
        _ = 4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹ := by
            rw [rpow_neg_quarter_sq hκ.le, hlam_sq]
    have hcomb_κ : κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hκ]; norm_num
    have hcomb_lam : lam⁻¹ * lam ^ (1 / 2 : ℝ) = lam ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; norm_num
    calc (1 / 2 : ℝ) * |Real.log (1 + ε / t₀) - ε / t₀| * st / (α + αtilde)
        ≤ (1 / 2 : ℝ) * (4 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 * lam⁻¹) *
            (2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) / α :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hlog_err.trans hsq_le) (by norm_num))
              hst_ub hst.le (by positivity))
            hα hsum_ge
      _ = 4 * (κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ))) * (α ^ 2 / α) *
            (lam⁻¹ * lam ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hcomb_κ, hcomb_lam, sq, mul_div_cancel_right₀ α hα.ne']
      _ ≤ 4 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          gcongr; exact le_one_add_cube hα.le
  have hP2 : |P₂| ≤
      21 * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    dsimp [P₂]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_div, abs_of_pos ht₀, abs_of_pos hst, abs_of_pos (by positivity : 0 < α + αtilde)]
    have hcomb_κ : κ⁻¹ * (κ ^ (-(1 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) = κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hκ, ← Real.rpow_add hκ]; norm_num
    have hcomb_lam : lam ^ (1 / 2 : ℝ) / lam = lam ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; norm_num
    have hα_frac : (1 + α ^ 2) / α ≤ (α₀⁻¹ + 1) * (1 + α ^ 3) := by
      rw [add_div, one_div, sq, mul_div_cancel_right₀ α hα.ne']
      have hinv : α⁻¹ ≤ α₀⁻¹ := inv_anti₀ hα₀ hα_ge
      nlinarith only [hinv, le_one_add_cube hα.le, inv_nonneg.mpr hα₀.le,
        pow_nonneg hα.le 3]
    calc (1 / 2 : ℝ) * (|ε - ε₀| / t₀) * st / (α + αtilde)
        ≤ (1 / 2 : ℝ) * (21 * κ⁻¹ * (1 + α ^ 2) / (lam * κ ^ (-(1 / 2 : ℝ)))) *
            (2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) / α :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hε_ε₀ ht₀.le) (by norm_num))
              hst_ub hst.le (by positivity))
            hα hsum_ge
      _ = 21 * (κ⁻¹ * (κ ^ (-(1 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)))) *
            ((1 + α ^ 2) / α) * (lam ^ (1 / 2 : ℝ) / lam) := by ring
      _ = 21 * κ ^ (-(3 / 4 : ℝ)) * ((1 + α ^ 2) / α) * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hcomb_κ, hcomb_lam]
      _ ≤ 21 * k₀ ^ (-(3 / 4 : ℝ)) * ((α₀⁻¹ + 1) * (1 + α ^ 3)) * lam ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = 21 * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by ring
  have hP3 : |P₃| ≤ (1 / 2 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    dsimp [P₃]
    have hst_diff_nn : 0 ≤ st - st₀ := sub_nonneg.mpr hst_gt.le
    rw [abs_of_nonneg (by positivity)]
    have hst_diff_ub : st - st₀ ≤ κ ^ (-(1 / 2 : ℝ)) * α := by
      have h1 : st - st₀ = ε / (st + st₀) := by
        rw [eq_div_iff (by positivity : st + st₀ ≠ 0), mul_comm, ← sq_sub_sq, hst_sq, hst₀_sq]
      rw [h1]
      have hε_le : ε ≤ 2 * ε₀ :=
        (largeLifetime_moderate_bounds hv hD hk hβ hlam_pos hxc3 hcond hmod).2.2.1
      calc ε / (st + st₀) ≤ (2 * ε₀) / (2 * st₀) :=
            div_le_div₀ (by positivity) hε_le (by positivity) (by linarith only [hst_gt])
        _ = ε₀ / st₀ := by ring
        _ = κ ^ (-(1 / 2 : ℝ)) * α := by
            rw [ht₀_rpow]; dsimp [ε₀]
            have hκ_comb : κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 4 : ℝ)) = κ ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_sub hκ]; norm_num
            calc κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) /
                  (κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ))
                = (κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 4 : ℝ))) * α *
                    (lam ^ (1 / 2 : ℝ) / lam ^ (1 / 2 : ℝ)) := by ring
              _ = κ ^ (-(1 / 2 : ℝ)) * α := by
                  rw [hκ_comb, div_self (Real.rpow_pos_of_pos hlam_pos _).ne', mul_one]
    have hε₀_div_eq : ε₀ / t₀ = κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by
      dsimp [ε₀, t₀]
      have hκ_comb : κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_sub hκ]; norm_num
      have hlam_comb : lam ^ (1 / 2 : ℝ) / lam = lam ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam_pos]; norm_num
      calc κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) / (lam * κ ^ (-(1 / 2 : ℝ)))
          = (κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) * α * (lam ^ (1 / 2 : ℝ) / lam) := by ring
        _ = κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by rw [hκ_comb, hlam_comb]
    have hκ_comb : κ ^ (-(1 / 4 : ℝ)) * κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hκ]; norm_num
    calc (1 / 2 : ℝ) * (ε₀ / t₀) * (st - st₀) / (α + αtilde)
        ≤ (1 / 2 : ℝ) * (κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) *
            (κ ^ (-(1 / 2 : ℝ)) * α) / α := by
          rw [hε₀_div_eq]
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hst_diff_ub (by positivity)) hα hsum_ge
      _ = (1 / 2 : ℝ) * (κ ^ (-(1 / 4 : ℝ)) * κ ^ (-(1 / 2 : ℝ))) *
            (α ^ 2 / α) * lam ^ (-(1 / 2 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_comb, sq, mul_div_cancel_right₀ α hα.ne']
      _ ≤ (1 / 2 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          gcongr; exact le_one_add_cube hα.le
  have hP4 : |P₄| ≤
      (1 / 4 : ℝ) * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    dsimp [P₄]
    have hdiff_inv : 1 / (α + αtilde) - 1 / (2 * α) = (α - αtilde) / (2 * α * (α + αtilde)) := by
      field_simp [(by positivity : α + αtilde ≠ 0), hα.ne']; ring
    rw [hdiff_inv, abs_of_nonneg (by positivity)]
    have hα_sub_ub : α - αtilde ≤ (1 / 2 : ℝ) * (ε / t₀) / α := by
      rw [hα_sub_eq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (log_one_add_le_self (by positivity)) (by norm_num))
        hα hsum_ge
    have hε₀_prod : (1 / 2 : ℝ) * (ε₀ / t₀) * st₀ = (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α := by
      rw [mul_assoc, hε₀_div_st₀]; ring
    have hκ_comb : κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hκ]; norm_num
    have hinv_α : α⁻¹ ≤ α₀⁻¹ + 1 := by
      have h1 : α⁻¹ ≤ α₀⁻¹ := inv_anti₀ hα₀ hα_ge
      linarith only [h1]
    have hcube_ge1 : 1 ≤ 1 + α ^ 3 := by linarith only [pow_nonneg hα.le 3]
    calc (1 / 2 : ℝ) * (ε₀ / t₀) * st₀ * ((α - αtilde) / (2 * α * (α + αtilde)))
        = (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * ((α - αtilde) / (α + αtilde)) := by
          rw [hε₀_prod]; field_simp [hα.ne', (by positivity : α + αtilde ≠ 0)]; ring
      _ ≤ (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * (((1 / 2 : ℝ) * (ε / t₀) / α) / α) := by
          gcongr
      _ ≤ (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ)) *
            (((1 / 2 : ℝ) * (2 * κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (-(1 / 2 : ℝ))) / α) / α) := by
          gcongr
      _ = (1 / 4 : ℝ) * (κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 4 : ℝ))) * α⁻¹ * lam ^ (-(1 / 2 : ℝ)) := by
          field_simp [hα.ne']
      _ = (1 / 4 : ℝ) * κ ^ (-(3 / 4 : ℝ)) * α⁻¹ * lam ^ (-(1 / 2 : ℝ)) := by rw [hκ_comb]
      _ ≤ (1 / 4 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * ((α₀⁻¹ + 1) * (1 + α ^ 3)) *
            lam ^ (-(1 / 2 : ℝ)) := by
          gcongr
          calc α⁻¹ ≤ (α₀⁻¹ + 1) * 1 := by linarith only [hinv_α]
            _ ≤ (α₀⁻¹ + 1) * (1 + α ^ 3) :=
                mul_le_mul_of_nonneg_left hcube_ge1 (by positivity)
      _ = (1 / 4 : ℝ) * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
          ring
  rw [hdecomp]
  calc |P₁ + P₂ + P₃ + P₄|
      ≤ |P₁ + P₂ + P₃| + |P₄| := abs_add_le _ _
    _ ≤ (|P₁ + P₂| + |P₃|) + |P₄| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|P₁| + |P₂| + |P₃|) + |P₄| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ (4 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) +
          21 * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ))) +
          (1 / 4 : ℝ) * (α₀⁻¹ + 1) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) :=
        add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4
    _ = ((9 / 2 : ℝ) + (85 / 4 : ℝ) * (α₀⁻¹ + 1)) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) *
          lam ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ (5 + 22 * (α₀⁻¹ + 1)) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
        gcongr <;> norm_num

/-! ### Full moderate- and large-`α_λ` remainder bounds in terms of `t^{-1/2}` -/

private lemma largeLifetimeInvDistSharp_moderate_rem {k₀ k₁ α₀ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hα₀ : 0 < α₀) :
    ∃ C > 0, ∀ {v D k β lam xc3 ℓ : ℝ},
      0 < v → 0 < D → 0 < k → 0 ≤ β → 1 ≤ lam →
      max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2) ≤ lam →
      0 < xc3 → k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ → α₀ ≤ largeLifetimeAlpha k lam ℓ →
      LargeLifetimeCondition k lam ℓ →
      (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam →
      let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
      let t₀ := lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))
      let cR := 3 / 2 + 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀)
      |lam - largeLifetimeInvDistSharp k ℓ t cR| ≤
        C * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₃, hC₃, hasymp3⟩ := largeLifetimeApproxPeakTime_asymp_three_term hk₀ hα₀
  let C : ℝ := 2 * C₃ * k₁ ^ (1 / 4 : ℝ) + (54 + 44 * (α₀⁻¹ + 1)) * k₀⁻¹
  refine ⟨C, by positivity,
    fun {v D k β lam xc3 ℓ} hv hD hk hβ hlam1 hlam_bd hxc3 hκ_ge hκ_le hα_ge hcond hmod ↦ ?_⟩
  intro t t₀ cR
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hκ : 0 < k - ℓ⁻¹ := lt_of_lt_of_le hk₀ hκ_ge
  set κ := k - ℓ⁻¹
  set α := largeLifetimeAlpha k lam ℓ
  set αtilde := largeLifetimeAlphaTilde k ℓ t
  have ht : 0 < t := largeLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3 hcond
  have hα : 0 < α := largeLifetimeAlpha_pos hk hlam hcond
  have h3 := hasymp3 hv hD hk hβ hlam1 hxc3 hκ_ge hα_ge hcond
  set R₃ := t - (largeLifetimeAsympProfile k lam ℓ +
    (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 - (1 / 2 : ℝ) * κ⁻¹ * cR)
  have hR₃_bd : |R₃| ≤ C₃ * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := by
    simpa [R₃, t, t₀, cR, κ, α, mul_comm, mul_assoc, mul_left_comm] using h3
  have hκ_half_mul_inv1 : κ ^ (1 / 2 : ℝ) * κ⁻¹ = κ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num
  have hκ_half_mul_neg34 : κ ^ (1 / 2 : ℝ) * κ ^ (-(3 / 4 : ℝ)) = κ ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hκ]; norm_num
  have hκ_half_mul_neg12 : κ ^ (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) = 1 :=
    rpow_half_mul_rpow_neg_half hκ
  let T₁ : ℝ := κ ^ (1 / 2 : ℝ) * R₃
  let T₂ : ℝ := κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) +
    (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 - α * t ^ (1 / 2 : ℝ)
  let T₃ : ℝ := (α - αtilde) * t ^ (1 / 2 : ℝ) - (1 / 4 : ℝ) * κ ^ (-(1 / 2 : ℝ))
  have hsplit : largeLifetimeInvDistSharp k ℓ t cR - lam = T₁ + T₂ + T₃ := by
    have hT1_eq : T₁ = κ ^ (1 / 2 : ℝ) * t - lam - κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) -
        (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 + (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * cR := by
      dsimp [T₁, R₃]
      rw [largeLifetimeAsympProfile_apply]
      calc κ ^ (1 / 2 : ℝ) * (t - ((κ ^ (-(1 / 2 : ℝ)) * lam +
            κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)) +
            (1 / 2 : ℝ) * κ⁻¹ * α ^ 2 - (1 / 2 : ℝ) * κ⁻¹ * cR))
          = κ ^ (1 / 2 : ℝ) * t - (κ ^ (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ))) * lam -
              (κ ^ (1 / 2 : ℝ) * κ ^ (-(3 / 4 : ℝ))) * α * lam ^ (1 / 2 : ℝ) -
              (1 / 2 : ℝ) * (κ ^ (1 / 2 : ℝ) * κ⁻¹) * α ^ 2 +
              (1 / 2 : ℝ) * (κ ^ (1 / 2 : ℝ) * κ⁻¹) * cR := by ring
        _ = κ ^ (1 / 2 : ℝ) * t - lam - κ ^ (-(1 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ) -
              (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 +
              (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * cR := by
            rw [hκ_half_mul_neg12, hκ_half_mul_neg34, hκ_half_mul_inv1, one_mul]
    rw [largeLifetimeInvDistSharp_apply, hT1_eq]
    dsimp [T₂, T₃, κ, α, αtilde]
    ring
  obtain ⟨_, _, _, _, ht_le⟩ :=
    largeLifetime_moderate_bounds hv hD hk hβ hlam hxc3 hcond hmod
  change t ≤ 3 * κ ^ (-(1 / 2 : ℝ)) * lam at ht_le
  have ht12_le : t ^ (1 / 2 : ℝ) ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
    have hsq : (t ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [rpow_half_sq ht.le, mul_pow, mul_pow, rpow_neg_quarter_sq hκ.le, rpow_half_sq hlam.le]
      nlinarith only [ht_le, show 0 ≤ κ ^ (-(1 / 2 : ℝ)) * lam by positivity]
    exact le_of_sq_le_sq_of_nonneg (by positivity) hsq
  have hlam_inv_le_κ : lam ^ (-(1 / 2 : ℝ)) ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right ht12_le (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))
    rw [rpow_half_mul_rpow_neg_half ht] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hlam.le (-(1 / 2 : ℝ)))
    rw [one_mul] at hmul2
    calc lam ^ (-(1 / 2 : ℝ))
        ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) *
            lam ^ (-(1 / 2 : ℝ)) := hmul2
      _ = 2 * κ ^ (-(1 / 4 : ℝ)) * (lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) *
            t ^ (-(1 / 2 : ℝ)) := by ring
      _ = 2 * κ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_half_mul_rpow_neg_half hlam, mul_one]
  have hk_neg14 : κ ^ (-(1 / 4 : ℝ)) ≤ k₀ ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk₀ hκ_ge (by norm_num)
  have hk_comb_neg1 : k₀ ^ (-(3 / 4 : ℝ)) * k₀ ^ (-(1 / 4 : ℝ)) = k₀⁻¹ := by
    rw [← Real.rpow_add hk₀]; norm_num [Real.rpow_neg_one]
  have hlam_inv_le_k₀ : lam ^ (-(1 / 2 : ℝ)) ≤ 2 * k₀ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    calc lam ^ (-(1 / 2 : ℝ)) ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := hlam_inv_le_κ
      _ ≤ 2 * k₀ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by gcongr
  have hT1_bd : |T₁| ≤ 2 * C₃ * k₁ ^ (1 / 4 : ℝ) * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    dsimp [T₁]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ _)]
    have hk_comb14 : κ ^ (1 / 2 : ℝ) * κ ^ (-(1 / 4 : ℝ)) = κ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hκ]; norm_num
    have hk14_le : κ ^ (1 / 4 : ℝ) ≤ k₁ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hκ.le hκ_le (by norm_num)
    calc κ ^ (1 / 2 : ℝ) * |R₃|
        ≤ κ ^ (1 / 2 : ℝ) * (C₃ * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hR₃_bd (by positivity)
      _ ≤ κ ^ (1 / 2 : ℝ) * (C₃ * (1 + α ^ 3) * (2 * κ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ)))) := by
          gcongr
      _ = 2 * C₃ * (κ ^ (1 / 2 : ℝ) * κ ^ (-(1 / 4 : ℝ))) * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
          ring
      _ = 2 * C₃ * κ ^ (1 / 4 : ℝ) * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by rw [hk_comb14]
      _ ≤ 2 * C₃ * k₁ ^ (1 / 4 : ℝ) * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by gcongr
  have hT2_bd : |T₂| ≤ 44 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    have h2 := moderate_T2_bound hk₀ hv hD hk hβ hlam hxc3 hκ_ge hcond hmod
    dsimp only at h2
    calc |T₂| ≤ 22 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) * lam ^ (-(1 / 2 : ℝ)) := h2
      _ ≤ 22 * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) *
            (2 * k₀ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 44 * (k₀ ^ (-(3 / 4 : ℝ)) * k₀ ^ (-(1 / 4 : ℝ))) * (1 + α ^ 3) *
            t ^ (-(1 / 2 : ℝ)) := by ring
      _ = 44 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by rw [hk_comb_neg1]
  have hT3_bd : |T₃| ≤ (10 + 44 * (α₀⁻¹ + 1)) * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    have h3m := moderate_T3_bound hk₀ hα₀ hv hD hk hβ hlam_bd hxc3 hκ_ge hα_ge hcond hmod
    dsimp only at h3m
    calc |T₃| ≤ (5 + 22 * (α₀⁻¹ + 1)) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) *
            lam ^ (-(1 / 2 : ℝ)) := h3m
      _ ≤ (5 + 22 * (α₀⁻¹ + 1)) * k₀ ^ (-(3 / 4 : ℝ)) * (1 + α ^ 3) *
            (2 * k₀ ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (10 + 44 * (α₀⁻¹ + 1)) * (k₀ ^ (-(3 / 4 : ℝ)) * k₀ ^ (-(1 / 4 : ℝ))) *
            (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by ring
      _ = (10 + 44 * (α₀⁻¹ + 1)) * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
          rw [hk_comb_neg1]
  rw [abs_sub_comm, hsplit]
  calc |T₁ + T₂ + T₃|
      ≤ |T₁ + T₂| + |T₃| := abs_add_le _ _
    _ ≤ |T₁| + |T₂| + |T₃| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * C₃ * k₁ ^ (1 / 4 : ℝ) * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) +
          44 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) +
          (10 + 44 * (α₀⁻¹ + 1)) * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) :=
        add_le_add (add_le_add hT1_bd hT2_bd) hT3_bd
    _ = C * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by dsimp [C]; ring

private lemma largeLifetimeInvDistSharp_large_rem {k₀ α₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β)
    (hlam : max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2) ≤ lam)
    (hxc3 : 0 < xc3) (hκ_ge : k₀ ≤ k - ℓ⁻¹) (hα_ge : α₀ ≤ largeLifetimeAlpha k lam ℓ)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hlarge : (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam < (largeLifetimeAlpha k lam ℓ) ^ 2) :
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    let t₀ := lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))
    let cR := 3 / 2 + 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀)
    |lam - largeLifetimeInvDistSharp k ℓ t cR| ≤
      15 * k₀⁻¹ * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
  intro t t₀ cR
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hκ : 0 < k - ℓ⁻¹ := lt_of_lt_of_le hk₀ hκ_ge
  set κ := k - ℓ⁻¹
  set α := largeLifetimeAlpha k lam ℓ
  set αtilde := largeLifetimeAlphaTilde k ℓ t
  have ht : 0 < t := largeLifetimeApproxPeakTime_pos hv hD hk hβ hlam_pos hxc3 hcond
  have hα : 0 < α := largeLifetimeAlpha_pos hk hlam_pos hcond
  obtain ⟨ht_le, _⟩ := largeLifetime_large_bounds hv hD hk hβ hlam_pos hxc3 hcond hlarge
  change t ≤ 3 * κ⁻¹ * α ^ 2 at ht_le
  obtain ⟨_, hαt_pos, _, hαt_sq_le⟩ :=
    largeLifetimeAlphaTilde_bounds hk₀ hα₀ hv hD hk hβ hlam hxc3 hκ_ge hα_ge hcond
  change 0 < αtilde at hαt_pos
  change αtilde ^ 2 ≤ α ^ 2 at hαt_sq_le
  have hαt_le_α : αtilde ≤ α := le_of_sq_le_sq_of_nonneg hα.le hαt_sq_le
  have ht12_le : t ^ (1 / 2 : ℝ) ≤ 2 * κ ^ (-(1 / 2 : ℝ)) * α := by
    have hsq : (t ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * κ ^ (-(1 / 2 : ℝ)) * α) ^ 2 := by
      have hκ_sq : (κ ^ (-(1 / 2 : ℝ))) ^ 2 = κ⁻¹ := by
        rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]; norm_num [Real.rpow_neg_one]
      rw [rpow_half_sq ht.le, mul_pow, mul_pow, hκ_sq]
      nlinarith only [ht_le, show 0 ≤ κ⁻¹ * α ^ 2 by positivity]
    exact le_of_sq_le_sq_of_nonneg (by positivity) hsq
  have hone_le : 1 ≤ 2 * κ ^ (-(1 / 2 : ℝ)) * α * t ^ (-(1 / 2 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right ht12_le (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))
    rwa [rpow_half_mul_rpow_neg_half ht] at hmul
  have hlam_lt : lam ≤ κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlarge.le (Real.rpow_nonneg hκ.le (-(1 / 2 : ℝ)))
    rw [← mul_assoc, mul_comm (κ ^ (-(1 / 2 : ℝ))), rpow_half_mul_rpow_neg_half hκ, one_mul] at hmul
    exact hmul
  have hκ_t_le : κ ^ (1 / 2 : ℝ) * t ≤ 3 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left ht_le (Real.rpow_nonneg hκ.le (1 / 2 : ℝ))
    have hκ_pow : κ ^ (1 / 2 : ℝ) * κ⁻¹ = κ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num
    calc κ ^ (1 / 2 : ℝ) * t ≤ κ ^ (1 / 2 : ℝ) * (3 * κ⁻¹ * α ^ 2) := h1
      _ = 3 * (κ ^ (1 / 2 : ℝ) * κ⁻¹) * α ^ 2 := by ring
      _ = 3 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by rw [hκ_pow]
  have hαt_t_le : αtilde * t ^ (1 / 2 : ℝ) ≤ 2 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by
    calc αtilde * t ^ (1 / 2 : ℝ)
        ≤ α * (2 * κ ^ (-(1 / 2 : ℝ)) * α) :=
          mul_le_mul hαt_le_α ht12_le (by positivity) hα.le
      _ = 2 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by ring
  have hcR_bd : |cR / 2 - 1 / 4| ≤ 3 / 2 := by
    have ht₀_nn : 0 ≤ t₀ := by positivity
    have hcR_lo : 3 / 2 ≤ cR := by
      dsimp [cR]; linarith only [show 0 ≤ 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀) by positivity]
    have hcR_hi : cR ≤ 7 / 2 := by
      dsimp [cR]
      have hfrac : β * v * D * t₀ / (xc3 + β * v * D * t₀) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hxc3]
      have hfrac2 : 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀) =
          2 * (β * v * D * t₀ / (xc3 + β * v * D * t₀)) := by ring
      linarith only [hfrac, hfrac2]
    rw [abs_le]; constructor <;> linarith only [hcR_lo, hcR_hi]
  have hκ_inv_sq : κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 2 : ℝ)) = κ⁻¹ := by
    rw [← Real.rpow_add hκ]; norm_num [Real.rpow_neg_one]
  have hκ_inv_le : κ⁻¹ ≤ k₀⁻¹ := inv_anti₀ hk₀ hκ_ge
  have hpart1 : lam + κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ) ≤
      12 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    have hsum : lam + κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ) ≤
        6 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2 := by linarith only [hlam_lt, hκ_t_le, hαt_t_le]
    calc lam + κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ)
        ≤ (6 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2) * 1 := by linarith only [hsum]
      _ ≤ (6 * κ ^ (-(1 / 2 : ℝ)) * α ^ 2) * (2 * κ ^ (-(1 / 2 : ℝ)) * α * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = 12 * (κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 2 : ℝ))) * α ^ 3 * t ^ (-(1 / 2 : ℝ)) := by ring
      _ = 12 * κ⁻¹ * α ^ 3 * t ^ (-(1 / 2 : ℝ)) := by rw [hκ_inv_sq]
      _ ≤ 12 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
          gcongr; linarith only [pow_nonneg hα.le 3]
  have hpart2 : κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 1 / 4| ≤
      3 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    calc κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 1 / 4|
        ≤ (3 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * 1 := by
          nlinarith only [hcR_bd, Real.rpow_nonneg hκ.le (-(1 / 2 : ℝ))]
      _ ≤ (3 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) * (2 * κ ^ (-(1 / 2 : ℝ)) * α * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = 3 * (κ ^ (-(1 / 2 : ℝ)) * κ ^ (-(1 / 2 : ℝ))) * α * t ^ (-(1 / 2 : ℝ)) := by ring
      _ = 3 * κ⁻¹ * α * t ^ (-(1 / 2 : ℝ)) := by rw [hκ_inv_sq]
      _ ≤ 3 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
          gcongr; exact le_one_add_cube hα.le
  have hid : lam - largeLifetimeInvDistSharp k ℓ t cR =
      (lam - κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ)) -
        κ ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4) := by
    rw [largeLifetimeInvDistSharp_apply]; dsimp [κ, αtilde]; ring
  rw [hid]
  calc |(lam - κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ)) -
        κ ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4)|
      ≤ |lam - κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ)| +
          |κ ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4)| := abs_sub _ _
    _ ≤ (|lam - κ ^ (1 / 2 : ℝ) * t| + |αtilde * t ^ (1 / 2 : ℝ)|) +
          κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 1 / 4| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ _)]
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|lam| + |-(κ ^ (1 / 2 : ℝ) * t)| + αtilde * t ^ (1 / 2 : ℝ)) +
          κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 1 / 4| := by
        rw [abs_of_pos (by positivity : 0 < αtilde * t ^ (1 / 2 : ℝ))]
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        rw [sub_eq_add_neg]; exact abs_add_le _ _
    _ = (lam + κ ^ (1 / 2 : ℝ) * t + αtilde * t ^ (1 / 2 : ℝ)) +
          κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 1 / 4| := by
        rw [abs_neg, abs_of_pos hlam_pos, abs_of_pos (by positivity : 0 < κ ^ (1 / 2 : ℝ) * t)]
    _ ≤ 12 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) +
          3 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := add_le_add hpart1 hpart2
    _ = 15 * k₀⁻¹ * (1 + α ^ 3) * t ^ (-(1 / 2 : ℝ)) := by ring

/-! ### Main sharp and target-independent large-lifetime distance inversion theorems -/

/-- Sharp three-term large-lifetime distance inversion theorem: for `k - ℓ⁻¹ ∈ [k₀, k₁]`,
`\alpha_\lambda ≥ \alpha_0`, and large `\lambda`, evaluating `largeLifetimeInvDistSharp` at the
large-lifetime approximate peak time `t = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ` recovers
`\lambda` to error `O((1 + \tilde\alpha_t^3) t^{-1/2})` uniformly in `x_{c3} > 0`. -/
theorem largeLifetimeInvDistSharp_asymp {k₀ k₁ α₀ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hα₀ : 0 < α₀) :
    ∃ (C Λ₀ : ℝ), 0 < C ∧ 1 ≤ Λ₀ ∧
      ∀ {v D k β lam xc3 ℓ : ℝ},
        0 < v → 0 < D → 0 < k → 0 ≤ β → Λ₀ ≤ lam → 0 < xc3 →
        k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ →
        α₀ ≤ largeLifetimeAlpha k lam ℓ → LargeLifetimeCondition k lam ℓ →
        let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
        let t₀ := lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))
        let cR := 3 / 2 + 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀)
        0 < t ∧ Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ ∧
          0 < largeLifetimeAlphaTilde k ℓ t ∧
          |lam - largeLifetimeInvDistSharp k ℓ t cR| ≤
            C * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cₘ, hCₘ, hmod_thm⟩ := largeLifetimeInvDistSharp_moderate_rem hk₀ hk₁ hα₀
  let C : ℝ := 3 * max Cₘ (15 * k₀⁻¹)
  let Λ₀ : ℝ := max 1 (max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2))
  refine ⟨C, Λ₀, by positivity, le_max_left 1 _,
    fun {v D k β lam xc3 ℓ} hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_ge hcond ↦ ?_⟩
  intro t t₀ cR
  have hlam1 : 1 ≤ lam := le_trans (le_max_left 1 _) hlam
  have hlam_bd : max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2) ≤ lam :=
    le_trans (le_max_right 1 _) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have ht : 0 < t := largeLifetimeApproxPeakTime_pos hv hD hk hβ hlam_pos hxc3 hcond
  obtain ⟨hℓ_gt, hαt_pos, hhalf_sq, _⟩ :=
    largeLifetimeAlphaTilde_bounds hk₀ hα₀ hv hD hk hβ hlam_bd hxc3 hκ_ge hα_ge hcond
  change Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ at hℓ_gt
  change 0 < largeLifetimeAlphaTilde k ℓ t at hαt_pos
  have hα_pos : 0 < largeLifetimeAlpha k lam ℓ := largeLifetimeAlpha_pos hk hlam_pos hcond
  have hcube : 1 + (largeLifetimeAlpha k lam ℓ) ^ 3 ≤
      3 * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) := by
    have hsq_le : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ 2 * (largeLifetimeAlphaTilde k ℓ t) ^ 2 := by
      change (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 ≤
        (largeLifetimeAlphaTilde k ℓ t) ^ 2 at hhalf_sq
      linarith only [hhalf_sq]
    have hcube6 : ((largeLifetimeAlpha k lam ℓ) ^ 3) ^ 2 ≤
        (3 * (largeLifetimeAlphaTilde k ℓ t) ^ 3) ^ 2 := by
      calc ((largeLifetimeAlpha k lam ℓ) ^ 3) ^ 2
          = ((largeLifetimeAlpha k lam ℓ) ^ 2) ^ 3 := by ring
        _ ≤ (2 * (largeLifetimeAlphaTilde k ℓ t) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (sq_nonneg _) hsq_le 3
        _ = 8 * ((largeLifetimeAlphaTilde k ℓ t) ^ 3) ^ 2 := by ring
        _ ≤ 9 * ((largeLifetimeAlphaTilde k ℓ t) ^ 3) ^ 2 := by
            gcongr; norm_num
        _ = (3 * (largeLifetimeAlphaTilde k ℓ t) ^ 3) ^ 2 := by ring
    have h3 : (largeLifetimeAlpha k lam ℓ) ^ 3 ≤ 3 * (largeLifetimeAlphaTilde k ℓ t) ^ 3 :=
      le_of_sq_le_sq_of_nonneg (by positivity) hcube6
    linarith only [h3]
  have hmax_bd : |lam - largeLifetimeInvDistSharp k ℓ t cR| ≤
      max Cₘ (15 * k₀⁻¹) * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
    by_cases hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam
    · have h1 := hmod_thm hv hD hk hβ hlam1 hlam_bd hxc3 hκ_ge hκ_le hα_ge hcond hmod
      dsimp only at h1
      calc |lam - largeLifetimeInvDistSharp k ℓ t cR|
          ≤ Cₘ * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) := h1
        _ ≤ max Cₘ (15 * k₀⁻¹) * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) *
              t ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact le_max_left _ _
    · push Not at hmod
      have h2 := largeLifetimeInvDistSharp_large_rem hk₀ hα₀ hv hD hk hβ hlam_bd hxc3
        hκ_ge hα_ge hcond hmod
      dsimp only at h2
      calc |lam - largeLifetimeInvDistSharp k ℓ t cR|
          ≤ 15 * k₀⁻¹ * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) := h2
        _ ≤ max Cₘ (15 * k₀⁻¹) * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) *
              t ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact le_max_right _ _
  refine ⟨ht, hℓ_gt, hαt_pos, ?_⟩
  calc |lam - largeLifetimeInvDistSharp k ℓ t cR|
      ≤ max Cₘ (15 * k₀⁻¹) * (1 + (largeLifetimeAlpha k lam ℓ) ^ 3) * t ^ (-(1 / 2 : ℝ)) :=
        hmax_bd
    _ ≤ max Cₘ (15 * k₀⁻¹) * (3 * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3)) *
          t ^ (-(1 / 2 : ℝ)) := by
        gcongr
    _ = C * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
        dsimp [C]; ring

/-- Unconditional upper bound `\tilde\alpha_t ≤ \alpha_\lambda` at the large-lifetime peak
time `t`. -/
theorem largeLifetimeAlphaTilde_le_alpha {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    largeLifetimeAlphaTilde k ℓ (largeLifetimeApproxPeakTime v D k β lam xc3 ℓ) ≤
      largeLifetimeAlpha k lam ℓ := by
  set κ := k - ℓ⁻¹
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  have ht₀ : 0 < t₀ := by positivity
  have ht_gt : t₀ < t := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond
  have hlog_pos : 0 < Real.log (t / t₀) := Real.log_pos ((one_lt_div ht₀).mpr ht_gt)
  have hneg_log := neg_log_tilde_ratio_eq hv hD hk hβ hlam hxc3 hcond
  dsimp only at hneg_log
  have hle : -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) ≤
      (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    linarith only [hneg_log, hlog_pos]
  rw [largeLifetimeAlphaTilde_apply]
  calc Real.sqrt (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)))
      ≤ Real.sqrt ((largeLifetimeAlpha k lam ℓ) ^ 2) := Real.sqrt_le_sqrt hle
    _ = largeLifetimeAlpha k lam ℓ :=
        Real.sqrt_sq (largeLifetimeAlpha_pos hk hlam hcond).le

/-- Bounded-`\alpha_\lambda` corollary of `largeLifetimeInvDistSharp_asymp`: when
`\alpha_0 \le \alpha_\lambda \le A`, `largeLifetimeInvDistSharp` recovers `\lambda` to
accuracy `O(t^{-1/2})`. -/
theorem largeLifetimeInvDistSharp_asymp_of_alpha_le {k₀ k₁ α₀ A : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hα₀ : 0 < α₀) (hA : 0 ≤ A) :
    ∃ (C Λ₀ : ℝ), 0 < C ∧ 1 ≤ Λ₀ ∧
      ∀ {v D k β lam xc3 ℓ : ℝ},
        0 < v → 0 < D → 0 < k → 0 ≤ β → Λ₀ ≤ lam → 0 < xc3 →
        k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ →
        α₀ ≤ largeLifetimeAlpha k lam ℓ → largeLifetimeAlpha k lam ℓ ≤ A →
        LargeLifetimeCondition k lam ℓ →
        let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
        let t₀ := lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))
        let cR := 3 / 2 + 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀)
        0 < t ∧ Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ ∧
          0 < largeLifetimeAlphaTilde k ℓ t ∧
          |lam - largeLifetimeInvDistSharp k ℓ t cR| ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, Λ₀, hC₀, hΛ₀, hasymp⟩ := largeLifetimeInvDistSharp_asymp hk₀ hk₁ hα₀
  refine ⟨C₀ * (1 + A ^ 3), Λ₀, by positivity, hΛ₀,
    fun {v D k β lam xc3 ℓ} hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hα_hi hcond ↦ ?_⟩
  intro t t₀ cR
  obtain ⟨ht, hℓ_gt, hαt_pos, herr⟩ :=
    hasymp hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hcond
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hΛ₀) hlam
  have hαt_le : largeLifetimeAlphaTilde k ℓ t ≤ A :=
    (largeLifetimeAlphaTilde_le_alpha hv hD hk hβ hlam_pos hxc3 hcond).trans hα_hi
  have hcube : 1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3 ≤ 1 + A ^ 3 := by
    have hpow := pow_le_pow_left₀ hαt_pos.le hαt_le 3
    linarith only [hpow]
  refine ⟨ht, hℓ_gt, hαt_pos, ?_⟩
  calc |lam - largeLifetimeInvDistSharp k ℓ t cR|
      ≤ C₀ * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := herr
    _ ≤ C₀ * (1 + A ^ 3) * t ^ (-(1 / 2 : ℝ)) := by gcongr

/-- Target-independent two-term large-lifetime distance inversion theorem: centering the Robin
shift `c_R / 2 - 1 / 4` at `1` via `largeLifetimeInvDistTwoTerm` incurs a residual depth-unknown
error of at most `(1 / 2) (k - ℓ⁻¹)^{-1/2}` uniformly over all `x_{c3} > 0`, up to
`O((1 + \tilde\alpha_t^3) t^{-1/2})`. -/
theorem largeLifetimeInvDistTwoTerm_asymp {k₀ k₁ α₀ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hα₀ : 0 < α₀) :
    ∃ (C Λ₀ : ℝ), 0 < C ∧ 1 ≤ Λ₀ ∧
      ∀ {v D k β lam xc3 ℓ : ℝ},
        0 < v → 0 < D → 0 < k → 0 ≤ β → Λ₀ ≤ lam → 0 < xc3 →
        k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ →
        α₀ ≤ largeLifetimeAlpha k lam ℓ → LargeLifetimeCondition k lam ℓ →
        let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
        0 < t ∧ Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ ∧
          0 < largeLifetimeAlphaTilde k ℓ t ∧
          |lam - largeLifetimeInvDistTwoTerm k ℓ t| ≤
            (1 / 2 : ℝ) * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) +
              C * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, Λ₀, hC, hΛ₀, hasymp⟩ := largeLifetimeInvDistSharp_asymp hk₀ hk₁ hα₀
  refine ⟨C, Λ₀, hC, hΛ₀,
    fun {v D k β lam xc3 ℓ} hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hcond ↦ ?_⟩
  intro t
  obtain ⟨ht, hℓ_gt, hαt_pos, herr⟩ :=
    hasymp hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hcond
  set κ := k - ℓ⁻¹
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set cR := 3 / 2 + 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀)
  have hκ : 0 < κ := lt_of_lt_of_le hk₀ hκ_ge
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hΛ₀) hlam
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have hcR_lo : 3 / 2 ≤ cR := by
    dsimp [cR]; linarith only [show 0 ≤ 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀) by positivity]
  have hcR_hi : cR ≤ 7 / 2 := by
    dsimp [cR]
    have hfrac : β * v * D * t₀ / (xc3 + β * v * D * t₀) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hxc3]
    have hfrac2 : 2 * β * v * D * t₀ / (xc3 + β * v * D * t₀) =
        2 * (β * v * D * t₀ / (xc3 + β * v * D * t₀)) := by ring
    linarith only [hfrac, hfrac2]
  have hshift_le : |cR / 2 - 5 / 4| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith only [hcR_lo, hcR_hi]
  have hdiff_id : largeLifetimeInvDistSharp k ℓ t cR - largeLifetimeInvDistTwoTerm k ℓ t =
      κ ^ (-(1 / 2 : ℝ)) * (cR / 2 - 5 / 4) := by
    rw [largeLifetimeInvDistSharp_apply, largeLifetimeInvDistTwoTerm_apply]
    dsimp [κ]; ring
  have hdiff_bd : |largeLifetimeInvDistSharp k ℓ t cR - largeLifetimeInvDistTwoTerm k ℓ t| ≤
      (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) := by
    rw [hdiff_id, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ _)]
    calc κ ^ (-(1 / 2 : ℝ)) * |cR / 2 - 5 / 4|
        ≤ κ ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hshift_le (Real.rpow_nonneg hκ.le _)
      _ = (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) := by ring
  refine ⟨ht, hℓ_gt, hαt_pos, ?_⟩
  have htri : |lam - largeLifetimeInvDistTwoTerm k ℓ t| ≤
      |lam - largeLifetimeInvDistSharp k ℓ t cR| +
        |largeLifetimeInvDistSharp k ℓ t cR - largeLifetimeInvDistTwoTerm k ℓ t| := by
    have heq : lam - largeLifetimeInvDistTwoTerm k ℓ t =
        (lam - largeLifetimeInvDistSharp k ℓ t cR) +
          (largeLifetimeInvDistSharp k ℓ t cR - largeLifetimeInvDistTwoTerm k ℓ t) := by ring
    rw [heq]; exact abs_add_le _ _
  calc |lam - largeLifetimeInvDistTwoTerm k ℓ t|
      ≤ |lam - largeLifetimeInvDistSharp k ℓ t cR| +
          |largeLifetimeInvDistSharp k ℓ t cR - largeLifetimeInvDistTwoTerm k ℓ t| := htri
    _ ≤ C * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * κ ^ (-(1 / 2 : ℝ)) := add_le_add herr hdiff_bd
    _ = (1 / 2 : ℝ) * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) +
          C * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := by
        dsimp [κ]; ring

end Papers.arxiv_2502_01037
