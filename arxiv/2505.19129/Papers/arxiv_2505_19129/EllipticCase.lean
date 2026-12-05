

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, Meirong
   Zhang, "A novel and application-oriented inverse nodal problem for Sturm-Liouville
   operators", arXiv:2505.19129, https://arxiv.org/abs/2505.19129. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19129.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Explicit Elliptic Evaluation and Uniqueness for `p = 2, i = 1, m = 2`

Exact complete elliptic integral evaluations, repaired critical systems, monotonicity, and
derivative-sign uniqueness of the shifted eigenvalue parameter `μ` for the quadratic case
`p = 2, i = 1, m = 2` of Y. He, M. Wu, Y. Xia, and M. Zhang, *A novel and application-oriented
inverse nodal problem for Sturm-Liouville operators* (`arXiv:2505.19129`, `INP20250626.tex`).

We use `TauCeti.Real.ellipticKParam` (`𝔼₁(s)`) and `TauCeti.Real.ellipticEParam` (`𝔼₂(s)`)
directly; their Jacobi algebraic `[0, 1]` integral representations are given by
`TauCeti.Real.ellipticKParam_eq_jacobi_integral` and
`TauCeti.Real.ellipticEParam_eq_jacobi_integral`:
- `0 < T_* < 1 / 2` (`ε = -1`): explicit `lowerNodalT`, `lowerNodalU`, `lowerNodalV`,
  `upperNodalT`, `upperNodalU`, and `upperNodalV` formulas, strict positivity of `V`,
  division-free `α² U` / `β² U` identities, and equivalence of the nodal system.
- `1 / 2 < T_* < 1` (`ε = 1`): explicit elliptic representations with repaired positive signs for
  `lowerNodalV` and `upperNodalV`, restored `√` and `1 / α²`, `1 / β²` prefactors for
  `lowerNodalU` and `upperNodalU`, equivalence of the nodal system, and equivalence of the
  simultaneously negated balance equation.
- Strict monotonicity of `lowerNodalV 2 (-1)` on `[0, ∞)`, sign-definite derivative of
  `nodalMismatchG 2 1 2 T_*` on `nodalSpectralWindow 1 2 T_*` (`< 0` for `0 < T_* < 1 / 2`,
  `> 0` for `1 / 2 < T_* < 1`), strict monotonicity/antitonicity and injectivity of
  `nodalMismatchG 2 1 2 T_*`, and concrete `[Nontrivial]` evaluation witnesses.

## Main declarations

* `lowerNodalT_two_neg_one`, `sq_mul_lowerNodalU_two_neg_one`, `lowerNodalU_two_neg_one`,
  `lowerNodalV_two_neg_one`, `lowerNodalV_two_neg_one_pos`, `upperNodalT_two_neg_one`,
  `sq_mul_upperNodalU_two_neg_one`, `upperNodalU_two_neg_one`, `upperNodalV_two_neg_one`,
  `upperNodalV_two_neg_one_pos`, `lowerNodalT_two_neg_one_eq_jacobi`,
  `lowerNodalV_two_neg_one_eq_jacobi`, `elliptic_system_iff_of_lt_half`,
  `elliptic_invSystem_iff_of_lt_half`.
* `lowerNodalT_two_one`, `sq_mul_lowerNodalU_two_one`, `lowerNodalU_two_one`,
  `lowerNodalV_two_one`, `lowerNodalV_two_one_pos`, `upperNodalT_two_one`,
  `sq_mul_upperNodalU_two_one`, `upperNodalU_two_one`, `upperNodalV_two_one`,
  `upperNodalV_two_one_pos`, `elliptic_system_iff_of_half_lt`,
  `elliptic_system_negated_iff_of_half_lt`, `elliptic_invSystem_iff_of_half_lt`.
* `strictMonoOn_lowerNodalV_two_neg_one`, `deriv_nodalMismatchG_two_neg_of_lt_half`,
  `strictAntiOn_nodalMismatchG_two_of_lt_half`, `deriv_nodalMismatchG_two_pos_of_half_lt`,
  `strictMonoOn_nodalMismatchG_two_of_half_lt`, `injOn_nodalMismatchG_two`.
* `mem_nodalSpectralWindow_one_two_quarter`, `deriv_nodalMismatchG_two_quarter_neg`,
  `mem_nodalSpectralWindow_one_two_three_quarters`, `deriv_nodalMismatchG_two_three_quarters_pos`,
  `not_mem_nodalSpectralWindow_one_two_quarter_pi_sq`,
  `not_deriv_nodalMismatchG_two_three_quarters_neg`.

## Source correspondence

Corresponds to Section 3.4 (including Remark 3.8) of `INP20250626.tex` (arXiv v2):
* `0 < T_* < 1 / 2` elliptic integral formulas and system: `lowerNodalT_two_neg_one`,
  `lowerNodalU_two_neg_one`, `lowerNodalV_two_neg_one`, `upperNodalT_two_neg_one`,
  `upperNodalU_two_neg_one`, `upperNodalV_two_neg_one`, `elliptic_system_iff_of_lt_half`,
  together with `TauCeti.Real.ellipticKParam_eq_jacobi_integral` and
  `TauCeti.Real.ellipticEParam_eq_jacobi_integral`.
* `1 / 2 < T_* < 1` elliptic integral formulas and system: `lowerNodalT_two_one`,
  `lowerNodalU_two_one`, `lowerNodalV_two_one`, `upperNodalT_two_one`, `upperNodalU_two_one`,
  `upperNodalV_two_one`, `elliptic_system_iff_of_half_lt`,
  `elliptic_system_negated_iff_of_half_lt`.
* Monotonicity of `\underline{\mathbf{V}}_2`, derivative sign of `G`, and uniqueness of `\lambda_2`:
  `strictMonoOn_lowerNodalV_two_neg_one`, `deriv_nodalMismatchG_two_neg_of_lt_half`,
  `strictAntiOn_nodalMismatchG_two_of_lt_half`, `deriv_nodalMismatchG_two_pos_of_half_lt`,
  `strictMonoOn_nodalMismatchG_two_of_half_lt`, `injOn_nodalMismatchG_two`.
-/

@[expose] public section

open Filter ODE Set
open scoped Topology

namespace Papers.«arxiv_2505_19129»

private lemma two_div_sqrt_four_add_two_mul {x : ℝ} (hx : -2 < x) :
    2 / Real.sqrt (4 + 2 * x) = Real.sqrt (2 / (2 + x)) := by
  have h2x : 0 < 2 + x := by linarith
  have h4x : 0 < 4 + 2 * x := by linarith
  rw [show (2 : ℝ) / Real.sqrt (4 + 2 * x) = Real.sqrt 4 / Real.sqrt (4 + 2 * x) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [h2x.ne', h4x.ne']
  ring

private lemma two_div_sqrt_four_sub_two_mul {x : ℝ} (hx : x < 2) :
    2 / Real.sqrt (4 - 2 * x) = Real.sqrt (2 / (2 - x)) := by
  simpa [sub_eq_add_neg, mul_neg] using two_div_sqrt_four_add_two_mul (x := -x) (by linarith)

/-! ### 1. Elliptic Representations for `0 < T_* < 1 / 2` (`ε = -1`) -/

section LtHalf

/-- Closed-form complete elliptic representation of `ODE.lowerNodalT 2 (-1) α` for `-1 < α`
(covering the regime `α ∈ (0, ∞)`). -/
theorem lowerNodalT_two_neg_one {α : ℝ} (hα : -1 < α) :
    lowerNodalT 2 (-1) α =
      Real.sqrt (2 / (2 + α)) * TauCeti.Real.ellipticKParam (-α / (2 + α)) := by
  rw [lowerNodalT_eq_halfWaveMoment, show -(-1 : ℝ) * α = α by ring,
    halfWaveMoment_zero_two hα, two_div_sqrt_four_add_two_mul (by linarith)]

/-- Division-free fourth-moment elliptic identity for `ODE.lowerNodalU 2 (-1) α` valid on the
sharp integrability domain `-1 < α` (including `α = 0`). -/
theorem sq_mul_lowerNodalU_two_neg_one {α : ℝ} (hα : -1 < α) :
    α ^ 2 * lowerNodalU 2 (-1) α =
      Real.sqrt (4 + 2 * α) / 3 *
        ((4 + α) * TauCeti.Real.ellipticKParam (-α / (2 + α)) -
          4 * TauCeti.Real.ellipticEParam (-α / (2 + α))) := by
  rw [lowerNodalU_two_eq_halfWaveMoment, show -(-1 : ℝ) * α = α by ring,
    sq_mul_halfWaveMoment_four_two hα]

/-- Repaired complete elliptic representation of `ODE.lowerNodalU 2 (-1) α` for `-1 < α` and
`α ≠ 0` (covering `α ∈ (0, ∞)`). -/
theorem lowerNodalU_two_neg_one {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    lowerNodalU 2 (-1) α =
      Real.sqrt (4 + 2 * α) / (3 * α ^ 2) *
        ((4 + α) * TauCeti.Real.ellipticKParam (-α / (2 + α)) -
          4 * TauCeti.Real.ellipticEParam (-α / (2 + α))) := by
  rw [lowerNodalU_two_eq_halfWaveMoment, show -(-1 : ℝ) * α = α by ring,
    halfWaveMoment_four_two hα hα0]

/-- Closed-form complete elliptic representation of `ODE.lowerNodalV 2 (-1) α` for `0 ≤ α`. -/
theorem lowerNodalV_two_neg_one {α : ℝ} (hα : 0 ≤ α) :
    lowerNodalV 2 (-1) α =
      Real.sqrt (4 + 2 * α) *
        (-TauCeti.Real.ellipticKParam (-α / (2 + α)) +
          TauCeti.Real.ellipticEParam (-α / (2 + α))) := by
  rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) hα, show -(-1 : ℝ) * α = α by ring,
    halfWaveScaledV_two_of_nonneg hα]
  ring

/-- Strict positivity `0 < ODE.lowerNodalV 2 (-1) α` for all `0 < α`. -/
theorem lowerNodalV_two_neg_one_pos {α : ℝ} (hα : 0 < α) :
    0 < lowerNodalV 2 (-1) α := by
  rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) hα.le, show -(-1 : ℝ) * α = α by ring]
  exact halfWaveScaledV_pos one_lt_two (by linarith) hα.ne'

/-- Jacobi `[0, 1]` algebraic integral representation of `ODE.lowerNodalT 2 (-1) α` for
`-1 < α`. -/
theorem lowerNodalT_two_neg_one_eq_jacobi {α : ℝ} (hα : -1 < α) :
    lowerNodalT 2 (-1) α =
      Real.sqrt (2 / (2 + α)) *
        ∫ t in (0 : ℝ)..1,
          1 / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (-α / (2 + α)) * t ^ 2)) := by
  rw [lowerNodalT_two_neg_one hα,
    TauCeti.Real.ellipticKParam_eq_jacobi_integral (TauCeti.Real.neg_div_two_add_lt_one hα)]

/-- Jacobi `[0, 1]` algebraic integral representation of `ODE.lowerNodalV 2 (-1) α` for
`0 ≤ α`. -/
theorem lowerNodalV_two_neg_one_eq_jacobi {α : ℝ} (hα : 0 ≤ α) :
    lowerNodalV 2 (-1) α =
      Real.sqrt (4 + 2 * α) *
        (-(∫ t in (0 : ℝ)..1,
            1 / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (-α / (2 + α)) * t ^ 2))) +
          ∫ t in (0 : ℝ)..1, Real.sqrt (1 - (-α / (2 + α)) * t ^ 2) / Real.sqrt (1 - t ^ 2)) := by
  have hs := TauCeti.Real.neg_div_two_add_lt_one (by linarith : (-1 : ℝ) < α)
  rw [lowerNodalV_two_neg_one hα, TauCeti.Real.ellipticKParam_eq_jacobi_integral hs,
    TauCeti.Real.ellipticEParam_eq_jacobi_integral hs.le]

/-- Closed-form complete elliptic representation of `ODE.upperNodalT 2 (-1) β` for `β < 1`
(covering `β ∈ (0, 1)`). -/
theorem upperNodalT_two_neg_one {β : ℝ} (hβ : β < 1) :
    upperNodalT 2 (-1) β =
      Real.sqrt (2 / (2 - β)) * TauCeti.Real.ellipticKParam (β / (2 - β)) := by
  rw [upperNodalT_eq_halfWaveMoment, show (-1 : ℝ) * β = -β by ring,
    halfWaveMoment_zero_two (by linarith), show -(-β) / (2 + -β) = β / (2 - β) by ring,
    show 4 + 2 * -β = 4 - 2 * β by ring, two_div_sqrt_four_sub_two_mul (by linarith)]

/-- Division-free fourth-moment elliptic identity for `ODE.upperNodalU 2 (-1) β` valid for
all `β < 1` (including `β = 0`). -/
theorem sq_mul_upperNodalU_two_neg_one {β : ℝ} (hβ : β < 1) :
    β ^ 2 * upperNodalU 2 (-1) β =
      Real.sqrt (4 - 2 * β) / 3 *
        ((4 - β) * TauCeti.Real.ellipticKParam (β / (2 - β)) -
          4 * TauCeti.Real.ellipticEParam (β / (2 - β))) := by
  rw [upperNodalU_two_eq_halfWaveMoment, show (-1 : ℝ) * β = -β by ring]
  simpa only [neg_sq, neg_neg, show 4 + 2 * -β = 4 - 2 * β by ring,
    show 4 + -β = 4 - β by ring, show 2 + -β = 2 - β by ring] using
    sq_mul_halfWaveMoment_four_two (σ := -β) (by linarith)

/-- Repaired complete elliptic representation of `ODE.upperNodalU 2 (-1) β` for `β < 1` and
`β ≠ 0` (covering `β ∈ (0, 1)`). -/
theorem upperNodalU_two_neg_one {β : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0) :
    upperNodalU 2 (-1) β =
      Real.sqrt (4 - 2 * β) / (3 * β ^ 2) *
        ((4 - β) * TauCeti.Real.ellipticKParam (β / (2 - β)) -
          4 * TauCeti.Real.ellipticEParam (β / (2 - β))) := by
  rw [upperNodalU_two_eq_halfWaveMoment, show (-1 : ℝ) * β = -β by ring,
    halfWaveMoment_four_two (by linarith) (neg_ne_zero.mpr hβ0)]
  simp only [neg_sq, neg_neg, show 4 + 2 * -β = 4 - 2 * β by ring,
    show 4 + -β = 4 - β by ring, show 2 + -β = 2 - β by ring]

/-- Closed-form complete elliptic representation of `ODE.upperNodalV 2 (-1) β` for `0 ≤ β` and
`β < 1`. -/
theorem upperNodalV_two_neg_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    upperNodalV 2 (-1) β =
      Real.sqrt (4 - 2 * β) *
        (TauCeti.Real.ellipticKParam (β / (2 - β)) -
          TauCeti.Real.ellipticEParam (β / (2 - β))) := by
  rw [upperNodalV_eq_halfWaveScaledV (Or.inl rfl) hβ0, show (-1 : ℝ) * β = -β by ring,
    halfWaveScaledV_two_of_nonpos (by linarith) (by linarith)]
  simp only [neg_neg, show 4 + 2 * -β = 4 - 2 * β by ring, show 2 + -β = 2 - β by ring]

/-- Strict positivity `0 < ODE.upperNodalV 2 (-1) β` for all `β ∈ Ioo 0 1`. -/
theorem upperNodalV_two_neg_one_pos {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    0 < upperNodalV 2 (-1) β := by
  rw [upperNodalV_eq_halfWaveScaledV (Or.inl rfl) hβ.1.le, show (-1 : ℝ) * β = -β by ring]
  exact halfWaveScaledV_pos one_lt_two (by linarith [hβ.2]) (neg_ne_zero.mpr hβ.1.ne')

/-- Equivalence between the nodal time-and-moment system (`ε = -1`) and the explicit complete
elliptic system for `α₂ > 0` and `β₂ ∈ (0, 1)`. -/
theorem elliptic_system_iff_of_lt_half {T_star lam_2 α_2 β_2 : ℝ}
    (hα : 0 < α_2) (hβ : β_2 ∈ Ioo (0 : ℝ) 1) :
    (T_star = 2 * lowerNodalT 2 (-1) α_2 / Real.sqrt lam_2 ∧
      1 - T_star = 2 * upperNodalT 2 (-1) β_2 / Real.sqrt lam_2 ∧
      lowerNodalV 2 (-1) α_2 = upperNodalV 2 (-1) β_2) ↔
    (T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 + α_2)) *
        TauCeti.Real.ellipticKParam (-α_2 / (2 + α_2)) ∧
      1 - T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 - β_2)) *
        TauCeti.Real.ellipticKParam (β_2 / (2 - β_2)) ∧
      Real.sqrt (4 + 2 * α_2) *
        (-TauCeti.Real.ellipticKParam (-α_2 / (2 + α_2)) +
          TauCeti.Real.ellipticEParam (-α_2 / (2 + α_2))) =
      Real.sqrt (4 - 2 * β_2) *
        (TauCeti.Real.ellipticKParam (β_2 / (2 - β_2)) -
          TauCeti.Real.ellipticEParam (β_2 / (2 - β_2)))) := by
  rw [lowerNodalT_two_neg_one (by linarith), upperNodalT_two_neg_one hβ.2,
    lowerNodalV_two_neg_one hα.le, upperNodalV_two_neg_one hβ.1.le hβ.2]
  simp only [show ∀ a b c : ℝ, 2 * (a * b) / c = 2 / c * a * b by intros; ring]

/-- Equivalence between the inverse-time nodal system (`lowerNodalTInv`, `upperNodalTInv`,
`ε = -1`) and the explicit complete elliptic system for `0 < T_* < 1 / 2`, `0 < λ₂`, `0 < α₂`, and
`β₂ ∈ (0, 1)`. -/
theorem elliptic_invSystem_iff_of_lt_half {T_star lam_2 α_2 β_2 : ℝ}
    (hT₀ : 0 < T_star) (hTh : T_star < 1 / 2) (hlam : 0 < lam_2)
    (hα : 0 < α_2) (hβ : β_2 ∈ Ioo (0 : ℝ) 1) :
    (α_2 = lowerNodalTInv 2 (-1) (Real.sqrt lam_2 * T_star / 2) ∧
      β_2 = upperNodalTInv 2 (-1) (Real.sqrt lam_2 * (1 - T_star) / 2) ∧
      lowerNodalV 2 (-1) α_2 = upperNodalV 2 (-1) β_2) ↔
    (T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 + α_2)) *
        TauCeti.Real.ellipticKParam (-α_2 / (2 + α_2)) ∧
      1 - T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 - β_2)) *
        TauCeti.Real.ellipticKParam (β_2 / (2 - β_2)) ∧
      Real.sqrt (4 + 2 * α_2) *
        (-TauCeti.Real.ellipticKParam (-α_2 / (2 + α_2)) +
          TauCeti.Real.ellipticEParam (-α_2 / (2 + α_2))) =
      Real.sqrt (4 - 2 * β_2) *
        (TauCeti.Real.ellipticKParam (β_2 / (2 - β_2)) -
          TauCeti.Real.ellipticEParam (β_2 / (2 - β_2)))) := by
  have hsq_pos : 0 < Real.sqrt lam_2 := Real.sqrt_pos.mpr hlam
  have hy₁_pos : 0 < Real.sqrt lam_2 * T_star / 2 := by positivity
  have hy₂_pos : 0 < Real.sqrt lam_2 * (1 - T_star) / 2 := by
    have : 0 < 1 - T_star := by linarith
    positivity
  rw [← elliptic_system_iff_of_lt_half hα hβ]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h
      have hT := congrArg (lowerNodalT 2 (-1)) h
      rw [lowerNodalT_lowerNodalTInv (Or.inl rfl) one_lt_two hy₁_pos] at hT
      field_simp [hsq_pos.ne']
      linarith
    · intro h
      have hy : Real.sqrt lam_2 * T_star / 2 = lowerNodalT 2 (-1) α_2 := by
        field_simp [hsq_pos.ne'] at h ⊢
        linarith
      rw [hy, lowerNodalTInv_neg_one_lowerNodalT one_lt_two (by linarith)]
  · constructor
    · intro h
      have hT := congrArg (upperNodalT 2 (-1)) h
      rw [upperNodalT_upperNodalTInv (Or.inl rfl) one_lt_two hy₂_pos] at hT
      field_simp [hsq_pos.ne']
      linarith
    · intro h
      have hy : Real.sqrt lam_2 * (1 - T_star) / 2 = upperNodalT 2 (-1) β_2 := by
        field_simp [hsq_pos.ne'] at h ⊢
        linarith
      rw [hy, upperNodalTInv_neg_one_upperNodalT one_lt_two hβ.2]

end LtHalf

/-! ### 2. Elliptic Representations for `1 / 2 < T_* < 1` (`ε = 1`) -/

section HalfLt

/-- Closed-form complete elliptic representation of `ODE.lowerNodalT 2 1 α` for `α < 1`
(covering `α ∈ (0, 1)`). -/
theorem lowerNodalT_two_one {α : ℝ} (hα : α < 1) :
    lowerNodalT 2 1 α =
      Real.sqrt (2 / (2 - α)) * TauCeti.Real.ellipticKParam (α / (2 - α)) := by
  rw [lowerNodalT_eq_halfWaveMoment, show -(1 : ℝ) * α = -α by ring,
    halfWaveMoment_zero_two (by linarith), show -(-α) / (2 + -α) = α / (2 - α) by ring,
    show 4 + 2 * -α = 4 - 2 * α by ring, two_div_sqrt_four_sub_two_mul (by linarith)]

/-- Division-free fourth-moment elliptic identity for `ODE.lowerNodalU 2 1 α` valid for
all `α < 1` (including `α = 0`). -/
theorem sq_mul_lowerNodalU_two_one {α : ℝ} (hα : α < 1) :
    α ^ 2 * lowerNodalU 2 1 α =
      Real.sqrt (4 - 2 * α) / 3 *
        ((4 - α) * TauCeti.Real.ellipticKParam (α / (2 - α)) -
          4 * TauCeti.Real.ellipticEParam (α / (2 - α))) := by
  rw [lowerNodalU_two_eq_halfWaveMoment, show -(1 : ℝ) * α = -α by ring]
  simpa only [neg_sq, neg_neg, show 4 + 2 * -α = 4 - 2 * α by ring,
    show 4 + -α = 4 - α by ring, show 2 + -α = 2 - α by ring] using
    sq_mul_halfWaveMoment_four_two (σ := -α) (by linarith)

/-- Repaired complete elliptic representation of `ODE.lowerNodalU 2 1 α` for `α < 1` and
`α ≠ 0` (covering `α ∈ (0, 1)`). -/
theorem lowerNodalU_two_one {α : ℝ} (hα : α < 1) (hα0 : α ≠ 0) :
    lowerNodalU 2 1 α =
      Real.sqrt (4 - 2 * α) / (3 * α ^ 2) *
        ((4 - α) * TauCeti.Real.ellipticKParam (α / (2 - α)) -
          4 * TauCeti.Real.ellipticEParam (α / (2 - α))) := by
  rw [lowerNodalU_two_eq_halfWaveMoment, show -(1 : ℝ) * α = -α by ring,
    halfWaveMoment_four_two (by linarith) (neg_ne_zero.mpr hα0)]
  simp only [neg_sq, neg_neg, show 4 + 2 * -α = 4 - 2 * α by ring,
    show 4 + -α = 4 - α by ring, show 2 + -α = 2 - α by ring]

/-- Repaired positive-sign complete elliptic representation of `ODE.lowerNodalV 2 1 α` for
`0 ≤ α` and `α < 1`. -/
theorem lowerNodalV_two_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    lowerNodalV 2 1 α =
      Real.sqrt (4 - 2 * α) *
        (TauCeti.Real.ellipticKParam (α / (2 - α)) -
          TauCeti.Real.ellipticEParam (α / (2 - α))) := by
  rw [lowerNodalV_eq_halfWaveScaledV (Or.inr rfl) hα0, show -(1 : ℝ) * α = -α by ring,
    halfWaveScaledV_two_of_nonpos (by linarith) (by linarith)]
  simp only [neg_neg, show 4 + 2 * -α = 4 - 2 * α by ring, show 2 + -α = 2 - α by ring]

/-- Strict positivity `0 < ODE.lowerNodalV 2 1 α` for all `α ∈ Ioo 0 1`. -/
theorem lowerNodalV_two_one_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 < lowerNodalV 2 1 α := by
  rw [lowerNodalV_eq_halfWaveScaledV (Or.inr rfl) hα.1.le, show -(1 : ℝ) * α = -α by ring]
  exact halfWaveScaledV_pos one_lt_two (by linarith [hα.2]) (neg_ne_zero.mpr hα.1.ne')

/-- Closed-form complete elliptic representation of `ODE.upperNodalT 2 1 β` for `-1 < β`
(covering `β ∈ (0, ∞)`). -/
theorem upperNodalT_two_one {β : ℝ} (hβ : -1 < β) :
    upperNodalT 2 1 β =
      Real.sqrt (2 / (2 + β)) * TauCeti.Real.ellipticKParam (-β / (2 + β)) := by
  rw [upperNodalT_eq_halfWaveMoment, one_mul, halfWaveMoment_zero_two hβ,
    two_div_sqrt_four_add_two_mul (by linarith)]

/-- Division-free fourth-moment elliptic identity for `ODE.upperNodalU 2 1 β` valid for
all `-1 < β` (including `β = 0`). -/
theorem sq_mul_upperNodalU_two_one {β : ℝ} (hβ : -1 < β) :
    β ^ 2 * upperNodalU 2 1 β =
      Real.sqrt (4 + 2 * β) / 3 *
        ((4 + β) * TauCeti.Real.ellipticKParam (-β / (2 + β)) -
          4 * TauCeti.Real.ellipticEParam (-β / (2 + β))) := by
  rw [upperNodalU_two_eq_halfWaveMoment, one_mul, sq_mul_halfWaveMoment_four_two hβ]

/-- Repaired complete elliptic representation of `ODE.upperNodalU 2 1 β` for `-1 < β` and
`β ≠ 0` (covering `β ∈ (0, ∞)`). -/
theorem upperNodalU_two_one {β : ℝ} (hβ : -1 < β) (hβ0 : β ≠ 0) :
    upperNodalU 2 1 β =
      Real.sqrt (4 + 2 * β) / (3 * β ^ 2) *
        ((4 + β) * TauCeti.Real.ellipticKParam (-β / (2 + β)) -
          4 * TauCeti.Real.ellipticEParam (-β / (2 + β))) := by
  rw [upperNodalU_two_eq_halfWaveMoment, one_mul, halfWaveMoment_four_two hβ hβ0]

/-- Repaired positive-sign complete elliptic representation of `ODE.upperNodalV 2 1 β` for
`0 ≤ β`. -/
theorem upperNodalV_two_one {β : ℝ} (hβ : 0 ≤ β) :
    upperNodalV 2 1 β =
      Real.sqrt (4 + 2 * β) *
        (-TauCeti.Real.ellipticKParam (-β / (2 + β)) +
          TauCeti.Real.ellipticEParam (-β / (2 + β))) := by
  rw [upperNodalV_eq_halfWaveScaledV (Or.inr rfl) hβ, one_mul,
    halfWaveScaledV_two_of_nonneg hβ]
  ring

/-- Strict positivity `0 < ODE.upperNodalV 2 1 β` for all `0 < β`. -/
theorem upperNodalV_two_one_pos {β : ℝ} (hβ : 0 < β) :
    0 < upperNodalV 2 1 β := by
  rw [upperNodalV_eq_halfWaveScaledV (Or.inr rfl) hβ.le, one_mul]
  exact halfWaveScaledV_pos one_lt_two (by linarith) hβ.ne'

/-- Equivalence between the nodal time-and-moment system (`ε = 1`) and the repaired positive-sign
complete elliptic system for `α₂ ∈ (0, 1)` and `0 < β₂`. -/
theorem elliptic_system_iff_of_half_lt {T_star lam_2 α_2 β_2 : ℝ}
    (hα : α_2 ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β_2) :
    (T_star = 2 * lowerNodalT 2 1 α_2 / Real.sqrt lam_2 ∧
      1 - T_star = 2 * upperNodalT 2 1 β_2 / Real.sqrt lam_2 ∧
      lowerNodalV 2 1 α_2 = upperNodalV 2 1 β_2) ↔
    (T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 - α_2)) *
        TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) ∧
      1 - T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 + β_2)) *
        TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) ∧
      Real.sqrt (4 - 2 * α_2) *
        (TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) -
          TauCeti.Real.ellipticEParam (α_2 / (2 - α_2))) =
      Real.sqrt (4 + 2 * β_2) *
        (-TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) +
          TauCeti.Real.ellipticEParam (-β_2 / (2 + β_2)))) := by
  rw [lowerNodalT_two_one hα.2, upperNodalT_two_one (by linarith),
    lowerNodalV_two_one hα.1.le hα.2, upperNodalV_two_one hβ.le]
  simp only [show ∀ a b c : ℝ, 2 * (a * b) / c = 2 / c * a * b by intros; ring]

/-- Equivalence showing that the simultaneously negated balance equation from the `1 / 2 < T_* < 1`
case remains equivalent to `ODE.lowerNodalV 2 1 α₂ = ODE.upperNodalV 2 1 β₂` (and hence to the
nodal time-and-moment system) by negation. -/
theorem elliptic_system_negated_iff_of_half_lt {T_star lam_2 α_2 β_2 : ℝ}
    (hα : α_2 ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β_2) :
    (T_star = 2 * lowerNodalT 2 1 α_2 / Real.sqrt lam_2 ∧
      1 - T_star = 2 * upperNodalT 2 1 β_2 / Real.sqrt lam_2 ∧
      lowerNodalV 2 1 α_2 = upperNodalV 2 1 β_2) ↔
    (T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 - α_2)) *
        TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) ∧
      1 - T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 + β_2)) *
        TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) ∧
      Real.sqrt (4 - 2 * α_2) *
        (-TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) +
          TauCeti.Real.ellipticEParam (α_2 / (2 - α_2))) =
      Real.sqrt (4 + 2 * β_2) *
        (TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) -
          TauCeti.Real.ellipticEParam (-β_2 / (2 + β_2)))) := by
  rw [elliptic_system_iff_of_half_lt hα hβ]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor <;> intro h <;> linear_combination -h

/-- Equivalence between the inverse-time nodal system (`lowerNodalTInv`, `upperNodalTInv`,
`ε = 1`) and the repaired positive-sign complete elliptic system for `1 / 2 < T_* < 1`,
`0 < λ₂`, `α₂ ∈ (0, 1)`, and `0 < β₂`. -/
theorem elliptic_invSystem_iff_of_half_lt {T_star lam_2 α_2 β_2 : ℝ}
    (hTh : 1 / 2 < T_star) (hT₁ : T_star < 1) (hlam : 0 < lam_2)
    (hα : α_2 ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β_2) :
    (α_2 = lowerNodalTInv 2 1 (Real.sqrt lam_2 * T_star / 2) ∧
      β_2 = upperNodalTInv 2 1 (Real.sqrt lam_2 * (1 - T_star) / 2) ∧
      lowerNodalV 2 1 α_2 = upperNodalV 2 1 β_2) ↔
    (T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 - α_2)) *
        TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) ∧
      1 - T_star = 2 / Real.sqrt lam_2 * Real.sqrt (2 / (2 + β_2)) *
        TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) ∧
      Real.sqrt (4 - 2 * α_2) *
        (TauCeti.Real.ellipticKParam (α_2 / (2 - α_2)) -
          TauCeti.Real.ellipticEParam (α_2 / (2 - α_2))) =
      Real.sqrt (4 + 2 * β_2) *
        (-TauCeti.Real.ellipticKParam (-β_2 / (2 + β_2)) +
          TauCeti.Real.ellipticEParam (-β_2 / (2 + β_2)))) := by
  have hsq_pos : 0 < Real.sqrt lam_2 := Real.sqrt_pos.mpr hlam
  have hT₀ : 0 < T_star := by linarith
  have hy₁_pos : 0 < Real.sqrt lam_2 * T_star / 2 := by positivity
  have hy₂_pos : 0 < Real.sqrt lam_2 * (1 - T_star) / 2 := by
    have : 0 < 1 - T_star := by linarith
    positivity
  rw [← elliptic_system_iff_of_half_lt hα hβ]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h
      have hT := congrArg (lowerNodalT 2 1) h
      rw [lowerNodalT_lowerNodalTInv (Or.inr rfl) one_lt_two hy₁_pos] at hT
      field_simp [hsq_pos.ne']
      linarith
    · intro h
      have hy : Real.sqrt lam_2 * T_star / 2 = lowerNodalT 2 1 α_2 := by
        field_simp [hsq_pos.ne'] at h ⊢
        linarith
      rw [hy, lowerNodalTInv_one_lowerNodalT one_lt_two hα.2]
  · constructor
    · intro h
      have hT := congrArg (upperNodalT 2 1) h
      rw [upperNodalT_upperNodalTInv (Or.inr rfl) one_lt_two hy₂_pos] at hT
      field_simp [hsq_pos.ne']
      linarith
    · intro h
      have hy : Real.sqrt lam_2 * (1 - T_star) / 2 = upperNodalT 2 1 β_2 := by
        field_simp [hsq_pos.ne'] at h ⊢
        linarith
      rw [hy, upperNodalTInv_one_upperNodalT one_lt_two (by linarith)]

end HalfLt

/-! ### 3. Strict Monotonicity, Derivative Sign, and Injectivity of `G` -/

section MonotonicityAndUniqueness

/-- Strict monotonicity of `ODE.lowerNodalV 2 (-1)` on `[0, ∞)`. -/
theorem strictMonoOn_lowerNodalV_two_neg_one :
    StrictMonoOn (lowerNodalV 2 (-1)) (Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) (mem_Ici.mp hα₁),
    lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) (mem_Ici.mp hα₂),
    show -(-1 : ℝ) * α₁ = α₁ by ring, show -(-1 : ℝ) * α₂ = α₂ by ring]
  exact strictMonoOn_halfWaveScaledV_Ici_zero (by norm_num) hα₁ hα₂ hlt

private lemma hasDerivAt_scaledV_comp_inv_of_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hσ : 0 < halfWaveMomentInv 2 (Real.sqrt μ * L / 2)) :
    ∃ d < 0,
      HasDerivAt (fun x : ℝ ↦ halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * L / 2)))
        d μ := by
  let y : ℝ := Real.sqrt μ * L / 2
  let σ : ℝ := halfWaveMomentInv 2 y
  have hy : 0 < y := by positivity
  have hσ_gt : -1 < σ := halfWaveMomentInv_mem_Ioi one_lt_two hy
  have hy_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * L / 2)
      (1 / (2 * Real.sqrt μ) * L / 2) μ :=
    (((Real.hasDerivAt_sqrt hμ.ne').mul_const L).div_const 2)
  have hinv_deriv : HasDerivAt (halfWaveMomentInv 2) ((deriv (halfWaveMoment 0 2) σ)⁻¹) y :=
    hasDerivAt_halfWaveMomentInv one_lt_two hy
  have hV_deriv : HasDerivAt (halfWaveScaledV 2) (deriv (halfWaveScaledV 2) σ) σ :=
    (hasDerivAt_halfWaveScaledV_of_pos one_lt_two hσ).differentiableAt.hasDerivAt
  have hcomp := hV_deriv.comp μ (hinv_deriv.comp μ hy_deriv)
  have hdV : 0 < deriv (halfWaveScaledV 2) σ :=
    deriv_halfWaveScaledV_pos_of_three_halves_le (by norm_num) hσ
  have hdinv : (deriv (halfWaveMoment 0 2) σ)⁻¹ < 0 :=
    inv_neg''.mpr (deriv_halfWaveMoment_neg 0 one_lt_two hσ_gt)
  have hdy : 0 < 1 / (2 * Real.sqrt μ) * L / 2 := by positivity
  refine ⟨deriv (halfWaveScaledV 2) σ * ((deriv (halfWaveMoment 0 2) σ)⁻¹ *
    (1 / (2 * Real.sqrt μ) * L / 2)), ?_, hcomp⟩
  exact mul_neg_of_pos_of_neg hdV (mul_neg_of_neg_of_pos hdinv hdy)

private lemma hasDerivAt_scaledV_comp_inv_of_neg {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hσ : halfWaveMomentInv 2 (Real.sqrt μ * L / 2) < 0) :
    ∃ d > 0,
      HasDerivAt (fun x : ℝ ↦ halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * L / 2)))
        d μ := by
  let y : ℝ := Real.sqrt μ * L / 2
  let σ : ℝ := halfWaveMomentInv 2 y
  have hy : 0 < y := by positivity
  have hσ_gt : -1 < σ := halfWaveMomentInv_mem_Ioi one_lt_two hy
  have hy_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt x * L / 2)
      (1 / (2 * Real.sqrt μ) * L / 2) μ :=
    (((Real.hasDerivAt_sqrt hμ.ne').mul_const L).div_const 2)
  have hinv_deriv : HasDerivAt (halfWaveMomentInv 2) ((deriv (halfWaveMoment 0 2) σ)⁻¹) y :=
    hasDerivAt_halfWaveMomentInv one_lt_two hy
  have hV_deriv : HasDerivAt (halfWaveScaledV 2) (deriv (halfWaveScaledV 2) σ) σ :=
    (hasDerivAt_halfWaveScaledV_of_neg one_lt_two ⟨hσ_gt, hσ⟩).differentiableAt.hasDerivAt
  have hcomp := hV_deriv.comp μ (hinv_deriv.comp μ hy_deriv)
  have hdV : deriv (halfWaveScaledV 2) σ < 0 :=
    deriv_halfWaveScaledV_neg_of_neg one_lt_two ⟨hσ_gt, hσ⟩
  have hdinv : (deriv (halfWaveMoment 0 2) σ)⁻¹ < 0 :=
    inv_neg''.mpr (deriv_halfWaveMoment_neg 0 one_lt_two hσ_gt)
  have hdy : 0 < 1 / (2 * Real.sqrt μ) * L / 2 := by positivity
  refine ⟨deriv (halfWaveScaledV 2) σ * ((deriv (halfWaveMoment 0 2) σ)⁻¹ *
    (1 / (2 * Real.sqrt μ) * L / 2)), ?_, hcomp⟩
  exact mul_pos_of_neg_of_neg hdV (mul_neg_of_neg_of_pos hdinv hdy)

private lemma hasDerivAt_nodalMismatchG_two_neg_of_lt_half {T_star μ : ℝ}
    (hT₀ : 0 < T_star) (hTh : T_star < 1 / 2) (hμ : μ ∈ nodalSpectralWindow 1 2 T_star) :
    ∃ d < 0, HasDerivAt (nodalMismatchG 2 1 2 T_star) d μ := by
  have hT₁ : T_star < 1 := by linarith
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  have hTim : T_star < ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num; exact hTh
  obtain ⟨hμ_pos, hlo, hhi⟩ :=
    (mem_nodalSpectralWindow_iff_of_lt_div (p := 2) one_lt_two le_rfl one_lt_two hT₀ hTim).mp hμ
  have hσ₁ : 0 < halfWaveMomentInv 2 (Real.sqrt μ * T_star / 2) := by
    simpa [lowerNodalTInv_apply] using mem_Ioi.mp hlo
  have hσ₂ : halfWaveMomentInv 2 (Real.sqrt μ * (1 - T_star) / 2) < 0 := by
    have hneg : 0 < -halfWaveMomentInv 2 (Real.sqrt μ * (1 - T_star) / 2) := by
      simpa [upperNodalTInv_apply] using hhi.1
    linarith
  obtain ⟨d₁, hd₁_neg, hd₁⟩ := hasDerivAt_scaledV_comp_inv_of_pos hT₀ hμ_pos hσ₁
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := hasDerivAt_scaledV_comp_inv_of_neg h1T hμ_pos hσ₂
  have hopen : IsOpen (nodalSpectralWindow 1 2 T_star) := by
    rw [nodalSpectralWindow_def]
    exact isOpen_Ioo
  have hev : nodalMismatchG 2 1 2 T_star =ᶠ[𝓝 μ]
      fun x : ℝ ↦ halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * T_star / 2)) -
        halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * (1 - T_star) / 2)) := by
    filter_upwards [hopen.mem_nhds hμ] with x hx
    rw [nodalMismatchG_eq_halfWaveScaledV one_lt_two le_rfl one_lt_two ⟨hT₀, hT₁⟩ hx]
    norm_num
  refine ⟨d₁ - d₂, sub_neg.mpr (hd₁_neg.trans hd₂_pos), (hd₁.sub hd₂).congr_of_eventuallyEq hev⟩

private lemma hasDerivAt_nodalMismatchG_two_pos_of_half_lt {T_star μ : ℝ}
    (hTh : 1 / 2 < T_star) (hT₁ : T_star < 1) (hμ : μ ∈ nodalSpectralWindow 1 2 T_star) :
    ∃ d > 0, HasDerivAt (nodalMismatchG 2 1 2 T_star) d μ := by
  have hT₀ : 0 < T_star := by linarith
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  have hTim : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < T_star := by norm_num; exact hTh
  obtain ⟨hμ_pos, hlo, hhi⟩ :=
    (mem_nodalSpectralWindow_iff_of_div_lt (p := 2) one_lt_two le_rfl one_lt_two hTim hT₁).mp hμ
  have hσ₁ : halfWaveMomentInv 2 (Real.sqrt μ * T_star / 2) < 0 := by
    have hneg : 0 < -halfWaveMomentInv 2 (Real.sqrt μ * T_star / 2) := by
      simpa [lowerNodalTInv_apply] using hlo.1
    linarith
  have hσ₂ : 0 < halfWaveMomentInv 2 (Real.sqrt μ * (1 - T_star) / 2) := by
    simpa [upperNodalTInv_apply] using mem_Ioi.mp hhi
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hasDerivAt_scaledV_comp_inv_of_neg hT₀ hμ_pos hσ₁
  obtain ⟨d₂, hd₂_neg, hd₂⟩ := hasDerivAt_scaledV_comp_inv_of_pos h1T hμ_pos hσ₂
  have hopen : IsOpen (nodalSpectralWindow 1 2 T_star) := by
    rw [nodalSpectralWindow_def]
    exact isOpen_Ioo
  have hev : nodalMismatchG 2 1 2 T_star =ᶠ[𝓝 μ]
      fun x : ℝ ↦ halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * T_star / 2)) -
        halfWaveScaledV 2 (halfWaveMomentInv 2 (Real.sqrt x * (1 - T_star) / 2)) := by
    filter_upwards [hopen.mem_nhds hμ] with x hx
    rw [nodalMismatchG_eq_halfWaveScaledV one_lt_two le_rfl one_lt_two ⟨hT₀, hT₁⟩ hx]
    norm_num
  refine ⟨d₁ - d₂, sub_pos.mpr (hd₂_neg.trans hd₁_pos), (hd₁.sub hd₂).congr_of_eventuallyEq hev⟩

/-- Strictly negative derivative of `ODE.nodalMismatchG 2 1 2 T_*` on the open spectral window
`ODE.nodalSpectralWindow 1 2 T_*` when `0 < T_* < 1 / 2`. -/
theorem deriv_nodalMismatchG_two_neg_of_lt_half {T_star μ : ℝ}
    (hT₀ : 0 < T_star) (hTh : T_star < 1 / 2) (hμ : μ ∈ nodalSpectralWindow 1 2 T_star) :
    deriv (nodalMismatchG 2 1 2 T_star) μ < 0 := by
  obtain ⟨d, hd_neg, hd⟩ := hasDerivAt_nodalMismatchG_two_neg_of_lt_half hT₀ hTh hμ
  rwa [hd.deriv]

/-- Strict antitonicity of `ODE.nodalMismatchG 2 1 2 T_*` on `ODE.nodalSpectralWindow 1 2 T_*`
when `0 < T_* < 1 / 2`. -/
theorem strictAntiOn_nodalMismatchG_two_of_lt_half {T_star : ℝ}
    (hT₀ : 0 < T_star) (hTh : T_star < 1 / 2) :
    StrictAntiOn (nodalMismatchG 2 1 2 T_star) (nodalSpectralWindow 1 2 T_star) := by
  have hconv : Convex ℝ (nodalSpectralWindow 1 2 T_star) := by
    rw [nodalSpectralWindow_def]
    exact convex_Ioo _ _
  have hcont : ContinuousOn (nodalMismatchG 2 1 2 T_star) (nodalSpectralWindow 1 2 T_star) :=
    fun μ hμ ↦
      (hasDerivAt_nodalMismatchG_two_neg_of_lt_half
        hT₀ hTh hμ).choose_spec.2.continuousAt.continuousWithinAt
  have hint : interior (nodalSpectralWindow 1 2 T_star) = nodalSpectralWindow 1 2 T_star := by
    rw [nodalSpectralWindow_def, interior_Ioo]
  refine strictAntiOn_of_deriv_neg hconv hcont fun μ hμ ↦ ?_
  rw [hint] at hμ
  exact deriv_nodalMismatchG_two_neg_of_lt_half hT₀ hTh hμ

/-- Strictly positive derivative of `ODE.nodalMismatchG 2 1 2 T_*` on the open spectral window
`ODE.nodalSpectralWindow 1 2 T_*` when `1 / 2 < T_* < 1`. -/
theorem deriv_nodalMismatchG_two_pos_of_half_lt {T_star μ : ℝ}
    (hTh : 1 / 2 < T_star) (hT₁ : T_star < 1) (hμ : μ ∈ nodalSpectralWindow 1 2 T_star) :
    0 < deriv (nodalMismatchG 2 1 2 T_star) μ := by
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_nodalMismatchG_two_pos_of_half_lt hTh hT₁ hμ
  rwa [hd.deriv]

/-- Strict monotonicity of `ODE.nodalMismatchG 2 1 2 T_*` on `ODE.nodalSpectralWindow 1 2 T_*`
when `1 / 2 < T_* < 1`. -/
theorem strictMonoOn_nodalMismatchG_two_of_half_lt {T_star : ℝ}
    (hTh : 1 / 2 < T_star) (hT₁ : T_star < 1) :
    StrictMonoOn (nodalMismatchG 2 1 2 T_star) (nodalSpectralWindow 1 2 T_star) := by
  have hconv : Convex ℝ (nodalSpectralWindow 1 2 T_star) := by
    rw [nodalSpectralWindow_def]
    exact convex_Ioo _ _
  have hcont : ContinuousOn (nodalMismatchG 2 1 2 T_star) (nodalSpectralWindow 1 2 T_star) :=
    fun μ hμ ↦
      (hasDerivAt_nodalMismatchG_two_pos_of_half_lt
        hTh hT₁ hμ).choose_spec.2.continuousAt.continuousWithinAt
  have hint : interior (nodalSpectralWindow 1 2 T_star) = nodalSpectralWindow 1 2 T_star := by
    rw [nodalSpectralWindow_def, interior_Ioo]
  refine strictMonoOn_of_deriv_pos hconv hcont fun μ hμ ↦ ?_
  rw [hint] at hμ
  exact deriv_nodalMismatchG_two_pos_of_half_lt hTh hT₁ hμ

/-- Injectivity of `ODE.nodalMismatchG 2 1 2 T_*` on `ODE.nodalSpectralWindow 1 2 T_*` for all
`T_* ∈ (0, 1)` with `T_* ≠ 1 / 2`, yielding uniqueness of the shifted eigenvalue `μ`. -/
theorem injOn_nodalMismatchG_two {T_star : ℝ} (hT : T_star ∈ Ioo (0 : ℝ) 1) (hne : T_star ≠ 1 / 2) :
    InjOn (nodalMismatchG 2 1 2 T_star) (nodalSpectralWindow 1 2 T_star) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_nodalMismatchG_two_of_lt_half hT.1 hlt).injOn
  · exact (strictMonoOn_nodalMismatchG_two_of_half_lt hgt hT.2).injOn

end MonotonicityAndUniqueness

/-! ### 4. Concrete `[Nontrivial]` Evaluation Witnesses -/

section Witnesses

/-- Concrete spectral-window witness at `T_* = 1 / 4`:
`4 * π² ∈ ODE.nodalSpectralWindow 1 2 (1 / 4)`. -/
theorem mem_nodalSpectralWindow_one_two_quarter :
    4 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (1 / 4) := by
  rw [nodalSpectralWindow_eq_Ioo_of_lt_div le_rfl one_lt_two (by norm_num) (by norm_num), mem_Ioo]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  norm_num
  constructor <;> nlinarith

/-- Concrete derivative-sign witness at `T_* = 1 / 4`:
`deriv (ODE.nodalMismatchG 2 1 2 (1 / 4)) (4 * π²) < 0`. -/
theorem deriv_nodalMismatchG_two_quarter_neg :
    deriv (nodalMismatchG 2 1 2 (1 / 4)) (4 * Real.pi ^ 2) < 0 :=
  deriv_nodalMismatchG_two_neg_of_lt_half (by norm_num) (by norm_num)
    mem_nodalSpectralWindow_one_two_quarter

/-- Concrete spectral-window witness at `T_* = 3 / 4`:
`4 * π² ∈ ODE.nodalSpectralWindow 1 2 (3 / 4)`. -/
theorem mem_nodalSpectralWindow_one_two_three_quarters :
    4 * Real.pi ^ 2 ∈ nodalSpectralWindow 1 2 (3 / 4) := by
  rw [nodalSpectralWindow_eq_Ioo_of_div_lt le_rfl one_lt_two (by norm_num) (by norm_num), mem_Ioo]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  norm_num
  constructor <;> nlinarith

/-- Concrete positive derivative-sign witness at `T_* = 3 / 4`:
`0 < deriv (ODE.nodalMismatchG 2 1 2 (3 / 4)) (4 * π²)`. -/
theorem deriv_nodalMismatchG_two_three_quarters_pos :
    0 < deriv (nodalMismatchG 2 1 2 (3 / 4)) (4 * Real.pi ^ 2) :=
  deriv_nodalMismatchG_two_pos_of_half_lt (by norm_num) (by norm_num)
    mem_nodalSpectralWindow_one_two_three_quarters

/-- Negative spectral-window witness at `T_* = 1 / 4`:
`π² ∉ ODE.nodalSpectralWindow 1 2 (1 / 4)`. -/
theorem not_mem_nodalSpectralWindow_one_two_quarter_pi_sq :
    Real.pi ^ 2 ∉ nodalSpectralWindow 1 2 (1 / 4) := by
  rw [nodalSpectralWindow_eq_Ioo_of_lt_div le_rfl one_lt_two (by norm_num) (by norm_num), mem_Ioo]
  intro ⟨hlo, _⟩
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  norm_num at hlo
  nlinarith

/-- Non-tautology sign-reversal witness at `T_* = 3 / 4`: `deriv (ODE.nodalMismatchG 2 1 2 (3 / 4))`
is not negative at `4 * π²`. -/
theorem not_deriv_nodalMismatchG_two_three_quarters_neg :
    ¬ deriv (nodalMismatchG 2 1 2 (3 / 4)) (4 * Real.pi ^ 2) < 0 :=
  not_lt_of_gt deriv_nodalMismatchG_two_three_quarters_pos

end Witnesses

end Papers.«arxiv_2505_19129»
