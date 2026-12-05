module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OuterRegion
public import Papers.arxiv_2508_04520.OuterKeyhole

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Outer-Region Symmetry, Tail Bounds, and Steepest-Descent Variable Change

Formalizes conjugate symmetry and reality of `outerI1 + outerI3` and `outerI2`, repaired Remark 1
(`δ ^ 2`), the tail contour bounds `\label{Eq:I1}`, the steepest-descent change of variables
`\label{Eq:J1I2}` for `outerI2`, and continuity of `outerRemainderKernel` on
`[-outerDelta γ, outerDelta γ]` under standard Lean axioms.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`):
  Section 2 (`\label{Eq:J1I2}`, `\label{Remf}`, `\label{Eq:I1}`, lines 440–487, 768–790).

## Formalization notes
* Remark 1 (`\label{Remf}`, line 484) and the resulting exponent in `\label{Eq:I1}` (line 786)
  write `δ` in place of `δ ^ 2`; formalized with the sharp `δ ^ 2`.
* In `\label{Eq:I1}` (lines 778, 786), the factor `(e^γ + 1)^{-β}` is omitted in the bound on the
  scaled `I_1` integral; `norm_outerIScale_mul_outerI1_le` retains `(Real.exp γ + 1) ^ (-β)` and
  `norm_outerIScale_mul_outerI1_le_exp` bounds it by `2 * Real.exp γ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 2c: Symmetry and Reality of `I_1 + I_3` and `I_2` -/

private theorem deriv_outerCircleZ_neg (γ θ : ℝ) :
    deriv (outerCircleZ γ) (-θ) = -starRingEnd ℂ (deriv (outerCircleZ γ) θ) := by
  rw [deriv_outerCircleZ, deriv_outerCircleZ, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg,
    show Complex.I * -(θ : ℂ) = -(Complex.I * (θ : ℂ)) by ring,
    show (-Complex.I) * (θ : ℂ) = -(Complex.I * (θ : ℂ)) by ring]
  ring

private theorem outerCircleZ_neg (γ θ : ℝ) :
    outerCircleZ γ (-θ) = starRingEnd ℂ (outerCircleZ γ θ) := by
  rw [outerCircleZ_def, outerCircleZ_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, mul_neg, neg_mul]

private theorem outerCircleIntegrand_arc_neg (n : ℕ) (α β : ℝ) {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    deriv (outerCircleZ γ) (-θ) * outerCircleIntegrand n α β γ (outerCircleZ γ (-θ)) =
      -starRingEnd ℂ (deriv (outerCircleZ γ) θ *
        outerCircleIntegrand n α β γ (outerCircleZ γ θ)) := by
  rw [deriv_outerCircleZ_neg, outerCircleZ_neg,
    outerCircleIntegrand_conj n α β γ (outerCircleZ_mem_outerSlitDomain hγ hθ), map_mul]
  ring

/-- Conjugate symmetry `outerI3 n α β γ = conj (outerI1 n α β γ)` for `0 < γ`. -/
theorem outerI3_eq_conj_outerI1 (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    outerI3 n α β γ = starRingEnd ℂ (outerI1 n α β γ) := by
  have hη := outerEta_mem_Ioo hγ
  have h_arc : (∫ θ in (-Real.pi)..(-outerEta γ),
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) =
      -starRingEnd ℂ (∫ θ in (outerEta γ)..Real.pi,
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) := by
    have hcomp := (intervalIntegral.integral_comp_neg
      (fun θ ↦ deriv (outerCircleZ γ) θ *
        outerCircleIntegrand n α β γ (outerCircleZ γ θ))
      (a := outerEta γ) (b := Real.pi)).symm
    have hcongr : (∫ θ in (outerEta γ)..Real.pi,
          deriv (outerCircleZ γ) (-θ) * outerCircleIntegrand n α β γ (outerCircleZ γ (-θ))) =
        ∫ θ in (outerEta γ)..Real.pi,
          -starRingEnd ℂ (deriv (outerCircleZ γ) θ *
            outerCircleIntegrand n α β γ (outerCircleZ γ θ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le hη.2.le] at hθ_mem
      exact outerCircleIntegrand_arc_neg n α β hγ
        ⟨by linarith [hη.1, hθ_mem.1, Real.pi_pos], lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
    rw [hcomp, hcongr, intervalIntegral.integral_neg, intervalIntegral_conj]
  have h_slit : (∫ t in (Real.exp (-γ))..(1 : ℝ),
        outerLowerLimit (outerCircleIntegrand n α β γ) t) =
      starRingEnd ℂ (∫ t in (Real.exp (-γ))..(1 : ℝ),
        outerUpperLimit (outerCircleIntegrand n α β γ) t) := by
    have he1 : Real.exp (-γ) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    have hc := Real.one_lt_cosh.mpr hγ.ne'
    have hcongr : (∫ t in (Real.exp (-γ))..(1 : ℝ),
          outerLowerLimit (outerCircleIntegrand n α β γ) t) =
        ∫ t in (Real.exp (-γ))..(1 : ℝ),
          starRingEnd ℂ (outerUpperLimit (outerCircleIntegrand n α β γ) t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
      rw [Set.uIoc_of_le he1] at hmem
      have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le hmem.1.le
      exact outerLowerLimit_outerCircleIntegrand_eq_conj n α β (by linarith [hmem.2])
        (by linarith) ht1
    rw [hcongr, intervalIntegral_conj]
  have hc_conj : starRingEnd ℂ (((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹) =
      -(((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹) := by
    simp only [map_inv₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [outerI1_def, outerI3_def, map_mul, hc_conj, map_sub, h_arc, h_slit, map_neg,
    Complex.conj_conj, Complex.conj_conj]
  ring

/-- Reality `(outerI1 n α β γ + outerI3 n α β γ).im = 0` for `0 < γ`. -/
theorem outerI1_add_outerI3_im (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (outerI1 n α β γ + outerI3 n α β γ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, map_add, outerI3_eq_conj_outerI1 n α β hγ, Complex.conj_conj,
    add_comm]

/-- Reality `(outerI2 n α β γ).im = 0` for `0 < γ`. -/
theorem outerI2_im_eq_zero (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (outerI2 n α β γ).im = 0 := by
  have hη := outerEta_mem_Ioo hγ
  have h_arc : (∫ θ in (-outerEta γ)..(outerEta γ),
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) =
      -starRingEnd ℂ (∫ θ in (-outerEta γ)..(outerEta γ),
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) := by
    have hcomp := (intervalIntegral.integral_comp_neg
      (fun θ ↦ deriv (outerCircleZ γ) θ *
        outerCircleIntegrand n α β γ (outerCircleZ γ θ))
      (a := -outerEta γ) (b := outerEta γ)).symm
    rw [neg_neg] at hcomp
    have hcongr : (∫ θ in (-outerEta γ)..(outerEta γ),
          deriv (outerCircleZ γ) (-θ) * outerCircleIntegrand n α β γ (outerCircleZ γ (-θ))) =
        ∫ θ in (-outerEta γ)..(outerEta γ),
          -starRingEnd ℂ (deriv (outerCircleZ γ) θ *
            outerCircleIntegrand n α β γ (outerCircleZ γ θ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ_mem
      rw [Set.uIoc_of_le (by linarith [hη.1])] at hθ_mem
      exact outerCircleIntegrand_arc_neg n α β hγ
        ⟨by linarith [hη.2, hθ_mem.1], by linarith [hη.2, hθ_mem.2]⟩
    nth_rw 1 [hcomp]
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral_conj]
  have hc_conj : starRingEnd ℂ (((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹) =
      -(((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹) := by
    simp only [map_inv₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine Complex.conj_eq_iff_im.mp ?_
  rw [outerI2_def, map_mul, hc_conj]
  nth_rw 2 [h_arc]
  ring

/-! ### Section 2d: Repaired Remark 1 and Tail Contour Bounds (`\label{Eq:I1}`) -/

/-- Repaired Remark 1 (`\label{Remf}`): for `0 < γ`, `θ ∈ (-π, π)`, and `outerEta γ ≤ |θ|`,
`outerDelta γ ^ 2 ≤ (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re`. -/
theorem re_outerPhase_outerCircleZ_sub_exp_ge_outerDelta_sq {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hη : outerEta γ ≤ |θ|) :
    outerDelta γ ^ 2 ≤
      (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re := by
  have hd2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ ⟨by linarith [outerDelta_pos hγ], le_rfl⟩
  have hη_ioo := outerEta_mem_Ioo hγ
  have hph_η := outerPhase_outerCircleZ_sub_exp hγ ⟨by linarith [hη_ioo.1, Real.pi_pos], hη_ioo.2⟩
  have hph_z := outerPhase_outerSteepestZ_sub_exp hγ hd2
  have hc_eq : outerCircleZ γ (outerEta γ) = outerSteepestZ γ (outerDelta γ) := by
    rw [outerEta_def]; exact outerCircleZ_outerSteepestTheta hγ hd2
  rw [hc_eq] at hph_η
  have hd_eq : outerDelta γ ^ 2 =
      γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos (outerEta γ)) := by
    have h := congrArg Complex.re (hph_z.symm.trans hph_η)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  have hcos_le : Real.cos θ ≤ Real.cos (outerEta γ) := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hη_ioo.1.le, hη_ioo.2.le⟩
      ⟨abs_nonneg θ, (abs_lt.mpr ⟨hθ.1, hθ.2⟩).le⟩ hη
  have hpos_arg : 0 < Real.cosh γ + Real.sinh γ * Real.cos θ := by
    have hsub : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [Real.sinh_pos_iff.mpr hγ, Real.neg_one_le_cos θ, Real.exp_pos (-γ)]
  have harg_le : Real.cosh γ + Real.sinh γ * Real.cos θ ≤
      Real.cosh γ + Real.sinh γ * Real.cos (outerEta γ) := by
    nlinarith [Real.sinh_pos_iff.mpr hγ]
  rw [outerPhase_outerCircleZ_sub_exp hγ hθ, Complex.ofReal_re, hd_eq]
  linarith [Real.log_le_log hpos_arg harg_le]

/-- Elementary inequality `(1 - t^2) / (2 * exp γ * (cosh γ - t)) ≤ exp (-2 * γ)` (`t < cosh γ`),
yielding `\label{Eq:f-fz+}`. -/
theorem sub_sq_div_le_exp_neg_two_mul {γ t : ℝ} (ht : t < Real.cosh γ) :
    (1 - t ^ 2) / (2 * Real.exp γ * (Real.cosh γ - t)) ≤ Real.exp (-2 * γ) := by
  have hden : 0 < 2 * Real.exp γ * (Real.cosh γ - t) := mul_pos (by positivity) (sub_pos.mpr ht)
  have h1 : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-γ) * Real.exp (-γ) = Real.exp (-2 * γ) := by rw [← Real.exp_add]; ring_nf
  have hcosh : 2 * Real.exp (-γ) * Real.cosh γ = 1 + Real.exp (-2 * γ) := by
    rw [Real.cosh_eq]; linear_combination h1 + h2
  have hdiff : 1 - t ^ 2 ≤ 2 * Real.exp (-γ) * (Real.cosh γ - t) := by
    nlinarith [sq_nonneg (t - Real.exp (-γ)), hcosh]
  refine (div_le_div_of_nonneg_right hdiff hden.le).trans_eq ?_
  calc 2 * Real.exp (-γ) * (Real.cosh γ - t) / (2 * Real.exp γ * (Real.cosh γ - t))
      = Real.exp (-γ) / Real.exp γ := by
        field_simp [(Real.exp_pos γ).ne', (sub_pos.mpr ht).ne']
    _ = Real.exp (-2 * γ) := by rw [← Real.exp_sub]; ring_nf

/-- Normalization factor scaling `I_1`, `I_2`, `I_3` into `Eq:Ju1` and `Eq:I2juer1`. -/
noncomputable def outerIScale (n : ℕ) (α β γ : ℝ) : ℝ :=
  (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) /
    (Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
      Real.exp (-(n : ℝ) * (outerPhase γ (Real.exp γ)).re))

theorem outerIScale_def (n : ℕ) (α β γ : ℝ) :
    outerIScale n α β γ =
      (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) /
        (Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
          Real.exp (-(n : ℝ) * (outerPhase γ (Real.exp γ)).re)) := by rfl

/-- Nonnegativity `0 ≤ outerIScale n α β γ` for `0 < γ`. -/
theorem outerIScale_nonneg (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ outerIScale n α β γ := by
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  rw [outerIScale_def]; positivity

/-- Simplified closed form of `outerIScale n α β γ` using
`outerPhase γ (Real.exp γ) = -γ - log 2`. -/
theorem outerIScale_eq (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    outerIScale n α β γ =
      Real.sqrt ((n : ℝ) * Real.pi * (Real.exp (2 * γ) - 1)) /
        (Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β *
          Real.exp ((n : ℝ) * γ)) := by
  rw [outerIScale_def, outerPhase_exp hγ]
  have hre : ((-(γ : ℂ) - Real.log 2)).re = -γ - Real.log 2 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  have hexp : Real.exp (-(n : ℝ) * (-γ - Real.log 2)) =
      Real.exp ((n : ℝ) * γ) * (2 : ℝ) ^ n := by
    rw [show -(n : ℝ) * (-γ - Real.log 2) = (n : ℝ) * γ + (n : ℝ) * Real.log 2 by ring,
      Real.exp_add, Real.exp_nat_mul (Real.log 2) n, Real.exp_log two_pos]
  rw [hre, hexp]
  field_simp [pow_ne_zero n two_ne_zero]

/-- Repaired tail bound (`\label{Eq:I1}`) retaining `(Real.exp γ + 1) ^ (-β)`:
for `1 ≤ n`, `-1 < β ≤ α ≤ 0`, `0 < γ`,
`outerIScale n α β γ * ‖outerI1 n α β γ‖ ≤
  √(π n) e^{-n δ^2 + γ} (e^γ + 1)^{-β} / 2 +
    √n e^{-2n γ + γ} (e^γ + 1)^{-β} / (2 (α + 1) (cosh γ - 1))`. -/
theorem norm_outerIScale_mul_outerI1_le {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    outerIScale n α β γ * ‖outerI1 n α β γ‖ ≤
      Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
        (Real.exp γ + 1) ^ (-β) / 2 +
      Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) *
        (Real.exp γ + 1) ^ (-β) / (2 * (α + 1) * (Real.cosh γ - 1)) := by
  have hα : -1 < α := hβ.trans_le hβα
  have hα1 : 0 < α + 1 := by linarith
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hc1 : 0 < Real.cosh γ - 1 := sub_pos.mpr hc
  have hs := Real.sinh_pos_iff.mpr hγ
  have hη := outerEta_mem_Ioo hγ
  have he1 : 0 < Real.exp γ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hγ)
  have he2 : 0 < Real.exp γ + 1 := by positivity
  have h2g : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have htri : ‖outerI1 n α β γ‖ ≤ ((2 : ℝ) ^ (n + 1) * Real.pi)⁻¹ *
      (‖∫ θ in (-Real.pi)..(-outerEta γ),
          deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ +
        ‖∫ t in (Real.exp (-γ))..(1 : ℝ),
          outerLowerLimit (outerCircleIntegrand n α β γ) t‖) := by
    rw [outerI1_def, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  let e_n : ℝ := Real.exp ((n : ℝ) * (outerPhase γ (Real.exp γ)).re)
  have he_n_eq : e_n = (2 : ℝ) ^ (-n : ℤ) * Real.exp (-(n : ℝ) * γ) := by
    dsimp only [e_n]; rw [outerPhase_exp hγ]
    rw [show ((-(γ : ℂ) - Real.log 2)).re = -γ - Real.log 2 by
        rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re],
      show (n : ℝ) * (-γ - Real.log 2) = -((n : ℝ) * γ) - (n : ℝ) * Real.log 2 by ring,
      Real.exp_sub, Real.exp_nat_mul (Real.log 2) n, Real.exp_log two_pos,
      zpow_neg, zpow_natCast]
    have h1 : Real.exp (-((n : ℝ) * γ)) = Real.exp (-(n : ℝ) * γ) := by
      congr 1; ring
    have h2 : Real.exp ((n : ℝ) * γ) = (Real.exp (-((n : ℝ) * γ)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [← h1, div_eq_mul_inv, Real.exp_neg]; ring
  have he_n_pos : 0 < e_n := Real.exp_pos _
  let B₁ : ℝ := Real.exp (-(n : ℝ) * outerDelta γ ^ 2) * ((Real.exp γ - 1) / Real.exp γ) ^ α
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have harc_bnd : e_n * ‖∫ θ in (-Real.pi)..(-outerEta γ),
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ ≤
      Real.pi * B₁ := by
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi)
      (b := -outerEta γ) (f := fun θ ↦ deriv (outerCircleZ γ) θ *
        outerCircleIntegrand n α β γ (outerCircleZ γ θ)) (C := B₁ / e_n) fun θ hθ ↦ by
      rw [Set.uIoc_of_le (by linarith [hη.1, hη.2])] at hθ
      have hθ_ioo : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hθ.1, by linarith [hθ.2, hη.1, hη.2]⟩
      have hθ_abs : outerEta γ ≤ |θ| := by
        rw [abs_of_neg (by linarith [hθ.2, hη.1])]; linarith [hθ.2]
      have hre_le := re_outerPhase_outerCircleZ_sub_exp_ge_outerDelta_sq hγ hθ_ioo hθ_abs
      have hint : ‖outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ =
          Real.exp (-(n : ℝ) * (outerPhase γ (outerCircleZ γ θ)).re) *
            ‖outerAmplitude α β γ (outerCircleZ γ θ)‖ := by
        rw [outerCircleIntegrand_eq_exp_mul_outerAmplitude n α β γ
          (outerCircleZ_mem_outerSlitDomain hγ hθ_ioo), norm_mul, Complex.norm_exp,
          show (-(n : ℂ) * outerPhase γ (outerCircleZ γ θ)).re =
            -(n : ℝ) * (outerPhase γ (outerCircleZ γ θ)).re by
            rw [show -(n : ℂ) = ((-n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] ]
      have hexp_le : e_n * Real.exp (-(n : ℝ) * (outerPhase γ (outerCircleZ γ θ)).re) ≤
          Real.exp (-(n : ℝ) * outerDelta γ ^ 2) := by
        dsimp only [e_n]
        rw [← Real.exp_add, show (n : ℝ) * (outerPhase γ (Real.exp γ)).re +
          -(n : ℝ) * (outerPhase γ (outerCircleZ γ θ)).re =
          -(n : ℝ) * (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re by
            rw [Complex.sub_re]; ring]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [le_div_iff₀ he_n_pos, mul_comm _ e_n]
      calc e_n * ‖deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖
          = (e_n * Real.exp (-(n : ℝ) * (outerPhase γ (outerCircleZ γ θ)).re)) *
              (Real.sinh γ * ‖outerAmplitude α β γ (outerCircleZ γ θ)‖) := by
            rw [norm_mul, norm_deriv_outerCircleZ hγ θ, hint]; ring
        _ ≤ Real.exp (-(n : ℝ) * outerDelta γ ^ 2) *
              (Real.sinh γ * (((Real.exp γ - 1) / Real.exp γ) ^ α / Real.sinh γ)) :=
            mul_le_mul hexp_le
              (mul_le_mul_of_nonneg_left (norm_outerAmplitude_outerCircleZ_le hγ hα0 hβα) hs.le)
              (by positivity) (by positivity)
        _ = B₁ := by dsimp only [B₁]; field_simp [hs.ne']
    rw [show |-outerEta γ - -Real.pi| = Real.pi - outerEta γ by
      rw [abs_of_pos (by linarith [hη.1, hη.2])]; ring] at hnorm_le
    calc e_n * ‖∫ θ in (-Real.pi)..(-outerEta γ),
            deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖
        ≤ e_n * (B₁ / e_n * (Real.pi - outerEta γ)) :=
          mul_le_mul_of_nonneg_left hnorm_le he_n_pos.le
      _ = (Real.pi - outerEta γ) * B₁ := by field_simp [he_n_pos.ne']
      _ ≤ Real.pi * B₁ := mul_le_mul_of_nonneg_right (by linarith [hη.1]) hB₁_nn
  have hslit_bnd : e_n * ‖∫ t in (Real.exp (-γ))..(1 : ℝ),
        outerLowerLimit (outerCircleIntegrand n α β γ) t‖ ≤
      Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
        ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1)) := by
    have he_le : Real.exp (-γ) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    have h0' : IntervalIntegrable (fun t : ℝ ↦ |1 - t| ^ α) volume (Real.exp (-γ)) 1 := by
      simpa [sub_sub_cancel] using ((intervalIntegrable_abs_rpow' hα (1 - 1)
        (1 - Real.exp (-γ))).comp_sub_left 1).symm
    have hmaj_int : IntervalIntegrable (fun t : ℝ ↦
        Real.exp (-2 * (n : ℝ) * γ) / (e_n * (Real.cosh γ - 1)) * (1 - t) ^ α)
        volume (Real.exp (-γ)) 1 := by
      refine (h0'.const_mul (Real.exp (-2 * (n : ℝ) * γ) / (e_n * (Real.cosh γ - 1)))).congr
        fun t ht ↦ ?_
      rw [Set.uIoc_of_le he_le] at ht
      rw [abs_of_nonneg (by linarith [ht.2])]
    have he_eq' : (e_n)⁻¹ = (2 * Real.exp γ) ^ n := by
      rw [he_n_eq, mul_inv, zpow_neg, zpow_natCast, inv_inv,
        show -(n : ℝ) * γ = -((n : ℝ) * γ) by ring, Real.exp_neg, inv_inv,
        Real.exp_nat_mul γ n, mul_pow]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le he_le (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
      have ht_ico : t ∈ Set.Ico (Real.exp (-γ)) 1 := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht_ico.2
      have ht1p : 0 < 1 + t := by linarith [(Real.exp_pos (-γ)).trans_le ht_ico.1]
      have hct : 0 < Real.cosh γ - t := by linarith [ht_ico.2, hc]
      rw [norm_outerLowerLimit_outerCircleIntegrand_of_mem_Ico n α β hγ ht_ico]
      have hsplit : (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β) /
          (Real.cosh γ - t) ^ (n + 1) = ((1 - t ^ 2) / (Real.cosh γ - t)) ^ n *
            ((1 - t) ^ α * (1 + t) ^ β / (Real.cosh γ - t)) := by
        rw [Real.rpow_add h1t, Real.rpow_add ht1p, Real.rpow_natCast, Real.rpow_natCast,
          show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, div_pow, mul_pow, pow_succ (Real.cosh γ - t)]
        field_simp [hct.ne']
      have hsub_le : ((1 - t ^ 2) / (2 * Real.exp γ * (Real.cosh γ - t))) ^ n ≤
          Real.exp (-2 * (n : ℝ) * γ) := by
        have hb := sub_sq_div_le_exp_neg_two_mul (γ := γ) (t := t) (by linarith [ht_ico.2, hc])
        have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht_ico.1, ht_ico.2, Real.exp_pos (-γ)]
        exact (pow_le_pow_left₀ (div_nonneg h1t2 (by positivity)) hb n).trans_eq
          (by rw [← Real.exp_nat_mul (-2 * γ) n]; ring_nf)
      have hβ_le : (1 + t) ^ β ≤ 1 := by
        have h1t_ge : 1 ≤ 1 + t := by linarith [ht_ico.1, Real.exp_pos (-γ)]
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1t_ge hβ0
      have hden_le : (1 - t) ^ α * (1 + t) ^ β / (Real.cosh γ - t) ≤
          (1 - t) ^ α / (Real.cosh γ - 1) :=
        div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) hβ_le) hc1
          (by linarith [ht_ico.2, hc])
      have h_pow_eq : ((1 - t ^ 2) / (Real.cosh γ - t)) ^ n =
          (2 * Real.exp γ) ^ n * ((1 - t ^ 2) / (2 * Real.exp γ * (Real.cosh γ - t))) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [(Real.exp_pos γ).ne', hct.ne']
      rw [hsplit]
      calc ((1 - t ^ 2) / (Real.cosh γ - t)) ^ n *
            ((1 - t) ^ α * (1 + t) ^ β / (Real.cosh γ - t))
          = (2 * Real.exp γ) ^ n * ((1 - t ^ 2) / (2 * Real.exp γ * (Real.cosh γ - t))) ^ n *
              ((1 - t) ^ α * (1 + t) ^ β / (Real.cosh γ - t)) := by rw [h_pow_eq]
        _ ≤ (2 * Real.exp γ) ^ n * Real.exp (-2 * (n : ℝ) * γ) *
              ((1 - t) ^ α / (Real.cosh γ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsub_le (by positivity)) hden_le
              (by positivity) (by positivity)
        _ = Real.exp (-2 * (n : ℝ) * γ) / (e_n * (Real.cosh γ - 1)) * (1 - t) ^ α := by
            rw [← he_eq']; field_simp [he_n_pos.ne', hc1.ne']) hmaj_int
    have hint_rpow : (∫ t in (Real.exp (-γ))..(1 : ℝ), (1 - t) ^ α) =
        (1 - Real.exp (-γ)) ^ (α + 1) / (α + 1) := by
      have hcov := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ α) 1
        (a := Real.exp (-γ)) (b := 1)
      rwa [sub_self, integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero] at hcov
    rw [intervalIntegral.integral_const_mul, hint_rpow] at hnorm_le
    calc e_n * ‖∫ t in (Real.exp (-γ))..(1 : ℝ),
            outerLowerLimit (outerCircleIntegrand n α β γ) t‖
        ≤ e_n * (Real.exp (-2 * (n : ℝ) * γ) / (e_n * (Real.cosh γ - 1)) *
            ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1))) :=
          mul_le_mul_of_nonneg_left hnorm_le he_n_pos.le
      _ = Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
            ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1)) := by
          field_simp [he_n_pos.ne', hc1.ne']
  have hsqrt_le : Real.sqrt (Real.exp (2 * γ) - 1) ≤ Real.exp γ := by
    have hexp2 : Real.exp (2 * γ) = Real.exp γ ^ 2 := by rw [two_mul, Real.exp_add, sq]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (Real.exp_pos γ).le)
  have hsqrt_div : Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ ≤ 1 :=
    (div_le_one (Real.exp_pos γ)).mpr hsqrt_le
  let P0 := Real.sqrt ((n : ℝ) * (Real.exp (2 * γ) - 1)) /
    (2 * Real.sqrt Real.pi * Real.exp γ * (Real.exp γ - 1) ^ α * (Real.exp γ + 1) ^ β)
  have hP0_nn : 0 ≤ P0 := by positivity
  have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hpref_eq : outerIScale n α β γ * ((2 : ℝ) ^ (n + 1) * Real.pi)⁻¹ = P0 * e_n := by
    rw [outerIScale_eq n α β hγ, he_n_eq, Real.sqrt_mul (mul_nonneg hn_pos.le Real.pi_pos.le),
      Real.sqrt_mul hn_pos.le, pow_succ, zpow_neg, zpow_natCast,
      show -(n : ℝ) * γ = -((n : ℝ) * γ) by ring, Real.exp_neg]
    dsimp only [P0]; rw [Real.sqrt_mul hn_pos.le]
    field_simp [pow_ne_zero n two_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.exp_pos γ).ne', (Real.rpow_pos_of_pos he1 α).ne',
      (Real.rpow_pos_of_pos he2 β).ne', (Real.exp_pos _).ne']
    nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
  have hterm1 : P0 * (Real.pi * B₁) ≤
      Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
        (Real.exp γ + 1) ^ (-β) / 2 := by
    have hpow_a : (Real.exp γ) ^ (-α) ≤ Real.exp γ := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Real.one_lt_exp_iff.mpr hγ).le
        (by linarith : -α ≤ 1)
    have h1eq : P0 * (Real.pi * B₁) =
        Real.sqrt (Real.pi * (n : ℝ)) * (Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) *
          Real.exp (-(n : ℝ) * outerDelta γ ^ 2) * (Real.exp γ) ^ (-α) *
          (Real.exp γ + 1) ^ (-β) / 2 := by
      dsimp only [P0, B₁]
      rw [Real.div_rpow he1.le (Real.exp_pos γ).le, Real.rpow_neg (Real.exp_pos γ).le,
        Real.rpow_neg he2.le, Real.sqrt_mul hn_pos.le, Real.sqrt_mul Real.pi_pos.le]
      nth_rw 2 [hpi_sq]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos γ).ne',
        (Real.rpow_pos_of_pos he1 α).ne', (Real.rpow_pos_of_pos he2 β).ne',
        (Real.rpow_pos_of_pos (Real.exp_pos γ) α).ne']
    rw [h1eq]
    calc Real.sqrt (Real.pi * (n : ℝ)) * (Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) *
          Real.exp (-(n : ℝ) * outerDelta γ ^ 2) * (Real.exp γ) ^ (-α) *
          (Real.exp γ + 1) ^ (-β) / 2
        ≤ Real.sqrt (Real.pi * (n : ℝ)) * 1 * Real.exp (-(n : ℝ) * outerDelta γ ^ 2) *
            Real.exp γ * (Real.exp γ + 1) ^ (-β) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_div (by positivity))
              (by positivity)) hpow_a (by positivity) (by positivity)) (by positivity)) two_pos.le
      _ = Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
            (Real.exp γ + 1) ^ (-β) / 2 := by rw [mul_one, Real.exp_add]; ring
  have hterm2 : P0 * (Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
        ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1))) ≤
      Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) *
        (Real.exp γ + 1) ^ (-β) / (2 * (α + 1) * (Real.cosh γ - 1)) := by
    have h1e : 1 - Real.exp (-γ) = (Real.exp γ - 1) / Real.exp γ := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos γ).ne']
    have hpow_simp : ((Real.exp γ - 1) / Real.exp γ) ^ (α + 1) / (Real.exp γ - 1) ^ α =
        (Real.exp γ - 1) / (Real.exp γ) ^ (α + 1) := by
      rw [Real.div_rpow he1.le (Real.exp_pos γ).le, Real.rpow_add he1, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos he1 α).ne',
        (Real.rpow_pos_of_pos (Real.exp_pos γ) (α + 1)).ne']
    have hpow_le : (Real.exp γ - 1) / (Real.exp γ) ^ (α + 1) ≤ Real.exp γ :=
      (div_le_self (by linarith)
        (Real.one_le_rpow (Real.one_lt_exp_iff.mpr hγ).le hα1.le)).trans (by linarith)
    have hpi_le : 1 / Real.sqrt Real.pi ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
        (Real.sqrt_nonneg _)
    have h2eq : P0 * (Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
          ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1))) =
        Real.sqrt (n : ℝ) * (1 / Real.sqrt Real.pi) *
          (Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) *
          Real.exp (-2 * (n : ℝ) * γ) *
          ((Real.exp γ - 1) / (Real.exp γ) ^ (α + 1)) * (Real.exp γ + 1) ^ (-β) /
            (2 * (α + 1) * (Real.cosh γ - 1)) := by
      dsimp only [P0]; rw [h1e, Real.sqrt_mul hn_pos.le, Real.rpow_neg he2.le, ← hpow_simp]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.exp_pos γ).ne',
        (Real.rpow_pos_of_pos he1 α).ne', (Real.rpow_pos_of_pos he2 β).ne',
        hα1.ne', hc1.ne']
    rw [h2eq]
    calc Real.sqrt (n : ℝ) * (1 / Real.sqrt Real.pi) *
          (Real.sqrt (Real.exp (2 * γ) - 1) / Real.exp γ) * Real.exp (-2 * (n : ℝ) * γ) *
          ((Real.exp γ - 1) / (Real.exp γ) ^ (α + 1)) * (Real.exp γ + 1) ^ (-β) /
            (2 * (α + 1) * (Real.cosh γ - 1))
        ≤ Real.sqrt (n : ℝ) * 1 * 1 * Real.exp (-2 * (n : ℝ) * γ) * Real.exp γ *
            (Real.exp γ + 1) ^ (-β) / (2 * (α + 1) * (Real.cosh γ - 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left hpi_le (by positivity))
              hsqrt_div (by positivity) (by positivity)) (by positivity))
            hpow_le (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) * (Real.exp γ + 1) ^ (-β) /
            (2 * (α + 1) * (Real.cosh γ - 1)) := by rw [mul_one, mul_one, Real.exp_add]; ring
  calc outerIScale n α β γ * ‖outerI1 n α β γ‖
      ≤ outerIScale n α β γ * (((2 : ℝ) ^ (n + 1) * Real.pi)⁻¹ *
          (‖∫ θ in (-Real.pi)..(-outerEta γ),
              deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ +
            ‖∫ t in (Real.exp (-γ))..(1 : ℝ),
              outerLowerLimit (outerCircleIntegrand n α β γ) t‖)) :=
        mul_le_mul_of_nonneg_left htri (outerIScale_nonneg n α β hγ)
    _ = P0 * (e_n * ‖∫ θ in (-Real.pi)..(-outerEta γ),
              deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ +
            e_n * ‖∫ t in (Real.exp (-γ))..(1 : ℝ),
              outerLowerLimit (outerCircleIntegrand n α β γ) t‖) := by
        rw [← mul_assoc, hpref_eq]; ring
    _ ≤ P0 * (Real.pi * B₁ + Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
            ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add harc_bnd hslit_bnd) hP0_nn
    _ = P0 * (Real.pi * B₁) + P0 * (Real.exp (-2 * (n : ℝ) * γ) / (Real.cosh γ - 1) *
            ((1 - Real.exp (-γ)) ^ (α + 1) / (α + 1))) := mul_add _ _ _
    _ ≤ _ := add_le_add hterm1 hterm2

/-- Exponentially simplified tail bound (`\label{Eq:I1}`) bounding `(Real.exp γ + 1) ^ (-β)` by
`2 * Real.exp γ`. -/
theorem norm_outerIScale_mul_outerI1_le_exp {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    outerIScale n α β γ * ‖outerI1 n α β γ‖ ≤
      Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + 2 * γ) +
      Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + 2 * γ) /
        ((α + 1) * (Real.cosh γ - 1)) := by
  have hbase := norm_outerIScale_mul_outerI1_le hn hβ hβα hα0 hγ
  have hpow_le : (Real.exp γ + 1) ^ (-β) ≤ 2 * Real.exp γ := by
    have h1 : (Real.exp γ + 1) ^ (-β) ≤ (Real.exp γ + 1) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_lt_exp_iff.mpr hγ]) (by linarith)
    rw [Real.rpow_one] at h1; linarith [Real.one_lt_exp_iff.mpr hγ]
  have hα1 : 0 < α + 1 := by linarith
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have ht1 : Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
        (Real.exp γ + 1) ^ (-β) / 2 ≤
      Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + 2 * γ) := by
    calc Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
          (Real.exp γ + 1) ^ (-β) / 2
        ≤ Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
            (2 * Real.exp γ) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) two_pos.le
      _ = Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + 2 * γ) := by
          rw [show Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) *
              (2 * Real.exp γ) / 2 =
            Real.sqrt (Real.pi * (n : ℝ)) *
              (Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + γ) * Real.exp γ) by ring,
            ← Real.exp_add]
          congr 2; ring
  have ht2 : Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) *
        (Real.exp γ + 1) ^ (-β) / (2 * (α + 1) * (Real.cosh γ - 1)) ≤
      Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + 2 * γ) /
        ((α + 1) * (Real.cosh γ - 1)) := by
    calc Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) *
          (Real.exp γ + 1) ^ (-β) / (2 * (α + 1) * (Real.cosh γ - 1))
        ≤ Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + γ) * (2 * Real.exp γ) /
            (2 * (α + 1) * (Real.cosh γ - 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (by positivity)
      _ = Real.sqrt (n : ℝ) * (Real.exp (-2 * (n : ℝ) * γ + γ) * Real.exp γ) * 2 /
            (((α + 1) * (Real.cosh γ - 1)) * 2) := by ring
      _ = Real.sqrt (n : ℝ) * (Real.exp (-2 * (n : ℝ) * γ + γ) * Real.exp γ) /
            ((α + 1) * (Real.cosh γ - 1)) := mul_div_mul_right _ _ two_ne_zero
      _ = Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + 2 * γ) /
            ((α + 1) * (Real.cosh γ - 1)) := by
          rw [← Real.exp_add, show -2 * (n : ℝ) * γ + γ + γ = -2 * (n : ℝ) * γ + 2 * γ by ring]
  exact hbase.trans (add_le_add ht1 ht2)

/-- Exponentially simplified tail bound (`\label{Eq:I1}`) for `outerI3` by conjugate symmetry. -/
theorem norm_outerIScale_mul_outerI3_le_exp {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ} (hβ : -1 < β)
    (hβα : β ≤ α) (hα0 : α ≤ 0) (hγ : 0 < γ) :
    outerIScale n α β γ * ‖outerI3 n α β γ‖ ≤
      Real.sqrt (Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) * outerDelta γ ^ 2 + 2 * γ) +
      Real.sqrt (n : ℝ) * Real.exp (-2 * (n : ℝ) * γ + 2 * γ) /
        ((α + 1) * (Real.cosh γ - 1)) := by
  rw [outerI3_eq_conj_outerI1 n α β hγ, Complex.norm_conj]
  exact norm_outerIScale_mul_outerI1_le_exp hn hβ hβα hα0 hγ

/-! ### Section 2e: Steepest-Descent Change of Variables and Kernel Continuity -/

/-- Change of variables `θ = outerSteepestTheta γ u` rewriting `I_2` along `[-δ, δ]`
(`\label{Eq:J1I2}`). -/
theorem outerI2_eq_integral_outerSteepestZ (n : ℕ) (α β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    outerI2 n α β γ =
      Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
      ∫ u in (-outerDelta γ)..(outerDelta γ),
        Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (outerAmplitude α β γ (outerSteepestZ γ u) /
            deriv (outerW γ) (outerSteepestZ γ u)) := by
  let δ := outerDelta γ
  have hd_pos := outerDelta_pos hγ
  have hd_le : -δ ≤ δ := by linarith
  let h_circ : ℝ → ℂ := fun θ ↦
    deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)
  have hθ_diff : ∀ u ∈ Set.uIcc (-δ) δ,
      HasDerivAt (outerSteepestTheta γ) (deriv (outerSteepestTheta γ) u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hd_le] at hu
    exact (differentiableAt_outerSteepestTheta hγ
      (sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu)).hasDerivAt
  have hθ_der_cont : ContinuousOn (deriv (outerSteepestTheta γ)) (Set.uIcc (-δ) δ) := by
    rw [Set.uIcc_of_le hd_le]
    have hU : IsOpen {v : ℝ | v ^ 2 < 2 * γ} := isOpen_lt (continuous_id'.pow 2) continuous_const
    have hcd : ContDiffOn ℝ ∞ (outerSteepestTheta γ) {v : ℝ | v ^ 2 < 2 * γ} :=
      (IsOpen.contDiffOn_iff hU).mpr fun _ hv ↦ contDiffAt_outerSteepestTheta hγ hv
    have hder : ContDiffOn ℝ 0 (deriv (outerSteepestTheta γ)) {v : ℝ | v ^ 2 < 2 * γ} :=
      hcd.deriv_of_isOpen hU (by simp)
    exact hder.continuousOn.mono fun u hu ↦
      sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu
  have hcirc_cont : ContinuousOn h_circ (outerSteepestTheta γ '' Set.uIcc (-δ) δ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le hd_le] at hu
    have hu2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu
    have hc_der : Continuous (deriv (outerCircleZ γ)) := by
      rw [funext (deriv_outerCircleZ γ)]; fun_prop
    have hc_z : Continuous (outerCircleZ γ) := by
      rw [funext (outerCircleZ_def γ)]; fun_prop
    exact ((hc_der.continuousAt (x := outerSteepestTheta γ u)).mul
      ((differentiableAt_outerCircleIntegrand n α β γ
        (outerCircleZ_mem_outerSlitDomain hγ
          (outerSteepestTheta_mem_Ioo hγ hu2))).continuousAt.comp
        hc_z.continuousAt)).continuousWithinAt
  have hcov := intervalIntegral.integral_deriv_smul_comp' hθ_diff hθ_der_cont hcirc_cont
  have hη_neg : outerSteepestTheta γ (-δ) = -outerEta γ := by
    have hd2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ ⟨by linarith, le_rfl⟩
    rw [outerSteepestTheta_neg hγ hd2, outerEta_def]
  have hη_pos : outerSteepestTheta γ δ = outerEta γ := (outerEta_def γ).symm
  rw [hη_neg, hη_pos] at hcov
  have hcongr : (∫ u in (-δ)..δ,
    deriv (outerSteepestTheta γ) u • (h_circ ∘ outerSteepestTheta γ) u) =
      Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) *
        ∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (outerAmplitude α β γ (outerSteepestZ γ u) /
            deriv (outerW γ) (outerSteepestZ γ u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hd_le] at hu
    have hu2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu
    have hz_dom := outerSteepestZ_mem_outerSlitDomain hγ hu2
    have hmul_der := deriv_outerW_mul_deriv_outerSteepestZ hγ hu2
    dsimp only [Function.comp_apply, h_circ]
    rw [Complex.real_smul, outerCircleZ_outerSteepestTheta hγ hu2, ← mul_assoc,
      mul_comm ((deriv (outerSteepestTheta γ) u : ℝ) : ℂ) (deriv (outerCircleZ γ) _),
      deriv_outerCircleZ_mul_deriv_outerSteepestTheta hγ hu2,
      outerCircleIntegrand_eq_exp_mul_outerAmplitude n α β γ hz_dom,
      show outerPhase γ (outerSteepestZ γ u) =
        outerPhase γ (Real.exp γ) + (u : ℂ) ^ 2 by
        linear_combination outerPhase_outerSteepestZ_sub_exp hγ hu2,
      show -(n : ℂ) * (outerPhase γ (Real.exp γ) + (u : ℂ) ^ 2) =
        -(n : ℂ) * outerPhase γ (Real.exp γ) + -(n : ℂ) * (u : ℂ) ^ 2 by ring,
      Complex.exp_add]
    calc (deriv (outerSteepestZ γ) u) *
          ((Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) *
            Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2)) *
            outerAmplitude α β γ (outerSteepestZ γ u))
        = Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) *
            (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
              (outerAmplitude α β γ (outerSteepestZ γ u) * deriv (outerSteepestZ γ) u)) := by ring
      _ = Complex.exp (-(n : ℂ) * outerPhase γ (Real.exp γ)) *
            (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
              (outerAmplitude α β γ (outerSteepestZ γ u) /
                deriv (outerW γ) (outerSteepestZ γ u))) := by
          congr 2; rw [div_eq_mul_inv]; congr 1
          exact eq_inv_of_mul_eq_one_right hmul_der
  rw [outerI2_def, ← hcov, hcongr]; ring

private theorem continuousOn_intervalIntegral_of_dominated {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℂ} {bound : ℝ → ℝ} {s : Set ℝ}
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) (volume.restrict (Set.Ioc a b)))
    (h_bound : ∀ x ∈ s, ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ‖F x t‖ ≤ bound t)
    (hbound_int : IntervalIntegrable bound volume a b)
    (h_cont : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ContinuousOn (fun x ↦ F x t) s) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in a..b, F x t) s := by
  have hint_ioc : IntegrableOn bound (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound_int
  have hdom := MeasureTheory.continuousOn_of_dominated hF_meas h_bound hint_ioc h_cont
  exact hdom.congr fun x _ ↦ intervalIntegral.integral_of_le hab

private theorem nhdsWithin_im_pos_neBot_local (t : ℝ) :
    (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  linarith

private theorem nhdsWithin_im_neg_neBot_local (t : ℝ) :
    (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      ((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  linarith

private theorem norm_outerArcParam_sub_cosh' {γ r θ : ℝ} (hr : 0 ≤ r) :
    ‖outerArcParam γ r θ - (Real.cosh γ : ℂ)‖ = r := by
  rw [show outerArcParam γ r θ - (Real.cosh γ : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [outerArcParam_def, mul_comm],
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem norm_outerArcParam_sub_ofReal_ge_abs' {γ r θ c : ℝ}
    (hc : c ≤ Real.cosh γ) (hr : 0 ≤ r) :
    |Real.cosh γ - c - r| ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
  have hsub : outerArcParam γ r θ - (c : ℂ) =
      ((Real.cosh γ - c : ℝ) : ℂ) + (outerArcParam γ r θ - (Real.cosh γ : ℂ)) := by
    push_cast; ring
  have h1 := norm_sub_norm_le ((Real.cosh γ - c : ℝ) : ℂ)
    (-(outerArcParam γ r θ - (Real.cosh γ : ℂ)))
  have h2 := norm_sub_norm_le (outerArcParam γ r θ - (Real.cosh γ : ℂ))
    (-((Real.cosh γ - c : ℝ) : ℂ))
  rw [sub_neg_eq_add, ← hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_neg,
    norm_outerArcParam_sub_cosh' hr] at h1
  rw [sub_neg_eq_add, add_comm, ← hsub, norm_outerArcParam_sub_cosh' hr, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of `outerRemainderKernel α β γ p` on `[-outerDelta γ, outerDelta γ]`. -/
theorem continuousOn_outerRemainderKernel (α β : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (p : ℕ) :
    ContinuousOn (outerRemainderKernel α β γ p) (Set.Icc (-outerDelta γ) (outerDelta γ)) := by
  let δ := outerDelta γ
  let s : Set ℝ := Set.Icc (-δ) δ
  have hd_pos := outerDelta_pos hγ
  have hrx := outerInnerRadius_pos hγ
  have hro := outerOuterRadius_pos γ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hβα_aux {a b : ℝ} (ha0 : a ≤ 0) (hb0 : b ≤ 0) (t : ℝ) :
      |t - 1| ^ a * |t + 1| ^ b ≤ |t + 1| ^ b + |t - 1| ^ a := by
    rcases le_or_gt t 0 with ht0 | ht0
    · have : |t - 1| ^ a ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by rw [abs_of_neg (by linarith)]; linarith : 1 ≤ |t - 1|) ha0
      nlinarith [Real.rpow_nonneg (abs_nonneg (t + 1)) b,
        Real.rpow_nonneg (abs_nonneg (t - 1)) a]
    · have : |t + 1| ^ b ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by rw [abs_of_pos (by linarith)]; linarith : 1 ≤ |t + 1|) hb0
      nlinarith [Real.rpow_nonneg (abs_nonneg (t + 1)) b,
        Real.rpow_nonneg (abs_nonneg (t - 1)) a]
  let Q : ℝ → ℂ → ℂ := fun u z ↦ (outerW γ z) ^ (2 * p) * (outerW γ z - (u : ℂ))
  let F : ℝ → ℂ → ℂ := fun u z ↦ outerAmplitude α β γ z / Q u z
  have hw_sub_ge (w : ℂ) (hw : 2 * δ ≤ ‖w‖) {u : ℝ} (hu : u ∈ s) : δ ≤ ‖w - (u : ℂ)‖ := by
    have htri := norm_sub_norm_le w (u : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith [abs_le.mpr hu]
  have harc_cont (R : ℝ) (hR : 0 < R) (M : ℝ)
      (hamp_bound : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        ‖deriv (outerArcParam γ R) θ * outerAmplitude α β γ (outerArcParam γ R θ)‖ ≤ M)
      (hw_ge : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        2 * δ ≤ ‖outerW γ (outerArcParam γ R θ)‖) :
      ContinuousOn (fun u : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi,
        deriv (outerArcParam γ R) θ * F u (outerArcParam γ R θ)) s := by
    have hM_nn : 0 ≤ M :=
      (norm_nonneg _).trans (hamp_bound 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩)
    let C : ℝ := M / ((2 * δ) ^ (2 * p) * δ)
    refine continuousOn_intervalIntegral_of_dominated (by linarith [Real.pi_pos])
      (bound := fun _ ↦ C) (fun u hu ↦ ?_) (fun u hu ↦ ?_) intervalIntegrable_const ?_
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ContinuousOn.aestronglyMeasurable (fun θ hθ ↦ ?_) measurableSet_Ioo
      have hz := outerArcParam_mem_outerSlitDomain (γ := γ) hR hθ
      have hne_w : outerW γ (outerArcParam γ R θ) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [hw_ge θ hθ])
      have hne_wu : outerW γ (outerArcParam γ R θ) - (u : ℂ) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [hw_sub_ge _ (hw_ge θ hθ) hu])
      have hcd : Continuous (deriv (outerArcParam γ R)) := by
        rw [funext (deriv_outerArcParam γ R)]; fun_prop
      have hcz := (continuous_outerArcParam γ R).continuousAt (x := θ)
      have hw_c : ContinuousAt (fun ϑ ↦ outerW γ (outerArcParam γ R ϑ)) θ :=
        ((differentiableOn_outerW hγ).continuousOn.continuousAt
          ((isOpen_outerSlitDomain γ).mem_nhds hz)).comp hcz
      have hamp_c : ContinuousAt (fun ϑ ↦ outerAmplitude α β γ (outerArcParam γ R ϑ)) θ :=
        ((differentiableOn_outerAmplitude α β γ).continuousOn.continuousAt
          ((isOpen_outerSlitDomain γ).mem_nhds hz)).comp hcz
      exact ((hcd.continuousAt.mul (hamp_c.div ((hw_c.pow (2 * p)).mul
        (hw_c.sub continuousAt_const))
        (mul_ne_zero (pow_ne_zero _ hne_w) hne_wu)))).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
      have hden_le : (2 * δ) ^ (2 * p) * δ ≤ ‖Q u (outerArcParam γ R θ)‖ := by
        rw [show Q u (outerArcParam γ R θ) =
          (outerW γ (outerArcParam γ R θ)) ^ (2 * p) *
            (outerW γ (outerArcParam γ R θ) - (u : ℂ)) from rfl, norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hw_ge θ hθ) (2 * p))
          (hw_sub_ge _ (hw_ge θ hθ) hu) (by positivity) (by positivity)
      rw [show deriv (outerArcParam γ R) θ * F u (outerArcParam γ R θ) =
          (deriv (outerArcParam γ R) θ * outerAmplitude α β γ (outerArcParam γ R θ)) /
            Q u (outerArcParam γ R θ) by dsimp only [F]; ring, norm_div]
      exact div_le_div₀ hM_nn (hamp_bound θ hθ) (by positivity) hden_le
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
      refine continuousOn_const.mul (continuousOn_const.div (continuousOn_const.mul
        (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)) fun u hu ↦ ?_)
      exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mp (by linarith [hw_ge θ hθ])))
        (norm_ne_zero_iff.mp (by linarith [hw_sub_ge _ (hw_ge θ hθ) hu]))
  let a := Real.cosh γ - outerOuterRadius γ
  let b := Real.cosh γ - outerInnerRadius γ
  have hab : a ≤ b := by
    dsimp only [a, b]; linarith [outerInnerRadius_lt_sinh hγ, sinh_lt_outerOuterRadius γ]
  have hb_lt : b < Real.cosh γ := by dsimp only [b]; linarith
  have hne12_ae : ∀ᵐ t : ℝ ∂volume, t ≠ -1 ∧ t ≠ 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (Set.Finite.measure_zero (s := ({-1, 1} : Set ℝ))
      (by simp) volume)] with t ht
    exact ⟨fun h ↦ ht (by simp [h]), fun h ↦ ht (by simp [h])⟩
  have hslit_cont (wLim ampLim : ℝ → ℂ)
      (hw_cont : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt wLim t)
      (hamp_cont : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt ampLim t)
      (hw_ge : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → 2 * δ ≤ ‖wLim t‖)
      (hamp_norm : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
        ‖ampLim t‖ = |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ|) :
      ContinuousOn
        (fun u : ℝ ↦ ∫ t in a..b, ampLim t / ((wLim t) ^ (2 * p) * (wLim t - (u : ℂ)))) s := by
    let C : ℝ := 1 / (outerInnerRadius γ * ((2 * δ) ^ (2 * p) * δ))
    have hmaj_int :
        IntervalIntegrable (fun t : ℝ ↦ C * (|t + 1| ^ β + |t - 1| ^ α)) volume a b :=
      ((by simpa [add_sub_cancel_right] using
          (intervalIntegrable_abs_rpow' hβ (a + 1) (b + 1)).comp_add_right 1 :
          IntervalIntegrable (fun t : ℝ ↦ |t + 1| ^ β) volume a b).add
        (by simpa [sub_add_cancel] using
          (intervalIntegrable_abs_rpow' hα (a - 1) (b - 1)).comp_sub_right 1 :
          IntervalIntegrable (fun t : ℝ ↦ |t - 1| ^ α) volume a b)).const_mul C
    have hset : (Set.Ioo a b \ ({-1, 1} : Set ℝ)) =ᵐ[volume] Set.Ioo a b := by
      filter_upwards [hne12_ae] with t ⟨ht1, ht2⟩
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [ht1, ht2]⟩⟩
    refine continuousOn_intervalIntegral_of_dominated hab
      (fun u hu ↦ ?_) (fun u hu ↦ ?_) hmaj_int ?_
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set hset]
      refine ContinuousOn.aestronglyMeasurable
        (fun t ht ↦ ?_) (measurableSet_Ioo.diff (by simp))
      have htc : t < Real.cosh γ := by linarith [ht.1.2, hb_lt]
      have ht1 : t ≠ -1 := fun h ↦ ht.2 (by simp [h])
      have ht2 : t ≠ 1 := fun h ↦ ht.2 (by simp [h])
      have hne_w : wLim t ≠ 0 := norm_ne_zero_iff.mp (by linarith [hw_ge t htc ht1 ht2])
      have hne_wu : wLim t - (u : ℂ) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [hw_sub_ge _ (hw_ge t htc ht1 ht2) hu])
      exact ((hamp_cont t htc ht1 ht2).div (((hw_cont t htc ht1 ht2).pow (2 * p)).mul
        ((hw_cont t htc ht1 ht2).sub continuousAt_const))
        (mul_ne_zero (pow_ne_zero _ hne_w) hne_wu)).continuousWithinAt
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne12_ae] with t ⟨ht1, ht2⟩ ht_mem
      have htc : t < Real.cosh γ := by linarith [ht_mem.2, hb_lt]
      have hamp_le : ‖ampLim t‖ ≤ (|t + 1| ^ β + |t - 1| ^ α) / outerInnerRadius γ := by
        rw [hamp_norm t htc ht1 ht2]
        exact (div_le_div_of_nonneg_right (hβα_aux hα0 hβ0 t) (abs_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hrx
            (by rw [abs_of_neg (by linarith)]; dsimp only [b] at ht_mem; linarith [ht_mem.2]))
      have hden_le : (2 * δ) ^ (2 * p) * δ ≤ ‖(wLim t) ^ (2 * p) * (wLim t - (u : ℂ))‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hw_ge t htc ht1 ht2) (2 * p))
          (hw_sub_ge _ (hw_ge t htc ht1 ht2) hu) (by positivity) (by positivity)
      rw [norm_div]
      exact (div_le_div₀ (by positivity) hamp_le (by positivity) hden_le).trans_eq
        (by dsimp only [C]; ring)
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne12_ae] with t ⟨ht1, ht2⟩ ht_mem
      have htc : t < Real.cosh γ := by linarith [ht_mem.2, hb_lt]
      refine continuousOn_const.div (continuousOn_const.mul
        (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)) fun u hu ↦ ?_
      exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mp (by linarith [hw_ge t htc ht1 ht2])))
        (norm_ne_zero_iff.mp (by linarith [hw_sub_ge _ (hw_ge t htc ht1 ht2) hu]))
  have hin_cont : ContinuousOn (fun u ↦ outerInnerArcIntegral γ (F u)) s := by
    refine (ContinuousOn.neg (harc_cont (outerInnerRadius γ) hrx
      (((Real.cosh γ - 1) / 2) ^ α) (fun θ _ ↦ ?_)
      (fun θ hθ ↦ norm_outerW_ge_two_mul_outerDelta_innerArc hγ hθ))).congr fun u _ ↦ ?_
    · have hqr := outerInnerRadius_lt_quarter hγ
      have hz1 : (Real.cosh γ - 1) / 2 ≤ ‖outerArcParam γ (outerInnerRadius γ) θ - 1‖ := by
        have h := norm_outerArcParam_sub_ofReal_ge_abs' (c := 1) (by linarith) hrx.le (θ := θ)
        rw [abs_of_pos (by linarith [hqr.1])] at h
        exact le_trans (by linarith [hqr.1]) h
      have hz2 : 1 ≤ ‖outerArcParam γ (outerInnerRadius γ) θ + 1‖ := by
        have h := norm_outerArcParam_sub_ofReal_ge_abs' (c := -1) (by linarith) hrx.le (θ := θ)
        rw [show Real.cosh γ - -1 - outerInnerRadius γ =
              Real.cosh γ + 1 - outerInnerRadius γ by ring,
          abs_of_pos (by linarith [hqr.2]),
          show outerArcParam γ (outerInnerRadius γ) θ - ((-1 : ℝ) : ℂ) =
            outerArcParam γ (outerInnerRadius γ) θ + 1 by push_cast; ring] at h
        linarith [hqr.2]
      have ha : ‖outerArcParam γ (outerInnerRadius γ) θ - 1‖ ^ α ≤
          ((Real.cosh γ - 1) / 2) ^ α :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hz1 hα0
      have hb : ‖outerArcParam γ (outerInnerRadius γ) θ + 1‖ ^ β ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz2 hβ0
      rw [norm_mul, norm_deriv_outerArcParam hrx.le, norm_outerAmplitude,
        norm_outerArcParam_sub_cosh' hrx.le, mul_div_cancel₀ _ hrx.ne']
      exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (mul_one _)
    · rw [outerInnerArcIntegral_def]; rfl
  have hout_cont : ContinuousOn (fun u ↦ outerOuterArcIntegral γ (F u)) s := by
    refine (harc_cont (outerOuterRadius γ) hro 1 (fun θ _ ↦ ?_)
      (fun θ hθ ↦ norm_outerW_ge_two_mul_outerDelta_outerArc hγ hθ)).congr fun u _ ↦ ?_
    · have hro_eq := outerOuterRadius_def γ
      have hz1 : 1 ≤ ‖outerArcParam γ (outerOuterRadius γ) θ - 1‖ := by
        have h := norm_outerArcParam_sub_ofReal_ge_abs' (c := 1) (by linarith) hro.le (θ := θ)
        rw [abs_of_neg (by linarith [hro_eq, hc])] at h
        have h' : -(Real.cosh γ - 1 - outerOuterRadius γ) ≤
            ‖outerArcParam γ (outerOuterRadius γ) θ - 1‖ := by simpa using h
        linarith [hro_eq, hc]
      have hz2 : 1 ≤ ‖outerArcParam γ (outerOuterRadius γ) θ + 1‖ := by
        have h := norm_outerArcParam_sub_ofReal_ge_abs' (c := -1) (by linarith) hro.le (θ := θ)
        rw [show Real.cosh γ - -1 - outerOuterRadius γ =
              Real.cosh γ + 1 - outerOuterRadius γ by ring,
          abs_of_neg (by linarith [hro_eq, hc]),
          show outerArcParam γ (outerOuterRadius γ) θ - ((-1 : ℝ) : ℂ) =
            outerArcParam γ (outerOuterRadius γ) θ + 1 by push_cast; ring] at h
        linarith [hro_eq, hc]
      have ha : ‖outerArcParam γ (outerOuterRadius γ) θ - 1‖ ^ α ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz1 hα0
      have hb : ‖outerArcParam γ (outerOuterRadius γ) θ + 1‖ ^ β ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz2 hβ0
      rw [norm_mul, norm_deriv_outerArcParam hro.le, norm_outerAmplitude,
        norm_outerArcParam_sub_cosh' hro.le, mul_div_cancel₀ _ hro.ne']
      exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (mul_one 1)
    · rw [outerOuterArcIntegral_def]
  have hup_cont : ContinuousOn (fun u ↦ outerUpperSlitIntegral γ (outerUpperLimit (F u))) s := by
    have hbase := hslit_cont (outerWUpper γ) (outerAmplitudeUpper α β γ)
      (fun t ht ht1 ht2 ↦ continuousAt_outerWUpper hγ ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ continuousAt_outerAmplitudeUpper α β ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ norm_outerWUpper_ge_two_mul_outerDelta hγ ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ norm_outerAmplitudeUpper α β ht ht1 ht2)
    refine hbase.congr fun u hu ↦ ?_
    rw [outerUpperSlitIntegral_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne12_ae] with t ⟨ht1, ht2⟩ ht_mem
    rw [Set.uIoc_of_le hab] at ht_mem
    have htc : t < Real.cosh γ := by linarith [ht_mem.2, hb_lt]
    have hne_w : outerWUpper γ t ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [norm_outerWUpper_ge_two_mul_outerDelta hγ htc ht1 ht2])
    have hne_wu : outerWUpper γ t - (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by
      linarith [hw_sub_ge (outerWUpper γ t)
        (norm_outerWUpper_ge_two_mul_outerDelta hγ htc ht1 ht2) hu])
    have _ := nhdsWithin_im_pos_neBot_local t
    have hlim : Tendsto (F u) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
        (𝓝 (outerAmplitudeUpper α β γ t /
          ((outerWUpper γ t) ^ (2 * p) * (outerWUpper γ t - (u : ℂ))))) :=
      (tendsto_outerAmplitude_nhdsWithin_im_pos α β htc ht1 ht2).div
        (((tendsto_outerW_nhdsWithin_im_pos hγ htc ht1 ht2).pow (2 * p)).mul
          ((tendsto_outerW_nhdsWithin_im_pos hγ htc ht1 ht2).sub tendsto_const_nhds))
        (mul_ne_zero (pow_ne_zero _ hne_w) hne_wu)
    rw [outerUpperLimit_def]
    exact hlim.limUnder_eq
  have hlo_cont : ContinuousOn (fun u ↦ outerLowerSlitIntegral γ (outerLowerLimit (F u))) s := by
    have hbase := (hslit_cont (outerWLower γ) (outerAmplitudeLower α β γ)
      (fun t ht ht1 ht2 ↦ continuousAt_outerWLower hγ ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ continuousAt_outerAmplitudeLower α β ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ norm_outerWLower_ge_two_mul_outerDelta hγ ht ht1 ht2)
      (fun t ht ht1 ht2 ↦ norm_outerAmplitudeLower α β ht ht1 ht2)).neg
    refine hbase.congr fun u hu ↦ ?_
    rw [outerLowerSlitIntegral_def]
    refine congrArg Neg.neg (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [hne12_ae] with t ⟨ht1, ht2⟩ ht_mem
    rw [Set.uIoc_of_le hab] at ht_mem
    have htc : t < Real.cosh γ := by linarith [ht_mem.2, hb_lt]
    have hne_w : outerWLower γ t ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [norm_outerWLower_ge_two_mul_outerDelta hγ htc ht1 ht2])
    have hne_wu : outerWLower γ t - (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by
      linarith [hw_sub_ge (outerWLower γ t)
        (norm_outerWLower_ge_two_mul_outerDelta hγ htc ht1 ht2) hu])
    have _ := nhdsWithin_im_neg_neBot_local t
    have hlim : Tendsto (F u) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
        (𝓝 (outerAmplitudeLower α β γ t /
          ((outerWLower γ t) ^ (2 * p) * (outerWLower γ t - (u : ℂ))))) :=
      (tendsto_outerAmplitude_nhdsWithin_im_neg α β htc ht1 ht2).div
        (((tendsto_outerW_nhdsWithin_im_neg hγ htc ht1 ht2).pow (2 * p)).mul
          ((tendsto_outerW_nhdsWithin_im_neg hγ htc ht1 ht2).sub tendsto_const_nhds))
        (mul_ne_zero (pow_ne_zero _ hne_w) hne_wu)
    rw [outerLowerLimit_def]
    exact hlim.limUnder_eq
  have hsum := ((hin_cont.add hup_cont).add hlo_cont).add hout_cont
  refine hsum.congr fun u _ ↦ ?_
  rw [outerRemainderKernel_def, outerKeyholeIntegral_def]
  rfl

end Papers.arxiv_2508_04520
end
