/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler-Type Limits and Beta Critical Threshold for the Frog Model

This module formalizes the geometric displacement tail base `frogRightTailBase`, the Beta density
integral representation, the critical first Beta shape parameter `frogBetaCritAlpha` at `β = 1/2`,
and the Euler-type limit estimates (Lemma 2.5) for `arXiv:2503.09766`
(`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Rightward displacement tail base (`frogRightTailBase`)**:
  - `frogRightTailBase`, `frogRightTailBase_def`, `frogRightTailBase_zero`,
    `frogRightTailBase_one`, `frogRightTailBase_nonneg`, `frogRightTailBase_pos`,
    `frogRightTailBase_lt_one`, `frogRightTailBase_le_one`, `frogRightTailBase_le_self`,
    `frogRightTailBase_quadratic`, `eq_frogRightTailBase_of_quadratic`,
    `continuousOn_frogRightTailBase`, `measurable_frogRightTailBase`,
    `strictMonoOn_frogRightTailBase`.
- **Beta distribution integral correspondence**:
  - `beta_eq_integral_Ioo`, `betaPDFReal_eq_on_Ioo`.
- **Critical parameter (`frogBetaCritAlpha`) and `α ↦ B(α, 1/2)` regularity**:
  - `frogBetaCritAlpha`, `frogBetaCritAlpha_def`, `strictAntiOn_beta_half`,
    `continuousOn_beta_half`, `tendsto_beta_half_atTop`, `frogBetaCritAlpha_nonneg`,
    `frogBetaCritAlpha_top`, `frogBetaCritAlpha_ofReal_eq`, `frogBetaCritAlpha_lt_iff`.
- **Euler-type limit estimates**:
  - `tendsto_one_sub_rpow_neg_zpow_neg`, `tendsto_one_sub_rpow_neg_pow_inv`,
    `tendsto_natCast_mul_one_sub_rpow_neg_half_pow`, `tendsto_natCast_mul_one_sub_rpow_div`,
    `euler_beta_limits`.
- **Non-vacuity witnesses**:
  - `one_le_frogBetaCritAlpha_one`, `frogBetaCritAlpha_one_pos`, `frogRightTailBase_half_mem_Ioo`.

## Source correspondence

- Definition 1.3 (`beta-ressubmissao_SPA-02Out.tex`, lines 152–158):
  `beta_eq_integral_Ioo`, `betaPDFReal_eq_on_Ioo`.
- Theorem 1.5 (`\label{teo:<0.5}`, lines 170–182 & 453–456):
  `frogBetaCritAlpha`, `frogBetaCritAlpha_top`, `frogBetaCritAlpha_lt_iff`.
- Lemma 2.4 (`\label{lem:dist_d}`, line 371): `frogRightTailBase` and its API.
- Lemma 2.5 (`\label{lema:euler}`, lines 378–386):
  `tendsto_one_sub_rpow_neg_zpow_neg`, `tendsto_one_sub_rpow_neg_pow_inv`,
  `tendsto_natCast_mul_one_sub_rpow_neg_half_pow`,
  `tendsto_natCast_mul_one_sub_rpow_div`, `euler_beta_limits`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Rightward displacement tail base -/

/-- The geometric tail base `(1 - √(1 - p ^ 2)) / p` governing the rightward displacement
tail of a symmetric simple random walk with survival probability `p`. -/
noncomputable def frogRightTailBase (p : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - p ^ 2)) / p

/-- Definitional unfolding of `frogRightTailBase`. -/
theorem frogRightTailBase_def (p : ℝ) :
    frogRightTailBase p = (1 - Real.sqrt (1 - p ^ 2)) / p := by
  rw [frogRightTailBase]

@[simp]
theorem frogRightTailBase_zero : frogRightTailBase 0 = 0 := by
  simp [frogRightTailBase]

@[simp]
theorem frogRightTailBase_one : frogRightTailBase 1 = 1 := by
  simp [frogRightTailBase]

private lemma one_sub_sq_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ 1 - p ^ 2 := by
  rw [show (1 : ℝ) - p ^ 2 = (1 - p) * (1 + p) by ring]
  exact mul_nonneg (sub_nonneg.mpr hp1) (add_nonneg zero_le_one hp0)

private lemma frogRightTailBase_eq_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    frogRightTailBase p = p / (1 + Real.sqrt (1 - p ^ 2)) := by
  rcases hp0.eq_or_lt with rfl | hp
  · simp
  have hsq : 0 ≤ 1 - p ^ 2 := one_sub_sq_nonneg hp0 hp1
  have hden : 1 + Real.sqrt (1 - p ^ 2) ≠ 0 := by positivity
  rw [frogRightTailBase_def, div_eq_div_iff hp.ne' hden]
  calc
    (1 - Real.sqrt (1 - p ^ 2)) * (1 + Real.sqrt (1 - p ^ 2))
        = 1 - (Real.sqrt (1 - p ^ 2)) ^ 2 := by ring
    _ = 1 - (1 - p ^ 2) := by rw [Real.sq_sqrt hsq]
    _ = p * p := by ring

/-- On `[0, 1]`, `frogRightTailBase p` is nonnegative. -/
theorem frogRightTailBase_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ frogRightTailBase p := by
  rw [frogRightTailBase_eq_div hp0 hp1]
  exact div_nonneg hp0 (by positivity)

/-- On `(0, 1]`, `frogRightTailBase p` is strictly positive. -/
theorem frogRightTailBase_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < frogRightTailBase p := by
  rw [frogRightTailBase_eq_div hp0.le hp1]
  exact div_pos hp0 (by positivity)

/-- On `[0, 1)`, `frogRightTailBase p` is strictly less than `1`. -/
theorem frogRightTailBase_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    frogRightTailBase p < 1 := by
  rw [frogRightTailBase_eq_div hp0 hp1.le]
  rw [div_lt_one (by positivity)]
  linarith [Real.sqrt_nonneg (1 - p ^ 2)]

/-- On `[0, 1]`, `frogRightTailBase p` is at most `1`. -/
theorem frogRightTailBase_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    frogRightTailBase p ≤ 1 := by
  rw [frogRightTailBase_eq_div hp0 hp1]
  rw [div_le_one (by positivity)]
  linarith [Real.sqrt_nonneg (1 - p ^ 2)]

/-- On `[0, 1]`, `frogRightTailBase p` is at most `p`. -/
theorem frogRightTailBase_le_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    frogRightTailBase p ≤ p := by
  rw [frogRightTailBase_eq_div hp0 hp1]
  exact div_le_self hp0 (by linarith [Real.sqrt_nonneg (1 - p ^ 2)])

/-- For `p ∈ (0, 1]`, `frogRightTailBase p` satisfies the fixed-point quadratic equation
`(p / 2) * (1 + r ^ 2) = r`. -/
theorem frogRightTailBase_quadratic {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (p / 2) * (1 + frogRightTailBase p ^ 2) = frogRightTailBase p := by
  have hsq : 0 ≤ 1 - p ^ 2 := one_sub_sq_nonneg hp0.le hp1
  rw [frogRightTailBase_def, div_pow]
  field_simp [hp0.ne']
  rw [sub_sq, Real.sq_sqrt hsq]
  ring

/-- Uniqueness of the solution in `[0, 1]` to the quadratic equation `(p / 2) * (1 + x ^ 2) = x`
for `p ∈ (0, 1)`. -/
theorem eq_frogRightTailBase_of_quadratic {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq : (p / 2) * (1 + x ^ 2) = x) :
    x = frogRightTailBase p := by
  have hsq : 0 ≤ 1 - p ^ 2 := one_sub_sq_nonneg hp0.le hp1.le
  have hpx_le : p * x ≤ 1 := (mul_le_of_le_one_left hx0 hp1.le).trans hx1
  have hdiff : (1 - p * x) ^ 2 = 1 - p ^ 2 := by
    linear_combination 2 * p * hq
  have hsqrt : 1 - p * x = Real.sqrt (1 - p ^ 2) := by
    rw [← hdiff, Real.sqrt_sq (sub_nonneg.mpr hpx_le)]
  rw [frogRightTailBase_def, eq_div_iff hp0.ne']
  linarith

/-- `frogRightTailBase` is continuous on `[0, 1]`. -/
theorem continuousOn_frogRightTailBase : ContinuousOn frogRightTailBase (Set.Icc 0 1) := by
  have hcont : Continuous (fun p : ℝ ↦ p / (1 + Real.sqrt (1 - p ^ 2))) := by
    refine continuous_id.div (continuous_const.add ?_) fun p ↦ ?_
    · exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    · positivity
  exact hcont.continuousOn.congr fun p hp ↦ frogRightTailBase_eq_div hp.1 hp.2

/-- `frogRightTailBase` is Borel measurable. -/
@[fun_prop]
theorem measurable_frogRightTailBase : Measurable frogRightTailBase := by
  unfold frogRightTailBase
  fun_prop

/-- `frogRightTailBase` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_frogRightTailBase : StrictMonoOn frogRightTailBase (Set.Icc 0 1) := by
  intro p hp q hq hpq
  rw [frogRightTailBase_eq_div hp.1 hp.2, frogRightTailBase_eq_div hq.1 hq.2]
  have hpden : 0 < 1 + Real.sqrt (1 - p ^ 2) := by positivity
  have hqden : 0 < 1 + Real.sqrt (1 - q ^ 2) := by positivity
  rw [div_lt_div_iff₀ hpden hqden]
  have hqsq : 0 ≤ 1 - q ^ 2 := one_sub_sq_nonneg hq.1 hq.2
  have hsqlt : 1 - q ^ 2 < 1 - p ^ 2 := by
    have : p ^ 2 < q ^ 2 := pow_lt_pow_left₀ hpq hp.1 two_ne_zero
    linarith
  have hsqrtlt : Real.sqrt (1 - q ^ 2) < Real.sqrt (1 - p ^ 2) :=
    Real.sqrt_lt_sqrt hqsq hsqlt
  nlinarith [hp.1]

/-! ### Beta distribution integral correspondence -/

/-- For positive parameters `α` and `β`, `ProbabilityTheory.beta α β` equals the integral of
`x ^ (α - 1) * (1 - x) ^ (β - 1)` over `(0, 1)`. -/
theorem beta_eq_integral_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta α β = ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hα hβ]

/-- On `(0, 1)`, the Beta probability density equals `x ^ (α - 1) * (1 - x) ^ (β - 1) / B(α, β)`. -/
theorem betaPDFReal_eq_on_Ioo {α β x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal α β x = x ^ (α - 1) * (1 - x) ^ (β - 1) / ProbabilityTheory.beta α β := by
  simp [betaPDFReal, hx.1, hx.2]
  ring

/-! ### Critical parameter `frogBetaCritAlpha` -/

/-- Critical first Beta shape parameter `α₀(m)` at `β = 1 / 2`: the infimum of `α > 0` such that
`B(α, 1 / 2) < m * √2`. -/
noncomputable def frogBetaCritAlpha (m : ℝ≥0∞) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)) <
    m * ENNReal.ofReal (Real.sqrt 2)}

/-- Definitional unfolding of `frogBetaCritAlpha`. -/
theorem frogBetaCritAlpha_def (m : ℝ≥0∞) :
    frogBetaCritAlpha m =
      sInf {α : ℝ | 0 < α ∧ ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)) <
        m * ENNReal.ofReal (Real.sqrt 2)} := by
  rw [frogBetaCritAlpha]

/-- `α ↦ ProbabilityTheory.beta α (1 / 2)` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_beta_half :
    StrictAntiOn (fun α : ℝ ↦ ProbabilityTheory.beta α (1 / 2)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hbeta : 0 < (1 / 2 : ℝ) := by norm_num
  dsimp only
  rw [beta_eq_integral_Ioo ha hbeta, beta_eq_integral_Ioo hb hbeta]
  have hIntA : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hbeta⟩
  have hIntB : IntegrableOn (fun x : ℝ ↦ x ^ (b - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hbeta⟩
  have hIntDiff : IntegrableOn
      (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ) -
        x ^ (b - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ))
      (Set.Ioo 0 1) :=
    hIntA.sub hIntB
  have hdiff :
      0 < ∫ x in Set.Ioo (0 : ℝ) 1,
        (x ^ (a - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ) - x ^ (b - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hIntDiff).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : 0 < (1 - x) ^ (1 / 2 - 1 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
      have hle : x ^ (b - 1) ≤ x ^ (a - 1) :=
        (Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 (by linarith)).le
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hle h1x.le)
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆
          Function.support (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ) -
            x ^ (b - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ)) := by
        intro x hx
        have h1x : 0 < (1 - x) ^ (1 / 2 - 1 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
        have hlt : x ^ (b - 1) < x ^ (a - 1) :=
          Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 (by linarith)
        exact ne_of_gt (by nlinarith)
      calc
        0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
        _ = volume (Function.support _ ∩ Set.Ioo (0 : ℝ) 1) := by
          rw [Set.inter_eq_right.mpr hsub]
  rw [integral_sub hIntA hIntB] at hdiff
  linarith

/-- `α ↦ ProbabilityTheory.beta α (1 / 2)` is continuous on `(0, ∞)`. -/
theorem continuousOn_beta_half :
    ContinuousOn (fun α : ℝ ↦ ProbabilityTheory.beta α (1 / 2)) (Set.Ioi 0) := by
  have hΓ := Real.differentiableOn_Gamma_Ioi.continuousOn
  have h1 : ContinuousOn (fun α : ℝ ↦ Real.Gamma α * Real.Gamma (1 / 2)) (Set.Ioi 0) :=
    hΓ.mul continuousOn_const
  have h2 : ContinuousOn (fun α : ℝ ↦ Real.Gamma (α + 1 / 2)) (Set.Ioi 0) :=
    hΓ.comp (continuousOn_id.add continuousOn_const) fun α (hα : 0 < α) ↦ by
      change 0 < α + 1 / 2
      linarith
  have hdiv : ContinuousOn
      (fun α : ℝ ↦ Real.Gamma α * Real.Gamma (1 / 2) / Real.Gamma (α + 1 / 2)) (Set.Ioi 0) :=
    h1.div h2 fun α (hα : 0 < α) ↦ (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine hdiv.congr fun α _ ↦ ?_
  rfl

/-- `ProbabilityTheory.beta α (1 / 2) → 0` as `α → ∞`. -/
theorem tendsto_beta_half_atTop :
    Tendsto (fun α : ℝ ↦ ProbabilityTheory.beta α (1 / 2)) atTop (nhds 0) := by
  let bound : ℝ → ℝ := fun x ↦ (1 - x) ^ (1 / 2 - 1 : ℝ)
  have hbound : IntegrableOn bound (Set.Ioo (0 : ℝ) 1) := by
    have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨zero_lt_one, (by norm_num : (0 : ℝ) < 1 / 2)⟩
    refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    simp [bound]
  have hlim : Tendsto
      (fun α : ℝ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ))
      atTop (nhds (∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
    · exact Eventually.of_forall fun α ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxpow : x ^ (α - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
      have h1x : 0 ≤ (1 - x) ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
      have hnn : 0 ≤ x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hx.1.le _) h1x
      rw [Real.norm_of_nonneg hnn]
      calc
        x ^ (α - 1) * (1 - x) ^ (1 / 2 - 1 : ℝ) ≤ 1 * (1 - x) ^ (1 / 2 - 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hxpow h1x
        _ = bound x := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hbase : Tendsto (fun α : ℝ ↦ x ^ α) atTop (nhds 0) :=
        tendsto_rpow_atTop_of_base_lt_one x (by linarith [hx.1]) hx.2
      have hsub_atTop : Tendsto (fun α : ℝ ↦ α - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by linarith⟩
      have hshift : Tendsto (fun α : ℝ ↦ x ^ (α - 1)) atTop (nhds 0) :=
        hbase.comp hsub_atTop
      simpa using hshift.mul_const ((1 - x) ^ (1 / 2 - 1 : ℝ))
  simp only [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (beta_eq_integral_Ioo hα (by norm_num)).symm

/-- `frogBetaCritAlpha m` is always nonnegative. -/
theorem frogBetaCritAlpha_nonneg (m : ℝ≥0∞) : 0 ≤ frogBetaCritAlpha m := by
  rw [frogBetaCritAlpha_def]
  exact Real.sInf_nonneg fun α hα ↦ hα.1.le

@[simp]
theorem frogBetaCritAlpha_top : frogBetaCritAlpha ⊤ = 0 := by
  have hsqrt : ENNReal.ofReal (Real.sqrt 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr two_pos)
  rw [frogBetaCritAlpha_def]
  have hset :
      {α : ℝ | 0 < α ∧ ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)) <
        ⊤ * ENNReal.ofReal (Real.sqrt 2)} = Set.Ioi 0 := by
    ext α
    simp [ENNReal.top_mul hsqrt, ENNReal.ofReal_lt_top]
  rw [hset, csInf_Ioi]

/-- For a positive real parameter `r`, `frogBetaCritAlpha (ENNReal.ofReal r)` reduces to the real
infimum `{α > 0 | B(α, 1 / 2) < r * √2}`. -/
theorem frogBetaCritAlpha_ofReal_eq {r : ℝ} (hr : 0 < r) :
    frogBetaCritAlpha (ENNReal.ofReal r) =
      sInf {α : ℝ | 0 < α ∧ ProbabilityTheory.beta α (1 / 2) < r * Real.sqrt 2} := by
  rw [frogBetaCritAlpha_def]
  congr 1
  ext α
  have hmul : 0 < r * Real.sqrt 2 := mul_pos hr (Real.sqrt_pos.mpr two_pos)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ENNReal.ofReal_mul hr.le,
    ENNReal.ofReal_lt_ofReal_iff hmul]

private lemma nonempty_critSet {m : ℝ≥0∞} (hm : m ≠ 0) :
    {α : ℝ | 0 < α ∧ ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)) <
      m * ENNReal.ofReal (Real.sqrt 2)}.Nonempty := by
  have hsqrt : 0 < ENNReal.ofReal (Real.sqrt 2) :=
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hmpos : 0 < m * ENNReal.ofReal (Real.sqrt 2) :=
    ENNReal.mul_pos hm hsqrt.ne'
  have hlim : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)))
      atTop (nhds 0) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_beta_half_atTop
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  have hev := (eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hmpos))
  obtain ⟨α, hα0, hαlt⟩ := hev.exists
  exact ⟨α, hα0, hαlt⟩

/-- For `m ≠ 0` and `α > 0`, `frogBetaCritAlpha m < α` holds if and only if
`B(α, 1 / 2) < m * √2` in `ℝ≥0∞`. -/
theorem frogBetaCritAlpha_lt_iff {m : ℝ≥0∞} (hm : m ≠ 0) {α : ℝ} (hα : 0 < α) :
    frogBetaCritAlpha m < α ↔
      ENNReal.ofReal (ProbabilityTheory.beta α (1 / 2)) < m * ENNReal.ofReal (Real.sqrt 2) := by
  let S : Set ℝ :=
    {t : ℝ | 0 < t ∧ ENNReal.ofReal (ProbabilityTheory.beta t (1 / 2)) <
      m * ENNReal.ofReal (Real.sqrt 2)}
  have hne : S.Nonempty := nonempty_critSet hm
  have hbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.le⟩
  change sInf S < α ↔ _
  constructor
  · intro hlt
    obtain ⟨t, htS, htα⟩ := (csInf_lt_iff hbdd hne).mp hlt
    have hanti : ProbabilityTheory.beta α (1 / 2) < ProbabilityTheory.beta t (1 / 2) :=
      strictAntiOn_beta_half htS.1 hα htα
    exact (ENNReal.ofReal_le_ofReal hanti.le).trans_lt htS.2
  · intro hlt
    by_cases hmtop : m = ⊤
    · subst hmtop
      have htop : sInf S = 0 := by
        simpa [S, frogBetaCritAlpha_def] using frogBetaCritAlpha_top
      linarith
    · have hr0 : 0 < m.toReal := ENNReal.toReal_pos hm hmtop
      have hm_eq : m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal hmtop).symm
      have hreal : ProbabilityTheory.beta α (1 / 2) < m.toReal * Real.sqrt 2 := by
        rw [hm_eq, ← ENNReal.ofReal_mul hr0.le] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hr0 (Real.sqrt_pos.mpr two_pos))).mp hlt
      have hcont : ContinuousAt (fun t : ℝ ↦ ProbabilityTheory.beta t (1 / 2)) α :=
        continuousOn_beta_half.continuousAt (Ioi_mem_nhds hα)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont
        (m.toReal * Real.sqrt 2 - ProbabilityTheory.beta α (1 / 2)) (sub_pos.mpr hreal)
      let t : ℝ := max (α / 2) (α - δ / 2)
      have ht0 : 0 < t := lt_max_of_lt_left (half_pos hα)
      have htα : t < α := max_lt (half_lt_self hα) (by linarith)
      have hdist : dist t α < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htα)]
        have hge : α - δ / 2 ≤ t := le_max_right _ _
        linarith
      have htlt : ProbabilityTheory.beta t (1 / 2) < m.toReal * Real.sqrt 2 := by
        have h1 := hball hdist
        rw [Real.dist_eq] at h1
        linarith [(le_abs_self _).trans_lt h1]
      have htS : t ∈ S := by
        refine ⟨ht0, ?_⟩
        rw [hm_eq, ← ENNReal.ofReal_mul hr0.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hr0 (Real.sqrt_pos.mpr two_pos))).mpr htlt
      exact (csInf_le hbdd htS).trans_lt htα

/-! ### Euler-type limit estimates -/

private lemma tendsto_one_sub_rpow_neg_pow_one {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-γ)) ^ n) atTop (nhds 1) := by
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℝ) * -((n : ℝ) ^ (-γ))) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ (-(γ - 1)))) atTop (nhds (-0)) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop |>.neg
    rw [neg_zero] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_neg, ← Real.rpow_one_add' hn'.le (by linarith)]
    congr 2
    ring
  simpa [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hprod

/-- For `γ > 1`, `((1 - n ^ (-γ)) ^ n)⁻¹ → 1` as `n → ∞`. -/
theorem tendsto_one_sub_rpow_neg_pow_inv {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun n : ℕ ↦ ((1 - (n : ℝ) ^ (-γ)) ^ n)⁻¹) atTop (nhds 1) := by
  simpa using (tendsto_one_sub_rpow_neg_pow_one hγ).inv₀ one_ne_zero

/-- For `γ > 1`, `(1 - n ^ (-γ)) ^ (-n) → 1` as `n → ∞`. -/
theorem tendsto_one_sub_rpow_neg_zpow_neg {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-γ)) ^ (-(n : ℤ))) atTop (nhds 1) := by
  refine (tendsto_one_sub_rpow_neg_pow_inv hγ).congr fun n ↦ ?_
  rw [zpow_neg, zpow_natCast]

/-- For `0 < γ < 2`, `n * (1 - n ^ (-γ / 2)) ^ n → 0` as `n → ∞`. -/
theorem tendsto_natCast_mul_one_sub_rpow_neg_half_pow {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (n : ℝ) ^ (-γ / 2)) ^ n) atTop (nhds 0) := by
  let δ : ℝ := 1 - γ / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ δ) ^ (1 / δ) * Real.exp (-1 * ((n : ℝ) ^ δ)))
      atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / δ) 1 one_pos).comp
      ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-((n : ℝ) ^ δ))) atTop (nhds 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← Real.rpow_mul hn'.le, mul_one_div_cancel hδ.ne', Real.rpow_one, neg_one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hle1 : (n : ℝ) ^ (-γ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr hle1) n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hle1 : (n : ℝ) ^ (-γ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hexp : 1 - (n : ℝ) ^ (-γ / 2) ≤ Real.exp (-((n : ℝ) ^ (-γ / 2))) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((n : ℝ) ^ (-γ / 2)))
    have hpow : (1 - (n : ℝ) ^ (-γ / 2)) ^ n ≤ (Real.exp (-((n : ℝ) ^ (-γ / 2)))) ^ n :=
      pow_le_pow_left₀ (sub_nonneg.mpr hle1) hexp n
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : (n : ℝ) * -((n : ℝ) ^ (-γ / 2)) = -((n : ℝ) ^ δ) := by
      rw [mul_neg, ← Real.rpow_one_add' hn0.le (by linarith)]
      congr 2
      dsimp [δ]
      ring
    rw [hexp_eq] at hpow
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)

/-- For `1 < γ < 2`, `n * (1 - n ^ (-γ / 2)) ^ n / (1 - n ^ (-γ)) ^ n → 0` as `n → ∞`. -/
theorem tendsto_natCast_mul_one_sub_rpow_div {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * ((1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n))
      atTop (nhds 0) := by
  have hmul := (tendsto_natCast_mul_one_sub_rpow_neg_half_pow (zero_lt_one.trans hγ1) hγ2).mul
    (tendsto_one_sub_rpow_neg_pow_inv hγ1)
  rw [zero_mul] at hmul
  refine hmul.congr fun n ↦ ?_
  ring

/-- Combined Euler-type limits for `1 < γ < 2`. -/
theorem euler_beta_limits {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-γ)) ^ (-(n : ℤ))) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (n : ℝ) ^ (-γ / 2)) ^ n) atTop (nhds 0) ∧
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * ((1 - (n : ℝ) ^ (-γ / 2)) ^ n / (1 - (n : ℝ) ^ (-γ)) ^ n))
      atTop (nhds 0) :=
  ⟨tendsto_one_sub_rpow_neg_zpow_neg hγ1,
    tendsto_natCast_mul_one_sub_rpow_neg_half_pow (zero_lt_one.trans hγ1) hγ2,
    tendsto_natCast_mul_one_sub_rpow_div hγ1 hγ2⟩

/-! ### Non-vacuity witnesses -/

/-- At `m = 1`, `frogBetaCritAlpha 1 ≥ 1`, because `B(1, 1 / 2) = 2 > √2`. -/
theorem one_le_frogBetaCritAlpha_one : 1 ≤ frogBetaCritAlpha 1 := by
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, frogBetaCritAlpha_ofReal_eq one_pos]
  refine le_csInf ?_ ?_
  · obtain ⟨α, hα0, hαlt⟩ := nonempty_critSet (m := (1 : ℝ≥0∞)) one_ne_zero
    refine ⟨α, hα0, ?_⟩
    simpa [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr two_pos)] using hαlt
  · intro α ⟨hα0, hαlt⟩
    by_contra! hlt
    have hanti : ProbabilityTheory.beta 1 (1 / 2) ≤ ProbabilityTheory.beta α (1 / 2) :=
      strictAntiOn_beta_half.antitoneOn hα0 one_pos hlt.le
    have hval : ProbabilityTheory.beta 1 (1 / 2) = 2 := by
      rw [ProbabilityTheory.beta_one_left (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith

/-- `frogBetaCritAlpha 1` is strictly positive, witnessing non-degeneracy against
`frogBetaCritAlpha ⊤ = 0`. -/
theorem frogBetaCritAlpha_one_pos : 0 < frogBetaCritAlpha 1 :=
  zero_lt_one.trans_le one_le_frogBetaCritAlpha_one

/-- `frogRightTailBase (1 / 2)` lies strictly inside `(0, 1)`. -/
theorem frogRightTailBase_half_mem_Ioo : frogRightTailBase (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨frogRightTailBase_pos (by norm_num) (by norm_num),
    frogRightTailBase_lt_one (by norm_num) (by norm_num)⟩

end Papers.arxiv_2503_09766
