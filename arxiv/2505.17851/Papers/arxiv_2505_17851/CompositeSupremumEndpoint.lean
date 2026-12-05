module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily

import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2505_17851.ExponentialTilting
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Worst-Case Endpoint Attainment for Two-Sided Exponential-Family Rules

This module formalizes the Section VI worst-case endpoint attainment lemma under standard Lean
axioms: for any two-sided sufficient-statistic decision rule `twoSidedStatRule T ℓ u γ` (`ℓ ≤ u`)
in a single-parameter exponential family with `[a, b] ⊂ (-K, K) ⊆ expFamilyDomain μ h T`, the
supremum false-alarm probability over `[a, b]` is attained at one of the endpoints `a` or `b`
(`powerFun_twoSidedStatRule_sup_eq_max_endpoints`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- Section VI remark (worst-case endpoint attainment) —
  `powerFun_twoSidedStatRule_sup_eq_max_endpoints`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

private lemma expFamily_density_tvCont_endpoint {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K : ℝ} (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T) :
    IsDensityFamily μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ) ∧
      HasTVContinuousMutuallyAbsCont μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ) :=
  ⟨isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hDom,
    hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nonneg hh_pos isCompact_Icc hDom⟩

private noncomputable def expWeightedMoment {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (h T w : Y → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∫ y, w y * T y ^ m * h y * Real.exp (θ * T y) ∂μ

private lemma expWeightedMoment_integrable {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T w : Y → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hw : IsRandomizedTest w) {K K' : ℝ} (hKK' : K' < K)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T) (m : ℕ) (hm : m ≤ 2)
    {θ : ℝ} (hθ : θ ∈ Ioo (-K') K') :
    Integrable (fun y ↦ w y * T y ^ m * h y * Real.exp (θ * T y)) μ := by
  have hK_nn : 0 ≤ K := by
    have : -K' < K' := hθ.1.trans hθ.2
    linarith
  have hε : 0 < K - K' := sub_pos.mpr hKK'
  let ε : ℝ := K - K'
  let B : Y → ℝ := fun y ↦ h y * Real.exp (-K * T y) + h y * Real.exp (K * T y)
  have hB_int : Integrable B μ :=
    (mem_expFamilyDomain_iff.mp (hDom (left_mem_Icc.mpr (by linarith)))).add
      (mem_expFamilyDomain_iff.mp (hDom (right_mem_Icc.mpr (by linarith))))
  let C : ℝ := if m = 0 then 1 else if m = 1 then ε⁻¹ else 4 / ε ^ 2
  have hC_nn : 0 ≤ C := by dsimp [C]; split_ifs <;> positivity
  have hmeas : Measurable (fun y ↦ w y * T y ^ m * h y * Real.exp (θ * T y)) :=
    ((hw.measurable.mul (hT_meas.pow_const m)).mul hh_meas).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))
  refine (hB_int.const_mul C).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hθ_abs : |θ| ≤ K' := abs_le.mpr ⟨by linarith [hθ.1], hθ.2.le⟩
  have hθT_le : θ * T y ≤ K * |T y| - ε * |T y| := by
    have h1 : θ * T y ≤ |θ| * |T y| := (le_abs_self _).trans (abs_mul θ (T y)).le
    have h2 : |θ| * |T y| ≤ K' * |T y| := mul_le_mul_of_nonneg_right hθ_abs (abs_nonneg _)
    linarith [show K' * |T y| = K * |T y| - ε * |T y| by dsimp [ε]; ring]
  have hexp_K : Real.exp (K * |T y|) ≤ Real.exp (-K * T y) + Real.exp (K * T y) := by
    rcases le_or_gt 0 (T y) with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-K * T y)]
    · rw [abs_of_neg ht, show K * -T y = -K * T y by ring]; linarith [Real.exp_pos (K * T y)]
  have hexp_le : Real.exp (θ * T y) ≤
      (Real.exp (-K * T y) + Real.exp (K * T y)) * Real.exp (-(ε * |T y|)) := by
    have h1 : Real.exp (θ * T y) ≤ Real.exp (K * |T y| - ε * |T y|) := Real.exp_le_exp.mpr hθT_le
    rw [sub_eq_add_neg, Real.exp_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_K (Real.exp_pos _).le)
  have hu_nn : 0 ≤ ε * |T y| := mul_nonneg hε.le (abs_nonneg _)
  have hε_ne : ε ≠ 0 := hε.ne'
  have hpow_le : |T y| ^ m * Real.exp (-(ε * |T y|)) ≤ C := by
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have hC0 : C = 1 := by simp [C]
      rw [hC0, pow_zero, one_mul, Real.exp_le_one_iff, neg_nonpos]; exact hu_nn
    · have hC1 : C = ε⁻¹ := by simp [C]
      rw [hC1, pow_one]
      have h1 : ε * |T y| ≤ Real.exp (ε * |T y|) := by linarith [Real.add_one_le_exp (ε * |T y|)]
      have h2 : ε * |T y| * Real.exp (-(ε * |T y|)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h1
      calc |T y| * Real.exp (-(ε * |T y|))
        _ = ε⁻¹ * (ε * |T y| * Real.exp (-(ε * |T y|))) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hε_ne, one_mul]
        _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
        _ = ε⁻¹ := mul_one _
    · have hC2 : C = 4 / ε ^ 2 := by simp [C]
      rw [hC2]
      have h1 : (ε * |T y|) / 2 ≤ Real.exp ((ε * |T y|) / 2) := by
        linarith [Real.add_one_le_exp ((ε * |T y|) / 2)]
      have h2 : ((ε * |T y|) / 2) ^ 2 ≤ Real.exp (ε * |T y|) := by
        calc ((ε * |T y|) / 2) ^ 2
          _ ≤ (Real.exp ((ε * |T y|) / 2)) ^ 2 := sq_le_sq' (by linarith) h1
          _ = Real.exp (ε * |T y|) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have h3 : ((ε * |T y|) / 2) ^ 2 * Real.exp (-(ε * |T y|)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2
      have hcancel : (4 / ε ^ 2) * ((ε * |T y|) / 2) ^ 2 = |T y| ^ 2 := by
        field_simp [hε_ne]; ring
      calc |T y| ^ 2 * Real.exp (-(ε * |T y|))
        _ = (4 / ε ^ 2) * (((ε * |T y|) / 2) ^ 2 * Real.exp (-(ε * |T y|))) := by
            rw [← mul_assoc, hcancel]
        _ ≤ (4 / ε ^ 2) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 / ε ^ 2 := mul_one _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw.nonneg y), abs_pow,
    abs_of_nonneg (hh_nonneg y), abs_of_nonneg (Real.exp_pos _).le]
  have h1_le : w y * |T y| ^ m * h y ≤ 1 * |T y| ^ m * h y :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw.le_one y) (pow_nonneg (abs_nonneg _) _)) (hh_nonneg y)
  have h0_le : 0 ≤ 1 * |T y| ^ m * h y :=
    mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (abs_nonneg _) _)) (hh_nonneg y)
  calc w y * |T y| ^ m * h y * Real.exp (θ * T y)
    _ ≤ 1 * |T y| ^ m * h y *
        ((Real.exp (-K * T y) + Real.exp (K * T y)) * Real.exp (-(ε * |T y|))) :=
        mul_le_mul h1_le hexp_le (Real.exp_pos _).le h0_le
    _ = (|T y| ^ m * Real.exp (-(ε * |T y|))) * B y := by dsimp [B]; ring
    _ ≤ C * B y := mul_le_mul_of_nonneg_right hpow_le
        (add_nonneg (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le)
          (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le))

private lemma expWeightedMoment_hasDerivAt {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T w : Y → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hw : IsRandomizedTest w) {K K' : ℝ} (hKK' : K' < K)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T) (m : ℕ) (hm : m ≤ 1)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (-K') K') :
    HasDerivAt (expWeightedMoment μ h T w m) (expWeightedMoment μ h T w (m + 1) θ₀) θ₀ := by
  have hε : 0 < K - K' := sub_pos.mpr hKK'
  let ε : ℝ := K - K'
  have hε_ne : ε ≠ 0 := hε.ne'
  let r : ℝ := min (θ₀ - (-K')) (K' - θ₀)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr hθ₀.1) (sub_pos.mpr hθ₀.2)
  have hball_sub : Metric.ball θ₀ r ⊆ Ioo (-K') K' := fun θ hθ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
    exact ⟨by linarith [hθ.1, min_le_left (θ₀ - (-K')) (K' - θ₀)],
      by linarith [hθ.2, min_le_right (θ₀ - (-K')) (K' - θ₀)]⟩
  let B : Y → ℝ := fun y ↦ h y * Real.exp (-K * T y) + h y * Real.exp (K * T y)
  have hB_int : Integrable B μ :=
    (mem_expFamilyDomain_iff.mp (hDom (left_mem_Icc.mpr (by
      have : -K' < K' := hθ₀.1.trans hθ₀.2; linarith)))).add
      (mem_expFamilyDomain_iff.mp (hDom (right_mem_Icc.mpr (by
        have : -K' < K' := hθ₀.1.trans hθ₀.2; linarith))))
  let C : ℝ := if m + 1 = 0 then 1 else if m + 1 = 1 then ε⁻¹ else 4 / ε ^ 2
  let F : ℝ → Y → ℝ := fun θ y ↦ w y * T y ^ m * h y * Real.exp (θ * T y)
  let F' : ℝ → Y → ℝ := fun θ y ↦ w y * T y ^ (m + 1) * h y * Real.exp (θ * T y)
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) μ :=
    Filter.Eventually.of_forall fun θ ↦
      (((hw.measurable.mul (hT_meas.pow_const m)).mul hh_meas).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))).aestronglyMeasurable
  have hF_int : Integrable (F θ₀) μ :=
    expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hw hKK' hDom m (by omega) hθ₀
  have hF'_meas : AEStronglyMeasurable (F' θ₀) μ :=
    (((hw.measurable.mul (hT_meas.pow_const (m + 1))).mul hh_meas).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))).aestronglyMeasurable
  have hF'_bound : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ y‖ ≤ C * B y := by
    refine Filter.Eventually.of_forall fun y θ hθ ↦ ?_
    have hθ_mem := hball_sub hθ
    have hK_nn : 0 ≤ K := by have : -K' < K' := hθ₀.1.trans hθ₀.2; linarith
    have hθ_abs : |θ| ≤ K' := abs_le.mpr ⟨by linarith [hθ_mem.1], hθ_mem.2.le⟩
    have hθT_le : θ * T y ≤ K * |T y| - ε * |T y| := by
      have h1 : θ * T y ≤ |θ| * |T y| := (le_abs_self _).trans (abs_mul θ (T y)).le
      have h2 : |θ| * |T y| ≤ K' * |T y| := mul_le_mul_of_nonneg_right hθ_abs (abs_nonneg _)
      linarith [show K' * |T y| = K * |T y| - ε * |T y| by dsimp [ε]; ring]
    have hexp_K : Real.exp (K * |T y|) ≤ Real.exp (-K * T y) + Real.exp (K * T y) := by
      rcases le_or_gt 0 (T y) with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-K * T y)]
      · rw [abs_of_neg ht, show K * -T y = -K * T y by ring]; linarith [Real.exp_pos (K * T y)]
    have hexp_le : Real.exp (θ * T y) ≤
        (Real.exp (-K * T y) + Real.exp (K * T y)) * Real.exp (-(ε * |T y|)) := by
      have h1 : Real.exp (θ * T y) ≤ Real.exp (K * |T y| - ε * |T y|) := Real.exp_le_exp.mpr hθT_le
      rw [sub_eq_add_neg, Real.exp_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hexp_K (Real.exp_pos _).le)
    have hu_nn : 0 ≤ ε * |T y| := mul_nonneg hε.le (abs_nonneg _)
    have hpow_le : |T y| ^ (m + 1) * Real.exp (-(ε * |T y|)) ≤ C := by
      have hm1 : m = 0 ∨ m = 1 := by omega
      rcases hm1 with rfl | rfl
      · have hC1 : C = ε⁻¹ := by simp [C]
        rw [hC1, pow_one]
        have h1 : ε * |T y| ≤ Real.exp (ε * |T y|) := by
          linarith [Real.add_one_le_exp (ε * |T y|)]
        have h2 : ε * |T y| * Real.exp (-(ε * |T y|)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact h1
        calc |T y| * Real.exp (-(ε * |T y|))
          _ = ε⁻¹ * (ε * |T y| * Real.exp (-(ε * |T y|))) := by
              rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hε_ne, one_mul]
          _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
          _ = ε⁻¹ := mul_one _
      · have hC2 : C = 4 / ε ^ 2 := by simp [C]
        rw [hC2]
        have h1 : (ε * |T y|) / 2 ≤ Real.exp ((ε * |T y|) / 2) := by
          linarith [Real.add_one_le_exp ((ε * |T y|) / 2)]
        have h2 : ((ε * |T y|) / 2) ^ 2 ≤ Real.exp (ε * |T y|) := by
          calc ((ε * |T y|) / 2) ^ 2
            _ ≤ (Real.exp ((ε * |T y|) / 2)) ^ 2 := sq_le_sq' (by linarith) h1
            _ = Real.exp (ε * |T y|) := by rw [sq, ← Real.exp_add]; congr 1; ring
        have h3 : ((ε * |T y|) / 2) ^ 2 * Real.exp (-(ε * |T y|)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact h2
        have hcancel : (4 / ε ^ 2) * ((ε * |T y|) / 2) ^ 2 = |T y| ^ 2 := by
          field_simp [hε_ne]; ring
        calc |T y| ^ 2 * Real.exp (-(ε * |T y|))
          _ = (4 / ε ^ 2) * (((ε * |T y|) / 2) ^ 2 * Real.exp (-(ε * |T y|))) := by
              rw [← mul_assoc, hcancel]
          _ ≤ (4 / ε ^ 2) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 4 / ε ^ 2 := mul_one _
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw.nonneg y), abs_pow,
      abs_of_nonneg (hh_nonneg y), abs_of_nonneg (Real.exp_pos _).le]
    have h1_le : w y * |T y| ^ (m + 1) * h y ≤ 1 * |T y| ^ (m + 1) * h y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hw.le_one y) (pow_nonneg (abs_nonneg _) _)) (hh_nonneg y)
    have h0_le : 0 ≤ 1 * |T y| ^ (m + 1) * h y :=
      mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (abs_nonneg _) _)) (hh_nonneg y)
    calc w y * |T y| ^ (m + 1) * h y * Real.exp (θ * T y)
      _ ≤ 1 * |T y| ^ (m + 1) * h y *
          ((Real.exp (-K * T y) + Real.exp (K * T y)) * Real.exp (-(ε * |T y|))) :=
          mul_le_mul h1_le hexp_le (Real.exp_pos _).le h0_le
      _ = (|T y| ^ (m + 1) * Real.exp (-(ε * |T y|))) * B y := by dsimp [B]; ring
      _ ≤ C * B y := mul_le_mul_of_nonneg_right hpow_le
          (add_nonneg (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le)
            (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le))
  have hF'_deriv : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball θ₀ r,
      HasDerivAt (fun t ↦ F t y) (F' θ y) θ := Filter.Eventually.of_forall fun y θ _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * T y)) (T y * Real.exp (θ * T y)) θ := by
      simpa [mul_comm (T y)] using ((hasDerivAt_id θ).mul_const (T y)).exp
    convert hexp.const_mul (w y * T y ^ m * h y) using 1
    dsimp only [F', pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds θ₀ hr_pos) hF_meas hF_int hF'_meas hF'_bound
    (hB_int.const_mul C) hF'_deriv).2

private lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {θ₀ d₂ : ℝ}
    (hmax : IsLocalMax f θ₀)
    (hdiff : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ f θ)
    (hd2 : HasDerivAt (deriv f) d₂ θ₀) :
    d₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd1 : deriv f θ₀ = 0 := hmax.deriv_eq_zero
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd2.hasDerivWithinAt (s := Ioi θ₀))
  have hset : Ioi θ₀ \ {θ₀} = Ioi θ₀ := by ext t; simp
  rw [hset] at hslope
  have h_ev_pos : ∀ᶠ t in 𝓝[>] θ₀, 0 < deriv f t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht_gt
    have hgt : 0 < t - θ₀ := sub_pos.mpr ht_gt
    rw [slope_def_field, hd1, sub_zero, div_pos_iff_of_pos_right hgt] at ht
    exact ht
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hmax
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hdiff
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_ev_pos)
  set r : ℝ := min (min r₁ r₂) r₃
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  set t₁ : ℝ := θ₀ + r / 2
  have ht₁_gt : θ₀ < t₁ := by dsimp [t₁]; linarith
  have ht₁_ball : ∀ x ∈ Icc θ₀ t₁, dist x θ₀ < min r₁ r₂ := fun x hx ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    dsimp [t₁] at hx
    have h1 : x - θ₀ ≤ r / 2 := by linarith [hx.2]
    have hr_le₁ : r ≤ min r₁ r₂ := min_le_left _ _
    exact h1.trans_lt (by linarith [hr_pos, hr_le₁])
  have h_mvt : ∃ c ∈ Ioo θ₀ t₁, deriv f c = (f t₁ - f θ₀) / (t₁ - θ₀) :=
    exists_deriv_eq_slope f ht₁_gt
      (fun x hx ↦ (hr₂ (lt_of_lt_of_le (ht₁_ball x hx) (min_le_right r₁ r₂))).continuousAt
        |>.continuousWithinAt)
      (fun x hx ↦ (hr₂ (lt_of_lt_of_le (ht₁_ball x (Ioo_subset_Icc_self hx))
        (min_le_right r₁ r₂))).differentiableWithinAt)
  obtain ⟨c, hc_mem, hc_eq⟩ := h_mvt
  have hc_pos : 0 < deriv f c := hr₃ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    dsimp [t₁] at hc_mem
    have h1 : c - θ₀ < r / 2 := by linarith [hc_mem.2]
    have hr_le₂ : r ≤ r₃ := min_le_right _ _
    exact h1.trans_le (by linarith [hr_pos, hr_le₂])) hc_mem.1
  have hft_le : f t₁ ≤ f θ₀ := hr₁ (lt_of_lt_of_le (ht₁_ball t₁ ⟨ht₁_gt.le, le_rfl⟩)
    (min_le_left r₁ r₂))
  have hslope_le : (f t₁ - f θ₀) / (t₁ - θ₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft_le) (sub_pos.mpr ht₁_gt).le
  linarith

private lemma expMomentProb_eq {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T w : Y → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hw : IsRandomizedTest w) {K K' : ℝ} (hKK' : K' < K)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (-K') K')
    (hZ0_pos : 0 < expWeightedMoment μ h T w 0 θ₀) :
    let Z₀ : ℝ := expWeightedMoment μ h T w 0 θ₀
    let f_w : Y → ℝ := fun y ↦ w y * h y * Real.exp (θ₀ * T y) / Z₀
    let P_w : Measure Y := μ.withDensity (fun y ↦ ENNReal.ofReal (f_w y))
    IsProbabilityMeasure P_w ∧
      MemLp T 2 P_w ∧
      (∀ s : Set Y, MeasurableSet s → P_w s = 0 →
        ∀ᵐ y ∂μ, y ∈ s → w y * h y = 0) ∧
      ∫ y, T y ∂P_w = expWeightedMoment μ h T w 1 θ₀ / Z₀ ∧
      variance T P_w =
        (expWeightedMoment μ h T w 2 θ₀ * Z₀ - (expWeightedMoment μ h T w 1 θ₀) ^ 2) / Z₀ ^ 2 := by
  intro Z₀ f_w P_w
  have hf_meas : Measurable f_w :=
    (((hw.measurable.mul hh_meas).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))).div_const Z₀)
  have hf_nn : ∀ y, 0 ≤ f_w y := fun y ↦
    div_nonneg (mul_nonneg (mul_nonneg (hw.nonneg y) (hh_nonneg y)) (Real.exp_pos _).le) hZ0_pos.le
  have hI0 := expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hw hKK' hDom 0 (by omega) hθ₀
  have hI1 := expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hw hKK' hDom 1 (by omega) hθ₀
  have hI2 := expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hw hKK' hDom 2 (by omega) hθ₀
  have hf_int : Integrable f_w μ := by
    have heq : f_w = fun y ↦ (Z₀⁻¹) * (w y * T y ^ 0 * h y * Real.exp (θ₀ * T y)) := by
      ext y; dsimp [f_w]; ring
    rw [heq]; exact hI0.const_mul _
  have hf_one : ∫ y, f_w y ∂μ = 1 := by
    have heq : f_w = fun y ↦ (Z₀⁻¹) * (w y * T y ^ 0 * h y * Real.exp (θ₀ * T y)) := by
      ext y; dsimp [f_w]; ring
    rw [heq, integral_const_mul,
      show (∫ y, w y * T y ^ 0 * h y * Real.exp (θ₀ * T y) ∂μ) = Z₀ from rfl,
      inv_mul_cancel₀ hZ0_pos.ne']
  have hProb : IsProbabilityMeasure P_w := by
    rw [isProbabilityMeasure_iff]
    change (μ.withDensity (fun y ↦ ENNReal.ofReal (f_w y))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn),
      hf_one, ENNReal.ofReal_one]
  have hT_int_w : Integrable T P_w := by
    rw [integrable_withDensity_iff hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun y ↦ T y * (ENNReal.ofReal (f_w y)).toReal) =
        fun y ↦ Z₀⁻¹ * (w y * T y ^ 1 * h y * Real.exp (θ₀ * T y)) := by
      ext y
      rw [ENNReal.toReal_ofReal (hf_nn y)]
      dsimp [f_w]; ring
    rw [heq]; exact hI1.const_mul _
  have hT2_int_w : Integrable (fun y ↦ T y ^ 2) P_w := by
    rw [integrable_withDensity_iff hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun y ↦ T y ^ 2 * (ENNReal.ofReal (f_w y)).toReal) =
        fun y ↦ Z₀⁻¹ * (w y * T y ^ 2 * h y * Real.exp (θ₀ * T y)) := by
      ext y
      rw [ENNReal.toReal_ofReal (hf_nn y)]
      dsimp [f_w]; ring
    rw [heq]; exact hI2.const_mul _
  have hLp : MemLp T 2 P_w :=
    (memLp_two_iff_integrable_sq hT_meas.aestronglyMeasurable).mpr hT2_int_w
  have hMean : ∫ y, T y ∂P_w = expWeightedMoment μ h T w 1 θ₀ / Z₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun y ↦ (ENNReal.ofReal (f_w y)).toReal • T y) =
        fun y ↦ Z₀⁻¹ * (w y * T y ^ 1 * h y * Real.exp (θ₀ * T y)) := by
      ext y
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn y)]
      dsimp [f_w]; ring
    rw [heq, integral_const_mul]
    exact (div_eq_inv_mul _ _).symm
  have hVar : variance T P_w =
      (expWeightedMoment μ h T w 2 θ₀ * Z₀ - (expWeightedMoment μ h T w 1 θ₀) ^ 2) / Z₀ ^ 2 := by
    rw [variance_eq_sub hLp, hMean]
    have hSq : ∫ y, (T ^ 2) y ∂P_w = expWeightedMoment μ h T w 2 θ₀ / Z₀ := by
      rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq : (fun y ↦ (ENNReal.ofReal (f_w y)).toReal • (T ^ 2) y) =
          fun y ↦ Z₀⁻¹ * (w y * T y ^ 2 * h y * Real.exp (θ₀ * T y)) := by
        ext y
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn y)]
        dsimp [f_w, Pi.pow_apply]; ring
      rw [heq, integral_const_mul]
      exact (div_eq_inv_mul _ _).symm
    rw [hSq]
    field_simp [hZ0_pos.ne']
  have hNull : ∀ s : Set Y, MeasurableSet s → P_w s = 0 → ∀ᵐ y ∂μ, y ∈ s → w y * h y = 0 := by
    intro s hs hs0
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hf_meas.ennreal_ofReal.aemeasurable.restrict]
      at hs0
    have hs0' : ∀ᵐ y ∂μ.restrict s, ENNReal.ofReal (f_w y) = 0 := hs0
    rw [ae_restrict_iff' hs] at hs0'
    filter_upwards [hs0'] with y hy hys
    have h0 : f_w y = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hy hys)) (hf_nn y)
    dsimp [f_w] at h0
    have hnum0 : w y * h y * Real.exp (θ₀ * T y) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right hZ0_pos.ne'
    exact (mul_eq_zero.mp hnum0).resolve_right (Real.exp_pos _).ne'
  exact ⟨hProb, hLp, hNull, hMean, hVar⟩

private lemma powerFun_const_of_T_ae_const {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K : ℝ} (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T)
    {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    {c θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (-K) K)
    (hae : ∀ᵐ y ∂μ, T y ≠ c → h y = 0)
    {θ : ℝ} (hθ : θ ∈ Icc (-K) K) :
    powerFun μ (expFamilyDensity μ h T) δ θ =
      powerFun μ (expFamilyDensity μ h T) δ θ₀ := by
  let Kplus : ℝ → ℝ := fun η ↦ ∫ y, δ y * h y * Real.exp (η * T y) ∂μ
  let Kminus : ℝ → ℝ := fun η ↦ ∫ y, (1 - δ y) * h y * Real.exp (η * T y) ∂μ
  have hint_pos : ∀ η ∈ Icc (-K) K,
      Integrable (fun y ↦ δ y * h y * Real.exp (η * T y)) μ := fun η hη ↦ by
    have heq : (fun y ↦ δ y * h y * Real.exp (η * T y)) =
        fun y ↦ δ y * (h y * Real.exp (η * T y)) := by ext y; ring
    rw [heq]
    exact (mem_expFamilyDomain_iff.mp (hDom hη)).bdd_mul hδ.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hδ.nonneg y)]; exact hδ.le_one y)
  have hint_neg : ∀ η ∈ Icc (-K) K,
      Integrable (fun y ↦ (1 - δ y) * h y * Real.exp (η * T y)) μ := fun η hη ↦ by
    have heq : (fun y ↦ (1 - δ y) * h y * Real.exp (η * T y)) =
        fun y ↦ (1 - δ y) * (h y * Real.exp (η * T y)) := by ext y; ring
    rw [heq]
    exact (mem_expFamilyDomain_iff.mp (hDom hη)).bdd_mul
      (measurable_const.sub hδ.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hδ.le_one y))]
        exact sub_le_self 1 (hδ.nonneg y))
  have hp_eq : ∀ η ∈ Icc (-K) K,
      powerFun μ (expFamilyDensity μ h T) δ η = Kplus η / (Kplus η + Kminus η) := by
    intro η hη
    have hsum : Kplus η + Kminus η = ∫ y, h y * Real.exp (η * T y) ∂μ := by
      rw [← integral_add (hint_pos η hη) (hint_neg η hη)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
    have hinv : 0 < ∫ y, h y * Real.exp (η * T y) ∂μ := by
      have hc := expFamilyNormConst_pos hh_nonneg hh_pos (hDom hη)
      rwa [expFamilyNormConst_apply, inv_pos] at hc
    rw [powerFun_apply, hsum]
    have heq : (fun y ↦ δ y * expFamilyDensity μ h T η y) =
        fun y ↦ expFamilyNormConst μ h T η * (δ y * h y * Real.exp (η * T y)) := by
      ext y; simp [expFamilyDensity_apply]; ring
    rw [heq, integral_const_mul, expFamilyNormConst_apply, ← div_eq_inv_mul]
  have hexp : Real.exp (θ * c) = Real.exp ((θ - θ₀) * c) * Real.exp (θ₀ * c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hKplus_eq : Kplus θ = Real.exp ((θ - θ₀) * c) * Kplus θ₀ := by
    have heq : (fun y ↦ δ y * h y * Real.exp (θ * T y)) =ᵐ[μ]
        fun y ↦ Real.exp ((θ - θ₀) * c) * (δ y * h y * Real.exp (θ₀ * T y)) := by
      filter_upwards [hae] with y hy
      by_cases hTc : T y = c
      · rw [hTc, hexp]; ring
      · simp [hy hTc]
    rw [show Kplus θ = ∫ y, δ y * h y * Real.exp (θ * T y) ∂μ from rfl, integral_congr_ae heq,
      integral_const_mul]
  have hKminus_eq : Kminus θ = Real.exp ((θ - θ₀) * c) * Kminus θ₀ := by
    have heq : (fun y ↦ (1 - δ y) * h y * Real.exp (θ * T y)) =ᵐ[μ]
        fun y ↦ Real.exp ((θ - θ₀) * c) * ((1 - δ y) * h y * Real.exp (θ₀ * T y)) := by
      filter_upwards [hae] with y hy
      by_cases hTc : T y = c
      · rw [hTc, hexp]; ring
      · simp [hy hTc]
    rw [show Kminus θ = ∫ y, (1 - δ y) * h y * Real.exp (θ * T y) ∂μ from rfl,
      integral_congr_ae heq, integral_const_mul]
  rw [hp_eq θ hθ, hp_eq θ₀ hθ₀, hKplus_eq, hKminus_eq]
  have hexp_ne : Real.exp ((θ - θ₀) * c) ≠ 0 := (Real.exp_pos _).ne'
  rw [← mul_add, mul_div_mul_left _ _ hexp_ne]

/-- **Worst-Case Endpoint Attainment**: for any two-sided sufficient-statistic decision rule
`twoSidedStatRule T ℓ u γ` (`ℓ ≤ u`) in a single-parameter exponential family with
`[a, b] ⊂ (-K, K) ⊆ expFamilyDomain μ h T`, the supremum false-alarm probability over `[a, b]` is
attained at one of the endpoints `a` or `b`. -/
theorem powerFun_twoSidedStatRule_sup_eq_max_endpoints {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K a b : ℝ} (hmax_lt : max |a| |b| < K) (hab : a ≤ b)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T)
    {ℓ u : EReal} (hℓu : ℓ ≤ u) {γ : Y → ℝ} (hγ : IsRandomizedTest γ) :
    sSup (powerFun μ (expFamilyDensity μ h T) (twoSidedStatRule T ℓ u γ) '' Icc a b) =
      max (powerFun μ (expFamilyDensity μ h T) (twoSidedStatRule T ℓ u γ) a)
        (powerFun μ (expFamilyDensity μ h T) (twoSidedStatRule T ℓ u γ) b) := by
  let δ : Y → ℝ := twoSidedStatRule T ℓ u γ
  let p : ℝ → ℝ := powerFun μ (expFamilyDensity μ h T) δ
  have hδ : IsRandomizedTest δ := isRandomizedTest_twoSidedStatRule hT_meas ℓ u hγ
  have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
  have hb_abs : |b| < K := (le_max_right _ _).trans_lt hmax_lt
  have hK_pos : 0 < K := (abs_nonneg a).trans_lt ha_abs
  have hab_sub : Icc a b ⊆ Icc (-K) K := fun θ hθ ↦
    ⟨by linarith [(abs_lt.mp ha_abs).1, hθ.1], by linarith [(abs_lt.mp hb_abs).2, hθ.2]⟩
  let Θ := Icc (-K) K
  let f : Θ → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
  have hp_coe : ∀ θ : Θ, powerFun μ f δ θ = p (θ : ℝ) := fun θ ↦ by
    dsimp only [p]; rw [powerFun_apply, powerFun_apply]
  obtain ⟨hf, hcont⟩ := expFamily_density_tvCont_endpoint hh_meas hh_nonneg hT_meas hh_pos hDom
  have hp_bdd : BddAbove (p '' Icc a b) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hp_coe ⟨θ, hab_sub hθ⟩]
    exact hf.powerFun_le_one hδ ⟨θ, hab_sub hθ⟩
  have h_le : max (p a) (p b) ≤ sSup (p '' Icc a b) :=
    max_le (le_csSup hp_bdd (mem_image_of_mem p (left_mem_Icc.mpr hab)))
      (le_csSup hp_bdd (mem_image_of_mem p (right_mem_Icc.mpr hab)))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [Icc_self]
  refine le_antisymm ?_ h_le
  by_contra hlt_sup
  push Not at hlt_sup
  have hp_cont_Θ : Continuous (powerFun μ f δ) := hf.continuous_powerFun hcont hδ
  have hp_cont_ab : ContinuousOn p (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ι : Icc a b → Θ := fun θ ↦ ⟨θ.1, hab_sub θ.2⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have hcomp : Continuous (fun θ : Icc a b ↦ powerFun μ f δ (ι θ)) := hp_cont_Θ.comp hι
    refine hcomp.congr fun θ ↦ hp_coe (ι θ)
  obtain ⟨θBar, hθBar_mem, hθBar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hp_cont_ab
  have hsSup_eq : sSup (p '' Icc a b) = p θBar :=
    le_antisymm (csSup_le ((nonempty_Icc.mpr hab).image p) (by
      rintro _ ⟨θ, hθ, rfl⟩; exact hθBar_max hθ))
      (le_csSup hp_bdd (mem_image_of_mem p hθBar_mem))
  rw [hsSup_eq] at hlt_sup
  have hθBar_ne_a : θBar ≠ a := fun h ↦ by subst h; linarith [le_max_left (p θBar) (p b)]
  have hθBar_ne_b : θBar ≠ b := fun h ↦ by subst h; linarith [le_max_right (p a) (p θBar)]
  have hθBar_Ioo : θBar ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hθBar_mem.1 hθBar_ne_a.symm, lt_of_le_of_ne hθBar_mem.2 hθBar_ne_b⟩
  have hpa_nn : 0 ≤ p a := by
    rw [← hp_coe ⟨a, hab_sub (left_mem_Icc.mpr hab)⟩]
    exact hf.powerFun_nonneg hδ ⟨a, hab_sub (left_mem_Icc.mpr hab)⟩
  have hp_pos : 0 < p θBar := (le_trans hpa_nn (le_max_left _ _)).trans_lt hlt_sup
  have hp_lt_one : p θBar < 1 := by
    have hle1 : p θBar ≤ 1 := by
      rw [← hp_coe ⟨θBar, hab_sub hθBar_mem⟩]
      exact hf.powerFun_le_one hδ ⟨θBar, hab_sub hθBar_mem⟩
    refine lt_of_le_of_ne hle1 fun h1 ↦ ?_
    have hall1 := eq_one_of_exists_eq_one hf hcont
      (mem_powerSet_iff.mpr ⟨δ, hδ, rfl⟩) (θ' := ⟨θBar, hab_sub hθBar_mem⟩)
      ((hp_coe ⟨θBar, hab_sub hθBar_mem⟩).trans h1)
    have ha1 : p a = 1 :=
      (hp_coe ⟨a, hab_sub (left_mem_Icc.mpr hab)⟩).symm.trans
        (hall1 ⟨a, hab_sub (left_mem_Icc.mpr hab)⟩)
    linarith [le_max_left (p a) (p b), h1]
  set K' : ℝ := (max |a| |b| + K) / 2
  have hmax_K' : max |a| |b| < K' := by dsimp [K']; linarith
  have hK'_K : K' < K := by dsimp [K']; linarith
  have h_Iab_Ioo : Icc a b ⊆ Ioo (-K') K' := fun θ hθ ↦ by
    have ha_K' : |a| < K' := (le_max_left _ _).trans_lt hmax_K'
    have hb_K' : |b| < K' := (le_max_right _ _).trans_lt hmax_K'
    exact ⟨by linarith [(abs_lt.mp ha_K').1, hθ.1], by linarith [(abs_lt.mp hb_K').2, hθ.2]⟩
  have hθBar_K' : θBar ∈ Ioo (-K') K' := h_Iab_Ioo hθBar_mem
  let wPlus : Y → ℝ := δ
  let wMinus : Y → ℝ := fun y ↦ 1 - δ y
  have hwMinus : IsRandomizedTest wMinus := by
    rw [isRandomizedTest_iff]
    exact ⟨measurable_const.sub hδ.measurable, fun y ↦
      ⟨sub_nonneg.mpr (hδ.le_one y), by linarith [hδ.nonneg y]⟩⟩
  let Kplus : ℝ → ℝ := expWeightedMoment μ h T wPlus 0
  let Kminus : ℝ → ℝ := expWeightedMoment μ h T wMinus 0
  have hint_wPlus : ∀ θ ∈ Ioo (-K') K',
      Integrable (fun y ↦ wPlus y * h y * Real.exp (θ * T y)) μ := fun θ hθ ↦ by
    simpa [pow_zero, mul_one] using
      expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hδ hK'_K hDom 0 (by omega) hθ
  have hint_wMinus : ∀ θ ∈ Ioo (-K') K',
      Integrable (fun y ↦ wMinus y * h y * Real.exp (θ * T y)) μ := fun θ hθ ↦ by
    simpa [pow_zero, mul_one] using
      expWeightedMoment_integrable hh_meas hh_nonneg hT_meas hwMinus hK'_K hDom 0 (by omega) hθ
  have hp_frac : ∀ θ ∈ Ioo (-K') K', p θ = Kplus θ / (Kplus θ + Kminus θ) ∧
      0 < Kplus θ + Kminus θ := by
    intro θ hθ
    have hθ_K : θ ∈ Icc (-K) K := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hsum : Kplus θ + Kminus θ = ∫ y, h y * Real.exp (θ * T y) ∂μ := by
      dsimp only [Kplus, Kminus, expWeightedMoment]
      simp only [pow_zero, mul_one]
      rw [← integral_add (hint_wPlus θ hθ) (hint_wMinus θ hθ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [wPlus, wMinus]; ring)
    have hsum_pos : 0 < Kplus θ + Kminus θ := by
      rw [hsum]
      have hc := expFamilyNormConst_pos hh_nonneg hh_pos (hDom hθ_K)
      rwa [expFamilyNormConst_apply, inv_pos] at hc
    refine ⟨?_, hsum_pos⟩
    rw [hsum, show p θ = powerFun μ (expFamilyDensity μ h T) δ θ from rfl, powerFun_apply]
    have heq : (fun y ↦ δ y * expFamilyDensity μ h T θ y) =
        fun y ↦ expFamilyNormConst μ h T θ * (wPlus y * T y ^ 0 * h y * Real.exp (θ * T y)) := by
      ext y; simp [expFamilyDensity_apply, wPlus]; ring
    rw [heq, integral_const_mul, expFamilyNormConst_apply, ← div_eq_inv_mul]
    rfl
  have hKplus_nn : ∀ θ ∈ Ioo (-K') K', 0 ≤ Kplus θ := fun θ _ ↦
    integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (mul_nonneg (hδ.nonneg y) (by positivity))
      (hh_nonneg y)) (Real.exp_pos _).le
  have hKminus_nn : ∀ θ ∈ Ioo (-K') K', 0 ≤ Kminus θ := fun θ _ ↦
    integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (mul_nonneg (hwMinus.nonneg y) (by positivity))
      (hh_nonneg y)) (Real.exp_pos _).le
  have hKp_pos : 0 < Kplus θBar := by
    obtain ⟨hp_eq, hsum_pos⟩ := hp_frac θBar hθBar_K'
    rw [hp_eq] at hp_pos
    exact (div_pos_iff_of_pos_right hsum_pos).mp hp_pos
  have hKm_pos : 0 < Kminus θBar := by
    obtain ⟨hp_eq, hsum_pos⟩ := hp_frac θBar hθBar_K'
    have h1m : 1 - p θBar = Kminus θBar / (Kplus θBar + Kminus θBar) := by
      rw [hp_eq, one_sub_div hsum_pos.ne']; ring
    have h1m_pos : 0 < 1 - p θBar := sub_pos.mpr hp_lt_one
    rw [h1m, div_pos_iff_of_pos_right hsum_pos] at h1m_pos
    exact h1m_pos
  have hKp_deriv : ∀ θ ∈ Ioo (-K') K',
      HasDerivAt Kplus (expWeightedMoment μ h T wPlus 1 θ) θ := fun θ hθ ↦
    expWeightedMoment_hasDerivAt hh_meas hh_nonneg hT_meas hδ hK'_K hDom 0 (by omega) hθ
  have hKm_deriv : ∀ θ ∈ Ioo (-K') K',
      HasDerivAt Kminus (expWeightedMoment μ h T wMinus 1 θ) θ := fun θ hθ ↦
    expWeightedMoment_hasDerivAt hh_meas hh_nonneg hT_meas hwMinus hK'_K hDom 0 (by omega) hθ
  have hKp_cont : ContinuousAt Kplus θBar := (hKp_deriv θBar hθBar_K').continuousAt
  have hKm_cont : ContinuousAt Kminus θBar := (hKm_deriv θBar hθBar_K').continuousAt
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp
    ((hKp_cont.eventually (Ioi_mem_nhds hKp_pos)).and
      ((hKm_cont.eventually (Ioi_mem_nhds hKm_pos)).and
        (isOpen_Ioo.mem_nhds hθBar_Ioo)))
  let L : ℝ → ℝ := fun θ ↦ Real.log (Kplus θ) - Real.log (Kminus θ)
  have hL_max : IsLocalMax L θBar := by
    rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
    refine ⟨Metric.ball θBar r₀, Metric.ball_mem_nhds θBar hr₀_pos, fun θ hθ ↦ ?_⟩
    obtain ⟨hKpθ, hKmθ, hθ_Ioo⟩ := hr₀ hθ
    have hθ_K' : θ ∈ Ioo (-K') K' := h_Iab_Ioo (Ioo_subset_Icc_self hθ_Ioo)
    have hθ_p : p θ ≤ p θBar := hθBar_max (Ioo_subset_Icc_self hθ_Ioo)
    have hpθ_eq := (hp_frac θ hθ_K').1
    have hsumθ := (hp_frac θ hθ_K').2
    have hpBar_eq := (hp_frac θBar hθBar_K').1
    have hsumBar := (hp_frac θBar hθBar_K').2
    have hratio : Kplus θ / Kminus θ ≤ Kplus θBar / Kminus θBar := by
      rw [div_le_div_iff₀ hKmθ hKm_pos]
      rw [hpθ_eq, hpBar_eq, div_le_div_iff₀ hsumθ hsumBar] at hθ_p
      linarith
    have hlog := Real.log_le_log (div_pos hKpθ hKmθ) hratio
    rwa [Real.log_div hKpθ.ne' hKmθ.ne', Real.log_div hKp_pos.ne' hKm_pos.ne'] at hlog
  have hL_deriv1 : ∀ θ ∈ Metric.ball θBar r₀,
      HasDerivAt L (expWeightedMoment μ h T wPlus 1 θ / Kplus θ -
        expWeightedMoment μ h T wMinus 1 θ / Kminus θ) θ := fun θ hθ ↦ by
    obtain ⟨hKpθ, hKmθ, hθ_Ioo⟩ := hr₀ hθ
    have hθ_K' : θ ∈ Ioo (-K') K' := h_Iab_Ioo (Ioo_subset_Icc_self hθ_Ioo)
    exact ((hKp_deriv θ hθ_K').log hKpθ.ne').sub ((hKm_deriv θ hθ_K').log hKmθ.ne')
  have hL_diff : ∀ᶠ θ in 𝓝 θBar, DifferentiableAt ℝ L θ := by
    filter_upwards [Metric.ball_mem_nhds θBar hr₀_pos] with θ hθ
    exact (hL_deriv1 θ hθ).differentiableAt
  let d₁ : ℝ → ℝ := fun θ ↦
    expWeightedMoment μ h T wPlus 1 θ / Kplus θ -
      expWeightedMoment μ h T wMinus 1 θ / Kminus θ
  have hL_deriv_eq : EqOn (deriv L) d₁ (Metric.ball θBar r₀) := fun θ hθ ↦
    (hL_deriv1 θ hθ).deriv
  have hd1_deriv : HasDerivAt d₁
      ((expWeightedMoment μ h T wPlus 2 θBar * Kplus θBar -
          (expWeightedMoment μ h T wPlus 1 θBar) ^ 2) / (Kplus θBar) ^ 2 -
        (expWeightedMoment μ h T wMinus 2 θBar * Kminus θBar -
          (expWeightedMoment μ h T wMinus 1 θBar) ^ 2) / (Kminus θBar) ^ 2) θBar := by
    have hd_p1 := expWeightedMoment_hasDerivAt hh_meas hh_nonneg hT_meas hδ hK'_K hDom 1
      (by omega) hθBar_K'
    have hd_m1 := expWeightedMoment_hasDerivAt hh_meas hh_nonneg hT_meas hwMinus hK'_K hDom 1
      (by omega) hθBar_K'
    have hd_p0 := hKp_deriv θBar hθBar_K'
    have hd_m0 := hKm_deriv θBar hθBar_K'
    convert (hd_p1.div hd_p0 hKp_pos.ne').sub (hd_m1.div hd_m0 hKm_pos.ne') using 1
    dsimp only [wPlus]
    simp only [show (1 + 1 : ℕ) = 2 from rfl]
    ring
  have hderiv_L_d2 : HasDerivAt (deriv L)
      ((expWeightedMoment μ h T wPlus 2 θBar * Kplus θBar -
          (expWeightedMoment μ h T wPlus 1 θBar) ^ 2) / (Kplus θBar) ^ 2 -
        (expWeightedMoment μ h T wMinus 2 θBar * Kminus θBar -
          (expWeightedMoment μ h T wMinus 1 θBar) ^ 2) / (Kminus θBar) ^ 2) θBar :=
    hd1_deriv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Metric.ball_mem_nhds θBar hr₀_pos) hL_deriv_eq)
  have hL'_zero : d₁ θBar = 0 := by
    dsimp only [d₁]
    rw [← (hL_deriv1 θBar (Metric.mem_ball_self hr₀_pos)).deriv]
    exact hL_max.deriv_eq_zero
  have hL''_nonpos :
      (expWeightedMoment μ h T wPlus 2 θBar * Kplus θBar -
          (expWeightedMoment μ h T wPlus 1 θBar) ^ 2) / (Kplus θBar) ^ 2 -
        (expWeightedMoment μ h T wMinus 2 θBar * Kminus θBar -
          (expWeightedMoment μ h T wMinus 1 θBar) ^ 2) / (Kminus θBar) ^ 2 ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax hL_max hL_diff hderiv_L_d2
  obtain ⟨hP_prob, hP_lp, hP_null, hP_mean, hP_var⟩ :=
    expMomentProb_eq hh_meas hh_nonneg hT_meas hδ hK'_K hDom hθBar_K' hKp_pos
  obtain ⟨hM_prob, hM_lp, hM_null, hM_mean, hM_var⟩ :=
    expMomentProb_eq hh_meas hh_nonneg hT_meas hwMinus hK'_K hDom hθBar_K' hKm_pos
  let Pplus : Measure Y :=
    μ.withDensity (fun y ↦ ENNReal.ofReal (wPlus y * h y * Real.exp (θBar * T y) / Kplus θBar))
  let Pminus : Measure Y :=
    μ.withDensity (fun y ↦ ENNReal.ofReal (wMinus y * h y * Real.exp (θBar * T y) / Kminus θBar))
  have hP_dens_meas : Measurable
      (fun y ↦ ENNReal.ofReal (wPlus y * h y * Real.exp (θBar * T y) / Kplus θBar)) :=
    ((Measurable.mul (Measurable.mul hδ.measurable hh_meas)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))).div_const
      (Kplus θBar)).ennreal_ofReal
  have hM_dens_meas : Measurable
      (fun y ↦ ENNReal.ofReal (wMinus y * h y * Real.exp (θBar * T y) / Kminus θBar)) :=
    ((Measurable.mul (Measurable.mul hwMinus.measurable hh_meas)
      (Real.continuous_exp.measurable.comp (measurable_const.mul hT_meas))).div_const
      (Kminus θBar)).ennreal_ofReal
  have hmean_eq : ∫ y, T y ∂Pplus = ∫ y, T y ∂Pminus := by
    rw [hP_mean, hM_mean]
    exact sub_eq_zero.mp hL'_zero
  have hvar_le : variance T Pplus ≤ variance T Pminus := by
    rw [hP_var, hM_var]
    linarith
  have h_ae_const_contra : ∀ c : ℝ, (∀ᵐ y ∂μ, T y ≠ c → h y = 0) → False := by
    intro c hc
    have hpa : p a = p θBar := powerFun_const_of_T_ae_const hh_nonneg hh_pos hDom hδ
      (hab_sub hθBar_mem) hc (hab_sub (left_mem_Icc.mpr hab))
    linarith [le_max_left (p a) (p b), hpa]
  have h_ae_pair_null : ∀ {s : Set Y}, MeasurableSet s →
      Pplus s = 0 → Pminus s = 0 → ∀ᵐ y ∂μ, y ∈ s → h y = 0 := by
    intro s hs hp0 hm0
    filter_upwards [hP_null s hs hp0, hM_null s hs hm0] with y hyp hym hys
    have h1 := hyp hys
    have h2 := hym hys
    dsimp [wPlus, wMinus] at h1 h2
    linarith
  induction ℓ using EReal.rec with
  | top =>
    have hu_top : u = ⊤ := top_unique hℓu
    have hδ1 : ∀ y, δ y = 1 := fun y ↦ by
      simp [δ, twoSidedStatRule_apply, hu_top]
    have hp1 : p θBar = 1 := by
      have heq : (fun y ↦ δ y * expFamilyDensity μ h T θBar y) =
          expFamilyDensity μ h T θBar := by ext y; simp [hδ1 y]
      rw [show p θBar = powerFun μ (expFamilyDensity μ h T) δ θBar from rfl, powerFun_apply, heq]
      exact integral_expFamilyDensity hh_nonneg hh_pos (hDom (hab_sub hθBar_mem))
    linarith [hp_lt_one]
  | bot =>
    induction u using EReal.rec with
    | bot =>
      have hδ1 : ∀ y, δ y = 1 := fun y ↦ by
        simp [δ, twoSidedStatRule_apply]
      have hp1 : p θBar = 1 := by
        have heq : (fun y ↦ δ y * expFamilyDensity μ h T θBar y) =
            expFamilyDensity μ h T θBar := by ext y; simp [hδ1 y]
        rw [show p θBar = powerFun μ (expFamilyDensity μ h T) δ θBar from rfl, powerFun_apply, heq]
        exact integral_expFamilyDensity hh_nonneg hh_pos (hDom (hab_sub hθBar_mem))
      linarith [hp_lt_one]
    | top =>
      have hδ0 : ∀ y, δ y = 0 := fun y ↦ by
        simp [δ, twoSidedStatRule_apply]
      have hp0 : p θBar = 0 := by
        rw [show p θBar = powerFun μ (expFamilyDensity μ h T) δ θBar from rfl, powerFun_apply]
        simp [hδ0]
      linarith [hp_pos]
    | coe u₀ =>
      have hP_ge : ∀ᵐ y ∂Pplus, u₀ ≤ T y := by
        have hs : Pplus {y | T y < u₀} = 0 := by
          dsimp only [Pplus]
          rw [show {y | T y < u₀} = T ⁻¹' Iio u₀ from rfl,
            withDensity_apply _ (hT_meas measurableSet_Iio),
            lintegral_eq_zero_iff' hP_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' (hT_meas measurableSet_Iio)).mpr
            (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hy' : T y < u₀ := hy
          have hδy : δ y = 0 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply,
              ite_eq_right (by push Not; exact ⟨EReal.coe_le_coe_iff.mpr hy'.le, bot_le⟩),
              ite_eq_right (by
                push Not; exact ⟨EReal.coe_ne_bot _, EReal.coe_injective.ne hy'.ne⟩)]
          simp [wPlus, hδy]
        exact ae_iff.mpr (by simpa only [not_le] using hs)
      have hM_le : ∀ᵐ y ∂Pminus, T y ≤ u₀ := by
        have hs : Pminus {y | u₀ < T y} = 0 := by
          dsimp only [Pminus]
          rw [show {y | u₀ < T y} = T ⁻¹' Ioi u₀ from rfl,
            withDensity_apply _ (hT_meas measurableSet_Ioi),
            lintegral_eq_zero_iff' hM_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' (hT_meas measurableSet_Ioi)).mpr
            (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hy' : u₀ < T y := hy
          have hδy : δ y = 1 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply, ite_eq_left (Or.inl (by simp [hy']))]
          simp [wMinus, hδy]
        exact ae_iff.mpr (by simpa only [not_le] using hs)
      have hT_int_P : Integrable T Pplus := hP_lp.integrable one_le_two
      have hT_int_M : Integrable T Pminus := hM_lp.integrable one_le_two
      have h_ge_u0 : u₀ ≤ ∫ y, T y ∂Pplus := by
        simpa using integral_mono_ae (integrable_const u₀) hT_int_P hP_ge
      have h_le_u0 : ∫ y, T y ∂Pminus ≤ u₀ := by
        simpa using integral_mono_ae hT_int_M (integrable_const u₀) hM_le
      have hmean_u0 : ∫ y, T y ∂Pplus = u₀ := le_antisymm (hmean_eq ▸ h_le_u0) h_ge_u0
      have hP_ae_eq : ∀ᵐ y ∂Pplus, T y = u₀ := by
        have h0 : ∫ y, (T y - u₀) ∂Pplus = 0 := by
          rw [integral_sub hT_int_P (integrable_const u₀), integral_const, probReal_univ,
            smul_eq_mul, one_mul, hmean_u0, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (hP_ge.mono fun _ h ↦ sub_nonneg.mpr h) (hT_int_P.sub (integrable_const u₀))).mp h0
        exact hae.mono fun y hy ↦ sub_eq_zero.mp hy
      have hM_ae_eq : ∀ᵐ y ∂Pminus, T y = u₀ := by
        have h0 : ∫ y, (u₀ - T y) ∂Pminus = 0 := by
          rw [integral_sub (integrable_const u₀) hT_int_M, integral_const, probReal_univ,
            smul_eq_mul, one_mul, ← hmean_eq, hmean_u0, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (hM_le.mono fun _ h ↦ sub_nonneg.mpr h) ((integrable_const u₀).sub hT_int_M)).mp h0
        exact hae.mono fun y hy ↦ (sub_eq_zero.mp hy).symm
      exact h_ae_const_contra u₀ (h_ae_pair_null (hT_meas (measurableSet_singleton u₀)).compl
        (ae_iff.mp hP_ae_eq) (ae_iff.mp hM_ae_eq))
  | coe ℓ₀ =>
    induction u using EReal.rec with
    | bot =>
      exfalso
      have := hℓu
      simp at this
    | top =>
      have hP_le : ∀ᵐ y ∂Pplus, T y ≤ ℓ₀ := by
        have hs : Pplus {y | ℓ₀ < T y} = 0 := by
          dsimp only [Pplus]
          rw [show {y | ℓ₀ < T y} = T ⁻¹' Ioi ℓ₀ from rfl,
            withDensity_apply _ (hT_meas measurableSet_Ioi),
            lintegral_eq_zero_iff' hP_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' (hT_meas measurableSet_Ioi)).mpr
            (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hy' : ℓ₀ < T y := hy
          have hδy : δ y = 0 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply,
              ite_eq_right (by push Not; exact ⟨le_top, EReal.coe_le_coe_iff.mpr hy'.le⟩),
              ite_eq_right (by
                push Not; exact ⟨EReal.coe_injective.ne hy'.ne', EReal.coe_ne_top _⟩)]
          simp [wPlus, hδy]
        exact ae_iff.mpr (by simpa only [not_le] using hs)
      have hM_ge : ∀ᵐ y ∂Pminus, ℓ₀ ≤ T y := by
        have hs : Pminus {y | T y < ℓ₀} = 0 := by
          dsimp only [Pminus]
          rw [show {y | T y < ℓ₀} = T ⁻¹' Iio ℓ₀ from rfl,
            withDensity_apply _ (hT_meas measurableSet_Iio),
            lintegral_eq_zero_iff' hM_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' (hT_meas measurableSet_Iio)).mpr
            (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hy' : T y < ℓ₀ := hy
          have hδy : δ y = 1 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply, ite_eq_left (Or.inr (by simp [hy']))]
          simp [wMinus, hδy]
        exact ae_iff.mpr (by simpa only [not_le] using hs)
      have hT_int_P : Integrable T Pplus := hP_lp.integrable one_le_two
      have hT_int_M : Integrable T Pminus := hM_lp.integrable one_le_two
      have h_le_l0 : ∫ y, T y ∂Pplus ≤ ℓ₀ := by
        simpa using integral_mono_ae hT_int_P (integrable_const ℓ₀) hP_le
      have h_ge_l0 : ℓ₀ ≤ ∫ y, T y ∂Pminus := by
        simpa using integral_mono_ae (integrable_const ℓ₀) hT_int_M hM_ge
      have hmean_l0 : ∫ y, T y ∂Pplus = ℓ₀ := le_antisymm h_le_l0 (hmean_eq ▸ h_ge_l0)
      have hP_ae_eq : ∀ᵐ y ∂Pplus, T y = ℓ₀ := by
        have h0 : ∫ y, (ℓ₀ - T y) ∂Pplus = 0 := by
          rw [integral_sub (integrable_const ℓ₀) hT_int_P, integral_const, probReal_univ,
            smul_eq_mul, one_mul, hmean_l0, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (hP_le.mono fun _ h ↦ sub_nonneg.mpr h) ((integrable_const ℓ₀).sub hT_int_P)).mp h0
        exact hae.mono fun y hy ↦ (sub_eq_zero.mp hy).symm
      have hM_ae_eq : ∀ᵐ y ∂Pminus, T y = ℓ₀ := by
        have h0 : ∫ y, (T y - ℓ₀) ∂Pminus = 0 := by
          rw [integral_sub hT_int_M (integrable_const ℓ₀), integral_const, probReal_univ,
            smul_eq_mul, one_mul, ← hmean_eq, hmean_l0, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (hM_ge.mono fun _ h ↦ sub_nonneg.mpr h) (hT_int_M.sub (integrable_const ℓ₀))).mp h0
        exact hae.mono fun y hy ↦ sub_eq_zero.mp hy
      exact h_ae_const_contra ℓ₀ (h_ae_pair_null (hT_meas (measurableSet_singleton ℓ₀)).compl
        (ae_iff.mp hP_ae_eq) (ae_iff.mp hM_ae_eq))
    | coe u₀ =>
      have hlu_real : ℓ₀ ≤ u₀ := EReal.coe_le_coe_iff.mp hℓu
      have hM_mem : ∀ᵐ y ∂Pminus, T y ∈ Icc ℓ₀ u₀ := by
        have hs : Pminus {y | T y < ℓ₀ ∨ u₀ < T y} = 0 := by
          have hset : MeasurableSet {y | T y < ℓ₀ ∨ u₀ < T y} :=
            (hT_meas measurableSet_Iio).union (hT_meas measurableSet_Ioi)
          dsimp only [Pminus]
          rw [withDensity_apply _ hset,
            lintegral_eq_zero_iff' hM_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' hset).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hδy : δ y = 1 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply, ite_eq_left]
            rcases hy with h1 | h2
            · exact Or.inr (EReal.coe_lt_coe_iff.mpr h1)
            · exact Or.inl (EReal.coe_lt_coe_iff.mpr h2)
          simp [wMinus, hδy]
        rw [ae_iff]
        convert hs using 2
        ext y
        simp only [mem_ofPred_eq, mem_Icc, not_and, not_le]
        exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hnl ↦ h (not_lt.mp hnl),
          fun h hge ↦ h.elim (fun hlt ↦ absurd hlt hge.not_gt) id⟩
      have hP_mem : ∀ᵐ y ∂Pplus, T y ≤ ℓ₀ ∨ u₀ ≤ T y := by
        have hs : Pplus {y | ℓ₀ < T y ∧ T y < u₀} = 0 := by
          have hset : MeasurableSet {y | ℓ₀ < T y ∧ T y < u₀} :=
            (hT_meas measurableSet_Ioi).inter (hT_meas measurableSet_Iio)
          dsimp only [Pplus]
          rw [withDensity_apply _ hset,
            lintegral_eq_zero_iff' hP_dens_meas.aemeasurable.restrict]
          refine (ae_restrict_iff' hset).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
          have hδy : δ y = 0 := by
            dsimp [δ]
            rw [twoSidedStatRule_apply,
              ite_eq_right (by
                push Not
                exact ⟨EReal.coe_le_coe_iff.mpr hy.2.le, EReal.coe_le_coe_iff.mpr hy.1.le⟩),
              ite_eq_right (by
                push Not
                exact ⟨EReal.coe_injective.ne hy.1.ne', EReal.coe_injective.ne hy.2.ne⟩)]
          simp [wPlus, hδy]
        rw [ae_iff]
        convert hs using 2
        ext y
        simp [not_or, not_le]
      by_cases hpair :
          (¬ ∀ᵐ y ∂Pminus, T y = ℓ₀ ∨ T y = u₀) ∨ (¬ ∀ᵐ y ∂Pplus, T y = ℓ₀ ∨ T y = u₀)
      · have hvar_lt := variance_lt_of_mem_Icc_of_not_ae_mem_pair hlu_real
          hT_meas.aemeasurable hP_lp hM_mem hP_mem hpair hmean_eq.symm
        linarith
      · push Not at hpair
        have hs_pair : MeasurableSet {y | ¬ (T y = ℓ₀ ∨ T y = u₀)} :=
          ((hT_meas (measurableSet_singleton ℓ₀)).union
            (hT_meas (measurableSet_singleton u₀))).compl
        have h_ae_h0 : ∀ᵐ y ∂μ, ¬ (T y = ℓ₀ ∨ T y = u₀) → h y = 0 :=
          h_ae_pair_null hs_pair (ae_iff.mp hpair.2) (ae_iff.mp hpair.1)
        let S₀ : Set Y := {y | T y = ℓ₀}
        let S₁ : Set Y := {y | T y = u₀} \ S₀
        have hS₀ : MeasurableSet S₀ := hT_meas (measurableSet_singleton ℓ₀)
        have hS₁ : MeasurableSet S₁ := (hT_meas (measurableSet_singleton u₀)).diff hS₀
        have hdisj : Disjoint S₀ S₁ := disjoint_sdiff_self_right
        have h0_dom : (0 : ℝ) ∈ expFamilyDomain μ h T :=
          hDom ⟨by linarith, by linarith⟩
        have hh_int : Integrable h μ := by
          simpa using mem_expFamilyDomain_iff.mp h0_dom
        have hw0_int : Integrable (fun y ↦ wPlus y * h y) μ :=
          hh_int.bdd_mul hδ.measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (hδ.nonneg y)]; exact hδ.le_one y)
        have hm0_int : Integrable (fun y ↦ wMinus y * h y) μ :=
          hh_int.bdd_mul hwMinus.measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (hwMinus.nonneg y)]; exact hwMinus.le_one y)
        let A : ℝ := ∫ y in S₀, wPlus y * h y ∂μ
        let B : ℝ := ∫ y in S₁, wPlus y * h y ∂μ
        let A' : ℝ := ∫ y in S₀, wMinus y * h y ∂μ
        let B' : ℝ := ∫ y in S₁, wMinus y * h y ∂μ
        have hK_split : ∀ θ ∈ Ioo (-K') K',
            Kplus θ = A * Real.exp (θ * ℓ₀) + B * Real.exp (θ * u₀) ∧
            Kminus θ = A' * Real.exp (θ * ℓ₀) + B' * Real.exp (θ * u₀) := by
          intro θ hθ
          have hIp := hint_wPlus θ hθ
          have hIm := hint_wMinus θ hθ
          have hcover_p : (fun y ↦ wPlus y * h y * Real.exp (θ * T y)) =ᵐ[μ]
              (S₀ ∪ S₁).indicator (fun y ↦ wPlus y * h y * Real.exp (θ * T y)) := by
            filter_upwards [h_ae_h0] with y hy
            by_cases hmem : y ∈ S₀ ∪ S₁
            · rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hmem]
              have hnot : ¬ (T y = ℓ₀ ∨ T y = u₀) := by
                rintro (h1 | h2)
                · exact hmem (Or.inl h1)
                · by_cases h1 : y ∈ S₀
                  · exact hmem (Or.inl h1)
                  · exact hmem (Or.inr ⟨h2, h1⟩)
              simp [hy hnot]
          have hcover_m : (fun y ↦ wMinus y * h y * Real.exp (θ * T y)) =ᵐ[μ]
              (S₀ ∪ S₁).indicator (fun y ↦ wMinus y * h y * Real.exp (θ * T y)) := by
            filter_upwards [h_ae_h0] with y hy
            by_cases hmem : y ∈ S₀ ∪ S₁
            · rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hmem]
              have hnot : ¬ (T y = ℓ₀ ∨ T y = u₀) := by
                rintro (h1 | h2)
                · exact hmem (Or.inl h1)
                · by_cases h1 : y ∈ S₀
                  · exact hmem (Or.inl h1)
                  · exact hmem (Or.inr ⟨h2, h1⟩)
              simp [hy hnot]
          have hKp_s : Kplus θ = ∫ y in S₀, wPlus y * h y * Real.exp (θ * T y) ∂μ +
              ∫ y in S₁, wPlus y * h y * Real.exp (θ * T y) ∂μ := by
            have hKeq : Kplus θ = ∫ y, wPlus y * h y * Real.exp (θ * T y) ∂μ := by
              dsimp only [Kplus, expWeightedMoment]; simp only [pow_zero, mul_one]
            rw [hKeq, integral_congr_ae hcover_p, integral_indicator (hS₀.union hS₁),
              setIntegral_union hdisj hS₁ hIp.integrableOn hIp.integrableOn]
          have hKm_s : Kminus θ = ∫ y in S₀, wMinus y * h y * Real.exp (θ * T y) ∂μ +
              ∫ y in S₁, wMinus y * h y * Real.exp (θ * T y) ∂μ := by
            have hKeq : Kminus θ = ∫ y, wMinus y * h y * Real.exp (θ * T y) ∂μ := by
              dsimp only [Kminus, expWeightedMoment]; simp only [pow_zero, mul_one]
            rw [hKeq, integral_congr_ae hcover_m, integral_indicator (hS₀.union hS₁),
              setIntegral_union hdisj hS₁ hIm.integrableOn hIm.integrableOn]
          have hS₀_p : ∫ y in S₀, wPlus y * h y * Real.exp (θ * T y) ∂μ =
              A * Real.exp (θ * ℓ₀) := by
            have heq : EqOn (fun y ↦ wPlus y * h y * Real.exp (θ * T y))
                (fun y ↦ Real.exp (θ * ℓ₀) * (wPlus y * h y)) S₀ := fun y hy ↦ by
              have hy' : T y = ℓ₀ := hy
              dsimp only; rw [hy']; ring
            rw [setIntegral_congr_fun hS₀ heq, integral_const_mul]
            dsimp [A]; ring
          have hS₁_p : ∫ y in S₁, wPlus y * h y * Real.exp (θ * T y) ∂μ =
              B * Real.exp (θ * u₀) := by
            have heq : EqOn (fun y ↦ wPlus y * h y * Real.exp (θ * T y))
                (fun y ↦ Real.exp (θ * u₀) * (wPlus y * h y)) S₁ := fun y hy ↦ by
              have hy' : T y = u₀ := hy.1
              dsimp only; rw [hy']; ring
            rw [setIntegral_congr_fun hS₁ heq, integral_const_mul]
            dsimp [B]; ring
          have hS₀_m : ∫ y in S₀, wMinus y * h y * Real.exp (θ * T y) ∂μ =
              A' * Real.exp (θ * ℓ₀) := by
            have heq : EqOn (fun y ↦ wMinus y * h y * Real.exp (θ * T y))
                (fun y ↦ Real.exp (θ * ℓ₀) * (wMinus y * h y)) S₀ := fun y hy ↦ by
              have hy' : T y = ℓ₀ := hy
              dsimp only; rw [hy']; ring
            rw [setIntegral_congr_fun hS₀ heq, integral_const_mul]
            dsimp [A']; ring
          have hS₁_m : ∫ y in S₁, wMinus y * h y * Real.exp (θ * T y) ∂μ =
              B' * Real.exp (θ * u₀) := by
            have heq : EqOn (fun y ↦ wMinus y * h y * Real.exp (θ * T y))
                (fun y ↦ Real.exp (θ * u₀) * (wMinus y * h y)) S₁ := fun y hy ↦ by
              have hy' : T y = u₀ := hy.1
              dsimp only; rw [hy']; ring
            rw [setIntegral_congr_fun hS₁ heq, integral_const_mul]
            dsimp [B']; ring
          rw [hKp_s, hKm_s, hS₀_p, hS₁_p, hS₀_m, hS₁_m]
          exact ⟨rfl, rfl⟩
        have hcross : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Icc a b → θ₂ ∈ Icc a b → θ₁ ≤ θ₂ →
            Kplus θ₁ * Kminus θ₂ - Kplus θ₂ * Kminus θ₁ =
              (A * B' - B * A') *
                (Real.exp (θ₁ * ℓ₀ + θ₂ * u₀) - Real.exp (θ₂ * ℓ₀ + θ₁ * u₀)) := by
          intro θ₁ θ₂ h₁ h₂ _
          obtain ⟨hp1, hm1⟩ := hK_split θ₁ (h_Iab_Ioo h₁)
          obtain ⟨hp2, hm2⟩ := hK_split θ₂ (h_Iab_Ioo h₂)
          rw [hp1, hm1, hp2, hm2]
          have he1 : Real.exp (θ₁ * ℓ₀) * Real.exp (θ₂ * u₀) =
              Real.exp (θ₁ * ℓ₀ + θ₂ * u₀) := (Real.exp_add _ _).symm
          have he2 : Real.exp (θ₂ * ℓ₀) * Real.exp (θ₁ * u₀) =
              Real.exp (θ₂ * ℓ₀ + θ₁ * u₀) := (Real.exp_add _ _).symm
          calc (A * Real.exp (θ₁ * ℓ₀) + B * Real.exp (θ₁ * u₀)) *
                (A' * Real.exp (θ₂ * ℓ₀) + B' * Real.exp (θ₂ * u₀)) -
                (A * Real.exp (θ₂ * ℓ₀) + B * Real.exp (θ₂ * u₀)) *
                (A' * Real.exp (θ₁ * ℓ₀) + B' * Real.exp (θ₁ * u₀))
            _ = (A * B' - B * A') *
                (Real.exp (θ₁ * ℓ₀) * Real.exp (θ₂ * u₀) -
                  Real.exp (θ₂ * ℓ₀) * Real.exp (θ₁ * u₀)) := by ring
            _ = _ := by rw [he1, he2]
        have hexp_diff_nn : ∀ {θ₁ θ₂ : ℝ}, θ₁ ≤ θ₂ →
            0 ≤ Real.exp (θ₁ * ℓ₀ + θ₂ * u₀) - Real.exp (θ₂ * ℓ₀ + θ₁ * u₀) := by
          intro θ₁ θ₂ h12
          rw [sub_nonneg]
          exact Real.exp_le_exp.mpr (by nlinarith)
        rcases le_total (A * B' - B * A') 0 with hdet | hdet
        · have hle_b : p θBar ≤ p b := by
            obtain ⟨hp1, hs1⟩ := hp_frac θBar hθBar_K'
            obtain ⟨hp2, hs2⟩ := hp_frac b (h_Iab_Ioo (right_mem_Icc.mpr hab))
            rw [hp1, hp2, div_le_div_iff₀ hs1 hs2]
            have hc := hcross hθBar_mem (right_mem_Icc.mpr hab) hθBar_mem.2
            have hnp : Kplus θBar * Kminus b - Kplus b * Kminus θBar ≤ 0 := by
              rw [hc]
              exact mul_nonpos_of_nonpos_of_nonneg hdet (hexp_diff_nn hθBar_mem.2)
            linarith
          linarith [le_max_right (p a) (p b), hle_b]
        · have hle_a : p θBar ≤ p a := by
            obtain ⟨hp1, hs1⟩ := hp_frac a (h_Iab_Ioo (left_mem_Icc.mpr hab))
            obtain ⟨hp2, hs2⟩ := hp_frac θBar hθBar_K'
            rw [hp2, hp1, div_le_div_iff₀ hs2 hs1]
            have hc := hcross (left_mem_Icc.mpr hab) hθBar_mem hθBar_mem.1
            have hnn : 0 ≤ Kplus a * Kminus θBar - Kplus θBar * Kminus a := by
              rw [hc]
              exact mul_nonneg hdet (hexp_diff_nn hθBar_mem.1)
            linarith
          linarith [le_max_left (p a) (p b), hle_a]

end Papers.arxiv_2505_17851
