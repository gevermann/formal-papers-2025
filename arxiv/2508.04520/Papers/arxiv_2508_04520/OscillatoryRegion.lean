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

public import Papers.arxiv_2508_04520.OscillatoryKeyholeSeries
public import PaperLib.Analysis.SpecialFunctions.GaussianMoment

import TauCeti.Analysis.Contour.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Oscillatory-Region Contour Deformation and Steepest Descent

Formalizes the oscillatory-region steepest-descent contour integrals `oscIPlus` and `oscIMinus`
(`\label{Eq:I+}`, `\label{Eq:Jc2}`, `\label{Eq:Jc3}`), continuity and uniform boundedness of
`oscAmplitude / deriv (oscW γ)` along `oscSteepestZ γ`, integrability against `exp (-n * u ^ 2)`,
convergence of the `ε`-truncated steepest-descent integral as `ε → 0⁺`, the upper-semicircle
Schläfli representation for `P_n^{(α, β)}(cos γ)`, and the closed piecewise-`C¹` contour
deformation to the steepest-descent path `oscSteepestZ γ` under standard Lean axioms.

## Source correspondence

* `arXiv:2508.04520v1` (`Jacobi-polynomials-leading-term.tex`): Section 3 (`\label{Eq:Jc2}`,
  `\label{Eq:I+}`, `\label{Eq:Jc3}`, lines 1104–1121, 1654–1658).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Polynomial TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Continuity, Uniform Bound, and Integrability along `oscSteepestZ` -/

/-- Continuity of `u ↦ oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)`
on `ℝ` for `0 < γ ≤ π / 2`. -/
theorem continuous_oscAmplitude_div_deriv_oscW (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) :
    Continuous (fun u : ℝ ↦
      oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hZ : Continuous (oscSteepestZ γ) := (contDiff_oscSteepestZ hγ0 hlt).continuous
  have hdZ : Continuous (deriv (oscSteepestZ γ)) :=
    (contDiff_oscSteepestZ hγ0 hlt).continuous_deriv (by simp)
  have hA : Continuous (fun u : ℝ ↦ oscAmplitude α β γ (oscSteepestZ γ u)) := by
    rw [continuous_iff_continuousAt]
    intro u
    have hup := oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u
    exact (((differentiableOn_oscAmplitude α β γ).continuousOn.continuousWithinAt hup).continuousAt
      (isOpen_oscUpperHalf.mem_nhds hup)).comp hZ.continuousAt
  refine (hA.mul hdZ).congr fun u ↦ ?_
  have hmul := deriv_oscW_mul_deriv_oscSteepestZ hγ0 hγπ u
  have hdw : deriv (oscW γ) (oscSteepestZ γ u) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  change oscAmplitude α β γ (oscSteepestZ γ u) * deriv (oscSteepestZ γ) u =
    oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)
  rw [eq_div_iff hdw, mul_assoc, mul_comm (deriv (oscSteepestZ γ) u), hmul, mul_one]

private theorem intervalIntegrable_abs_rpow_osc {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ s) volume a b :=
  ((intervalIntegral.intervalIntegrable_cpow' (a := a) (b := b) (r := (s : ℂ))
    (by simpa using hs)).norm).congr fun x _ ↦ by
      rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

private theorem intervalIntegrable_of_continuousOn_Ioo_bound_real {f : ℝ → ℝ} {a b c s C : ℝ}
    (hab : a ≤ b) (hs : -1 < s) (hcont : ContinuousOn f (Set.Ioo a b))
    (hbound : ∀ t ∈ Set.Ioo a b, ‖f t‖ ≤ C * |t - c| ^ s) :
    IntervalIntegrable f volume a b := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntervalIntegrable (fun t : ℝ ↦ C * |t - c| ^ s) volume a b := by
    simpa [sub_add_cancel] using
      ((intervalIntegrable_abs_rpow_osc hs (a - c) (b - c)).comp_sub_right c).const_mul C
  refine hdom.mono_fun' hmeas ?_
  change ∀ᵐ t ∂volume.restrict (Set.uIoc a b), ‖f t‖ ≤ C * |t - c| ^ s
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb htm
  rw [Set.uIoc_of_le hab] at htm
  exact hbound t ⟨htm.1, lt_of_le_of_ne htm.2 htb⟩

private theorem continuousAt_slit_maj (α β : ℝ) {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ContinuousAt (fun s ↦ ‖oscAmplitudeUpper α β γ s‖ / |(oscWUpper γ s).im|) t :=
  (continuousAt_oscAmplitudeUpper α β ht1 htc ht2).norm.div
    ((Complex.continuous_im.continuousAt.comp
      (continuousAt_oscWUpper hγ0 (by linarith [Real.pi_pos]) ht1 htc ht2)).abs)
    (abs_ne_zero.mpr (oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2))

private theorem intervalIntegrable_slit_maj_near_one (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hβ0 : β ≤ 0) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Ioo a b ⊆ Set.Ioc 1 (1 + Real.sqrt (1 - Real.cos γ)) ∪
      Set.Ico (Real.cos (γ / 2)) 1) :
    IntervalIntegrable (fun t ↦ ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|)
      volume a b := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hc2_gt : Real.cos γ < Real.cos (γ / 2) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0.le, hlt.le⟩ (by linarith)
  have hc2_ge : 1 / 2 < Real.cos (γ / 2) := by
    simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by positivity,
      by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : γ / 2 < Real.pi / 3)
  have hc2_lt : Real.cos (γ / 2) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith⟩ (by positivity : 0 < γ / 2)
  have hmem_prop : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1 := fun t ht ↦ by
    rcases hsub ht with ht1 | ht2
    · exact ⟨by linarith [ht1.1], by linarith [ht1.1, hcos.2], ht1.1.ne'⟩
    · exact ⟨by linarith [ht2.1, hc2_ge], by linarith [ht2.1, hc2_gt], ht2.2.ne⟩
  have hq1 : (0 : ℝ) < (1 / 4 : ℝ) ^ ((α + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  set c_im : ℝ := γ * Real.sqrt (α + 1) / 580 * (1 / 4 : ℝ) ^ ((α + 1) / 2)
  have hc_im_pos : 0 < c_im :=
    mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith))) (by norm_num)) hq1
  set C : ℝ := c_im⁻¹ / (Real.cos (γ / 2) - Real.cos γ)
  refine intervalIntegrable_of_continuousOn_Ioo_bound_real (c := 1) (C := C) hab
    (by linarith : -1 < (α - 1) / 2) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨ht1, htc, ht2⟩ := hmem_prop t ht
    exact (continuousAt_slit_maj α β hγ0 hγπ ht1 htc ht2).continuousWithinAt
  · obtain ⟨ht1, htc, ht2⟩ := hmem_prop t ht
    have h1c_ge : Real.cos (γ / 2) - Real.cos γ ≤ |t - Real.cos γ| := by
      rcases hsub ht with ht1' | ht2'
      · rw [abs_of_pos (by linarith [ht1'.1, hcos.2])]; linarith [ht1'.1, hc2_lt]
      · rw [abs_of_pos (by linarith [ht2'.1, hc2_gt])]; linarith [ht2'.1]
    have htp1_ge : 1 ≤ |t + 1| := by
      rcases hsub ht with ht1' | ht2'
      · rw [abs_of_pos (by linarith [ht1'.1])]; linarith [ht1'.1]
      · rw [abs_of_pos (by linarith [ht2'.1, hc2_ge])]; linarith [ht2'.1, hc2_ge]
    have ht1_pos : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht2)
    have him_ge : c_im * |t - 1| ^ ((α + 1) / 2) ≤ |(oscWUpper γ t).im| := by
      have h1 := abs_im_oscWUpper_ge_near_one hγ0 hγπ hα (hsub ht)
      have hq_ge : 1 / 4 ≤ |(t + 1) / (2 * (t - Real.cos γ))| := by
        have htc_le : |t - Real.cos γ| ≤ 2 := abs_le.mpr (by
          rcases hsub ht with ht1' | ht2'
          · have hsq_le1 : Real.sqrt (1 - Real.cos γ) ≤ 1 :=
              Real.sqrt_le_one.mpr (by linarith [hc_nn])
            constructor <;> linarith [ht1'.1, ht1'.2, hc_nn, hcos.2]
          · constructor <;> linarith [ht2'.1, ht2'.2, hc_nn, hcos.2])
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
        linarith [htp1_ge, htc_le]
      have hrp := Real.rpow_le_rpow (by positivity) hq_ge (by linarith : 0 ≤ (α + 1) / 2)
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ γ * Real.sqrt (α + 1) / 580))
        (Real.rpow_nonneg ht1_pos.le ((α + 1) / 2))
      have hc_eq : c_im * |t - 1| ^ ((α + 1) / 2) =
          γ * Real.sqrt (α + 1) / 580 * (1 / 4 : ℝ) ^ ((α + 1) / 2) *
            |t - 1| ^ ((α + 1) / 2) := rfl
      linarith
    have hamp_le : ‖oscAmplitudeUpper α β γ t‖ ≤
        |t - 1| ^ α / (Real.cos (γ / 2) - Real.cos γ) := by
      rw [norm_oscAmplitudeUpper α β ht1 htc ht2, abs_sub_comm 1 t]
      exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (Real.rpow_nonneg ht1_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos htp1_ge hβ0)) (by linarith) h1c_ge
    have h1c_pos : 0 < Real.cos (γ / 2) - Real.cos γ := by linarith
    have hrpow : |t - 1| ^ α / |t - 1| ^ ((α + 1) / 2) = |t - 1| ^ ((α - 1) / 2) := by
      rw [← Real.rpow_sub ht1_pos]
      congr 1; ring
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    calc ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|
        ≤ (|t - 1| ^ α / (Real.cos (γ / 2) - Real.cos γ)) / (c_im * |t - 1| ^ ((α + 1) / 2)) :=
          div_le_div₀ (div_nonneg (Real.rpow_nonneg ht1_pos.le _) h1c_pos.le) hamp_le
            (mul_pos hc_im_pos (Real.rpow_pos_of_pos ht1_pos _)) him_ge
      _ = C * (|t - 1| ^ α / |t - 1| ^ ((α + 1) / 2)) := by
          dsimp only [C]
          field_simp [hc_im_pos.ne', h1c_pos.ne', (Real.rpow_pos_of_pos ht1_pos ((α + 1) / 2)).ne']
      _ = C * |t - 1| ^ ((α - 1) / 2) := by rw [hrpow]

private theorem intervalIntegrable_slit_maj_near_neg_one (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hβ : -1 < β) (hα0 : α ≤ 0) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Ioo a b ⊆ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪
      Set.Ioc (-1) (1 - Real.sqrt 3)) :
    IntervalIntegrable (fun t ↦ ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|)
      volume a b := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hmem_prop : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1 := fun t ht ↦ by
    rcases hsub ht with ht1 | ht2
    · exact ⟨ht1.2.ne, by linarith [ht1.2, hc_nn], by linarith [ht1.2]⟩
    · exact ⟨ht2.1.ne', by linarith [ht2.2, hc_nn], by linarith [ht2.2]⟩
  have hq1 : (0 : ℝ) < (1 / 8 : ℝ) ^ ((β + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  set c_im : ℝ := γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
    (1 / 8 : ℝ) ^ ((β + 1) / 2)
  have hc_im_pos : 0 < c_im :=
    mul_pos (div_pos (mul_pos hγ0 (Real.sqrt_pos.mpr (by linarith)))
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_pos]))) hq1
  set C : ℝ := c_im⁻¹ / (Real.sqrt 3 - 1)
  refine intervalIntegrable_of_continuousOn_Ioo_bound_real (c := -1) (C := C) hab
    (by linarith : -1 < (β - 1) / 2) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨ht1, htc, ht2⟩ := hmem_prop t ht
    exact (continuousAt_slit_maj α β hγ0 hγπ ht1 htc ht2).continuousWithinAt
  · obtain ⟨ht1, htc, ht2⟩ := hmem_prop t ht
    have h1t_ge : 1 ≤ |1 - t| := by
      rcases hsub ht with ht1' | ht2'
      · rw [abs_of_pos (by linarith [ht1'.2])]; linarith [ht1'.2]
      · rw [abs_of_pos (by linarith [ht2'.2])]; linarith [ht2'.2]
    have htc_ge : Real.sqrt 3 - 1 ≤ |t - Real.cos γ| := by
      have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      rcases hsub ht with ht1' | ht2'
      · rw [abs_of_neg (by linarith [ht1'.2, hc_nn])]; linarith [ht1'.2, hc_nn]
      · rw [abs_of_neg (by linarith [ht2'.2, hc_nn])]; linarith [ht2'.2, hc_nn]
    have htp1_pos : 0 < |t - (-1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr ht1)
    have him_ge : c_im * |t - (-1 : ℝ)| ^ ((β + 1) / 2) ≤ |(oscWUpper γ t).im| := by
      have h1 := abs_im_oscWUpper_ge_near_neg_one hγ0 hγπ hβ (hsub ht)
      have hq_ge : 1 / 8 ≤ |(t - 1) / (2 * (t - Real.cos γ))| := by
        have hsq_le2 : Real.sqrt (Real.cos γ + 1) ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.cos_le_one γ]⟩
        have htc_le : |t - Real.cos γ| ≤ 4 := abs_le.mpr (by
          rcases hsub ht with ht1' | ht2'
          · constructor <;> linarith [ht1'.1, ht1'.2, hcos.2]
          · constructor <;> linarith [ht2'.1, ht2'.2, hcos.2])
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
        linarith [show 1 ≤ |t - 1| by rwa [abs_sub_comm], htc_le]
      have hrp := Real.rpow_le_rpow (by positivity) hq_ge (by linarith : 0 ≤ (β + 1) / 2)
      have hfac : 0 ≤ γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) :=
        div_nonneg (mul_nonneg hγ0.le (Real.sqrt_nonneg (β + 1)))
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith [Real.pi_pos]))
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hfac)
        (Real.rpow_nonneg htp1_pos.le ((β + 1) / 2))
      rw [sub_neg_eq_add] at hmul ⊢
      have hc_eq : c_im * |t + 1| ^ ((β + 1) / 2) =
          γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) * (1 / 8 : ℝ) ^ ((β + 1) / 2) *
            |t + 1| ^ ((β + 1) / 2) := rfl
      linarith
    have hamp_le : ‖oscAmplitudeUpper α β γ t‖ ≤
        |t - (-1 : ℝ)| ^ β / (Real.sqrt 3 - 1) := by
      rw [norm_oscAmplitudeUpper α β ht1 htc ht2, sub_neg_eq_add]
      exact div_le_div₀ (by positivity) (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_one_of_one_le_of_nonpos h1t_ge hα0)) (by linarith) htc_ge
    have hs3_pos : 0 < Real.sqrt 3 - 1 := by linarith
    have hrpow : |t - (-1 : ℝ)| ^ β / |t - (-1 : ℝ)| ^ ((β + 1) / 2) =
        |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by
      rw [← Real.rpow_sub htp1_pos]
      congr 1; ring
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    calc ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|
        ≤ (|t - (-1 : ℝ)| ^ β / (Real.sqrt 3 - 1)) / (c_im * |t - (-1 : ℝ)| ^ ((β + 1) / 2)) :=
          div_le_div₀ (div_nonneg (Real.rpow_nonneg htp1_pos.le _) hs3_pos.le) hamp_le
            (mul_pos hc_im_pos (Real.rpow_pos_of_pos htp1_pos _)) him_ge
      _ = C * (|t - (-1 : ℝ)| ^ β / |t - (-1 : ℝ)| ^ ((β + 1) / 2)) := by
          dsimp only [C]
          field_simp [hc_im_pos.ne', hs3_pos.ne',
            (Real.rpow_pos_of_pos htp1_pos ((β + 1) / 2)).ne']
      _ = C * |t - (-1 : ℝ)| ^ ((β - 1) / 2) := by rw [hrpow]

private theorem intervalIntegrable_slit_maj (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) :
    let maj : ℝ → ℝ := fun t ↦ ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|
    IntervalIntegrable maj volume (-4 * Real.exp 1 + Real.cos γ) (-1) ∧
      IntervalIntegrable maj volume (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∧
      IntervalIntegrable maj volume (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∧
      IntervalIntegrable maj volume 1 (Real.cos γ + 4 * Real.exp 1) := by
  intro maj
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hc_int (a b : ℝ) (hab : a ≤ b)
      (h_av : ∀ t ∈ Set.Icc a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1) :
      IntervalIntegrable maj volume a b := by
    refine ContinuousOn.intervalIntegrable (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨ht1, htc, ht2⟩ := h_av t ht
    exact (continuousAt_slit_maj α β hγ0 hγπ ht1 htc ht2).continuousWithinAt
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hd1_neg : -1 - Real.sqrt (Real.cos γ + 1) < -1 := by linarith
  have hd2_gt : -1 < 1 - Real.sqrt 3 := by linarith
  have hd3_lt : Real.cos (γ / 2) < 1 := by linarith
  have hd4_gt : 1 < 1 + Real.sqrt (1 - Real.cos γ) := by linarith
  have h1 := (hc_int (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1))
      (by linarith [hord1.1]) fun t ht ↦ ⟨by linarith [ht.2, hd1_neg],
        by linarith [ht.2, hd1_neg, hcos.1], by linarith [ht.2, hd1_neg]⟩).trans
    (intervalIntegrable_slit_maj_near_neg_one α β hγ0 hγπ hβ hα0 hd1_neg.le
      fun t ht ↦ Or.inl ⟨ht.1.le, ht.2⟩)
  have h2 := (intervalIntegrable_slit_maj_near_neg_one α β hγ0 hγπ hβ hα0 hd2_gt.le
      fun t ht ↦ Or.inr ⟨ht.1, ht.2.le⟩).trans
    (hc_int (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) hord2.2.le fun t ht ↦
      ⟨by linarith [ht.1, hd2_gt], by linarith [ht.2, hsin_pos],
        by linarith [ht.2, hsin_pos, hcos.2]⟩)
  have h3 := (hc_int (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) hord3.1.le fun t ht ↦
      ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos],
        by linarith [ht.2, hd3_lt]⟩).trans
    (intervalIntegrable_slit_maj_near_one α β hγ0 hγπ hα hβ0 hd3_lt.le
      fun t ht ↦ Or.inr ⟨ht.1.le, ht.2⟩)
  have h4 := (intervalIntegrable_slit_maj_near_one α β hγ0 hγπ hα hβ0 hd4_gt.le
      fun t ht ↦ Or.inl ⟨ht.1, ht.2.le⟩).trans
    (hc_int (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) hord4.2.le fun t ht ↦
      ⟨by linarith [ht.1, hd4_gt], by linarith [ht.1, hd4_gt, hcos.2],
        by linarith [ht.1, hd4_gt]⟩)
  exact ⟨h1, h2, h3, h4⟩

/-- Uniform bound on `‖oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)‖`
over all `u : ℝ` for `0 < γ ≤ π / 2` and `-1 < α ≤ 0`, `-1 < β ≤ 0`. -/
theorem exists_norm_oscAmplitude_div_deriv_oscW_le (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)‖ ≤ C := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  obtain ⟨ε, _, hε⟩ := exists_between (oscEpsBound_pos hγ0 hγπ)
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  let maj : ℝ → ℝ := fun t ↦ ‖oscAmplitudeUpper α β γ t‖ / |(oscWUpper γ t).im|
  have hmaj := intervalIntegrable_slit_maj α β hγ0 hγπ hα hα0 hβ hβ0
  let M_out : ℝ := Real.pi
  let M_cen : ℝ := Real.pi * (24 * γ ^ (2 * α))
  let M_s1 : ℝ := ∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ), maj t
  let M_s2 : ℝ := ∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8), maj t
  let M_s3 : ℝ := ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ), maj t
  let M_s4 : ℝ := ∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1), maj t
  let C : ℝ := (2 * Real.pi)⁻¹ * (M_out + M_s1 + M_s2 + M_cen + M_s3 + M_s4)
  have hM_s1 : 0 ≤ M_s1 := intervalIntegral.integral_nonneg (by linarith [hord1.1, hord1.2])
    fun t _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hM_s2 : 0 ≤ M_s2 := intervalIntegral.integral_nonneg (by linarith [hord2.1, hord2.2])
    fun t _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hM_s3 : 0 ≤ M_s3 := intervalIntegral.integral_nonneg (by linarith [hord3.1, hord3.2])
    fun t _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hM_s4 : 0 ≤ M_s4 := intervalIntegral.integral_nonneg (by linarith [hord4.1, hord4.2])
    fun t _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hM_cen : 0 ≤ M_cen := mul_nonneg Real.pi_pos.le
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hγ0.le _))
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / (oscW γ z - (u : ℂ))
  have hkey := oscAmplitude_div_deriv_oscW_eq_keyhole α β hγ0 hγπ hα hα0 hβ hβ0 u
  have hpref : ‖((2 : ℂ) * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hkey, norm_mul, hpref]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi_slit := intervalIntegrable_oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ hα hα0 hβ hβ0
    0 le_rfl u
  simp only [pow_zero, pow_one, one_mul] at hi_slit
  have hslit_le (a b : ℝ) (hab : a ≤ b)
      (h_av : ∀ t ∈ Set.Ioo a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1)
      (hiF : IntervalIntegrable (oscUpperLimit F) volume a b)
      (hiM : IntervalIntegrable maj volume a b) :
      ‖∫ t in a..b, oscUpperLimit F t‖ ≤ ∫ t in a..b, maj t := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine intervalIntegral.integral_mono_ae_restrict hab hiF.norm hiM ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a),
      compl_mem_ae_iff.mpr (measure_singleton b)] with t hta htb htm
    obtain ⟨ht1, htc, ht2⟩ := h_av t ⟨lt_of_le_of_ne htm.1 (Ne.symm hta), lt_of_le_of_ne htm.2 htb⟩
    have hlim : oscUpperLimit F t = oscAmplitudeUpper α β γ t / (oscWUpper γ t - (u : ℂ)) := by
      simpa [F] using oscUpperLimit_div_oscW_pow_mul_sub α β hγ0 hγπ ht1 htc ht2 0 1 u
    have him := oscWUpper_im_ne_zero hγ0 hγπ ht1 htc ht2
    have him_le : |(oscWUpper γ t).im| ≤ ‖oscWUpper γ t - (u : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (oscWUpper γ t - (u : ℂ))
    dsimp only [maj]
    rw [hlim, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr him) him_le
  have h_out : ‖∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)‖ ≤ M_out := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, Set.indicator (Set.Ioo 0 Real.pi)
          (fun θ ↦ deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) θ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ_mem
      exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩)
        (fun θ ↦ deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ))).symm
    rw [hcongr]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun θ _ ↦ ?_).trans_eq
      (by simp [M_out, abs_of_pos Real.pi_pos])
    by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hder : ‖deriv (oscOuterArcParam γ) θ‖ = 4 * Real.exp 1 := by
        rw [deriv_oscOuterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hamp : ‖deriv (oscOuterArcParam γ) θ * oscAmplitude α β γ (oscOuterArcParam γ θ)‖ ≤
        1 := by
        rw [norm_mul, hder, norm_oscAmplitude, norm_oscOuterArcParam_sub_cos]
        have h1 := (norm_oscOuterArcParam_sub_one_rpow_le (γ := γ) (θ := θ) hα0).1
        have h2 := (norm_oscOuterArcParam_add_one_rpow_le (γ := γ) (θ := θ) hβ0).1
        have hprod : ‖1 - oscOuterArcParam γ θ‖ ^ α * ‖oscOuterArcParam γ θ + 1‖ ^ β ≤ 1 := by
          rw [norm_sub_rev 1]
          exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
        have hdiv := div_le_div_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 4 * Real.exp 1)
        exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by field_simp)
      have hw : 1 < ‖oscW γ (oscOuterArcParam γ θ) - (u : ℂ)‖ :=
        one_lt_norm_oscW_sub_oscOuterArcParam hγ0 hγπ hθ u
      dsimp only [F]
      rw [← mul_div_assoc, norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) zero_le_one
        (hamp.trans (le_mul_of_one_le_right zero_le_one hw.le))
    · rw [Set.indicator_of_notMem hθ, norm_zero]; exact zero_le_one
  have h_cen : ‖∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)‖ ≤ M_cen := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, Set.indicator (Set.Ioo 0 Real.pi)
          (fun θ ↦ deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) θ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ_mem
      exact (Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩)
        (fun θ ↦ deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ))).symm
    rw [hcongr]
    have hC0 : 0 ≤ 24 * γ ^ (2 * α) := mul_nonneg (by norm_num) (Real.rpow_nonneg hγ0.le _)
    have hC12 : 0 ≤ 12 * γ ^ (2 * α) := mul_nonneg (by norm_num) (Real.rpow_nonneg hγ0.le _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 24 * γ ^ (2 * α))
        fun θ _ ↦ ?_).trans_eq (by simp [M_cen, abs_of_pos Real.pi_pos, mul_comm])
    by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi
    · rw [Set.indicator_of_mem hθ]
      have hder : ‖deriv (oscCenterArcParam γ) θ‖ = Real.sin γ ^ 2 / 8 := by
        rw [deriv_oscCenterArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hsin_pos.le]
      have hamp : ‖deriv (oscCenterArcParam γ) θ * oscAmplitude α β γ (oscCenterArcParam γ θ)‖ ≤
          24 * γ ^ (2 * α) := by
        rw [norm_mul, hder, norm_oscAmplitude, norm_oscCenterArcParam_sub_cos]
        have h1 := norm_oscCenterArcParam_sub_one_rpow_le (θ := θ) hγ0 hγπ hα hα0
        have h2 := norm_oscCenterArcParam_add_one_rpow_le (θ := θ) hγ0 hγπ hβ hβ0
        have hprod : ‖1 - oscCenterArcParam γ θ‖ ^ α * ‖oscCenterArcParam γ θ + 1‖ ^ β ≤
            24 * γ ^ (2 * α) := by
          rw [norm_sub_rev 1]
          exact (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) hC12).trans_eq (by ring)
        have hdiv := div_le_div_of_nonneg_right hprod hsin_pos.le
        have hsin_ne : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt).ne'
        exact (mul_le_mul_of_nonneg_left hdiv hsin_pos.le).trans_eq
          (by field_simp [hsin_pos.ne', hsin_ne])
      have hw : 1 < ‖oscW γ (oscCenterArcParam γ θ) - (u : ℂ)‖ :=
        one_lt_norm_oscW_sub_oscCenterArcParam hγ0 hγπ hθ u
      dsimp only [F]
      rw [← mul_div_assoc, norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) hC0 (hamp.trans (le_mul_of_one_le_right hC0 hw.le))
    · rw [Set.indicator_of_notMem hθ, norm_zero]; exact hC0
  have h_s1 := hslit_le (-4 * Real.exp 1 + Real.cos γ) (-1) (by linarith [hord1.1, hord1.2])
    (fun t ht ↦ ⟨ht.2.ne, by linarith [ht.2, hcos.1], by linarith [ht.2]⟩) hi_slit.1 hmaj.1
  have h_s2 := hslit_le (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) (by linarith [hord2.1, hord2.2])
    (fun t ht ↦ ⟨ht.1.ne', by linarith [ht.2, hsin_pos], by linarith [ht.2, hsin_pos, hcos.2]⟩)
    hi_slit.2.1 hmaj.2.1
  have h_s3 := hslit_le (Real.cos γ + Real.sin γ ^ 2 / 8) 1 (by linarith [hord3.1, hord3.2])
    (fun t ht ↦ ⟨by linarith [ht.1, hcos.1, hsin_pos], by linarith [ht.1, hsin_pos], ht.2.ne⟩)
    hi_slit.2.2.1 hmaj.2.2.1
  have h_s4 := hslit_le 1 (Real.cos γ + 4 * Real.exp 1) (by linarith [hord4.1, hord4.2])
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.1, hcos.2], ht.1.ne'⟩)
    hi_slit.2.2.2 hmaj.2.2.2
  rw [oscKeyholeIntegral_def]
  set I0 := ∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)
  set I1 := ∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ), oscUpperLimit F t
  set I2 := ∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t
  set Ic := ∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)
  set I3 := ∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ), oscUpperLimit F t
  set I4 := ∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t
  have htri : ‖I0 + I1 + I2 - Ic + I3 + I4‖ ≤
      ‖I0‖ + ‖I1‖ + ‖I2‖ + ‖Ic‖ + ‖I3‖ + ‖I4‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  linarith

/-- Integrability of
`u ↦ exp (-n * u^2) * oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)`
on `ℝ` for `1 ≤ n`, `0 < γ ≤ π / 2`, `-1 < α ≤ 0`, and `-1 < β ≤ 0`. -/
theorem integrable_cexp_oscSteepest (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_oscAmplitude_div_deriv_oscW_le α β hγ0 hγπ hα hα0 hβ hβ0
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdom : Integrable (fun u : ℝ ↦ C * Real.exp (-(n : ℝ) * u ^ 2)) := by
    simpa using (Real.integrable_exp_neg_mul_sq_mul_pow hn_pos 0).const_mul C
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2)).mul
      (continuous_oscAmplitude_div_deriv_oscW α β hγ0 hγπ)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hexp_norm : ‖Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2)‖ = Real.exp (-(n : ℝ) * u ^ 2) := by
    rw [show -(n : ℂ) * (u : ℂ) ^ 2 = ((-(n : ℝ) * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [norm_mul, hexp_norm]
  exact (mul_le_mul_of_nonneg_left (hC u) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-! ### Section 2: Steepest-Descent Integrals `oscIPlus`, `oscIMinus`, and `ε → 0⁺` Limit -/

/-- Upper steepest-descent integral `I_+` (`\label{Eq:I+}`). -/
def oscIPlus (n : ℕ) (α β γ : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
    ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
    ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
      (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))

theorem oscIPlus_def (n : ℕ) (α β γ : ℝ) :
    oscIPlus n α β γ =
      ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)) := by rfl

/-- Lower steepest-descent integral `I_- = conj (I_+)` (`\label{Eq:Jc2}`). -/
def oscIMinus (n : ℕ) (α β γ : ℝ) : ℂ := starRingEnd ℂ (oscIPlus n α β γ)

theorem oscIMinus_def (n : ℕ) (α β γ : ℝ) :
    oscIMinus n α β γ = starRingEnd ℂ (oscIPlus n α β γ) := by rfl

/-- Sum of conjugate steepest-descent integrals: `I_+ + I_- = 2 * Re I_+` (`\label{Eq:Jc3}`). -/
theorem oscIPlus_add_oscIMinus_eq (n : ℕ) (α β γ : ℝ) :
    oscIPlus n α β γ + oscIMinus n α β γ = ((2 * (oscIPlus n α β γ).re : ℝ) : ℂ) := by
  rw [oscIMinus_def, Complex.add_conj]

/-- Convergence of the `ε`-truncated steepest-descent integral to `oscIPlus` (`\label{Eq:I+}`). -/
theorem tendsto_oscIPlus_eps (α β : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ ↦
      ((-1 : ℂ) ^ n * Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ))) /
        ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I) *
        ∫ u in (-Real.sqrt (-Real.log ε) / 2)..(Real.sqrt (-Real.log ε) / 2),
          Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
            (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)))
      (𝓝[>] 0) (𝓝 (oscIPlus n α β γ)) := by
  have hint := integrable_cexp_oscSteepest α β hγ0 hγπ hα hα0 hβ hβ0 hn
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have htop : Tendsto (fun ε : ℝ ↦ Real.sqrt (-Real.log ε) / 2) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      (Real.tendsto_sqrt_atTop.comp hlog)
  have hbot : Tendsto (fun ε : ℝ ↦ -Real.sqrt (-Real.log ε) / 2) (𝓝[>] 0) atBot :=
    (tendsto_neg_atTop_atBot.comp htop).congr fun ε ↦ by dsimp; ring
  have hind := MeasureTheory.intervalIntegral_tendsto_integral hint hbot htop
  rw [oscIPlus_def]
  exact hind.const_mul _

/-! ### Section 3: Upper-Semicircle Schläfli Representation and Conjugate Symmetry -/

/-- Complex Schläfli integrand `((1 - z)^{n+α} (1 + z)^{n+β}) / (z - x)^{n+1}` on
`Polynomial.jacobiMidSlitDomain \ {x}`. -/
def jacobiMidIntegrand (n : ℕ) (α β x : ℝ) (z : ℂ) : ℂ :=
  ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) / (z - (x : ℂ)) ^ (n + 1)

theorem jacobiMidIntegrand_def (n : ℕ) (α β x : ℝ) (z : ℂ) :
    jacobiMidIntegrand n α β x z =
      ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) / (z - (x : ℂ)) ^ (n + 1) := by rfl

private theorem intervalIntegral_conj_osc (f : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, starRingEnd ℂ (f x)) = starRingEnd ℂ (∫ x in a..b, f x) := by
  rcases le_total a b with h | h
  · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, integral_conj]
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le h, integral_conj,
      ← map_neg, ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_symm b a]

private theorem conj_mem_jacobiMidSlitDomain {z : ℂ} (hz : z ∈ Polynomial.jacobiMidSlitDomain) :
    starRingEnd ℂ z ∈ Polynomial.jacobiMidSlitDomain := by
  rw [Polynomial.mem_jacobiMidSlitDomain_iff] at hz ⊢
  simpa using hz

theorem jacobiMidIntegrand_conj (n : ℕ) (α β x : ℝ) {z : ℂ}
    (hz : z ∈ Polynomial.jacobiMidSlitDomain) :
    jacobiMidIntegrand n α β x (starRingEnd ℂ z) =
      starRingEnd ℂ (jacobiMidIntegrand n α β x z) := by
  have hz' := conj_mem_jacobiMidSlitDomain hz
  have h1 := Complex.cpow_conj (starRingEnd ℂ (1 - z)) ((n : ℂ) + α)
    (Complex.slitPlane_arg_ne_pi (by
      simpa using Polynomial.one_sub_mem_slitPlane_of_mem_jacobiMidSlitDomain hz'))
  have h2 := Complex.cpow_conj (starRingEnd ℂ (1 + z)) ((n : ℂ) + β)
    (Complex.slitPlane_arg_ne_pi (by
      simpa using Polynomial.one_add_mem_slitPlane_of_mem_jacobiMidSlitDomain hz'))
  have hnα : starRingEnd ℂ ((n : ℂ) + α) = (n : ℂ) + α := by
    rw [map_add, map_natCast, Complex.conj_ofReal]
  have hnβ : starRingEnd ℂ ((n : ℂ) + β) = (n : ℂ) + β := by
    rw [map_add, map_natCast, Complex.conj_ofReal]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h1 h2
  rw [hnα] at h1
  rw [hnβ] at h2
  rw [jacobiMidIntegrand_def, jacobiMidIntegrand_def,
    show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by rw [map_sub, map_one],
    show 1 + starRingEnd ℂ z = starRingEnd ℂ (1 + z) by rw [map_add, map_one],
    show starRingEnd ℂ z - (x : ℂ) = starRingEnd ℂ (z - (x : ℂ)) by
      rw [map_sub, Complex.conj_ofReal], h1, h2, map_div₀, map_mul, map_pow]

theorem differentiableOn_jacobiMidIntegrand (n : ℕ) (α β x : ℝ) :
    DifferentiableOn ℂ (jacobiMidIntegrand n α β x)
      (Polynomial.jacobiMidSlitDomain \ {(x : ℂ)}) := by
  refine ((Polynomial.differentiableOn_jacobiMidKernel α β n).mono Set.sdiff_subset).div
    ((differentiable_id.sub_const (x : ℂ)).pow (n + 1)).differentiableOn
    fun z hz ↦ pow_ne_zero _ (sub_ne_zero.mpr hz.2)

private theorem circleMap_neg_conj (c : ℂ) (r θ : ℝ) (hc : starRingEnd ℂ c = c) :
    circleMap c r (-θ) = starRingEnd ℂ (circleMap c r θ) := by
  rw [circleMap, circleMap, map_add, hc, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem deriv_circleMap_neg (c : ℂ) (r θ : ℝ) :
    deriv (circleMap c r) (-θ) = -starRingEnd ℂ (deriv (circleMap c r) θ) := by
  rw [deriv_circleMap, deriv_circleMap, circleMap_neg_conj 0 r θ (map_zero _), map_mul,
    Complex.conj_I]
  ring

/-- Upper-semicircle Schläfli representation of `P_n^{(α, β)}(cos γ)` via conjugate symmetry
around `C(cos γ, r)` for `0 < γ ≤ π / 2` and `0 < r < 1 - cos γ`. -/
theorem jacobiPoly_eval_cos_eq_two_mul_re_upper_semicircle (n : ℕ) (α β : ℝ) {γ r : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hr0 : 0 < r) (hr : r < 1 - Real.cos γ) :
    (jacobiPoly ℝ α β n).eval (Real.cos γ) =
      2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) *
        (((-1 : ℂ) ^ n / ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)) *
          ∫ θ in (0 : ℝ)..Real.pi,
            deriv (circleMap (Real.cos γ : ℂ) r) θ *
              jacobiMidIntegrand n α β (Real.cos γ) (circleMap (Real.cos γ : ℂ) r θ)).re := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
  have h1pc : 0 < 1 + Real.cos γ := by linarith [hcos.1]
  have hr_min : r < min (1 - Real.cos γ) (1 + Real.cos γ) := by
    rwa [min_eq_left (by linarith)]
  have hsch := Polynomial.jacobiPoly_eval_eq_schlafli_circle_of_mem_Ioo α β n hcos hr0 hr_min
  let F := jacobiMidIntegrand n α β (Real.cos γ)
  let h : ℝ → ℂ := fun θ ↦ deriv (circleMap (Real.cos γ : ℂ) r) θ *
    F (circleMap (Real.cos γ : ℂ) r θ)
  have hcirc_mem (θ : ℝ) :
      circleMap (Real.cos γ : ℂ) r θ ∈ Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)} := by
    refine ⟨Polynomial.ball_subset_jacobiMidSlitDomain (x := Real.cos γ)
      (r := min (1 - Real.cos γ) (1 + Real.cos γ)) le_rfl ?_, fun h0 ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
      rwa [abs_of_pos hr0]
    · have hnorm := congrArg norm (sub_eq_zero.mpr h0)
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr0, norm_zero] at hnorm
      exact hr0.ne' hnorm
  have hh_cont : Continuous h := by
    have hc_map : Continuous (circleMap (Real.cos γ : ℂ) r) :=
      (continuous_const.add (continuous_const.mul ((Complex.continuous_ofReal.mul
        continuous_const).cexp))).congr fun _ ↦ rfl
    have hc_der : Continuous (deriv (circleMap (Real.cos γ : ℂ) r)) := by
      have heq : deriv (circleMap (Real.cos γ : ℂ) r) =
          fun θ : ℝ ↦ circleMap 0 r θ * Complex.I := by
        ext θ; exact deriv_circleMap (Real.cos γ : ℂ) r θ
      rw [heq]
      exact ((continuous_const.add (continuous_const.mul ((Complex.continuous_ofReal.mul
        continuous_const).cexp))).mul continuous_const).congr fun _ ↦ rfl
    rw [continuous_iff_continuousAt]
    intro θ
    have hF_at : ContinuousAt F (circleMap (Real.cos γ : ℂ) r θ) :=
      ((differentiableOn_jacobiMidIntegrand n α β (Real.cos γ)).continuousOn.continuousWithinAt
        (hcirc_mem θ)).continuousAt
        ((Polynomial.isOpen_jacobiMidSlitDomain.sdiff isClosed_singleton).mem_nhds (hcirc_mem θ))
    exact (hc_der.continuousAt (x := θ)).mul (hF_at.comp (hc_map.continuousAt (x := θ)))
  have hper : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    have hcm : circleMap (Real.cos γ : ℂ) r (θ + 2 * Real.pi) =
        circleMap (Real.cos γ : ℂ) r θ := by
      simpa using periodic_circleMap (Real.cos γ : ℂ) r θ
    have hdm : deriv (circleMap (Real.cos γ : ℂ) r) (θ + 2 * Real.pi) =
        deriv (circleMap (Real.cos γ : ℂ) r) θ := by
      rw [deriv_circleMap, deriv_circleMap]
      have h0 : circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := by
        simpa using periodic_circleMap 0 r θ
      rw [h0]
    change h (θ + 2 * Real.pi) = h θ
    dsimp only [h]
    rw [hdm, hcm]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hcircle : (∮ z in C((Real.cos γ : ℂ), r), F z) =
      (∫ θ in (-Real.pi)..0, h θ) + ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    rw [circleIntegral]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap (Real.cos γ : ℂ) r) θ • F (circleMap (Real.cos γ : ℂ) r θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ :=
      intervalIntegral.integral_congr fun θ _ ↦ smul_eq_mul _ _
    rw [hcongr, hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (-Real.pi) 0) (hh_cont.intervalIntegrable 0 Real.pi)]
  have hneg_arc : (∫ θ in (-Real.pi)..0, h θ) =
      -starRingEnd ℂ (∫ θ in (0 : ℝ)..Real.pi, h θ) := by
    have hcomp := (intervalIntegral.integral_comp_neg h (a := 0) (b := Real.pi)).symm
    rw [neg_zero] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, h (-θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, -starRingEnd ℂ (h θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [h, F]
      rw [deriv_circleMap_neg (Real.cos γ : ℂ) r θ,
        circleMap_neg_conj (Real.cos γ : ℂ) r θ (Complex.conj_ofReal _),
        jacobiMidIntegrand_conj n α β (Real.cos γ) (hcirc_mem θ).1, map_mul]
      ring
    rw [hcomp, hcongr, intervalIntegral.integral_neg, intervalIntegral_conj_osc]
  let pref : ℂ := (-1 : ℂ) ^ n / ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)
  have hpref_conj : starRingEnd ℂ pref = -pref := by
    dsimp only [pref]
    simp only [map_div₀, map_pow, map_neg, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hsym_sum : pref * ((∫ θ in (-Real.pi)..0, h θ) + ∫ θ in (0 : ℝ)..Real.pi, h θ) =
      ((2 * (pref * ∫ θ in (0 : ℝ)..Real.pi, h θ).re : ℝ) : ℂ) := by
    rw [hneg_arc, mul_add]
    have h1 : pref * -starRingEnd ℂ (∫ θ in (0 : ℝ)..Real.pi, h θ) =
        starRingEnd ℂ (pref * ∫ θ in (0 : ℝ)..Real.pi, h θ) := by
      rw [map_mul, hpref_conj]; ring
    rw [h1, add_comm, Complex.add_conj]
  have hsch' : (((jacobiPoly ℝ α β n).eval (Real.cos γ) : ℝ) : ℂ) =
      (((1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) *
        (pref * (∮ z in C((Real.cos γ : ℂ), r), F z)) := by
    have hpow1 : ((1 - Real.cos γ : ℝ) : ℂ) ^ (-(α : ℂ)) =
        (((1 - Real.cos γ) ^ (-α) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow h1c.le]
    have hpow2 : ((1 + Real.cos γ : ℝ) : ℂ) ^ (-(β : ℂ)) =
        (((1 + Real.cos γ) ^ (-β) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow h1pc.le]
    rw [show (fun z : ℂ ↦ ((1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)) /
        (z - (Real.cos γ : ℂ)) ^ (n + 1)) = F from rfl] at hsch
    rw [hsch, hpow1, hpow2]
    dsimp only [pref]
    push_cast
    ring
  rw [hcircle, hsym_sum] at hsch'
  have hre := congrArg Complex.re hsch'
  rw [Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  change (jacobiPoly ℝ α β n).eval (Real.cos γ) =
    2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) *
      (pref * ∫ θ in (0 : ℝ)..Real.pi, h θ).re
  linarith [hre]

/-! ### Section 4: Closed 4-Piece Contour Deformation and `M → ∞` Tail Limits -/

private def oscDeformR (γ : ℝ) : ℝ := Real.sin γ ^ 2 / 6

private theorem oscDeformR_pos {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    0 < oscDeformR γ :=
  div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith [Real.pi_pos])))
    (by norm_num)

private theorem oscDeformR_le_sixth (γ : ℝ) : oscDeformR γ ≤ 1 / 6 := by
  dsimp only [oscDeformR]; linarith [Real.sin_sq_le_one γ]

private theorem oscDeformR_lt_half_sub_cos {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    oscDeformR γ < (1 - Real.cos γ) / 2 := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hsc : Real.sin γ ^ 2 = (1 - Real.cos γ) * (1 + Real.cos γ) := by
    linarith [Real.sin_sq_add_cos_sq γ]
  dsimp only [oscDeformR]
  nlinarith [hcos.1, hcos.2]

private def oscDeformP1 (γ : ℝ) (t : ℝ) : ℂ :=
  circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * t)

private def oscDeformP2 (γ M : ℝ) (t : ℝ) : ℂ :=
  (2 - t : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) + (t - 1 : ℝ) • oscSteepestZ γ M

private def oscDeformP3 (γ M : ℝ) (t : ℝ) : ℂ :=
  oscSteepestZ γ (M * (5 - 2 * t))

private def oscDeformP4 (γ M : ℝ) (t : ℝ) : ℂ :=
  (4 - t : ℝ) • oscSteepestZ γ (-M) + (t - 3 : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)

private def oscDeformCurve (γ M : ℝ) (t : ℝ) : ℂ :=
  if t ≤ 1 then oscDeformP1 γ t
  else if t ≤ 2 then oscDeformP2 γ M t
  else if t ≤ 3 then oscDeformP3 γ M t
  else oscDeformP4 γ M t

private theorem oscDeformCurve_closed (γ M : ℝ) :
    oscDeformCurve γ M 0 = oscDeformCurve γ M 4 := by
  dsimp only [oscDeformCurve]
  rw [ite_eq_left_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
    ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
  simp only [oscDeformP1, oscDeformP4, circleMap, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.real_smul]
  push_cast
  ring

private theorem isPiecewiseC1On_oscDeformCurve {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (M : ℝ) : IsPiecewiseC1On (oscDeformCurve γ M) 0 4 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcd1 : ContDiff ℝ 1 (oscDeformP1 γ) := by
    have hfun : oscDeformP1 γ = fun t : ℝ ↦
        (Real.cos γ : ℂ) + ((oscDeformR γ : ℂ) * Complex.exp ((Real.pi * t : ℝ) • Complex.I)) := by
      ext t; simp [oscDeformP1, circleMap]
    rw [hfun]
    exact contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const |>.cexp))
  have hcd2 : ContDiff ℝ 1 (oscDeformP2 γ M) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hcd3 : ContDiff ℝ 1 (oscDeformP3 γ M) :=
    ((contDiff_oscSteepestZ hγ0 hlt).of_le (by simp)).comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hcd4 : ContDiff ℝ 1 (oscDeformP4 γ M) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have h1 : IsPiecewiseC1On (oscDeformP1 γ) 0 1 := IsPiecewiseC1On.of_contDiffOn hcd1.contDiffOn
  have h2 : IsPiecewiseC1On (oscDeformP2 γ M) 1 2 := IsPiecewiseC1On.of_contDiffOn hcd2.contDiffOn
  have h3 : IsPiecewiseC1On (oscDeformP3 γ M) 2 3 := IsPiecewiseC1On.of_contDiffOn hcd3.contDiffOn
  have h4 : IsPiecewiseC1On (oscDeformP4 γ M) 3 4 := IsPiecewiseC1On.of_contDiffOn hcd4.contDiffOn
  have hj34 : oscDeformP3 γ M 3 = oscDeformP4 γ M 3 := by
    simp only [oscDeformP3, oscDeformP4, Complex.real_smul]
    norm_num
  have h34 := h3.if_le h4 (by norm_num) (by norm_num) hj34
  have hj23 : oscDeformP2 γ M 2 = if (2 : ℝ) ≤ 3 then oscDeformP3 γ M 2 else oscDeformP4 γ M 2 := by
    rw [ite_eq_left_iff.mpr (by norm_num)]
    simp only [oscDeformP2, oscDeformP3, Complex.real_smul]
    norm_num
  have h234 := h2.if_le h34 (by norm_num) (by norm_num) hj23
  have hj12 : oscDeformP1 γ 1 =
      if (1 : ℝ) ≤ 2 then oscDeformP2 γ M 1
      else if (1 : ℝ) ≤ 3 then oscDeformP3 γ M 1 else oscDeformP4 γ M 1 := by
    rw [ite_eq_left_iff.mpr (by norm_num)]
    simp only [oscDeformP1, oscDeformP2, circleMap, Complex.real_smul, mul_one]
    rw [Complex.exp_pi_mul_I]
    push_cast
    ring
  exact (h1.if_le h234 (by norm_num) (by norm_num) hj12).congr fun t _ ↦ by
    dsimp only [oscDeformCurve]

private theorem oscDeformCurve_mem_domain {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (M : ℝ)
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 4) :
    oscDeformCurve γ M t ∈ Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)} ∧
      0 ≤ (oscDeformCurve γ M t).im := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hr0 := oscDeformR_pos hγ0 hγπ
  have hrh := oscDeformR_lt_half_sub_cos hγ0 hγπ
  have hr_lt : oscDeformR γ < min (1 - Real.cos γ) (1 + Real.cos γ) := by
    rw [min_eq_left (by linarith [hc_nn])]; linarith [hcos.2]
  have hup_mem (z : ℂ) (hz : z ∈ oscUpperHalf) :
      z ∈ Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)} ∧ 0 ≤ z.im :=
    ⟨⟨oscUpperHalf_subset_jacobiMidSlitDomain hz,
      fun h0 ↦ (mem_oscUpperHalf_iff.mp hz).ne' (by rw [Set.mem_singleton_iff.mp h0]; simp)⟩,
      (mem_oscUpperHalf_iff.mp hz).le⟩
  dsimp only [oscDeformCurve]
  by_cases ht1 : t ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h)]
    have him : (oscDeformP1 γ t).im = oscDeformR γ * Real.sin (Real.pi * t) := by
      simp only [oscDeformP1, circleMap, Complex.add_im, Complex.ofReal_im, zero_add]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
    refine ⟨⟨Polynomial.ball_subset_jacobiMidSlitDomain (x := Real.cos γ)
        (r := min (1 - Real.cos γ) (1 + Real.cos γ)) le_rfl ?_, fun h0 ↦ ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, oscDeformP1, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hr0]
      exact hr_lt
    · have hnorm := congrArg norm (sub_eq_zero.mpr h0)
      rw [oscDeformP1, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr0,
        norm_zero] at hnorm
      exact hr0.ne' hnorm
    · rw [him]
      exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht1))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1)]
    by_cases ht2 : t ≤ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h)]
      have him : 0 < (oscDeformP2 γ M t).im := by
        have hzM := mem_oscUpperHalf_iff.mp (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ M)
        simp only [oscDeformP2, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        nlinarith [not_le.mp ht1]
      exact hup_mem _ (mem_oscUpperHalf_iff.mpr him)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht2)]
      by_cases ht3 : t ≤ 3
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht3 h)]
        exact hup_mem _ (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ (M * (5 - 2 * t)))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht3)]
        rcases eq_or_lt_of_le ht.2 with rfl | ht4
        · have h4 : oscDeformP4 γ M 4 = ((Real.cos γ + oscDeformR γ : ℝ) : ℂ) := by
            simp only [oscDeformP4, Complex.real_smul]
            push_cast
            ring
          rw [h4]
          refine ⟨⟨Polynomial.mem_jacobiMidSlitDomain_iff.mpr (Or.inr ⟨by
              simp only [Complex.ofReal_re]; linarith [hcos.1, hr0],
              by simp only [Complex.ofReal_re]; linarith [hcos.2, hrh]⟩), fun h0 ↦ hr0.ne' (by
              have hre := congrArg Complex.re h0
              simp only [Complex.ofReal_re] at hre; linarith)⟩, by simp⟩
        · have him : 0 < (oscDeformP4 γ M t).im := by
            have hzM := mem_oscUpperHalf_iff.mp (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ (-M))
            simp only [oscDeformP4, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            nlinarith
          exact hup_mem _ (mem_oscUpperHalf_iff.mpr him)

private theorem isNullHomologous_oscDeformCurve {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (M : ℝ) :
    TauCeti.Contour.IsNullHomologous (oscDeformCurve γ M) 0 4
      (Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)}) := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro w hw
  refine (isPiecewiseC1On_oscDeformCurve hγ0 hγπ M).windingNumber_eq_zero_of_ray
    (oscDeformCurve_closed γ M) (v := -Complex.I) (by simp) fun c hc hmem ↦ ?_
  rcases hmem with ⟨t, ht, hteq⟩
  have hdom := oscDeformCurve_mem_domain hγ0 hγπ M ht
  have hw_im : w.im = 0 := by
    by_contra him0
    exact hw ⟨Polynomial.mem_jacobiMidSlitDomain_iff.mpr (Or.inl him0),
      fun h0 ↦ him0 (by rw [Set.mem_singleton_iff.mp h0]; simp)⟩
  have him_eq := congrArg Complex.im hteq
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re, hw_im, zero_add] at him_eq
  have hc0 : c = 0 := by linarith [hdom.2]
  subst hc0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hteq
  rw [← hteq] at hw
  exact hw hdom.1

private theorem oscDeform_contour_eq (n : ℕ) (α β : ℝ) {γ M : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hM : 0 < M) :
    (∫ θ in (0 : ℝ)..Real.pi,
        deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) θ *
          jacobiMidIntegrand n α β (Real.cos γ)
            (circleMap (Real.cos γ : ℂ) (oscDeformR γ) θ)) +
      (∫ s in (0 : ℝ)..1,
        (oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) *
          jacobiMidIntegrand n α β (Real.cos γ)
            ((1 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) +
              (s : ℝ) • oscSteepestZ γ M)) -
      (Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) *
        ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) +
      (∫ s in (0 : ℝ)..1,
        (((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M)) *
          jacobiMidIntegrand n α β (Real.cos γ)
            ((1 - s : ℝ) • oscSteepestZ γ (-M) +
              (s : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ))) = 0 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  let Ω := Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)}
  let F := jacobiMidIntegrand n α β (Real.cos γ)
  have hΩ_open : IsOpen Ω := Polynomial.isOpen_jacobiMidSlitDomain.sdiff isClosed_singleton
  have hpc1 := isPiecewiseC1On_oscDeformCurve hγ0 hγπ M
  have h_in : ∀ t ∈ Set.uIcc (0 : ℝ) 4, oscDeformCurve γ M t ∈ Ω :=
    fun t ht ↦ (oscDeformCurve_mem_domain hγ0 hγπ M ht).1
  have hF_diff : DifferentiableOn ℂ F Ω := differentiableOn_jacobiMidIntegrand n α β (Real.cos γ)
  have hcauchy := TauCeti.Contour.homologyCauchyTheorem hΩ_open (oscDeformCurve γ M) 0 4
    hpc1 h_in (oscDeformCurve_closed γ M) hF_diff (isNullHomologous_oscDeformCurve hγ0 hγπ M)
  have h_int (a b : ℝ) (hab : Set.uIcc a b ⊆ Set.uIcc 0 4) :
      IntervalIntegrable (fun t ↦ deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t))
        volume a b := by
    have hd := (hpc1.mono hab).intervalIntegrable_deriv
    have hcont : ContinuousOn (fun t ↦ F (oscDeformCurve γ M t)) (Set.uIcc a b) :=
      hF_diff.continuousOn.comp (hpc1.mono hab).continuousOn fun t ht ↦ h_in t (hab ht)
    simpa [smul_eq_mul, mul_comm] using hd.continuousOn_mul hcont
  have hsub01 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 4 :=
    Set.uIcc_subset_uIcc (by norm_num) (by norm_num)
  have hsub12 : Set.uIcc (1 : ℝ) 2 ⊆ Set.uIcc 0 4 :=
    Set.uIcc_subset_uIcc (by norm_num) (by norm_num)
  have hsub23 : Set.uIcc (2 : ℝ) 3 ⊆ Set.uIcc 0 4 :=
    Set.uIcc_subset_uIcc (by norm_num) (by norm_num)
  have hsub34 : Set.uIcc (3 : ℝ) 4 ⊆ Set.uIcc 0 4 :=
    Set.uIcc_subset_uIcc (by norm_num) (by norm_num)
  have hsplit : (∫ t in (0 : ℝ)..4, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
      (∫ t in (0 : ℝ)..1, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) +
      (∫ t in (1 : ℝ)..2, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) +
      (∫ t in (2 : ℝ)..3, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) +
      (∫ t in (3 : ℝ)..4, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (h_int 0 1 hsub01) (h_int 1 2 hsub12),
      intervalIntegral.integral_add_adjacent_intervals
        ((h_int 0 1 hsub01).trans (h_int 1 2 hsub12)) (h_int 2 3 hsub23),
      intervalIntegral.integral_add_adjacent_intervals
        (((h_int 0 1 hsub01).trans (h_int 1 2 hsub12)).trans (h_int 2 3 hsub23))
        (h_int 3 4 hsub34)]
  have hpiece_eq (a b : ℝ) (hab : a ≤ b) (P : ℝ → ℂ)
      (heq : ∀ t ∈ Set.Ioo a b, oscDeformCurve γ M t = P t) :
      (∫ t in a..b, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
        ∫ t in a..b, deriv P t * F (P t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a),
      compl_mem_ae_iff.mpr (measure_singleton b)] with t hta htb hmem
    rw [Set.uIoc_of_le hab] at hmem
    have ht_ioo : t ∈ Set.Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    have hev : oscDeformCurve γ M =ᶠ[𝓝 t] P :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_ioo) heq
    rw [smul_eq_mul, hev.deriv_eq, heq t ht_ioo]
  have hp1 : (∫ t in (0 : ℝ)..1, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
      ∫ θ in (0 : ℝ)..Real.pi, deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) θ *
        F (circleMap (Real.cos γ : ℂ) (oscDeformR γ) θ) := by
    rw [hpiece_eq 0 1 zero_le_one (oscDeformP1 γ) fun t ht ↦
      ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) θ *
        F (circleMap (Real.cos γ : ℂ) (oscDeformR γ) θ)) Real.pi_ne_zero (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hcomp
    have hderiv (t : ℝ) : deriv (oscDeformP1 γ) t =
        Real.pi • deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) (Real.pi * t) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * s))
          (Real.pi • (circleMap 0 (oscDeformR γ) (Real.pi * t) * Complex.I)) t :=
        (hasDerivAt_circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * t)).scomp t
          (by simpa using (hasDerivAt_id t).const_mul Real.pi)
      have hd2 := (hasDerivAt_circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * t)).deriv
      rw [show oscDeformP1 γ = fun s ↦ circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * s)
        from rfl, hd1.deriv, hd2]
    have hcongr : (∫ t in (0 : ℝ)..1, deriv (oscDeformP1 γ) t * F (oscDeformP1 γ t)) =
        Real.pi • ∫ t in (0 : ℝ)..1,
          deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) (Real.pi * t) *
            F (circleMap (Real.cos γ : ℂ) (oscDeformR γ) (Real.pi * t)) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hderiv t, smul_mul_assoc, oscDeformP1]
    rw [hcongr, hcomp, smul_smul, mul_inv_cancel₀ Real.pi_ne_zero, one_smul]
  have hp2 : (∫ t in (1 : ℝ)..2, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
      ∫ s in (0 : ℝ)..1,
        (oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) *
          F ((1 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) +
            (s : ℝ) • oscSteepestZ γ M) := by
    rw [hpiece_eq 1 2 (by norm_num) (oscDeformP2 γ M) (fun t ht ↦ by
      dsimp only [oscDeformCurve]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)])]
    have hderiv (t : ℝ) : deriv (oscDeformP2 γ M) t =
        oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ))
          ((-1 : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) t := by
        simpa using ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).smul_const
          ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1 : ℝ) • oscSteepestZ γ M)
          ((1 : ℝ) • oscSteepestZ γ M) t := by
        simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).smul_const
          (oscSteepestZ γ M)
      have hsum : HasDerivAt (oscDeformP2 γ M)
          ((-1 : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) +
            (1 : ℝ) • oscSteepestZ γ M) t := h1.add h2
      rw [hsum.deriv]
      simp; ring
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ (oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) *
        F ((1 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) + (s : ℝ) • oscSteepestZ γ M))
      (1 : ℝ) (a := 1) (b := 2)
    rw [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpt : oscDeformP2 γ M t =
        (1 - (t - 1) : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) +
          (t - 1 : ℝ) • oscSteepestZ γ M := by
      simp only [oscDeformP2, Complex.real_smul]; push_cast; ring
    rw [hderiv t, hpt]
  have hp3 : (∫ t in (2 : ℝ)..3, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
      -(Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) *
        ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) := by
    rw [hpiece_eq 2 3 (by norm_num) (oscDeformP3 γ M) (fun t ht ↦ by
      dsimp only [oscDeformCurve]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [ht.1]))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)])]
    let g : ℝ → ℂ := fun u ↦ deriv (oscSteepestZ γ) u * F (oscSteepestZ γ u)
    have hderiv (t : ℝ) : deriv (oscDeformP3 γ M) t =
        (-2 * M) • deriv (oscSteepestZ γ) (M * (5 - 2 * t)) := by
      have hf : HasDerivAt (fun s : ℝ ↦ M * (5 - 2 * s)) (-2 * M) t :=
        (((hasDerivAt_const t (5 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
          M).congr_deriv (by ring)
      have hz := ((differentiable_oscSteepestZ hγ0 hlt) (M * (5 - 2 * t))).hasDerivAt.scomp t hf
      rw [show oscDeformP3 γ M = oscSteepestZ γ ∘ fun s ↦ M * (5 - 2 * s) from rfl, hz.deriv]
    have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := 2) (b := 3) (f := fun t : ℝ ↦ M * (5 - 2 * t)) (f' := fun _ ↦ -2 * M) (g := g)
      (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      (fun t _ ↦
        (((hasDerivAt_const t (5 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
          M).congr_deriv (by ring))
      (fun _ _ ↦ by linarith)
    rw [show M * (5 - 2 * (2 : ℝ)) = M by ring,
      show M * (5 - 2 * (3 : ℝ)) = -M by ring, intervalIntegral.integral_symm (-M) M] at hcov
    have hcongr1 : (∫ t in (2 : ℝ)..3, deriv (oscDeformP3 γ M) t * F (oscDeformP3 γ M t)) =
        ∫ t in (2 : ℝ)..3, (-2 * M) • (g ∘ fun t : ℝ ↦ M * (5 - 2 * t)) t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [g, Function.comp_apply, oscDeformP3]
        rw [hderiv t, smul_mul_assoc]
    have hcongr2 : (∫ u in (-M)..M, g u) =
        ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) *
          (Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
            (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hup := oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u
      have hF : F (oscSteepestZ γ u) =
          Complex.exp (-(n : ℂ) * oscPhase γ (oscSteepestZ γ u)) *
            oscAmplitude α β γ (oscSteepestZ γ u) := by
        simpa [F, jacobiMidIntegrand_def] using
          (cexp_neg_nat_mul_oscPhase_mul_oscAmplitude α β γ n hup).symm
      have hw : oscPhase γ (oscSteepestZ γ u) = oscPhase γ (oscSaddlePlus γ) + (u : ℂ) ^ 2 := by
        have hsq := oscW_sq hγ0 hlt hup
        rw [oscW_oscSteepestZ hγ0 hγπ u] at hsq
        linear_combination -hsq
      have hmul := deriv_oscW_mul_deriv_oscSteepestZ hγ0 hγπ u
      dsimp only [g]
      rw [hF, hw, mul_add, Complex.exp_add, eq_inv_of_mul_eq_one_right hmul]
      ring
    rw [hcongr1, hcov, hcongr2, intervalIntegral.integral_const_mul]
  have hp4 : (∫ t in (3 : ℝ)..4, deriv (oscDeformCurve γ M) t • F (oscDeformCurve γ M t)) =
      ∫ s in (0 : ℝ)..1,
        (((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M)) *
          F ((1 - s : ℝ) • oscSteepestZ γ (-M) +
            (s : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)) := by
    rw [hpiece_eq 3 4 (by norm_num) (oscDeformP4 γ M) (fun t ht ↦ by
      dsimp only [oscDeformCurve]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [ht.1]))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [ht.1]))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.1))])]
    have hderiv (t : ℝ) : deriv (oscDeformP4 γ M) t =
        ((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (4 - s : ℝ) • oscSteepestZ γ (-M))
          ((-1 : ℝ) • oscSteepestZ γ (-M)) t := by
        simpa using ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)).smul_const
          (oscSteepestZ γ (-M))
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - 3 : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ))
          ((1 : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)) t := by
        simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t (3 : ℝ))).smul_const
          ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)
      have hsum : HasDerivAt (oscDeformP4 γ M)
          ((-1 : ℝ) • oscSteepestZ γ (-M) +
            (1 : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)) t := h1.add h2
      rw [hsum.deriv]
      simp; ring
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ (((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M)) *
        F ((1 - s : ℝ) • oscSteepestZ γ (-M) + (s : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)))
      (3 : ℝ) (a := 3) (b := 4)
    rw [sub_self, show (4 : ℝ) - 3 = 1 by norm_num] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpt : oscDeformP4 γ M t =
        (1 - (t - 3) : ℝ) • oscSteepestZ γ (-M) +
          (t - 3 : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ) := by
      simp only [oscDeformP4, Complex.real_smul]; push_cast; ring
    rw [hderiv t, hpt]
  rw [hsplit, hp1, hp2, hp3, hp4] at hcauchy
  dsimp only [F] at hcauchy
  linear_combination hcauchy

private theorem tendsto_oscDeform_seg (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) {z_end : ℝ → ℂ} {a₀ c_lim : ℝ}
    (ha₀ : a₀ ∈ Set.Ioo (-1 : ℝ) 1) (_ha₀_ne : a₀ ≠ Real.cos γ)
    (hlim : Tendsto z_end atTop (𝓝 (c_lim : ℂ)))
    (hx_off : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - s) * a₀ + s * c_lim ∈ Set.Ioo (-1 : ℝ) 1 ∧ (1 - s) * a₀ + s * c_lim ≠ Real.cos γ)
    (hz_norm : ∀ M : ℝ, ‖z_end M‖ ≤ 1 + Real.sqrt 2)
    (hz_im : ∀ M : ℝ, 0 < (z_end M).im)
    (hden_ev : ∀ᶠ M in atTop, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      oscDeformR γ ≤ ‖(1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M - (Real.cos γ : ℂ)‖) :
    ∃ R : ℂ, R.im = 0 ∧
      Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (z_end M - (a₀ : ℂ)) * jacobiMidIntegrand n α β (Real.cos γ)
          ((1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M)) atTop (𝓝 R) := by
  have hr0 := oscDeformR_pos hγ0 hγπ
  let F := jacobiMidIntegrand n α β (Real.cos γ)
  let x : ℝ → ℝ := fun s ↦ (1 - s) * a₀ + s * c_lim
  let L : ℝ → ℂ := fun s ↦
    if s ∈ Set.Ioo (0 : ℝ) 1 then ((c_lim - a₀ : ℝ) : ℂ) * F (x s : ℂ) else 0
  have hL_im : (∫ s in (0 : ℝ)..1, L s).im = 0 := by
    let L_real : ℝ → ℝ := fun s ↦
      if s ∈ Set.Ioo (0 : ℝ) 1 then
        (c_lim - a₀) * ((1 - x s) ^ ((n : ℝ) + α) * (1 + x s) ^ ((n : ℝ) + β) /
          (x s - Real.cos γ) ^ (n + 1))
      else 0
    have hcongr : (∫ s in (0 : ℝ)..1, L s) = ∫ s in (0 : ℝ)..1, (L_real s : ℂ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [L, L_real]
      split_ifs with hs
      · have hmem := (hx_off s hs).1
        have h1 : 0 ≤ 1 - x s := by linarith [hmem.2]
        have h2 : 0 ≤ 1 + x s := by linarith [hmem.1]
        have h1c : ((1 - (x s : ℂ)) ^ ((n : ℂ) + α)) =
            (((1 - x s) ^ ((n : ℝ) + α) : ℝ) : ℂ) := by
          rw [show (1 : ℂ) - (x s : ℂ) = ((1 - x s : ℝ) : ℂ) by push_cast; ring,
            show (n : ℂ) + (α : ℂ) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow h1]
        have h2c : ((1 + (x s : ℂ)) ^ ((n : ℂ) + β)) =
            (((1 + x s) ^ ((n : ℝ) + β) : ℝ) : ℂ) := by
          rw [show (1 : ℂ) + (x s : ℂ) = ((1 + x s : ℝ) : ℂ) by push_cast; ring,
            show (n : ℂ) + (β : ℂ) = (((n : ℝ) + β : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_cpow h2]
        dsimp only [F]; rw [jacobiMidIntegrand_def, h1c, h2c]
        push_cast; ring
      · simp
    rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_im]
  refine ⟨∫ s in (0 : ℝ)..1, L s, hL_im, ?_⟩
  let K : ℝ := (1 + Real.sqrt 2 + 1) *
    ((2 + Real.sqrt 2) ^ ((n : ℝ) + α) * (2 + Real.sqrt 2) ^ ((n : ℝ) + β) /
      oscDeformR γ ^ (n + 1))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards with M
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_uIoc
    rw [Set.uIoc_of_le zero_le_one] at hs
    have him : 0 < ((1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M).im := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_zero, zero_add]
      exact mul_pos hs.1 (hz_im M)
    have hmem : (1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M ∈
        Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)} :=
      ⟨oscUpperHalf_subset_jacobiMidSlitDomain (mem_oscUpperHalf_iff.mpr him),
        fun h0 ↦ him.ne' (by rw [Set.mem_singleton_iff.mp h0]; simp)⟩
    have hF_at : ContinuousAt F ((1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M) :=
      ((differentiableOn_jacobiMidIntegrand n α β (Real.cos γ)).continuousOn.continuousWithinAt
        hmem).continuousAt
        ((Polynomial.isOpen_jacobiMidSlitDomain.sdiff isClosed_singleton).mem_nhds hmem)
    have hpath : Continuous (fun t : ℝ ↦ (1 - t : ℝ) • (a₀ : ℂ) + (t : ℝ) • z_end M) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcomp_at : ContinuousAt
        (fun t : ℝ ↦ (z_end M - (a₀ : ℂ)) * F ((1 - t : ℝ) • (a₀ : ℂ) + (t : ℝ) • z_end M)) s :=
      continuousAt_const.mul
        (ContinuousAt.comp (f := fun t : ℝ ↦ (1 - t : ℝ) • (a₀ : ℂ) + (t : ℝ) • z_end M)
          hF_at (hpath.continuousAt (x := s)))
    exact hcomp_at.continuousWithinAt
  · filter_upwards [hden_ev] with M hden_M
    filter_upwards with s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    let z := (1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M
    have ha₀_le1 : ‖(a₀ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr ⟨ha₀.1.le, ha₀.2.le⟩)
    have hz_le : ‖z‖ ≤ 1 + Real.sqrt 2 := by
      have ha₀_le : ‖(a₀ : ℂ)‖ ≤ 1 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      calc ‖z‖ ≤ ‖(1 - s : ℝ) • (a₀ : ℂ)‖ + ‖(s : ℝ) • z_end M‖ := norm_add_le _ _
        _ = |1 - s| * ‖(a₀ : ℂ)‖ + |s| * ‖z_end M‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (1 - s) * ‖(a₀ : ℂ)‖ + s * ‖z_end M‖ := by
            rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1.le]
        _ ≤ (1 - s) * (1 + Real.sqrt 2) + s * (1 + Real.sqrt 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ha₀_le (by linarith [hs.2]))
              (mul_le_mul_of_nonneg_left (hz_norm M) hs.1.le)
        _ = 1 + Real.sqrt 2 := by ring
    have h1z_le : ‖1 - z‖ ≤ 2 + Real.sqrt 2 :=
      (norm_sub_le (1 : ℂ) z).trans (by simp only [norm_one]; linarith)
    have h2z_le : ‖1 + z‖ ≤ 2 + Real.sqrt 2 :=
      (norm_add_le (1 : ℂ) z).trans (by simp only [norm_one]; linarith)
    have hna : 0 ≤ (n : ℝ) + α := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnb : 0 ≤ (n : ℝ) + β := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnum_le : ‖(1 - z) ^ ((n : ℂ) + α) * (1 + z) ^ ((n : ℂ) + β)‖ ≤
        (2 + Real.sqrt 2) ^ ((n : ℝ) + α) * (2 + Real.sqrt 2) ^ ((n : ℝ) + β) := by
      rw [norm_mul,
        show (n : ℂ) + α = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; rfl,
        show (n : ℂ) + β = (((n : ℝ) + β : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real, Complex.norm_cpow_real]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h1z_le hna)
        (Real.rpow_le_rpow (norm_nonneg _) h2z_le hnb) (by positivity) (by positivity)
    have hdiff_le : ‖z_end M - (a₀ : ℂ)‖ ≤ 1 + Real.sqrt 2 + 1 :=
      (norm_sub_le (z_end M) (a₀ : ℂ)).trans (add_le_add (hz_norm M) ha₀_le1)
    have hF_le : ‖F z‖ ≤ (2 + Real.sqrt 2) ^ ((n : ℝ) + α) * (2 + Real.sqrt 2) ^ ((n : ℝ) + β) /
        oscDeformR γ ^ (n + 1) := by
      dsimp only [F]; rw [jacobiMidIntegrand_def, norm_div, norm_pow]
      exact div_le_div₀ (by positivity) hnum_le (pow_pos hr0 _)
        (pow_le_pow_left₀ hr0.le (hden_M s hs) _)
    rw [norm_mul]
    exact mul_le_mul hdiff_le hF_le (norm_nonneg _) (by positivity)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s _ hs1 hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
    have hL_eq : L s = ((c_lim - a₀ : ℝ) : ℂ) * F (x s : ℂ) := by
      dsimp only [L]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hs_ioo h)
    rw [hL_eq]
    have hx_mem := hx_off s hs_ioo
    have hx_dom : (x s : ℂ) ∈ Polynomial.jacobiMidSlitDomain \ {(Real.cos γ : ℂ)} :=
      ⟨Polynomial.mem_jacobiMidSlitDomain_iff.mpr (Or.inr hx_mem.1),
        fun h0 ↦ hx_mem.2 (by
          have hre := congrArg Complex.re h0
          rw [Complex.ofReal_re, Complex.ofReal_re] at hre
          exact hre)⟩
    have hF_cont : ContinuousAt F (x s : ℂ) :=
      ((differentiableOn_jacobiMidIntegrand n α β (Real.cos γ)).continuousOn.continuousWithinAt
        hx_dom).continuousAt
        ((Polynomial.isOpen_jacobiMidSlitDomain.sdiff isClosed_singleton).mem_nhds hx_dom)
    have ht_diff : Tendsto (fun M : ℝ ↦ z_end M - (a₀ : ℂ)) atTop
        (𝓝 ((c_lim - a₀ : ℝ) : ℂ)) := by
      simpa using hlim.sub tendsto_const_nhds
    have ht_z : Tendsto (fun M : ℝ ↦ (1 - s : ℝ) • (a₀ : ℂ) + (s : ℝ) • z_end M) atTop
        (𝓝 (x s : ℂ)) := by
      have h := (tendsto_const_nhds (x := (1 - s : ℝ) • (a₀ : ℂ))).add (hlim.const_smul s)
      refine h.trans_eq (congrArg 𝓝 ?_)
      simp [x, Complex.real_smul]
    exact ht_diff.mul (hF_cont.tendsto.comp ht_z)

private theorem tendsto_oscDeform_seg2 (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    ∃ R₂ : ℂ, R₂.im = 0 ∧
      Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) *
          jacobiMidIntegrand n α β (Real.cos γ)
            ((1 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) + (s : ℝ) • oscSteepestZ γ M))
        atTop (𝓝 R₂) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hc_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
  have hr0 := oscDeformR_pos hγ0 hγπ
  have hr6 := oscDeformR_le_sixth γ
  have hrh := oscDeformR_lt_half_sub_cos hγ0 hγπ
  let c₀ : ℝ := Real.cos γ - oscDeformR γ
  have hc₀_mem : c₀ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith [hcos.2]⟩
  refine tendsto_oscDeform_seg n hn α β hα hβ hγ0 hγπ (c_lim := -1) hc₀_mem
    (by dsimp [c₀]; linarith) (by simpa using tendsto_oscSteepestZ_atTop γ) (fun s hs ↦ ?_)
    (norm_oscSteepestZ_le γ)
    (fun M ↦ mem_oscUpperHalf_iff.mp (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ M)) ?_
  · have hs0 := hs.1; have hs1 := hs.2
    exact ⟨⟨by nlinarith [hc₀_mem.1], by nlinarith [hc₀_mem.2]⟩,
      by dsimp [c₀]; nlinarith [hcos.1]⟩
  · have hev : ∀ᶠ M in atTop, ‖oscSteepestZ γ M - (-1 : ℂ)‖ < 1 / 2 := by
      simpa [Complex.dist_eq] using
        (tendsto_oscSteepestZ_atTop γ).eventually (Metric.ball_mem_nhds (-1 : ℂ) (by norm_num))
    filter_upwards [hev] with M hM s hs
    have hzm_re : (oscSteepestZ γ M).re < -1 / 2 := by
      have h1 := (Complex.abs_re_le_norm (oscSteepestZ γ M - (-1 : ℂ))).trans_lt hM
      rw [abs_lt] at h1
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at h1
      linarith
    let z := (1 - s : ℝ) • (c₀ : ℂ) + (s : ℝ) • oscSteepestZ γ M
    have hzc_re : oscDeformR γ ≤ Real.cos γ - z.re := by
      have hc₀_diff : Real.cos γ - c₀ = oscDeformR γ := by dsimp [c₀]; ring
      have hz_re : z.re = (1 - s) * c₀ + s * (oscSteepestZ γ M).re := by
        simp [z, Complex.real_smul]
      rw [hz_re]
      nlinarith [hs.1, hs.2, hc_nn]
    have h1 : oscDeformR γ ≤ |(z - (Real.cos γ : ℂ)).re| := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_of_neg (by linarith)]; linarith
    exact h1.trans (Complex.abs_re_le_norm (z - (Real.cos γ : ℂ)))

private theorem tendsto_oscDeform_seg4 (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    ∃ R₄ : ℂ, R₄.im = 0 ∧
      Tendsto (fun M : ℝ ↦ ∫ s in (0 : ℝ)..1,
        (((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M)) *
          jacobiMidIntegrand n α β (Real.cos γ)
            ((1 - s : ℝ) • oscSteepestZ γ (-M) +
              (s : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ)))
        atTop (𝓝 R₄) := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hr0 := oscDeformR_pos hγ0 hγπ
  have hrh := oscDeformR_lt_half_sub_cos hγ0 hγπ
  let c₁ : ℝ := Real.cos γ + oscDeformR γ
  have hc₁_mem : c₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by dsimp [c₁]; linarith [hcos.1],
    by dsimp [c₁]; linarith [hcos.2]⟩
  have hlim : Tendsto (fun M : ℝ ↦ oscSteepestZ γ (-M)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    ((tendsto_oscSteepestZ_atBot γ).comp tendsto_neg_atTop_atBot).trans_eq (by simp)
  have hev : ∀ᶠ M in atTop, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      oscDeformR γ ≤ ‖(1 - s : ℝ) • (c₁ : ℂ) + (s : ℝ) • oscSteepestZ γ (-M) -
        (Real.cos γ : ℂ)‖ := by
    have h1c : 0 < 1 - Real.cos γ := by linarith [hcos.2]
    have hM_ev : ∀ᶠ M in atTop, ‖oscSteepestZ γ (-M) - (1 : ℂ)‖ < (1 - Real.cos γ) / 2 := by
      simpa [Complex.dist_eq] using
        hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) (half_pos h1c))
    filter_upwards [hM_ev] with M hM s hs
    have hzm_re : (1 + Real.cos γ) / 2 < (oscSteepestZ γ (-M)).re := by
      have h1 := (Complex.abs_re_le_norm (oscSteepestZ γ (-M) - (1 : ℂ))).trans_lt hM
      rw [abs_lt] at h1
      simp only [Complex.sub_re, Complex.one_re] at h1
      linarith
    let z := (1 - s : ℝ) • (c₁ : ℂ) + (s : ℝ) • oscSteepestZ γ (-M)
    have hzc_re : oscDeformR γ ≤ z.re - Real.cos γ := by
      have hc₁_diff : c₁ - Real.cos γ = oscDeformR γ := by dsimp [c₁]; ring
      have hz_re : z.re = (1 - s) * c₁ + s * (oscSteepestZ γ (-M)).re := by
        simp [z, Complex.real_smul]
      rw [hz_re]
      nlinarith [hs.1, hs.2]
    have h1 : oscDeformR γ ≤ |(z - (Real.cos γ : ℂ)).re| := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_of_nonneg (by linarith)]; linarith
    exact h1.trans (Complex.abs_re_le_norm (z - (Real.cos γ : ℂ)))
  obtain ⟨R, hR_im, hR_lim⟩ := tendsto_oscDeform_seg n hn α β hα hβ hγ0 hγπ hc₁_mem
    (by dsimp [c₁]; linarith) hlim (fun s hs ↦ by
      have hs0 := hs.1; have hs1 := hs.2
      exact ⟨⟨by nlinarith [hc₁_mem.1], by nlinarith [hc₁_mem.2]⟩,
        by dsimp [c₁]; nlinarith [hcos.2]⟩)
    (fun M ↦ norm_oscSteepestZ_le γ (-M))
    (fun M ↦ mem_oscUpperHalf_iff.mp (oscSteepestZ_mem_oscUpperHalf hγ0 hγπ (-M))) hev
  refine ⟨-R, by simp [hR_im], ?_⟩
  refine hR_lim.neg.congr fun M ↦ ?_
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ (oscSteepestZ γ (-M) - (c₁ : ℂ)) * jacobiMidIntegrand n α β (Real.cos γ)
      ((1 - s : ℝ) • (c₁ : ℂ) + (s : ℝ) • oscSteepestZ γ (-M))) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_zero, sub_self] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hpt : (1 - (1 - s) : ℝ) • (c₁ : ℂ) + (1 - s : ℝ) • oscSteepestZ γ (-M) =
      (1 - s : ℝ) • oscSteepestZ γ (-M) + (s : ℝ) • (c₁ : ℂ) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hpt]
  ring

/-- Steepest-descent real-part representation (`\label{Eq:Jc3}`):
for `1 ≤ n`, `-1 < α ≤ 0`, `-1 < β ≤ 0`, `0 < γ ≤ π / 2`,
`P_n^{(α, β)}(cos γ) = 2 * (1 - cos γ)^{-α} * (1 + cos γ)^{-β} * (oscIPlus n α β γ).re`. -/
theorem jacobiPoly_eval_cos_eq_two_mul_re_oscIPlus {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) :
    (jacobiPoly ℝ α β n).eval (Real.cos γ) =
      2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) * (oscIPlus n α β γ).re := by
  have hr0 := oscDeformR_pos hγ0 hγπ
  have hr_lt : oscDeformR γ < 1 - Real.cos γ := by
    have hcos := osc_cos_mem_Ioo hγ0 hγπ
    linarith [oscDeformR_lt_half_sub_cos hγ0 hγπ, hcos.2]
  have hsemi := jacobiPoly_eval_cos_eq_two_mul_re_upper_semicircle n α β hγ0 hγπ hr0 hr_lt
  let pref : ℂ := (-1 : ℂ) ^ n / ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)
  let I_up : ℂ := ∫ θ in (0 : ℝ)..Real.pi,
    deriv (circleMap (Real.cos γ : ℂ) (oscDeformR γ)) θ *
      jacobiMidIntegrand n α β (Real.cos γ)
        (circleMap (Real.cos γ : ℂ) (oscDeformR γ) θ)
  let seg₂ : ℝ → ℂ := fun M ↦ ∫ s in (0 : ℝ)..1,
    (oscSteepestZ γ M - ((Real.cos γ - oscDeformR γ : ℝ) : ℂ)) *
      jacobiMidIntegrand n α β (Real.cos γ)
        ((1 - s : ℝ) • ((Real.cos γ - oscDeformR γ : ℝ) : ℂ) + (s : ℝ) • oscSteepestZ γ M)
  let seg₄ : ℝ → ℂ := fun M ↦ ∫ s in (0 : ℝ)..1,
    (((Real.cos γ + oscDeformR γ : ℝ) : ℂ) - oscSteepestZ γ (-M)) *
      jacobiMidIntegrand n α β (Real.cos γ)
        ((1 - s : ℝ) • oscSteepestZ γ (-M) + (s : ℝ) • ((Real.cos γ + oscDeformR γ : ℝ) : ℂ))
  let I_sd : ℝ → ℂ := fun M ↦ Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)) *
    ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
      (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u))
  obtain ⟨R₂, hR₂_im, ht₂⟩ := tendsto_oscDeform_seg2 n hn α β hα hβ hγ0 hγπ
  obtain ⟨R₄, hR₄_im, ht₄⟩ := tendsto_oscDeform_seg4 n hn α β hα hβ hγ0 hγπ
  have ht_sd : Tendsto (fun M : ℝ ↦ pref * I_sd M) atTop (𝓝 (oscIPlus n α β γ)) := by
    have hint := integrable_cexp_oscSteepest α β hγ0 hγπ hα hα0 hβ hβ0 hn
    have hind : Tendsto (fun M : ℝ ↦ ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
        (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)))
        atTop (𝓝 (∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) *
          (oscAmplitude α β γ (oscSteepestZ γ u) / deriv (oscW γ) (oscSteepestZ γ u)))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    rw [oscIPlus_def]
    refine (((hind.const_mul (Complex.exp (-(n : ℂ) * oscPhase γ (oscSaddlePlus γ)))).const_mul
      pref).congr' (Eventually.of_forall fun _ ↦ rfl)).trans_eq (congrArg 𝓝 (by
        dsimp only [pref]; ring))
  have hev : ∀ᶠ M in atTop, pref * I_up = pref * I_sd M - pref * seg₂ M - pref * seg₄ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have heq := oscDeform_contour_eq n α β hγ0 hγπ hM
    linear_combination pref * heq
  have hlim_rhs : Tendsto (fun M : ℝ ↦ pref * I_sd M - pref * seg₂ M - pref * seg₄ M) atTop
      (𝓝 (oscIPlus n α β γ - pref * R₂ - pref * R₄)) :=
    (ht_sd.sub (ht₂.const_mul pref)).sub (ht₄.const_mul pref)
  have huniq : pref * I_up = oscIPlus n α β γ - pref * R₂ - pref * R₄ :=
    tendsto_nhds_unique tendsto_const_nhds (hlim_rhs.congr' (EventuallyEq.symm hev))
  have hre_zero (R : ℂ) (hR : R.im = 0) : (pref * R).re = 0 := by
    have hreal : R = (R.re : ℂ) := Complex.ext rfl (by simp [hR])
    let c : ℝ := (-1 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) * Real.pi)
    have hpref_eq : pref = -Complex.I * (c : ℂ) := by
      dsimp only [pref, c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hreal, hpref_eq, mul_assoc, ← Complex.ofReal_mul]
    simp
  have hre_eq : (pref * I_up).re = (oscIPlus n α β γ).re := by
    rw [huniq, Complex.sub_re, Complex.sub_re, hre_zero R₂ hR₂_im, hre_zero R₄ hR₄_im,
      sub_zero, sub_zero]
  rw [hsemi]
  change 2 * (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) * (pref * I_up).re = _
  rw [hre_eq]

/-- Steepest-descent conjugate-sum representation (`\label{Eq:Jc2}`):
for `1 ≤ n`, `-1 < α ≤ 0`, `-1 < β ≤ 0`, `0 < γ ≤ π / 2`,
`P_n^{(α, β)}(cos γ) = (1 - cos γ)^{-α} * (1 + cos γ)^{-β} *`
`(oscIPlus n α β γ + oscIMinus n α β γ).re`. -/
theorem jacobiPoly_eval_cos_eq_oscI_sum {n : ℕ} (hn : 1 ≤ n) {α β γ : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) (hβ : -1 < β) (hβ0 : β ≤ 0) (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) :
    (jacobiPoly ℝ α β n).eval (Real.cos γ) =
      (1 - Real.cos γ) ^ (-α) * (1 + Real.cos γ) ^ (-β) *
        (oscIPlus n α β γ + oscIMinus n α β γ).re := by
  rw [oscIPlus_add_oscIMinus_eq, Complex.ofReal_re,
    jacobiPoly_eval_cos_eq_two_mul_re_oscIPlus hn hα hα0 hβ hβ0 hγ0 hγπ]
  ring

end Papers.arxiv_2508_04520
end
end
