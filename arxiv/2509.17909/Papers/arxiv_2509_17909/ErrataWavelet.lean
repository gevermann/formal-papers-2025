module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.Errata
public import Papers.arxiv_2509_17909.FractionalWaveletDistInversion

import PaperLib.MeasureTheory.Function.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Wavelet and Lizorkin Errata Counterexamples for `arXiv:2509.17909v1`

This module formalizes Counterexamples 4, 5, 6, and 11 for Snježana Maksimović,
*Asymptotic results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`), under standard Lean axioms. Counterexamples for literal `\eqref{anpair}`,
`\eqref{sypair}`, and the double `2π` factor in `\eqref{ivw}` (Counterexample 12) live in
`Papers.arxiv_2509_17909.ErrataWaveletPairings`.

## Main declarations

* **Counterexample 4 (Theorem 4.4 `\label{ivw}`, lines 395–398)**:
  `fourierSymm_gaussianOne_zero`, `erratum_ivw_admissibility_diverges` — for `g = gaussianOne`,
  the admissibility integral diverges near `0`.
* **Counterexample 5 (Lemma 4.4 `\label{lema1}`, lines 413–415)**:
  `erratum_lema1_counterexample` — for every `α ∉ πℤ`, there exists `g ∈ 𝓢₀(ℝ) \ {0}` with
  `∫ M_{frftCsc α} g = 1`, hence `M_{frftCsc α} g ∉ 𝓢₀(ℝ)`.
* **Counterexample 6 (Failure on `𝓢₀'(ℝ)`)**: `erratum_volume_toLizorkin_eq_zero`,
  `erratum_lizorkin_frst_diverges`, `erratum_lizorkin_frwt_diverges` — `volume` and `0` map to
  `0 : 𝓢₀'(ℝ)`, yet their FRST and FRWT differ and diverge from the stated asymptotics.
* **Counterexample 11 (Half-plane inversion misses negative frequencies `\label{ivw}`, lines
  395–398)**: `erratum_ivw_halfplane_misses_negative_frequencies` — for `Real.sin α ≠ 0`,
  `g = lizorkinBumpCenterPos`, and `f = chirpCLM (-frftCot α) (conjSchwartz g) ≠ 0`, `W_g^α f`
  vanishes identically on `ℝ × ℝ⁺` (and `frwtDist α hsin g (f : 𝓢'(ℝ, ℂ)) = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Counterexample 4: Theorem 4.4 (`\label{ivw}`, lines 395–398) -/

/-- Exact value `fourierSymm gaussianOne 0 = (√2)⁻¹`. -/
theorem fourierSymm_gaussianOne_zero :
    fourierSymm gaussianOne 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [fourierSymm_def]
  have hint : (fun x : ℝ ↦ gaussianOne x * Complex.exp (-Complex.I * (x : ℂ) * ((0 : ℝ) : ℂ))) =
      fun x : ℝ ↦ Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x; simp [gaussianOne_apply]
  rw [hint, integral_gaussian_complex (by norm_num : (0 : ℂ).re < (1 : ℂ).re)]
  have hpi : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
  rw [hpi, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Refutation of Theorem 4.4 (`\label{ivw}`, lines 395–398)**: for `g = gaussianOne`,
`w ↦ ‖fourierSymm g w‖² / |w|` has infinite integral near `0` and is not integrable on `ℝ`. -/
theorem erratum_ivw_admissibility_diverges :
    ¬ Integrable (fun w : ℝ ↦ ‖fourierSymm gaussianOne w‖ ^ 2 / |w|) volume ∧
      ∫⁻ w : ℝ, ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) = ⊤ := by
  have hcont : Continuous fun w : ℝ ↦ fourierSymm gaussianOne w := by
    have heq : (fun w : ℝ ↦ fourierSymm gaussianOne w) =
        fun w : ℝ ↦ fourierSymmCLM gaussianOne w := by
      ext w; exact (fourierSymmCLM_apply gaussianOne w).symm
    rw [heq]; exact (fourierSymmCLM gaussianOne).continuous
  have h0_val : ‖fourierSymm gaussianOne 0‖ = (Real.sqrt 2)⁻¹ := by
    rw [fourierSymm_gaussianOne_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h0_pos : 0 < ‖fourierSymm gaussianOne 0‖ / 2 := by rw [h0_val]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ)))
    (‖fourierSymm gaussianOne 0‖ / 2) h0_pos
  let c : ℝ := (‖fourierSymm gaussianOne 0‖ / 2) ^ 2
  have hc_pos : 0 < c := by positivity
  have hle : (Ioo (0 : ℝ) δ).indicator (fun w : ℝ ↦ ENNReal.ofReal (c / w)) ≤
      fun w : ℝ ↦ ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) := fun w ↦ by
    by_cases hw : w ∈ Ioo (0 : ℝ) δ
    · rw [Set.indicator_of_mem hw]
      apply ENNReal.ofReal_le_ofReal
      have hclose := hδ (x := w) (by simpa [Real.dist_eq, abs_of_pos hw.1] using hw.2)
      rw [dist_eq_norm] at hclose
      have hlow : ‖fourierSymm gaussianOne 0‖ / 2 ≤ ‖fourierSymm gaussianOne w‖ := by
        linarith [norm_sub_norm_le (fourierSymm gaussianOne 0) (fourierSymm gaussianOne w),
          norm_sub_rev (fourierSymm gaussianOne 0) (fourierSymm gaussianOne w)]
      rw [abs_of_pos hw.1]
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hlow) hw.1.le
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  have htop_le : ⊤ ≤ ∫⁻ w : ℝ, ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) := by
    calc ⊤ = ENNReal.ofReal c * ∫⁻ w in Ioo (0 : ℝ) δ, (ENNReal.ofReal w)⁻¹ := by
          rw [MeasureTheory.lintegral_Ioo_ofReal_inv_eq_top hδ_pos,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
      _ = ∫⁻ w in Ioo (0 : ℝ) δ, ENNReal.ofReal c * (ENNReal.ofReal w)⁻¹ := by
          rw [lintegral_const_mul _ (by fun_prop)]
      _ = ∫⁻ w in Ioo (0 : ℝ) δ, ENNReal.ofReal (c / w) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun w hw ↦ ?_)
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_inv_of_pos hw.1]
      _ = ∫⁻ w : ℝ, (Ioo (0 : ℝ) δ).indicator (fun w : ℝ ↦ ENNReal.ofReal (c / w)) w :=
          (lintegral_indicator measurableSet_Ioo _).symm
      _ ≤ ∫⁻ w : ℝ, ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) := lintegral_mono hle
  have hlint_top : ∫⁻ w : ℝ, ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) = ⊤ :=
    top_le_iff.mp htop_le
  refine ⟨fun hint ↦ ?_, hlint_top⟩
  have hfin : ∫⁻ w : ℝ, ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|) < ⊤ := by
    have heq : (fun w : ℝ ↦ ENNReal.ofReal (‖fourierSymm gaussianOne w‖ ^ 2 / |w|)) =
        fun w : ℝ ↦ ‖‖fourierSymm gaussianOne w‖ ^ 2 / |w|‖ₑ := by
      ext w
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg (by positivity)]
    rw [heq]; exact hint.2
  rw [hlint_top] at hfin
  exact lt_irrefl ⊤ hfin

/-! ### 2. Counterexample 5: Lemma 4.4 (`\label{lema1}`, lines 413–415) -/

/-- **Refutation of Lemma 4.4 (`\label{lema1}`, lines 413–415)**: for every `α ∉ πℤ`
(`Real.sin α ≠ 0`), there exists a nonzero `g ∈ SchwartzMap.lizorkinSubmodule ℝ` whose
`frftCsc α`-modulation has `∫ M_{c₂} g = 1 ≠ 0`, so
`M_{c₂} g ∉ SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem erratum_lema1_counterexample {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ g ∈ SchwartzMap.lizorkinSubmodule ℝ, g ≠ 0 ∧
      ∫ t : ℝ, modulateCLM (frftCsc α) g t = 1 ∧
      modulateCLM (frftCsc α) g ∉ SchwartzMap.lizorkinSubmodule ℝ := by
  let g_sub := lizorkinOscCsc hsin
  let g : 𝓢(ℝ, ℂ) := (g_sub : 𝓢(ℝ, ℂ))
  have hint1 : ∫ t : ℝ, modulateCLM (frftCsc α) g t = 1 :=
    integral_modulateCLM_lizorkinOscCsc hsin
  have hne : g ≠ 0 := fun h0 ↦ by
    have h0' : ∫ t : ℝ, modulateCLM (frftCsc α) g t = 0 := by simp [h0]
    rw [hint1] at h0'; exact one_ne_zero h0'
  have hnot : modulateCLM (frftCsc α) g ∉ SchwartzMap.lizorkinSubmodule ℝ := fun hmem ↦ by
    have h0' := (SchwartzMap.mem_lizorkinSubmodule_iff).mp hmem 0 Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0'
    rw [hint1] at h0'; exact one_ne_zero h0'
  exact ⟨g, g_sub.2, hne, hint1, hnot⟩

/-! ### 3. Counterexample 6: Failure on `𝓢₀'(ℝ)` (`\eqref{rez1}`) -/

/-- The constant-`1` tempered distribution `volume.toTemperedDistribution` and `0` represent the
same Lizorkin distribution `0 : 𝓢₀'(ℝ)`, hence trivially share `HasLizorkinQuasiasymptoticAtZero`
for every degree `m : ℝ`. -/
theorem erratum_volume_toLizorkin_eq_zero (m : ℝ) :
    TemperedDistribution.toLizorkin (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) = 0 ∧
      HasLizorkinQuasiasymptoticAtZero
        (TemperedDistribution.toLizorkin (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ))) 0 0 m
        (fun _ ↦ 1) := by
  have h0 : TemperedDistribution.toLizorkin (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) = 0 := by
    ext φ
    rw [TemperedDistribution.toLizorkin_apply, Measure.toTemperedDistribution_apply volume]
    have hmem := (SchwartzMap.mem_lizorkinSubmodule_iff).mp φ.2 0 Fin.elim0
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, zero_apply] using hmem
  refine ⟨h0, ?_⟩
  rw [hasLizorkinQuasiasymptoticAtZero_iff, h0]
  refine ⟨Asymptotics.isSlowlyVaryingAtZero_const one_pos, fun φ ↦ ?_⟩
  simp only [zero_apply, mul_zero, dite_eq_ite, ite_self, tendsto_const_nhds_iff]

/-- For `α ∉ πℤ`, the unnormalized FRST of `volume.toTemperedDistribution` at `x = 0`, `ξ = 1 / ε`
converges (up to the chirp phase) to `frftConst α ≠ 0` as `ε → 0⁺`, refuting well-definedness on
`𝓢₀'(ℝ)`, `\eqref{rez1}`, and `\label{te5}`. -/
theorem erratum_lizorkin_frst_diverges {α : ℝ} (hsin : Real.sin α ≠ 0) :
    let g : 𝓢(ℝ, ℂ) := (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ))
    Tendsto (fun ε : ℝ ↦
      Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (frftConst α)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        frstTestSchwartz α g 0 (1 / ε) ∉ SchwartzMap.lizorkinSubmodule ℝ ∧
        frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) 0 (1 / ε) ≠
          frstDist α g (0 : 𝓢'(ℝ, ℂ)) 0 (1 / ε)) ∧
      ¬ Tendsto (fun ε : ℝ ↦
        (((ε ^ (1 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro g
  have heq : ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε) =
        frftConst α * ∫ u : ℝ, star (g u) *
          Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hξ_pos : 0 < 1 / ε := by positivity
    rw [mul_zero, frstDist_def, Measure.toTemperedDistribution_apply volume]
    simp_rw [frstTestSchwartz_apply, frstKernel_def, frftKernel_def]
    have hfactor : (fun t : ℝ ↦ ((|1 / ε| : ℝ) : ℂ) * star (g (1 / ε * (t - 0))) *
        (frftConst α * Complex.exp (Complex.I *
          (((t ^ 2 + (1 / ε) ^ 2 : ℝ) / 2 * frftCot α - t * (1 / ε) * frftCsc α : ℝ) : ℂ)))) =
        fun t : ℝ ↦ (frftConst α *
          Complex.exp (Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ))) *
          (((1 / ε : ℝ) : ℂ) * (star (g ((1 / ε) * t)) *
            Complex.exp (-Complex.I * (frftCsc α : ℂ) * (((1 / ε) * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((frftCot α * ε ^ 2 * ((1 / ε) * t) ^ 2 / 2 : ℝ) : ℂ)))) := by
      ext t
      rw [abs_of_pos hξ_pos, sub_zero]
      have hexp_eq : Complex.exp (Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (frftCsc α : ℂ) * (((1 / ε) * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((frftCot α * ε ^ 2 * ((1 / ε) * t) ^ 2 / 2 : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (((t ^ 2 + (1 / ε) ^ 2 : ℝ) / 2 * frftCot α -
            t * (1 / ε) * frftCsc α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hε.ne']; ring
      rw [← hexp_eq]; ring
    rw [hfactor, integral_const_mul, integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ star (g u) * Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
        Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) (1 / ε)
    simp only [one_div, inv_inv, abs_of_pos hε, Complex.real_smul] at hcomp
    rw [one_div, hcomp]
    have hdiv : ((ε⁻¹ : ℝ) : ℂ) * ((ε : ℂ) * ∫ u : ℝ, star (g u) *
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
        Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ))) =
        ∫ u : ℝ, star (g u) * Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
          Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul]
    rw [hdiv]
    calc Complex.exp (-Complex.I * ((frftCot α * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ)) *
          ((frftConst α * Complex.exp (Complex.I * ((frftCot α * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ))) *
            ∫ u : ℝ, _)
        = frftConst α * (Complex.exp (-Complex.I * ((frftCot α * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((frftCot α * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ))) *
            ∫ u : ℝ, _ := by ring
      _ = frftConst α * ∫ u : ℝ, _ := by
          rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, star (g u) *
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
      Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← integral_conj_exp_lizorkinOscCsc hsin]
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ ‖g u‖)
      (.of_forall fun ε ↦ Continuous.aestronglyMeasurable (by
        have hc0 : Continuous (g : ℝ → ℂ) := g.continuous
        fun_prop))
      (.of_forall fun ε ↦ .of_forall fun u ↦ ?_) g.integrable.norm (.of_forall fun u ↦ ?_)
    · rw [norm_mul, norm_mul, norm_star,
        show -Complex.I * (frftCsc α : ℂ) * (u : ℂ) =
          Complex.I * ((-frftCsc α * u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, mul_one, mul_one]
    · have hcont : Continuous fun ε : ℝ ↦
          Complex.exp (Complex.I * ((frftCot α * ε ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht' := (tendsto_const_nhds (x := star (g u) *
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)))).mul ht
      simpa using ht'
  have htend : Tendsto (fun ε : ℝ ↦
      Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (frftConst α)) := by
    simpa only [mul_one] using (tendsto_const_nhds.mul hlim_int).congr' (EventuallyEq.symm heq)
  refine ⟨htend, ?_, ?_⟩
  · filter_upwards [htend.eventually_ne (frftConst_ne_zero_all α)] with ε hε_ne
    have hfrst_ne : frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) 0 (1 / ε) ≠ 0 := by
      intro h0; apply hε_ne; simp only [mul_zero]; rw [h0, mul_zero]
    refine ⟨fun hmem ↦ hfrst_ne ?_, ?_⟩
    · rw [frstDist_def, Measure.toTemperedDistribution_apply volume]
      have h0 := (SchwartzMap.mem_lizorkinSubmodule_iff).mp hmem 0 Fin.elim0
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using h0
    · simpa only [frstDist_def, zero_apply] using hfrst_ne
  · intro h0
    have hinv : Tendsto (fun ε : ℝ ↦ (((ε ^ (1 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa only [mul_assoc] using h0
    have hε_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hzero_mul := hε_tend.mul hinv
    rw [mul_zero] at hzero_mul
    have hcancel : ∀ᶠ (ε : ℝ) in 𝓝[>] 0, (ε : ℂ) *
        ((((ε ^ (1 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε))) =
        Complex.exp (-Complex.I * ((frftCot α * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε ^ 2 * 0) (1 / ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.rpow_one, mul_one, mul_inv_cancel₀ hε.ne',
        Complex.ofReal_one, one_mul]
    exact frftConst_ne_zero_all α (tendsto_nhds_unique htend (hzero_mul.congr' hcancel))

/-- For `α ∉ πℤ` (in particular `α = π / 4 ∈ (0, π / 2)`), the normalized FRWT of
`volume.toTemperedDistribution` with `M_{c₂} g` at `(0, ε)` converges to `1 ≠ 0` when divided by
`√ε`, refuting `\label{prop1}` and `\label{te3}` on `𝓢₀'(ℝ)`. -/
theorem erratum_lizorkin_frwt_diverges {α : ℝ} (hsin : Real.sin α ≠ 0) :
    let g : 𝓢(ℝ, ℂ) := (lizorkinOscCsc hsin : 𝓢(ℝ, ℂ))
    Tendsto (fun ε : ℝ ↦
      (((Real.sqrt ε : ℝ)⁻¹ : ℝ) : ℂ) *
        frwtKernelDist α (modulateCLM (frftCsc α) g)
          (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε * 0) (ε / 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        frwtKernelDist α (modulateCLM (frftCsc α) g)
          (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) 0 ε ≠
          frwtKernelDist α (modulateCLM (frftCsc α) g) (0 : 𝓢'(ℝ, ℂ)) 0 ε) ∧
      ¬ Tendsto (fun ε : ℝ ↦
        (((ε ^ ((1 : ℝ) + 1 / 2) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * 0) ^ 2 / 2 : ℝ) : ℂ)) *
          frwtKernelDist α (modulateCLM (frftCsc α) g)
            (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε * 0) (ε / 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro g
  have heq : ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      (((Real.sqrt ε : ℝ)⁻¹ : ℝ) : ℂ) *
        frwtKernelDist α (modulateCLM (frftCsc α) g)
          (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε * 0) (ε / 1) =
        ∫ u : ℝ, star (g u) *
          Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
          chirpFun (frftCot α) (ε * u) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [mul_zero, div_one, frwtKernelDist_def, Measure.toTemperedDistribution_apply volume]
    have hfun : (fun t : ℝ ↦ frwtKernelSchwartz α (modulateCLM (frftCsc α) g) 0 ε t) =
        fun t : ℝ ↦ (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) *
          (star (g (t / ε)) * Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((t / ε : ℝ) : ℂ)) *
            chirpFun (frftCot α) t) := by
      ext t
      rw [frwtKernelSchwartz_apply_of_pos α (modulateCLM (frftCsc α) g) 0 hε t, sub_zero,
        modulateCLM_apply, modulateFun_apply, star_mul', ← starRingEnd_apply, ← Complex.exp_conj]
      have hconj :
          Complex.exp ((starRingEnd ℂ) (Complex.I * (frftCsc α : ℂ) * ((t / ε : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((t / ε : ℝ) : ℂ)) := by
        congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hc0 : chirpFun (-frftCot α) 0 = 1 := by simp [chirpFun_apply]
      rw [hconj, hc0, mul_one]; ring
    rw [integral_congr_ae (.of_forall fun t ↦ congrFun hfun t), integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ star (g u) * Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
        chirpFun (frftCot α) (ε * u)) ε⁻¹
    simp only [inv_inv, abs_of_pos hε, Complex.real_smul] at hcomp
    have hsub : ∫ t : ℝ, star (g (t / ε)) *
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((t / ε : ℝ) : ℂ)) *
        chirpFun (frftCot α) t =
        (ε : ℂ) * ∫ u : ℝ, star (g u) *
          Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
          chirpFun (frftCot α) (ε * u) := by
      have heq_t : (fun t : ℝ ↦ star (g (t / ε)) *
          Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((t / ε : ℝ) : ℂ)) *
          chirpFun (frftCot α) t) =
          fun t : ℝ ↦ star (g (ε⁻¹ * t)) *
            Complex.exp (-Complex.I * (frftCsc α : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)) *
            chirpFun (frftCot α) (ε * (ε⁻¹ * t)) := by
        ext t; rw [div_eq_inv_mul, mul_inv_cancel_left₀ hε.ne']
      rw [heq_t, hcomp]
    rw [hsub, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hs : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ * ε = 1 := by
      calc (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ * ε
          = (Real.sqrt ε * Real.sqrt ε) * ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹) := by
            rw [Real.mul_self_sqrt hε.le]; ring
        _ = 1 := by field_simp [(Real.sqrt_pos.mpr hε).ne']
    rw [hs, Complex.ofReal_one, one_mul]
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, star (g u) *
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)) *
      chirpFun (frftCot α) (ε * u)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← integral_conj_exp_lizorkinOscCsc hsin]
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ ‖g u‖)
      (.of_forall fun ε ↦ Continuous.aestronglyMeasurable (by
        simp_rw [chirpFun_apply]
        have hc0 : Continuous (g : ℝ → ℂ) := g.continuous
        fun_prop))
      (.of_forall fun ε ↦ .of_forall fun u ↦ ?_) g.integrable.norm (.of_forall fun u ↦ ?_)
    · rw [norm_mul, norm_mul, norm_star, norm_chirpFun, mul_one,
        show -Complex.I * (frftCsc α : ℂ) * (u : ℂ) =
          Complex.I * ((-frftCsc α * u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    · simp_rw [chirpFun_apply]
      have hcont : Continuous fun ε : ℝ ↦
          Complex.exp (Complex.I * (frftCot α : ℂ) * ((ε * u : ℝ) : ℂ) ^ 2 / 2) := by fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht' := (tendsto_const_nhds (x := star (g u) *
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * (u : ℂ)))).mul ht
      simpa using ht'
  have htend := hlim_int.congr' (EventuallyEq.symm heq)
  refine ⟨htend, ?_, ?_⟩
  · filter_upwards [htend.eventually_ne one_ne_zero] with ε hε_ne
    simp only [mul_zero, div_one, frwtKernelDist_def, zero_apply] at hε_ne ⊢
    intro h0; apply hε_ne; simp [h0]
  · intro h0
    have hε_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hmul := hε_tend.mul h0
    rw [mul_zero] at hmul
    have hcancel : ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
        ((ε : ℝ) : ℂ) * ((((ε ^ ((1 : ℝ) + 1 / 2) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((frftCot α * (ε * 0) ^ 2 / 2 : ℝ) : ℂ)) *
          frwtKernelDist α (modulateCLM (frftCsc α) g)
            (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε * 0) (ε / 1)) =
        (((Real.sqrt ε : ℝ)⁻¹ : ℝ) : ℂ) *
          frwtKernelDist α (modulateCLM (frftCsc α) g)
            (volume.toTemperedDistribution : 𝓢'(ℝ, ℂ)) (ε * 0) (ε / 1) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_one, zero_div]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [Real.rpow_add hε, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      calc ε * (ε * Real.sqrt ε)⁻¹
          = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε * Real.sqrt ε * Real.sqrt ε)⁻¹ := by
            rw [hsq]
        _ = (Real.sqrt ε)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hε).ne']
    exact one_ne_zero (tendsto_nhds_unique htend (hmul.congr' hcancel))

/-! ### 4. Counterexample 11: Half-plane inversion misses negative frequencies -/

/-- **Refutation of half-plane inversion (`\label{ivw}`, lines 395–398) on negative-frequency
signals**: for `g = lizorkinBumpCenterPos ∈ 𝓢₀(ℝ)` (Fourier-supported in `[5/4, 7/4] ⊂ (0, ∞)`),
the signal `f = chirpCLM (-frftCot α) (conjSchwartz g)` is nonzero at `0`, yet
`W_g^α f (x, ξ) = 0` on the entire upper half-plane `ℝ × ℝ⁺`, so `(W_g^α)^* (W_g^α f) = 0 ≠ f`. -/
theorem erratum_ivw_halfplane_misses_negative_frequencies {α : ℝ} (hsin : Real.sin α ≠ 0) :
    let g : 𝓢(ℝ, ℂ) := (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))
    let f : 𝓢(ℝ, ℂ) := chirpCLM (-frftCot α) (conjSchwartz g)
    f ≠ 0 ∧ (∀ x ξ : ℝ, 0 < ξ → frwtFun α g f x ξ = 0) ∧
      frwtDist α hsin g (f : 𝓢'(ℝ, ℂ)) = 0 ∧
      ((2 * Real.pi * waveletAdmissibilityConst g : ℝ)⁻¹ : ℂ) *
        frwtSynthFun α g (fun p : ℝ × ℝ ↦ frwtFun α g f p.1 p.2) 0 ≠ f 0 := by
  intro g f
  have hf0 : f 0 ≠ 0 := by
    simp only [f, chirpCLM_apply, chirpFun_apply, conjSchwartz_apply]
    simp [g, lizorkinBumpCenterPos_apply_zero_ne_zero]
  have hf_ne : f ≠ 0 := fun h0 ↦ hf0 (by simp [h0])
  have hvanish : ∀ x ξ : ℝ, 0 < ξ → frwtFun α g f x ξ = 0 := by
    intro x ξ hξ
    have hcoe : g = SchwartzMap.fourierPhysInvCLM ℝ ℂ psiCenterPos :=
      lizorkinBumpCenterPos_eq_fourierPhysInvCLM
    have hconj_g : ∀ t : ℝ, conjSchwartz g t =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos t := by
      intro t
      rw [conjSchwartz_apply, hcoe, SchwartzMap.fourierPhysInvCLM_apply_eq_integral,
        SchwartzMap.fourierPhysCLM_apply_eq_integral]
      have hint : Integrable (fun w : ℝ ↦
          Complex.exp (Complex.I * (⟪t, w⟫ : ℂ)) • psiCenterPos w) volume := by
        refine (psiCenterPos.integrable (μ := volume)).norm.mono' ?_ (.of_forall fun w ↦ ?_)
        · exact ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).smul
            psiCenterPos.continuous).aestronglyMeasurable
        · rw [norm_smul, RCLike.inner_apply, conj_trivial,
            Complex.norm_exp_I_mul_ofReal, one_mul]
      rw [Module.finrank_self, pow_one, Complex.real_smul, star_mul', ← starRingEnd_apply,
        Complex.conj_ofReal]
      have hconj_int :
          star (∫ w : ℝ, Complex.exp (Complex.I * (⟪t, w⟫ : ℂ)) • psiCenterPos w) =
          ∫ w : ℝ, Complex.exp (-Complex.I * (⟪w, t⟫ : ℂ)) • psiCenterPos w := by
        rw [Complex.star_def, ← Complex.conjCLE_apply]
        change Complex.conjCLE.toContinuousLinearMap
          (∫ w : ℝ, Complex.exp (Complex.I * (⟪t, w⟫ : ℂ)) • psiCenterPos w) = _
        rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        change star (Complex.exp (Complex.I * (⟪t, w⟫ : ℂ)) * psiCenterPos w) =
          Complex.exp (-Complex.I * (⟪w, t⟫ : ℂ)) * psiCenterPos w
        rw [star_mul', star_psiCenterPos, real_inner_comm t w, ← starRingEnd_apply,
          ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hconj_int]
    let h : 𝓢(ℝ, ℂ) :=
      conjSchwartz (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ.ne') g))
    have hnonpos : ∀ w : ℝ, w ≤ 0 → psiCenterPos w = 0 := fun w hw ↦
      psiCenterPos_eq_zero_of_nonpos hw
    have hint0 : ∫ t : ℝ, conjSchwartz g t * h t = 0 := by
      have heq_t : (fun t : ℝ ↦ conjSchwartz g t * h t) = fun t : ℝ ↦
          (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos t * h t) :=
        funext fun t ↦ by rw [hconj_g t, mul_assoc]
      rw [heq_t, integral_const_mul, SchwartzMap.integral_fourierPhysCLM_mul_eq]
      have hzero : ∀ w : ℝ, psiCenterPos w * SchwartzMap.fourierPhysCLM ℝ ℂ h w = 0 := by
        intro w
        by_cases hw : w ≤ 0
        · rw [hnonpos w hw, zero_mul]
        · have hw_pos : 0 < w := lt_of_not_ge hw
          rw [SchwartzMap.fourierPhysCLM_apply_eq_integral]
          have hsub : (fun t : ℝ ↦ Complex.exp (-Complex.I * ⟪t, w⟫) • h t) = fun t : ℝ ↦
              (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * ((t * w : ℝ) : ℂ)) *
                  SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos (ξ⁻¹ * (t - x))) :=
            funext fun t ↦ by
              simp only [h, conjSchwartz_apply, SchwartzMap.compSubConstCLM_apply,
                dilateCLM_apply, dilateFun_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
              rw [← conjSchwartz_apply, hconj_g (ξ⁻¹ * (t - x)), mul_comm w t]; ring
          rw [integral_congr_ae (.of_forall fun t ↦ congrFun hsub t), integral_const_mul,
            ← integral_add_right_eq_self _ x]
          have hshift : (fun y : ℝ ↦ Complex.exp (-Complex.I * (((y + x) * w : ℝ) : ℂ)) *
              SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos (ξ⁻¹ * ((y + x) - x))) =
              fun y : ℝ ↦ Complex.exp (-Complex.I * ((x * w : ℝ) : ℂ)) *
                (Complex.exp (-Complex.I * ((y * w : ℝ) : ℂ)) *
                  SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos (ξ⁻¹ * y)) :=
            funext fun y ↦ by
              rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [integral_congr_ae (.of_forall fun y ↦ congrFun hshift y), integral_const_mul]
          have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦
              Complex.exp (-Complex.I * ((y * w : ℝ) : ℂ)) *
                SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos (ξ⁻¹ * y)) ξ
          simp only [abs_inv, abs_of_pos hξ, Complex.real_smul,
            inv_mul_cancel_left₀ hξ.ne'] at hcomp
          have hF : ∫ u : ℝ, Complex.exp (-Complex.I * (((ξ * u) * w : ℝ) : ℂ)) *
              SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos u =
              SchwartzMap.fourierPhysCLM ℝ ℂ
                (SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos) (ξ * w) := by
            rw [SchwartzMap.fourierPhysCLM_apply_eq_integral]
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
            congr 2; push_cast; ring
          have hsq := SchwartzMap.fourierPhysCLM_fourierPhysCLM_apply ℝ ℂ psiCenterPos (ξ * w)
          rw [Module.finrank_self, pow_one, Complex.real_smul,
            hnonpos (-(ξ * w)) (by linarith [mul_pos hξ hw_pos]), mul_zero] at hsq
          have hint_y : ∫ y : ℝ, Complex.exp (-Complex.I * ((y * w : ℝ) : ℂ)) *
              SchwartzMap.fourierPhysCLM ℝ ℂ psiCenterPos (ξ⁻¹ * y) = 0 := by
            have h1 := congrArg ((ξ : ℂ) * ·) hcomp
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hξ.ne', Complex.ofReal_one,
              one_mul] at h1
            rw [← h1, hF, hsq, mul_zero]
          rw [hint_y, mul_zero, mul_zero, mul_zero]
      rw [integral_congr_ae (.of_forall fun w ↦ hzero w), integral_zero, mul_zero]
    rw [frwtFun_def]
    have heq : (fun t : ℝ ↦ f t * star (g ((t - x) / ξ)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) x) =
        fun t : ℝ ↦ chirpFun (-frftCot α) x * (conjSchwartz g t * h t) := funext fun t ↦ by
      simp only [f, chirpCLM_apply, h, conjSchwartz_apply, SchwartzMap.compSubConstCLM_apply,
        dilateCLM_apply, dilateFun_apply, div_eq_inv_mul]
      calc (chirpFun (-frftCot α) t * star (g t)) * star (g (ξ⁻¹ * (t - x))) *
            chirpFun (frftCot α) t * chirpFun (-frftCot α) x
          = chirpFun (-frftCot α) x * ((chirpFun (frftCot α) t * chirpFun (-frftCot α) t) *
              (star (g t) * star (g (ξ⁻¹ * (t - x))))) := by ring
        _ = _ := by rw [chirpFun_mul_chirpFun_neg, one_mul]
    rw [integral_congr_ae (.of_forall fun t ↦ congrFun heq t), integral_const_mul, hint0,
      mul_zero, mul_zero]
  have hdist0 : frwtDist α hsin g (f : 𝓢'(ℝ, ℂ)) = 0 := by
    ext Φ
    rw [frwtDist_coe_schwartz α hsin g f Φ, zero_apply]
    refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
    by_cases hp : 0 < p.2
    · simp [hp, hvanish p.1 p.2 hp]
    · simp [hp]
  refine ⟨hf_ne, hvanish, hdist0, ?_⟩
  rw [frwtSynthFun_def]
  have hz : (fun p : ℝ × ℝ ↦ if 0 < p.2 then
      frwtFun α g f p.1 p.2 * g ((0 - p.1) / p.2) * chirpFun (-frftCot α) 0 *
        chirpFun (frftCot α) p.1 * ((p.2 ^ 2 : ℝ)⁻¹ : ℂ) else 0) = fun _ ↦ 0 := by
    ext p; by_cases hξ : 0 < p.2 <;> simp [hξ, hvanish p.1 p.2]
  rw [hz, integral_zero, mul_zero, mul_zero]
  exact hf0.symm

end Papers.arxiv_2509_17909
