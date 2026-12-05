module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Schenk, Jacobo Ayensa Jiménez,
   and Ignacio Romero, "Bayesian Calibration and Model Assessment of Cell Migration Dynamics with
   Surrogate Model Integration", arXiv:2509.18998 (v1), https://arxiv.org/abs/2509.18998v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean

/-!
# Live-Cell Profile Error Metrics and Monte Carlo Posterior Predictive Statistics

Formalizes the Section 4.1 and Section 4.2 error metrics, calibration-deviation vs.
Kennedy–O'Hagan model-discrepancy decomposition, and Monte Carlo posterior predictive sample
statistics for glioblastoma cell-migration calibration on $[0, L]$.

## Main declarations

- `Papers.arxiv_2509_18998.profileRelL2Error`: normalized $L^2$ live-cell profile prediction
  error $e = c_{\mathrm{sat}}^{-1} (\int_0^L (\hat{u}(x) - u_{\mathrm{exp}}(x))^2
  \,\mathrm{d}x)^{1/2}$,
  together with `Papers.arxiv_2509_18998.profileRelL2Error_nonneg`,
  `Papers.arxiv_2509_18998.profileRelL2Error_self`,
  `Papers.arxiv_2509_18998.profileRelL2Error_zero_length`,
  `Papers.arxiv_2509_18998.profileRelL2Error_symm`,
  `Papers.arxiv_2509_18998.profileRelL2Error_add_right`,
  `Papers.arxiv_2509_18998.profileRelL2Error_const_mul`,
  `Papers.arxiv_2509_18998.profileRelL2Error_mul_cSat`,
  `Papers.arxiv_2509_18998.profileRelL2Error_const_mul_same`,
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_eLpNorm`,
  `Papers.arxiv_2509_18998.ofReal_profileRelL2Error_eq_eLpNorm`,
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_eLpNorm_of_continuousOn`,
  `Papers.arxiv_2509_18998.profileRelL2Error_triangle_of_memLp`,
  `Papers.arxiv_2509_18998.profileRelL2Error_triangle_of_intervalIntegrable`,
  `Papers.arxiv_2509_18998.profileRelL2Error_triangle`, and
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_zero_iff`.
- `Papers.arxiv_2509_18998.calibrationDeviation`: pointwise calibration deviation
  $d(x) = z(x) - \eta(x; \hat{\theta})$, together with
  `Papers.arxiv_2509_18998.calibrationDeviation_eq_add_of_koh`,
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_calibrationDeviation`,
  `Papers.arxiv_2509_18998.profileRelL2Error_of_koh_without_discrepancy`, and
  `Papers.arxiv_2509_18998.profileRelL2Error_of_koh_with_discrepancy`.
- `Papers.arxiv_2509_18998.besselSampleVariance`,
  `Papers.arxiv_2509_18998.besselSampleStdDev`,
  `Papers.arxiv_2509_18998.mcPredictiveProfile`,
  `Papers.arxiv_2509_18998.mcPredictiveMean`, and
  `Papers.arxiv_2509_18998.mcPredictiveStdDev`: Bessel-corrected sample variance/standard
  deviation and Monte Carlo posterior predictive profile statistics built from
  `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleSumSqDev`.
- `Papers.arxiv_2509_18998.mcPredictiveStdDev_sq_eq_besselSampleVariance_add`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_eq_of_pairwise_cov_zero`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_eq_variance`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_of_iIndepFun`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_pi_gaussianReal`,
  `Papers.arxiv_2509_18998.mcPredictive_two_sigma_band_le`, and
  `Papers.arxiv_2509_18998.mem_mcPredictive_two_sigma_band`: exact noise-mean shift
  decomposition for `mcPredictiveStdDev`, unbiasedness of `besselSampleVariance`, and
  $\bar{u}(x) \pm 2 s_u(x)$ predictive confidence-band bounds.
- `Papers.arxiv_2509_18998.reported_section41_error_strict_chain`,
  `Papers.arxiv_2509_18998.witnessParametricModel`,
  `Papers.arxiv_2509_18998.witnessDiscrepancy`,
  `Papers.arxiv_2509_18998.witnessObsError`,
  `Papers.arxiv_2509_18998.witnessExpProfile`,
  `Papers.arxiv_2509_18998.witnessMcDraws`,
  `Papers.arxiv_2509_18998.witnessMcNoise`,
  `Papers.arxiv_2509_18998.witness_profileRelL2Error_and_deviation`, and
  `Papers.arxiv_2509_18998.witness_mcPredictive_stats`: Section 4.1 numerical ordering
  verification and explicit continuous profile witnesses on $[0, 2]$.

## Source correspondence

From `ex_article.tex` (`arXiv:2509.18998v1`):

- `\label{sec:res}` (Section 4.1, lines 528–548):
  `Papers.arxiv_2509_18998.profileRelL2Error`,
  `Papers.arxiv_2509_18998.profileRelL2Error_def`,
  `Papers.arxiv_2509_18998.profileRelL2Error_nonneg`,
  `Papers.arxiv_2509_18998.profileRelL2Error_self`,
  `Papers.arxiv_2509_18998.profileRelL2Error_symm`,
  `Papers.arxiv_2509_18998.profileRelL2Error_const_mul`,
  `Papers.arxiv_2509_18998.profileRelL2Error_mul_cSat`,
  `Papers.arxiv_2509_18998.profileRelL2Error_const_mul_same`,
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_eLpNorm`,
  `Papers.arxiv_2509_18998.profileRelL2Error_triangle`,
  `Papers.arxiv_2509_18998.profileRelL2Error_eq_zero_iff`,
  `Papers.arxiv_2509_18998.reported_section41_error_strict_chain`, and
  `Papers.arxiv_2509_18998.witness_profileRelL2Error_and_deviation`.
- `\label{eq-koh}` and `\label{fig:inadequacy}` (Section 3.3 line 446 and Section 4.1 lines
  576–580): `Papers.arxiv_2509_18998.calibrationDeviation`,
  `Papers.arxiv_2509_18998.calibrationDeviation_eq_add_of_koh`,
  `Papers.arxiv_2509_18998.profileRelL2Error_of_koh_without_discrepancy`, and
  `Papers.arxiv_2509_18998.profileRelL2Error_of_koh_with_discrepancy`.
- `\label{fig:sampling}` and `\label{fig:discrepancy}` (Section 4.2, lines 688–715):
  `Papers.arxiv_2509_18998.besselSampleVariance`,
  `Papers.arxiv_2509_18998.besselSampleStdDev`,
  `Papers.arxiv_2509_18998.mcPredictiveProfile`,
  `Papers.arxiv_2509_18998.mcPredictiveMean`,
  `Papers.arxiv_2509_18998.mcPredictiveStdDev`,
  `Papers.arxiv_2509_18998.mcPredictiveStdDev_nonneg`,
  `Papers.arxiv_2509_18998.mcPredictiveStdDev_sq`,
  `Papers.arxiv_2509_18998.mcPredictiveStdDev_sq_eq_besselSampleVariance_add`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_eq_of_pairwise_cov_zero`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_eq_variance`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_of_iIndepFun`,
  `Papers.arxiv_2509_18998.integral_besselSampleVariance_pi_gaussianReal`,
  `Papers.arxiv_2509_18998.mcPredictive_two_sigma_band_le`,
  `Papers.arxiv_2509_18998.mem_mcPredictive_two_sigma_band`, and
  `Papers.arxiv_2509_18998.witness_mcPredictive_stats`.

## Formalization Notes

None for the mathematical definitions and identities formalized in this module. (As a minor
editorial note on reported numerical summaries in `arXiv:2509.18998v1` Section 4.1, main-text line
544 states $e = 0.0185$ for the BCED prediction with discrepancy whereas the Figure 4 caption on
line 573 prints $e = 0.0138$; both values lie strictly between $0.0116$ and $0.0326$.)
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Normalized $L^2$ Live-Cell Profile Prediction Error -/

section ProfileRelL2Error

/-- Normalized $L^2$ live-cell profile prediction error
$e = c_{\mathrm{sat}}^{-1} (\int_0^L (\hat{u}(x) - u_{\mathrm{exp}}(x))^2 \,\mathrm{d}x)^{1/2}$
over the spatial migration chamber $[0, L]$. -/
noncomputable def profileRelL2Error (cSat L : ℝ) (uPred uExp : ℝ → ℝ) : ℝ :=
  (1 / cSat) * √(∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2)

/-- Unfolding lemma for `Papers.arxiv_2509_18998.profileRelL2Error`. -/
lemma profileRelL2Error_def (cSat L : ℝ) (uPred uExp : ℝ → ℝ) :
    profileRelL2Error cSat L uPred uExp =
      (1 / cSat) * √(∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2509_18998.profileRelL2Error` for nonnegative saturation
concentration `0 ≤ cSat`. -/
theorem profileRelL2Error_nonneg {cSat : ℝ} (hcSat : 0 ≤ cSat) (L : ℝ) (uPred uExp : ℝ → ℝ) :
    0 ≤ profileRelL2Error cSat L uPred uExp :=
  mul_nonneg (one_div_nonneg.mpr hcSat) (Real.sqrt_nonneg _)

/-- Identical predicted and experimental profiles have zero normalized $L^2$ error. -/
@[simp, grind =]
theorem profileRelL2Error_self (cSat L : ℝ) (u : ℝ → ℝ) :
    profileRelL2Error cSat L u u = 0 := by
  simp [profileRelL2Error_def]

/-- Over a degenerate chamber of length `L = 0`, `profileRelL2Error` vanishes. -/
@[simp, grind =]
theorem profileRelL2Error_zero_length (cSat : ℝ) (uPred uExp : ℝ → ℝ) :
    profileRelL2Error cSat 0 uPred uExp = 0 := by
  simp [profileRelL2Error_def]

/-- Symmetry of `Papers.arxiv_2509_18998.profileRelL2Error` in the predicted and experimental
profiles. -/
theorem profileRelL2Error_symm (cSat L : ℝ) (uPred uExp : ℝ → ℝ) :
    profileRelL2Error cSat L uPred uExp = profileRelL2Error cSat L uExp uPred := by
  simp only [profileRelL2Error_def]
  congr 2
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Translation invariance of `Papers.arxiv_2509_18998.profileRelL2Error` under adding a common
spatial profile `w`. -/
theorem profileRelL2Error_add_right (cSat L : ℝ) (uPred uExp w : ℝ → ℝ) :
    profileRelL2Error cSat L (fun x ↦ uPred x + w x) (fun x ↦ uExp x + w x) =
      profileRelL2Error cSat L uPred uExp := by
  simp [profileRelL2Error_def, add_sub_add_right_eq_sub]

/-- Absolute homogeneity of `Papers.arxiv_2509_18998.profileRelL2Error` under simultaneous
scalar multiplication of `uPred` and `uExp`. -/
theorem profileRelL2Error_const_mul (a cSat L : ℝ) (uPred uExp : ℝ → ℝ) :
    profileRelL2Error cSat L (fun x ↦ a * uPred x) (fun x ↦ a * uExp x) =
      |a| * profileRelL2Error cSat L uPred uExp := by
  simp only [profileRelL2Error_def]
  have hsub :
      (fun x ↦ (a * uPred x - a * uExp x) ^ 2) =
        fun x ↦ a ^ 2 * (uPred x - uExp x) ^ 2 := by
    ext x
    ring
  rw [hsub, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  ring

/-- Inverse scaling of `Papers.arxiv_2509_18998.profileRelL2Error` with respect to the
saturation concentration `cSat`. -/
theorem profileRelL2Error_mul_cSat (k cSat L : ℝ) (uPred uExp : ℝ → ℝ) :
    profileRelL2Error (k * cSat) L uPred uExp =
      (1 / k) * profileRelL2Error cSat L uPred uExp := by
  simp only [profileRelL2Error_def]
  ring

/-- Dimensionless rescaling invariance: multiplying both `cSat` and the profiles `uPred, uExp` by
the same positive concentration scale `0 < k` preserves `profileRelL2Error`. -/
theorem profileRelL2Error_const_mul_same {k : ℝ} (hk : 0 < k) (cSat L : ℝ)
    (uPred uExp : ℝ → ℝ) :
    profileRelL2Error (k * cSat) L (fun x ↦ k * uPred x) (fun x ↦ k * uExp x) =
      profileRelL2Error cSat L uPred uExp := by
  rw [profileRelL2Error_mul_cSat, profileRelL2Error_const_mul, abs_of_pos hk, ← mul_assoc,
    one_div_mul_cancel hk.ne', one_mul]

private lemma memLp_two_restrict_Ioc_of_continuousOn {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 L)) :
    MemLp f 2 (volume.restrict (Ioc 0 L)) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 L)) :=
    (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq hmeas]
  exact ((hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable

private lemma memLp_two_restrict_Ioc_of_intervalIntegrable {L : ℝ} {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 L)))
    (hi : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L) :
    MemLp f 2 (volume.restrict (Ioc 0 L)) :=
  (memLp_two_iff_integrable_sq hm).mpr hi.1

/-- Bridge expressing `Papers.arxiv_2509_18998.profileRelL2Error` via `MeasureTheory.eLpNorm` on
`volume.restrict (Ioc 0 L)` for `0 ≤ L` and square-integrable difference `uPred - uExp`. -/
theorem profileRelL2Error_eq_eLpNorm {cSat L : ℝ} (hL : 0 ≤ L) {uPred uExp : ℝ → ℝ}
    (hLp : MemLp (fun x ↦ uPred x - uExp x) 2 (volume.restrict (Ioc 0 L))) :
    profileRelL2Error cSat L uPred uExp =
      (1 / cSat) *
        (eLpNorm (fun x ↦ uPred x - uExp x) 2 (volume.restrict (Ioc 0 L))).toReal := by
  rw [profileRelL2Error_def, intervalIntegral.integral_of_le hL,
    hLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  have hpow :
      (∫ x in Ioc 0 L, ‖uPred x - uExp x‖ ^ (2 : ℝ)) =
        ∫ x in Ioc 0 L, (uPred x - uExp x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ ∫ x in Ioc 0 L, (uPred x - uExp x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hpow, ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), Real.sqrt_eq_rpow]
  simp only [one_div]

/-- Extended-nonnegative-real bridge expressing `ENNReal.ofReal (profileRelL2Error ...)` directly as
a multiple of `MeasureTheory.eLpNorm` on `volume.restrict (Ioc 0 L)` (`0 ≤ cSat`, `0 ≤ L`). -/
theorem ofReal_profileRelL2Error_eq_eLpNorm {cSat L : ℝ} (hcSat : 0 ≤ cSat) (hL : 0 ≤ L)
    {uPred uExp : ℝ → ℝ}
    (hLp : MemLp (fun x ↦ uPred x - uExp x) 2 (volume.restrict (Ioc 0 L))) :
    ENNReal.ofReal (profileRelL2Error cSat L uPred uExp) =
      ENNReal.ofReal (1 / cSat) *
        eLpNorm (fun x ↦ uPred x - uExp x) 2 (volume.restrict (Ioc 0 L)) := by
  rw [profileRelL2Error_eq_eLpNorm hL hLp, ENNReal.ofReal_mul (one_div_nonneg.mpr hcSat),
    ENNReal.ofReal_toReal hLp.eLpNorm_lt_top.ne]

/-- Specialization of `Papers.arxiv_2509_18998.profileRelL2Error_eq_eLpNorm` to profiles
continuous on `Icc 0 L` (`0 ≤ L`). -/
theorem profileRelL2Error_eq_eLpNorm_of_continuousOn {cSat L : ℝ} (hL : 0 ≤ L)
    {uPred uExp : ℝ → ℝ} (huPred : ContinuousOn uPred (Icc 0 L))
    (huExp : ContinuousOn uExp (Icc 0 L)) :
    profileRelL2Error cSat L uPred uExp =
      (1 / cSat) *
        (eLpNorm (fun x ↦ uPred x - uExp x) 2 (volume.restrict (Ioc 0 L))).toReal :=
  profileRelL2Error_eq_eLpNorm hL (memLp_two_restrict_Ioc_of_continuousOn (huPred.sub huExp))

/-- Triangle inequality for `Papers.arxiv_2509_18998.profileRelL2Error` (`0 ≤ cSat`, `0 ≤ L`)
for profiles with `MemLp 2` pairwise differences on `Ioc 0 L`. -/
theorem profileRelL2Error_triangle_of_memLp {cSat L : ℝ} (hcSat : 0 ≤ cSat) (hL : 0 ≤ L)
    {u₁ u₂ u₃ : ℝ → ℝ}
    (h12 : MemLp (fun x ↦ u₁ x - u₂ x) 2 (volume.restrict (Ioc 0 L)))
    (h23 : MemLp (fun x ↦ u₂ x - u₃ x) 2 (volume.restrict (Ioc 0 L))) :
    profileRelL2Error cSat L u₁ u₃ ≤
      profileRelL2Error cSat L u₁ u₂ + profileRelL2Error cSat L u₂ u₃ := by
  let μ := volume.restrict (Ioc 0 L)
  have hdecomp :
      (fun x ↦ u₁ x - u₃ x) = (fun x ↦ u₁ x - u₂ x) + fun x ↦ u₂ x - u₃ x := by
    ext x
    simp [Pi.add_apply]
  have h13 : MemLp (fun x ↦ u₁ x - u₃ x) 2 μ := by
    rw [hdecomp]
    exact h12.add h23
  rw [profileRelL2Error_eq_eLpNorm hL h13, profileRelL2Error_eq_eLpNorm hL h12,
    profileRelL2Error_eq_eLpNorm hL h23, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hcSat)
  have hmink :
      eLpNorm (fun x ↦ u₁ x - u₃ x) 2 μ ≤
        eLpNorm (fun x ↦ u₁ x - u₂ x) 2 μ + eLpNorm (fun x ↦ u₂ x - u₃ x) 2 μ := by
    rw [hdecomp]
    exact eLpNorm_add_le one_le_two
  have hfin :
      eLpNorm (fun x ↦ u₁ x - u₂ x) 2 μ + eLpNorm (fun x ↦ u₂ x - u₃ x) 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h12.eLpNorm_lt_top.ne, h23.eLpNorm_lt_top.ne⟩
  calc
    (eLpNorm (fun x ↦ u₁ x - u₃ x) 2 μ).toReal ≤
        (eLpNorm (fun x ↦ u₁ x - u₂ x) 2 μ + eLpNorm (fun x ↦ u₂ x - u₃ x) 2 μ).toReal :=
      ENNReal.toReal_mono hfin hmink
    _ = (eLpNorm (fun x ↦ u₁ x - u₂ x) 2 μ).toReal +
          (eLpNorm (fun x ↦ u₂ x - u₃ x) 2 μ).toReal :=
      ENNReal.toReal_add h12.eLpNorm_lt_top.ne h23.eLpNorm_lt_top.ne

/-- Triangle inequality for `Papers.arxiv_2509_18998.profileRelL2Error` (`0 ≤ cSat`, `0 ≤ L`)
under measurable differences and `IntervalIntegrable` squared differences on `0..L`. -/
theorem profileRelL2Error_triangle_of_intervalIntegrable {cSat L : ℝ} (hcSat : 0 ≤ cSat)
    (hL : 0 ≤ L) {u₁ u₂ u₃ : ℝ → ℝ}
    (hm12 : AEStronglyMeasurable (fun x ↦ u₁ x - u₂ x) (volume.restrict (Ioc 0 L)))
    (hm23 : AEStronglyMeasurable (fun x ↦ u₂ x - u₃ x) (volume.restrict (Ioc 0 L)))
    (hi12 : IntervalIntegrable (fun x ↦ (u₁ x - u₂ x) ^ 2) volume 0 L)
    (hi23 : IntervalIntegrable (fun x ↦ (u₂ x - u₃ x) ^ 2) volume 0 L) :
    profileRelL2Error cSat L u₁ u₃ ≤
      profileRelL2Error cSat L u₁ u₂ + profileRelL2Error cSat L u₂ u₃ :=
  profileRelL2Error_triangle_of_memLp hcSat hL
    (memLp_two_restrict_Ioc_of_intervalIntegrable hm12 hi12)
    (memLp_two_restrict_Ioc_of_intervalIntegrable hm23 hi23)

/-- Triangle inequality for `Papers.arxiv_2509_18998.profileRelL2Error` on continuous profiles
over `Icc 0 L` (`0 ≤ cSat`, `0 ≤ L`). -/
theorem profileRelL2Error_triangle {cSat L : ℝ} (hcSat : 0 ≤ cSat) (hL : 0 ≤ L)
    {u₁ u₂ u₃ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Icc 0 L))
    (hu₂ : ContinuousOn u₂ (Icc 0 L)) (hu₃ : ContinuousOn u₃ (Icc 0 L)) :
    profileRelL2Error cSat L u₁ u₃ ≤
      profileRelL2Error cSat L u₁ u₂ + profileRelL2Error cSat L u₂ u₃ :=
  profileRelL2Error_triangle_of_memLp hcSat hL
    (memLp_two_restrict_Ioc_of_continuousOn (hu₁.sub hu₂))
    (memLp_two_restrict_Ioc_of_continuousOn (hu₂.sub hu₃))

/-- Exact vanishing characterization of `Papers.arxiv_2509_18998.profileRelL2Error` for
continuous profiles on `[0, L]` (`0 < cSat`, `0 < L`): the normalized $L^2$ error vanishes if and
only if `uPred` and `uExp` agree everywhere on `Icc 0 L`. -/
theorem profileRelL2Error_eq_zero_iff {cSat L : ℝ} (hcSat : 0 < cSat) (hL : 0 < L)
    {uPred uExp : ℝ → ℝ} (huPred : ContinuousOn uPred (Icc 0 L))
    (huExp : ContinuousOn uExp (Icc 0 L)) :
    profileRelL2Error cSat L uPred uExp = 0 ↔ ∀ x ∈ Icc 0 L, uPred x = uExp x := by
  constructor
  · intro herr
    have hinv : (1 / cSat) ≠ 0 := one_div_ne_zero hcSat.ne'
    rw [profileRelL2Error_def, mul_eq_zero] at herr
    have hsqrt : √(∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2) = 0 :=
      herr.resolve_left hinv
    have hint : IntervalIntegrable (fun x ↦ (uPred x - uExp x) ^ 2) volume 0 L :=
      ((huPred.sub huExp).pow 2).intervalIntegrable_of_Icc hL.le
    have hnonneg_int : 0 ≤ ∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
    have hint_zero : ∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2 = 0 :=
      (Real.sqrt_eq_zero hnonneg_int).mp hsqrt
    have hae_sq :
        (fun x ↦ (uPred x - uExp x) ^ 2) =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hL.le
        (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp hint_zero
    have hae_eq : uPred =ᵐ[volume.restrict (Ioc 0 L)] uExp := by
      filter_upwards [hae_sq] with x hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae_eq
    exact fun x hx ↦ Measure.eqOn_Icc_of_ae_eq volume hL.ne hae_eq huPred huExp hx
  · intro heq
    rw [profileRelL2Error_def]
    have hcongr :
        (∫ x in (0 : ℝ)..L, (uPred x - uExp x) ^ 2) = ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hL.le] at hx
      simp [heq x hx]
    rw [hcongr, intervalIntegral.integral_zero, Real.sqrt_zero, mul_zero]

end ProfileRelL2Error

/-! ### 2. Calibration Deviation vs. Kennedy–O'Hagan Discrepancy -/

section CalibrationDeviation

/-- Pointwise calibration deviation $d(x) = z(x) - \eta(x; \hat{\theta})$ between experimental
observations $z(x)$ and the calibrated parametric model $\eta(x; \hat{\theta})$. -/
def calibrationDeviation {Θ : Type*} (z : ℝ → ℝ) (η : ℝ → Θ → ℝ) (θHat : Θ) (x : ℝ) : ℝ :=
  z x - η x θHat

/-- Unfolding lemma for `Papers.arxiv_2509_18998.calibrationDeviation`. -/
lemma calibrationDeviation_def {Θ : Type*} (z : ℝ → ℝ) (η : ℝ → Θ → ℝ) (θHat : Θ) :
    calibrationDeviation z η θHat = fun x ↦ z x - η x θHat := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.calibrationDeviation`. -/
@[simp, grind =]
lemma calibrationDeviation_apply {Θ : Type*} (z : ℝ → ℝ) (η : ℝ → Θ → ℝ) (θHat : Θ) (x : ℝ) :
    calibrationDeviation z η θHat x = z x - η x θHat := rfl

/-- Under the Kennedy–O'Hagan additive observation split
$z(x) = \eta(x; \hat{\theta}) + \delta(x) + \varepsilon(x)$, the calibration deviation
$d(x) = z(x) - \eta(x; \hat{\theta})$ equals $\delta(x) + \varepsilon(x)$, combining both model
discrepancy $\delta(x)$ and experimental error $\varepsilon(x)$. -/
theorem calibrationDeviation_eq_add_of_koh {Θ : Type*} {z δ ε : ℝ → ℝ} {η : ℝ → Θ → ℝ}
    {θHat : Θ} {x : ℝ} (hkoh : z x = η x θHat + δ x + ε x) :
    calibrationDeviation z η θHat x = δ x + ε x := by
  rw [calibrationDeviation_apply, hkoh]
  ring

/-- The normalized $L^2$ error between $\eta(\cdot; \hat{\theta})$ and $z$ equals the normalized
$L^2$ norm of `calibrationDeviation z η θHat` against the zero profile. -/
theorem profileRelL2Error_eq_calibrationDeviation (cSat L : ℝ) {Θ : Type*} (z : ℝ → ℝ)
    (η : ℝ → Θ → ℝ) (θHat : Θ) :
    profileRelL2Error cSat L (fun x ↦ η x θHat) z =
      profileRelL2Error cSat L (calibrationDeviation z η θHat) 0 := by
  rw [profileRelL2Error_symm]
  simp only [profileRelL2Error_def, calibrationDeviation_apply, Pi.zero_apply, sub_zero]

/-- Under the Kennedy–O'Hagan split $z(x) = \eta(x; \hat{\theta}) + \delta(x) + \varepsilon(x)$ on
`[0, L]` (`0 ≤ L`), the uncorrected parametric prediction error equals the normalized $L^2$ norm of
$\delta + \varepsilon$. -/
theorem profileRelL2Error_of_koh_without_discrepancy {cSat L : ℝ} (hL : 0 ≤ L) {Θ : Type*}
    {z δ ε : ℝ → ℝ} {η : ℝ → Θ → ℝ} {θHat : Θ}
    (hkoh : ∀ x ∈ Icc 0 L, z x = η x θHat + δ x + ε x) :
    profileRelL2Error cSat L (fun x ↦ η x θHat) z =
      profileRelL2Error cSat L (fun x ↦ δ x + ε x) 0 := by
  simp only [profileRelL2Error_def, Pi.zero_apply, sub_zero]
  congr 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL] at hx
  rw [hkoh x hx]
  ring

/-- Under the Kennedy–O'Hagan split $z(x) = \eta(x; \hat{\theta}) + \delta(x) + \varepsilon(x)$ on
`[0, L]` (`0 ≤ L`), adding the model discrepancy $\delta$ cancels structural model error so the
prediction error reduces to the normalized $L^2$ norm of the experimental noise $\varepsilon$. -/
theorem profileRelL2Error_of_koh_with_discrepancy {cSat L : ℝ} (hL : 0 ≤ L) {Θ : Type*}
    {z δ ε : ℝ → ℝ} {η : ℝ → Θ → ℝ} {θHat : Θ}
    (hkoh : ∀ x ∈ Icc 0 L, z x = η x θHat + δ x + ε x) :
    profileRelL2Error cSat L (fun x ↦ η x θHat + δ x) z =
      profileRelL2Error cSat L ε 0 := by
  simp only [profileRelL2Error_def, Pi.zero_apply, sub_zero]
  congr 2
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL] at hx
  rw [hkoh x hx]
  ring

end CalibrationDeviation

/-! ### 3. Monte Carlo Posterior Predictive Mean & Bessel-Corrected Standard Deviation -/

section MonteCarloPosteriorStats

/-- Bessel-corrected sample variance $(|\iota| - 1)^{-1} \sum_{i \in \iota} (y_i - \bar{y})^2$
built from `ProbabilityTheory.sampleSumSqDev`. -/
noncomputable def besselSampleVariance {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleSumSqDev y / ((Fintype.card ι : ℝ) - 1)

/-- Unfolding lemma for `Papers.arxiv_2509_18998.besselSampleVariance`. -/
lemma besselSampleVariance_def {ι : Type*} [Fintype ι] :
    (besselSampleVariance : (ι → ℝ) → ℝ) =
      fun y ↦ ProbabilityTheory.sampleSumSqDev y / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.besselSampleVariance`. -/
@[simp, grind =]
lemma besselSampleVariance_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    besselSampleVariance y =
      ProbabilityTheory.sampleSumSqDev y / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Bessel-corrected sample standard deviation
$((|\iota| - 1)^{-1} \sum_{i \in \iota} (y_i - \bar{y})^2)^{1/2}$. -/
noncomputable def besselSampleStdDev {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  √(besselSampleVariance y)

/-- Unfolding lemma for `Papers.arxiv_2509_18998.besselSampleStdDev`. -/
lemma besselSampleStdDev_def {ι : Type*} [Fintype ι] :
    (besselSampleStdDev : (ι → ℝ) → ℝ) = fun y ↦ √(besselSampleVariance y) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.besselSampleStdDev`. -/
@[simp, grind =]
lemma besselSampleStdDev_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    besselSampleStdDev y = √(besselSampleVariance y) := rfl

/-- Nonnegativity of `Papers.arxiv_2509_18998.besselSampleVariance` over any finite index type
(including `Fintype.card ι ≤ 1`, where `sampleSumSqDev` vanishes). -/
theorem besselSampleVariance_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    0 ≤ besselSampleVariance y := by
  rw [besselSampleVariance_apply]
  rcases le_or_gt (Fintype.card ι) 1 with hle | hgt
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle
    have hzero : ProbabilityTheory.sampleSumSqDev y = 0 :=
      (ProbabilityTheory.sampleSumSqDev_eq_zero_iff_eq y).mpr fun i j ↦
        congrArg y (Subsingleton.elim i j)
    rw [hzero, zero_div]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have hgt' : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hgt
      linarith
    exact div_nonneg (ProbabilityTheory.sampleSumSqDev_nonneg y) hpos.le

/-- Nonnegativity of `Papers.arxiv_2509_18998.besselSampleStdDev`. -/
theorem besselSampleStdDev_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    0 ≤ besselSampleStdDev y :=
  Real.sqrt_nonneg _

/-- Squaring `Papers.arxiv_2509_18998.besselSampleStdDev` recovers `besselSampleVariance`. -/
theorem besselSampleStdDev_sq {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    besselSampleStdDev y ^ 2 = besselSampleVariance y := by
  have hnn := besselSampleVariance_nonneg y
  rw [besselSampleStdDev_apply, Real.sq_sqrt hnn]

/-- Shift invariance of `Papers.arxiv_2509_18998.besselSampleVariance`. -/
theorem besselSampleVariance_add_const {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ℝ) :
    besselSampleVariance (fun i ↦ y i + c) = besselSampleVariance y := by
  rw [besselSampleVariance_apply, ProbabilityTheory.sampleSumSqDev_add_const,
    ← besselSampleVariance_apply]

/-- Quadratic scaling of `Papers.arxiv_2509_18998.besselSampleVariance`. -/
theorem besselSampleVariance_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (y : ι → ℝ) :
    besselSampleVariance (fun i ↦ c * y i) = c ^ 2 * besselSampleVariance y := by
  rw [besselSampleVariance_apply, ProbabilityTheory.sampleSumSqDev_const_mul, mul_div_assoc,
    ← besselSampleVariance_apply]

/-- Measurability of `Papers.arxiv_2509_18998.besselSampleVariance`. -/
@[fun_prop]
lemma measurable_besselSampleVariance {ι : Type*} [Fintype ι] :
    Measurable (besselSampleVariance : (ι → ℝ) → ℝ) := by
  rw [besselSampleVariance_def]
  fun_prop

/-- Noisy Monte Carlo posterior predictive cell profile $u_i(x) = \hat{u}_i(x) + \varepsilon_i$,
adding the $i$-th observational error draw $\varepsilon_i$ to the $i$-th posterior parameter
profile $\hat{u}_i(x) = u(x, \theta_i)$. -/
def mcPredictiveProfile {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) (i : Fin N)
    (x : ℝ) : ℝ :=
  uHat i x + eps i

/-- Unfolding lemma for `Papers.arxiv_2509_18998.mcPredictiveProfile`. -/
lemma mcPredictiveProfile_def {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) :
    mcPredictiveProfile uHat eps = fun i x ↦ uHat i x + eps i := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.mcPredictiveProfile`. -/
@[simp, grind =]
lemma mcPredictiveProfile_apply {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) (i : Fin N)
    (x : ℝ) :
    mcPredictiveProfile uHat eps i x = uHat i x + eps i := rfl

/-- Noise-free Monte Carlo posterior predictive sample mean
$\bar{u}(x) = N^{-1} \sum_{i=1}^N \hat{u}_i(x)$ built via `ProbabilityTheory.sampleMean`. -/
noncomputable def mcPredictiveMean {N : ℕ} (uHat : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.sampleMean (fun i ↦ uHat i x)

/-- Unfolding lemma for `Papers.arxiv_2509_18998.mcPredictiveMean`. -/
lemma mcPredictiveMean_def {N : ℕ} (uHat : Fin N → ℝ → ℝ) :
    mcPredictiveMean uHat = fun x ↦ ProbabilityTheory.sampleMean (fun i ↦ uHat i x) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.mcPredictiveMean`. -/
@[simp, grind =]
lemma mcPredictiveMean_apply {N : ℕ} (uHat : Fin N → ℝ → ℝ) (x : ℝ) :
    mcPredictiveMean uHat x = ProbabilityTheory.sampleMean (fun i ↦ uHat i x) := rfl

/-- Monte Carlo posterior predictive standard deviation
$s_u(x) = ((N - 1)^{-1} \sum_{i=1}^N (u_i(x) - \bar{u}(x))^2)^{1/2}$ centering the noisy profiles
$u_i(x) = \hat{u}_i(x) + \varepsilon_i$ around $\bar{u}(x)$. -/
noncomputable def mcPredictiveStdDev {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ)
    (x : ℝ) : ℝ :=
  √((∑ i : Fin N, (mcPredictiveProfile uHat eps i x - mcPredictiveMean uHat x) ^ 2) /
    ((N : ℝ) - 1))

/-- Unfolding lemma for `Papers.arxiv_2509_18998.mcPredictiveStdDev`. -/
lemma mcPredictiveStdDev_def {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) :
    mcPredictiveStdDev uHat eps = fun x ↦
      √((∑ i : Fin N, (mcPredictiveProfile uHat eps i x - mcPredictiveMean uHat x) ^ 2) /
        ((N : ℝ) - 1)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2509_18998.mcPredictiveStdDev`. -/
@[simp, grind =]
lemma mcPredictiveStdDev_apply {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) (x : ℝ) :
    mcPredictiveStdDev uHat eps x =
      √((∑ i : Fin N, (mcPredictiveProfile uHat eps i x - mcPredictiveMean uHat x) ^ 2) /
        ((N : ℝ) - 1)) := rfl

/-- Nonnegativity of `Papers.arxiv_2509_18998.mcPredictiveStdDev`. -/
theorem mcPredictiveStdDev_nonneg {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) (x : ℝ) :
    0 ≤ mcPredictiveStdDev uHat eps x :=
  Real.sqrt_nonneg _

/-- Squared formula for `Papers.arxiv_2509_18998.mcPredictiveStdDev` when `1 < N`. -/
theorem mcPredictiveStdDev_sq {N : ℕ} (hN : 1 < N) (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ)
    (x : ℝ) :
    mcPredictiveStdDev uHat eps x ^ 2 =
      (∑ i : Fin N, (mcPredictiveProfile uHat eps i x - mcPredictiveMean uHat x) ^ 2) /
        ((N : ℝ) - 1) := by
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [mcPredictiveStdDev_apply,
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hden.le)]

/-- When observational noise vanishes (`eps = 0`), `mcPredictiveStdDev` coincides with
`besselSampleStdDev` of the posterior profile draws `i ↦ uHat i x`. -/
theorem mcPredictiveStdDev_zero_eps {N : ℕ} (uHat : Fin N → ℝ → ℝ) (x : ℝ) :
    mcPredictiveStdDev uHat 0 x = besselSampleStdDev (fun i ↦ uHat i x) := by
  simp [mcPredictiveStdDev_apply, besselSampleStdDev_apply, besselSampleVariance_apply,
    ProbabilityTheory.sampleSumSqDev_apply, mcPredictiveProfile_apply, mcPredictiveMean_apply]

/-- Exact variance decomposition for `Papers.arxiv_2509_18998.mcPredictiveStdDev` (`1 < N`):
centering the noisy Monte Carlo profiles $u_i(x) = \hat{u}_i(x) + \varepsilon_i$ around the
noise-free mean $\bar{u}(x) = N^{-1} \sum_{i=1}^N \hat{u}_i(x)$ equals the Bessel-corrected sample
variance of $u_i(x)$ plus the noise-mean shift $\frac{N}{N - 1} \bar{\varepsilon}^2$. -/
theorem mcPredictiveStdDev_sq_eq_besselSampleVariance_add {N : ℕ} (hN : 1 < N)
    (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ) (x : ℝ) :
    mcPredictiveStdDev uHat eps x ^ 2 =
      besselSampleVariance (fun i ↦ mcPredictiveProfile uHat eps i x) +
        ((N : ℝ) / ((N : ℝ) - 1)) * (ProbabilityTheory.sampleMean eps) ^ 2 := by
  have hden_ne : (N : ℝ) - 1 ≠ 0 := by
    have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  let y : Fin N → ℝ := fun i ↦ mcPredictiveProfile uHat eps i x
  have hmean_sub :
      ProbabilityTheory.sampleMean y - mcPredictiveMean uHat x =
        ProbabilityTheory.sampleMean eps := by
    simp only [y, mcPredictiveMean_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
      mcPredictiveProfile_apply, Finset.sum_add_distrib]
    ring
  have hsum :
      ∑ i : Fin N, (y i - mcPredictiveMean uHat x) ^ 2 =
        ProbabilityTheory.sampleSumSqDev y +
          (N : ℝ) * (ProbabilityTheory.sampleMean eps) ^ 2 := by
    have hpa :=
      ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add y (mcPredictiveMean uHat x)
    rw [Fintype.card_fin, hmean_sub] at hpa
    exact hpa
  rw [mcPredictiveStdDev_sq hN]
  change (∑ i : Fin N, (y i - mcPredictiveMean uHat x) ^ 2) / ((N : ℝ) - 1) =
    besselSampleVariance y + ((N : ℝ) / ((N : ℝ) - 1)) * (ProbabilityTheory.sampleMean eps) ^ 2
  rw [hsum, besselSampleVariance_apply, Fintype.card_fin]
  field_simp [hden_ne]

/-- Unbiasedness of `Papers.arxiv_2509_18998.besselSampleVariance` for any pairwise
uncorrelated `MemLp 2` family `Y : ι → Ω → ℝ` (`1 < Fintype.card ι`) with common mean `μ` and
common variance `σSq`. -/
theorem integral_besselSampleVariance_eq_of_pairwise_cov_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι)
    {Y : ι → Ω → ℝ} {μ σSq : ℝ} (hLp : ∀ i, MemLp (Y i) 2 P)
    (hcov : Pairwise fun i j ↦ cov[Y i, Y j; P] = 0)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) (hvar : ∀ i, Var[Y i; P] = σSq) :
    ∫ ω, besselSampleVariance (fun i ↦ Y i ω) ∂P = σSq := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_def : (Fintype.card ι : ℝ) = n := rfl
  have hn_gt_one : 1 < n := by
    dsimp only [n]
    exact_mod_cast hcard
  have hn_ne : n ≠ 0 := by linarith
  have hden_ne : n - 1 ≠ 0 := by linarith
  let M : Ω → ℝ := fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ Y i ω)
  have hM_eq : M = fun ω ↦ n⁻¹ * ∑ i, Y i ω := by
    ext ω
    simp [M, n, ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]
  have hsum_Lp : MemLp (fun ω ↦ ∑ i, Y i ω) 2 P := by
    simpa using memLp_finsetSum (Finset.univ : Finset ι) fun i _ ↦ hLp i
  have hM_Lp : MemLp M 2 P := by
    rw [hM_eq]
    exact hsum_Lp.const_mul n⁻¹
  have hYi_int : ∀ i, Integrable (Y i) P := fun i ↦ (hLp i).integrable one_le_two
  have hM_mean : ∫ ω, M ω ∂P = μ := by
    rw [hM_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦ hYi_int i]
    simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn_def]
    exact inv_mul_cancel_left₀ hn_ne μ
  have hYi_sq_int : ∀ i, Integrable (fun ω ↦ (Y i ω - μ) ^ 2) P :=
    fun i ↦ ((hLp i).sub (memLp_const μ)).integrable_sq
  have hYi_sq_eq : ∀ i, ∫ ω, (Y i ω - μ) ^ 2 ∂P = σSq := by
    intro i
    rw [← hvar i, variance_eq_integral (hLp i).aemeasurable, hmean i]
  have hM_sq_int : Integrable (fun ω ↦ (M ω - μ) ^ 2) P :=
    (hM_Lp.sub (memLp_const μ)).integrable_sq
  have hvar_sum : Var[fun ω ↦ ∑ i, Y i ω; P] = n * σSq := by
    rw [variance_fun_sum hLp]
    have hinner : ∀ i : ι, ∑ j : ι, cov[Y i, Y j; P] = σSq := by
      intro i
      rw [Fintype.sum_eq_single i fun j hij ↦ hcov hij.symm,
        covariance_self (hLp i).aemeasurable, hvar i]
    simp [hinner, n]
  have hM_sq_eq : ∫ ω, (M ω - μ) ^ 2 ∂P = n⁻¹ ^ 2 * (n * σSq) := by
    rw [← hM_mean, ← variance_eq_integral hM_Lp.aemeasurable, hM_eq, variance_const_mul,
      hvar_sum]
  have hpt :
      (fun ω ↦ ProbabilityTheory.sampleSumSqDev (fun i ↦ Y i ω)) =
        fun ω ↦ (∑ i, (Y i ω - μ) ^ 2) - n * (M ω - μ) ^ 2 := by
    ext ω
    have hpa :=
      ProbabilityTheory.sum_sq_sub_const_eq_sampleSumSqDev_add (fun i ↦ Y i ω) μ
    dsimp only [M, n] at hpa ⊢
    linarith
  have hsum_sq_int : Integrable (fun ω ↦ ∑ i, (Y i ω - μ) ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ hYi_sq_int i
  have hdev_int :
      ∫ ω, ProbabilityTheory.sampleSumSqDev (fun i ↦ Y i ω) ∂P = (n - 1) * σSq := by
    rw [hpt, integral_sub hsum_sq_int (hM_sq_int.const_mul n),
      integral_finsetSum _ fun i _ ↦ hYi_sq_int i, integral_const_mul, hM_sq_eq]
    simp only [hYi_sq_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn_def]
    field_simp [hn_ne]
  simp_rw [besselSampleVariance_apply, hn_def]
  rw [integral_div, hdev_int, mul_div_cancel_left₀ σSq hden_ne]

/-- `Fin N` specialization of `integral_besselSampleVariance_eq_of_pairwise_cov_zero`: for any
pairwise uncorrelated `MemLp 2` family `Y : Fin N → Ω → ℝ` (`1 < N`) with identical means and
variances, `besselSampleVariance` is an unbiased estimator of `Var[Y 0; P]`. -/
theorem integral_besselSampleVariance_eq_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (hN : 1 < N)
    {Y : Fin N → Ω → ℝ} (hLp : ∀ i, MemLp (Y i) 2 P)
    (hcov : Pairwise fun i j ↦ cov[Y i, Y j; P] = 0)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = ∫ ω, Y 0 ω ∂P)
    (hvar : ∀ i, Var[Y i; P] = Var[Y 0; P]) :
    ∫ ω, besselSampleVariance (fun i ↦ Y i ω) ∂P = Var[Y 0; P] :=
  integral_besselSampleVariance_eq_of_pairwise_cov_zero (by simpa using hN) hLp hcov hmean hvar

/-- Unbiasedness of `Papers.arxiv_2509_18998.besselSampleVariance` for an independent and
identically distributed `MemLp 2` sample `Y : Fin N → Ω → ℝ` (`1 < N`). -/
theorem integral_besselSampleVariance_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (hN : 1 < N)
    {Y : Fin N → Ω → ℝ} (hLp0 : MemLp (Y 0) 2 P) (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∫ ω, besselSampleVariance (fun i ↦ Y i ω) ∂P = Var[Y 0; P] := by
  have hLp : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hident i).symm.memLp_snd hLp0
  refine integral_besselSampleVariance_eq_variance hN hLp ?_ ?_ ?_
  · intro i j hij
    exact (hindep.indepFun hij).covariance_eq_zero (hLp i) (hLp j)
  · exact fun i ↦ (hident i).integral_eq
  · exact fun i ↦ (hident i).variance_eq

/-- Concrete Gaussian Monte Carlo specialization: under `N` independent draws (`1 < N`) from
`gaussianReal μ v` (modeling e.g. observational noise $\mathcal{N}(0, \sigma^2)$ in Section 4.2),
the expectation of `besselSampleVariance` equals `(v : ℝ)`. -/
theorem integral_besselSampleVariance_pi_gaussianReal {N : ℕ} (hN : 1 < N) (μ : ℝ) (v : ℝ≥0) :
    ∫ y : Fin N → ℝ, besselSampleVariance y
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal μ v) = (v : ℝ) := by
  let _ : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal μ v
  let _ : IsProbabilityMeasure (gaussianReal μ v) := instIsProbabilityMeasureGaussianReal μ v
  have hmp : ∀ i : Fin N, MeasurePreserving (Function.eval i) P (gaussianReal μ v) :=
    fun i ↦ measurePreserving_eval (fun _ : Fin N ↦ gaussianReal μ v) i
  have hLp0 : MemLp (fun y : Fin N → ℝ ↦ y 0) 2 P :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving (hmp 0)
  have hindep : iIndepFun (fun (i : Fin N) (y : Fin N → ℝ) ↦ y i) P := by
    simpa [P] using iIndepFun_pi (μ := fun _ : Fin N ↦ gaussianReal μ v)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hident :
      ∀ i : Fin N, IdentDistrib (fun y : Fin N → ℝ ↦ y i) (fun y : Fin N → ℝ ↦ y 0) P P := by
    intro i
    exact
      { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by rw [(hmp i).map_eq, (hmp 0).map_eq] }
  have hvar0 : Var[fun y : Fin N → ℝ ↦ y 0; P] = (v : ℝ) := by
    simpa [Function.id_def] using (hmp 0).variance_fun_comp measurable_id.aemeasurable |>.trans
      (variance_id_gaussianReal (μ := μ) (v := v))
  exact (integral_besselSampleVariance_of_iIndepFun hN hLp0 hindep hident).trans hvar0

/-- Lower-to-upper ordering of the Monte Carlo predictive confidence band
`[mcPredictiveMean uHat x - 2 * mcPredictiveStdDev uHat eps x,
  mcPredictiveMean uHat x + 2 * mcPredictiveStdDev uHat eps x]`. -/
theorem mcPredictive_two_sigma_band_le {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ)
    (x : ℝ) :
    mcPredictiveMean uHat x - 2 * mcPredictiveStdDev uHat eps x ≤
      mcPredictiveMean uHat x + 2 * mcPredictiveStdDev uHat eps x := by
  have hsd := mcPredictiveStdDev_nonneg uHat eps x
  linarith

/-- The posterior predictive mean $\bar{u}(x)$ always lies inside the two-standard-deviation
confidence band $\bar{u}(x) \pm 2 s_u(x)$. -/
theorem mem_mcPredictive_two_sigma_band {N : ℕ} (uHat : Fin N → ℝ → ℝ) (eps : Fin N → ℝ)
    (x : ℝ) :
    mcPredictiveMean uHat x ∈
      Icc (mcPredictiveMean uHat x - 2 * mcPredictiveStdDev uHat eps x)
        (mcPredictiveMean uHat x + 2 * mcPredictiveStdDev uHat eps x) := by
  have hsd := mcPredictiveStdDev_nonneg uHat eps x
  exact ⟨by linarith, by linarith⟩

end MonteCarloPosteriorStats

/-! ### 4. Concrete Section 4.1–4.2 Numerical Consistency & Continuous Profile Witnesses -/

section ConcreteWitnesses

/-- Strict ordering of all nine normalized $L^2$ live-cell prediction errors reported in Section 4.1
of `arXiv:2509.18998v1` across BCD with discrepancy (`0.0068`), BCE surrogate (`0.0075`), BCED
surrogate (`0.0116`), BCED with discrepancy (`0.0185`), BI MAP (`0.0326`), the deterministic
reference calibration (`0.0768`), BCD MAP (`0.0948`), BCED MAP (`0.1132`), and BCE MAP (`0.1161`).
-/
theorem reported_section41_error_strict_chain :
    (0.0068 : ℝ) < 0.0075 ∧
      (0.0075 : ℝ) < 0.0116 ∧
      (0.0116 : ℝ) < 0.0185 ∧
      (0.0185 : ℝ) < 0.0326 ∧
      (0.0326 : ℝ) < 0.0768 ∧
      (0.0768 : ℝ) < 0.0948 ∧
      (0.0948 : ℝ) < 0.1132 ∧
      (0.1132 : ℝ) < 0.1161 := by
  norm_num

/-- Concrete continuous parametric live-cell profile $\eta(x; \theta) = 1 + \theta x^2$ on the
chamber $[0, 2]$ ($L = 2$). -/
def witnessParametricModel (x θ : ℝ) : ℝ :=
  1 + θ * x ^ 2

/-- Concrete continuous model discrepancy $\delta(x) = \frac{9}{50}(3x - \frac{5}{4}x^2)$ on
$[0, 2]$. -/
noncomputable def witnessDiscrepancy (x : ℝ) : ℝ :=
  (9 / 50 : ℝ) * (3 * x - (5 / 4 : ℝ) * x ^ 2)

/-- Concrete continuous experimental measurement error
$\varepsilon(x) = \frac{1}{50}(3x - \frac{5}{4}x^2)$ on $[0, 2]$. -/
noncomputable def witnessObsError (x : ℝ) : ℝ :=
  (1 / 50 : ℝ) * (3 * x - (5 / 4 : ℝ) * x ^ 2)

/-- Concrete experimental live-cell profile
$z(x) = \eta(x; \tfrac{1}{4}) + \delta(x) + \varepsilon(x)$ on $[0, 2]$. -/
noncomputable def witnessExpProfile (x : ℝ) : ℝ :=
  witnessParametricModel x (1 / 4) + witnessDiscrepancy x + witnessObsError x

/-- Concrete two-draw Monte Carlo posterior profile ensemble on $[0, 2]$ corresponding to parameter
samples $\theta_0 = \frac{1}{5}$ and $\theta_1 = \frac{2}{5}$. -/
noncomputable def witnessMcDraws (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then witnessParametricModel x (1 / 5) else witnessParametricModel x (2 / 5)

/-- Concrete two-draw Monte Carlo observational noise sample
$\varepsilon = (-\frac{1}{5}, \frac{3}{10})$ with nonzero sample mean $\frac{1}{20}$. -/
noncomputable def witnessMcNoise (i : Fin 2) : ℝ :=
  if i = 0 then -(1 / 5 : ℝ) else (3 / 10 : ℝ)

private lemma integral_sq_three_mul_sub_five_fourth_sq :
    ∫ x in (0 : ℝ)..2, (3 * x - (5 / 4 : ℝ) * x ^ 2) ^ 2 = 4 := by
  have hexpand :
      (fun x : ℝ ↦ (3 * x - (5 / 4 : ℝ) * x ^ 2) ^ 2) =
        fun x : ℝ ↦
          9 * x ^ 2 + (-(15 / 2 : ℝ) * x ^ 3 + (25 / 16 : ℝ) * x ^ 4) := by
    ext x
    ring
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ 9 * x ^ 2) volume 0 2 :=
    ((continuous_pow 2).const_mul 9).intervalIntegrable 0 2
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ -(15 / 2 : ℝ) * x ^ 3) volume 0 2 :=
    ((continuous_pow 3).const_mul _).intervalIntegrable 0 2
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ (25 / 16 : ℝ) * x ^ 4) volume 0 2 :=
    ((continuous_pow 4).const_mul _).intervalIntegrable 0 2
  rw [hexpand, intervalIntegral.integral_add hi2 (hi3.add hi4),
    intervalIntegral.integral_add hi3 hi4]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Explicit continuous profile witness on $[0, 2]$ ($L = 2$, $c_{\mathrm{sat}} = 2$) verifying
exact `calibrationDeviation`, non-zero uncorrected `profileRelL2Error` (`1 / 5`), and strict tenfold
error reduction (`1 / 50 < 1 / 5`) upon including the Kennedy–O'Hagan discrepancy term. -/
theorem witness_profileRelL2Error_and_deviation :
    ContinuousOn (fun x ↦ witnessParametricModel x (1 / 4)) (Icc 0 2) ∧
      ContinuousOn witnessExpProfile (Icc 0 2) ∧
      (∀ x : ℝ,
        calibrationDeviation witnessExpProfile witnessParametricModel (1 / 4) x =
          (1 / 5 : ℝ) * (3 * x - (5 / 4 : ℝ) * x ^ 2)) ∧
      profileRelL2Error 2 2 (fun x ↦ witnessParametricModel x (1 / 4)) witnessExpProfile =
        (1 / 5 : ℝ) ∧
      profileRelL2Error 2 2
          (fun x ↦ witnessParametricModel x (1 / 4) + witnessDiscrepancy x)
          witnessExpProfile =
        (1 / 50 : ℝ) := by
  have hcont_param : Continuous (fun x ↦ witnessParametricModel x (1 / 4)) := by
    unfold witnessParametricModel
    fun_prop
  have hcont_exp : Continuous witnessExpProfile := by
    unfold witnessExpProfile witnessParametricModel witnessDiscrepancy witnessObsError
    fun_prop
  refine ⟨hcont_param.continuousOn, hcont_exp.continuousOn, ?_, ?_, ?_⟩
  · intro x
    rw [calibrationDeviation_eq_add_of_koh rfl]
    unfold witnessDiscrepancy witnessObsError
    ring
  · rw [profileRelL2Error_of_koh_without_discrepancy (by norm_num : (0 : ℝ) ≤ 2)
      (z := witnessExpProfile) (η := witnessParametricModel) (θHat := 1 / 4)
      (δ := witnessDiscrepancy) (ε := witnessObsError) (fun _ _ ↦ rfl)]
    have hsum :
        (fun x : ℝ ↦ witnessDiscrepancy x + witnessObsError x) =
          fun x : ℝ ↦ (1 / 5 : ℝ) * (3 * x - (5 / 4 : ℝ) * x ^ 2) := by
      ext x
      unfold witnessDiscrepancy witnessObsError
      ring
    have hz : (0 : ℝ → ℝ) = fun _ : ℝ ↦ (1 / 5 : ℝ) * 0 := by ext; simp
    rw [hsum, hz, profileRelL2Error_const_mul, profileRelL2Error_def]
    simp only [sub_zero, integral_sq_three_mul_sub_five_fourth_sq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [profileRelL2Error_of_koh_with_discrepancy (by norm_num : (0 : ℝ) ≤ 2)
      (z := witnessExpProfile) (η := witnessParametricModel) (θHat := 1 / 4)
      (δ := witnessDiscrepancy) (ε := witnessObsError) (fun _ _ ↦ rfl)]
    have hobs :
        witnessObsError = fun x : ℝ ↦ (1 / 50 : ℝ) * (3 * x - (5 / 4 : ℝ) * x ^ 2) := rfl
    have hz : (0 : ℝ → ℝ) = fun _ : ℝ ↦ (1 / 50 : ℝ) * 0 := by ext; simp
    rw [hobs, hz, profileRelL2Error_const_mul, profileRelL2Error_def]
    simp only [sub_zero, integral_sq_three_mul_sub_five_fourth_sq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Explicit `Fin 2` Monte Carlo posterior predictive witness at the chamber midpoint $x = 1$ of
$[0, 2]$, establishing exact rational values for `mcPredictiveMean` (`13 / 10`),
`mcPredictiveStdDev` (`1 / 2`), `besselSampleVariance` (`49 / 200`), and the noise-mean shift
`1 / 200`. -/
theorem witness_mcPredictive_stats :
    mcPredictiveMean witnessMcDraws 1 = (13 / 10 : ℝ) ∧
      mcPredictiveStdDev witnessMcDraws witnessMcNoise 1 = (1 / 2 : ℝ) ∧
      besselSampleVariance (fun i ↦ mcPredictiveProfile witnessMcDraws witnessMcNoise i 1) =
        (49 / 200 : ℝ) ∧
      ProbabilityTheory.sampleMean witnessMcNoise = (1 / 20 : ℝ) := by
  have hmean : mcPredictiveMean witnessMcDraws 1 = (13 / 10 : ℝ) := by
    simp only [mcPredictiveMean_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
      Fin.sum_univ_two]
    unfold witnessMcDraws witnessParametricModel
    norm_num
  have hnoise_mean : ProbabilityTheory.sampleMean witnessMcNoise = (1 / 20 : ℝ) := by
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two]
    unfold witnessMcNoise
    norm_num
  have hsd : mcPredictiveStdDev witnessMcDraws witnessMcNoise 1 = (1 / 2 : ℝ) := by
    rw [mcPredictiveStdDev_apply, hmean, Fin.sum_univ_two]
    simp only [mcPredictiveProfile_apply]
    unfold witnessMcDraws witnessParametricModel witnessMcNoise
    have hinside :
        ((1 + 1 / 5 * 1 ^ 2 + -(1 / 5) - 13 / 10) ^ 2 +
            (1 + 2 / 5 * 1 ^ 2 + 3 / 10 - 13 / 10) ^ 2) /
          ((2 : ℕ) - 1 : ℝ) = (1 / 2 : ℝ) ^ 2 := by
      norm_num
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hinside, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbessel :
      besselSampleVariance (fun i ↦ mcPredictiveProfile witnessMcDraws witnessMcNoise i 1) =
        (49 / 200 : ℝ) := by
    have hdecomp :=
      mcPredictiveStdDev_sq_eq_besselSampleVariance_add (by decide : 1 < 2)
        witnessMcDraws witnessMcNoise 1
    rw [hsd, hnoise_mean] at hdecomp
    linarith
  exact ⟨hmean, hsd, hbessel, hnoise_mean⟩

end ConcreteWitnesses

end Papers.arxiv_2509_18998
