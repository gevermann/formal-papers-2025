module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17877.BandLimitedGaussianCarrier

import Mathlib.Probability.Independence.InfinitePi

/-!
# Band-Limited Counterexamples to Literal Equation (13)

This module constructs stationary ergodic Gaussian ANC counterexamples with a band-limited Fejér
half-band secondary path and strictly positive uncancelable spectral power
$\sigma_{d, \mathrm{uncancelable}}^2 > 0$, refuting both the literal $1 - I/H$ form and the
single-sample marginal mutual-information form of Equation (13) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.exists_bandLimited_unified_nmseDB_counterexample_pos_uncancelable`:
  stationary ergodic Gaussian counterexample to literal Equation (13) for $H(d(0)) > 1/2$ with
  strictly positive uncancelable power $\sigma_{d, \mathrm{uncancelable}}^2 > 0$.
- `Papers.arxiv_2505_17877.exists_bandLimited_delay_mutualInfo_counterexample_pos_uncancelable`:
  delayed band-limited secondary-path counterexample to literal marginal Equation (13) with
  strictly positive uncancelable power $\sigma_{d, \mathrm{uncancelable}}^2 > 0$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

section BandLimitedCounterexamples

/-- **Band-Limited Counterexample to Literal Equation (13) with $H(d(0)) > 1/2$ and
$\sigma_{d, \mathrm{uncancelable}}^2 > 0$.**
With $v_1 = 1$, $v_2 = e^8$, $p(k) = \delta_{k, 0}$, and $s(k) = \frac{3}{2}
\mathrm{fejerHalfBandFilter}(k)$, all WSS, summability, support, and mutual-information positivity
hypotheses hold while $\mathrm{NMSE}_{\mathrm{dB}}$ falls strictly below the literal Equation (13)
maximum in both anti-noise and trajectory forms. -/
theorem exists_bandLimited_unified_nmseDB_counterexample_pos_uncancelable :
    ∃ (v₁ v₂ v : ℝ≥0),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
      let x : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := primaryDisturbance p x
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
      let s : ℤ → ℝ := fun k ↦ (3 / 2 : ℝ) * fejerHalfBandFilter k
      v₁ = 1 ∧ v₂ = ⟨Real.exp 8, (Real.exp_pos 8).le⟩ ∧ v ≠ 0 ∧
        Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
        freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        Measurable (d 0) ∧ (∀ k : ℤ, Measurable (y k)) ∧ Measurable (antiNoiseLTI s y 0) ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
        Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧ Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) ∧
        Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧ Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) ∧
        μ.map (d 0) = gaussianReal 0 v ∧ MemLp (residualErrorLTI d (antiNoiseLTI s y) 0) 2 μ ∧
        cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤ ∧ trajectoryMutualInfo y d μ 0 ≠ ⊤ ∧
        0 < uncancelablePower p s d μ ∧ 1 / 2 < disturbanceEntropyReal d μ 0 ∧
        0 < cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 ∧
        cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 < disturbanceEntropyReal d μ 0 ∧
        0 < trajectoryMutualInfoReal y d μ 0 ∧
        trajectoryMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
        nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ <
          max (10 * Real.logb 10 (1 - cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 /
              disturbanceEntropyReal d μ 0))
            (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ∧
        nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ <
          max (10 * Real.logb 10 (1 - trajectoryMutualInfoReal y d μ 0 /
              disturbanceEntropyReal d μ 0))
            (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) := by
  let v₂ : ℝ≥0 := ⟨Real.exp 8, (Real.exp_pos 8).le⟩
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp (Real.exp_pos 8).ne'
  have hv : (1 : ℝ≥0) + v₂ ≠ 0 := add_ne_zero.mpr (Or.inr hv₂)
  let μ := blPairProd 1 v₂
  let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let d := primaryDisturbance p blCoordSum
  let s := scaledFejerFilter
  have hd_eq : d = blCoordSum := primaryDisturbance_blUnitImpulseFilter blCoordSum
  have hd_eq_goal :
      primaryDisturbance (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0)
          (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1 + (ω n).2) =
        blCoordSum :=
    hd_eq
  have hdy : IsJointlyZeroMeanWSS d blCoordFst μ :=
    hd_eq ▸ isJointlyZeroMeanWSS_blCoordSum_blCoordFst 1 v₂
  have hx_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum 1 v₂)
  have hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) := hd_eq ▸ hx_sum
  have hy_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst 1 v₂)
  have hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d blCoordFst μ τ|) :=
    hd_eq ▸ summable_abs_crossCorr_blCoordSum_blCoordFst 1 v₂
  obtain ⟨_, hI_top, hI_real⟩ := trajectoryMutualInfo_blCoordFst_blCoordSum_facts 1 hv₂
  obtain ⟨hIa_top, hIa_pos, hIa_le⟩ :=
    cancellationMutualInfoReal_scaledFejer_facts 1 one_ne_zero hv₂
  have hunc := uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_scaledFejerFilter
  have hH_gt : (9 / 2 : ℝ) < disturbanceEntropyReal d μ 0 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal (hd_eq ▸ map_blCoordSum 1 v₂ 0) hv]
    have h1 : Real.exp 9 = Real.exp 1 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
    have h2 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have h3 : Real.exp 8 < (((1 : ℝ≥0) + v₂ : ℝ≥0) : ℝ) := by
      change Real.exp 8 < 1 + Real.exp 8; linarith
    have hlt : Real.exp 9 < 2 * Real.pi * Real.exp 1 * (((1 : ℝ≥0) + v₂ : ℝ≥0) : ℝ) := by
      calc Real.exp 9 = 1 * Real.exp 1 * Real.exp 8 := by rw [h1]; ring
        _ < 2 * Real.pi * Real.exp 1 * (((1 : ℝ≥0) + v₂ : ℝ≥0) : ℝ) := by gcongr
    have hlog : 9 < Real.log (2 * Real.pi * Real.exp 1 * (((1 : ℝ≥0) + v₂ : ℝ≥0) : ℝ)) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 9) hlt
    linarith
  have hI_traj_eq : trajectoryMutualInfoReal blCoordFst d μ 0 =
      2⁻¹ * Real.log (1 + (Real.exp 8)⁻¹) := by
    rw [hd_eq, hI_real]
    change 2⁻¹ * Real.log (1 + (1 : ℝ) / Real.exp 8) = 2⁻¹ * Real.log (1 + (Real.exp 8)⁻¹)
    rw [one_div]
  have hI_traj_pos : 0 < trajectoryMutualInfoReal blCoordFst d μ 0 := by
    rw [hI_traj_eq]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith [Real.exp_pos (-8), Real.exp_neg 8]))
  have hI_traj_le : trajectoryMutualInfoReal blCoordFst d μ 0 ≤ 2⁻¹ * (Real.exp 8)⁻¹ := by
    rw [hI_traj_eq]; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.exp 8)⁻¹)]
  have hI_traj_lt_H : trajectoryMutualInfoReal blCoordFst d μ 0 < disturbanceEntropyReal d μ 0 := by
    have : (Real.exp 8)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)])
    linarith
  have hpow_d : processPower d μ = Real.exp 8 + 1 := by
    rw [hd_eq, processPower_apply,
      integral_sq_of_map_eq_gaussianReal (measurable_blCoordSum 0) (map_blCoordSum 1 v₂ 0),
      NNReal.coe_add]
    change (1 : ℝ) + Real.exp 8 = Real.exp 8 + 1; ring
  have hnmse_pos : 0 < nmse (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ := by
    rw [nmse_apply]
    exact div_pos ((hd_eq ▸ hunc).trans_le (support_based_error_power_lower_bound hdy hd_sum hy_sum
      hdy_sum p summable_abs_scaledFejerFilter)) (by rw [hpow_d]; positivity)
  have hnmse_le : nmse (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ ≤
      1 - (8 * (Real.exp 8 + 1))⁻¹ := by
    have hpe : processPower (residualErrorLTI d (antiNoiseLTI s blCoordFst)) μ ≤
        Real.exp 8 + 7 / 8 := by
      rw [hd_eq]; exact (processPower_residualErrorLTI_scaledFejer_le 1 v₂).trans_eq
        (by change Real.exp 8 + 7 / 8 * 1 = Real.exp 8 + 7 / 8; ring)
    rw [nmse_apply, hpow_d]
    exact (div_le_div_of_nonneg_right hpe (by positivity)).trans_eq (by field_simp; ring)
  have hratio_lt : trajectoryMutualInfoReal blCoordFst d μ 0 / disturbanceEntropyReal d μ 0 <
      (8 * (Real.exp 8 + 1))⁻¹ := by
    have hexp8_gt9 : (9 : ℝ) < Real.exp 8 := by
      linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    have hd1 := div_le_div_of_nonneg_right hI_traj_le
      (by linarith : (0 : ℝ) ≤ disturbanceEntropyReal d μ 0)
    have hd2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2⁻¹ * (Real.exp 8)⁻¹)
      (by norm_num : (0 : ℝ) < 9 / 2) hH_gt.le
    have hinv : (2⁻¹ * (Real.exp 8)⁻¹) / (9 / 2) < (8 * (Real.exp 8 + 1))⁻¹ := by
      rw [show (2⁻¹ * (Real.exp 8)⁻¹) / (9 / 2) = (9 * Real.exp 8)⁻¹ by field_simp]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    linarith
  have hdb_lt : ∀ r : ℝ, nmse (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ < r →
      nmseDB (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ < 10 * Real.logb 10 r :=
    fun r hr ↦ by
      rw [nmseDB_apply, toDecibels_apply]
      exact mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) hnmse_pos hr) (by norm_num)
  have hIa_le_d : cancellationMutualInfoReal (antiNoiseLTI s blCoordFst) d μ 0 ≤
      trajectoryMutualInfoReal blCoordFst d μ 0 := by
    rw [hd_eq]; exact hIa_le
  refine ⟨1, v₂, 1 + v₂, rfl, rfl, hv, summable_abs_blUnitImpulseFilter,
    summable_abs_scaledFejerFilter, freqSupport_scaledFejerFilter,
    hd_eq_goal ▸ measurable_blCoordSum 0, measurable_blCoordFst,
    measurable_antiNoiseLTI s measurable_blCoordFst 0,
    ProbabilityTheory.ergodic_intShift_infinitePi_const _, hdy, hx_sum, hd_sum, hy_sum, hdy_sum,
    hd_eq_goal ▸ map_blCoordSum 1 v₂ 0,
    (hdy.residualErrorLTI summable_abs_scaledFejerFilter).memLp 0,
    hd_eq_goal ▸ hIa_top, hd_eq_goal ▸ hI_top, hd_eq_goal ▸ hunc, by linarith,
    hd_eq_goal ▸ hIa_pos, hIa_le_d.trans_lt hI_traj_lt_H, hI_traj_pos,
    hI_traj_lt_H, lt_of_lt_of_le (hdb_lt _ (by
      have hdiv := div_le_div_of_nonneg_right hIa_le_d
        (by linarith : (0 : ℝ) ≤ disturbanceEntropyReal d μ 0)
      change nmse (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ <
        1 - cancellationMutualInfoReal (antiNoiseLTI s blCoordFst) d μ 0 /
          disturbanceEntropyReal d μ 0
      linarith)) (le_max_left _ _),
    lt_of_lt_of_le (hdb_lt _ (by
      change nmse (residualErrorLTI d (antiNoiseLTI s blCoordFst)) d μ <
        1 - trajectoryMutualInfoReal blCoordFst d μ 0 / disturbanceEntropyReal d μ 0
      linarith)) (le_max_left _ _)⟩

/-- **Delayed Band-Limited Counterexample to Literal Marginal Equation (13) with
$\sigma_{d, \mathrm{uncancelable}}^2 > 0$.**
With $v_1 = v_2 = (4\pi)^{-1}$, $p(k) = \delta_{k, 0}$, $y(n, \omega) = (\omega_{n+1})_1$, and
$s(k) = \frac{3}{2} \mathrm{fejerHalfBandFilter}(k - 1)$, $I(y(0); d(0)) = 0$ and the literal
marginal Equation (13) RHS equals $0$, while $\sigma_e^2 \le v_2 + \frac{7}{8} v_1 < 2 v_1 =
\sigma_d^2$ gives $\mathrm{NMSE}_{\mathrm{dB}} < 0$. -/
theorem exists_bandLimited_delay_mutualInfo_counterexample_pos_uncancelable :
    ∃ (v₁ v₂ v : ℝ≥0),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
      let x : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := primaryDisturbance p x
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω (n + 1)).1
      let s : ℤ → ℝ := fun k ↦ (3 / 2 : ℝ) * fejerHalfBandFilter (k - 1)
      (v₁ : ℝ) = (4 * Real.pi)⁻¹ ∧ (v₂ : ℝ) = (4 * Real.pi)⁻¹ ∧ v ≠ 0 ∧
        Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
        (∀ ω : ℝ, freqResponse s ω = (3 / 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ)) *
          freqResponse fejerHalfBandFilter ω) ∧
        freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        antiNoiseLTI s y =
          antiNoiseLTI (fun k ↦ (3 / 2 : ℝ) * fejerHalfBandFilter k) (fun n ω ↦ (ω n).1) ∧
        Measurable (d 0) ∧ (∀ k : ℤ, Measurable (y k)) ∧ Measurable (antiNoiseLTI s y 0) ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
        Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧ Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) ∧
        Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧ Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) ∧
        μ.map (d 0) = gaussianReal 0 v ∧ MemLp (residualErrorLTI d (antiNoiseLTI s y) 0) 2 μ ∧
        cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤ ∧
        0 < uncancelablePower p s d μ ∧ disturbanceEntropyReal d μ 0 = 1 / 2 ∧
        cancellationMutualInfoReal y d μ 0 = 0 ∧
        0 < cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 ∧
        cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 < disturbanceEntropyReal d μ 0 ∧
        processPower (residualErrorLTI d (antiNoiseLTI s y)) μ ≤ (v₂ : ℝ) + (7 / 8) * (v₁ : ℝ) ∧
        processPower d μ = 2 * (v₁ : ℝ) ∧ nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ < 0 ∧
        max (10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 /
            disturbanceEntropyReal d μ 0))
          (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
            (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) = 0 ∧
        nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ <
          max (10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 /
              disturbanceEntropyReal d μ 0))
            (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) := by
  let v₀ : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  obtain ⟨hv₀_pos, hv, hH_eq, _, _, _, _, hI_lt⟩ := quarterInvPi_blInfo_facts v₀ rfl
  let μ := blPairProd v₀ v₀
  let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let d := primaryDisturbance p blCoordSum
  let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ blCoordFst (n + 1) ω
  let s := delayedScaledFejerFilter
  have hd_eq : d = blCoordSum := primaryDisturbance_blUnitImpulseFilter blCoordSum
  have hd_eq_goal :
      primaryDisturbance (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0)
          (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1 + (ω n).2) =
        blCoordSum :=
    hd_eq
  have ha_eq : antiNoiseLTI s y = antiNoiseLTI scaledFejerFilter blCoordFst :=
    antiNoiseLTI_delayedScaledFejerFilter_shift blCoordFst
  have ha_eq_goal :
      antiNoiseLTI (fun k : ℤ ↦ (3 / 2 : ℝ) * fejerHalfBandFilter (k - 1))
          (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω (n + 1)).1) =
        antiNoiseLTI scaledFejerFilter blCoordFst :=
    ha_eq
  have hxy := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₀ v₀
  have hdy : IsJointlyZeroMeanWSS d y μ := ⟨hd_eq ▸ hxy.1,
    ⟨⟨fun n ↦ hxy.2.1.memLp (n + 1),
      fun n ↦ by rw [hxy.2.1.integral_eq_zero (n + 1), hxy.2.1.integral_eq_zero (0 + 1)],
      fun t s' ↦ by
        change cov[blCoordFst (t + 1), blCoordFst (s' + 1); μ] =
          cov[blCoordFst (t - s' + 1), blCoordFst (0 + 1); μ]
        have h1 := hxy.2.1.isWeaklyStationary.cov_sub_eq_autocovariance (t + 1) (t - s')
        have h2 := hxy.2.1.isWeaklyStationary.cov_sub_eq_autocovariance (t - s' + 1) (t - s')
        rw [show (t + 1) - (t - s') = s' + 1 by ring] at h1
        rw [show (t - s' + 1) - (t - s') = 0 + 1 by ring] at h2; rw [h1, h2]⟩,
      fun n ↦ hxy.2.1.integral_eq_zero (n + 1)⟩,
    fun n m ↦ by
      rw [hd_eq]; change ∫ ω, blCoordSum n ω * blCoordFst (m + 1) ω ∂μ =
        ∫ ω, blCoordSum 0 ω * blCoordFst (m - n + 1) ω ∂μ
      rw [hxy.2.2 n (m + 1), show (m + 1) - n = m - n + 1 by ring]⟩
  have hx_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₀ v₀)
  have hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) := hd_eq ▸ hx_sum
  have hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) := by
    simp_rw [show ∀ τ : ℤ, autoCorr y μ τ = autoCorr blCoordFst μ τ from fun τ ↦ by
      rw [autoCorr_apply]; change ∫ ω, blCoordFst (0 + 1) ω * blCoordFst (-τ + 1) ω ∂μ = _
      rw [show (-τ + 1 : ℤ) = (0 + 1) - τ by ring, hxy.2.1.integral_mul_sub_eq_autoCorr (0 + 1) τ]]
    exact IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst v₀ v₀)
  have hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) := by
    simp_rw [show ∀ τ : ℤ, crossCorr d y μ τ =
      crossCorr blCoordSum blCoordFst μ (τ - 1) from fun τ ↦ by
      rw [crossCorr_apply, crossCorr_apply, hd_eq]
      change ∫ ω, blCoordSum 0 ω * blCoordFst (-τ + 1) ω ∂μ =
        ∫ ω, blCoordSum 0 ω * blCoordFst (-(τ - 1)) ω ∂μ
      rw [show (-τ + 1 : ℤ) = -(τ - 1) by ring]]
    exact (Equiv.subRight 1).summable_iff.mpr (summable_abs_crossCorr_blCoordSum_blCoordFst v₀ v₀)
  have hy_meas : ∀ k : ℤ, Measurable (y k) := fun k ↦ measurable_blCoordFst (k + 1)
  obtain ⟨hIa_top, hIa_pos, hIa_le⟩ :=
    cancellationMutualInfoReal_scaledFejer_facts v₀ hv₀_pos.ne' hv₀_pos.ne'
  have hunc : 0 < uncancelablePower p s d μ :=
    hd_eq ▸ uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_delayedScaledFejerFilter
  have hIy_eq : cancellationMutualInfoReal y d μ 0 = 0 :=
    cancellationMutualInfoReal_eq_zero_of_indepFun (hy_meas 0).aemeasurable
      (hd_eq ▸ measurable_blCoordSum 0).aemeasurable <| by
        rw [show y 0 = Prod.fst ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω (0 + 1)) from rfl,
          show d 0 = (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun ω : ℤ → ℝ × ℝ ↦ ω 0) from by
            ext ω; rw [hd_eq]; rfl]
        exact indepFun_blCoord_ne (by decide : (0 + 1 : ℤ) ≠ 0) measurable_fst
          (measurable_fst.add measurable_snd)
  have hIa_lt_H : cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 <
      disturbanceEntropyReal d μ 0 := by rw [ha_eq, hd_eq]; exact hIa_le.trans_lt hI_lt
  have hpow_d : processPower d μ = 2 * (v₀ : ℝ) := by
    rw [hd_eq, processPower_apply,
      integral_sq_of_map_eq_gaussianReal (measurable_blCoordSum 0) (map_blCoordSum v₀ v₀ 0),
      NNReal.coe_add]; ring
  have hpow_e_le : processPower (residualErrorLTI d (antiNoiseLTI s y)) μ ≤
      (v₀ : ℝ) + (7 / 8) * (v₀ : ℝ) := by
    rw [hd_eq, ha_eq]; exact processPower_residualErrorLTI_scaledFejer_le v₀ v₀
  have hdb_neg : nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ < 0 := by
    have hpos : 0 < nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
      rw [nmse_apply]; exact div_pos (hunc.trans_le (support_based_error_power_lower_bound hdy
        hd_sum hy_sum hdy_sum p summable_abs_delayedScaledFejerFilter)) (by rw [hpow_d]; positivity)
    have hlt1 : nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ < 1 := by
      rw [nmse_apply, div_lt_one (by rw [hpow_d]; positivity), hpow_d]
      linarith [show (0 : ℝ) < v₀ from hv₀_pos]
    rw [nmseDB_apply, toDecibels_apply]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.logb_neg (by norm_num) hpos hlt1)
  have hrhs_eq : max (10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 /
        disturbanceEntropyReal d μ 0))
      (10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) = 0 := by
    have hl : 10 * Real.logb 10 (1 - cancellationMutualInfoReal y d μ 0 /
        disturbanceEntropyReal d μ 0) = 0 := by
      have hHd : disturbanceEntropyReal d μ 0 = 1 / 2 := by rw [hd_eq]; exact hH_eq
      rw [hIy_eq, hHd, zero_div, sub_zero, Real.logb_one, mul_zero]
    have hpow_pos : 0 < processPower d μ := by rw [hpow_d]; positivity
    have hdiv := uncancelablePower_div_processPower_eq_ratio_integrals hdy.1 hd_sum p s
    have hrat_nonneg : 0 ≤ (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) := by
      rw [← hdiv]; exact div_nonneg hunc.le hpow_pos.le
    have hrat_le_one : (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) ≤ 1 := by
      rw [← hdiv]
      exact div_le_one_of_le₀ (uncancelablePower_le_processPower hdy.1 hd_sum p s) hpow_pos.le
    have hr_nonpos : 10 * Real.logb 10 ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (Real.logb_nonpos (by norm_num) hrat_nonneg hrat_le_one)
    rw [hl, max_eq_left hr_nonpos]
  have hIa_top_d : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤ := by
    rw [ha_eq, hd_eq]; exact hIa_top
  have hH_eq_d : disturbanceEntropyReal d μ 0 = 1 / 2 := by rw [hd_eq]; exact hH_eq
  have hIa_pos_d : 0 < cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0 := by
    rw [ha_eq, hd_eq]; exact hIa_pos
  refine ⟨v₀, v₀, v₀ + v₀, rfl, rfl, hv, summable_abs_blUnitImpulseFilter,
    summable_abs_delayedScaledFejerFilter, freqResponse_delayedScaledFejerFilter,
    freqSupport_delayedScaledFejerFilter, ha_eq_goal, hd_eq_goal ▸ measurable_blCoordSum 0, hy_meas,
    ha_eq_goal ▸ measurable_antiNoiseLTI scaledFejerFilter measurable_blCoordFst 0,
    ProbabilityTheory.ergodic_intShift_infinitePi_const _, hdy, hx_sum, hd_sum, hy_sum, hdy_sum,
    hd_eq_goal ▸ map_blCoordSum v₀ v₀ 0,
    (hdy.residualErrorLTI summable_abs_delayedScaledFejerFilter).memLp 0,
    hIa_top_d, hunc, hH_eq_d, hIy_eq, hIa_pos_d, hIa_lt_H, hpow_e_le, hpow_d, hdb_neg, hrhs_eq,
    hrhs_eq.symm ▸ hdb_neg⟩

end BandLimitedCounterexamples

end Papers.arxiv_2505_17877
