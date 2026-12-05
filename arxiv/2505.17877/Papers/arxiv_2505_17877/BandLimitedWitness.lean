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

public import Papers.arxiv_2505_17877.BandLimitedCounterexamples
public import Papers.arxiv_2505_17877.BandLimitedGaussianCarrier
public import Papers.arxiv_2505_17877.BlockRateShannon
public import Papers.arxiv_2505_17877.GeneralWSSSupport

import Mathlib.Probability.Independence.InfinitePi

/-!
# Band-Limited Stationary Ergodic Gaussian ANC Witnesses and Counterexamples

This module builds on `Papers.arxiv_2505_17877.BandLimitedGaussianCarrier` to construct
non-vacuous stationary ergodic Gaussian ANC witnesses for the unconditional Gaussian-exponential
unified decibel NMSE lower bounds, unit-variance white-noise bounds, nonzero-mean jointly WSS
unified bounds, and asymptotic block-rate Shannon bounds under standard Lean axioms, and re-exports
`Papers.arxiv_2505_17877.BandLimitedCounterexamples`.

## Main declarations

- `Papers.arxiv_2505_17877.exists_bandLimited_unified_nmseDB_witness`: non-vacuous stationary
  ergodic Gaussian ANC witness with strictly positive uncancelable spectral power and strictly
  positive trajectory mutual information verifying the unconditional Gaussian-exponential unified
  bounds.
- `Papers.arxiv_2505_17877.exists_unit_white_noise_error_power_dB_witness`: non-vacuous stationary
  ergodic Gaussian witness simultaneously satisfying both unconditional Gaussian-exponential
  error-power and $\mathrm{NMSE}_{\mathrm{dB}}$ lower bounds.
- `Papers.arxiv_2505_17877.exists_bandLimited_primaryDisturbance_unified_nmseDB_witness`:
  primary-disturbance witness verifying
  `unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp`.
- `Papers.arxiv_2505_17877.exists_bandLimited_jointlyWSS_nonzero_mean_unified_witness`:
  non-zero-mean jointly WSS stationary ergodic Gaussian witness verifying
  `support_based_nmseDB_lower_bound_of_jointlyWSS` and
  `unified_nmseDB_lower_bound_trajectory_gaussian_exp_of_jointlyWSS`.
- `Papers.arxiv_2505_17877.exists_bandLimited_rate_trajectory_shannon_witness`: asymptotic
  block-rate Shannon witness verifying `shannon_exp_processPower_lower_bound_rate` and
  `unified_nmseDB_lower_bound_rate_trajectory_shannon`.
- Re-exported from `Papers.arxiv_2505_17877.BandLimitedCounterexamples`:
  `Papers.arxiv_2505_17877.exists_bandLimited_unified_nmseDB_counterexample_pos_uncancelable` and
  `Papers.arxiv_2505_17877.exists_bandLimited_delay_mutualInfo_counterexample_pos_uncancelable`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

section BandLimitedGaussianWitness

/-- **Non-Vacuous Band-Limited Stationary Ergodic Gaussian ANC Witness.**
There exist a stationary ergodic i.i.d. Gaussian product measure $\mu = \bigotimes_{k \in
\mathbb{Z}} (\mathcal{N}(0, v_1) \otimes \mathcal{N}(0, v_2))$ with $v_1 = v_2 = (4\pi)^{-1}$,
primary path $p(k) = \delta_{k, 0}$, and band-limited Fejér secondary path
$s = \mathrm{fejerHalfBandFilter}$ such that $H(d(0)) = 1/2$,
$0 < I(y(\cdot); d(0)) = I(y(0); d(0)) = \frac{1}{2}\log 2 < H(d(0))$,
$\sigma_{d, \mathrm{uncancelable}}^2 > 0$, and both
`unified_nmseDB_lower_bound_trajectory_gaussian_exp` and
`unified_nmseDB_lower_bound_antiNoiseWithSpeaker_gaussian_exp` hold simultaneously. -/
theorem exists_bandLimited_unified_nmseDB_witness :
    ∃ (v₁ v₂ : ℝ≥0),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let s : ℤ → ℝ := fejerHalfBandFilter
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
      0 < v₁ ∧ 0 < v₂ ∧
        Summable (fun k : ℤ ↦ |p k|) ∧
        Summable (fun k : ℤ ↦ |s k|) ∧
        freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
        IsJointlyZeroMeanWSS d y μ ∧
        0 < uncancelablePower p s d μ ∧
        disturbanceEntropyReal d μ 0 = 1 / 2 ∧
        trajectoryMutualInfo y d μ 0 = cancellationMutualInfo y d μ 0 ∧
        0 < trajectoryMutualInfoReal y d μ 0 ∧
        trajectoryMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
        max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
          (10 * Real.logb 10
            ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
          nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ ∧
        max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
          (10 * Real.logb 10
            ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
          nmseDB (residualErrorLTI d (antiNoiseWithSpeaker s id y)) d μ := by
  let v₀ : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  obtain ⟨hv₀_pos, hv, hHd_eq, htraj_eq, htraj_top, _, hI_pos, hI_lt⟩ :=
    quarterInvPi_blInfo_facts v₀ rfl
  have hdy := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₀ v₀
  have hd_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₀ v₀)
  have hy_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst v₀ v₀)
  have hdy_sum := summable_abs_crossCorr_blCoordSum_blCoordFst v₀ v₀
  have hunc := uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_fejerHalfBandFilter
  exact ⟨v₀, v₀, hv₀_pos, hv₀_pos, summable_abs_blUnitImpulseFilter,
    summable_abs_fejerHalfBandFilter, freqSupport_fejerHalfBandFilter,
    ProbabilityTheory.ergodic_intShift_infinitePi_const _, hdy, hunc, hHd_eq, htraj_eq,
    hI_pos, hI_lt,
    unified_nmseDB_lower_bound_trajectory_gaussian_exp hdy hd_sum hy_sum hdy_sum
      blUnitImpulseFilter summable_abs_fejerHalfBandFilter (measurable_blCoordSum 0)
      measurable_blCoordFst (map_blCoordSum v₀ v₀ 0) hv htraj_top hunc,
    unified_nmseDB_lower_bound_antiNoiseWithSpeaker_gaussian_exp (fLS := id) hdy hd_sum hy_sum
      hdy_sum blUnitImpulseFilter summable_abs_fejerHalfBandFilter (measurable_blCoordSum 0)
      measurable_blCoordFst measurable_id (map_blCoordSum v₀ v₀ 0) hv htraj_top hunc⟩

/-- **Non-Vacuous Stationary Ergodic Gaussian Witness for Both Unconditional Gaussian-Exponential
Bounds.**
With $v_1 = v_2 = 1/2$, unit-variance white noise $x(n) = (\omega_n)_1 + (\omega_n)_2$, single-tap
primary path $p(k) = \sqrt{(2\pi)^{-1}} \delta_{k, 0}$ ($\|P(z)\|_2^2 = (2\pi)^{-1} \le 1$), and
$f(u) = \sqrt{(2\pi)^{-1}} u$, all hypotheses and conclusions of both
`info_error_power_dB_lower_bound_unit_white_noise_gaussian_exp` and
`info_nmseDB_lower_bound_gaussian_exp` hold simultaneously. -/
theorem exists_unit_white_noise_error_power_dB_witness :
    ∃ (v₁ v₂ v : ℝ≥0) (c : ℝ),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
      let x : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let p : ℤ → ℝ := fun k ↦ if k = 0 then c else 0
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := primaryDisturbance p x
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
      let f : ℝ → ℝ := fun u ↦ c * u
      v₁ = 1 / 2 ∧ v₂ = 1 / 2 ∧ v ≠ 0 ∧ c = Real.sqrt ((2 * Real.pi)⁻¹) ∧
        ProbabilityTheory.IsWhiteNoise x 1 μ ∧ Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧
        Summable (fun k : ℤ ↦ |p k|) ∧ filterH2NormSq p = (2 * Real.pi)⁻¹ ∧
        0 < filterH2NormSq p ∧ filterH2NormSq p ≤ 1 ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧ IsJointlyZeroMeanWSS d y μ ∧
        Measurable (d 0) ∧ Measurable (y 0) ∧ Measurable f ∧
        μ.map (d 0) = gaussianReal 0 v ∧ MemLp (residualError d y f 0) 2 μ ∧
        cancellationMutualInfo y d μ 0 ≠ ⊤ ∧ disturbanceEntropyReal d μ 0 = 1 / 2 ∧
        0 < cancellationMutualInfoReal y d μ 0 ∧
        cancellationMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
        toDecibels (Real.exp (-2 * cancellationMutualInfoReal y d μ 0)) +
          10 * Real.logb 10 (filterH2NormSq p) ≤
          toDecibels (processPower (residualError d y f) μ) ∧
        toDecibels (Real.exp (-2 * cancellationMutualInfoReal y d μ 0)) ≤
          nmseDB (residualError d y f) d μ := by
  let v : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩
  let ve : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (inv_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
  have hve : ve ≠ 0 := NNReal.coe_ne_zero.mp (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  let c : ℝ := Real.sqrt ((2 * Real.pi)⁻¹)
  have hc_sq : c ^ 2 = (2 * Real.pi)⁻¹ := Real.sq_sqrt (by positivity)
  let μ := blPairProd (1 / 2) (1 / 2)
  let p : ℤ → ℝ := fun k ↦ if k = 0 then c else 0
  let d := primaryDisturbance p blCoordSum
  let f : ℝ → ℝ := fun u ↦ c * u
  let e₂ : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ c * blCoordSnd n ω
  have hx_wn : ProbabilityTheory.IsWhiteNoise blCoordSum 1 μ := by
    simpa only [show ((1 / 2 : ℝ≥0) : ℝ) + (1 / 2 : ℝ≥0) = 1 by norm_num] using
      isWhiteNoise_blCoordSum (1 / 2) (1 / 2)
  have hp_sum : Summable (fun k : ℤ ↦ |p k|) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [p, Finset.notMem_singleton.mp hk]
  have hp_h2 : filterH2NormSq p = (2 * Real.pi)⁻¹ := by
    rw [filterH2NormSq_eq_tsum_sq hp_sum, tsum_eq_single 0] <;> simp [p, *]
  have hd_eq : d = fun n ω ↦ c * blCoordSum n ω := by
    ext n ω; dsimp only [d]; rw [primaryDisturbance_apply, ltiFilter_apply, tsum_eq_single 0]
    · simp [p]
    · intro b' hb'; simp [p, hb']
  have hd_meas : Measurable (d 0) := hd_eq ▸ measurable_const.mul (measurable_blCoordSum 0)
  have hf_meas : Measurable f := measurable_const_mul c
  have he₂_meas : Measurable (e₂ 0) := measurable_const.mul (measurable_blCoordSnd 0)
  have hmap_d : μ.map (d 0) = gaussianReal 0 v := by
    have h1 : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = (1 : ℝ≥0) := by ext; norm_num
    rw [show d 0 = (c * ·) ∘ blCoordSum 0 from by rw [hd_eq]; rfl,
      ← Measure.map_map hf_meas (measurable_blCoordSum 0), map_blCoordSum, h1,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.coe_injective
    change c ^ 2 * (1 : ℝ) = (2 * Real.pi)⁻¹
    rw [hc_sq, mul_one]
  have hmap_e₂ : μ.map (e₂ 0) = gaussianReal 0 ve := by
    rw [show e₂ 0 = (c * ·) ∘ blCoordSnd 0 from rfl,
      ← Measure.map_map hf_meas (measurable_blCoordSnd 0), map_blCoordSnd,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; change c ^ 2 * (1 / 2 : ℝ) = (4 * Real.pi)⁻¹; rw [hc_sq]; ring
  have hres_eq : residualError d blCoordFst f = e₂ := by
    ext n ω
    simp only [residualError_apply, hd_eq, blCoordSum_apply, blCoordFst_apply, blCoordSnd_apply,
      f, e₂]
    ring
  have he2 : MemLp (residualError d blCoordFst f 0) 2 μ :=
    hres_eq ▸ memLp_of_map_eq_gaussianReal he₂_meas hmap_e₂
  have hHd_eq : disturbanceEntropyReal d μ 0 = 1 / 2 := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal hmap_d hv,
      show 2 * Real.pi * Real.exp 1 * (v : ℝ) = Real.exp 1 by
        change 2 * Real.pi * Real.exp 1 * (2 * Real.pi)⁻¹ = Real.exp 1; field_simp, Real.log_exp]
    norm_num
  have hHe₂_eq : disturbanceEntropyReal e₂ μ 0 = 1 / 2 * (1 - Real.log 2) := by
    rw [disturbanceEntropyReal_of_map_eq_gaussianReal hmap_e₂ hve,
      show 2 * Real.pi * Real.exp 1 * (ve : ℝ) = Real.exp 1 / 2 by
        change 2 * Real.pi * Real.exp 1 * (4 * Real.pi)⁻¹ = Real.exp 1 / 2; field_simp; ring,
      Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]; norm_num
  have hid := disturbanceEntropy_sub_cancellationMutualInfo_eq hd_meas (measurable_blCoordFst 0)
    hf_meas (memLp_of_map_eq_gaussianReal hd_meas hmap_d) he2
  rw [show cancellationMutualInfo blCoordFst (residualError d blCoordFst f) μ 0 = 0 by
      rw [hres_eq, (cancellationMutualInfo_eq_zero_iff_indepFun
        (measurable_blCoordFst 0).aemeasurable he₂_meas.aemeasurable).mpr
        ((indepFun_blCoordFst_blCoordSnd (1 / 2) (1 / 2) 0 0).comp measurable_id hf_meas)],
    EReal.coe_ennreal_zero, sub_zero, hres_eq, disturbanceEntropy_of_map_eq_gaussianReal hmap_d hv,
    disturbanceEntropy_of_map_eq_gaussianReal hmap_e₂ hve] at hid
  have hI_top : cancellationMutualInfo blCoordFst d μ 0 ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hid; exact EReal.coe_ne_bot _ hid.symm
  rw [← EReal.coe_ennreal_toReal hI_top, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    ← cancellationMutualInfoReal_apply, ← disturbanceEntropyReal_of_map_eq_gaussianReal hmap_d hv,
    ← disturbanceEntropyReal_of_map_eq_gaussianReal hmap_e₂ hve] at hid
  have hI_eq : cancellationMutualInfoReal blCoordFst d μ 0 = 1 / 2 * Real.log 2 := by linarith
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hI_pos : 0 < cancellationMutualInfoReal blCoordFst d μ 0 := by
    rw [hI_eq]; exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hI_lt : cancellationMutualInfoReal blCoordFst d μ 0 < disturbanceEntropyReal d μ 0 := by
    linarith
  have hp_pos : 0 < filterH2NormSq p := by rw [hp_h2]; positivity
  have hp_le : filterH2NormSq p ≤ 1 := by
    rw [hp_h2]; exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  exact ⟨1 / 2, 1 / 2, v, c, rfl, rfl, hv, rfl, hx_wn, IsWhiteNoise.summable_abs_autoCorr hx_wn,
    hp_sum, hp_h2, hp_pos, hp_le, ProbabilityTheory.ergodic_intShift_infinitePi_const _,
    (isJointlyZeroMeanWSS_blCoordSum_blCoordFst (1 / 2) (1 / 2)).primaryDisturbance_left hp_sum,
    hd_meas, measurable_blCoordFst 0, hf_meas, hmap_d, he2, hI_top, hHd_eq, hI_pos, hI_lt,
    info_error_power_dB_lower_bound_unit_white_noise_gaussian_exp hx_wn hp_sum hd_meas
      (measurable_blCoordFst 0) hf_meas hmap_d hv he2 hI_top,
    info_nmseDB_lower_bound_gaussian_exp hd_meas (measurable_blCoordFst 0) hf_meas hmap_d hv he2
      hI_top⟩

/-- **Primary-Disturbance Band-Limited Witness for
`unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp`.**
Verifies all hypotheses and the conclusion of
`unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp` on
$d = \mathrm{primaryDisturbance}(p, x)$ with $p(k) = \delta_{k, 0}$,
$s = \mathrm{fejerHalfBandFilter}$, $v_1 = v_2 = (4\pi)^{-1}$, and
$\sigma_{d, \mathrm{uncancelable}}^2 > 0$. -/
theorem exists_bandLimited_primaryDisturbance_unified_nmseDB_witness :
    ∃ (v₁ v₂ v : ℝ≥0),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let s : ℤ → ℝ := fejerHalfBandFilter
      let x : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
      (v₁ : ℝ) = (4 * Real.pi)⁻¹ ∧ (v₂ : ℝ) = (4 * Real.pi)⁻¹ ∧ v ≠ 0 ∧ 0 < v₁ ∧ 0 < v₂ ∧
        IsJointlyZeroMeanWSS x y μ ∧ Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) ∧
        Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧ Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|) ∧
        Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
        freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
        Measurable (primaryDisturbance p x 0) ∧ (∀ k : ℤ, Measurable (y k)) ∧
        μ.map (primaryDisturbance p x 0) = gaussianReal 0 v ∧
        trajectoryMutualInfo y (primaryDisturbance p x) μ 0 ≠ ⊤ ∧
        disturbanceEntropyReal (primaryDisturbance p x) μ 0 = 1 / 2 ∧
        0 < trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0 ∧
        trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0 <
          disturbanceEntropyReal (primaryDisturbance p x) μ 0 ∧
        0 < uncancelablePower p s (primaryDisturbance p x) μ ∧
        max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0)))
          (10 * Real.logb 10
            ((∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) /
              (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω))) ≤
          nmseDB (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y))
            (primaryDisturbance p x) μ := by
  let v₀ : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  obtain ⟨hv₀_pos, hv, hH_eq, _, hI_top, _, hI_pos, hI_lt⟩ := quarterInvPi_blInfo_facts v₀ rfl
  let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hd_eq : primaryDisturbance p blCoordSum = blCoordSum :=
    primaryDisturbance_blUnitImpulseFilter blCoordSum
  have hxy := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₀ v₀
  have hx_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₀ v₀)
  have hy_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst v₀ v₀)
  have hxy_sum := summable_abs_crossCorr_blCoordSum_blCoordFst v₀ v₀
  have hunc := uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_fejerHalfBandFilter
  refine ⟨v₀, v₀, v₀ + v₀, rfl, rfl, hv, hv₀_pos, hv₀_pos, hxy, hx_sum, hy_sum, hxy_sum,
    summable_abs_blUnitImpulseFilter, summable_abs_fejerHalfBandFilter,
    freqSupport_fejerHalfBandFilter, ProbabilityTheory.ergodic_intShift_infinitePi_const _,
    (by rw [hd_eq]; exact measurable_blCoordSum 0), measurable_blCoordFst,
    (by rw [hd_eq]; exact map_blCoordSum v₀ v₀ 0),
    (by rw [hd_eq]; exact hI_top), (by rw [hd_eq]; exact hH_eq),
    (by rw [hd_eq]; exact hI_pos), (by rw [hd_eq]; exact hI_lt),
    (by rw [hd_eq]; exact hunc),
    unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp (x := blCoordSum)
      (p := p) (s := fejerHalfBandFilter) hxy hx_sum hy_sum hxy_sum
      summable_abs_blUnitImpulseFilter summable_abs_fejerHalfBandFilter
      (by rw [hd_eq]; exact measurable_blCoordSum 0) measurable_blCoordFst
      (by rw [hd_eq]; exact map_blCoordSum v₀ v₀ 0) hv
      (by rw [hd_eq]; exact hI_top) (by rw [hd_eq]; exact hunc)⟩

/-- **Non-Zero-Mean Jointly WSS Band-Limited Gaussian ANC Witness.**
There exist $v_1 = v_2 = (4\pi)^{-1}$, stationary ergodic i.i.d. Gaussian product measure
$\mu = \bigotimes_{k \in \mathbb{Z}} (\mathcal{N}(0, v_1) \otimes \mathcal{N}(0, v_2))$,
primary path $p(k) = \delta_{k, 0}$, Fejér half-band secondary path $s =
\mathrm{fejerHalfBandFilter}$,
zero-mean disturbance $d(n, \omega) = (\omega_n)_1 + (\omega_n)_2$, and strictly nonzero-mean
reference $y(n, \omega) = (\omega_n)_1 + 1$ ($\mathbb{E}[y(0)] = 1$) such that `(d, y)` is
jointly WSS (`IsJointlyWSS`), $\sigma_{d, \mathrm{uncancelable}}^2 > 0$,
$0 < I(y(\cdot); d(0)) < H(d(0))$, and both
`support_based_nmseDB_lower_bound_of_jointlyWSS` and
`unified_nmseDB_lower_bound_trajectory_gaussian_exp_of_jointlyWSS` hold simultaneously. -/
theorem exists_bandLimited_jointlyWSS_nonzero_mean_unified_witness :
    ∃ (v₁ v₂ : ℝ≥0),
      let μ : Measure (ℤ → ℝ × ℝ) :=
        Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let s : ℤ → ℝ := fejerHalfBandFilter
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + 1
      0 < v₁ ∧ 0 < v₂ ∧
        Summable (fun k : ℤ ↦ |p k|) ∧
        Summable (fun k : ℤ ↦ |s k|) ∧
        freqSupport s = Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
        IsZeroMeanWSS d μ ∧
        IsJointlyWSS d y μ ∧
        ∫ ω, y 0 ω ∂μ = 1 ∧
        0 < uncancelablePower p s d μ ∧
        0 < trajectoryMutualInfoReal y d μ 0 ∧
        trajectoryMutualInfoReal y d μ 0 < disturbanceEntropyReal d μ 0 ∧
        10 * Real.logb 10
          ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
            (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
          nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ ∧
        max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
          (10 * Real.logb 10
            ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
          nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  let v₀ : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  obtain ⟨hv₀_pos, hv, _, _, htraj_top, _, hI_pos, hI_lt⟩ := quarterInvPi_blInfo_facts v₀ rfl
  let μ := blPairProd v₀ v₀
  let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ blCoordFst n ω + 1
  have hdy₀ := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₀ v₀
  have hd0 : IsZeroMeanWSS blCoordSum μ := hdy₀.1
  have hdy : IsJointlyWSS blCoordSum y μ := by
    refine ⟨hd0.isWeaklyStationary, hdy₀.2.1.isWeaklyStationary.add_const 1, fun n m ↦ ?_⟩
    change cov[blCoordSum n, fun ω ↦ blCoordFst m ω + 1; μ] =
      cov[blCoordSum 0, fun ω ↦ blCoordFst (m - n) ω + 1; μ]
    rw [ProbabilityTheory.covariance_add_const_right ((hdy₀.2.1.memLp m).integrable one_le_two),
      ProbabilityTheory.covariance_add_const_right
        ((hdy₀.2.1.memLp (m - n)).integrable one_le_two),
      hdy₀.isJointlyWSS.2.2 n m]
  have hy_mean : ∫ ω, y 0 ω ∂μ = 1 := by
    change ∫ ω, blCoordFst 0 ω + (1 : ℝ) ∂μ = 1
    rw [integral_add ((hdy₀.2.1.memLp 0).integrable one_le_two) (integrable_const (1 : ℝ)),
      hdy₀.2.1.integral_eq_zero 0, zero_add, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hd_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₀ v₀)
  have hy_sum : Summable (fun τ : ℤ ↦ |ProbabilityTheory.autocovariance y μ τ|) := by
    simp_rw [show ∀ τ : ℤ, ProbabilityTheory.autocovariance y μ τ =
        ProbabilityTheory.autocovariance blCoordFst μ τ from
      fun τ ↦ ProbabilityTheory.autocovariance_add_const (fun t ↦ hdy₀.2.1.memLp t) 1 τ]
    exact (isWhiteNoise_blCoordFst v₀ v₀).summable_abs_autocovariance
  have hdy_sum : Summable (fun τ : ℤ ↦ |crossCov blCoordSum y μ τ|) := by
    simp_rw [show ∀ τ : ℤ, crossCov blCoordSum y μ τ = crossCorr blCoordSum blCoordFst μ τ from
      fun τ ↦ by
        rw [crossCov_apply, show y (-τ) = fun ω ↦ blCoordFst (-τ) ω + 1 from rfl,
          ProbabilityTheory.covariance_add_const_right
            ((hdy₀.2.1.memLp (-τ)).integrable one_le_two),
          ← crossCov_apply, hdy₀.crossCov_eq_crossCorr τ]]
    exact summable_abs_crossCorr_blCoordSum_blCoordFst v₀ v₀
  have hy_sub : (fun m ω ↦ y m ω - (1 : ℝ)) = blCoordFst :=
    funext fun m ↦ funext fun ω ↦ add_sub_cancel_right (blCoordFst m ω) 1
  have hI_eq : trajectoryMutualInfo y blCoordSum μ 0 =
      trajectoryMutualInfo blCoordFst blCoordSum μ 0 := by
    rw [← trajectoryMutualInfo_sub_const_eq (y := y) (d := blCoordSum) (μ := μ) (1 : ℝ) 0, hy_sub]
  have hI_real_eq : trajectoryMutualInfoReal y blCoordSum μ 0 =
      trajectoryMutualInfoReal blCoordFst blCoordSum μ 0 := by
    rw [trajectoryMutualInfoReal_apply, trajectoryMutualInfoReal_apply, hI_eq]
  have hy_meas : ∀ k : ℤ, Measurable (y k) := fun k ↦ (measurable_blCoordFst k).add_const 1
  have hunc := uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_fejerHalfBandFilter
  exact ⟨v₀, v₀, hv₀_pos, hv₀_pos, summable_abs_blUnitImpulseFilter,
    summable_abs_fejerHalfBandFilter, freqSupport_fejerHalfBandFilter,
    ProbabilityTheory.ergodic_intShift_infinitePi_const _, hd0, hdy, hy_mean, hunc,
    hI_real_eq ▸ hI_pos, hI_real_eq ▸ hI_lt,
    support_based_nmseDB_lower_bound_of_jointlyWSS hd0 hdy hd_sum hy_sum hdy_sum
      blUnitImpulseFilter summable_abs_fejerHalfBandFilter hunc,
    unified_nmseDB_lower_bound_trajectory_gaussian_exp_of_jointlyWSS hd0 hdy hd_sum hy_sum
      hdy_sum blUnitImpulseFilter summable_abs_fejerHalfBandFilter (measurable_blCoordSum 0)
      hy_meas (map_blCoordSum v₀ v₀ 0) hv (hI_eq ▸ htraj_top) hunc⟩

private lemma klDiv_map_of_leftInverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β} (hf : Measurable f) {g : β → α} (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν hf) ?_
  have hback := InformationTheory.klDiv_map_le (μ.map f) (ν.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hinv.comp_eq_id, Measure.map_id,
    Measure.map_id] at hback

private lemma blockTrajectoryMutualInfo_eq_blockCancellationMutualInfo_of_iid
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] {g : ℝ × ℝ → ℝ} (hg : Measurable g) (N : ℕ) :
    blockTrajectoryMutualInfo (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) N =
      blockCancellationMutualInfo (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) N := by
  let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
  let S : Set ℤ := Set.range (fun i : Fin N ↦ (i : ℤ))
  let T : Set ℤ := Sᶜ
  let W := ↥T → ℝ
  let Z : ℤ → (ℤ → ℝ × ℝ) → ℝ × ℝ := fun k ω ↦ ω k
  have hZ : iIndepFun Z μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ : ℤ ↦ id) fun _ ↦ measurable_id
  have hST : Disjoint S T := disjoint_compl_right
  have hZ_pre : iIndepFun (fun i : ↥(S ∪ T) ↦ Z i) μ := hZ.precomp Subtype.coe_injective
  have hZ_meas : ∀ i ∈ S ∪ T, Measurable (Z i) := fun i _ ↦ measurable_pi_apply i
  let Y_S : (ℤ → ℝ × ℝ) → (Fin N → ℝ) := fun ω i ↦ (ω (i : ℤ)).1
  let D_S : (ℤ → ℝ × ℝ) → (Fin N → ℝ) := fun ω i ↦ g (ω (i : ℤ))
  let U : (ℤ → ℝ × ℝ) → (Fin N → ℝ) × (Fin N → ℝ) := fun ω ↦ (Y_S ω, D_S ω)
  let V : (ℤ → ℝ × ℝ) → W := fun ω k ↦ (ω k.1).1
  have hY_S_meas : Measurable Y_S :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply (i : ℤ))
  have hD_S_meas : Measurable D_S :=
    measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply (i : ℤ))
  have hU_meas : Measurable U := hY_S_meas.prodMk hD_S_meas
  have hV_meas : Measurable V :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)
  have hY_S_block : Measurable[TauCeti.Probability.blockSigma Z S] Y_S :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z S) _ Y_S fun i ↦
      measurable_fst.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_range_self i))
  have hD_S_block : Measurable[TauCeti.Probability.blockSigma Z S] D_S :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z S) _ D_S fun i ↦
      hg.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_range_self i))
  have hU_block : Measurable[TauCeti.Probability.blockSigma Z S] U := hY_S_block.prodMk hD_S_block
  have hV_block : Measurable[TauCeti.Probability.blockSigma Z T] V :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z T) _ V fun k ↦
      measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) k.2)
  have hUV : U ⟂ᵢ[μ] V :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_pre hZ_meas hST hU_block hV_block
  have hY_SV : Y_S ⟂ᵢ[μ] V :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_pre hZ_meas hST hY_S_block hV_block
  have hmap_UV : μ.map (fun ω ↦ (U ω, V ω)) = (μ.map U).prod (μ.map V) :=
    hUV.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable
  have hmap_Y_SV : μ.map (fun ω ↦ (Y_S ω, V ω)) = (μ.map Y_S).prod (μ.map V) :=
    hY_SV.map_prod_eq_prod_map_map hY_S_meas.aemeasurable hV_meas.aemeasurable
  have hnotS : ∀ {k : ℤ}, ¬ (0 ≤ k ∧ k < (N : ℤ)) → k ∈ T := by
    intro k hk ⟨i, hi⟩
    exact hk ⟨hi ▸ Int.natCast_nonneg i.1, hi ▸ Int.ofNat_lt.mpr i.isLt⟩
  let F₀ : (Fin N → ℝ) × W → (ℤ → ℝ) := fun p k ↦
    if h : 0 ≤ k ∧ k < (N : ℤ) then p.1 ⟨k.toNat, by omega⟩
    else p.2 ⟨k, hnotS h⟩
  let F : ((Fin N → ℝ) × (Fin N → ℝ)) × W → (ℤ → ℝ) × (Fin N → ℝ) :=
    fun q ↦ (F₀ (q.1.1, q.2), q.1.2)
  let G : (ℤ → ℝ) × (Fin N → ℝ) → ((Fin N → ℝ) × (Fin N → ℝ)) × W :=
    fun r ↦ (((fun i : Fin N ↦ r.1 (i : ℤ)), r.2), fun k ↦ r.1 k.1)
  have hF₀_meas : Measurable F₀ := measurable_pi_iff.mpr fun k ↦ by
    by_cases h : 0 ≤ k ∧ k < (N : ℤ)
    · rw [show (fun p : (Fin N → ℝ) × W ↦ F₀ p k) = fun p ↦ p.1 ⟨k.toNat, by omega⟩ from
        funext fun p ↦ dite_eq_left h]
      exact (measurable_pi_apply (⟨k.toNat, by omega⟩ : Fin N)).comp measurable_fst
    · rw [show (fun p : (Fin N → ℝ) × W ↦ F₀ p k) = fun p ↦ p.2 ⟨k, hnotS h⟩ from
        funext fun p ↦ dite_eq_right h]
      exact (measurable_pi_apply (⟨k, hnotS h⟩ : ↥T)).comp measurable_snd
  have hF_meas : Measurable F :=
    (hF₀_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hG_meas : Measurable G :=
    ((measurable_pi_iff.mpr fun i : Fin N ↦
        (measurable_pi_apply (i : ℤ)).comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_pi_iff.mpr fun k : ↥T ↦ (measurable_pi_apply k.1).comp measurable_fst)
  have hinv : Function.LeftInverse G F := by
    rintro ⟨⟨yS, dS⟩, v⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) (funext fun k ↦ ?_)
    · have hi : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (N : ℤ) :=
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt⟩
      dsimp only [F, G, F₀]
      rw [dite_eq_left hi]
      exact congrArg yS (Fin.ext (by simp))
    · have hk : ¬ (0 ≤ k.1 ∧ k.1 < (N : ℤ)) := fun h ↦
        k.2 ⟨⟨k.1.toNat, by omega⟩, Int.toNat_of_nonneg h.1⟩
      dsimp only [F, G, F₀]
      rw [dite_eq_right hk]
  have htraj_eq :
      (μ.map fun ω ↦ (fun k : ℤ ↦ (ω k).1, D_S ω)) = ((μ.map U).prod (μ.map V)).map F := by
    rw [← hmap_UV, Measure.map_map hF_meas (hU_meas.prodMk hV_meas)]
    congr 1; funext ω
    refine Prod.ext (funext fun k ↦ ?_) rfl
    dsimp only [Function.comp_apply, F, F₀, U, Y_S, V]
    by_cases hk : 0 ≤ k ∧ k < (N : ℤ)
    · rw [dite_eq_left hk]
      exact congrArg (fun m ↦ (ω m).1) (Int.toNat_of_nonneg hk.1).symm
    · rw [dite_eq_right hk]
  have hY_traj :
      (μ.map fun ω (k : ℤ) ↦ (ω k).1) = ((μ.map Y_S).prod (μ.map V)).map F₀ := by
    rw [← hmap_Y_SV, Measure.map_map hF₀_meas (hY_S_meas.prodMk hV_meas)]
    congr 1; funext ω; ext k
    dsimp only [Function.comp_apply, F₀, Y_S, V]
    by_cases hk : 0 ≤ k ∧ k < (N : ℤ)
    · rw [dite_eq_left hk]
      exact congrArg (fun m ↦ (ω m).1) (Int.toNat_of_nonneg hk.1).symm
    · rw [dite_eq_right hk]
  have hU_fst : (μ.map U).fst = μ.map Y_S := by
    rw [Measure.fst, Measure.map_map measurable_fst hU_meas]; rfl
  have hU_snd : (μ.map U).snd = μ.map D_S := by
    rw [Measure.snd, Measure.map_map measurable_snd hU_meas]; rfl
  have hprod_eq :
      (μ.map fun ω (k : ℤ) ↦ (ω k).1).prod (μ.map D_S) =
        (((μ.map U).fst.prod (μ.map U).snd).prod (μ.map V)).map F := by
    rw [hY_traj, hU_fst, hU_snd]
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply hF_meas (hA.prod hB), Measure.prod_apply ((hA.prod hB).preimage hF_meas),
      Measure.map_apply hF₀_meas hA, Measure.prod_apply (hA.preimage hF₀_meas)]
    have hind_eq :
        ∀ q : (Fin N → ℝ) × (Fin N → ℝ), (μ.map V) (Prod.mk q ⁻¹' (F ⁻¹' (A ×ˢ B))) =
          B.indicator (fun _ ↦ (μ.map V) (Prod.mk q.1 ⁻¹' (F₀ ⁻¹' A))) q.2 := by
      rintro ⟨yS, dS⟩
      by_cases hd : dS ∈ B
      · have hpre : Prod.mk (yS, dS) ⁻¹' (F ⁻¹' (A ×ˢ B)) = Prod.mk yS ⁻¹' (F₀ ⁻¹' A) := by
          ext v; simp [F, hd]
        rw [hpre, Set.indicator_of_mem hd]
      · have hpre : Prod.mk (yS, dS) ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ := by
          ext v; simp [F, hd]
        rw [hpre, measure_empty, Set.indicator_of_notMem hd]
    rw [MeasureTheory.lintegral_prod _
      (measurable_measure_prodMk_left ((hA.prod hB).preimage hF_meas)).aemeasurable]
    simp_rw [hind_eq, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hA.preimage hF₀_meas))]
  rw [blockTrajectoryMutualInfo_apply, blockCancellationMutualInfo_apply,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def]
  let Y_traj : (ℤ → ℝ × ℝ) → ℤ → ℝ := fun ω k ↦ (ω k).1
  have hY_traj_meas : Measurable Y_traj :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hfst_traj :
      (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D_S ω)).fst = μ.map Y_traj := by
    rw [Measure.fst, Measure.map_map measurable_fst (hY_traj_meas.prodMk hD_S_meas)]; rfl
  have hsnd_traj :
      (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D_S ω)).snd = μ.map D_S := by
    rw [Measure.snd, Measure.map_map measurable_snd (hY_traj_meas.prodMk hD_S_meas)]; rfl
  change klDiv (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D_S ω))
      ((μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D_S ω)).fst.prod
        (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D_S ω)).snd) = _
  rw [hfst_traj, hsnd_traj, htraj_eq, hprod_eq,
    klDiv_map_of_leftInverse _ _ hF_meas hG_meas hinv,
    MeasureTheory.Measure.klDiv_prod_left, measure_univ, one_mul]

/-- **Asymptotic Block-Rate Shannon Trajectory Witness.**
With $v_1 = v_2 = (4\pi)^{-1}$, stationary ergodic i.i.d. Gaussian product measure
$\mu = \bigotimes_{k \in \mathbb{Z}} (\mathcal{N}(0, v_1) \otimes \mathcal{N}(0, v_2))$,
primary path $p(k) = \delta_{k, 0}$, Fejér half-band secondary path $s =
\mathrm{fejerHalfBandFilter}$,
$d(n, \omega) = (\omega_n)_1 + (\omega_n)_2$, and $y(n, \omega) = (\omega_n)_1$, the block
differential entropy rate converges to $H_{\mathrm{rate}} = 1/2$, the block trajectory mutual
information rate converges to $I_{\mathrm{rate}} = \frac{1}{2}\log 2$, all finite-block values
are eventually finite, $\sigma_{d, \mathrm{uncancelable}}^2 > 0$, and both
`shannon_exp_processPower_lower_bound_rate` (for $f = \mathrm{id}$) and
`unified_nmseDB_lower_bound_rate_trajectory_shannon` hold simultaneously. -/
theorem exists_bandLimited_rate_trajectory_shannon_witness :
    ∃ (v₁ v₂ : ℝ≥0) (H_rate I_rate : ℝ),
      let d : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1 + (ω n).2
      let y : ℤ → (ℤ → ℝ × ℝ) → ℝ := fun n ω ↦ (ω n).1
      let p : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
      let s : ℤ → ℝ := fejerHalfBandFilter
      let μ : Measure (ℤ → ℝ × ℝ) :=
        Measure.infinitePi fun _ : ℤ ↦ (gaussianReal 0 v₁).prod (gaussianReal 0 v₂)
      0 < v₁ ∧ 0 < v₂ ∧ 0 < H_rate ∧ 0 < I_rate ∧ I_rate < H_rate ∧
        Ergodic (ProbabilityTheory.intShift (ℝ × ℝ)) μ ∧
        IsJointlyZeroMeanWSS d y μ ∧
        0 < uncancelablePower p s d μ ∧
        Tendsto (blockDisturbanceEntropyAvg d μ) atTop (𝓝 H_rate) ∧
        Tendsto (blockTrajectoryMutualInfoAvg y d μ) atTop (𝓝 I_rate) ∧
        (∀ᶠ N in atTop, blockDisturbanceEntropy d μ N ≠ ⊥ ∧
          blockTrajectoryMutualInfo y d μ N ≠ ⊤) ∧
        (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * (H_rate - I_rate)) ≤
          processPower (residualError d y id) μ ∧
        max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
            Real.exp (2 * (H_rate - I_rate))))
          (10 * Real.logb 10
            ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
              (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
          nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  let v₀ : ℝ≥0 := ⟨(4 * Real.pi)⁻¹, by positivity⟩
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 v₀).prod (gaussianReal 0 v₀)
  let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
  let H_rate : ℝ := 1 / 2
  let I_rate : ℝ := 2⁻¹ * Real.log 2
  obtain ⟨hv₀_pos, hv, hH_eq, htraj_eq, _, hI_real, hI_pos, hI_lt⟩ :=
    quarterInvPi_blInfo_facts v₀ rfl
  have hdy := isJointlyZeroMeanWSS_blCoordSum_blCoordFst v₀ v₀
  have hd_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordSum v₀ v₀)
  have hy_sum := IsWhiteNoise.summable_abs_autoCorr (isWhiteNoise_blCoordFst v₀ v₀)
  have hdy_sum := summable_abs_crossCorr_blCoordSum_blCoordFst v₀ v₀
  have hunc := uncancelablePower_blUnitImpulseFilter_pos hv freqSupport_fejerHalfBandFilter
  have h_eval : IsIIDSample (fun (k : ℤ) (ω : ℤ → ℝ × ℝ) ↦ ω k) ν μ :=
    isIIDSample_eval_infinitePi ν
  have hνD : ν.map (fun q : ℝ × ℝ ↦ q.1 + q.2) = gaussianReal 0 (v₀ + v₀) := by
    simpa only [Measure.conv, zero_add] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₀) (v₂ := v₀))
  have hH_block : ∀ {N : ℕ}, 0 < N → blockDisturbanceEntropyAvg blCoordSum μ N = H_rate := by
    intro N hN
    have hfin := h_eval.comp_injective (Nat.cast_injective.comp (Fin.val_injective (n := N)))
    have hiidD : IsIIDSample (fun i : Fin N ↦ blCoordSum (i : ℤ))
        (gaussianReal 0 (v₀ + v₀)) μ :=
      hνD ▸ hfin.comp_measurable measurable_add
    rw [blockDisturbanceEntropyAvg_eq_of_iid hN hv hiidD, hH_eq]
  have hI_block : ∀ {N : ℕ}, 0 < N →
      blockTrajectoryMutualInfoAvg blCoordFst blCoordSum μ N = I_rate := by
    intro N hN
    have hfin := h_eval.comp_injective (Nat.cast_injective.comp (Fin.val_injective (n := N)))
    have hiidYD := hfin.comp_measurable (measurable_fst.prodMk measurable_add)
    rw [blockTrajectoryMutualInfoAvg_apply,
      blockTrajectoryMutualInfo_eq_blockCancellationMutualInfo_of_iid ν measurable_add N,
      ← blockCancellationMutualInfoAvg_apply, blockCancellationMutualInfoAvg_eq_of_iid hN hiidYD,
      cancellationMutualInfoReal_apply, ← htraj_eq, ← trajectoryMutualInfoReal_apply, hI_real]
  have hH_tend : Tendsto (blockDisturbanceEntropyAvg blCoordSum μ) atTop (𝓝 H_rate) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop 0] with N hN; exact (hH_block hN).symm)
  have hI_tend : Tendsto (blockTrajectoryMutualInfoAvg blCoordFst blCoordSum μ) atTop (𝓝 I_rate) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop 0] with N hN; exact (hI_block hN).symm)
  have hI_rate_pos : 0 < I_rate := by dsimp only [I_rate]; rw [← hI_real]; exact hI_pos
  have hI_lt_H : I_rate < H_rate := by
    dsimp only [I_rate, H_rate]; rw [← hI_real, ← hH_eq]; exact hI_lt
  have hfin : ∀ᶠ N in atTop, blockDisturbanceEntropy blCoordSum μ N ≠ ⊥ ∧
      blockTrajectoryMutualInfo blCoordFst blCoordSum μ N ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · have h := hH_block hN
      rw [blockDisturbanceEntropyAvg_apply, hbot, EReal.toReal_bot, mul_zero] at h
      norm_num [H_rate] at h
    · have h := hI_block hN
      rw [blockTrajectoryMutualInfoAvg_apply, htop, ENNReal.toReal_top, mul_zero] at h
      linarith
  have he_wss : IsZeroMeanWSS (residualError blCoordSum blCoordFst id) μ := by
    have hres : residualError blCoordSum blCoordFst id = blCoordSnd := by ext n ω; simp
    rw [hres]; exact IsWhiteNoise.isZeroMeanWSS (isWhiteNoise_blCoordSnd v₀ v₀)
  exact ⟨v₀, v₀, H_rate, I_rate, hv₀_pos, hv₀_pos, by norm_num, hI_rate_pos,
    hI_lt_H, ProbabilityTheory.ergodic_intShift_infinitePi_const _, hdy, hunc,
    hH_tend, hI_tend, hfin,
    shannon_exp_processPower_lower_bound_rate (fun n ↦ measurable_blCoordSum (n : ℤ))
      measurable_blCoordFst measurable_id (fun n ↦ hdy.1.memLp (n : ℤ)) he_wss
      hH_tend hI_tend hfin,
    unified_nmseDB_lower_bound_rate_trajectory_shannon hdy hd_sum hy_sum hdy_sum
      blUnitImpulseFilter summable_abs_fejerHalfBandFilter (fun n ↦ measurable_blCoordSum (n : ℤ))
      measurable_blCoordFst hH_tend hI_tend hfin hunc⟩

end BandLimitedGaussianWitness

end Papers.arxiv_2505_17877
