module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Synthetic Models, Curve Segmentation, and Monte Carlo Algorithms

Time-varying functional autoregressive processes (`tvFAR(1)` and `tvFAR(2)`), the nonlinear
synthetic conditional mean model on `L²([0, 1])`, curve segmentation for the SST and Nikkei225
applications, and the Monte Carlo discrepancy algorithms (Algorithms 1 and 2) under standard Lean
axioms.

## Main declarations

* `tvFAR1Step`, `tvFAR1Trajectory`, `tvFAR1Trajectory_succ`, `tvFAR2Step`, `tvFAR2Trajectory`,
  `tvFAR2Trajectory_add_two`.
* `syntheticMeanLp`, `abs_syntheticMeanLp_le`, `abs_syntheticMeanLp_sub_le`.
* `segmentCurve`, `segmentCovariate`, `segmentResponse`, `segmentResponse_apply`,
  `empirical_segmentation_counts`.
* `mcAvgNwMeasure`, `mcEmpiricalMeasure`, `cdf_mcAvgNwMeasure`, `cdf_mcEmpiricalMeasure`,
  `mcAlg1Discrepancy`, `mcAlg2SmoothedDiscrepancy`, `mcAlg1Discrepancy_eq_integral_cdf_sub`.

## Source correspondence

* `wasslsfts.tex` (`arXiv:2504.06453v1`): Section 4.1
  (`\label{sec:numerical_experiments}`, `\label{eqn: tvFAR1 process}`,
  `\label{eqn: tvFAR2 process}`), Section 4.2 (curve segmentation), and Appendix A
  (`\label{alg: simulated data}`, `\label{alg: real data}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2504_06453

/-- One-step update `B(X_{t-1}) + η_t` of a `tvFAR(1)` process. -/
def tvFAR1Step {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E) (Xprev η : E) : E :=
  B Xprev + η

/-- Full `tvFAR(1)` trajectory generated from `X₀`, operators `B`, and innovations `η`. -/
@[expose] def tvFAR1Trajectory {E : Type*} [AddCommGroup E] (B : ℕ → E →+ E) (X₀ : E)
    (η : ℕ → E) : ℕ → E
  | 0 => X₀ | t + 1 => B t (tvFAR1Trajectory B X₀ η t) + η t

/-- Recursion step identity for `tvFAR1Trajectory`. -/
@[simp, grind =] theorem tvFAR1Trajectory_succ {E : Type*} [AddCommGroup E] (B : ℕ → E →+ E)
    (X₀ : E) (η : ℕ → E) (t : ℕ) :
    tvFAR1Trajectory B X₀ η (t + 1) = B t (tvFAR1Trajectory B X₀ η t) + η t := rfl

/-- One-step update `B₁(X_{t-1}) + B₂(X_{t-2}) + η_t` of a `tvFAR(2)` process. -/
def tvFAR2Step {E : Type*} [AddCommGroup E] [Module ℝ E] (B₁ B₂ : E →ₗ[ℝ] E)
    (Xprev₁ Xprev₂ η : E) : E := B₁ Xprev₁ + B₂ Xprev₂ + η

/-- Full `tvFAR(2)` trajectory generated from `X₀, X₁`, operators `B₁, B₂`, and innovations `η`. -/
@[expose] def tvFAR2Trajectory {E : Type*} [AddCommGroup E] (B₁ B₂ : ℕ → E →+ E) (X₀ X₁ : E)
    (η : ℕ → E) : ℕ → E
  | 0 => X₀ | 1 => X₁
  | t + 2 => B₁ t (tvFAR2Trajectory B₁ B₂ X₀ X₁ η (t + 1)) +
      B₂ t (tvFAR2Trajectory B₁ B₂ X₀ X₁ η t) + η t

/-- Recursion step identity for `tvFAR2Trajectory`. -/
@[simp, grind =] theorem tvFAR2Trajectory_add_two {E : Type*} [AddCommGroup E]
    (B₁ B₂ : ℕ → E →+ E) (X₀ X₁ : E) (η : ℕ → E) (t : ℕ) :
    tvFAR2Trajectory B₁ B₂ X₀ X₁ η (t + 2) = B₁ t (tvFAR2Trajectory B₁ B₂ X₀ X₁ η (t + 1)) +
      B₂ t (tvFAR2Trajectory B₁ B₂ X₀ X₁ η t) + η t := rfl

/-- Synthetic nonlinear mean `(5 / 2) * sin(2π u) * ∫_[0,1] cos(π x(τ)) dτ` on `L²([0, 1])`. -/
def syntheticMeanLp (u : ℝ) (x : Lp ℝ 2 unitIntervalMeasure) : ℝ :=
  (5 / 2 : ℝ) * Real.sin (2 * Real.pi * u) * ∫ τ, Real.cos (Real.pi * x τ) ∂unitIntervalMeasure

private theorem integrable_cos_pi_mul_lp (z : Lp ℝ 2 unitIntervalMeasure) :
    Integrable (fun τ ↦ Real.cos (Real.pi * z τ)) unitIntervalMeasure :=
  (integrable_const (1 : ℝ)).mono' ((Real.continuous_cos.comp
    (continuous_const.mul continuous_id')).comp_aestronglyMeasurable (Lp.aestronglyMeasurable z))
    (Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)

private theorem abs_integral_cos_pi_mul_lp_le_one (z : Lp ℝ 2 unitIntervalMeasure) :
    |∫ τ, Real.cos (Real.pi * z τ) ∂unitIntervalMeasure| ≤ 1 :=
  abs_integral_le_integral_abs.trans ((integral_mono (integrable_cos_pi_mul_lp z).abs
    (integrable_const 1) fun _ ↦ Real.abs_cos_le_one _).trans_eq (by simp))

/-- Uniform boundedness of `syntheticMeanLp`: `|syntheticMeanLp u x| ≤ 5 / 2`. -/
theorem abs_syntheticMeanLp_le (u : ℝ) (x : Lp ℝ 2 unitIntervalMeasure) :
    |syntheticMeanLp u x| ≤ 5 / 2 := by
  rw [syntheticMeanLp, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / 2)]
  have hsin : (5 / 2 : ℝ) * |Real.sin (2 * Real.pi * u)| ≤ 5 / 2 := by
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * u)]
  have hint := abs_integral_cos_pi_mul_lp_le_one x
  nlinarith [abs_nonneg (∫ τ, Real.cos (Real.pi * x τ) ∂unitIntervalMeasure)]

/-- Joint Lipschitz continuity of `syntheticMeanLp` on `ℝ × L²([0, 1])`. -/
theorem abs_syntheticMeanLp_sub_le (u u' : ℝ) (x x' : Lp ℝ 2 unitIntervalMeasure) :
    |syntheticMeanLp u x - syntheticMeanLp u' x'| ≤
      5 * Real.pi * |u - u'| + (5 / 2 : ℝ) * Real.pi * dist x x' := by
  set Ix : ℝ := ∫ τ, Real.cos (Real.pi * x τ) ∂unitIntervalMeasure
  set Ix' : ℝ := ∫ τ, Real.cos (Real.pi * x' τ) ∂unitIntervalMeasure
  have hIx_le : |Ix| ≤ 1 := abs_integral_cos_pi_mul_lp_le_one x
  have hL1_le_L2 : ∀ z : Lp ℝ 2 unitIntervalMeasure, ∫ τ, |z τ| ∂unitIntervalMeasure ≤ ‖z‖ :=
    fun z ↦ by
    have hz_sq_int : Integrable (fun τ ↦ (z τ) ^ 2) unitIntervalMeasure := by
      simpa [sq] using L2.integrable_inner (𝕜 := ℝ) z z
    have hnorm_sq : ∫ τ, (z τ) ^ 2 ∂unitIntervalMeasure = ‖z‖ ^ 2 := by
      have hin := L2.inner_def (𝕜 := ℝ) z z; simp only [RCLike.inner_apply, conj_trivial] at hin
      simpa [sq] using hin.symm.trans (real_inner_self_eq_norm_sq z)
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hz_sq_int).mp (by rw [hnorm_sq, ← hz0, sq]; ring)
      rw [integral_congr_ae (hae0.mono fun _ hτ ↦ abs_eq_zero.mpr (sq_eq_zero_iff.mp hτ)),
        integral_zero, ← hz0]
    · have hint := integral_mono (((Lp.memLp z).integrable one_le_two).norm.const_mul (2 * ‖z‖))
        (hz_sq_int.add (integrable_const (‖z‖ ^ 2))) fun τ ↦ by
          change 2 * ‖z‖ * |z τ| ≤ (z τ) ^ 2 + ‖z‖ ^ 2
          nlinarith [sq_nonneg (|z τ| - ‖z‖), sq_abs (z τ)]
      change (∫ τ, 2 * ‖z‖ * |z τ| ∂unitIntervalMeasure) ≤
        ∫ τ, (z τ) ^ 2 + ‖z‖ ^ 2 ∂unitIntervalMeasure at hint
      rw [integral_const_mul, integral_add hz_sq_int (integrable_const _), hnorm_sq,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
      nlinarith
  have hI_diff : |Ix - Ix'| ≤ Real.pi * dist x x' := by
    rw [← integral_sub (integrable_cos_pi_mul_lp x) (integrable_cos_pi_mul_lp x')]
    have hsub_ae : ∀ᵐ τ ∂unitIntervalMeasure,
        |Real.cos (Real.pi * x τ) - Real.cos (Real.pi * x' τ)| ≤ Real.pi * |(x - x') τ| := by
      filter_upwards [Lp.coeFn_sub x x'] with τ hτ
      have hlip := Real.abs_cos_sub_cos_le (Real.pi * x τ) (Real.pi * x' τ)
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at hlip
      have hsub : (x - x') τ = x τ - x' τ := by simpa [Pi.sub_apply] using hτ
      rwa [← hsub] at hlip
    calc |∫ τ, (Real.cos (Real.pi * x τ) - Real.cos (Real.pi * x' τ)) ∂unitIntervalMeasure|
        ≤ ∫ τ, Real.pi * |(x - x') τ| ∂unitIntervalMeasure :=
            abs_integral_le_integral_abs.trans (integral_mono_ae
              ((integrable_cos_pi_mul_lp x).sub (integrable_cos_pi_mul_lp x')).abs
              ((((Lp.memLp (x - x')).integrable one_le_two).norm).const_mul Real.pi) hsub_ae)
      _ = Real.pi * ∫ τ, |(x - x') τ| ∂unitIntervalMeasure := integral_const_mul _ _
      _ ≤ Real.pi * dist x x' := (mul_le_mul_of_nonneg_left (hL1_le_L2 (x - x'))
            Real.pi_pos.le).trans_eq (by rw [dist_eq_norm])
  have hsin_diff : |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * u')| ≤
      2 * Real.pi * |u - u'| := by
    simpa [← mul_sub, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)] using
      Real.abs_sin_sub_sin_le (2 * Real.pi * u) (2 * Real.pi * u')
  rw [show syntheticMeanLp u x - syntheticMeanLp u' x' =
      (5 / 2 : ℝ) * (Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * u')) * Ix +
        (5 / 2 : ℝ) * Real.sin (2 * Real.pi * u') * (Ix - Ix') by
    simp only [syntheticMeanLp, Ix, Ix']; ring]
  calc |(5 / 2 : ℝ) * (Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * u')) * Ix +
          (5 / 2 : ℝ) * Real.sin (2 * Real.pi * u') * (Ix - Ix')|
      ≤ (5 / 2 : ℝ) * |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * u')| * |Ix| +
          (5 / 2 : ℝ) * |Real.sin (2 * Real.pi * u')| * |Ix - Ix'| := by
          refine (abs_add_le _ _).trans_eq ?_
          simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / 2)]
    _ ≤ (5 / 2 : ℝ) * (2 * Real.pi * |u - u'|) * 1 +
          (5 / 2 : ℝ) * 1 * (Real.pi * dist x x') := by gcongr; exact Real.abs_sin_le_one _
    _ = 5 * Real.pi * |u - u'| + (5 / 2 : ℝ) * Real.pi * dist x x' := by ring

/-- Windowed curve segmentation `z_{t, T+1}(j) = Z(t * m + j)`. -/
@[expose] def segmentCurve {m T : ℕ} (Z : Fin ((T + 1) * m) → ℝ) (t : Fin (T + 1))
    (j : Fin m) : ℝ :=
  Z ⟨t.1 * m + j.1, by nlinarith [j.isLt, t.isLt]⟩

/-- `t`-th discretized functional covariate `X_{t,T} ∈ ℝ^m` (`t : Fin T`) from `segmentCurve`. -/
def segmentCovariate {m T : ℕ} (Z : Fin ((T + 1) * m) → ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ segmentCurve Z t.castSucc j

/-- One-step-ahead response `Y_{t,T}(j) = z_{t+1, T+1}(j) = Z((t + 1) * m + j)` (`t : Fin T`). -/
@[expose] def segmentResponse {m T : ℕ} (Z : Fin ((T + 1) * m) → ℝ) (j : Fin m)
    (t : Fin T) : ℝ :=
  segmentCurve Z t.succ j

/-- Evaluation of `segmentResponse` at `t : Fin T` and intra-window coordinate `j : Fin m`. -/
@[simp, grind =] theorem segmentResponse_apply {m T : ℕ} (Z : Fin ((T + 1) * m) → ℝ) (j : Fin m)
    (t : Fin T) : segmentResponse Z j t = Z ⟨(t.1 + 1) * m + j.1, by nlinarith [j.isLt, t.isLt]⟩ :=
  rfl

/-- SST (`900` monthly observations) and Nikkei225 (`14340`) segmentation counts. -/
theorem empirical_segmentation_counts :
    ((24 + 1) * 36 = 900 ∧ (74 + 1) * 12 = 900 ∧ (149 + 1) * 6 = 900) ∧
    ((238 + 1) * 60 = 14340 ∧ (477 + 1) * 30 = 14340 ∧ (955 + 1) * 15 = 14340) := by decide

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem uniform_fin_sum_apply_eq_one {L : ℕ} [NeZero L] (ν : Fin L → Measure ℝ)
    {A : Set ℝ} (hA : ∀ l : Fin L, ν l A = 1) :
    (∑ l : Fin L, ENNReal.ofReal (1 / (L : ℝ)) • ν l) A = 1 := by
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, hA, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg L),
    mul_one_div_cancel hL.ne', ENNReal.ofReal_one]

/-- Monte Carlo replication-averaged Nadaraya–Watson conditional measure. -/
def mcAvgNwMeasure {ℋ : Type*} [PseudoMetricSpace ℋ] (K₁ K₂ : ℝ → ℝ) (h : ℝ)
    {L T : ℕ} (Xrep : Fin L → Fin T → ℋ) (Yrep : Fin L → Fin T → ℝ)
    (t : Fin T) (x : ℋ) : Measure ℝ := ∑ l : Fin L,
  ENNReal.ofReal (1 / (L : ℝ)) • nwCondMeasure K₁ K₂ h (Xrep l) (Yrep l) (rescaledTime T t) x

/-- `mcAvgNwMeasure` is a probability measure whenever `[NeZero L]`. -/
instance instIsProbabilityMeasureMcAvgNwMeasure {ℋ : Type*} [PseudoMetricSpace ℋ]
    (K₁ K₂ : ℝ → ℝ) (h : ℝ) {L T : ℕ} [NeZero L]
    (Xrep : Fin L → Fin T → ℋ) (Yrep : Fin L → Fin T → ℝ) (t : Fin T) (x : ℋ) :
    IsProbabilityMeasure (mcAvgNwMeasure K₁ K₂ h Xrep Yrep t x) :=
  ⟨uniform_fin_sum_apply_eq_one _ fun _ ↦ measure_univ⟩

/-- Monte Carlo empirical conditional measure `(1 / L) ∑_{l < L} δ_{Yrep l t}`. -/
def mcEmpiricalMeasure {L T : ℕ} (Yrep : Fin L → Fin T → ℝ) (t : Fin T) : Measure ℝ :=
  ∑ l : Fin L, ENNReal.ofReal (1 / (L : ℝ)) • Measure.dirac (Yrep l t)

/-- `mcEmpiricalMeasure` is a probability measure whenever `[NeZero L]`. -/
instance instIsProbabilityMeasureMcEmpiricalMeasure {L T : ℕ} [NeZero L]
    (Yrep : Fin L → Fin T → ℝ) (t : Fin T) : IsProbabilityMeasure (mcEmpiricalMeasure Yrep t) :=
  ⟨uniform_fin_sum_apply_eq_one _ fun _ ↦ measure_univ⟩

/-- CDF of `mcAvgNwMeasure`: equals `(1 / L) ∑_{l < L} cdf (nwCondMeasure …) y`. -/
theorem cdf_mcAvgNwMeasure {ℋ : Type*} [PseudoMetricSpace ℋ] (K₁ K₂ : ℝ → ℝ) (h : ℝ)
    {L T : ℕ} [NeZero L] (Xrep : Fin L → Fin T → ℋ) (Yrep : Fin L → Fin T → ℝ)
    (t : Fin T) (x : ℋ) (y : ℝ) : cdf (mcAvgNwMeasure K₁ K₂ h Xrep Yrep t x) y =
      (1 / (L : ℝ)) *
        ∑ l : Fin L, cdf (nwCondMeasure K₁ K₂ h (Xrep l) (Yrep l) (rescaledTime T t) x) y := by
  rw [cdf_eq_real, Measure.real, mcAvgNwMeasure, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), cdf_eq_real, Measure.real]

/-- CDF of `mcEmpiricalMeasure`: equals `(1 / L) ∑_{l < L} 1_{Yrep l t ≤ y}`. -/
theorem cdf_mcEmpiricalMeasure {L T : ℕ} [NeZero L] (Yrep : Fin L → Fin T → ℝ)
    (t : Fin T) (y : ℝ) : cdf (mcEmpiricalMeasure Yrep t) y =
      (1 / (L : ℝ)) * ∑ l : Fin L, (if Yrep l t ≤ y then (1 : ℝ) else 0) := by
  classical
  rw [cdf_eq_real, Measure.real, mcEmpiricalMeasure, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
  rw [ENNReal.toReal_sum (fun l _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hlt : Yrep l t ≤ y <;> simp [hlt])), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  by_cases hly : Yrep l t ≤ y <;> simp [hly]

/-- Monte Carlo `W₁` discrepancy between `mcAvgNwMeasure` and `mcEmpiricalMeasure`. -/
def mcAlg1Discrepancy {ℋ : Type*} [PseudoMetricSpace ℋ] (K₁ K₂ : ℝ → ℝ) (h : ℝ)
    {L T : ℕ} (Xrep : Fin L → Fin T → ℋ) (Yrep : Fin L → Fin T → ℝ)
    (t : Fin T) (x : ℋ) : ℝ :=
  wassersteinDistOne (mcAvgNwMeasure K₁ K₂ h Xrep Yrep t x) (mcEmpiricalMeasure Yrep t)

/-- Real-data Gaussian-smoothed Monte Carlo `W₁` discrepancy (`Y^{(l)}_a = Y_a + Z^{(l)}_a`). -/
def mcAlg2SmoothedDiscrepancy {ℋ : Type*} [PseudoMetricSpace ℋ] (K₁ K₂ : ℝ → ℝ) (h : ℝ)
    {L T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (Z : Fin L → Fin T → ℝ)
    (t : Fin T) (x : ℋ) : ℝ :=
  mcAlg1Discrepancy K₁ K₂ h (fun _ ↦ X) (fun l a ↦ Y a + Z l a) t x

/-- Exact CDF `L¹` formula for `mcAlg1Discrepancy`. -/
theorem mcAlg1Discrepancy_eq_integral_cdf_sub {ℋ : Type*} [PseudoMetricSpace ℋ]
    (K₁ K₂ : ℝ → ℝ) (h : ℝ) {L T : ℕ} [NeZero L]
    (Xrep : Fin L → Fin T → ℋ) (Yrep : Fin L → Fin T → ℝ) (t : Fin T) (x : ℋ) :
    mcAlg1Discrepancy K₁ K₂ h Xrep Yrep t x =
      ∫ y : ℝ, |cdf (mcAvgNwMeasure K₁ K₂ h Xrep Yrep t x) y -
        cdf (mcEmpiricalMeasure Yrep t) y| := by
  let M : ℝ := ∑ l : Fin L, ∑ a : Fin T, |Yrep l a|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hY_le : ∀ (l : Fin L) (a : Fin T), |Yrep l a| ≤ M := fun l a ↦
    (Finset.single_le_sum (f := fun b : Fin T ↦ |Yrep l b|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun l' : Fin L ↦ ∑ b : Fin T, |Yrep l' b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l))
  exact wassersteinDistOne_eq_integral_cdf_sub (integrable_abs_cdf_sub_of_support_Icc
    (uniform_fin_sum_apply_eq_one _ fun l ↦
      nwCondMeasure_Icc_eq_one K₁ K₂ h (Xrep l) hM0 (hY_le l) (rescaledTime T t) x)
    (uniform_fin_sum_apply_eq_one _ fun l ↦ by
      simp [Measure.dirac_apply' _ measurableSet_Icc, abs_le.mp (hY_le l t)]))

end Papers.arxiv_2504_06453
end
