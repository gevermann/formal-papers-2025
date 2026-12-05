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

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2505_17877.UnifiedBound
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Band-Limited Secondary Path Filters and Product Trajectory Mutual Information

This module provides concrete discrete-time LTI secondary-path filters, exact Fourier-series
frequency support characterization of a Fejér half-band low-pass filter on $[-\pi, \pi]$, and
process-level trajectory mutual information reduction for i.i.d. product processes under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.twoTapAvgFilter`: concrete 2-tap averaging FIR secondary path
  $s(k) = \frac{1}{2} \delta_{k, 0} + \frac{1}{2} \delta_{k, 1}$.
- `Papers.arxiv_2505_17877.fejerHalfBandFilter`,
  `Papers.arxiv_2505_17877.summable_abs_fejerHalfBandFilter`,
  `Papers.arxiv_2505_17877.freqResponse_fejerHalfBandFilter_eq`,
  `Papers.arxiv_2505_17877.freqSupport_fejerHalfBandFilter`: $\ell^1$-summable Fejér half-band
  low-pass filter whose frequency response on $[-\pi, \pi]$ is $\max(0, 1 - 2|\omega|/\pi)$ and
  whose exact frequency support is $(-\pi/2, \pi/2)$.
- `Papers.arxiv_2505_17877.trajectoryMutualInfo_eq_cancellationMutualInfo_of_indep_offZero`,
  `trajectoryMutualInfoReal_eq_cancellationMutualInfoReal_of_indep_offZero`:
  exact reduction $I(y(\cdot); d(0)) = I(y(0); d(0))$ for i.i.d. product processes.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Two-Tap Averaging FIR Secondary Filter -/

section TwoTapFilter

/-- Concrete 2-tap averaging FIR filter
$s(k) = \frac{1}{2} \delta_{k, 0} + \frac{1}{2} \delta_{k, 1}$. -/
@[expose] noncomputable def twoTapAvgFilter (k : ℤ) : ℝ :=
  if k = 0 then 1 / 2 else if k = 1 then 1 / 2 else 0

/-- Definitional equality for `twoTapAvgFilter`. -/
lemma twoTapAvgFilter_def :
    twoTapAvgFilter = fun k : ℤ ↦ if k = 0 then (1 / 2 : ℝ) else if k = 1 then 1 / 2 else 0 :=
  rfl

/-- Pointwise evaluation of `twoTapAvgFilter`. -/
@[simp, grind =]
lemma twoTapAvgFilter_apply (k : ℤ) :
    twoTapAvgFilter k = if k = 0 then (1 / 2 : ℝ) else if k = 1 then 1 / 2 else 0 :=
  rfl

/-- `twoTapAvgFilter` is $\ell^1$-summable over $\mathbb{Z}$. -/
theorem summable_abs_twoTapAvgFilter : Summable (fun k : ℤ ↦ |twoTapAvgFilter k|) := by
  refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ ?_
  have h0 : k ≠ 0 := fun h ↦ hk (by simp [h])
  have h1 : k ≠ 1 := fun h ↦ hk (by simp [h])
  simp [twoTapAvgFilter, h0, h1]

/-- Closed-form frequency response of `twoTapAvgFilter`:
$S(e^{j\omega}) = \frac{1}{2} + \frac{1}{2} e^{-j\omega}$. -/
theorem freqResponse_twoTapAvgFilter (ω : ℝ) :
    freqResponse twoTapAvgFilter ω =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ω : ℂ)) := by
  rw [freqResponse_apply, dtft_apply, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair zero_ne_one]; simp [twoTapAvgFilter]
  · intro k hk
    have h0 : k ≠ 0 := fun h ↦ hk (by simp [h])
    have h1 : k ≠ 1 := fun h ↦ hk (by simp [h])
    simp [twoTapAvgFilter, h0, h1]

/-- At DC ($\omega = 0$), the frequency response of `twoTapAvgFilter` is $1 \ne 0$. -/
theorem freqResponse_twoTapAvgFilter_zero : freqResponse twoTapAvgFilter 0 = 1 := by
  rw [freqResponse_twoTapAvgFilter]; norm_num

/-- At Nyquist ($\omega = \pi$), the frequency response of `twoTapAvgFilter` vanishes. -/
theorem freqResponse_twoTapAvgFilter_pi : freqResponse twoTapAvgFilter Real.pi = 0 := by
  rw [freqResponse_twoTapAvgFilter]
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp]; ring

/-- DC ($\omega = 0$) belongs to the frequency support of `twoTapAvgFilter`. -/
theorem zero_mem_freqSupport_twoTapAvgFilter : (0 : ℝ) ∈ freqSupport twoTapAvgFilter := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  rw [freqResponse_twoTapAvgFilter_zero]; exact one_ne_zero

/-- Filtering $y$ through `twoTapAvgFilter` yields $(s * y)(n) = \frac{1}{2} y(n) +
\frac{1}{2} y(n - 1)$. -/
theorem antiNoiseLTI_twoTapAvgFilter {Ω : Type*} (y : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    antiNoiseLTI twoTapAvgFilter y n ω = (1 / 2) * y n ω + (1 / 2) * y (n - 1) ω := by
  rw [antiNoiseLTI_apply, ltiFilter_apply, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · rw [Finset.sum_pair zero_ne_one]; simp [twoTapAvgFilter]
  · intro k hk
    have h0 : k ≠ 0 := fun h ↦ hk (by simp [h])
    have h1 : k ≠ 1 := fun h ↦ hk (by simp [h])
    simp [twoTapAvgFilter, h0, h1]

/-- Measurability of `antiNoiseLTI twoTapAvgFilter y n`. -/
@[fun_prop]
theorem measurable_antiNoiseLTI_twoTapAvgFilter {Ω : Type*} [MeasurableSpace Ω]
    {y : ℤ → Ω → ℝ} {n : ℤ} (hy0 : Measurable (y n)) (hy1 : Measurable (y (n - 1))) :
    Measurable (antiNoiseLTI twoTapAvgFilter y n) := by
  have heq : antiNoiseLTI twoTapAvgFilter y n =
      fun ω ↦ (1 / 2) * y n ω + (1 / 2) * y (n - 1) ω :=
    funext (antiNoiseLTI_twoTapAvgFilter y n)
  rw [heq]; exact (hy0.const_mul (1 / 2)).add (hy1.const_mul (1 / 2))

end TwoTapFilter

/-! ### 2. Fejér Half-Band Low-Pass Filter and Exact Frequency Support -/

section FejerHalfBandFilter

/-- Fejér half-band low-pass impulse response
$s(0) = 1/4$ and $s(k) = \frac{4 \sin^2(\pi k / 4)}{\pi^2 k^2}$ for $k \ne 0$, whose DTFT on
$[-\pi, \pi]$ is $\max(0, 1 - 2|\omega|/\pi)$. -/
@[expose] noncomputable def fejerHalfBandFilter (k : ℤ) : ℝ :=
  if k = 0 then 1 / 4 else 4 * (Real.sin ((k : ℝ) * Real.pi / 4)) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2)

/-- Definitional equality for `fejerHalfBandFilter`. -/
lemma fejerHalfBandFilter_def :
    fejerHalfBandFilter = fun k : ℤ ↦
      if k = 0 then (1 / 4 : ℝ)
      else 4 * (Real.sin ((k : ℝ) * Real.pi / 4)) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2) :=
  rfl

/-- Pointwise evaluation of `fejerHalfBandFilter`. -/
@[simp, grind =]
lemma fejerHalfBandFilter_apply (k : ℤ) :
    fejerHalfBandFilter k =
      if k = 0 then (1 / 4 : ℝ)
      else 4 * (Real.sin ((k : ℝ) * Real.pi / 4)) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2) :=
  rfl

/-- Every tap weight of `fejerHalfBandFilter` is nonnegative. -/
theorem fejerHalfBandFilter_nonneg (k : ℤ) : 0 ≤ fejerHalfBandFilter k := by
  rw [fejerHalfBandFilter_apply]; split_ifs <;> positivity

/-- `fejerHalfBandFilter` is even: $s(-k) = s(k)$ for all $k \in \mathbb{Z}$. -/
theorem fejerHalfBandFilter_neg (k : ℤ) :
    fejerHalfBandFilter (-k) = fejerHalfBandFilter k := by
  rw [fejerHalfBandFilter_apply, fejerHalfBandFilter_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [hk, hnk, ↓reduceIte, Int.cast_neg]
    have hsin : Real.sin (-(k : ℝ) * Real.pi / 4) = -Real.sin ((k : ℝ) * Real.pi / 4) := by
      rw [show -(k : ℝ) * Real.pi / 4 = -((k : ℝ) * Real.pi / 4) by ring, Real.sin_neg]
    rw [hsin, neg_sq, neg_sq]

/-- `fejerHalfBandFilter` is $\ell^1$-summable over $\mathbb{Z}$. -/
theorem summable_abs_fejerHalfBandFilter : Summable (fun k : ℤ ↦ |fejerHalfBandFilter k|) := by
  have h0 : Summable (fun k : ℤ ↦ if k = 0 then (1 / 4 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [show k ≠ 0 from fun h ↦ hk (Finset.mem_singleton.mpr h)]
  have hp : Summable (fun k : ℤ ↦ (4 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left (4 / Real.pi ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (h0.add hp)
  rw [abs_of_nonneg (fejerHalfBandFilter_nonneg k), fejerHalfBandFilter_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, zero_add]
    have hden : 0 < Real.pi ^ 2 * (k : ℝ) ^ 2 :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk))
    calc
      4 * (Real.sin ((k : ℝ) * Real.pi / 4)) ^ 2 / (Real.pi ^ 2 * (k : ℝ) ^ 2)
          ≤ 4 * 1 / (Real.pi ^ 2 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by norm_num)) hden.le
      _ = (4 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2) := by ring

/-- Triangular Fejér frequency-response profile $\max(0, 1 - 2|\omega|/\pi)$ on $[-\pi, \pi]$. -/
@[expose] noncomputable def fejerTriangle (ω : ℝ) : ℝ :=
  max (0 : ℝ) (1 - 2 * |ω| / Real.pi)

/-- Definitional equality for `fejerTriangle`. -/
lemma fejerTriangle_def :
    fejerTriangle = fun ω : ℝ ↦ max (0 : ℝ) (1 - 2 * |ω| / Real.pi) := rfl

/-- Pointwise evaluation of `fejerTriangle`. -/
@[simp, grind =]
lemma fejerTriangle_apply (ω : ℝ) :
    fejerTriangle ω = max (0 : ℝ) (1 - 2 * |ω| / Real.pi) := rfl

/-- Symmetry of the triangular Fejér frequency profile: `fejerTriangle (-ω) = fejerTriangle ω`. -/
lemma fejerTriangle_neg (ω : ℝ) : fejerTriangle (-ω) = fejerTriangle ω := by
  simp [fejerTriangle_apply, abs_neg]

/-- At Nyquist ($\omega = \pi$), the triangular Fejér frequency profile vanishes. -/
lemma fejerTriangle_pi : fejerTriangle Real.pi = 0 := by
  simp [fejerTriangle_apply, abs_of_pos Real.pi_pos]

/-- Continuity of the triangular Fejér frequency profile `fejerTriangle` on $\mathbb{R}$. -/
lemma continuous_fejerTriangle : Continuous fejerTriangle :=
  continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_abs).div_const _))

private lemma integral_fejerTriangle_mul_cos (n : ℤ) :
    (1 / Real.pi) * ∫ ω in 0..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ)) =
      fejerHalfBandFilter n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (fun ω : ℝ ↦ fejerTriangle ω * Real.cos (ω * (n : ℝ))) :=
    continuous_fejerTriangle.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hsplit :
      (∫ ω in 0..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ))) =
        (∫ ω in 0..(Real.pi / 2), fejerTriangle ω * Real.cos (ω * (n : ℝ))) +
          ∫ ω in (Real.pi / 2)..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hright :
      (∫ ω in (Real.pi / 2)..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ))) = 0 := by
    have hcongr :
        (∫ ω in (Real.pi / 2)..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ))) =
          ∫ ω in (Real.pi / 2)..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hω
      have htri0 : fejerTriangle ω = 0 := by
        rw [fejerTriangle, max_eq_left]
        rw [sub_nonpos, le_div_iff₀ hpi]
        linarith [hω.1.trans (le_abs_self ω)]
      rw [htri0, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hleft :
      (∫ ω in 0..(Real.pi / 2), fejerTriangle ω * Real.cos (ω * (n : ℝ))) =
        ∫ ω in 0..(Real.pi / 2), (1 - 2 * ω / Real.pi) * Real.cos (ω * (n : ℝ)) := by
    refine intervalIntegral.integral_congr fun ω hω ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hω
    have htri : fejerTriangle ω = 1 - 2 * ω / Real.pi := by
      rw [fejerTriangle, abs_of_nonneg hω.1, max_eq_right]
      rw [sub_nonneg, div_le_one hpi]; linarith [hω.2]
    rw [htri]
  rw [hsplit, hright, add_zero, hleft]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, Real.cos_zero, mul_one, fejerHalfBandFilter_apply,
      ↓reduceIte]
    have hderiv : ∀ ω ∈ Set.uIcc 0 (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / Real.pi) (1 - 2 * ω / Real.pi) ω := fun ω _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 ω := hasDerivAt_id ω
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / Real.pi) (2 * ω / Real.pi) ω := by
        simpa using (hasDerivAt_pow 2 ω).div_const Real.pi
      exact h1.sub h2
    have hint : IntervalIntegrable (fun ω : ℝ ↦ 1 - 2 * ω / Real.pi) volume 0 (Real.pi / 2) :=
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const _)).intervalIntegrable
        0 (Real.pi / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp; ring
  · have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    let c : ℝ := (n : ℝ)
    have hc : c ≠ 0 := hn'
    let H : ℝ → ℝ := fun ω ↦
      (1 - 2 * ω / Real.pi) * Real.sin (c * ω) / c - (2 / (Real.pi * c ^ 2)) * Real.cos (c * ω)
    have hderiv : ∀ ω ∈ Set.uIcc 0 (Real.pi / 2),
        HasDerivAt H ((1 - 2 * ω / Real.pi) * Real.cos (ω * c)) ω := fun ω _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x / Real.pi) (0 - 2 * 1 / Real.pi) ω :=
        (hasDerivAt_const ω (1 : ℝ)).sub (((hasDerivAt_id ω).const_mul 2).div_const Real.pi)
      have harg : HasDerivAt (fun x : ℝ ↦ c * x) c ω := by
        simpa using (hasDerivAt_id ω).const_mul c
      convert ((hlin.mul harg.sin).div_const c).sub
        (harg.cos.const_mul (2 / (Real.pi * c ^ 2))) using 1
      rw [mul_comm ω c]; field_simp [hc]; ring
    have hint : IntervalIntegrable
        (fun ω : ℝ ↦ (1 - 2 * ω / Real.pi) * Real.cos (ω * (n : ℝ))) volume 0 (Real.pi / 2) :=
      ((continuous_const.sub ((continuous_const.mul continuous_id).div_const _)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable
        0 (Real.pi / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hzero : 1 - 2 * (Real.pi / 2) / Real.pi = 0 := by field_simp; ring
    have hsub : H (Real.pi / 2) - H 0 =
        (2 / (Real.pi * c ^ 2)) * (1 - Real.cos (c * Real.pi / 2)) := by
      dsimp only [H]
      simp only [hzero, zero_mul, zero_div, mul_zero, Real.sin_zero, Real.cos_zero]
      rw [← mul_div_assoc]
      ring
    have htrig : 1 - Real.cos (c * Real.pi / 2) = 2 * (Real.sin (c * Real.pi / 4)) ^ 2 := by
      have h1 := Real.cos_two_mul (c * Real.pi / 4)
      have h2 := Real.cos_sq_add_sin_sq (c * Real.pi / 4)
      rw [show 2 * (c * Real.pi / 4) = c * Real.pi / 2 by ring] at h1
      linarith
    rw [hsub, htrig, fejerHalfBandFilter_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    dsimp only [c]; field_simp; ring

private lemma fourierCoeffOn_fejerTriangle (n : ℤ) :
    fourierCoeffOn (by linarith [Real.pi_pos] : -Real.pi < -Real.pi + 2 * Real.pi)
        (fun ω : ℝ ↦ (fejerTriangle ω : ℂ)) n =
      (fejerHalfBandFilter n : ℂ) := by
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hba : (-Real.pi + 2 * Real.pi) - -Real.pi = 2 * Real.pi := by ring
  have hT : Fact (0 < (-Real.pi + 2 * Real.pi) - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  rw [fourierCoeffOn_eq_integral]
  let φ : ℝ → ℂ := fun ω ↦
    (fejerTriangle ω : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ))
  have hφ_eq :
      (fun ω : ℝ ↦
          fourier (-n) (ω : AddCircle ((-Real.pi + 2 * Real.pi) - -Real.pi)) •
            (fejerTriangle ω : ℂ)) = φ := by
    ext ω
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2
    rw [hba]
    push_cast
    field_simp
  rw [hφ_eq, hb, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fejerTriangle).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hsplit :
      (∫ ω in -Real.pi..Real.pi, φ ω) =
        (∫ ω in -Real.pi..0, φ ω) + ∫ ω in 0..Real.pi, φ ω :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (-Real.pi) 0)
      (hφ_cont.intervalIntegrable 0 Real.pi)).symm
  have hneg_int : (∫ ω in -Real.pi..0, φ ω) = ∫ ω in 0..Real.pi, φ (-ω) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg φ (a := 0) (b := Real.pi)).symm
  have hpair :
      (fun ω : ℝ ↦ φ (-ω) + φ ω) =
        fun ω : ℝ ↦ ((2 * (fejerTriangle ω * Real.cos (ω * (n : ℝ))) : ℝ) : ℂ) := by
    ext ω; dsimp only [φ]; rw [fejerTriangle_neg]
    have h1 : Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (n : ℂ)) =
        (Real.cos (ω * (n : ℝ)) : ℂ) + (Real.sin (ω * (n : ℝ)) : ℂ) * Complex.I := by
      rw [show -Complex.I * ((-ω : ℝ) : ℂ) * (n : ℂ) = ((ω * (n : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
    have h2 : Complex.exp (-Complex.I * (ω : ℂ) * (n : ℂ)) =
        (Real.cos (ω * (n : ℝ)) : ℂ) - (Real.sin (ω * (n : ℝ)) : ℂ) * Complex.I := by
      rw [show -Complex.I * (ω : ℂ) * (n : ℂ) = ((-(ω * (n : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [h1, h2]; push_cast; ring
  have hreal_int :
      IntervalIntegrable (fun ω : ℝ ↦ 2 * (fejerTriangle ω * Real.cos (ω * (n : ℝ))))
        volume 0 Real.pi :=
    (continuous_const.mul (continuous_fejerTriangle.mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable
      0 Real.pi
  have hofreal :
      (∫ ω in 0..Real.pi, ((2 * (fejerTriangle ω * Real.cos (ω * (n : ℝ))) : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ ω in 0..Real.pi, 2 * (fejerTriangle ω * Real.cos (ω * (n : ℝ)))) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm hreal_int
  rw [hsplit, hneg_int, (intervalIntegral.integral_add (f := fun ω ↦ φ (-ω)) (g := φ)
    ((hφ_cont.comp continuous_neg).intervalIntegrable 0 Real.pi)
    (hφ_cont.intervalIntegrable 0 Real.pi)).symm, hpair, hofreal]
  simp only [Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_const_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show (1 / (2 * (Real.pi : ℂ))) *
        (2 * ((∫ ω in 0..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ)) : ℝ) : ℂ)) =
      (((1 / Real.pi) *
        ∫ ω in 0..Real.pi, fejerTriangle ω * Real.cos (ω * (n : ℝ)) : ℝ) : ℂ) by
      push_cast; ring,
    integral_fejerTriangle_mul_cos n]

/-- **Exact DTFT / Frequency Response of `fejerHalfBandFilter` on $[-\pi, \pi]$.**
For every $\omega \in [-\pi, \pi]$,
$$S(e^{j\omega}) = \max\left(0, 1 - \frac{2|\omega|}{\pi}\right).$$ -/
theorem freqResponse_fejerHalfBandFilter_eq {ω : ℝ} (hω : ω ∈ Set.Icc (-Real.pi) Real.pi) :
    freqResponse fejerHalfBandFilter ω =
      ((max (0 : ℝ) (1 - 2 * |ω| / Real.pi) : ℝ) : ℂ) := by
  let T : ℝ := 2 * Real.pi
  have hT : Fact (0 < T) := ⟨by positivity⟩
  let fC : ℝ → ℂ := fun x ↦ (fejerTriangle x : ℂ)
  have hper : fC (-Real.pi) = fC (-Real.pi + T) := by
    dsimp only [fC, T]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, fejerTriangle_neg, fejerTriangle_pi]
  let F : C(AddCircle T, ℂ) :=
    ⟨AddCircle.liftIoc T (-Real.pi) fC,
      AddCircle.liftIoc_continuous hper
        (Complex.continuous_ofReal.comp continuous_fejerTriangle).continuousOn⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff F n = (fejerHalfBandFilter n : ℂ) := fun n ↦ by
    change fourierCoeff (AddCircle.liftIoc T (-Real.pi) fC) n = (fejerHalfBandFilter n : ℂ)
    rw [fourierCoeff_liftIoc_eq]; exact fourierCoeffOn_fejerTriangle n
  have hsum_coeff : Summable (fourierCoeff F) := by
    have hnorm : Summable (fun n : ℤ ↦ ‖(fejerHalfBandFilter n : ℂ)‖) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using summable_abs_fejerHalfBandFilter
    rw [show fourierCoeff F = fun n : ℤ ↦ (fejerHalfBandFilter n : ℂ) from funext hcoeff]
    exact hnorm.of_norm
  have hdtft :
      freqResponse fejerHalfBandFilter ω =
        ∑' n : ℤ, fourierCoeff F n • fourier n (ω : AddCircle T) := by
    rw [freqResponse_apply, dtft_apply, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change (fejerHalfBandFilter (-n) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((-n : ℤ) : ℂ)) =
      fourierCoeff F n * fourier n (ω : AddCircle T)
    rw [fejerHalfBandFilter_neg n, hcoeff n, fourier_coe_apply]
    congr 2; dsimp only [T]; push_cast; field_simp
  rw [hdtft, (has_pointwise_sum_fourier_series_of_summable hsum_coeff (ω : AddCircle T)).tsum_eq]
  change AddCircle.liftIoc T (-Real.pi) fC (ω : AddCircle T) = (fejerTriangle ω : ℂ)
  rcases eq_or_lt_of_le hω.1 with rfl | hlt
  · have hcoe : ((-Real.pi : ℝ) : AddCircle T) = (Real.pi : AddCircle T) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      refine ⟨-1, ?_⟩
      dsimp only [T]; simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one]; ring
    rw [hcoe, AddCircle.liftIoc_coe_apply
      ⟨by linarith [Real.pi_pos], by dsimp only [T]; linarith [Real.pi_pos]⟩]
    dsimp only [fC]; rw [fejerTriangle_neg, fejerTriangle_pi]
  · exact AddCircle.liftIoc_coe_apply ⟨hlt, by dsimp only [T]; linarith [hω.2]⟩

/-- **Exact Frequency Support of `fejerHalfBandFilter`.**
$\mathrm{supp}(\mathrm{fejerHalfBandFilter}) = (-\pi / 2, \pi / 2)$. -/
theorem freqSupport_fejerHalfBandFilter :
    freqSupport fejerHalfBandFilter = Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  ext ω
  rw [mem_freqSupport_iff, Set.mem_Ioo]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rintro ⟨hIcc, hne⟩
    rw [freqResponse_fejerHalfBandFilter_eq hIcc, ne_eq, Complex.ofReal_eq_zero] at hne
    have hlt : -(Real.pi / 2) < ω ∧ ω < Real.pi / 2 := abs_lt.mp <| by
      by_contra hle
      rw [not_lt] at hle
      exact hne (max_eq_left (by rw [sub_nonpos, le_div_iff₀ hpi]; linarith))
    exact ⟨by linarith, hlt.2⟩
  · rintro ⟨hlo, hhi⟩
    have hIcc : ω ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    refine ⟨hIcc, ?_⟩
    rw [freqResponse_fejerHalfBandFilter_eq hIcc, ne_eq, Complex.ofReal_eq_zero]
    have habs : |ω| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, hhi⟩
    have hpos : 0 < 1 - 2 * |ω| / Real.pi := by rw [sub_pos, div_lt_one hpi]; linarith
    exact (hpos.trans_le (le_max_right _ _)).ne'

end FejerHalfBandFilter

/-! ### 3. Process-Level Trajectory Mutual Information Reduction for Product Measures -/

section TrajectoryMutualInfoProduct

private lemma klDiv_map_of_leftInverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β} (hf : Measurable f) {g : β → α} (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν hf) ?_
  have hback := InformationTheory.klDiv_map_le (μ.map f) (ν.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hinv.comp_eq_id, Measure.map_id,
    Measure.map_id] at hback

/-- **Trajectory Mutual Information Reduction for I.I.D. Product Processes.**
For any probability measure $\nu$ on $\mathbb{R} \times \mathbb{R}$, product measure
$\mu = \bigotimes_{k \in \mathbb{Z}} \nu$, coordinate projection $y(n, \omega) = (\omega(n))_1$,
and measurable $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with $d(n, \omega) = g(\omega(n))$,
$$I(y(\cdot); d(0)) = I(y(0); d(0)).$$ -/
theorem trajectoryMutualInfo_eq_cancellationMutualInfo_of_indep_offZero
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    trajectoryMutualInfo (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) 0 =
      cancellationMutualInfo (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) 0 := by
  let μ : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi fun _ : ℤ ↦ ν
  let W := {k : ℤ // k ≠ 0} → ℝ
  let Z : ℤ → (ℤ → ℝ × ℝ) → ℝ × ℝ := fun k ω ↦ ω k
  have hZ : iIndepFun Z μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ : ℤ ↦ id) fun _ ↦ measurable_id
  let S : Set ℤ := {0}
  let T : Set ℤ := {k : ℤ | k ≠ 0}
  have hST : Disjoint S T := Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hZ_pre : iIndepFun (fun i : ↥(S ∪ T) ↦ Z i) μ := hZ.precomp Subtype.coe_injective
  have hZ_meas : ∀ i ∈ S ∪ T, Measurable (Z i) := fun i _ ↦ measurable_pi_apply i
  let U : (ℤ → ℝ × ℝ) → ℝ × ℝ := fun ω ↦ ((ω 0).1, g (ω 0))
  let Y₀ : (ℤ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).1
  let D₀ : (ℤ → ℝ × ℝ) → ℝ := fun ω ↦ g (ω 0)
  let V : (ℤ → ℝ × ℝ) → W := fun ω k ↦ (ω k.1).1
  have hU_meas : Measurable U := (measurable_fst.prodMk hg).comp (measurable_pi_apply (0 : ℤ))
  have hY₀_meas : Measurable Y₀ := measurable_fst.comp (measurable_pi_apply (0 : ℤ))
  have hD₀_meas : Measurable D₀ := hg.comp (measurable_pi_apply (0 : ℤ))
  have hV_meas : Measurable V :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k.1)
  have hV_block : Measurable[TauCeti.Probability.blockSigma Z T] V :=
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z T) _ V fun k ↦
      measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) k.2)
  have hUV : U ⟂ᵢ[μ] V := TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_pre hZ_meas hST
    ((measurable_fst.prodMk hg).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0)))
    hV_block
  have hY₀V : Y₀ ⟂ᵢ[μ] V := TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_pre hZ_meas hST
    (measurable_fst.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0)))
    hV_block
  have hmap_UV : μ.map (fun ω ↦ (U ω, V ω)) = (μ.map U).prod (μ.map V) :=
    hUV.map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable
  have hmap_Y₀V : μ.map (fun ω ↦ (Y₀ ω, V ω)) = (μ.map Y₀).prod (μ.map V) :=
    hY₀V.map_prod_eq_prod_map_map hY₀_meas.aemeasurable hV_meas.aemeasurable
  let F₀ : ℝ × W → (ℤ → ℝ) := fun p k ↦ if hk : k = 0 then p.1 else p.2 ⟨k, hk⟩
  let F : (ℝ × ℝ) × W → (ℤ → ℝ) × ℝ := fun q ↦ (F₀ (q.1.1, q.2), q.1.2)
  let G : (ℤ → ℝ) × ℝ → (ℝ × ℝ) × W := fun r ↦ ((r.1 0, r.2), fun k ↦ r.1 k.1)
  have hF₀_meas : Measurable F₀ := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k = 0
    · simp only [F₀, hk, ↓reduceDIte]; exact measurable_fst
    · simp only [F₀, hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : {k : ℤ // k ≠ 0})).comp measurable_snd
  have hF_meas : Measurable F :=
    (hF₀_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hG_meas : Measurable G :=
    (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.1).comp measurable_fst)
  have hinv : Function.LeftInverse G F := by
    rintro ⟨⟨y₀, d₀⟩, v⟩
    ext
    · simp [F, G, F₀]
    · simp [F, G]
    · next k => simp [F, G, F₀, k.2]
  have htraj_eq :
      (μ.map fun ω ↦ (fun k : ℤ ↦ (ω k).1, D₀ ω)) = ((μ.map U).prod (μ.map V)).map F := by
    rw [← hmap_UV, Measure.map_map hF_meas (hU_meas.prodMk hV_meas)]
    congr 1; funext ω; ext k
    · by_cases hk : k = 0
      · subst hk; simp [F, F₀, U]
      · simp [F, F₀, V, hk]
    · rfl
  have hY_traj : (μ.map fun ω (k : ℤ) ↦ (ω k).1) = ((μ.map Y₀).prod (μ.map V)).map F₀ := by
    rw [← hmap_Y₀V, Measure.map_map hF₀_meas (hY₀_meas.prodMk hV_meas)]
    congr 1; funext ω; ext k
    by_cases hk : k = 0
    · subst hk; simp [F₀, Y₀]
    · simp [F₀, V, hk]
  have hU_fst : (μ.map U).fst = μ.map Y₀ := by
    rw [Measure.fst, Measure.map_map measurable_fst hU_meas]; rfl
  have hU_snd : (μ.map U).snd = μ.map D₀ := by
    rw [Measure.snd, Measure.map_map measurable_snd hU_meas]; rfl
  have hprod_eq :
      (μ.map fun ω (k : ℤ) ↦ (ω k).1).prod (μ.map D₀) =
        (((μ.map U).fst.prod (μ.map U).snd).prod (μ.map V)).map F := by
    rw [hY_traj, hU_fst, hU_snd]
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply hF_meas (hA.prod hB), Measure.prod_apply ((hA.prod hB).preimage hF_meas),
      Measure.map_apply hF₀_meas hA, Measure.prod_apply (hA.preimage hF₀_meas)]
    have hind_eq :
        ∀ q : ℝ × ℝ, (μ.map V) (Prod.mk q ⁻¹' (F ⁻¹' (A ×ˢ B))) =
          B.indicator (fun _ ↦ (μ.map V) (Prod.mk q.1 ⁻¹' (F₀ ⁻¹' A))) q.2 := by
      rintro ⟨y₀, d₀⟩
      by_cases hd : d₀ ∈ B
      · have hpre : Prod.mk (y₀, d₀) ⁻¹' (F ⁻¹' (A ×ˢ B)) = Prod.mk y₀ ⁻¹' (F₀ ⁻¹' A) := by
          ext v; simp [F, hd]
        rw [hpre, Set.indicator_of_mem hd]
      · have hpre : Prod.mk (y₀, d₀) ⁻¹' (F ⁻¹' (A ×ˢ B)) = ∅ := by
          ext v; simp [F, hd]
        rw [hpre, measure_empty, Set.indicator_of_notMem hd]
    rw [MeasureTheory.lintegral_prod _
      (measurable_measure_prodMk_left ((hA.prod hB).preimage hF_meas)).aemeasurable]
    simp_rw [hind_eq, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hA.preimage hF₀_meas))]
  rw [trajectoryMutualInfo_apply, cancellationMutualInfo_apply,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def]
  let Y_traj : (ℤ → ℝ × ℝ) → ℤ → ℝ := fun ω k ↦ (ω k).1
  have hY_traj_meas : Measurable Y_traj :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hfst_traj :
      (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D₀ ω)).fst = μ.map Y_traj := by
    rw [Measure.fst, Measure.map_map measurable_fst (hY_traj_meas.prodMk hD₀_meas)]; rfl
  have hsnd_traj :
      (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D₀ ω)).snd = μ.map D₀ := by
    rw [Measure.snd, Measure.map_map measurable_snd (hY_traj_meas.prodMk hD₀_meas)]; rfl
  change klDiv (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D₀ ω))
      ((μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D₀ ω)).fst.prod
        (μ.map fun ω : ℤ → ℝ × ℝ ↦ (Y_traj ω, D₀ ω)).snd) = _
  rw [hfst_traj, hsnd_traj, htraj_eq, hprod_eq,
    klDiv_map_of_leftInverse _ _ hF_meas hG_meas hinv,
    MeasureTheory.Measure.klDiv_prod_left, measure_univ, one_mul]

/-- Real-valued trajectory mutual information reduction for i.i.d. product processes:
$I(y(\cdot); d(0))_{\mathbb{R}} = I(y(0); d(0))_{\mathbb{R}}$. -/
theorem trajectoryMutualInfoReal_eq_cancellationMutualInfoReal_of_indep_offZero
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    trajectoryMutualInfoReal (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) 0 =
      cancellationMutualInfoReal (fun n (ω : ℤ → ℝ × ℝ) ↦ (ω n).1)
        (fun n (ω : ℤ → ℝ × ℝ) ↦ g (ω n)) (Measure.infinitePi fun _ : ℤ ↦ ν) 0 := by
  rw [trajectoryMutualInfoReal_apply, cancellationMutualInfoReal_apply,
    trajectoryMutualInfo_eq_cancellationMutualInfo_of_indep_offZero ν hg]

end TrajectoryMutualInfoProduct

end Papers.arxiv_2505_17877
