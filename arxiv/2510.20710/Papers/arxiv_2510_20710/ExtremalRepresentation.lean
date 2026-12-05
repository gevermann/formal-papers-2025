module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.ExtremalFunctions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Extremal Representation for $\mathcal{E}S_{\overline{\mathcal{H}}}$

This module formalizes the convergent convex-combination representation for the class
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ from Section 2 of Altınkaya and
Yalçın, *On the inclusion properties for harmonic error functions* (`arXiv:2510.20710`), in terms
of the alternating-sign extremal functions `extremalH` and `extremalG`.

## Main declarations

* `Papers.arxiv_2510_20710.isInClassH_of_powerSeries_coeffs`: membership in $\mathcal{H}$ and
  identification of harmonic Taylor coefficients from convergent power series on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.isInClassESHBar_iff_hasSum_extremal`: Theorem 4(a), characterizing
  $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ as convergent countable convex
  combinations of $\{h_n\}_{n \ge 1}$ and $\{g_n\}_{n \ge 1}$ on $\mathbb{U}$.

## Source correspondence

Corresponds to the extremal-representation part of Theorem 4 (lines 386–405 and 410–464) of
`SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`), using the repaired alternating-sign extremal
functions `extremalH` and `extremalG` and explicit pointwise `HasSum` convergence on $\mathbb{U}$.

## Formalization Notes

In the source preprint, the formulas for $h_n$ and $g_n$ in Theorem 4 use constant signs `−` and
`+` instead of the alternating signs $(-1)^n$ and $(-1)^{n-1}$ required by `(\ref{x})`, and
arbitrary countable convex combinations can diverge on $\mathbb{U} \setminus \{0\}$ because the
coefficient weights decay factorially. See `README.md#formalization-notes` and
`Papers/arxiv_2510_20710/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

section ExtremalRepresentation

private lemma integral_sin_nat_mul_sq (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
    (f := fun u : ℝ ↦ Real.sin u ^ 2) hm
  rw [hcomp, mul_zero, integral_sin_sq, Real.sin_zero, Real.sin_nat_mul_pi]
  simp only [zero_mul, sub_zero, smul_eq_mul]
  field_simp [hm]
  ring

private lemma tendsto_zero_of_mul_abs_sin_tendsto_zero {c : ℕ → ℝ} (hc_nn : ∀ m, 0 ≤ c m)
    (hlim : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Tendsto (fun m : ℕ ↦ c m * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)|) atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  let psi : ℕ → ℝ → ℝ := fun m θ ↦ min ε (c m * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)|)
  have hpsi_cont : ∀ m : ℕ, Continuous (psi m) := fun m ↦
    continuous_const.min
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs))
  have hpsi_tend : Tendsto (fun m : ℕ ↦ ∫ θ in (0 : ℝ)..Real.pi, psi m θ) atTop (𝓝 0) := by
    have h0 : (∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ)) = 0 := by simp
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := psi) (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := fun _ : ℝ ↦ ε)
      (a := (0 : ℝ)) (b := Real.pi) (l := atTop) (μ := volume)
      (Filter.Eventually.of_forall fun m ↦ (hpsi_cont m).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun m ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    · simpa [h0] using hdom
    · have hnn : 0 ≤ psi m θ :=
        le_min hε_pos.le (mul_nonneg (hc_nn m) (abs_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      exact min_le_left _ _
    · have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      have hm := (tendsto_const_nhds (x := ε)).min (hlim θ hθ_mem)
      simpa [psi, min_eq_right hε_pos.le] using hm
  have hpi2 : 0 < ε * (Real.pi / 2) := mul_pos hε_pos (half_pos Real.pi_pos)
  rw [Metric.tendsto_atTop] at hpsi_tend
  obtain ⟨N, hN⟩ := hpsi_tend (ε * (Real.pi / 2)) hpi2
  obtain ⟨m, hmN, hcm⟩ := hfreq N
  have hcm_ge : ε ≤ c m := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc_nn m)] at hcm
    exact hcm
  have hlow : ε * (Real.pi / 2) ≤ ∫ θ in (0 : ℝ)..Real.pi, psi m θ := by
    have hint_sin :
        ∫ θ in (0 : ℝ)..Real.pi, ε * Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 =
          ε * (Real.pi / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_sin_nat_mul_sq m]
    rw [← hint_sin]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_const.mul
          ((Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable
        _ _)
      ((hpsi_cont m).intervalIntegrable _ _) fun θ _ ↦ ?_
    have habs_le : |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| ≤ 1 := Real.abs_sin_le_one _
    have hsq_le_abs : Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 ≤
        |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| := by
      have h1 : Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 =
          |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| * |Real.sin (((m + 1 : ℕ) : ℝ) * θ)| := by
        rw [sq, ← abs_mul_self, abs_mul]
      rw [h1]
      exact mul_le_of_le_one_left (abs_nonneg _) habs_le
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_right hε_pos.le (hsq_le_abs.trans habs_le)
    · exact mul_le_mul hcm_ge hsq_le_abs (sq_nonneg _) (hc_nn m)
  have hlt := hN m hmN
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, psi m θ :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ ↦
      le_min hε_pos.le (mul_nonneg (hc_nn m) (abs_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn] at hlt
  linarith

private lemma hasFPowerSeriesOnBall_of_tendsto_zero {a : ℕ → ℂ}
    (hlim : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ ↦ ‖a n‖ * r ^ n) atTop (𝓝 0)) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    by_cases hρ0 : (ρ : ℝ) = 0
    · refine FormalMultilinearSeries.le_radius_of_bound _ ‖a 0‖ fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, hρ0]
      rcases n with _ | m
      · simp
      · simp [zero_pow (Nat.succ_ne_zero m), norm_nonneg]
    · have hρ_pos : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.coe_nonneg (Ne.symm hρ0)
      obtain ⟨C, hC⟩ :=
        (Metric.isBounded_range_of_tendsto _ (hlim (ρ : ℝ) hρ_pos hρ1)).subset_closedBall 0
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hmemC := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
      simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))]
        using hmemC
  refine (((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) a z = ∑' n : ℕ, a n * z ^ n
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  exact tsum_congr fun n ↦ smul_eq_mul _ _

private lemma hasSum_of_tendsto_zero {a : ℕ → ℂ}
    (hlim : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ ↦ ‖a n‖ * r ^ n) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ a n * z ^ n) (∑' n : ℕ, a n * z ^ n) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hz_lt_r : ‖z‖ < r := by dsimp only [r]; linarith
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hlim r hr_pos hr_lt)).subset_closedBall 0
  have hC_nn : 0 ≤ C := by
    have h0 := mem_closedBall_zero_iff.mp (hC ⟨0, rfl⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le 0))] at h0
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le 0)).trans h0
  have hq_nn : 0 ≤ ‖z‖ / r := div_nonneg (norm_nonneg _) hr_pos.le
  have hq_lt : ‖z‖ / r < 1 := (div_lt_one hr_pos).mpr hz_lt_r
  have hgeom : Summable (fun n : ℕ ↦ C * (‖z‖ / r) ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left C
  have hnorm : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le n))] at hn
    rw [norm_mul, norm_pow]
    have hdiv : ‖z‖ ^ n = r ^ n * (‖z‖ / r) ^ n := by
      rw [← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
    rw [hdiv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (pow_nonneg hq_nn n)
  exact hnorm.of_norm.hasSum

/-- If `f : ℂ → ℂ` agrees on $\mathbb{U}$ with the sum of an analytic power series
$\sum_{n=0}^{\infty} a_n z^n$ (`a 0 = 0`, `a 1 = 1`) and the conjugate of a power series
$\sum_{n=0}^{\infty} b_n z^n$ (`b 0 = 0`), both satisfying $\lVert a_n \rVert r^n \to 0$ and
$\lVert b_n \rVert r^n \to 0$ for all $0 < r < 1$, then `f` belongs to $\mathcal{H}$ with harmonic
Taylor coefficients `a` and `b`. -/
theorem isInClassH_of_powerSeries_coeffs {a b : ℕ → ℂ} (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (hb0 : b 0 = 0)
    (ha_lim : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ ↦ ‖a n‖ * r ^ n) atTop (𝓝 0))
    (hb_lim : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ ↦ ‖b n‖ * r ^ n) atTop (𝓝 0))
    {f : ℂ → ℂ}
    (heq : Set.EqOn f
      (fun z ↦ (∑' n : ℕ, a n * z ^ n) + starRingEnd ℂ (∑' n : ℕ, b n * z ^ n))
      (Metric.ball 0 1)) :
    IsInClassH f ∧ (∀ n : ℕ, harmonicCoeffA f n = a n) ∧ (∀ n : ℕ, harmonicCoeffB f n = b n) := by
  let h : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a n * z ^ n
  let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, b n * z ^ n
  have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    rw [← hball]
    exact (hasFPowerSeriesOnBall_of_tendsto_zero ha_lim).analyticOnNhd.differentiableOn
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    rw [← hball]
    exact (hasFPowerSeriesOnBall_of_tendsto_zero hb_lim).analyticOnNhd.differentiableOn
  have hh_tc : ∀ n : ℕ, Complex.taylorCoeffZero h n = a n := fun n ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦ hasSum_of_tendsto_zero ha_lim hz) n
  have hg_tc : ∀ n : ℕ, Complex.taylorCoeffZero g n = b n := fun n ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦ hasSum_of_tendsto_zero hb_lim hz) n
  have hh_norm : Complex.IsNormalizedAnalytic h := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨hh_diff, ?_, ?_⟩
    · have h0 := hh_tc 0; rw [Complex.taylorCoeffZero_zero] at h0; exact h0.trans ha0
    · have h1 := hh_tc 1; rw [Complex.taylorCoeffZero_one] at h1; exact h1.trans ha1
  have hg0 : g 0 = 0 := by
    have h0 := hg_tc 0; rw [Complex.taylorCoeffZero_zero] at h0; exact h0.trans hb0
  refine ⟨⟨h, g, hh_norm, hg_diff, hg0, heq⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [harmonicCoeffA_eq_of_eqOn hh_norm hg_diff hg0 heq n, hh_tc n]
  · rw [harmonicCoeffB_eq_of_eqOn hh_norm hg_diff hg0 heq n, hg_tc n]

/-- For `0 ≤ γ < 1`, a function `f : ℂ → ℂ` belongs to
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ if and only if on $\mathbb{U}$ it is
represented by a convergent countable convex combination
$f(z) = \sum_{n=1}^{\infty} (X_n h_n(z) + Y_n g_n(z))$ of the alternating-sign extremal functions
`extremalH` and `extremalG`. -/
theorem isInClassESHBar_iff_hasSum_extremal {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → ℂ} :
    IsInClassESHBar k lam γ f ↔
      ∃ X Y : ℕ → ℝ,
        (∀ n, 0 ≤ X n) ∧ (∀ n, 0 ≤ Y n) ∧
        HasSum (fun m : ℕ ↦ X (m + 1) + Y (m + 1)) 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun m : ℕ ↦
            (X (m + 1) : ℂ) * extremalH k lam γ (m + 1) z +
              (Y (m + 1) : ℂ) * extremalG k lam γ (m + 1) z) (f z) := by
  constructor
  · intro hfbar
    have halt : HasAlternatingForm f := hfbar.1
    have hf : IsInClassH f := halt.1
    have hc : CoeffSumLeTwo k lam γ f :=
      (isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mp hfbar
    obtain ⟨hsa, hsb, hle⟩ := (coeffSumLeTwo_iff_tail hγ0 hγ1 hf).mp hc
    let SA : ℝ := ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖
    let SB : ℝ := ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖
    let X : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | 1 => 1 - SA - SB
      | m + 2 => coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖
    let Y : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | m + 1 => coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖
    have hX_nn : ∀ n, 0 ≤ X n := fun n ↦ by
      match n with
      | 0 => simp [X]
      | 1 => dsimp only [X, SA, SB]; linarith
      | m + 2 => exact mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
    have hY_nn : ∀ n, 0 ≤ Y n := fun n ↦ by
      match n with
      | 0 => simp [Y]
      | m + 1 => exact mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
    have hX_sum : HasSum (fun m : ℕ ↦ X (m + 1)) (1 - SB) := by
      refine (hasSum_nat_add_iff' (f := fun m : ℕ ↦ X (m + 1)) 1).mp ?_
      rw [Finset.sum_range_one]
      have h1 : (1 - SB) - X 1 = SA := by dsimp only [X]; ring
      rw [h1]
      exact hsa.hasSum
    have hY_sum : HasSum (fun m : ℕ ↦ Y (m + 1)) SB := hsb.hasSum
    have hXY_sum : HasSum (fun m : ℕ ↦ X (m + 1) + Y (m + 1)) 1 := by
      simpa using hX_sum.add hY_sum
    refine ⟨X, Y, hX_nn, hY_nn, hXY_sum, fun z hz ↦ ?_⟩
    have hsum_z : HasSum (fun m : ℕ ↦ ((X (m + 1) + Y (m + 1) : ℝ) : ℂ) * z) z := by
      have hC := hXY_sum.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
      simpa using hC.mul_right z
    have hA_series : HasSum (fun m : ℕ ↦
        if m = 0 then (0 : ℂ) else harmonicCoeffA f (m + 1) * z ^ (m + 1))
        (analyticPart f z - z) := by
      have h0 := hf.hasSum_harmonicCoeffA hz
      have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ harmonicCoeffA f n * z ^ n) 2).mpr h0
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf.harmonicCoeffA_zero,
        hf.harmonicCoeffA_one] at h1
      simp only [zero_mul, one_mul, pow_one, zero_add] at h1
      refine (hasSum_nat_add_iff' (f := fun m : ℕ ↦
        if m = 0 then (0 : ℂ) else harmonicCoeffA f (m + 1) * z ^ (m + 1)) 1).mp ?_
      rw [Finset.sum_range_one]
      simpa using h1
    have hB_series : HasSum (fun m : ℕ ↦
        harmonicCoeffB f (m + 1) * starRingEnd ℂ (z ^ (m + 1)))
        (starRingEnd ℂ (coanalyticPart f z)) := by
      have h0 := (hf.hasSum_harmonicCoeffB hz).map
        (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
      have h1 := (hasSum_nat_add_iff'
        (f := fun n : ℕ ↦ starRingEnd ℂ (harmonicCoeffB f n * z ^ n)) 1).mpr h0
      rw [Finset.sum_range_one, hf.harmonicCoeffB_zero] at h1
      simp only [zero_mul, map_zero, sub_zero] at h1
      refine h1.congr_fun fun m ↦ ?_
      rw [map_mul, halt.2.2 m, Complex.conj_ofReal]
    have htotal := (hsum_z.add hA_series).add hB_series
    have hval : z + (analyticPart f z - z) + starRingEnd ℂ (coanalyticPart f z) = f z := by
      rw [hf.eqOn_analyticPart_add_conj hz]
      ring
    rw [hval] at htotal
    refine htotal.congr_fun fun m ↦ ?_
    rcases m with _ | m
    · have hwB : 0 < coeffWeightB k lam γ 1 := coeffWeightB_pos k lam hγ0 hγ1 (le_refl 1)
      have hB1 : ((Y 1 : ℂ) * ((((-1 : ℝ) ^ 0 / coeffWeightB k lam γ 1 : ℝ) : ℂ))) =
          harmonicCoeffB f 1 := by
        rw [halt.2.2 0]
        dsimp only [Y]
        push_cast
        field_simp [hwB.ne']
      simp only [Nat.zero_add, extremalH_one, extremalG_succ, ↓reduceIte, add_zero, pow_one]
      rw [mul_add, ← mul_assoc, hB1]
      push_cast
      ring
    · have hwA : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
      have hwB : 0 < coeffWeightB k lam γ (m + 2) := coeffWeightB_pos k lam hγ0 hγ1 (by omega)
      have hA_eq : (X (m + 2) : ℂ) *
            ((((-1 : ℝ) ^ (m + 2) / coeffWeightA k lam γ (m + 2) : ℝ) : ℂ)) =
          harmonicCoeffA f (m + 2) := by
        rw [halt.2.1 m]
        dsimp only [X]
        push_cast
        field_simp [hwA.ne']
      have hB_eq : (Y (m + 2) : ℂ) *
            ((((-1 : ℝ) ^ (m + 1) / coeffWeightB k lam γ (m + 2) : ℝ) : ℂ)) =
          harmonicCoeffB f (m + 2) := by
        rw [halt.2.2 (m + 1)]
        dsimp only [Y]
        push_cast
        field_simp [hwB.ne']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, extremalH_add_two,
        extremalG_succ]
      rw [mul_add, mul_add, ← mul_assoc, hA_eq, ← mul_assoc, hB_eq]
      push_cast
      ring
  · rintro ⟨X, Y, hX_nn, hY_nn, hXY_sum, hsum⟩
    let u : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | 1 => 0
      | m + 2 => (-1 : ℝ) ^ (m + 2) * (X (m + 2) / coeffWeightA k lam γ (m + 2))
    let v : ℕ → ℝ := fun n ↦
      match n with
      | 0 => 0
      | m + 1 => (-1 : ℝ) ^ m * (Y (m + 1) / coeffWeightB k lam γ (m + 1))
    have hsub_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦
          (u (m + 1) : ℂ) * z ^ (m + 1) +
            (v (m + 1) : ℂ) * starRingEnd ℂ (z ^ (m + 1))) (f z - z) := by
      intro z hz
      have hsum_z : HasSum (fun m : ℕ ↦ ((X (m + 1) + Y (m + 1) : ℝ) : ℂ) * z) z := by
        have hC := hXY_sum.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        simpa using hC.mul_right z
      refine ((hsum z hz).sub hsum_z).congr_fun fun m ↦ ?_
      rcases m with _ | m
      · simp only [extremalH_one, extremalG_succ, u, v, Complex.ofReal_zero,
          zero_mul, zero_add]
        push_cast
        ring
      · simp only [extremalH_add_two, extremalG_succ, u, v]
        push_cast
        ring
    have habs_uv : ∀ m : ℕ, |u (m + 1) - v (m + 1)| = |u (m + 1)| + |v (m + 1)| := by
      intro m
      rcases m with _ | m
      · simp [u]
      · have hwA : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
        have hwB : 0 < coeffWeightB k lam γ (m + 2) := coeffWeightB_pos k lam hγ0 hγ1 (by omega)
        have hA_nn : 0 ≤ X (m + 2) / coeffWeightA k lam γ (m + 2) :=
          div_nonneg (hX_nn (m + 2)) hwA.le
        have hB_nn : 0 ≤ Y (m + 2) / coeffWeightB k lam γ (m + 2) :=
          div_nonneg (hY_nn (m + 2)) hwB.le
        have hdiff : u (m + 2) - v (m + 2) =
            (-1 : ℝ) ^ (m + 2) *
              (X (m + 2) / coeffWeightA k lam γ (m + 2) +
                Y (m + 2) / coeffWeightB k lam γ (m + 2)) := by
          dsimp only [u, v]
          rw [pow_succ (-1 : ℝ) (m + 1)]
          ring
        rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (add_nonneg hA_nn hB_nn)]
        dsimp only [u, v]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hA_nn,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hB_nn]
    have hcoeff_tend : ∀ r : ℝ, 0 < r → r < 1 →
        Tendsto (fun m : ℕ ↦ (|u (m + 1)| + |v (m + 1)|) * r ^ (m + 1)) atTop (𝓝 0) := by
      intro r hr0 hr1
      refine tendsto_zero_of_mul_abs_sin_tendsto_zero
        (fun m ↦ mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hr0.le _))
        fun θ _ ↦ ?_
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      have htend0 : Tendsto (fun m : ℕ ↦
          (u (m + 1) : ℂ) * z ^ (m + 1) + (v (m + 1) : ℂ) * starRingEnd ℂ (z ^ (m + 1)))
          atTop (𝓝 0) :=
        (hsub_sum z hz_mem).summable.tendsto_atTop_zero
      have him0 : Tendsto (fun m : ℕ ↦
          |((u (m + 1) : ℂ) * z ^ (m + 1) +
            (v (m + 1) : ℂ) * starRingEnd ℂ (z ^ (m + 1))).im|) atTop (𝓝 0) := by
        simpa using (Complex.continuous_im.continuousAt.tendsto.comp htend0).abs
      refine him0.congr fun m ↦ ?_
      have hzpow : z ^ (m + 1) =
          ((r ^ (m + 1) : ℝ) : ℂ) *
            Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
        dsimp only [z]
        rw [mul_pow, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      have hzpow_im : (z ^ (m + 1)).im = r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
        rw [hzpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      have him_eq :
          ((u (m + 1) : ℂ) * z ^ (m + 1) +
            (v (m + 1) : ℂ) * starRingEnd ℂ (z ^ (m + 1))).im =
          (u (m + 1) - v (m + 1)) * r ^ (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, Complex.conj_im, hzpow_im]
        ring
      rw [him_eq, abs_mul, abs_mul, habs_uv m, abs_of_nonneg (pow_nonneg hr0.le _)]
    let aSeq : ℕ → ℂ := fun n ↦ if n = 1 then 1 else (u n : ℂ)
    let bSeq : ℕ → ℂ := fun n ↦ (v n : ℂ)
    have ha_lim : ∀ r : ℝ, 0 < r → r < 1 →
        Tendsto (fun n : ℕ ↦ ‖aSeq n‖ * r ^ n) atTop (𝓝 0) := by
      intro r hr0 hr1
      rw [← tendsto_add_atTop_iff_nat 2]
      have hdom := (tendsto_add_atTop_iff_nat 1).mpr (hcoeff_tend r hr0 hr1)
      refine squeeze_zero (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (fun m ↦ ?_) hdom
      have hne : m + 2 ≠ 1 := by omega
      simp only [aSeq, hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact le_add_of_nonneg_right (abs_nonneg _)
    have hb_lim : ∀ r : ℝ, 0 < r → r < 1 →
        Tendsto (fun n : ℕ ↦ ‖bSeq n‖ * r ^ n) atTop (𝓝 0) := by
      intro r hr0 hr1
      rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (fun m ↦ ?_) (hcoeff_tend r hr0 hr1)
      simp only [bSeq, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact le_add_of_nonneg_left (abs_nonneg _)
    have heqOn : Set.EqOn f
        (fun z ↦ (∑' n : ℕ, aSeq n * z ^ n) + starRingEnd ℂ (∑' n : ℕ, bSeq n * z ^ n))
        (Metric.ball 0 1) := by
      intro z hz
      have hhs1 : HasSum (fun m : ℕ ↦ (u (m + 1) : ℂ) * z ^ (m + 1))
          ((∑' n : ℕ, aSeq n * z ^ n) - z) := by
        have h2 := (hasSum_nat_add_iff' (f := fun n ↦ aSeq n * z ^ n) 2).mpr
          (hasSum_of_tendsto_zero ha_lim hz)
        rw [Finset.sum_range_succ, Finset.sum_range_one,
          show aSeq 0 * z ^ 0 + aSeq 1 * z ^ 1 = z by simp [aSeq, u]] at h2
        refine (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (u (m + 1) : ℂ) * z ^ (m + 1)) 1).mp ?_
        rw [Finset.sum_range_one]
        simp only [Nat.zero_add, u, Complex.ofReal_zero, zero_mul, sub_zero]
        refine h2.congr_fun fun m ↦ ?_
        have hne : m + 2 ≠ 1 := by omega
        have ha_eq : aSeq (m + 2) = (u (m + 2) : ℂ) := by simp [aSeq, hne]
        rw [ha_eq]
      have hgs1 : HasSum (fun m : ℕ ↦ (v (m + 1) : ℂ) * starRingEnd ℂ (z ^ (m + 1)))
          (starRingEnd ℂ (∑' n : ℕ, bSeq n * z ^ n)) := by
        have h1 := (hasSum_nat_add_iff'
          (f := fun n ↦ starRingEnd ℂ (bSeq n * z ^ n)) 1).mpr
          ((hasSum_of_tendsto_zero hb_lim hz).map
            (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj)
        rw [Finset.sum_range_one] at h1
        simp only [bSeq, v, Complex.ofReal_zero, zero_mul, map_zero, sub_zero] at h1
        exact h1.congr_fun fun m ↦ by rw [map_mul, Complex.conj_ofReal]
      have huniq := (hsub_sum z hz).unique (hhs1.add hgs1)
      linear_combination huniq
    obtain ⟨hfH, hA_tc, hB_tc⟩ := isInClassH_of_powerSeries_coeffs
      (by simp [aSeq, u]) (by simp [aSeq]) (by simp [bSeq, v]) ha_lim hb_lim heqOn
    have halt : HasAlternatingForm f := by
      refine ⟨hfH, fun m ↦ ?_, fun m ↦ ?_⟩
      · have hne : m + 2 ≠ 1 := by omega
        have hAnn : 0 ≤ X (m + 2) / coeffWeightA k lam γ (m + 2) :=
          div_nonneg (hX_nn (m + 2)) (coeffWeightA_nonneg k lam hγ1 (m + 2))
        rw [hA_tc (m + 2)]
        simp only [aSeq, hne, ↓reduceIte, u, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hAnn]
      · have hBnn : 0 ≤ Y (m + 1) / coeffWeightB k lam γ (m + 1) :=
          div_nonneg (hY_nn (m + 1)) (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1))
        rw [hB_tc (m + 1)]
        simp only [bSeq, v, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_nonneg hBnn]
    rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 hfH]
    have hX1_summ : Summable (fun m : ℕ ↦ X (m + 1)) :=
      hXY_sum.summable.of_nonneg_of_le (fun m ↦ hX_nn (m + 1))
        (fun m ↦ le_add_of_nonneg_right (hY_nn (m + 1)))
    have hY1_summ : Summable (fun m : ℕ ↦ Y (m + 1)) :=
      hXY_sum.summable.of_nonneg_of_le (fun m ↦ hY_nn (m + 1))
        (fun m ↦ le_add_of_nonneg_left (hX_nn (m + 1)))
    have hA_eq : (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) =
        fun m : ℕ ↦ X (m + 2) := by
      ext m
      have hwA : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
      have hne : m + 2 ≠ 1 := by omega
      rw [hA_tc (m + 2)]
      simp only [aSeq, hne, ↓reduceIte, u, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_div, abs_of_nonneg (hX_nn (m + 2)),
        abs_of_pos hwA]
      field_simp [hwA.ne']
    have hB_eq : (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) =
        fun m : ℕ ↦ Y (m + 1) := by
      ext m
      have hwB : 0 < coeffWeightB k lam γ (m + 1) :=
        coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos m)
      rw [hB_tc (m + 1)]
      simp only [bSeq, v, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_div, abs_of_nonneg (hY_nn (m + 1)), abs_of_pos hwB]
      field_simp [hwB.ne']
    rw [hA_eq, hB_eq]
    refine ⟨(summable_nat_add_iff 1).mpr hX1_summ, hY1_summ, ?_⟩
    have htsum_eq : (∑' m : ℕ, X (m + 1)) + (∑' m : ℕ, Y (m + 1)) = 1 := by
      rw [← hX1_summ.tsum_add hY1_summ, hXY_sum.tsum_eq]
    have hsplit : ∑' m : ℕ, X (m + 1) = X 1 + ∑' m : ℕ, X (m + 2) := hX1_summ.tsum_eq_zero_add
    linarith [hX_nn 1]

end ExtremalRepresentation

end Papers.arxiv_2510_20710
