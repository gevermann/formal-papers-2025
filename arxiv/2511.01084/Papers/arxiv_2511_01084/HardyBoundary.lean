module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Papers.arxiv_2511_01084.Defs

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic
import Papers.arxiv_2511_01084.Subharmonic

/-!
# Boundary `L^p(T)` Convergence and Mean-Value Helpers for Hardy Spaces

This module provides circle-integral, radial-limit `L^p(T)` convergence, sub-mean inequality on
radial limits, product mean-value identity on radial limits, and negative Fourier coefficient
vanishing for holomorphic functions in `Complex.DiskHardySpace p` (`p ≥ 2`). These results support
the proof of Theorem 1.1 and its corollaries in `MainInequality.lean` for Gjokaj–Kalaj–Vujadinovic
(`arXiv:2511.01084`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric Filter MeasureTheory
open scoped Topology ENNReal

public section

/-- Positivity of `b_const p c` for all `p ≥ 2` and `c > 0`, including the limiting case `p = 2`. -/
lemma b_const_pos_of_ge_two {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) : 0 < b_const p c := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [b_const_two]
    linarith [le_max_left (1 : ℝ) c]
  · exact b_const_pos hp2 hc

/-- For `0 ≤ r < 1` and any `θ : AddCircle 1`, `(r : ℂ) * circleChar θ` lies in the open unit
disk `Metric.ball 0 1`. -/
lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

/-- Restriction of a continuous function on `Metric.ball 0 1` to the circle of radius `r ∈ [0, 1)`
is continuous on `AddCircle 1`. -/
lemma continuous_radialSlice {E : Type*} [TopologicalSpace E] {F : ℂ → E}
    (hF : ContinuousOn F (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ F ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := by
  refine hF.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar) ?_
  intro θ
  exact mul_circleChar_mem_ball hr0 hr1 θ

/-- Every continuous function on `AddCircle 1` is integrable with respect to `unitCircleMeasure`. -/
lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    {F : AddCircle (1 : ℝ) → E} (hF : Continuous F) :
    Integrable F PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma memLp_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    {F : AddCircle (1 : ℝ) → E} (hF : Continuous F) (q : ℝ≥0∞) :
    MemLp F q PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact Continuous.memLp_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace F)

/-- Integration over `PolydiscHardyCore.unitCircleMeasure` along `r * circleChar θ` equals
`Real.circleAverage F 0 r`. -/
lemma integral_unitCircleMeasure_eq_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : ℂ → E) (r : ℝ) :
    ∫ θ, F ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure =
      Real.circleAverage F 0 r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      F ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) =
        F (circleMap 0 r (2 * Real.pi * t)) := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real, circleMap, zero_add,
      show (2 * Real.pi * Complex.I * (t : ℂ)) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ F (circleMap 0 r θ))
    Real.two_pi_pos.ne', mul_zero, mul_one, Real.circleAverage]

private lemma integral_circle_holomorphic {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ, F ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure = F 0 := by
  rw [integral_unitCircleMeasure_eq_circleAverage]
  have hdiff : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) |r|) := by
    rw [abs_of_pos hr0]
    refine ⟨hF.mono (Metric.ball_subset_ball hr1.le), ?_⟩
    rw [closure_ball (0 : ℂ) hr0.ne']
    exact hF.continuousOn.mono (Metric.closedBall_subset_ball hr1)
  exact hdiff.circleAverage

/-- Lower bound `‖z‖ ^ p ≤ (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2)` for `p ≥ 2` and `c > 0`. -/
lemma norm_rpow_le_weighted_sq_rpow_left {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (z w : ℂ) :
    ‖z‖ ^ p ≤ (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) := by
  have hpow : ‖z‖ ^ p = (‖z‖ ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1; push_cast; ring
  rw [hpow]
  exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (by positivity)) (by linarith)

private lemma weighted_sq_rpow_le_sum_rpow {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (z w : ℂ) :
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) ≤
      (2 * max 1 c) ^ (p / 2) * (‖z‖ ^ p + ‖w‖ ^ p) := by
  have hp2 : 0 ≤ p / 2 := by linarith
  have hmc : 0 < max 1 c := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  have h1 : ‖z‖ ^ 2 + c * ‖w‖ ^ 2 ≤ (2 * max 1 c) * max (‖z‖ ^ 2) (‖w‖ ^ 2) := by
    have hz : ‖z‖ ^ 2 ≤ max 1 c * max (‖z‖ ^ 2) (‖w‖ ^ 2) := by
      calc ‖z‖ ^ 2 = 1 * ‖z‖ ^ 2 := (one_mul _).symm
        _ ≤ max 1 c * max (‖z‖ ^ 2) (‖w‖ ^ 2) :=
          mul_le_mul (le_max_left 1 c) (le_max_left _ _) (sq_nonneg _) hmc.le
    have hw : c * ‖w‖ ^ 2 ≤ max 1 c * max (‖z‖ ^ 2) (‖w‖ ^ 2) :=
      mul_le_mul (le_max_right 1 c) (le_max_right _ _) (sq_nonneg _) hmc.le
    linarith
  have hmax : (max (‖z‖ ^ 2) (‖w‖ ^ 2)) ^ (p / 2) ≤ ‖z‖ ^ p + ‖w‖ ^ p := by
    rcases le_total (‖z‖ ^ 2) (‖w‖ ^ 2) with hle | hle
    · rw [max_eq_right hle, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w),
        show (2 : ℕ) * (p / 2) = p by push_cast; ring]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg z) p)
    · rw [max_eq_left hle, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
        show (2 : ℕ) * (p / 2) = p by push_cast; ring]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg w) p)
  calc
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2)
      ≤ ((2 * max 1 c) * max (‖z‖ ^ 2) (‖w‖ ^ 2)) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) h1 hp2
    _ = (2 * max 1 c) ^ (p / 2) * (max (‖z‖ ^ 2) (‖w‖ ^ 2)) ^ (p / 2) :=
        Real.mul_rpow (by positivity) (le_max_of_le_left (sq_nonneg _))
    _ ≤ (2 * max 1 c) ^ (p / 2) * (‖z‖ ^ p + ‖w‖ ^ p) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by positivity) _)

private lemma abs_G_kernel_le_avg_rpow {p : ℝ} (z w : ℂ) :
    |G_kernel p z w| ≤ (‖z‖ ^ p + ‖w‖ ^ p) / 2 := by
  rw [G_kernel_def, Psi_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖z * w‖ ^ (p / 2) * |h_fn p (Complex.arg (z * w))| ≤ ‖z‖ ^ (p / 2) * ‖w‖ ^ (p / 2) := by
    rw [norm_mul, Real.mul_rpow (norm_nonneg z) (norm_nonneg w)]
    exact mul_le_of_le_one_right (by positivity) (abs_h_fn_le_one p _)
  have hsqz : (‖z‖ ^ (p / 2)) ^ 2 = ‖z‖ ^ p := by
    rw [← Real.rpow_natCast (‖z‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg z)]
    congr 1; push_cast; ring
  have hsqw : (‖w‖ ^ (p / 2)) ^ 2 = ‖w‖ ^ p := by
    rw [← Real.rpow_natCast (‖w‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg w)]
    congr 1; push_cast; ring
  have ham : 2 * (‖z‖ ^ (p / 2) * ‖w‖ ^ (p / 2)) ≤ ‖z‖ ^ p + ‖w‖ ^ p := by
    nlinarith [sq_nonneg (‖z‖ ^ (p / 2) - ‖w‖ ^ (p / 2)), hsqz, hsqw]
  linarith

/-- Complex conjugation preserves `L^p(T)` membership of the radial limit of `hH`. -/
lemma memLp_star_radialLimit {p : ℝ} [Fact (0 < p)] (hH : Complex.DiskHardySpace p) :
    MemLp (fun θ ↦ star (Complex.DiskHardySpace.radialLimit hH θ))
      (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
  have hm := Complex.DiskHardySpace.memLp_radialLimit hH
  rw [MemLp, eLpNorm_congr_norm_ae
    (continuous_star.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ norm_star _)]
  exact hm.eLpNorm_lt_top

/-- Integrability of `(‖gH*‖^2 + c ‖hH*‖^2)^(p/2)` on the unit circle for `gH, hH ∈ H^p`. -/
lemma integrable_weighted_sq_radialLimit {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) :
    Integrable
      (fun θ ↦ (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2))
      PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  have hg_m := (Complex.DiskHardySpace.memLp_radialLimit gH).aestronglyMeasurable
  have hh_m := (Complex.DiskHardySpace.memLp_radialLimit hH).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2))
      PolydiscHardyCore.unitCircleMeasure := by
    refine (((hg_m.norm.pow 2).add ((hh_m.norm.pow 2).const_mul c)).aemeasurable.pow_const
      (p / 2)).aestronglyMeasurable
  have hdom : Integrable
      (fun θ ↦ (2 * max 1 c) ^ (p / 2) *
        (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ p +
          ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ p))
      PolydiscHardyCore.unitCircleMeasure :=
    ((Complex.DiskHardySpace.integrable_norm_radialLimit_rpow gH).add
      (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow hH)).const_mul _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact weighted_sq_rpow_le_sum_rpow hp hc _ _

/-- Integrability of `G_kernel p (gH* θ) (hH* θ)` on the unit circle for `gH, hH ∈ H^p`. -/
lemma integrable_G_kernel_radialLimit {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) :
    Integrable
      (fun θ ↦ G_kernel p (Complex.DiskHardySpace.radialLimit gH θ)
        (Complex.DiskHardySpace.radialLimit hH θ))
      PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  have hg_m := (Complex.DiskHardySpace.memLp_radialLimit gH).aestronglyMeasurable
  have hh_m := (Complex.DiskHardySpace.memLp_radialLimit hH).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ G_kernel p (Complex.DiskHardySpace.radialLimit gH θ)
        (Complex.DiskHardySpace.radialLimit hH θ))
      PolydiscHardyCore.unitCircleMeasure := by
    have heq : (fun θ ↦ G_kernel p (Complex.DiskHardySpace.radialLimit gH θ)
        (Complex.DiskHardySpace.radialLimit hH θ)) =
      fun θ ↦ Psi p (Complex.DiskHardySpace.radialLimit gH θ *
        Complex.DiskHardySpace.radialLimit hH θ) := by
      ext θ; exact G_kernel_def p _ _
    rw [heq]
    exact (continuous_Psi hp).comp_aestronglyMeasurable (hg_m.mul hh_m)
  have hdom : Integrable
      (fun θ ↦ (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ p +
        ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ p) / 2)
      PolydiscHardyCore.unitCircleMeasure :=
    ((Complex.DiskHardySpace.integrable_norm_radialLimit_rpow gH).add
      (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow hH)).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_G_kernel_le_avg_rpow _ _

/-- Integrability of `‖gH* + star ∘ hH*‖^p` on the unit circle for `gH, hH ∈ H^p`. -/
lemma integrable_norm_add_star_radialLimit_rpow {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) :
    Integrable
      (fun θ ↦ ‖Complex.DiskHardySpace.radialLimit gH θ +
        star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p)
      PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  have hmem : MemLp (fun θ ↦ Complex.DiskHardySpace.radialLimit gH θ +
      star (Complex.DiskHardySpace.radialLimit hH θ))
      (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure :=
    (Complex.DiskHardySpace.memLp_radialLimit gH).add (memLp_star_radialLimit hH)
  simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

private lemma eLpNorm_toReal_rpow_eq_integral {p : ℝ} (hp : 0 < p)
    {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure) :
    (eLpNorm f (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure).toReal ^ p =
      ∫ θ, ‖f θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun θ ↦ ‖f θ‖ ^ p) PolydiscHardyCore.unitCircleMeasure := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow hq0 hqtop
  have hnonneg : 0 ≤ ∫ θ, ‖f θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hlint : ∫⁻ θ, ‖f θ‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖f θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun θ ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [eLpNorm_eq_eLpNorm' hq0 hqtop hf.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofReal hp.le,
    hlint, ENNReal.ofReal_rpow_of_nonneg hnonneg (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_mul hnonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Radial `p`-th means of `gH + star ∘ hH` converge to the boundary `L^p(T)` integral as
`r → 1⁻`. -/
lemma tendsto_radialMean_add_star {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) :
    Tendsto
      (fun r : ℝ ↦
        Complex.DiskHardySpace.radialMean p (fun z ↦ gH z + star (hH z)) r)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
        star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure)) := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  set f_bdy : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    Complex.DiskHardySpace.radialLimit gH θ + star (Complex.DiskHardySpace.radialLimit hH θ)
  have hf_bdy_mem : MemLp f_bdy q μ :=
    (Complex.DiskHardySpace.memLp_radialLimit gH).add (memLp_star_radialLimit hH)
  have hnorm_tendsto : Tendsto
      (fun r : ℝ ↦
        (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
            star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ))) q μ).toReal)
      (𝓝[<] (1 : ℝ))
      (𝓝 (eLpNorm f_bdy q μ).toReal) := by
    have hdiff_tendsto : Tendsto
        (fun r : ℝ ↦
          (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal +
          (eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hg0 : Tendsto (fun r : ℝ ↦
          (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [q, μ, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub gH)
      have hh0 : Tendsto (fun r : ℝ ↦
          (eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [q, μ, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub hH)
      simpa using hg0.add hh0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff_tendsto
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    set f_r : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
        star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ))
    have hf_r_mem : MemLp f_r q μ :=
      memLp_of_continuous_circle
        ((continuous_radialSlice gH.continuousOn hr.1 hr.2).add
          (continuous_star.comp (continuous_radialSlice hH.continuousOn hr.1 hr.2))) q
    have hdg_mem : MemLp
        (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit gH θ) q μ :=
      (memLp_of_continuous_circle (continuous_radialSlice gH.continuousOn hr.1 hr.2) q).sub
        (Complex.DiskHardySpace.memLp_radialLimit gH)
    have hdh_mem : MemLp
        (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit hH θ) q μ :=
      (memLp_of_continuous_circle (continuous_radialSlice hH.continuousOn hr.1 hr.2) q).sub
        (Complex.DiskHardySpace.memLp_radialLimit hH)
    have hdiff_eq : eLpNorm (f_r - f_bdy) q μ ≤
        eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit gH θ) q μ +
        eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit hH θ) q μ := by
      have hdecomp : f_r - f_bdy =
          (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit gH θ) +
          (fun θ ↦ star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit hH θ)) := by
        ext θ
        simp only [Pi.sub_apply, Pi.add_apply, f_r, f_bdy, star_sub]
        ring
      rw [hdecomp]
      have hstar_norm :
          eLpNorm (fun θ ↦ star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              Complex.DiskHardySpace.radialLimit hH θ)) q μ =
            eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              Complex.DiskHardySpace.radialLimit hH θ) q μ :=
        eLpNorm_congr_norm_ae
          (continuous_star.comp_aestronglyMeasurable hdh_mem.aestronglyMeasurable)
          hdh_mem.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ norm_star _)
      rw [← hstar_norm]
      exact eLpNorm_add_le hq1
    have htri : |((eLpNorm f_r q μ).toReal - (eLpNorm f_bdy q μ).toReal)| ≤
        (eLpNorm (f_r - f_bdy) q μ).toReal := by
      have hle1 : (eLpNorm f_r q μ).toReal ≤
          (eLpNorm f_bdy q μ).toReal + (eLpNorm (f_r - f_bdy) q μ).toReal := by
        have h1 : eLpNorm f_r q μ ≤ eLpNorm f_bdy q μ + eLpNorm (f_r - f_bdy) q μ := by
          have : f_r = f_bdy + (f_r - f_bdy) := by ext θ; simp
          conv_lhs => rw [this]
          exact eLpNorm_add_le hq1
        calc (eLpNorm f_r q μ).toReal
            ≤ (eLpNorm f_bdy q μ + eLpNorm (f_r - f_bdy) q μ).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_bdy_mem.eLpNorm_lt_top.ne,
                (hf_r_mem.sub hf_bdy_mem).eLpNorm_lt_top.ne⟩) h1
          _ = (eLpNorm f_bdy q μ).toReal + (eLpNorm (f_r - f_bdy) q μ).toReal :=
              ENNReal.toReal_add hf_bdy_mem.eLpNorm_lt_top.ne
                (hf_r_mem.sub hf_bdy_mem).eLpNorm_lt_top.ne
      have hle2 : (eLpNorm f_bdy q μ).toReal ≤
          (eLpNorm f_r q μ).toReal + (eLpNorm (f_r - f_bdy) q μ).toReal := by
        have h2 : eLpNorm f_bdy q μ ≤ eLpNorm f_r q μ + eLpNorm (f_r - f_bdy) q μ := by
          have : f_bdy = f_r + (-(f_r - f_bdy)) := by ext θ; simp
          conv_lhs => rw [this]
          have hneg : eLpNorm (-(f_r - f_bdy)) q μ = eLpNorm (f_r - f_bdy) q μ :=
            eLpNorm_neg _ _ _
          rw [← hneg]
          exact eLpNorm_add_le hq1
        calc (eLpNorm f_bdy q μ).toReal
            ≤ (eLpNorm f_r q μ + eLpNorm (f_r - f_bdy) q μ).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_r_mem.eLpNorm_lt_top.ne,
                (hf_r_mem.sub hf_bdy_mem).eLpNorm_lt_top.ne⟩) h2
          _ = (eLpNorm f_r q μ).toReal + (eLpNorm (f_r - f_bdy) q μ).toReal :=
              ENNReal.toReal_add hf_r_mem.eLpNorm_lt_top.ne
                (hf_r_mem.sub hf_bdy_mem).eLpNorm_lt_top.ne
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs]
    calc |(eLpNorm f_r q μ).toReal - (eLpNorm f_bdy q μ).toReal|
        ≤ (eLpNorm (f_r - f_bdy) q μ).toReal := htri
      _ ≤ (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit gH θ) q μ +
          eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hdg_mem.eLpNorm_lt_top.ne, hdh_mem.eLpNorm_lt_top.ne⟩) hdiff_eq
      _ = (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal +
          (eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal :=
          ENNReal.toReal_add hdg_mem.eLpNorm_lt_top.ne hdh_mem.eLpNorm_lt_top.ne
  have hrpow : Tendsto
      (fun r : ℝ ↦
        (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
            star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ))) q μ).toReal ^ p)
      (𝓝[<] (1 : ℝ))
      (𝓝 ((eLpNorm f_bdy q μ).toReal ^ p)) :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).tendsto _).comp hnorm_tendsto
  rw [eLpNorm_toReal_rpow_eq_integral (by linarith) hf_bdy_mem] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hf_r_mem : MemLp (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
      star (hH ((r : ℂ) * PolydiscHardyCore.circleChar θ))) q μ :=
    memLp_of_continuous_circle
      ((continuous_radialSlice gH.continuousOn hr.1 hr.2).add
        (continuous_star.comp (continuous_radialSlice hH.continuousOn hr.1 hr.2))) q
  rw [eLpNorm_toReal_rpow_eq_integral (by linarith) hf_r_mem,
    Complex.DiskHardySpace.radialMean_def]

/-- The sequence `n ↦ 1 - 1 / (n + 2)` converges to `1` from the left. -/
lemma tendsto_seq_nhdsLT_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
  · have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa using tendsto_const_nhds.sub hdiv
  · change (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith

/-- For every `n : ℕ`, `1 - 1 / (n + 2) ∈ (0, 1)`. -/
lemma seq_mem_Ioo (n : ℕ) : (1 : ℝ) - 1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h1
  have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Boundary sub-mean inequality for `G_kernel p (gH ·) (hH ·)` on radial limits of
`gH, hH ∈ H^p`. -/
lemma G_kernel_zero_le_integral_radialLimit {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) :
    G_kernel p (gH 0) (hH 0) ≤
      ∫ θ, G_kernel p (Complex.DiskHardySpace.radialLimit gH θ)
        (Complex.DiskHardySpace.radialLimit hH θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  set H : ℂ → ℂ → ℝ := fun z w ↦ (‖z‖ ^ p + ‖w‖ ^ p) / 2 - G_kernel p z w
  have hH_nonneg : ∀ z w : ℂ, 0 ≤ H z w := fun z w ↦ by
    simp only [H]
    linarith [(abs_le.mp (abs_G_kernel_le_avg_rpow (p := p) z w)).2]
  have hH_cont : Continuous (fun zw : ℂ × ℂ ↦ H zw.1 zw.2) := by
    have hG_cont : Continuous (fun zw : ℂ × ℂ ↦ G_kernel p zw.1 zw.2) := by
      have : (fun zw : ℂ × ℂ ↦ G_kernel p zw.1 zw.2) = fun zw ↦ Psi p (zw.1 * zw.2) := by
        ext zw; exact G_kernel_def p zw.1 zw.2
      rw [this]
      exact (continuous_Psi hp).comp (continuous_fst.mul continuous_snd)
    have h1 : Continuous (fun zw : ℂ × ℂ ↦ (‖zw.1‖ ^ p + ‖zw.2‖ ^ p) / 2) :=
      (((continuous_norm.comp continuous_fst).rpow_const (fun _ ↦ Or.inr (by linarith))).add
        ((continuous_norm.comp continuous_snd).rpow_const
          (fun _ ↦ Or.inr (by linarith)))).div_const 2
    exact h1.sub hG_cont
  have hH_bdy_int : Integrable
      (fun θ ↦ H (Complex.DiskHardySpace.radialLimit gH θ)
        (Complex.DiskHardySpace.radialLimit hH θ)) μ :=
    (((Complex.DiskHardySpace.integrable_norm_radialLimit_rpow gH).add
      (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow hH)).div_const 2).sub
      (integrable_G_kernel_radialLimit hp gH hH)
  have hfatou :
      ∫⁻ θ, ENNReal.ofReal (H (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ)) ∂μ ≤
        liminf (fun n : ℕ ↦
          ∫⁻ θ, ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ) atTop := by
    have hae_eq :
        (fun θ ↦ ENNReal.ofReal (H (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ))) =ᵐ[μ]
        (fun θ ↦ liminf (fun n : ℕ ↦
          ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)))) atTop) := by
      filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit gH,
        Complex.DiskHardySpace.ae_tendsto_radialLimit hH] with θ hgθ hhθ
      have hpair : Tendsto
          (fun n : ℕ ↦ (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ),
            hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)))
          atTop
          (𝓝 (Complex.DiskHardySpace.radialLimit gH θ,
            Complex.DiskHardySpace.radialLimit hH θ)) :=
        (hgθ.comp tendsto_seq_nhdsLT_one).prodMk_nhds (hhθ.comp tendsto_seq_nhdsLT_one)
      have htend : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))))
          atTop
          (𝓝 (ENNReal.ofReal (H (Complex.DiskHardySpace.radialLimit gH θ)
            (Complex.DiskHardySpace.radialLimit hH θ)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((hH_cont.tendsto _).comp hpair)
      exact htend.liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine lintegral_liminf_le' fun n ↦ ?_
    have hr := seq_mem_Ioo n
    have hcont_n : Continuous (fun θ ↦ ENNReal.ofReal
        (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)))) :=
      ENNReal.continuous_ofReal.comp
        (hH_cont.comp ((continuous_radialSlice gH.continuousOn hr.1.le hr.2).prodMk
          (continuous_radialSlice hH.continuousOn hr.1.le hr.2)))
    exact hcont_n.aemeasurable
  have hupper : ∀ n : ℕ,
      ∫⁻ θ, ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ ≤
        ENNReal.ofReal ((Complex.DiskHardySpace.radialMean p gH (rseq n) +
          Complex.DiskHardySpace.radialMean p hH (rseq n)) / 2 - G_kernel p (gH 0) (hH 0)) := by
    intro n
    have hr := seq_mem_Ioo n
    have hcg := continuous_radialSlice gH.continuousOn hr.1.le hr.2
    have hch := continuous_radialSlice hH.continuousOn hr.1.le hr.2
    have hint_g : Integrable
        (fun θ ↦ ‖gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) μ :=
      integrable_of_continuous_circle
        (hcg.norm.rpow_const (fun _ ↦ Or.inr (by linarith)))
    have hint_h : Integrable
        (fun θ ↦ ‖hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) μ :=
      integrable_of_continuous_circle
        (hch.norm.rpow_const (fun _ ↦ Or.inr (by linarith)))
    have hint_G : Integrable
        (fun θ ↦ G_kernel p (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) μ := by
      refine integrable_of_continuous_circle ?_
      have : (fun θ ↦ G_kernel p (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) =
        fun θ ↦ Psi p (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ) *
          hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)) := by
        ext θ; exact G_kernel_def p _ _
      rw [this]
      exact (continuous_Psi hp).comp (hcg.mul hch)
    have hint_H : Integrable
        (fun θ ↦ H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) μ :=
      ((hint_g.add hint_h).div_const 2).sub hint_G
    rw [← ofReal_integral_eq_lintegral_ofReal hint_H
      (Filter.Eventually.of_forall fun θ ↦ hH_nonneg _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hsplit :
        ∫ θ, H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)) ∂μ =
          (Complex.DiskHardySpace.radialMean p gH (rseq n) +
            Complex.DiskHardySpace.radialMean p hH (rseq n)) / 2 -
          ∫ θ, G_kernel p (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)) ∂μ := by
      have hint_avg : Integrable
          (fun θ ↦ (‖gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p +
            ‖hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) / 2) μ :=
        (hint_g.add hint_h).div_const 2
      simp only [H]
      rw [integral_sub hint_avg hint_G, integral_div, integral_add hint_g hint_h,
        Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
    rw [hsplit, integral_unitCircleMeasure_eq_circleAverage
      (fun z ↦ G_kernel p (gH z) (hH z)) (rseq n)]
    have hsub := G_kernel_zero_le_circleAverage hp gH.differentiableOn hH.differentiableOn
      hr.1 hr.2
    linarith
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((Complex.DiskHardySpace.radialMean p gH (rseq n) +
        Complex.DiskHardySpace.radialMean p hH (rseq n)) / 2 - G_kernel p (gH 0) (hH 0)))
      atTop
      (𝓝 (ENNReal.ofReal ((‖gH‖ ^ p + ‖hH‖ ^ p) / 2 - G_kernel p (gH 0) (hH 0)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hg_lim := (Complex.DiskHardySpace.tendsto_radialMean gH).comp tendsto_seq_nhdsLT_one
    have hh_lim := (Complex.DiskHardySpace.tendsto_radialMean hH).comp tendsto_seq_nhdsLT_one
    exact ((hg_lim.add hh_lim).div_const 2).sub tendsto_const_nhds
  have hliminf_le :
      liminf (fun n : ℕ ↦
        ∫⁻ θ, ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ) atTop ≤
      ENNReal.ofReal ((‖gH‖ ^ p + ‖hH‖ ^ p) / 2 - G_kernel p (gH 0) (hH 0)) := by
    calc
      liminf (fun n : ℕ ↦
          ∫⁻ θ, ENNReal.ofReal (H (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ) atTop
        ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal ((Complex.DiskHardySpace.radialMean p gH (rseq n) +
            Complex.DiskHardySpace.radialMean p hH (rseq n)) / 2 -
            G_kernel p (gH 0) (hH 0))) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hupper)
      _ = ENNReal.ofReal ((‖gH‖ ^ p + ‖hH‖ ^ p) / 2 - G_kernel p (gH 0) (hH 0)) :=
          hlim_rhs.liminf_eq
  have hofReal_le :
      ENNReal.ofReal (∫ θ, H (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ) ∂μ) ≤
        ENNReal.ofReal ((‖gH‖ ^ p + ‖hH‖ ^ p) / 2 - G_kernel p (gH 0) (hH 0)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hH_bdy_int
      (Filter.Eventually.of_forall fun _ ↦ hH_nonneg _ _)]
    exact hfatou.trans hliminf_le
  have hge0 : 0 ≤ (‖gH‖ ^ p + ‖hH‖ ^ p) / 2 - G_kernel p (gH 0) (hH 0) := by
    have h0 := hH_nonneg (gH 0) (hH 0)
    simp only [H] at h0
    have hgn : ‖gH 0‖ ≤ ‖gH‖ := by
      have := Complex.DiskHardySpace.norm_apply_le gH (Metric.mem_ball_self zero_lt_one)
      simpa using this
    have hhn : ‖hH 0‖ ≤ ‖hH‖ := by
      have := Complex.DiskHardySpace.norm_apply_le hH (Metric.mem_ball_self zero_lt_one)
      simpa using this
    have hgp : ‖gH 0‖ ^ p ≤ ‖gH‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hgn (by linarith)
    have hhp : ‖hH 0‖ ^ p ≤ ‖hH‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hhn (by linarith)
    linarith
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff hge0).mp hofReal_le
  have hsplit_bdy :
      ∫ θ, H (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ) ∂μ =
        (‖gH‖ ^ p + ‖hH‖ ^ p) / 2 -
          ∫ θ, G_kernel p (Complex.DiskHardySpace.radialLimit gH θ)
            (Complex.DiskHardySpace.radialLimit hH θ) ∂μ := by
    have hint_avg : Integrable
        (fun θ ↦ (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ p +
          ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ p) / 2) μ :=
      ((Complex.DiskHardySpace.integrable_norm_radialLimit_rpow gH).add
        (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow hH)).div_const 2
    simp only [H]
    rw [integral_sub hint_avg (integrable_G_kernel_radialLimit hp gH hH),
      integral_div,
      integral_add (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow gH)
        (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow hH),
      ← Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit gH,
      ← Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit hH]
  linarith

/-- Mean-value property for the product of radial limits of `gH, hH ∈ H^p` (`p ≥ 2`). -/
lemma integral_radialLimit_mul_eq_zero_eval {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) :
    ∫ θ, Complex.DiskHardySpace.radialLimit gH θ *
        Complex.DiskHardySpace.radialLimit hH θ
        ∂PolydiscHardyCore.unitCircleMeasure =
      gH 0 * hH 0 := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp
  have hg2 : MemLp (Complex.DiskHardySpace.radialLimit gH) 2 μ :=
    (Complex.DiskHardySpace.memLp_radialLimit gH).mono_exponent h2q
  have hh2 : MemLp (Complex.DiskHardySpace.radialLimit hH) 2 μ :=
    (Complex.DiskHardySpace.memLp_radialLimit hH).mono_exponent h2q
  have hprod_int : Integrable
      (fun θ ↦ Complex.DiskHardySpace.radialLimit gH θ *
        Complex.DiskHardySpace.radialLimit hH θ) μ :=
    hg2.integrable_mul hh2
  have hlim_zero : Tendsto
      (fun r : ℝ ↦
        (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal * ‖hH‖ +
        ‖gH‖ * (eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hg0 : Tendsto (fun r : ℝ ↦
        (eLpNorm (fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [q, μ, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub gH)
    have hh0 : Tendsto (fun r : ℝ ↦
        (eLpNorm (fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [q, μ, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub hH)
    simpa using (hg0.mul_const ‖hH‖).add (hh0.const_mul ‖gH‖)
  have hlim : Tendsto
      (fun r : ℝ ↦
        ∫ θ, gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
          hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂μ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, Complex.DiskHardySpace.radialLimit gH θ *
        Complex.DiskHardySpace.radialLimit hH θ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    set gr : AddCircle (1 : ℝ) → ℂ := fun θ ↦ gH ((r : ℂ) * PolydiscHardyCore.circleChar θ)
    set hr_fn : AddCircle (1 : ℝ) → ℂ := fun θ ↦ hH ((r : ℂ) * PolydiscHardyCore.circleChar θ)
    have hgr_cont : Continuous gr := continuous_radialSlice gH.continuousOn hr.1.le hr.2
    have hhr_cont : Continuous hr_fn := continuous_radialSlice hH.continuousOn hr.1.le hr.2
    have hgr_mem : MemLp gr q μ := memLp_of_continuous_circle hgr_cont q
    have hhr_mem : MemLp hr_fn q μ := memLp_of_continuous_circle hhr_cont q
    have hdg_mem : MemLp (fun θ ↦ gr θ - Complex.DiskHardySpace.radialLimit gH θ) q μ :=
      hgr_mem.sub (Complex.DiskHardySpace.memLp_radialLimit gH)
    have hdh_mem : MemLp (fun θ ↦ hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ) q μ :=
      hhr_mem.sub (Complex.DiskHardySpace.memLp_radialLimit hH)
    have hcs_aux : ∀ u v : AddCircle (1 : ℝ) → ℂ, MemLp u q μ → MemLp v q μ →
        ∫ θ, ‖u θ * v θ‖ ∂μ ≤ (eLpNorm u q μ).toReal * (eLpNorm v q μ).toReal := by
      intro u v hu hv
      have hu2 : MemLp u 2 μ := hu.mono_exponent h2q
      have hv2 : MemLp v 2 μ := hv.mono_exponent h2q
      have huv : Integrable (fun θ ↦ ‖u θ‖ * ‖v θ‖) μ :=
        (hu2.integrable_mul hv2).norm.congr (Filter.Eventually.of_forall fun θ ↦ norm_mul _ _)
      have hlint : ∫⁻ θ, ‖u θ * v θ‖ₑ ∂μ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := by
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
          hu2.aestronglyMeasurable.eNorm hv2.aestronglyMeasurable.eNorm
        have h1 : (∫⁻ θ, ‖u θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm u 2 μ := by
          rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu2.aestronglyMeasurable, eLpNorm']
          simp
        have h2 : (∫⁻ θ, ‖v θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm v 2 μ := by
          rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hv2.aestronglyMeasurable, eLpNorm']
          simp
        rw [h1, h2] at hholder
        calc ∫⁻ θ, ‖u θ * v θ‖ₑ ∂μ
            = ∫⁻ θ, ‖u θ‖ₑ * ‖v θ‖ₑ ∂μ := lintegral_congr fun θ ↦ eNorm_mul _ _
          _ ≤ eLpNorm u 2 μ * eLpNorm v 2 μ := hholder
      have hlint_q : ∫⁻ θ, ‖u θ * v θ‖ₑ ∂μ ≤ eLpNorm u q μ * eLpNorm v q μ :=
        hlint.trans (mul_le_mul' (eLpNorm_le_eLpNorm_of_exponent_le h2q)
          (eLpNorm_le_eLpNorm_of_exponent_le h2q))
      have hint_uv : Integrable (fun θ ↦ ‖u θ * v θ‖) μ :=
        huv.congr (Filter.Eventually.of_forall fun θ ↦ (norm_mul _ _).symm)
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_uv
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
      have hconv : ∫⁻ θ, ENNReal.ofReal ‖u θ * v θ‖ ∂μ = ∫⁻ θ, ‖u θ * v θ‖ₑ ∂μ :=
        lintegral_congr fun θ ↦ ofReal_norm _
      rw [hconv, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne) hlint_q
    have hhr_bound : (eLpNorm hr_fn q μ).toReal ≤ ‖hH‖ := by
      have hp0 : 0 < p := by linarith
      have hrp : (eLpNorm hr_fn q μ).toReal ^ p ≤ ‖hH‖ ^ p := by
        rw [eLpNorm_toReal_rpow_eq_integral hp0 hhr_mem, ← Complex.DiskHardySpace.radialMean_def]
        exact Complex.DiskHardySpace.radialMean_le_norm_rpow hH ⟨hr.1.le, hr.2⟩
      exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (norm_nonneg _) hp0).mp hrp
    have hg_bdy_bound : (eLpNorm (Complex.DiskHardySpace.radialLimit gH) q μ).toReal = ‖gH‖ := by
      have hp0 : 0 < p := by linarith
      have hrp : (eLpNorm (Complex.DiskHardySpace.radialLimit gH) q μ).toReal ^ p = ‖gH‖ ^ p := by
        rw [eLpNorm_toReal_rpow_eq_integral hp0 (Complex.DiskHardySpace.memLp_radialLimit gH),
          Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit gH]
      exact Real.rpow_left_injOn hp0.ne' ENNReal.toReal_nonneg (norm_nonneg _) hrp
    have hgr_hr_int : Integrable (fun θ ↦ gr θ * hr_fn θ) μ :=
      integrable_of_continuous_circle (hgr_cont.mul hhr_cont)
    rw [← integral_sub hgr_hr_int hprod_int]
    have hterm1_int : Integrable
        (fun θ ↦ ‖(gr θ - Complex.DiskHardySpace.radialLimit gH θ) * hr_fn θ‖) μ :=
      ((hdg_mem.mono_exponent h2q).integrable_mul (hhr_mem.mono_exponent h2q)).norm
    have hterm2_int : Integrable
        (fun θ ↦ ‖Complex.DiskHardySpace.radialLimit gH θ *
          (hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ)‖) μ :=
      (hg2.integrable_mul (hdh_mem.mono_exponent h2q)).norm
    calc
      ‖∫ θ, (gr θ * hr_fn θ -
          Complex.DiskHardySpace.radialLimit gH θ *
            Complex.DiskHardySpace.radialLimit hH θ) ∂μ‖
        ≤ ∫ θ, ‖gr θ * hr_fn θ -
            Complex.DiskHardySpace.radialLimit gH θ *
              Complex.DiskHardySpace.radialLimit hH θ‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ, (‖(gr θ - Complex.DiskHardySpace.radialLimit gH θ) * hr_fn θ‖ +
            ‖Complex.DiskHardySpace.radialLimit gH θ *
              (hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ)‖) ∂μ := by
          refine integral_mono ((hgr_hr_int.sub hprod_int).norm) (hterm1_int.add hterm2_int)
            fun θ ↦ ?_
          have hid : gr θ * hr_fn θ -
              Complex.DiskHardySpace.radialLimit gH θ *
                Complex.DiskHardySpace.radialLimit hH θ =
            (gr θ - Complex.DiskHardySpace.radialLimit gH θ) * hr_fn θ +
              Complex.DiskHardySpace.radialLimit gH θ *
                (hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ) := by ring
          rw [hid]
          exact norm_add_le _ _
      _ = ∫ θ, ‖(gr θ - Complex.DiskHardySpace.radialLimit gH θ) * hr_fn θ‖ ∂μ +
            ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ *
              (hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ)‖ ∂μ :=
          integral_add hterm1_int hterm2_int
      _ ≤ (eLpNorm (fun θ ↦ gr θ - Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal *
            (eLpNorm hr_fn q μ).toReal +
          (eLpNorm (Complex.DiskHardySpace.radialLimit gH) q μ).toReal *
            (eLpNorm (fun θ ↦ hr_fn θ - Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal :=
          add_le_add (hcs_aux _ _ hdg_mem hhr_mem)
            (hcs_aux _ _ (Complex.DiskHardySpace.memLp_radialLimit gH) hdh_mem)
      _ ≤ (eLpNorm (fun θ ↦ gr θ - Complex.DiskHardySpace.radialLimit gH θ) q μ).toReal * ‖hH‖ +
          ‖gH‖ * (eLpNorm (fun θ ↦ hr_fn θ -
            Complex.DiskHardySpace.radialLimit hH θ) q μ).toReal := by
          rw [hg_bdy_bound]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hhr_bound ENNReal.toReal_nonneg) le_rfl
  have hconst : Tendsto
      (fun r : ℝ ↦
        ∫ θ, gH ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
          hH ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂μ)
      (𝓝[<] (1 : ℝ)) (𝓝 (gH 0 * hH 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (integral_circle_holomorphic (gH.differentiableOn.mul hH.differentiableOn)
      hr.1 hr.2).symm
  exact tendsto_nhds_unique hlim hconst

/-- Almost-everywhere equal functions on `AddCircle 1` have identical Fourier coefficients. -/
lemma fourierCoeff_congr_ae {f₁ f₂ : AddCircle (1 : ℝ) → ℂ}
    (h : f₁ =ᵐ[PolydiscHardyCore.unitCircleMeasure] f₂) (n : ℤ) :
    fourierCoeff f₁ n = fourierCoeff f₂ n := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp only [fourierCoeff, ← PolydiscHardyCore.unitCircleMeasure_def]
  refine integral_congr_ae (h.mono fun θ hθ ↦ ?_)
  dsimp only
  rw [hθ]

/-- Additivity of Fourier coefficients for integrable functions on `AddCircle 1`. -/
lemma fourierCoeff_add_of_integrable {f₁ f₂ : AddCircle (1 : ℝ) → ℂ}
    (h₁ : Integrable f₁ PolydiscHardyCore.unitCircleMeasure)
    (h₂ : Integrable f₂ PolydiscHardyCore.unitCircleMeasure) (n : ℤ) :
    fourierCoeff (fun θ ↦ f₁ θ + f₂ θ) n = fourierCoeff f₁ n + fourierCoeff f₂ n := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp only [fourierCoeff, ← PolydiscHardyCore.unitCircleMeasure_def, smul_eq_mul, mul_add]
  have hm : ∀ f : AddCircle (1 : ℝ) → ℂ, Integrable f PolydiscHardyCore.unitCircleMeasure →
      Integrable (fun θ ↦ (fourier (T := (1 : ℝ)) (-n) θ : ℂ) * f θ)
        PolydiscHardyCore.unitCircleMeasure := fun f hf ↦ by
    refine hf.norm.mono'
      (((fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable).mul hf.1)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  exact integral_add (hm f₁ h₁) (hm f₂ h₂)

/-- Conjugation formula for Fourier coefficients on `AddCircle 1`. -/
lemma fourierCoeff_star (f : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :
    fourierCoeff (fun θ ↦ star (f θ)) n = star (fourierCoeff f (-n)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simp only [fourierCoeff, smul_eq_mul, neg_neg, Complex.star_def]
  rw [← integral_conj]
  congr 1; funext θ
  rw [map_mul, ← Complex.star_def, Complex.star_def, ← fourier_neg]

/-- All strictly negative Fourier coefficients of the radial limit of `f ∈ H^p` (`1 ≤ p`) vanish. -/
lemma fourierCoeff_radialLimit_neg {p : ℝ} [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {n : ℤ} (hn : n < 0) :
    fourierCoeff (Complex.DiskHardySpace.radialLimit f) n = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal Fact.out
  set χ : AddCircle (1 : ℝ) → ℂ := fun θ ↦ (fourier (T := (1 : ℝ)) (-n) θ : ℂ)
  have hχ_norm : ∀ θ, ‖χ θ‖ = 1 := fun θ ↦ by
    simp only [χ, fourier_apply, Circle.norm_coe]
  have hχ_cont : Continuous χ := (fourier (T := (1 : ℝ)) (-n)).continuous
  have hf_int : Integrable (Complex.DiskHardySpace.radialLimit f) μ :=
    (Complex.DiskHardySpace.memLp_radialLimit f).integrable hq1
  have hlim_lhs : Tendsto
      (fun r : ℝ ↦ ∫ θ, χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂μ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, χ θ * Complex.DiskHardySpace.radialLimit f θ ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto
        (fun r : ℝ ↦
          (eLpNorm (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit f θ) q μ).toReal)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [q, μ, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub f)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hfr_cont : Continuous (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
      continuous_radialSlice f.continuousOn hr.1 hr.2
    have hd_mem : MemLp
        (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit f θ) q μ :=
      (memLp_of_continuous_circle hfr_cont q).sub (Complex.DiskHardySpace.memLp_radialLimit f)
    have hχfr_int : Integrable (fun θ ↦ χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) μ :=
      integrable_of_continuous_circle (hχ_cont.mul hfr_cont)
    have hχb_int : Integrable (fun θ ↦ χ θ * Complex.DiskHardySpace.radialLimit f θ) μ :=
      hf_int.norm.mono' (hχ_cont.aestronglyMeasurable.mul hf_int.1)
        (Filter.Eventually.of_forall fun θ ↦ by rw [norm_mul, hχ_norm, one_mul])
    rw [← integral_sub hχfr_int hχb_int]
    calc
      ‖∫ θ, (χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          χ θ * Complex.DiskHardySpace.radialLimit f θ) ∂μ‖
        ≤ ∫ θ, ‖χ θ * (f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit f θ)‖ ∂μ := by
          have heq : (fun θ ↦ χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              χ θ * Complex.DiskHardySpace.radialLimit f θ) =
            fun θ ↦ χ θ * (f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
              Complex.DiskHardySpace.radialLimit f θ) := funext fun θ ↦ by ring
          rw [heq]
          exact norm_integral_le_integral_norm _
      _ = ∫ θ, ‖f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit f θ‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          dsimp only
          rw [norm_mul, hχ_norm, one_mul]
      _ = (eLpNorm (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit f θ) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hd_mem.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm (hd_mem.integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ (eLpNorm (fun θ ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
            Complex.DiskHardySpace.radialLimit f θ) q μ).toReal :=
          ENNReal.toReal_mono hd_mem.eLpNorm_lt_top.ne (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  have hlim_zero : Tendsto
      (fun r : ℝ ↦ ∫ θ, χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂μ)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    symm
    let term : ℕ → AddCircle (1 : ℝ) → ℂ := fun k θ ↦
      (Complex.DiskHardySpace.taylorCoeffCLM p k f * (r : ℂ) ^ k) *
        (PolydiscHardyCore.circleChar θ ^ k * χ θ)
    have hsum_enorm : ∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ ≠ ∞ := by
      have hpt : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ =
          ENNReal.ofReal (‖Complex.DiskHardySpace.taylorCoeffCLM p k f‖ * r ^ k) := fun k ↦ by
        have he : ∀ θ, ‖term k θ‖ₑ =
            ENNReal.ofReal (‖Complex.DiskHardySpace.taylorCoeffCLM p k f‖ * r ^ k) := fun θ ↦ by
          dsimp [term]
          rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
            PolydiscHardyCore.norm_circleChar, one_pow, one_mul, hχ_norm, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        simp_rw [he, lintegral_const, measure_univ, mul_one]
      simp_rw [hpt, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le k))
        (Complex.DiskHardySpace.summable_norm_taylorCoeff_mul_pow f hr.1.le hr.2)]
      exact ENNReal.ofReal_ne_top
    have htsum_eq : (fun θ ↦ χ θ * f ((r : ℂ) * PolydiscHardyCore.circleChar θ)) =
        fun θ ↦ ∑' k : ℕ, term k θ := funext fun θ ↦ by
      rw [← (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f
          (mul_circleChar_mem_ball hr.1.le hr.2 θ)).tsum_eq,
        ← tsum_mul_left]
      congr 1; funext k; dsimp [term]; rw [mul_pow]; ring
    rw [htsum_eq, integral_tsum (f := term) (fun k ↦
      (continuous_const.mul ((PolydiscHardyCore.continuous_circleChar.pow k).mul
        hχ_cont)).aestronglyMeasurable) hsum_enorm]
    have hzero_term : ∀ k : ℕ, ∫ θ, term k θ ∂μ = 0 := fun k ↦ by
      rw [show term k = fun θ ↦ (Complex.DiskHardySpace.taylorCoeffCLM p k f * (r : ℂ) ^ k) *
            (PolydiscHardyCore.circleChar θ ^ k * χ θ) from rfl, integral_const_mul]
      have hortho : ∫ θ, PolydiscHardyCore.circleChar θ ^ k * χ θ ∂μ = 0 := by
        have heq : (fun θ ↦ PolydiscHardyCore.circleChar θ ^ k * χ θ) =
            fun θ ↦ (fourier (T := (1 : ℝ)) ((k : ℤ) - n) θ : ℂ) := funext fun θ ↦ by
          simp only [χ, PolydiscHardyCore.circleChar_pow, sub_eq_add_neg, fourier_add]
        dsimp only [μ]
        rw [heq, PolydiscHardyCore.unitCircleMeasure_def]
        have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((k : ℤ) - n))
        rw [Pi.single_eq_of_ne (by omega)] at hc
        simpa [fourierCoeff, smul_eq_mul] using hc
      rw [hortho, mul_zero]
    simp [hzero_term]
  have hEq : ∫ θ, χ θ * Complex.DiskHardySpace.radialLimit f θ ∂μ = 0 :=
    tendsto_nhds_unique hlim_lhs hlim_zero
  simpa [fourierCoeff, ← PolydiscHardyCore.unitCircleMeasure_def, smul_eq_mul, χ] using hEq

end

end Papers.arxiv_2511_01084
