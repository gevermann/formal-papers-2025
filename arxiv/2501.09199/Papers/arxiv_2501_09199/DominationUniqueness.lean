module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import Papers.arxiv_2501_09199.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.ResolventTransform
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Exterior Potential Domination Uniqueness on `[-1, 1]`

Resolvent-inversion uniqueness for finite Borel measures supported on `deltaSet = [-1, 1]`: if two
equal-mass measures supported on `[-1, 1]` satisfy `logPotential ν z ≤ logPotential μ z` for all
`z : ℂ` with `1 < ‖z‖`, then `μ = ν`.

## Main declarations

* `Papers.arxiv_2501_09199.eq_of_logPotential_le_of_compl_deltaSet`:
  domination uniqueness for equal-mass finite Borel measures supported on `deltaSet`.

## Source correspondence

Potential-theoretic domination principle supporting `\eqref{charact1a}` in Section 2
(`main.tex:234-237`) of `main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

private lemma neg_log_norm_sub_eq_half_log (x y t : ℝ) :
    -Real.log ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ =
      -(1 / 2 : ℝ) * Real.log ((x - t) ^ 2 + y ^ 2) := by
  have hnsq : ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ ^ 2 = (x - t) ^ 2 + y ^ 2 := by
    have hre : (((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)).re = x - t := by simp
    have him : (((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)).im = y := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
  have hlog2 : Real.log ((x - t) ^ 2 + y ^ 2) =
      2 * Real.log ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ := by
    rw [← hnsq, Real.log_pow]
    norm_num
  rw [hlog2]
  ring

private lemma notMem_ofReal_Icc_of_im_pos {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    (x₀ : ℂ) + (y₀ : ℂ) * Complex.I ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  rintro ⟨t, _, heq⟩
  have := congrArg Complex.im heq
  simp at this
  linarith

private lemma hasDerivAt_logPotential_re_compl {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ deltaSetᶜ = 0) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun x : ℝ ↦ logPotential ρ ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).re x₀ := by
  have hρ' : ρ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [deltaSet_def] at hρ
  let F : ℝ → ℝ → ℝ := fun x t ↦ -(1 / 2 : ℝ) * Real.log ((x - t) ^ 2 + y₀ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ (t - x) / ((t - x) ^ 2 + y₀ ^ 2)
  have hF_eq (x : ℝ) : logPotential ρ ((x : ℂ) + (y₀ : ℂ) * Complex.I) = ∫ t : ℝ, F x t ∂ρ := by
    rw [logPotential_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x y₀ t)
  have hint0 : Integrable (fun t : ℝ ↦ F x₀ t) ρ :=
    (integrable_neg_log_norm_sub_of_notMem_Icc hρ'
      (notMem_ofReal_Icc_of_im_pos hy₀)).congr
      (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y₀ t)
  have hbound : ∀ᵐ t : ℝ ∂ρ, ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ y₀⁻¹ := by
    refine Eventually.of_forall fun t x _ ↦ ?_
    have hden_pos : 0 < (t - x) ^ 2 + y₀ ^ 2 := by positivity
    have hle_sum : |t - x| * y₀ ≤ (t - x) ^ 2 + y₀ ^ 2 := by
      have hsq : 0 ≤ (|t - x| - y₀) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (t - x), abs_nonneg (t - x), hy₀]
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |t - x| = |t - x| * y₀ * y₀⁻¹ := by field_simp [hy₀.ne']
      _ ≤ ((t - x) ^ 2 + y₀ ^ 2) * y₀⁻¹ := mul_le_mul_of_nonneg_right hle_sum (by positivity)
      _ = y₀⁻¹ * ((t - x) ^ 2 + y₀ ^ 2) := by ring
  have hdiff : ∀ᵐ t : ℝ ∂ρ, ∀ x ∈ ball x₀ 1, HasDerivAt (F · t) (F' x t) x := by
    refine Eventually.of_forall fun t x _ ↦ ?_
    have hden_pos : 0 < (x - t) ^ 2 + y₀ ^ 2 := by positivity
    have hg := (((hasDerivAt_id x).sub_const t).pow 2).add_const (y₀ ^ 2)
    have hlog := (hg.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))
    refine hlog.congr_deriv ?_
    dsimp only [F', Pi.pow_apply, id_eq]
    rw [show (x - t) ^ 2 + y₀ ^ 2 = (t - x) ^ 2 + y₀ ^ 2 by ring,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    have hden' : (t - x) ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
    field_simp [hden']; ring
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ F' x₀ t) ρ :=
    (Continuous.div (by fun_prop : Continuous fun t : ℝ ↦ t - x₀)
      (by fun_prop : Continuous fun t : ℝ ↦ (t - x₀) ^ 2 + y₀ ^ 2)
      (fun t ↦ by positivity)).aestronglyMeasurable
  have hderiv : HasDerivAt (fun x : ℝ ↦ ∫ t : ℝ, F x t ∂ρ) (∫ t : ℝ, F' x₀ t ∂ρ) x₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ y₀⁻¹) (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (Continuous.aestronglyMeasurable
        (continuous_const.mul (Continuous.log (by fun_prop) fun t ↦ by positivity))))
      hint0 hF'_meas hbound (integrable_const y₀⁻¹) hdiff).2
  have hres_re : (resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).re =
      ∫ t : ℝ, F' x₀ t ∂ρ := by
    let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
    have hint_res : Integrable (resolvent (R := ℝ) z₀) ρ :=
      integrable_resolvent_of_im_ne_zero (by simp [z₀, hy₀.ne'])
    rw [resolventTransform_apply]
    change RCLike.re (∫ t : ℝ, resolvent (R := ℝ) z₀ t ∂ρ) = ∫ t : ℝ, F' x₀ t ∂ρ
    rw [← integral_re hint_res]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hre : (algebraMap ℝ ℂ t - z₀).re = t - x₀ := by simp [z₀]
    have him : (algebraMap ℝ ℂ t - z₀).im = -y₀ := by simp [z₀]
    have hnsq : Complex.normSq (algebraMap ℝ ℂ t - z₀) = (t - x₀) ^ 2 + y₀ ^ 2 := by
      rw [Complex.normSq_apply, hre, him, sq, sq]; ring
    change (resolvent (R := ℝ) z₀ t).re = F' x₀ t
    rw [resolvent, Ring.inverse_eq_inv', Complex.inv_re, hre, hnsq]
  rw [hres_re]
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hF_eq)

private lemma hasDerivAt_logPotential_im_compl {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ deltaSetᶜ = 0) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ logPotential ρ ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (-(resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).im) y₀ := by
  have hρ' : ρ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [deltaSet_def] at hρ
  let G : ℝ → ℝ → ℝ := fun y t ↦ -(1 / 2 : ℝ) * Real.log ((x₀ - t) ^ 2 + y ^ 2)
  let G' : ℝ → ℝ → ℝ := fun y t ↦ -(y / ((t - x₀) ^ 2 + y ^ 2))
  have hG_eq : ∀ y : ℝ, logPotential ρ ((x₀ : ℂ) + (y : ℂ) * Complex.I) = ∫ t : ℝ, G y t ∂ρ := by
    intro y
    rw [logPotential_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y t)
  have hint0 : Integrable (fun t : ℝ ↦ G y₀ t) ρ :=
    (integrable_neg_log_norm_sub_of_notMem_Icc hρ'
      (notMem_ofReal_Icc_of_im_pos hy₀)).congr
      (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y₀ t)
  have hF_meas : ∀ᶠ (y : ℝ) in 𝓝 y₀, AEStronglyMeasurable (G y) ρ := by
    filter_upwards [ball_mem_nhds y₀ (half_pos hy₀)] with y hy
    have hy_pos : 0 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    exact (continuous_const.mul (Continuous.log (by fun_prop)
      fun t ↦ by positivity)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ ∂ρ, ∀ y ∈ ball y₀ (y₀ / 2), ‖G' y t‖ ≤ (y₀ / 2)⁻¹ := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hy_gt : y₀ / 2 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    have hy_pos : 0 < y := (half_pos hy₀).trans hy_gt
    have hden_pos : 0 < (t - x₀) ^ 2 + y ^ 2 := by positivity
    dsimp only [G']
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hy_pos, abs_of_pos hden_pos]
    calc y / ((t - x₀) ^ 2 + y ^ 2)
        ≤ y / y ^ 2 := div_le_div_of_nonneg_left hy_pos.le (sq_pos_of_pos hy_pos)
          (by linarith [sq_nonneg (t - x₀)])
      _ = y⁻¹ := by rw [sq, div_mul_cancel_left₀ hy_pos.ne']
      _ ≤ (y₀ / 2)⁻¹ := inv_anti₀ (half_pos hy₀) hy_gt.le
  have hdiff : ∀ᵐ t : ℝ ∂ρ, ∀ y ∈ ball y₀ (y₀ / 2), HasDerivAt (G · t) (G' y t) y := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hy_pos : 0 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    have hden_pos : 0 < (x₀ - t) ^ 2 + y ^ 2 := by positivity
    have hg := (hasDerivAt_const y ((x₀ - t) ^ 2)).add ((hasDerivAt_id y).pow 2)
    have hlog := (hg.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))
    refine hlog.congr_deriv ?_
    dsimp only [G', Pi.add_apply, Pi.pow_apply, id_eq]
    rw [show (x₀ - t) ^ 2 + y ^ 2 = (t - x₀) ^ 2 + y ^ 2 by ring,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    have hden' : (t - x₀) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden']; ring
  have hG'_meas : AEStronglyMeasurable (fun t : ℝ ↦ G' y₀ t) ρ :=
    (Continuous.neg (Continuous.div continuous_const
      (by fun_prop : Continuous fun t : ℝ ↦ (t - x₀) ^ 2 + y₀ ^ 2)
      (fun t ↦ by positivity))).aestronglyMeasurable
  have hderiv : HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, G y t ∂ρ) (∫ t : ℝ, G' y₀ t ∂ρ) y₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (bound := fun _ ↦ (y₀ / 2)⁻¹) (ball_mem_nhds y₀ (half_pos hy₀)) hF_meas hint0
      hG'_meas hbound (integrable_const (y₀ / 2)⁻¹) hdiff).2
  have hres_im : -(resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).im =
      ∫ t : ℝ, G' y₀ t ∂ρ := by
    rw [im_resolventTransform, ← integral_neg]
    have hre : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I).re = x₀ := by simp
    have him : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I).im = y₀ := by simp
    rw [hre, him]
  rw [hres_im]
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hG_eq)

private lemma harmonicOnNhd_integral_log_one_sub_mul_compl {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ deltaSetᶜ = 0) :
    HarmonicOnNhd (fun w : ℂ ↦ ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ) (ball (0 : ℂ) 1) := by
  have hlow {R : ℝ} (hR : R ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ R) {t : ℝ} (ht : t ∈ deltaSet) :
      1 - R ≤ ‖1 - (t : ℂ) * w‖ ∧ ‖1 - (t : ℂ) * w‖ ≤ 2 := by
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (mem_deltaSet_iff t).1 ht
    have htw : ‖(t : ℂ) * w‖ ≤ R := by
      calc ‖(t : ℂ) * w‖ = ‖(t : ℂ)‖ * ‖w‖ := norm_mul _ _
        _ ≤ 1 * R := mul_le_mul ht1 hw (norm_nonneg w) zero_le_one
        _ = R := one_mul R
    exact ⟨by linarith [norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w), show ‖(1 : ℂ)‖ = 1 by simp],
      by linarith [norm_sub_le (1 : ℂ) ((t : ℂ) * w), show ‖(1 : ℂ)‖ = 1 by simp]⟩
  have hbd_val {R : ℝ} (h1R : 0 < 1 - R) {w : ℂ} (hw : ‖w‖ ≤ R) {t : ℝ} (ht : t ∈ deltaSet) :
      ‖Real.log ‖1 - (t : ℂ) * w‖‖ ≤ max |Real.log (1 - R)| |Real.log 2| := by
    obtain ⟨hl, hu⟩ := hlow (by linarith) hw ht
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.log_le_log h1R hl, neg_abs_le (Real.log (1 - R)),
        le_max_left |Real.log (1 - R)| |Real.log 2|],
      by linarith [Real.log_le_log (h1R.trans_le hl) hu, le_abs_self (Real.log 2),
        le_max_right |Real.log (1 - R)| |Real.log 2|]⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ)
      (ball (0 : ℂ) 1) := by
    intro w₀ hw₀
    rw [mem_ball, dist_zero_right] at hw₀
    let r : ℝ := (1 - ‖w₀‖) / 2
    let R : ℝ := (1 + ‖w₀‖) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hw₀)
    have h1R : 0 < 1 - R := by dsimp [R]; linarith
    let M : ℝ := max |Real.log (1 - R)| |Real.log 2|
    refine (continuousAt_of_dominated (bound := fun _ ↦ M)
      (Eventually.of_forall fun w ↦ (by fun_prop : Measurable fun t : ℝ ↦
        Real.log ‖1 - (t : ℂ) * w‖).aestronglyMeasurable) ?_ (integrable_const M) ?_
      ).continuousWithinAt
    · filter_upwards [closedBall_mem_nhds w₀ hr] with w hw
      filter_upwards [mem_ae_iff.mpr hρ] with t ht
      have hwn : ‖w‖ ≤ R := by
        rw [mem_closedBall, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ R := by dsimp [r, R] at hw ⊢; linarith
      exact hbd_val h1R hwn ht
    · filter_upwards [mem_ae_iff.mpr hρ] with t ht
      obtain ⟨hl, _⟩ := hlow (by linarith) (by dsimp [R]; linarith : ‖w₀‖ ≤ R) ht
      exact (ContinuousAt.norm (by fun_prop) : ContinuousAt
        (fun w : ℂ ↦ ‖1 - (t : ℂ) * w‖) w₀).log (h1R.trans_le hl).ne'
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball hcont fun w₀ hw₀ ↦ ?_
  rw [mem_ball, dist_zero_right] at hw₀
  let r : ℝ := (1 - ‖w₀‖) / 2
  let R : ℝ := (1 + ‖w₀‖) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hw₀)
  have h1R : 0 < 1 - R := by dsimp [R]; linarith
  let M : ℝ := max |Real.log (1 - R)| |Real.log 2|
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with q hq
  have hpos_vol : 0 < volume.real (ball w₀ q) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume w₀ hq.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hpos_vol.ne']
  have hball_R : ∀ w ∈ closedBall w₀ q, ‖w‖ ≤ R := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp [r, R] at hq ⊢; linarith [hq.2]
  have hint_ker (w : ℂ) (hw : ‖w‖ ≤ R) : Integrable (fun t : ℝ ↦ Real.log ‖1 - (t : ℂ) * w‖) ρ := by
    refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
      Real.log ‖1 - (t : ℂ) * w‖).aestronglyMeasurable M ?_
    filter_upwards [mem_ae_iff.mpr hρ] with t ht using hbd_val h1R hw ht
  have : IsFiniteMeasure (volume.restrict (ball w₀ q)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas_prod : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖)
      ((volume.restrict (ball w₀ q)).prod ρ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖).aestronglyMeasurable
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖)
      ((volume.restrict (ball w₀ q)).prod ρ) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hint_ker y (hball_R y (ball_subset_closedBall hy))
    · refine Integrable.of_bound hmeas_prod.norm.integral_prod_right' (M * ρ.real Set.univ) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_y := hint_ker y (hball_R y (ball_subset_closedBall hy))
      calc ∫ t : ℝ, ‖Real.log ‖1 - (t : ℂ) * y‖‖ ∂ρ
          ≤ ∫ _t : ℝ, M ∂ρ := by
            refine integral_mono_ae hint_y.norm (integrable_const M) ?_
            filter_upwards [mem_ae_iff.mpr hρ] with t ht
            exact hbd_val h1R (hball_R y (ball_subset_closedBall hy)) ht
        _ = M * ρ.real Set.univ := by simp [smul_eq_mul, mul_comm]
  calc ∫ y in ball w₀ q, (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * y‖ ∂ρ) ∂volume
      = ∫ t : ℝ, (∫ y in ball w₀ q, Real.log ‖1 - (t : ℂ) * y‖ ∂volume) ∂ρ :=
        integral_integral_swap hint_prod
    _ = ∫ t : ℝ, (volume.real (ball w₀ q) * Real.log ‖1 - (t : ℂ) * w₀‖) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [mem_ae_iff.mpr hρ] with t ht
        have hharm : HarmonicOnNhd (fun y : ℂ ↦ Real.log ‖1 - (t : ℂ) * y‖) (closedBall w₀ q) := by
          intro y hy
          obtain ⟨hl, _⟩ := hlow (by linarith) (hball_R y hy) ht
          have hne : (1 : ℂ) - (t : ℂ) * y ≠ 0 := norm_pos_iff.mp (h1R.trans_le hl)
          exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hne
        have havg := hharm.setAverage_ball_eq hq.1 (μ := volume)
        rw [setAverage_eq, smul_eq_mul] at havg
        exact (inv_mul_eq_iff_eq_mul₀ hpos_vol.ne').mp havg
    _ = volume.real (ball w₀ q) * ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w₀‖ ∂ρ :=
        integral_const_mul _ _

/-- **Exterior potential domination uniqueness**: if `μ, ν` are finite Borel measures supported
on `deltaSet = [-1, 1]` with `μ univ = ν univ` and `logPotential ν z ≤ logPotential μ z` for all
`1 < ‖z‖`, then `μ = ν`. -/
theorem eq_of_logPotential_le_of_compl_deltaSet {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hle : ∀ z : ℂ, 1 < ‖z‖ → logPotential ν z ≤ logPotential μ z) :
    μ = ν := by
  let v : ℂ → ℝ := fun w ↦
    (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂μ) - (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ν)
  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) 1) :=
    (harmonicOnNhd_integral_log_one_sub_mul_compl hμ).sub
      (harmonicOnNhd_integral_log_one_sub_mul_compl hν)
  have hv0 : v 0 = 0 := by simp [v]
  have hmass_real : μ.real Set.univ = ν.real Set.univ := by simp [measureReal_def, hmass]
  have hv_inv {w : ℂ} (hw_ball : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
      v w = logPotential ν w⁻¹ - logPotential μ w⁻¹ := by
    rw [mem_ball, dist_zero_right] at hw_ball
    have hsplit (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ deltaSetᶜ = 0) :
        ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ =
          ρ.real Set.univ * Real.log ‖w‖ - logPotential ρ w⁻¹ := by
      have hρ' : ρ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [deltaSet_def] at hρ
      have hwinv_gt : 1 < ‖w⁻¹‖ := by
        rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr hw0) |>.mpr hw_ball
      have hnot : w⁻¹ ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
        rintro ⟨t, ht, heq⟩
        have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
        rw [← heq] at hwinv_gt; linarith
      have hneg_eq : -logPotential ρ w⁻¹ = ∫ t : ℝ, Real.log ‖w⁻¹ - (t : ℂ)‖ ∂ρ := by
        rw [logPotential_def, ← integral_neg]; simp_rw [neg_neg]
      have hae : (fun t : ℝ ↦ Real.log ‖1 - (t : ℂ) * w‖) =ᵐ[ρ]
          fun t : ℝ ↦ Real.log ‖w‖ + Real.log ‖w⁻¹ - (t : ℂ)‖ := by
        filter_upwards [mem_ae_iff.mpr hρ] with t ht
        have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (mem_deltaSet_iff t).1 ht
        have hne_w : w⁻¹ - (t : ℂ) ≠ 0 := fun h ↦ by
          have : ‖w⁻¹‖ = ‖(t : ℂ)‖ := congrArg norm (sub_eq_zero.mp h)
          linarith
        have hfac : (1 : ℂ) - (t : ℂ) * w = w * (w⁻¹ - (t : ℂ)) := by
          rw [mul_sub, mul_inv_cancel₀ hw0, mul_comm (t : ℂ) w]
        rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hw0) (norm_ne_zero_iff.mpr hne_w)]
      have hint_w : Integrable (fun _ : ℝ ↦ Real.log ‖w‖) ρ := integrable_const _
      have hint_ker : Integrable (fun t : ℝ ↦ Real.log ‖w⁻¹ - (t : ℂ)‖) ρ :=
        (integrable_neg_log_norm_sub_of_notMem_Icc hρ' hnot).neg.congr
          (Eventually.of_forall fun _ ↦ neg_neg _)
      rw [integral_congr_ae hae, integral_add hint_w hint_ker, integral_const, smul_eq_mul,
        ← hneg_eq]
      ring
    rw [show v w = (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂μ) -
        (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ν) from rfl, hsplit μ hμ, hsplit ν hν, hmass_real]
    ring
  have hv_max : IsMaxOn v (ball (0 : ℂ) 1) 0 := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    rw [hv0]
    by_cases hw0 : w = 0
    · rw [hw0, hv0]
    · rw [hv_inv hw hw0, sub_nonpos]
      apply hle
      rw [mem_ball, dist_zero_right] at hw
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
  have hv_zero : EqOn v (Function.const ℂ (v 0)) (ball (0 : ℂ) 1) :=
    TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball
      (mem_ball_self zero_lt_one) (convex_ball 0 1).isPreconnected hv_harm hv_max
  have hu_ball : ∀ z ∈ ball ((2 : ℂ) * Complex.I) (1 / 2),
      logPotential ν z - logPotential μ z = 0 := by
    intro z hz
    have hz_ball : ‖z - 2 * Complex.I‖ < 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have hzn : (3 / 2 : ℝ) < ‖z‖ := by
      have htri : ‖(2 : ℂ) * Complex.I‖ - ‖z - 2 * Complex.I‖ ≤ ‖z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le ((2 : ℂ) * Complex.I) (2 * Complex.I - z)
      have h2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
      linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv_ball : z⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_inv]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have h := hv_zero hinv_ball
    rw [hv0, Function.const_apply, hv_inv hinv_ball (inv_ne_zero hz0), inv_inv] at h
    exact h
  have hres_ball : ∀ z ∈ ball ((2 : ℂ) * Complex.I) (1 / 2),
      resolventTransform ν z = resolventTransform μ z := by
    intro z hz
    have hz_ball : ‖z - 2 * Complex.I‖ < 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have hzim : 0 < z.im := by
      have him : |(z - 2 * Complex.I).im| ≤ ‖z - 2 * Complex.I‖ := Complex.abs_im_le_norm _
      have him' : |z.im - 2| ≤ ‖z - 2 * Complex.I‖ := by simpa using him
      linarith [(abs_le.mp (him'.trans hz_ball.le)).1]
    have hz_re_im : (z.re : ℂ) + (z.im : ℂ) * Complex.I ∈ ball ((2 : ℂ) * Complex.I) (1 / 2) := by
      rwa [Complex.re_add_im]
    have hre_ev : (fun x : ℝ ↦ logPotential ν ((x : ℂ) + (z.im : ℂ) * Complex.I) -
        logPotential μ ((x : ℂ) + (z.im : ℂ) * Complex.I)) =ᶠ[𝓝 z.re] 0 := by
      have hcont_line : Continuous (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * Complex.I) := by fun_prop
      have hpre := hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz_re_im)
      filter_upwards [hpre] with x hx
      exact hu_ball _ hx
    have hre_deriv0 : HasDerivAt (fun x : ℝ ↦
        logPotential ν ((x : ℂ) + (z.im : ℂ) * Complex.I) -
          logPotential μ ((x : ℂ) + (z.im : ℂ) * Complex.I)) 0 z.re :=
      (hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq hre_ev
    have hre_deriv := (hasDerivAt_logPotential_re_compl (x₀ := z.re) hν hzim).sub
      (hasDerivAt_logPotential_re_compl (x₀ := z.re) hμ hzim)
    have hre_eq : (resolventTransform ν z).re = (resolventTransform μ z).re := by
      have hd := hre_deriv.unique hre_deriv0
      rw [Complex.re_add_im] at hd
      linarith
    have him_ev : (fun y : ℝ ↦ logPotential ν ((z.re : ℂ) + (y : ℂ) * Complex.I) -
        logPotential μ ((z.re : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝 z.im] 0 := by
      have hcont_line : Continuous (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      have hpre := hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz_re_im)
      filter_upwards [hpre] with y hy
      exact hu_ball _ hy
    have him_deriv0 : HasDerivAt (fun y : ℝ ↦
        logPotential ν ((z.re : ℂ) + (y : ℂ) * Complex.I) -
          logPotential μ ((z.re : ℂ) + (y : ℂ) * Complex.I)) 0 z.im :=
      (hasDerivAt_const z.im (0 : ℝ)).congr_of_eventuallyEq him_ev
    have him_deriv := (hasDerivAt_logPotential_im_compl (x₀ := z.re) (y₀ := z.im) hν hzim).sub
      (hasDerivAt_logPotential_im_compl (x₀ := z.re) (y₀ := z.im) hμ hzim)
    have him_eq : (resolventTransform ν z).im = (resolventTransform μ z).im := by
      have hd := him_deriv.unique him_deriv0
      rw [Complex.re_add_im] at hd
      linarith
    exact Complex.ext hre_eq him_eq
  let UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hUHP_conn : IsPreconnected UHP := (convex_halfSpace_im_gt 0).isPreconnected
  have han_ρ (ρ : Measure ℝ) [IsFiniteMeasure ρ] : AnalyticOnNhd ℂ (resolventTransform ρ) UHP := by
    refine (isOpen_lt continuous_const Complex.continuous_im).analyticOn_iff_analyticOnNhd.mp
      (analyticOn_resolventTransform.mono ?_)
    rintro z hz ⟨t, _, heq⟩
    have : z.im = 0 := by rw [← heq]; simp
    exact hz.ne' this
  have hev_eq : resolventTransform ν =ᶠ[𝓝 ((2 : ℂ) * Complex.I)] resolventTransform μ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball ((2 : ℂ) * Complex.I) (1 / 2), ball_mem_nhds _ (by norm_num), hres_ball⟩
  have heq_on := (han_ρ ν).eqOn_of_preconnected_of_eventuallyEq (han_ρ μ) hUHP_conn
    (by simp [UHP]) hev_eq
  exact Measure.ext_of_resolventTransform fun z hz ↦ (heq_on hz).symm

end Papers.arxiv_2501_09199
