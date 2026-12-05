module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15435.MainTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Intended-Domain Non-Vacuity Witness and Certificate Non-Necessity

This module constructs concrete non-degenerate `D = 2`, `d = 1` fixed-VAE instances establishing
both the non-necessity remark in Corollary 2 and joint
intended-domain satisfiability of all hypotheses of Theorem 1 and Corollary 1 from Luo Long,
Coralia Cartis, and Paz Fink Shustin,
*Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization* (`arXiv:2510.15435`).

## Main declarations

* `exists_representationGap_eq_zero_with_cert_pos`: concrete `D = 2`, `d = 1` fixed-VAE setup
  satisfying all conditions of Assumption 1 with `Δ_rep = 0` while both `δ_M > 0` and
  `ε_N^{cert} > 0` for every certificate sample.
* `exists_fixed_representation_bovae_witness`: concrete `D = 2`, `d = 1` fixed-VAE setup with
  unconstrained `Ω = ℝ²`, compact `X = closedBall 0 1`, continuous non-atomic population measure
  `μ` on the 1D submanifold `M = [-1/2, 1/2] × {0} ⊆ X`, nonconstant radially symmetric objective
  `f`, nonconstant 1-Lipschitz decoder `r`, nonconstant 1-Lipschitz diagonal Gaussian encoder,
  nonzero Matérn-$5/2$ RKHS latent objective `g`, and genuine fixed-prior EI trajectory jointly
  satisfying all hypotheses of `fixed_representation_bovae` and `fixed_representation_asymptote`.

## Source correspondence

* Section 3.2:
  `exists_representationGap_eq_zero_with_cert_pos`.
* Section 3.2:
  `exists_fixed_representation_bovae_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_15435

section IntendedDomainWitness

private noncomputable def maternProfileNeg (u : ℝ) : ℝ :=
  -(Real.exp (-u) * (1 + u + u ^ 2 / 3))

private lemma hasDerivAt_maternProfileNeg (u : ℝ) :
    HasDerivAt maternProfileNeg ((u / 3) * (1 + u) * Real.exp (-u)) u := by
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).fun_neg.exp
  have hpoly : HasDerivAt (fun v : ℝ ↦ 1 + v + v ^ 2 / 3) (1 + 2 * u / 3) u := by
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 3) (2 * u / 3) u := by
      simpa using (hasDerivAt_pow 2 u).div_const 3
    simpa using ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).fun_add hsq
  exact (hexp.fun_mul hpoly).neg.congr_deriv (by ring)

private lemma maternProfileNeg_deriv_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (u / 3) * (1 + u) * Real.exp (-u) := by
  positivity

private lemma maternProfileNeg_deriv_le_two {u : ℝ} (hu : 0 ≤ u) :
    (u / 3) * (1 + u) * Real.exp (-u) ≤ 2 := by
  have hhalf : 1 + u / 2 ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  have hsq : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have h1 : (1 + u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhalf 2
    have h2 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith
  have hpoly : (u / 3) * (1 + u) ≤ 2 * (1 + u / 2) ^ 2 := by nlinarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hmul : (u / 3) * (1 + u) ≤ 2 * Real.exp u := hpoly.trans (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  exact hmul

private lemma strictMonoOn_maternProfileNeg : StrictMonoOn maternProfileNeg (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_maternProfileNeg u).continuousAt).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hasDerivAt_maternProfileNeg u).deriv]
    have hu' : 0 < u := hu
    positivity

private lemma abs_maternProfileNeg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |maternProfileNeg u - maternProfileNeg v| ≤ 2 * |u - v| := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope maternProfileNeg
      (fun t ↦ (t / 3) * (1 + t) * Real.exp (-t)) hlt
      (fun t _ ↦ (hasDerivAt_maternProfileNeg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_maternProfileNeg t)
    have hdiff : maternProfileNeg v - maternProfileNeg u =
        ((c / 3) * (1 + c) * Real.exp (-c)) * (v - u) :=
      ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
    have hc_nn : 0 ≤ c := hu.trans hc.1.le
    rw [abs_sub_comm, hdiff, abs_mul, abs_of_nonneg (maternProfileNeg_deriv_nonneg hc_nn),
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (maternProfileNeg_deriv_le_two hc_nn) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope maternProfileNeg
      (fun t ↦ (t / 3) * (1 + t) * Real.exp (-t)) hgt
      (fun t _ ↦ (hasDerivAt_maternProfileNeg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_maternProfileNeg t)
    have hdiff : maternProfileNeg u - maternProfileNeg v =
        ((c / 3) * (1 + c) * Real.exp (-c)) * (u - v) :=
      ((eq_div_iff (sub_pos.mpr hgt).ne').mp hslope).symm
    have hc_nn : 0 ≤ c := hv.trans hc.1.le
    rw [hdiff, abs_mul, abs_of_nonneg (maternProfileNeg_deriv_nonneg hc_nn)]
    exact mul_le_mul_of_nonneg_right (maternProfileNeg_deriv_le_two hc_nn) (abs_nonneg _)

private noncomputable def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  maternProfileNeg (√5 * ‖x‖)

private lemma witnessObj_zero : witnessObj 0 = -1 := by
  simp [witnessObj, maternProfileNeg]

private lemma witnessObj_gt_neg_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    -1 < witnessObj x := by
  rw [← witnessObj_zero]
  have hpos : 0 < √5 * ‖x‖ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr hx)
  dsimp only [witnessObj]
  rw [norm_zero, mul_zero]
  exact strictMonoOn_maternProfileNeg Set.self_mem_Ici hpos.le hpos

private lemma lipschitzWith_witnessObj : LipschitzWith 5 witnessObj := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : |witnessObj x - witnessObj y| ≤ 2 * |√5 * ‖x‖ - √5 * ‖y‖| :=
    abs_maternProfileNeg_sub_le (by positivity) (by positivity)
  have h2 : |√5 * ‖x‖ - √5 * ‖y‖| = √5 * |‖x‖ - ‖y‖| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 5)]
  have h3 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h4 : 2 * √5 ≤ (5 : ℝ) := by
    have hsq : (2 * √5) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  calc
    |witnessObj x - witnessObj y|
        ≤ 2 * (√5 * |‖x‖ - ‖y‖|) := h2 ▸ h1
    _ ≤ 2 * (√5 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 5)) (by norm_num)
    _ = (2 * √5) * ‖x - y‖ := by ring
    _ ≤ (5 : NNReal) * ‖x - y‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

private noncomputable def witnessDecoder (z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-1 : ℝ) (min 1 (z 0)), 0]

private lemma witnessDecoder_mem_unitBall (z : EuclideanSpace ℝ (Fin 1)) :
    witnessDecoder z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : |max (-1 : ℝ) (min 1 (z 0))| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hsq : ‖witnessDecoder z‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [witnessDecoder, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_pow two_ne_zero, add_zero]
    nlinarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
  nlinarith [norm_nonneg (witnessDecoder z)]

private lemma clamp_sub_le (a b : ℝ) :
    max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b) ≤ |a - b| := by
  have hab : a - b ≤ |a - b| := le_abs_self _
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  have hmin : min 1 a ≤ min 1 b + |a - b| := by
    rcases le_total 1 b with h1b | hb1
    · rw [min_eq_left h1b]
      linarith [min_le_left (1 : ℝ) a]
    · rw [min_eq_right hb1]
      linarith [min_le_right (1 : ℝ) a]
  have hmax : max (-1 : ℝ) (min 1 a) ≤ max (-1 : ℝ) (min 1 b) + |a - b| :=
    max_le (by linarith [le_max_left (-1 : ℝ) (min 1 b)])
      (by linarith [le_max_right (-1 : ℝ) (min 1 b)])
  linarith

private lemma lipschitzWith_witnessDecoder : LipschitzWith 1 witnessDecoder := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hclamp : |max (-1 : ℝ) (min 1 (z 0)) - max (-1 : ℝ) (min 1 (w 0))| ≤ |z 0 - w 0| := by
    rw [abs_le]
    refine ⟨?_, clamp_sub_le (z 0) (w 0)⟩
    have hrev := clamp_sub_le (w 0) (z 0)
    rw [abs_sub_comm] at hrev
    linarith
  have hnorm_lhs : ‖witnessDecoder z - witnessDecoder w‖ =
      |max (-1 : ℝ) (min 1 (z 0)) - max (-1 : ℝ) (min 1 (w 0))| := by
    have hsq : ‖witnessDecoder z - witnessDecoder w‖ ^ 2 =
        |max (-1 : ℝ) (min 1 (z 0)) - max (-1 : ℝ) (min 1 (w 0))| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [witnessDecoder]
    nlinarith [norm_nonneg (witnessDecoder z - witnessDecoder w),
      abs_nonneg (max (-1 : ℝ) (min 1 (z 0)) - max (-1 : ℝ) (min 1 (w 0)))]
  have hnorm_rhs : ‖z - w‖ = |z 0 - w 0| := by
    have hsq : ‖z - w‖ ^ 2 = |z 0 - w 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    nlinarith [norm_nonneg (z - w), abs_nonneg (z 0 - w 0)]
  rw [hnorm_lhs, hnorm_rhs]
  exact hclamp

private noncomputable def witnessEncMean (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0)

private noncomputable def witnessEncStd (_x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma witnessEnc_lip (x y : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (‖witnessEncMean x - witnessEncMean y‖ ^ 2 +
        ‖witnessEncStd x - witnessEncStd y‖ ^ 2) ≤ 1 * ‖x - y‖ := by
  have hs : ‖witnessEncStd x - witnessEncStd y‖ = 0 := by simp [witnessEncStd]
  rw [hs, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _), one_mul]
  have hsq : ‖witnessEncMean x - witnessEncMean y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [witnessEncMean, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1 - y 1)]
  nlinarith [norm_nonneg (witnessEncMean x - witnessEncMean y), norm_nonneg (x - y)]

private noncomputable def witnessSegmentMap (y₀ : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, y₀]

private lemma continuous_witnessSegmentMap (y₀ : ℝ) : Continuous (witnessSegmentMap y₀) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_const

private noncomputable def witnessMeasure (y₀ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).map (witnessSegmentMap y₀)

private lemma isProbabilityMeasure_witnessMeasure (y₀ : ℝ) :
    IsProbabilityMeasure (witnessMeasure y₀) := by
  refine ⟨?_⟩
  rw [witnessMeasure, Measure.map_apply (continuous_witnessSegmentMap y₀).measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma witnessMeasure_compl_eq_zero (y₀ : ℝ) :
    witnessMeasure y₀ (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ = 0 := by
  have hclosed : IsClosed (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (isCompact_Icc.image (continuous_witnessSegmentMap y₀)).isClosed
  rw [witnessMeasure, Measure.map_apply (continuous_witnessSegmentMap y₀).measurable
    hclosed.isOpen_compl.measurableSet,
    Measure.restrict_apply ((continuous_witnessSegmentMap y₀).measurable
      hclosed.isOpen_compl.measurableSet)]
  have hempty : witnessSegmentMap y₀ ⁻¹'
      (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ ∩
      Set.Icc (-1 / 2 : ℝ) (1 / 2) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hnot ht
    exact hnot ⟨t, ht, rfl⟩
  rw [hempty, measure_empty]

private lemma witnessMeasure_local_mass (y₀ : ℝ) :
    ∀ x ∈ witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ∀ ρ ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ENNReal.ofReal (1 * ρ ^ (1 : ℝ)) ≤
          witnessMeasure y₀ (Metric.ball x ρ ∩
            (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
  rintro _ ⟨t, ht, rfl⟩ ρ ⟨hρpos, hρle⟩
  have hclosed : IsClosed (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (isCompact_Icc.image (continuous_witnessSegmentMap y₀)).isClosed
  have hmeas_set : MeasurableSet (Metric.ball (witnessSegmentMap y₀ t) ρ ∩
      (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    Metric.isOpen_ball.measurableSet.inter hclosed.measurableSet
  rw [witnessMeasure, Measure.map_apply (continuous_witnessSegmentMap y₀).measurable hmeas_set,
    Measure.restrict_apply ((continuous_witnessSegmentMap y₀).measurable hmeas_set)]
  have hdist : ∀ s : ℝ, dist (witnessSegmentMap y₀ s) (witnessSegmentMap y₀ t) = |s - t| := by
    intro s
    rw [dist_eq_norm]
    have hsq : ‖witnessSegmentMap y₀ s - witnessSegmentMap y₀ t‖ ^ 2 = |s - t| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [witnessSegmentMap]
    nlinarith [norm_nonneg (witnessSegmentMap y₀ s - witnessSegmentMap y₀ t), abs_nonneg (s - t)]
  rw [one_mul, Real.rpow_one]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hsub : Set.Ico t (t + ρ) ⊆
        witnessSegmentMap y₀ ⁻¹' (Metric.ball (witnessSegmentMap y₀ t) ρ ∩
          (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))) ∩
        Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨ht.1.trans hs.1, by linarith [hs.2]⟩
      refine ⟨⟨?_, ⟨s, hsIcc, rfl⟩⟩, hsIcc⟩
      rw [Metric.mem_ball, hdist, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    calc
      ENNReal.ofReal ρ = volume (Set.Ico t (t + ρ)) := by rw [Real.volume_Ico]; simp
      _ ≤ volume _ := measure_mono hsub
  · have hsub : Set.Ioc (t - ρ) t ⊆
        witnessSegmentMap y₀ ⁻¹' (Metric.ball (witnessSegmentMap y₀ t) ρ ∩
          (witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))) ∩
        Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hs.1], hs.2.trans ht.2⟩
      refine ⟨⟨?_, ⟨s, hsIcc, rfl⟩⟩, hsIcc⟩
      rw [Metric.mem_ball, hdist, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [hs.1]
    calc
      ENNReal.ofReal ρ = volume (Set.Ioc (t - ρ) t) := by rw [Real.volume_Ioc]; simp
      _ ≤ volume _ := measure_mono hsub

private lemma witness_latent_mass_pos :
    ∃ β₀ > 0, ∀ y₀ : ℝ, ∀ x ∈ witnessSegmentMap y₀ '' Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ENNReal.ofReal β₀ ≤
        diagGaussian (witnessEncMean x) (witnessEncStd x)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  set β₀ : ℝ := (gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Icc (-1 / 2 : ℝ) (1 / 2))).toReal
  have hβ₀_pos : 0 < β₀ := by
    have hvol_ne : (volume : Measure ℝ) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≠ 0 := by
      rw [Real.volume_Icc]
      norm_num
    have hgauss_ne : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≠ 0 := by
      intro h0
      exact hvol_ne (gaussianReal_absolutelyContinuous' (0 : ℝ) one_ne_zero h0)
    exact ENNReal.toReal_pos hgauss_ne (measure_ne_top _ _)
  refine ⟨β₀, hβ₀_pos, ?_⟩
  rintro y₀ _ ⟨t, ht, rfl⟩
  have hpre : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' Set.Icc (-1 : ℝ) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z‖ = |z 0| := by
      have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp
      nlinarith [norm_nonneg z, abs_nonneg (z 0)]
    rw [hnorm, abs_le]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := witnessEncMean (witnessSegmentMap y₀ t))
    (posSemidef_diagCovMatrix (witnessEncStd (witnessSegmentMap y₀ t))) (i := (0 : Fin 1))
  have hmeas_eq :
      diagGaussian (witnessEncMean (witnessSegmentMap y₀ t))
          (witnessEncStd (witnessSegmentMap y₀ t))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) =
        gaussianReal t (1 : ℝ≥0) (Set.Icc (-1 : ℝ) 1) := by
    rw [diagGaussian_def, ← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    simp [witnessEncMean, witnessEncStd, witnessSegmentMap]
  rw [hmeas_eq]
  have hshift : gaussianReal t (1 : ℝ≥0) = (gaussianReal 0 (1 : ℝ≥0)).map (· + t) := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) t).symm
  rw [hshift, Measure.map_apply (measurable_add_const t) measurableSet_Icc]
  have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ (· + t) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    exact ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩
  calc
    ENNReal.ofReal β₀ = gaussianReal 0 (1 : ℝ≥0) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ ≤ gaussianReal 0 (1 : ℝ≥0) ((· + t) ⁻¹' Set.Icc (-1 : ℝ) 1) := measure_mono hsub

private lemma avgToUniformInf_pos_of_pos {K_u c_μ ρ₀ ε : ℝ}
    (hKu : 0 < K_u) (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) :
    0 < avgToUniformInf K_u c_μ 1 ρ₀ ε := by
  set c : ℝ := 2 * Real.sqrt (K_u * ε / c_μ)
  have hc_pos : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))
  refine hc_pos.trans_le (le_avgToUniformInf hρ₀ fun ρ hρ ↦ ?_)
  have hρpos : 0 < ρ := hρ.1
  rw [Real.rpow_one]
  have hsq : 0 ≤ (Real.sqrt (K_u * ρ) - Real.sqrt (ε / (c_μ * ρ))) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (K_u * ρ) * Real.sqrt (ε / (c_μ * ρ)) =
      Real.sqrt (K_u * ε / c_μ) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hρpos.ne', hc.ne']
  have ha : (Real.sqrt (K_u * ρ)) ^ 2 = K_u * ρ := Real.sq_sqrt (by positivity)
  have hb : (Real.sqrt (ε / (c_μ * ρ))) ^ 2 = ε / (c_μ * ρ) := Real.sq_sqrt (by positivity)
  nlinarith

/-- Non-necessity of vanishing certificate terms in Corollary 2 (`cor:fixed-exact-representation`):
there exists a non-degenerate fixed-VAE instance (`D = 2`, `d = 1`) satisfying all conditions of
Assumption 1 whose representation gap vanishes (`Δ_rep = 0`), yet both the support distance `δ_M`
and the uniform reconstruction certificate `ε_N^{cert}` are strictly positive for every sample. -/
theorem exists_representationGap_eq_zero_with_cert_pos :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (X M : Set (EuclideanSpace ℝ (Fin 2)))
      (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (m s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (R₀ : Set (EuclideanSpace ℝ (Fin 1)))
      (L_f K_θ : NNReal) (K_φ c_μ m_dim ρ₀ β₀ lam η : ℝ),
      IsProbabilityMeasure μ ∧
      IsCompact X ∧ X.Nonempty ∧ LipschitzOnWith L_f f X ∧
      μ Mᶜ = 0 ∧ M ⊆ X ∧ IsCompact M ∧ M.Nonempty ∧
      LipschitzWith K_θ r ∧ (∀ z, r z ∈ X) ∧
      (∀ x j, 0 < s x j) ∧ 0 ≤ K_φ ∧
      (∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖) ∧
      0 < c_μ ∧ 0 < m_dim ∧ 0 < ρ₀ ∧
      (∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
        ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M)) ∧
      IsCompact R₀ ∧ (interior R₀).Nonempty ∧ 0 < β₀ ∧
      (∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀) ∧
      0 < lam ∧ 0 < η ∧ η < 1 ∧
      representationGap f X r R₀ = 0 ∧
      0 < setDist M (ambientMinimizers f X) ∧
      ∀ (X_sample : Fin 1 → EuclideanSpace ℝ (Fin 2)),
        0 < uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀
          (truncPacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η X_sample) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_mass⟩ := witness_latent_mass_pos
  set X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set M : Set (EuclideanSpace ℝ (Fin 2)) :=
    witnessSegmentMap (1 / 2) '' Set.Icc (-1 / 2 : ℝ) (1 / 2)
  set R₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hMX : M ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖witnessSegmentMap (1 / 2) t‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [witnessSegmentMap, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (witnessSegmentMap (1 / 2) t)]
  have hM_comp : IsCompact M := isCompact_Icc.image (continuous_witnessSegmentMap (1 / 2))
  have hM_ne : M.Nonempty := ⟨witnessSegmentMap (1 / 2) 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hR₀_comp : IsCompact R₀ := isCompact_closedBall 0 1
  have hR₀_int : (interior R₀).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hinfX : ambientInfimum witnessObj X = -1 := by
    refine le_antisymm ?_ ?_
    · rw [← witnessObj_zero]
      exact ambientInfimum_le
        (hX_comp.image_of_continuousOn lipschitzWith_witnessObj.continuous.continuousOn).bddBelow
        (Metric.mem_closedBall_self zero_le_one)
    · refine le_ambientInfimum hX_ne fun x _ ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · exact witnessObj_zero.ge
      · exact (witnessObj_gt_neg_one hx).le
  have hrep_zero : representationGap witnessObj X witnessDecoder R₀ = 0 := by
    rw [representationGap_def, hinfX]
    have hlat : latentInfimum witnessObj witnessDecoder R₀ = -1 := by
      refine le_antisymm ?_ ?_
      · have h0 : witnessObj (witnessDecoder 0) = -1 := by
          have hd0 : witnessDecoder 0 = 0 := by
            ext i
            fin_cases i <;> simp [witnessDecoder]
          rw [hd0, witnessObj_zero]
        rw [← h0]
        refine latentInfimum_le ?_ (Metric.mem_closedBall_self zero_le_one)
        exact bddBelow_latentObjective_image (fun z _ ↦ witnessDecoder_mem_unitBall z)
          (hX_comp.image_of_continuousOn lipschitzWith_witnessObj.continuous.continuousOn).bddBelow
      · refine le_latentInfimum (hR₀_int.mono interior_subset) fun z _ ↦ ?_
        rcases eq_or_ne (witnessDecoder z) 0 with h0 | hne
        · rw [h0, witnessObj_zero]
        · exact (witnessObj_gt_neg_one hne).le
    linarith
  have hminX : ambientMinimizers witnessObj X = {0} := by
    ext x
    simp only [mem_ambientMinimizers_iff, Set.mem_singleton_iff, hinfX]
    constructor
    · rintro ⟨_, hx⟩
      by_contra hne
      linarith [witnessObj_gt_neg_one hne]
    · rintro rfl
      exact ⟨Metric.mem_closedBall_self zero_le_one, witnessObj_zero⟩
  have hδ_pos : 0 < setDist M (ambientMinimizers witnessObj X) := by
    rw [hminX]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (le_setDist hM_ne (Set.singleton_nonempty 0) ?_)
    rintro _ ⟨t, _, rfl⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, dist_zero_right]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖witnessSegmentMap (1 / 2) t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [witnessSegmentMap, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg (witnessSegmentMap (1 / 2) t)]
  have hdiam_pos : 0 < Metric.diam X := by
    have hx1 : WithLp.toLp 2 ![1, (0 : ℝ)] ∈ X := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))]
    have hdist1 : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, (0 : ℝ)]) = 1 := by
      rw [dist_zero_left]
      have hsq : ‖(WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))]
    exact zero_lt_one.trans_le
      (hdist1 ▸ Metric.dist_le_diam_of_mem hX_comp.isBounded
        (Metric.mem_closedBall_self zero_le_one) hx1)
  refine ⟨witnessObj, X, M, witnessDecoder, witnessEncMean, witnessEncStd,
    witnessMeasure (1 / 2), R₀, 5, 1, 1, 1, 1, 1 / 2, β₀, 1, 1 / 2,
    isProbabilityMeasure_witnessMeasure (1 / 2), hX_comp, hX_ne,
    lipschitzWith_witnessObj.lipschitzOnWith,
    witnessMeasure_compl_eq_zero (1 / 2), hMX, hM_comp, hM_ne,
    lipschitzWith_witnessDecoder, witnessDecoder_mem_unitBall,
    fun _ _ ↦ zero_lt_one, zero_le_one, witnessEnc_lip,
    zero_lt_one, zero_lt_one, by norm_num, witnessMeasure_local_mass (1 / 2),
    hR₀_comp, hR₀_int, hβ₀_pos, hβ₀_mass (1 / 2), zero_lt_one, by norm_num, by norm_num,
    hrep_zero, hδ_pos, fun X_sample ↦ ?_⟩
  have hpb_pos : 0 < pacBayesBound witnessDecoder witnessEncMean witnessEncStd
      (Metric.diam X) 1 (1 : NNReal) 1 (1 / 2) X_sample := by
    rw [pacBayesBound_def]
    have hemp : 0 ≤ empReconLoss witnessDecoder witnessEncMean witnessEncStd X_sample :=
      empReconLoss_nonneg _ _ _ _
    have hkl : 0 ≤ ∑ i : Fin 1,
        (InformationTheory.klDiv
          (diagGaussian (witnessEncMean (X_sample i)) (witnessEncStd (X_sample i)))
          (stdGaussianPrior 1)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hlog : 0 < Real.log ((1 / 2 : ℝ)⁻¹) := Real.log_pos (by norm_num)
    have hterm : 0 ≤ (1 : ℝ) * 1 * ((1 : NNReal) : ℝ) * Metric.diam X := by positivity
    have hquad : 0 ≤ (1 : ℝ) ^ 2 * (Metric.diam X) ^ 2 / (8 * ((1 : ℕ) : ℝ)) := by positivity
    simp only [inv_one, one_mul]
    linarith
  have htrunc_pos : 0 < truncPacBayesBound witnessDecoder witnessEncMean witnessEncStd
      (Metric.diam X) 1 (1 : NNReal) 1 (1 / 2) X_sample := by
    rw [truncPacBayesBound_def]
    exact lt_min hdiam_pos hpb_pos
  rw [uniformReconCert_def]
  exact lt_min hdiam_pos (mul_pos (inv_pos.mpr hβ₀_pos)
    (avgToUniformInf_pos_of_pos (by norm_num) zero_lt_one (by norm_num) htrunc_pos))

/-- Concrete intended-domain joint non-vacuity witness for `fixed_representation_bovae` and
`fixed_representation_asymptote` with ambient dimension `D = 2`, latent dimension `d = 1`,
unconstrained domain `Ω = ℝ²`, compact search box `X = closedBall 0 1`, continuous non-atomic
population measure `μ` supported on the 1D submanifold `M = [-1/2, 1/2] × {0} ⊆ X`, nonconstant
radially symmetric objective `f`, nonconstant 1-Lipschitz decoder `r`, nonconstant 1-Lipschitz
diagonal Gaussian encoder `(m, s)`, nonzero RKHS latent objective `g ∈ MaternFiveHalvesRKHS R₀ 1`,
and a genuine fixed-prior Matérn-$5/2$ EI trajectory. -/
theorem exists_fixed_representation_bovae_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Ω X M : Set (EuclideanSpace ℝ (Fin 2)))
      (r : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (m s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (R₀ : Set (EuclideanSpace ℝ (Fin 1)))
      (L_f K_θ : NNReal) (K_φ c_μ m_dim ρ₀ β₀ lam η : ℝ)
      (ℓ : Fin 1 → ℝ) (g : MaternFiveHalvesRKHS R₀ ℓ)
      (z : Unit → ℕ → ↥R₀),
      IsProbabilityMeasure μ ∧
      X ⊆ Ω ∧ IsCompact X ∧ X.Nonempty ∧ Ω.Nonempty ∧
      BddBelow (f '' X) ∧ BddBelow (f '' Ω) ∧ LipschitzOnWith L_f f X ∧
      domainRestrictionGap f Ω X = 0 ∧
      μ Mᶜ = 0 ∧ M ⊆ X ∧ IsCompact M ∧ M.Nonempty ∧
      LipschitzWith K_θ r ∧ (∀ w, r w ∈ X) ∧
      (∀ x j, 0 < s x j) ∧ 0 ≤ K_φ ∧
      (∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖) ∧
      0 < c_μ ∧ 0 < m_dim ∧ 0 < ρ₀ ∧
      (∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
        ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M)) ∧
      IsCompact R₀ ∧ (interior R₀).Nonempty ∧ 0 < β₀ ∧
      (∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀) ∧
      0 < lam ∧ 0 < η ∧ η < 1 ∧
      (∀ j, 0 < ℓ j) ∧ g ≠ 0 ∧ ‖g‖ ≤ 1 ∧
      (∀ w : ↥R₀, g w = latentObjective f r w.1) ∧
      (∀ᵐ ω ∂(Measure.dirac ()),
        IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) 0 1 g 1 (z ω)) ∧
      (∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
        ENNReal.ofReal (1 - η) ≤
          (Measure.pi fun _ : Fin 1 ↦ μ)
            {X_sample |
              ∀ n, n₀ ≤ n →
                expectedAmbientSimpleRegret f Ω r (Measure.dirac ()) z n ≤
                    C_EI * (n : ℝ) ^ (-(1 / (1 : ℝ))) + representationGap f X r R₀ ∧
                  C_EI * (n : ℝ) ^ (-(1 / (1 : ℝ))) + representationGap f X r R₀ ≤
                    C_EI * (n : ℝ) ^ (-(1 / (1 : ℝ))) +
                      (L_f : ℝ) *
                        (setDist M (ambientMinimizers f X) +
                          uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀
                            (truncPacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η
                              X_sample))}) ∧
      Filter.Tendsto (expectedAmbientSimpleRegret f Ω r (Measure.dirac ()) z) Filter.atTop
        (nhds (representationGap f X r R₀)) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_mass⟩ := witness_latent_mass_pos
  set X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set M : Set (EuclideanSpace ℝ (Fin 2)) :=
    witnessSegmentMap 0 '' Set.Icc (-1 / 2 : ℝ) (1 / 2)
  set R₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  set ℓ : Fin 1 → ℝ := fun _ ↦ 1
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbddX : BddBelow (witnessObj '' X) :=
    (hX_comp.image_of_continuousOn lipschitzWith_witnessObj.continuous.continuousOn).bddBelow
  have hbddΩ : BddBelow (witnessObj '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · exact witnessObj_zero.ge
    · exact (witnessObj_gt_neg_one hx).le
  have hgap : domainRestrictionGap witnessObj Set.univ X = 0 := by
    refine domainRestrictionGap_eq_zero_of_inter_nonempty (Set.subset_univ X) ?_ hbddΩ
    refine ⟨0, mem_ambientMinimizers_iff.mpr ⟨Set.mem_univ 0, ?_⟩,
      Metric.mem_closedBall_self zero_le_one⟩
    refine le_antisymm ?_ (ambientInfimum_le hbddΩ (Set.mem_univ 0))
    refine le_ambientInfimum Set.univ_nonempty fun x _ ↦ ?_
    rw [witnessObj_zero]
    rcases eq_or_ne x 0 with rfl | hx
    · exact witnessObj_zero.ge
    · exact (witnessObj_gt_neg_one hx).le
  have hMX : M ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖witnessSegmentMap 0 t‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [witnessSegmentMap, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_pow two_ne_zero, add_zero]
      nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (witnessSegmentMap 0 t)]
  have hM_comp : IsCompact M := isCompact_Icc.image (continuous_witnessSegmentMap 0)
  have hM_ne : M.Nonempty := ⟨witnessSegmentMap 0 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hR₀_comp : IsCompact R₀ := isCompact_closedBall 0 1
  have hR₀_int : (interior R₀).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hℓ : ∀ j, 0 < ℓ j := fun _ ↦ zero_lt_one
  let x₀ : ↥R₀ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let k₀ : MaternFiveHalvesRKHS R₀ ℓ := RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) x₀ 1
  let g : MaternFiveHalvesRKHS R₀ ℓ := -k₀
  have hg_val : ∀ w : ↥R₀, g w = -maternFiveHalvesKernel ℓ w.1 0 := fun w ↦ by
    have hneg : g w = -(k₀ w) := by
      have h1 : inner ℝ (RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) w 1) g = g w := by
        rw [RKHS.kerFun_inner]; simp
      have h2 : inner ℝ (RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) w 1) k₀ = k₀ w := by
        rw [RKHS.kerFun_inner]; simp
      rw [← h1, ← h2]
      exact inner_neg_right (RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) w 1) k₀
    rw [hneg]
    simp only [k₀, RKHS.kerFun_apply, kernel_maternFiveHalvesRKHS_one, x₀]
  have hg_ne : g ≠ 0 := by
    intro h0
    have hval := congrArg (fun h : MaternFiveHalvesRKHS R₀ ℓ ↦ h x₀) h0
    have hx₀ : g x₀ = -1 := by
      rw [hg_val x₀]
      simp [x₀, maternFiveHalvesKernel_self]
    simp [hx₀] at hval
  have hg_norm : ‖g‖ ≤ 1 := by
    have hk₀_val : k₀ x₀ = 1 := by
      simp only [k₀, RKHS.kerFun_apply, kernel_maternFiveHalvesRKHS_one,
        maternFiveHalvesKernel_self]
    have hsq : ‖k₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [k₀]
      rw [RKHS.kerFun_inner]
      change inner ℝ (1 : ℝ) (k₀ x₀) = 1
      rw [hk₀_val]
      simp
    have hkn : ‖k₀‖ = 1 :=
      (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg k₀])
    rw [show g = -k₀ from rfl, norm_neg, hkn]
  have hg_eq : ∀ w : ↥R₀, g w = latentObjective witnessObj witnessDecoder w.1 := by
    intro w
    rw [hg_val w, latentObjective_apply, witnessObj, maternProfileNeg,
      maternFiveHalvesKernel_eq_exp_mul]
    have hw_abs : |w.1 0| ≤ 1 := by
      have hw := w.2
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hsq : ‖w.1‖ ^ 2 = |w.1 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp
      nlinarith [norm_nonneg w.1, abs_nonneg (w.1 0)]
    have hclamp : max (-1 : ℝ) (min 1 (w.1 0)) = w.1 0 := by
      rw [min_eq_right (abs_le.mp hw_abs).2, max_eq_right (abs_le.mp hw_abs).1]
    have hnorm_eq : ‖scaleByLengthScale ℓ (w.1 - 0)‖ = ‖witnessDecoder w.1‖ := by
      have hsq1 : ‖scaleByLengthScale ℓ (w.1 - 0)‖ ^ 2 = (w.1 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [scaleByLengthScale_apply, ℓ]
      have hsq2 : ‖witnessDecoder w.1‖ ^ 2 = (w.1 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [witnessDecoder, hclamp]
      nlinarith [norm_nonneg (scaleByLengthScale ℓ (w.1 - 0)), norm_nonneg (witnessDecoder w.1)]
    rw [hnorm_eq]
    have h5 : (√5 * ‖witnessDecoder w.1‖) ^ 2 / 3 = (5 / 3 : ℝ) * ‖witnessDecoder w.1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [h5, neg_mul]
    ring
  obtain ⟨z₀, hz₀⟩ := exists_isFixedPriorEITrajectory Nat.one_pos hR₀_comp hR₀_int hℓ 0
    zero_le_one g le_rfl
  let z : Unit → ℕ → ↥R₀ := fun _ ↦ z₀
  have htraj : ∀ᵐ ω ∂(Measure.dirac ()),
      IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) 0 1 g 1 (z ω) :=
    Filter.Eventually.of_forall fun _ ↦ hz₀
  have hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω : Unit ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ witnessObj (witnessDecoder (z ω i.1).1))) (Measure.dirac ()) := by
    intro n hn
    dsimp only [z]
    exact aestronglyMeasurable_const
  have : IsProbabilityMeasure (witnessMeasure 0) := isProbabilityMeasure_witnessMeasure 0
  have hmain := fixed_representation_bovae (d := 1) Nat.one_pos (Set.subset_univ X)
    hX_comp hX_ne Set.univ_nonempty hbddΩ lipschitzWith_witnessObj.lipschitzOnWith hgap
    (witnessMeasure_compl_eq_zero 0) hMX hM_comp hM_ne lipschitzWith_witnessDecoder
    witnessDecoder_mem_unitBall (fun _ _ ↦ zero_lt_one) zero_le_one witnessEnc_lip
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (witnessMeasure_local_mass 0)
    hR₀_comp hR₀_int hβ₀_pos (hβ₀_mass 0) Nat.one_pos zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hℓ 0 zero_lt_one le_rfl g hg_eq
    (Measure.dirac ()) z htraj hmeas
  have hasymp := fixed_representation_asymptote (d := 1) Nat.one_pos (Set.subset_univ X)
    hX_comp hX_ne Set.univ_nonempty hbddX hbddΩ lipschitzWith_witnessObj.lipschitzOnWith
    (fun w _ ↦ witnessDecoder_mem_unitBall w) hgap hR₀_comp hR₀_int hℓ 0 zero_lt_one le_rfl
    g hg_eq (Measure.dirac ()) z htraj hmeas
  exact ⟨witnessObj, Set.univ, X, M, witnessDecoder, witnessEncMean, witnessEncStd,
    witnessMeasure 0, R₀, 5, 1, 1, 1, 1, 1 / 2, β₀, 1, 1 / 2, ℓ, g, z,
    isProbabilityMeasure_witnessMeasure 0, Set.subset_univ X, hX_comp, hX_ne,
    Set.univ_nonempty, hbddX, hbddΩ, lipschitzWith_witnessObj.lipschitzOnWith, hgap,
    witnessMeasure_compl_eq_zero 0, hMX, hM_comp, hM_ne, lipschitzWith_witnessDecoder,
    witnessDecoder_mem_unitBall, fun _ _ ↦ zero_lt_one, zero_le_one, witnessEnc_lip,
    zero_lt_one, zero_lt_one, by norm_num, witnessMeasure_local_mass 0, hR₀_comp,
    hR₀_int, hβ₀_pos, hβ₀_mass 0, zero_lt_one, by norm_num, by norm_num, hℓ, hg_ne,
    hg_norm, hg_eq, htraj, by simpa only [Nat.cast_one] using hmain, hasymp⟩

end IntendedDomainWitness

end Papers.arxiv_2510_15435
