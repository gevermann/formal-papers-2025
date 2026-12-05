module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongxin Chen, Xuejun Zhang, "Composition
   Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
import PaperLib.Analysis.SeveralComplexVariables.ShieldsWilliams
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import PaperLib.Analysis.SeveralComplexVariables.ZhuBergmanLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2505_08661.SpaceNorms

/-!
# Preliminary Estimates and Bergman Inclusions (`arXiv:2505.08661`)

This module formalizes the preliminary estimates of Section 2 of Hongxin Chen and Xuejun Zhang,
*Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`), including
pointwise growth estimates (Lemma 2.1), uniform slice weight bounds, and weighted Bergman
inclusions and reproducing identities (Lemma 2.2).

## Main declarations

* `hpqs_pointwise_eval_bound`, `hardy_pointwise_eval_bound`: Lemma 2.1 pointwise growth bounds.
* `hpqs_slice_weight_sup_bound`: uniform slice weight bound across `r ∈ [0, 1)` and `a ∈ B_n`.
* `weightedBergman_reproducing_of_memWeightedBergmanSpace`,
  `memWeightedBergmanSpace_one_of_memHpqsSpace`, `memWeightedBergmanSpace_div_one_sub_inner`,
  `memWeightedBergmanSpace_rpow_of_memHpqsSpace`: `A^1_β` reproducing formula and `A^1_α` /
  `A^p_{α'}` inclusions (Lemma 2.2).

## Source correspondence

Corresponds to `Composition_Operators.tex`, Section 2
(Lemma 2.1, lines 159–163; Lemma 2.2, lines 168–171; Lemma 2.3, lines 179–185).
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Pointwise evaluation and slice weight bounds (Lemmas 2.1 and 2.3) -/

section PointwiseAndSlice

private lemma one_sub_norm_sq_pos' {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

private lemma one_sub_inner_re_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    0 < (1 - ⟪a, z⟫_ℂ).re := by
  have hcs : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have hre : (⟪a, z⟫_ℂ).re ≤ ‖⟪a, z⟫_ℂ‖ := Complex.re_le_norm _
  have hmul : ‖a‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg z]
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma norm_one_sub_inner_cpow_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (c : ℝ) :
    ‖(1 - ⟪a, z⟫_ℂ) ^ (c : ℂ)‖ = ‖1 - ⟪a, z⟫_ℂ‖ ^ c := by
  have hre := one_sub_inner_re_pos ha hz
  have hne : 1 - ⟪a, z⟫_ℂ ≠ 0 := fun h ↦ by simp [h] at hre
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]

private lemma differentiableOn_one_sub_inner_cpow {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) (c : ℝ) :
    DifferentiableOn ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 - ⟪a, w⟫_ℂ) ^ (c : ℂ))
      (Metric.ball 0 1) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hlin : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 - ⟪a, w⟫_ℂ) :=
    (differentiable_const 1).sub (innerSL ℂ a).differentiable
  intro w hw
  refine (hlin.differentiableAt.cpow_const ?_).differentiableWithinAt
  exact Complex.mem_slitPlane_iff.mpr
    (Or.inl (one_sub_inner_re_pos ha_lt (mem_ball_zero_iff.mp hw)))

private lemma integrable_rpow_unitBallVolume_of_gt {n : ℕ} {β : ℝ} (hβ : -1 < β) :
    Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ β)
      (Complex.unitBallVolume n) := by
  have _ : IsProbabilityMeasure (Complex.weightedBallVolume n β) :=
    Complex.isProbabilityMeasure_weightedBallVolume n hβ
  have h1 : Integrable (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℝ))
      (Complex.weightedBallVolume n β) := integrable_const 1
  have h2 := (Complex.integrable_weightedBallVolume_iff (n := n) hβ).mp h1
  refine (h2.const_mul (Complex.weightedBallNormConst n β)⁻¹).congr (ae_of_all _ fun u ↦ ?_)
  simp [smul_eq_mul, (Complex.weightedBallNormConst_pos n hβ).ne']

private lemma aestronglyMeasurable_weightedBallVolume {n : ℕ} {β : ℝ}
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g (Metric.ball 0 1)) :
    AEStronglyMeasurable g (Complex.weightedBallVolume n β) := by
  rw [Complex.weightedBallVolume_def, Complex.unitBallVolume_def]
  exact ((hg.aestronglyMeasurable measurableSet_ball).smul_measure _).mono_ac
    (withDensity_absolutelyContinuous _ _)

private lemma measurable_indicator_ennreal_of_continuousOn {n : ℕ}
    {E : Set (EuclideanSpace ℂ (Fin n))} (hE : MeasurableSet E)
    (hE_sub : E ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {g : EuclideanSpace ℂ (Fin n) → ℝ} (hg : ContinuousOn g (Metric.ball 0 1)) :
    Measurable (E.indicator fun u ↦ ENNReal.ofReal (g u)) := by
  classical
  have hcont : ContinuousOn (fun u ↦ ENNReal.ofReal (g u)) E :=
    ENNReal.continuous_ofReal.comp_continuousOn (hg.mono hE_sub)
  have hpw : (E.indicator fun u ↦ ENNReal.ofReal (g u)) =
      E.piecewise (fun u ↦ ENNReal.ofReal (g u)) 0 := by
    ext u; by_cases hu : u ∈ E <;> simp [hu]
  rw [hpw]
  exact ContinuousOn.measurable_piecewise hcont continuousOn_const hE

/-- **Lemma 2.1**: Pointwise evaluation estimate in `H^{p,q,s}(B_n)` for `p > 0`, `s ≥ 0`,
and `n ≥ 1` (holds without needing `q + s ≥ 0` or `q + n ≥ 0`). -/
theorem hpqs_pointwise_eval_bound {n : ℕ} [NeZero n] {p q s : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s) :
    ∃ C > 0, ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      MemHpqsSpace p q s h →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖h z‖ ≤ C * lpqsNorm p q s h / (1 - ‖z‖ ^ 2) ^ ((q + (n : ℝ)) / p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨Cmv, hCmv, hmv⟩ := Complex.norm_rpow_le_integral_pseudoHyperbolicBall (n := n)
    (p := p) (r := (1 / 4 : ℝ)) hp (by norm_num) (by norm_num)
  set Cq : ℝ := max ((1 / 3 : ℝ) ^ (-q)) ((3 : ℝ) ^ (-q))
  have hCq : 0 < Cq := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  set C_ball : ℝ := Cmv * (6 * (n : ℝ) * (16 / 15 : ℝ) ^ s * Cq)
  have hCball : 0 < C_ball := by positivity
  refine ⟨C_ball ^ (1 / p), Real.rpow_pos_of_pos hCball _, fun {h} hh z hz ↦ ?_⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos' hz
  obtain ⟨hdiff, hfin⟩ := memHpqsSpace_iff.mp hh
  have hsub := hmv hdiff z hz
  set E := Complex.pseudoHyperbolicBall z (1 / 4 : ℝ)
  have hE_meas : MeasurableSet E := (Complex.isOpen_pseudoHyperbolicBall hz (1 / 4)).measurableSet
  have hE_sub_ball : E ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Complex.pseudoHyperbolicBall_subset_ball z (1 / 4)
  let K : Set (EuclideanSpace ℂ (Fin n)) :=
    Complex.ballAutomorphism z '' Metric.closedBall 0 (1 / 4 : ℝ)
  have hK_cpct : IsCompact K := (isCompact_closedBall 0 (1 / 4 : ℝ)).image_of_continuousOn
    ((Complex.continuousOn_ballAutomorphism_closedBall (mem_ball_zero_iff.mp hz)).mono
      (closedBall_subset_closedBall (by norm_num)))
  have hK_sub : K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact Complex.mapsTo_ballAutomorphism hz (closedBall_subset_ball (by norm_num) hu)
  have hE_sub_K : E ⊆ K := by
    rw [show E = Complex.ballAutomorphism z '' Metric.ball 0 (1 / 4 : ℝ) from
      Complex.pseudoHyperbolicBall_eq_image hz (by norm_num)]
    exact image_mono ball_subset_closedBall
  have hcont_ball : ContinuousOn (fun u ↦ ‖h u‖ ^ p) (Metric.ball 0 1) :=
    hdiff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hint_E : IntegrableOn (fun u ↦ ‖h u‖ ^ p) E (Complex.unitBallVolume n) :=
    ((hcont_ball.mono hK_sub).integrableOn_compact hK_cpct).mono_set hE_sub_K
  let fE : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := E.indicator fun u ↦ ENNReal.ofReal (‖h u‖ ^ p)
  have hfE_meas : Measurable fE :=
    measurable_indicator_ennreal_of_continuousOn hE_meas hE_sub_ball hcont_ball
  have hlint_eq : ENNReal.ofReal (∫ u in E, ‖h u‖ ^ p ∂(Complex.unitBallVolume n)) =
      ∫⁻ u, fE u ∂(Complex.unitBallVolume n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_E (ae_of_all _ fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _),
      ← lintegral_indicator hE_meas]
  let Ir : Set ℝ :=
    Set.Ioo (0 : ℝ) 1 ∩ ({r : ℝ | (1 / 3 : ℝ) * (1 - ‖z‖ ^ 2) ≤ 1 - r ^ 2} ∩
      {r : ℝ | 1 - r ^ 2 ≤ 3 * (1 - ‖z‖ ^ 2)})
  have hIr_meas : MeasurableSet Ir := by
    refine measurableSet_Ioo.inter ((measurableSet_le measurable_const ?_).inter
      (measurableSet_le ?_ measurable_const))
    · exact (continuous_const.sub (continuous_pow 2)).measurable
    · exact (continuous_const.sub (continuous_pow 2)).measurable
  have hIr_sub_Icc : Ir ⊆ Set.Icc (1 - 3 * (1 - ‖z‖ ^ 2)) 1 := by
    intro r hr
    have hr0 : 0 < r := hr.1.1
    have hr1 : r < 1 := hr.1.2
    have h1r : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have h1r2_le : 1 - r ^ 2 ≤ 3 * (1 - ‖z‖ ^ 2) := hr.2.2
    exact ⟨by linarith [h1r, h1r2_le], hr1.le⟩
  have hIr_vol : (volume : Measure ℝ) Ir ≤ ENNReal.ofReal (3 * (1 - ‖z‖ ^ 2)) := by
    have hle := measure_mono (μ := volume) hIr_sub_Icc
    rw [Real.volume_Icc, sub_sub_cancel] at hle
    exact hle
  set M₀ : ℝ := 2 * (n : ℝ) * ((16 / 15 : ℝ) ^ s * Cq *
    (1 - ‖z‖ ^ 2) ^ (-q) * lpqsNorm p q s h ^ p)
  have hM₀_nn : 0 ≤ M₀ := by
    have := lpqsNorm_nonneg p q s h
    positivity
  have hpolar_le : ∫⁻ u, fE u ∂(Complex.unitBallVolume n) ≤
      ENNReal.ofReal (M₀ * (3 * (1 - ‖z‖ ^ 2))) := by
    rw [Complex.lintegral_unitBallVolume_eq_polar hfE_meas]
    have hr_pt : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
            ∫⁻ ξ, fE (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n) ≤
          Ir.indicator (fun _ ↦ ENNReal.ofReal M₀) r := by
      intro r hr
      by_cases hrIr : r ∈ Ir
      · rw [indicator_of_mem hrIr]
        have hr_Ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
        have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        have hpt_ξ : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            fE (r • (ξ : EuclideanSpace ℂ (Fin n))) ≤
              ENNReal.ofReal ((16 / 15 : ℝ) ^ s) *
                ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                  (1 - ‖Complex.ballAutomorphism z
                    (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s) := by
          intro ξ
          by_cases hmem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ E
          · simp only [fE, indicator_of_mem hmem]
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hnorm_ba :
                ‖Complex.ballAutomorphism z (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ < 1 / 4 :=
              (Complex.mem_pseudoHyperbolicBall_iff.mp hmem).2
            have h1ba : (15 / 16 : ℝ) ≤
                1 - ‖Complex.ballAutomorphism z (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 := by
              nlinarith [norm_nonneg (Complex.ballAutomorphism z
                (r • (ξ : EuclideanSpace ℂ (Fin n))))]
            have hpow := Real.rpow_le_rpow (by norm_num) h1ba hs
            have hinv : (1 : ℝ) ≤ (16 / 15 : ℝ) ^ s *
                (1 - ‖Complex.ballAutomorphism z
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s := by
              calc (1 : ℝ) = (16 / 15 : ℝ) ^ s * (15 / 16 : ℝ) ^ s := by
                    rw [← Real.mul_rpow (by norm_num) (by norm_num),
                      show (16 / 15 : ℝ) * (15 / 16) = 1 by norm_num, Real.one_rpow]
                _ ≤ (16 / 15 : ℝ) ^ s * _ := mul_le_mul_of_nonneg_left hpow (by positivity)
            calc ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
                = ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * 1 := (mul_one _).symm
              _ ≤ ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p * _ :=
                  mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (norm_nonneg _) _)
              _ = _ := by ring
          · simp [fE, indicator_of_notMem hmem]
        have hsph_le :
            ∫⁻ ξ, fE (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n) ≤
              ENNReal.ofReal ((16 / 15 : ℝ) ^ s) *
                ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                  (1 - ‖Complex.ballAutomorphism z
                    (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
                  ∂(Complex.unitSphereMeasure n) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono hpt_ξ
        have hslice := slice_integral_le_lpqsNorm_rpow hp hdiff.continuousOn hfin hr_Ico hz
        have hint_sl := integrable_hpqs_slice hp s hr_Ico hz hdiff.continuousOn
        have hnn_sl : 0 ≤ᵐ[Complex.unitSphereMeasure n]
            fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
              ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                (1 - ‖Complex.ballAutomorphism z
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s :=
          ae_of_all _ fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (one_sub_norm_sq_pos' (Complex.mapsTo_ballAutomorphism hz (by
              rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
                Real.norm_of_nonneg hr.1.le]
              exact hr.2))).le _)
        have h_int_sph :
            ∫ ξ, ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                (1 - ‖Complex.ballAutomorphism z
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
                ∂(Complex.unitSphereMeasure n) ≤
              Cq * (1 - ‖z‖ ^ 2) ^ (-q) * lpqsNorm p q s h ^ p := by
          have h1rq : (1 - r ^ 2) ^ (-q) ≤ Cq * (1 - ‖z‖ ^ 2) ^ (-q) := by
            by_cases hq : 0 ≤ q
            · have hqneg : -q ≤ 0 := neg_nonpos.mpr hq
              have hlow := hrIr.2.1
              have h1 : (1 - r ^ 2) ^ (-q) ≤ ((1 / 3 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-q) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlow hqneg
              rw [Real.mul_rpow (by norm_num) h1z.le] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg h1z.le _))
            · have hqneg : 0 ≤ -q := by linarith
              have hhigh := hrIr.2.2
              have h1 : (1 - r ^ 2) ^ (-q) ≤ (3 * (1 - ‖z‖ ^ 2)) ^ (-q) :=
                Real.rpow_le_rpow h1r_pos.le hhigh hqneg
              rw [Real.mul_rpow (by norm_num) h1z.le] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (Real.rpow_nonneg h1z.le _))
          have hmul_div :
              ∫ ξ, ‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                  (1 - ‖Complex.ballAutomorphism z
                    (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
                  ∂(Complex.unitSphereMeasure n) ≤
                (1 - r ^ 2) ^ (-q) * lpqsNorm p q s h ^ p := by
            have hm := mul_le_mul_of_nonneg_left hslice (Real.rpow_pos_of_pos h1r_pos (-q)).le
            rwa [← mul_assoc, ← Real.rpow_add h1r_pos, neg_add_cancel, Real.rpow_zero, one_mul]
              at hm
          exact hmul_div.trans (mul_le_mul_of_nonneg_right h1rq
            (Real.rpow_nonneg (lpqsNorm_nonneg p q s h) _))
        have hlin_sph :
            ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                (1 - ‖Complex.ballAutomorphism z
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
                ∂(Complex.unitSphereMeasure n) ≤
              ENNReal.ofReal (Cq * (1 - ‖z‖ ^ 2) ^ (-q) * lpqsNorm p q s h ^ p) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_sl hnn_sl]
          exact ENNReal.ofReal_le_ofReal h_int_sph
        have hr_pow_le : 2 * (n : ℝ) * r ^ (2 * n - 1) ≤ 2 * (n : ℝ) := by
          have hr1 : r ^ (2 * n - 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
              ∫⁻ ξ, fE (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n)
            ≤ ENNReal.ofReal (2 * (n : ℝ)) *
                (ENNReal.ofReal ((16 / 15 : ℝ) ^ s) *
                  ENNReal.ofReal (Cq * (1 - ‖z‖ ^ 2) ^ (-q) * lpqsNorm p q s h ^ p)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hr_pow_le)
                (hsph_le.trans (mul_le_mul_right hlin_sph _))
          _ = ENNReal.ofReal M₀ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [M₀]; ring
      · rw [indicator_of_notMem hrIr]
        have hzero : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            fE (r • (ξ : EuclideanSpace ℂ (Fin n))) = 0 := fun ξ ↦ by
          by_contra hne
          have hmem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ E := by
            by_contra hnot
            exact hne (indicator_of_notMem hnot _)
          have hcomp := Complex.one_sub_norm_sq_comparable_on_pseudoHyperbolicBall
            hz (r := 1 / 4) (by norm_num) hmem
          have hnr : ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := by
            rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
          rw [hnr] at hcomp
          exact hrIr ⟨hr, hcomp⟩
        simp [hzero]
    calc ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
              ∫⁻ ξ, fE (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n)
        ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, Ir.indicator (fun _ ↦ ENNReal.ofReal M₀) r :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hr_pt)
      _ ≤ ∫⁻ r, Ir.indicator (fun _ ↦ ENNReal.ofReal M₀) r :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal M₀ * volume Ir := by rw [lintegral_indicator hIr_meas, setLIntegral_const]
      _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (3 * (1 - ‖z‖ ^ 2)) := by gcongr
      _ = ENNReal.ofReal (M₀ * (3 * (1 - ‖z‖ ^ 2))) := (ENNReal.ofReal_mul hM₀_nn).symm
  rw [← hlint_eq] at hpolar_le
  have hint_real : ∫ u in E, ‖h u‖ ^ p ∂(Complex.unitBallVolume n) ≤
      M₀ * (3 * (1 - ‖z‖ ^ 2)) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM₀_nn (by positivity))).mp hpolar_le
  have hp_bound : ‖h z‖ ^ p ≤
      C_ball * lpqsNorm p q s h ^ p * (1 - ‖z‖ ^ 2) ^ (-(q + (n : ℝ))) := by
    have hmul1 := mul_le_mul_of_nonneg_left hint_real
      (mul_nonneg hCmv.le (Real.rpow_nonneg h1z.le (-((n : ℝ) + 1))))
    refine (hsub.trans hmul1).trans_eq ?_
    have hexp : (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) * (1 - ‖z‖ ^ 2) ^ (-q) *
          (1 - ‖z‖ ^ 2) = (1 - ‖z‖ ^ 2) ^ (-(q + (n : ℝ))) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 - ‖z‖ ^ 2)]
      rw [← Real.rpow_add h1z, ← Real.rpow_add h1z]
      congr 1; ring
    simp only [C_ball, M₀]
    calc Cmv * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) *
          (2 * (n : ℝ) * ((16 / 15 : ℝ) ^ s * Cq * (1 - ‖z‖ ^ 2) ^ (-q) *
            lpqsNorm p q s h ^ p) * (3 * (1 - ‖z‖ ^ 2)))
        = Cmv * (6 * (n : ℝ) * (16 / 15 : ℝ) ^ s * Cq) * lpqsNorm p q s h ^ p *
            ((1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) * (1 - ‖z‖ ^ 2) ^ (-q) * (1 - ‖z‖ ^ 2)) := by
          ring
      _ = _ := by rw [hexp]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hp_bound
    (one_div_pos.mpr hp).le
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg hCball.le (Real.rpow_nonneg (lpqsNorm_nonneg p q s h) _))
      (Real.rpow_nonneg h1z.le _),
    Real.mul_rpow hCball.le (Real.rpow_nonneg (lpqsNorm_nonneg p q s h) _),
    ← Real.rpow_mul (lpqsNorm_nonneg p q s h), mul_one_div_cancel hp.ne', Real.rpow_one,
    ← Real.rpow_mul h1z.le] at hrpow
  refine hrpow.trans_eq ?_
  rw [show -(q + (n : ℝ)) * (1 / p) = -((q + (n : ℝ)) / p) by ring, Real.rpow_neg h1z.le,
    ← div_eq_mul_inv]

/-- Pointwise evaluation estimate in the classical Hardy space `H^p(B_n)` (`n ≥ 1`, `p > 0`). -/
theorem hardy_pointwise_eval_bound {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      MemHardySpace p h →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖h z‖ ≤ C * hardyNorm p h / (1 - ‖z‖ ^ 2) ^ ((n : ℝ) / p) := by
  obtain ⟨C, hC, hbd⟩ := hpqs_pointwise_eval_bound (n := n) (q := 0) (s := 0) hp le_rfl
  refine ⟨C, hC, fun {h} hh z hz ↦ ?_⟩
  have hh' : MemHpqsSpace p 0 0 h := memHpqsSpace_zero_zero_iff_memHardySpace.mpr hh
  simpa [lpqsNorm_zero_zero_eq_hardyNorm] using hbd hh' z hz

/-- Uniform slice-weight bound for `H^{p,q,s}(B_n)` (`0 ≤ s`, `0 ≤ q + s`, `0 ≤ q + n`):
`sup_{r ∈ [0,1), a ∈ B_n} (1 - r^2)^q ∫_{S_n} (1 - ‖φ_a(r ξ)‖^2)^s dσ(ξ) ≤ C`. -/
theorem hpqs_slice_weight_sup_bound {n : ℕ} [NeZero n] {q s : ℝ}
    (hs : 0 ≤ s) (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + n) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ q *
          ∫ ξ, (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  by_cases h2s_lt : 2 * s < n
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_lt (n := n) (s := 2 * s)
      (by linarith) h2s_lt
    refine ⟨C₂, hC₂, fun r hr a ha ↦ ?_⟩
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
    have hrew :
        ∫ ξ, (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n) =
          ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) *
            ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
              ∂(Complex.unitSphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ]
      have hinn : ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ =
          ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]
        congr 2
        rw [← Complex.coe_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
      rw [hinn, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm ((1 - r ^ 2) ^ s * _)]
    have hra_mem : (r : ℂ) • a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
      nlinarith [norm_nonneg a]
    have hbd := (hFR ((r : ℂ) • a) hra_mem).2
    have hqs_le : (1 - r ^ 2) ^ (q + s) ≤ 1 :=
      Real.rpow_le_one h1r.le (by nlinarith [hr.1]) hqs
    have h1a_le : (1 - ‖a‖ ^ 2) ^ s ≤ 1 :=
      Real.rpow_le_one h1a.le (by nlinarith [norm_nonneg a]) hs
    have hexp : (1 - r ^ 2) ^ q * ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) =
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s := by
      rw [← mul_assoc, ← Real.rpow_add h1r]
    rw [hrew, ← mul_assoc, hexp]
    calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s *
          ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n)
        ≤ 1 * 1 * C₂ := mul_le_mul (mul_le_mul hqs_le h1a_le (by positivity) zero_le_one) hbd
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = C₂ := by ring
  · by_cases h2s_eq : 2 * s = n
    · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_zero (n := n)
      have hs_pos : 0 < s := by
        have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
        linarith
      set Cs : ℝ := C₂ * (Real.exp 1 + 1 / s)
      refine ⟨Cs, mul_pos hC₂ (add_pos (Real.exp_pos 1) (one_div_pos.mpr hs_pos)),
        fun r hr a ha ↦ ?_⟩
      have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
      have hrew :
          ∫ ξ, (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
              ∂(Complex.unitSphereMeasure n) =
            ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) *
              ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ))
                ∂(Complex.unitSphereMeasure n) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ, h2s_eq]
        have hinn : ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ =
            ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
          rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]
          congr 2
          rw [← Complex.coe_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
        rw [hinn, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm ((1 - r ^ 2) ^ s * _)]
      have hra_mem : (r : ℂ) • a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
        nlinarith [norm_nonneg a]
      have hbd := (hFR ((r : ℂ) • a) hra_mem).2
      have hnorm_ra : ‖(r : ℂ) • a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
      rw [hnorm_ra] at hbd
      set u : ℝ := 1 - r ^ 2 * ‖a‖ ^ 2
      have hu_pos : 0 < u := by nlinarith [hr.1, hr.2, norm_nonneg a]
      have hu_le1 : u ≤ 1 := by dsimp [u]; nlinarith [hr.1, norm_nonneg a]
      have h1r_le_u : 1 - r ^ 2 ≤ u := by dsimp [u]; nlinarith [sq_nonneg r, norm_nonneg a]
      have h1a_le_u : 1 - ‖a‖ ^ 2 ≤ u := by dsimp [u]; nlinarith [hr.1, hr.2, sq_nonneg ‖a‖]
      have hlog_bound : u ^ s * Real.log (Real.exp 1 / u) ≤ Real.exp 1 + 1 / s := by
        have h1 : Real.log (Real.exp 1 / u) = 1 - Real.log u := by
          rw [Real.log_div (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp]
        have h2 : -Real.log u ≤ u ^ (-s) / s := by
          have hpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (-s))
          rw [Real.log_rpow hu_pos] at hpow
          have hs_eq : -s * Real.log u ≤ u ^ (-s) := by linarith
          rw [le_div_iff₀ hs_pos]
          linarith
        have hus1 : u ^ s ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 hs_pos.le
        have hus_neg : u ^ s * (u ^ (-s) / s) = 1 / s := by
          rw [← mul_div_assoc, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, one_div]
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc u ^ s * Real.log (Real.exp 1 / u)
            = u ^ s + u ^ s * (-Real.log u) := by rw [h1]; ring
          _ ≤ 1 + u ^ s * (u ^ (-s) / s) :=
              add_le_add hus1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu_pos.le _))
          _ ≤ Real.exp 1 + 1 / s := by rw [hus_neg]; linarith
      have hqs_le : (1 - r ^ 2) ^ (q + s) ≤ u ^ (q + s) :=
        Real.rpow_le_rpow h1r.le h1r_le_u hqs
      have h1a_le : (1 - ‖a‖ ^ 2) ^ s ≤ u ^ s :=
        Real.rpow_le_rpow h1a.le h1a_le_u hs
      have huqs_le : u ^ (q + s) ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 hqs
      have hexp : (1 - r ^ 2) ^ q * ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) =
          (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s := by
        rw [← mul_assoc, ← Real.rpow_add h1r]
      rw [hrew, ← mul_assoc, hexp]
      calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s *
            ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ))
              ∂(Complex.unitSphereMeasure n)
          ≤ (u ^ (q + s) * u ^ s) * (C₂ * Real.log (Real.exp 1 / u)) :=
              mul_le_mul (mul_le_mul hqs_le h1a_le (Real.rpow_nonneg h1a.le _)
                  (Real.rpow_nonneg hu_pos.le _)) hbd
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hu_pos.le _))
        _ = C₂ * u ^ (q + s) * (u ^ s * Real.log (Real.exp 1 / u)) := by ring
        _ ≤ C₂ * 1 * (Real.exp 1 + 1 / s) :=
              mul_le_mul (mul_le_mul_of_nonneg_left huqs_le hC₂.le) hlog_bound
                (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
                  (Real.log_nonneg ((one_le_div hu_pos).mpr
                    (by linarith [Real.exp_one_gt_d9]))))
                (by positivity)
        _ = Cs := by dsimp [Cs]; ring
    · have hge : (n : ℝ) ≤ 2 * s := not_lt.mp h2s_lt
      have hc_pos : 0 < 2 * s - n := sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm h2s_eq))
      obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.forelliRudin_sphere_pos (n := n) hc_pos
      refine ⟨C₂, hC₂, fun r hr a ha ↦ ?_⟩
      have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos' ha
      have hrew :
          ∫ ξ, (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
              ∂(Complex.unitSphereMeasure n) =
            ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) *
              ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^
                (-((n : ℝ) + (2 * s - n))) ∂(Complex.unitSphereMeasure n) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ]
        have hinn : ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ =
            ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
          rw [← Complex.norm_conj, map_sub, map_one, inner_conj_symm]
          congr 2
          rw [← Complex.coe_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
        rw [hinn, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm ((1 - r ^ 2) ^ s * _),
          show -((n : ℝ) + (2 * s - (n : ℝ))) = -(2 * s) by ring]
        ring
      have hra_mem : (r : ℂ) • a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
        nlinarith [norm_nonneg a]
      have hbd := (hFR ((r : ℂ) • a) hra_mem).2
      have hnorm_ra : ‖(r : ℂ) • a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
      rw [hnorm_ra] at hbd
      set u : ℝ := 1 - r ^ 2 * ‖a‖ ^ 2
      have hu_pos : 0 < u := by nlinarith [hr.1, hr.2, norm_nonneg a]
      have hu_le1 : u ≤ 1 := by dsimp [u]; nlinarith [hr.1, norm_nonneg a]
      have h1r_le_u : 1 - r ^ 2 ≤ u := by dsimp [u]; nlinarith [sq_nonneg r, norm_nonneg a]
      have h1a_le_u : 1 - ‖a‖ ^ 2 ≤ u := by dsimp [u]; nlinarith [hr.1, hr.2, sq_nonneg ‖a‖]
      have hqs_le : (1 - r ^ 2) ^ (q + s) ≤ u ^ (q + s) := Real.rpow_le_rpow h1r.le h1r_le_u hqs
      have h1a_le : (1 - ‖a‖ ^ 2) ^ s ≤ u ^ s := Real.rpow_le_rpow h1a.le h1a_le_u hs
      have hexp : (1 - r ^ 2) ^ q * ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) =
          (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s := by
        rw [← mul_assoc, ← Real.rpow_add h1r]
      have hu_comb : u ^ (q + s) * u ^ s * u ^ (-(2 * s - (n : ℝ))) = u ^ (q + (n : ℝ)) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
        congr 1; ring
      have huqn_le : u ^ (q + (n : ℝ)) ≤ 1 := Real.rpow_le_one hu_pos.le hu_le1 hqn
      rw [hrew, ← mul_assoc, hexp]
      calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s *
            ∫ ξ, ‖1 - ⟪(r : ℂ) • a, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^
              (-((n : ℝ) + (2 * s - n))) ∂(Complex.unitSphereMeasure n)
          ≤ (u ^ (q + s) * u ^ s) * (C₂ * u ^ (-(2 * s - (n : ℝ)))) :=
              mul_le_mul (mul_le_mul hqs_le h1a_le (Real.rpow_nonneg h1a.le _)
                  (Real.rpow_nonneg hu_pos.le _)) hbd
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hu_pos.le _))
        _ = C₂ * (u ^ (q + s) * u ^ s * u ^ (-(2 * s - (n : ℝ)))) := by ring
        _ = C₂ * u ^ (q + (n : ℝ)) := by rw [hu_comb]
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left huqn_le hC₂.le
        _ = C₂ := mul_one C₂

end PointwiseAndSlice

/-! ### 2. Weighted Bergman inclusions and reproducing helpers (Lemma 2.2) -/

section BergmanInclusion

/-- Reproducing formula on `A^1_β(B_n)` for `β > -1`: every `h ∈ MemWeightedBergmanSpace 1 β`
satisfies
`h z = ∫ u, h u / (1 - ⟪u, z⟫_ℂ) ^ (n + 1 + β) ∂(Complex.weightedBallVolume n β)`. -/
theorem weightedBergman_reproducing_of_memWeightedBergmanSpace {n : ℕ} {β : ℝ}
    (hβ : -1 < β) {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : MemWeightedBergmanSpace 1 β h)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    h z = ∫ u, h u / (1 - ⟪u, z⟫_ℂ) ^ (((n : ℝ) + 1 + β : ℝ) : ℂ)
      ∂(Complex.weightedBallVolume n β) :=
  Complex.weightedBergman_reproducing hβ (memWeightedBergmanSpace_iff.mp hh).1
    (integrable_of_memWeightedBergmanSpace_one hh) hz

/-- Any `h ∈ H^{p,q,s}(B_n)` belongs to `A^1_α(B_n)` when `α > (q + n)/p - 1` (`q + n ≥ 0`). -/
theorem memWeightedBergmanSpace_one_of_memHpqsSpace {n : ℕ} [NeZero n]
    {p q s α : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hqn : 0 ≤ q + n)
    (hα : (q + (n : ℝ)) / p - 1 < α) {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : MemHpqsSpace p q s h) :
    MemWeightedBergmanSpace 1 α h ∧ Integrable h (Complex.weightedBallVolume n α) := by
  have hβ_gt : -1 < α - (q + (n : ℝ)) / p := by linarith
  have hα_gt : -1 < α := by
    have hnn : 0 ≤ (q + (n : ℝ)) / p := div_nonneg hqn hp.le
    linarith
  obtain ⟨C, _, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs
  obtain ⟨hdiff, _⟩ := memHpqsSpace_iff.mp hh
  have hint_wt : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦
      Complex.weightedBallNormConst n α * (C * lpqsNorm p q s h) *
        (1 - ‖u‖ ^ 2) ^ (α - (q + (n : ℝ)) / p)) (Complex.unitBallVolume n) :=
    (integrable_rpow_unitBallVolume_of_gt hβ_gt).const_mul _
  have hint_ball : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦
      (Complex.weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α) • h u)
      (Complex.unitBallVolume n) := by
    have h_meas : AEStronglyMeasurable (fun u : EuclideanSpace ℂ (Fin n) ↦
        (Complex.weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α) • h u)
        (Complex.unitBallVolume n) := by
      rw [Complex.unitBallVolume_def]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball |>.smul_measure _
      refine (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const
        (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) fun u hu ↦
        Or.inl (one_sub_norm_sq_pos' hu).ne')).smul hdiff.continuousOn
    refine hint_wt.mono' h_meas ?_
    filter_upwards [Complex.ae_mem_ball_unitBallVolume n] with u hu
    have h1u := one_sub_norm_sq_pos' hu
    have hc_pos := Complex.weightedBallNormConst_pos n hα_gt
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg h1u.le _))]
    calc Complex.weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α * ‖h u‖
        ≤ Complex.weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α *
            (C * lpqsNorm p q s h / (1 - ‖u‖ ^ 2) ^ ((q + (n : ℝ)) / p)) :=
          mul_le_mul_of_nonneg_left (hpt hh u hu) (mul_nonneg hc_pos.le (Real.rpow_nonneg h1u.le _))
      _ = Complex.weightedBallNormConst n α * (C * lpqsNorm p q s h) *
            (1 - ‖u‖ ^ 2) ^ (α - (q + (n : ℝ)) / p) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg h1u.le, mul_comm (C * lpqsNorm p q s h),
            ← mul_assoc, mul_assoc (Complex.weightedBallNormConst n α), ← Real.rpow_add h1u,
            ← sub_eq_add_neg]
          ring
  have hint_α : Integrable h (Complex.weightedBallVolume n α) :=
    (Complex.integrable_weightedBallVolume_iff hα_gt).mpr hint_ball
  refine ⟨memWeightedBergmanSpace_iff.mpr ⟨hdiff, ?_⟩, hint_α⟩
  rw [weightedBergmanENorm_def, div_one, ENNReal.rpow_one]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun u ↦ ?_)) hint_α.2
  rw [← ofReal_norm, Real.rpow_one]

/-- Reproducing-kernel helper for `G_{a, g}(w) = g w / (1 - ⟪w₀, w⟫_ℂ) ^ (2s/p)` in `A^1_α`. -/
theorem memWeightedBergmanSpace_div_one_sub_inner {n : ℕ} [NeZero n]
    {p q s α : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hqn : 0 ≤ q + n)
    (hα : (q + (n : ℝ)) / p - 1 < α) {g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hg : MemHpqsSpace p q s g) {w₀ : EuclideanSpace ℂ (Fin n)}
    (hw₀ : w₀ ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    let G : EuclideanSpace ℂ (Fin n) → ℂ :=
      fun w ↦ g w / (1 - ⟪w₀, w⟫_ℂ) ^ ((2 * s / p : ℝ) : ℂ)
    DifferentiableOn ℂ G (Metric.ball 0 1) ∧
      Integrable G (Complex.weightedBallVolume n α) ∧
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        G z = ∫ u, G u / (1 - ⟪u, z⟫_ℂ) ^ (((n : ℝ) + 1 + α : ℝ) : ℂ)
          ∂(Complex.weightedBallVolume n α) := by
  intro G
  have hα_gt : -1 < α := by
    have hnn : 0 ≤ (q + (n : ℝ)) / p := div_nonneg hqn hp.le
    linarith
  have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  obtain ⟨hg_diff, _⟩ := memHpqsSpace_iff.mp hg
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    have hpow_neg := differentiableOn_one_sub_inner_cpow hw₀ (-(2 * s / p))
    refine (hg_diff.mul hpow_neg).congr fun w _ ↦ ?_
    simp [G, div_eq_mul_inv, Complex.cpow_neg]
  have hint_g := (memWeightedBergmanSpace_one_of_memHpqsSpace hp hs hqn hα hg).2
  have hG_aesm : AEStronglyMeasurable G (Complex.weightedBallVolume n α) :=
    aestronglyMeasurable_weightedBallVolume hG_diff.continuousOn
  have h1w₀ : 0 < 1 - ‖w₀‖ := sub_pos.mpr hw₀_lt
  have hG_int : Integrable G (Complex.weightedBallVolume n α) := by
    have hbound : Integrable (fun u ↦ (1 - ‖w₀‖) ^ (-(2 * s / p)) * ‖g u‖)
        (Complex.weightedBallVolume n α) := hint_g.norm.const_mul _
    refine hbound.mono' hG_aesm ?_
    have hae_ball : ∀ᵐ u ∂(Complex.weightedBallVolume n α),
        u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [Complex.weightedBallVolume_def]
      exact (Measure.ae_le_iff_absolutelyContinuous.mpr
        (withDensity_absolutelyContinuous _ _)) (Complex.ae_mem_ball_unitBallVolume n)
    filter_upwards [hae_ball] with u hu
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have htri : 1 - ‖w₀‖ ≤ ‖1 - ⟪w₀, u⟫_ℂ‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ⟪w₀, u⟫_ℂ
      rw [norm_one] at h1
      have hcs := norm_inner_le_norm (𝕜 := ℂ) w₀ u
      nlinarith [norm_nonneg w₀]
    rw [norm_div, norm_one_sub_inner_cpow_eq hw₀_lt hu_lt (2 * s / p), div_eq_mul_inv,
      ← Real.rpow_neg (norm_nonneg _), mul_comm ‖g u‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos h1w₀ htri (neg_nonpos.mpr (by positivity))
  refine ⟨hG_diff, hG_int, fun z hz ↦ Complex.weightedBergman_reproducing hα_gt hG_diff hG_int hz⟩

/-- Any `g ∈ H^{p,q,s}(B_n)` (`0 < p`, `q + s ≥ 0`) belongs to `A^p_{α'}(B_n)` whenever
`α' > q + s - 1`. -/
theorem memWeightedBergmanSpace_rpow_of_memHpqsSpace {n : ℕ} [NeZero n]
    {p q s α' : ℝ} (hp : 0 < p) (hqs : 0 ≤ q + s)
    (hα' : q + s - 1 < α') {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : MemHpqsSpace p q s g) :
    Integrable (fun u ↦ ‖g u‖ ^ p) (Complex.weightedBallVolume n α') := by
  have hα'_gt : -1 < α' := by linarith
  obtain ⟨hg_diff, hg_fin⟩ := memHpqsSpace_iff.mp hg
  have h_aesm : AEStronglyMeasurable (fun u ↦ ‖g u‖ ^ p) (Complex.weightedBallVolume n α') :=
    aestronglyMeasurable_weightedBallVolume
      (hg_diff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)
  refine ⟨h_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm_eq : ∀ u : EuclideanSpace ℂ (Fin n),
      ‖‖g u‖ ^ p‖ₑ = ENNReal.ofReal (‖g u‖ ^ p) := fun u ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [hnorm_eq, Complex.lintegral_weightedBallVolume_eq]
  have hf_meas : Measurable ((Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator
      fun u ↦ ENNReal.ofReal (Complex.weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' *
        ‖g u‖ ^ p)) := by
    refine measurable_indicator_ennreal_of_continuousOn measurableSet_ball Subset.rfl ?_
    refine (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) fun u hu ↦
      Or.inl (one_sub_norm_sq_pos' hu).ne')).mul ?_
    exact hg_diff.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hl_eq :
      ∫⁻ u, ENNReal.ofReal (Complex.weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α') *
          ENNReal.ofReal (‖g u‖ ^ p) ∂(Complex.unitBallVolume n) =
        ∫⁻ u, (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun u ↦ ENNReal.ofReal
          (Complex.weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖g u‖ ^ p)) u
          ∂(Complex.unitBallVolume n) := by
    refine lintegral_congr_ae ?_
    filter_upwards [Complex.ae_mem_ball_unitBallVolume n] with u hu
    rw [indicator_of_mem hu, ← ENNReal.ofReal_mul (mul_nonneg
      (Complex.weightedBallNormConst_pos n hα'_gt).le
      (Real.rpow_nonneg (one_sub_norm_sq_pos' hu).le _))]
  rw [hl_eq, Complex.lintegral_unitBallVolume_eq_polar hf_meas]
  have hr_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
          ∫⁻ ξ, (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun u ↦ ENNReal.ofReal
            (Complex.weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖g u‖ ^ p))
            (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n) ≤
        ENNReal.ofReal (2 * (n : ℝ) * Complex.weightedBallNormConst n α' * lpqsNorm p q s g ^ p *
          (1 - r ^ 2) ^ (α' - q - s)) := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
    have hslice :=
      slice_integral_le_lpqsNorm_rpow hp hg_diff.continuousOn hg_fin ⟨hr.1.le, hr.2⟩ h0_mem
    have hba_zero : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        1 - ‖Complex.ballAutomorphism (0 : EuclideanSpace ℂ (Fin n))
          (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2 = 1 - r ^ 2 := fun ξ ↦ by
      have h := Complex.one_sub_norm_sq_ballAutomorphism_closedBall (E := EuclideanSpace ℂ (Fin n))
        (a := 0) (z := r • (ξ : EuclideanSpace ℂ (Fin n))) (by simp) (by
          rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
          exact hr.2.le)
      rw [norm_zero, zero_pow two_ne_zero, sub_zero, inner_zero_left, sub_zero, norm_one, one_pow,
        div_one, one_mul, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
        Real.norm_of_nonneg hr.1.le] at h
      exact h
    have hsph_bd :
        ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) ≤
          (1 - r ^ 2) ^ (-(q + s)) * lpqsNorm p q s g ^ p := by
      have h_eq :
          ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism 0 (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
              ∂(Complex.unitSphereMeasure n) =
            (1 - r ^ 2) ^ s *
              ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(Complex.unitSphereMeasure n) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only
        rw [hba_zero ξ, mul_comm]
      rw [h_eq, ← mul_assoc, ← Real.rpow_add h1r] at hslice
      have hm := mul_le_mul_of_nonneg_left hslice (Real.rpow_pos_of_pos h1r (-(q + s))).le
      rwa [← mul_assoc, ← Real.rpow_add h1r, neg_add_cancel, Real.rpow_zero, one_mul] at hm
    have hcont_r : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) := by
      have hcont := hg_diff.continuousOn.mono (closedBall_subset_ball hr.2)
      exact (hcont.comp_continuous (continuous_subtype_val.const_smul r) fun ξ ↦ by
        rw [mem_closedBall_zero_iff, Pi.smul_apply, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1.le]).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hint_r : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) (Complex.unitSphereMeasure n) :=
      hcont_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcα'_pos := Complex.weightedBallNormConst_pos n hα'_gt
    have hind_eq :
        ∫⁻ ξ, (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun u ↦ ENNReal.ofReal
            (Complex.weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖g u‖ ^ p))
            (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(Complex.unitSphereMeasure n) =
          ENNReal.ofReal (Complex.weightedBallNormConst n α' * (1 - r ^ 2) ^ α') *
            ENNReal.ofReal (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
              ∂(Complex.unitSphereMeasure n)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_r
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      have hmem : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have hnr : ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
      rw [indicator_of_mem hmem, hnr,
        ← ENNReal.ofReal_mul (mul_nonneg hcα'_pos.le (Real.rpow_nonneg h1r.le _))]
    have hr2n : 2 * (n : ℝ) * r ^ (2 * n - 1) ≤ 2 * (n : ℝ) := by
      have : r ^ (2 * n - 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hnn_int_r : 0 ≤ ∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
        ∂(Complex.unitSphereMeasure n) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [hind_eq]
    calc ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
          (ENNReal.ofReal (Complex.weightedBallNormConst n α' * (1 - r ^ 2) ^ α') *
            ENNReal.ofReal (∫ ξ, ‖g (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p
              ∂(Complex.unitSphereMeasure n)))
        ≤ ENNReal.ofReal (2 * (n : ℝ)) *
            (ENNReal.ofReal (Complex.weightedBallNormConst n α' * (1 - r ^ 2) ^ α') *
              ENNReal.ofReal ((1 - r ^ 2) ^ (-(q + s)) * lpqsNorm p q s g ^ p)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hr2n)
            (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsph_bd))
      _ = ENNReal.ofReal (2 * (n : ℝ) * Complex.weightedBallNormConst n α' * lpqsNorm p q s g ^ p *
            (1 - r ^ 2) ^ (α' - q - s)) := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have := lpqsNorm_nonneg p q s g
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp : (1 - r ^ 2) ^ α' * (1 - r ^ 2) ^ (-(q + s)) =
              (1 - r ^ 2) ^ (α' - q - s) := by
            rw [← Real.rpow_add h1r]; congr 1; ring
          calc 2 * (n : ℝ) * (Complex.weightedBallNormConst n α' * (1 - r ^ 2) ^ α' *
                ((1 - r ^ 2) ^ (-(q + s)) * lpqsNorm p q s g ^ p))
              = 2 * (n : ℝ) * Complex.weightedBallNormConst n α' * lpqsNorm p q s g ^ p *
                  ((1 - r ^ 2) ^ α' * (1 - r ^ 2) ^ (-(q + s))) := by ring
            _ = _ := by rw [hexp]
  have h_diff : -1 < α' - q - s := by linarith
  have hex_sw := Complex.integrableOn_Ioo_shieldsWilliams (a := α' - q - s)
    (b := α' - q - s + 2) (ρ := 0) h_diff (by linarith) ⟨le_rfl, zero_lt_one⟩
  have hex : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α' - q - s)) (Set.Ioo 0 1) volume :=
    hex_sw.congr_fun (fun r _ ↦ by simp) measurableSet_Ioo
  set K_rad : ℝ := max 1 ((2 : ℝ) ^ (α' - q - s))
  have hK_rad : 0 < K_rad := lt_max_of_lt_left one_pos
  have hint_rad : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α' - q - s))
      (Set.Ioo 0 1) volume := by
    refine (hex.const_mul K_rad).mono' ?_ ?_
    · exact ((continuousOn_const.sub (continuous_pow 2).continuousOn).rpow_const fun r hr ↦
        Or.inl (by nlinarith [hr.1, hr.2] : 1 - r ^ 2 ≠ 0)).aestronglyMeasurable
        measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have h1r_lt : 0 < 1 - r := sub_pos.mpr hr.2
      have h1r2_lt : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h1r2_lt.le _)]
      have hfac : (1 - r ^ 2) ^ (α' - q - s) =
          (1 + r) ^ (α' - q - s) * (1 - r) ^ (α' - q - s) := by
        rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring,
          Real.mul_rpow (by linarith [hr.1]) h1r_lt.le]
      rw [hfac]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1r_lt.le _)
      by_cases hexp : 0 ≤ α' - q - s
      · exact (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hexp).trans
          (le_max_right _ _)
      · have hle1 : (1 + r) ^ (α' - q - s) ≤ (1 : ℝ) ^ (α' - q - s) :=
          Real.rpow_le_rpow_of_nonpos one_pos (by linarith [hr.1]) (le_of_not_ge hexp)
        rw [Real.one_rpow] at hle1
        exact hle1.trans (le_max_left _ _)
  set C_rad : ℝ := 2 * (n : ℝ) * Complex.weightedBallNormConst n α' * lpqsNorm p q s g ^ p
  have hcα'_pos := Complex.weightedBallNormConst_pos n hα'_gt
  have hC_rad_nn : 0 ≤ C_rad := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := lpqsNorm_nonneg p q s g
    positivity
  have hint_full : IntegrableOn (fun r : ℝ ↦ C_rad * (1 - r ^ 2) ^ (α' - q - s))
      (Set.Ioo 0 1) volume := hint_rad.const_mul C_rad
  have hbound_fin : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (C_rad * (1 - r ^ 2) ^ (α' - q - s)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_full ?_]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg hC_rad_nn (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  exact lt_of_le_of_lt (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hr_bd)) hbound_fin

end BergmanInclusion

end Papers.arxiv_2505_08661
