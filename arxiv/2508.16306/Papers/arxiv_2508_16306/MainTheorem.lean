module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.Defs
public import Papers.arxiv_2508_16306.ScheduleCalculus

import Papers.arxiv_2508_16306.DiscretizationAggregation
import Papers.arxiv_2508_16306.DiscretizationTelescoping
import Papers.arxiv_2508_16306.GaussianSmoothing
import Papers.arxiv_2508_16306.KLDecomposition
import Papers.arxiv_2508_16306.ProbabilityFlow
import Papers.arxiv_2508_16306.ScoreMoments

/-!
# Main KL-Convergence Theorem and Iteration Complexity (`arXiv:2508.16306v1`)

This module combines the grid-level KL decomposition, score-estimation error weighting, Probability
Flow ODE marginal invariance, aggregated discretization error bound (`DiscretizationAggregation`),
and step-size schedule calculus to prove Theorem 3.1 and
Corollary 3.2, together with a joint non-vacuity witness on a
non-Gaussian two-dimensional distribution under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le_of_stepSchedule`: general
  `O((d + m_2) e^{-2T} + d^2 c^3 K + T ε_score^2)` KL bound for any `1 ≤ d`, `0 < δ ≤ 1`,
  `1 ≤ T`, valid step schedule with `c ∈ (0, 1 / 2)`, and `d (log(1/δ) + T) ≤ K`.
* `Papers.arxiv_2508_16306.exists_stepSchedule_klDiv_le`: repaired `1 ≤ d` existence form of
  Theorem 3.1 assuming `max 2 d * (log(1/δ) + T) < K`.
* `Papers.arxiv_2508_16306.main_theorem_non_smooth`: literal Theorem 3.1 for all `d ≥ 2`.
* `Papers.arxiv_2508_16306.corollary_iteration_complexity` and
  `Papers.arxiv_2508_16306.exists_iteration_complexity_klDiv_le`: Corollary 3.2 showing
  `O(log((d + m_2) / ε_score) ε_score^2)` KL error at `T = log((d + m_2) / ε_score)` and
  `K = Θ(d (log(1/δ) + T)^{3/2} / ε_score)`.
* `Papers.arxiv_2508_16306.non_vacuity_main_theorem_twoPointMixture`: joint non-vacuity
  witness on a concrete non-Gaussian `d = 2` two-point mixture.

## Source correspondence

* `main.tex`, Theorem 3.1 (lines 206–216), Corollary 3.2 (lines 224–227), and Section A.4
  (lines 1082–1153).

## Formalization Notes

* Theorem 3.1 (`main.tex`, lines 206–216): at `d = 1`, `K > log(1/δ) + T`
  only guarantees `c < 1` rather than `c < 1/2`, so the literal `d = 1` statement fails (refuted
  in `TheoremCounterexample.exists_counterexample_main_theorem_dim_one`); `δ < T` is required
  for a valid grid `0 < δ = t_0 < ... < t_{K+1} = T` (line 209), and `0 < δ ≤ 1` is implicitly
  assumed by `δ = (1 - c)^M ≤ 1` (line 1110). Formalized verbatim for `d ≥ 2`
  (`main_theorem_non_smooth`) and in repaired form `max 2 d * (log(1/δ) + T) < K` for `1 ≤ d`
  (`exists_stepSchedule_klDiv_le`).
* Lemma A.18 (`main.tex`, lines 960–993): uses the exact
  `e^{2 h'_k}` factor from `SpatialBounds.rescaled_discretization_error_bound` via
  `DiscretizationAggregation.sum_step_discretization_le`.
* Corollary 3.2 (`main.tex`, lines 224–227): setting `T = log((d + m_2) / ε_score)`
  requires the sharp `(d + m_2) e^{-2T}` forward-OU KL bound (`KLDecomposition.lean`) rather than
  the `(d + m_2) e^{-T}` bound displayed in Theorem 3.1, and
  `K = Θ(d (log(1/δ) + T)^{3/2} / ε_score)` (repairing `d (log(1/δ))^{3/2} / ε_score` at line 226
  and `d log^{3/2}(T/δ) / ε` at line 338), with explicit boundary guards `e * ε_score ≤ d + m_2`
  (`T ≥ 1`) and `0 < δ < 1` (`δ < T`, `δ ≤ 1`), plus `2 ≤ d` and `ε_score ≤ 1` in
  `exists_iteration_complexity_klDiv_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Explicit Universal Constant for Theorem 3.1 -/

private def mainConvergenceConst : ℝ :=
  max (1 + 1952 * Real.exp 6)
    (16384 * Real.exp 21 + 207552 * Real.exp 3 + 23424 * Real.exp 2 + 8192)

private lemma mainConvergenceConst_pos : 0 < mainConvergenceConst := by
  rw [mainConvergenceConst]
  positivity

private lemma le_mainConvergenceConst_init :
    1 + 1952 * Real.exp 6 ≤ mainConvergenceConst :=
  le_max_left _ _

private lemma le_mainConvergenceConst_disc :
    16384 * Real.exp 21 + 207552 * Real.exp 3 + 23424 * Real.exp 2 + 8192 ≤
      mainConvergenceConst :=
  le_max_right _ _

private lemma sixteen_le_mainConvergenceConst : 16 ≤ mainConvergenceConst := by
  have : (16 : ℝ) ≤ 8192 := by norm_num
  have h1 : (8192 : ℝ) ≤ 16384 * Real.exp 21 + 207552 * Real.exp 3 +
      23424 * Real.exp 2 + 8192 := by
    have := Real.exp_pos (21 : ℝ)
    have := Real.exp_pos (3 : ℝ)
    have := Real.exp_pos (2 : ℝ)
    linarith
  exact (this.trans h1).trans le_mainConvergenceConst_disc

/-! ### Theorem 3.1: Fixed-Schedule and Existential KL-Convergence Guarantees -/

/-- **General Theorem 3.1 (fixed step schedule, `e^{-2T}` initialization rate)**: for any `1 ≤ d`,
`0 < δ ≤ 1 ≤ T`, `d (log(1/δ) + T) ≤ K`, valid discretization grid `t`, step schedule `h_k = c
min(1, t_k)` with `c ∈ (0, 1 / 2)`, data distribution `pData` with finite second moment `m₂`, and
score estimator `sHat` satisfying `ScoreEstimationBound`, the Algorithm 1 output KL divergence
`KL(p_{t_1} ‖ p̂_{t_1})` is finite and bounded by
`C * ((d + m₂) e^{-2T} + d² c³ K + T ε_score²)`. -/
theorem klDiv_ouMarginal_algMarginal_le_of_stepSchedule :
    ∃ C > 0, ∀ {d K : ℕ}, 1 ≤ d →
      ∀ {δ T c : ℝ} {t : ℕ → ℝ},
        0 < δ → δ ≤ 1 → 1 ≤ T →
        (d : ℝ) * (Real.log (1 / δ) + T) ≤ (K : ℝ) →
        c ∈ Ioo (0 : ℝ) (1 / 2) →
        IsValidGrid t K δ T →
        IsStepSchedule t K c →
        ∀ (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
          (m₂ : ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (εScore : ℝ),
          HasSecondMoment pData m₂ →
          ScoreEstimationBound pData sHat t K T εScore →
          InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
          (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
            C * (((d : ℝ) + m₂) * Real.exp (-2 * T) +
              (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) := by
  refine ⟨mainConvergenceConst, mainConvergenceConst_pos, ?_⟩
  intro d K hd δ T c t hδ0 hδ1 hT hKd hc ht hsched pData _ m₂ sHat εScore hm hscore
  have h_init : InformationTheory.klDiv
      (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) ≠ ⊤ := by
    rw [ht.t_last, algMarginal_init]
    exact klDiv_ouMarginal_stdGaussian_ne_top hm (by linarith)
  have h_flow := rescaledPFFlow_marginal_invariance_grid pData ht
  have hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)) :=
    fun k hk2 hkK ↦ hscore.measurable_sHat k (by omega) hkK
  have h_err_rev : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Integrable (fun x ↦ ‖score pData (t k) x - sHat (t k) x‖ ^ 2)
        (ouMarginal pData (t k)) := fun k hk2 hkK ↦
    (hscore.integrable_err k (by omega) hkK).congr
      (Filter.Eventually.of_forall fun x ↦
        congrArg (· ^ 2) (norm_sub_rev (sHat (t k) x) (score pData (t k) x)))
  have h_int : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Integrable (fun x ↦ ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2)
        (ouMarginal pData (t k)) := fun k hk2 hkK ↦
    integrable_norm_trueMidpoint_sub_empiricalMidpoint_sq
      (h_flow k hk2 hkK).1 (hsHat k hk2 hkK)
      (integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData ht hk2 hkK)
      (h_err_rev k hk2 hkK)
  obtain ⟨hne, hkl_sum⟩ := toReal_klDiv_ouMarginal_algMarginal_le_sum_midpoint_sq
    pData sHat ht hsHat h_flow h_init h_int
  refine ⟨hne, ?_⟩
  have hinit_le : (InformationTheory.klDiv
      (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1))).toReal ≤
      ((d : ℝ) + m₂) * Real.exp (-2 * T) := by
    rw [ht.t_last, algMarginal_init]
    exact toReal_klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul hm hT
  have hsplit_sum : (∑ k ∈ Finset.Icc 2 (K + 1),
      Real.exp (-2 * stepSize t (k - 1)) / (2 * (1 - Real.exp (-2 * stepSize t (k - 1)))) *
        ∫ x, ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2
          ∂ouMarginal pData (t k)) ≤
      (∑ k ∈ Finset.Icc 2 (K + 1),
        Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
          ∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
            ∂ouMarginal pData (t k)) +
      (∑ k ∈ Finset.Icc 2 (K + 1),
        Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
          (Real.exp (twoStepSize t k) - 1) ^ 2 *
            ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
    have hs0 : 0 < stepSize t (k - 1) := ht.stepSize_pos (by omega) (by omega)
    have hou0 : 0 < ouVariance (stepSize t (k - 1)) := ouVariance_pos hs0
    have hw_nn : 0 ≤ Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) :=
      div_nonneg (Real.exp_pos _).le hou0.le
    have hA3 := integral_norm_trueMidpoint_sub_empiricalMidpoint_sq_le
      (h_flow k hk2 hkK).1 (hsHat k hk2 hkK)
      (integrable_norm_trueMidpoint_sub_discretizedTrueMidpoint_sq pData ht hk2 hkK)
      (h_err_rev k hk2 hkK)
    have hnorm_eq : (∫ x, ‖score pData (t k) x - sHat (t k) x‖ ^ 2 ∂ouMarginal pData (t k)) =
        ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congrArg (· ^ 2) (norm_sub_rev (score pData (t k) x) (sHat (t k) x)))
    rw [hnorm_eq] at hA3
    have hrew :
        Real.exp (-2 * stepSize t (k - 1)) / (2 * (1 - Real.exp (-2 * stepSize t (k - 1)))) =
          2⁻¹ * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))) := by
      have hou_ne : 1 - Real.exp (-2 * stepSize t (k - 1)) ≠ 0 := by
        rw [← ouVariance_def]; exact hou0.ne'
      rw [ouVariance_def]
      field_simp [hou_ne]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hA3 (by positivity :
      0 ≤ 2⁻¹ * (Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1))))
    refine hmul.trans_eq ?_
    rw [twoStepSize_apply]
    ring
  have hscore_sum : (∑ k ∈ Finset.Icc 2 (K + 1),
      Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
        (Real.exp (twoStepSize t k) - 1) ^ 2 *
          ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k)) ≤
      16 * T * εScore ^ 2 := by
    have hterm : ∀ k ∈ Finset.Icc 2 (K + 1),
        Real.exp (-2 * stepSize t (k - 1)) / ouVariance (stepSize t (k - 1)) *
            (Real.exp (twoStepSize t k) - 1) ^ 2 *
            ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k) ≤
          16 * (stepSize t k *
            ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k)) := fun k hk ↦ by
      obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
      have hint_nn : 0 ≤ ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact (mul_le_mul_of_nonneg_right (scoreWeight_le ht hsched hc hk2 hkK) hint_nn).trans_eq
        (by ring)
    have hsub : Finset.Icc 2 (K + 1) ⊆ Finset.Icc 1 (K + 1) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    have hsum_le : (∑ k ∈ Finset.Icc 2 (K + 1),
        16 * (stepSize t k *
          ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k))) ≤
        16 * ∑ k ∈ Finset.Icc 1 (K + 1),
          stepSize t k * ∫ x, ‖sHat (t k) x - score pData (t k) x‖ ^ 2 ∂ouMarginal pData (t k) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
        (by positivity)
      intro k hk _
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      exact mul_nonneg (ht.stepSize_pos hk1 hkK).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hbd := mul_le_mul_of_nonneg_left hscore.bound (by linarith : 0 ≤ T)
    rw [← mul_assoc, mul_inv_cancel₀ (by linarith : T ≠ 0), one_mul] at hbd
    exact (Finset.sum_le_sum hterm).trans (hsum_le.trans (by nlinarith))
  have hdisc_sum := sum_step_discretization_le hd pData ht hsched hc
  have hm₂_nn : 0 ≤ m₂ := by
    rw [← hm.second_moment_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have habs := absorb_dim_sq_rate_sq_le hd hm₂_nn hδ1 hT ht hsched hc hKd
  have habs_scaled : 3904 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 ≤
      3904 * Real.exp 2 *
        ((Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) +
          6 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 3904 * Real.exp 2)
    linarith
  have hexp6 : Real.exp 2 * Real.exp 4 = Real.exp 6 := by rw [← Real.exp_add]; norm_num
  have hc0 : 0 ≤ c := hc.1.le
  have hraw : (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
      (1 + 1952 * Real.exp 6) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) +
        (16384 * Real.exp 21 + 207552 * Real.exp 3 + 23424 * Real.exp 2 + 8192) *
          ((d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) +
        16 * (T * εScore ^ 2) := by
    calc (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal
        ≤ ((d : ℝ) + m₂) * Real.exp (-2 * T) +
            (3904 * Real.exp 2 * (d : ℝ) ^ 2 * c ^ 2 +
              (16384 * Real.exp 21 + 180224 * Real.exp 3 + 27328 * Real.exp 3 + 8192) *
                (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) +
            16 * T * εScore ^ 2 := by linarith
      _ ≤ ((d : ℝ) + m₂) * Real.exp (-2 * T) +
            (3904 * Real.exp 2 *
                ((Real.exp 4 / 2) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) +
                  6 * (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) +
              (16384 * Real.exp 21 + 180224 * Real.exp 3 + 27328 * Real.exp 3 + 8192) *
                (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) +
            16 * T * εScore ^ 2 := by linarith
      _ = (1 + 1952 * Real.exp 6) * (((d : ℝ) + m₂) * Real.exp (-2 * T)) +
            (16384 * Real.exp 21 + 207552 * Real.exp 3 + 23424 * Real.exp 2 + 8192) *
              ((d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)) +
            16 * (T * εScore ^ 2) := by
          linear_combination 1952 * (((d : ℝ) + m₂) * Real.exp (-2 * T)) * hexp6
  have hdm_nn : 0 ≤ ((d : ℝ) + m₂) * Real.exp (-2 * T) :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Real.exp_pos (-2 * T)).le
  have h1 := mul_le_mul_of_nonneg_right le_mainConvergenceConst_init hdm_nn
  have h2 := mul_le_mul_of_nonneg_right le_mainConvergenceConst_disc
    (by positivity : 0 ≤ (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ))
  have h3 := mul_le_mul_of_nonneg_right sixteen_le_mainConvergenceConst
    (mul_nonneg (by linarith : (0 : ℝ) ≤ T) (sq_nonneg εScore))
  linarith

/-- **Repaired Theorem 3.1 (`1 ≤ d`)**: for all `1 ≤ d`, `0 < δ ≤ 1 ≤ T`, `δ < T`, and
`max 2 d * (log(1/δ) + T) < K`, there exist `c ∈ (0, 1 / 2)` and a valid discretization grid `t`
with `h_k = c min(1, t_k)` such that for every `pData`, `m₂`, `sHat`, and `ε_score` satisfying
Assumptions 2.1 and 2.2, `KL(p_{t_1} ‖ p̂_{t_1})` is finite and bounded by
`C * ((d + m₂) e^{-T} + d² c³ K + T ε_score²)`. -/
theorem exists_stepSchedule_klDiv_le :
    ∃ C > 0, ∀ {d K : ℕ}, 1 ≤ d →
      ∀ {δ T : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ T → δ < T →
        max (2 : ℝ) (d : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) →
        ∃ c : ℝ, ∃ t : ℕ → ℝ,
          0 < c ∧ c < 1 / 2 ∧
          c < (Real.log (1 / δ) + T) / (K : ℝ) ∧
          IsValidGrid t K δ T ∧
          IsStepSchedule t K c ∧
          ∀ (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
            (m₂ : ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (εScore : ℝ),
            HasSecondMoment pData m₂ →
            ScoreEstimationBound pData sHat t K T εScore →
            InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
            (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
              C * (((d : ℝ) + m₂) * Real.exp (-T) +
                (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) := by
  obtain ⟨C, hC0, hmain⟩ := klDiv_ouMarginal_algMarginal_le_of_stepSchedule
  refine ⟨C, hC0, ?_⟩
  intro d K hd δ T hδ0 hδ1 hT hδT hK
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hsum_pos : 0 < Real.log (1 / δ) + T := by linarith
  have hK_d : (d : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) d) hsum_pos.le).trans_lt hK
  have hK_2 : 2 * (Real.log (1 / δ) + T) < (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) d) hsum_pos.le).trans_lt hK
  obtain ⟨c, t, hc0, hc_lt, hgrid, hsched⟩ :=
    exists_validGrid_stepSchedule hd hT hδ0 hδT hK_d
  have hK_pos : (0 : ℝ) < K := (mul_pos zero_lt_two hsum_pos).trans hK_2
  have hc_half : c < 1 / 2 := by
    refine hc_lt.trans ?_
    rw [div_lt_div_iff₀ hK_pos zero_lt_two]
    linarith
  refine ⟨c, t, hc0, hc_half, hc_lt, hgrid, hsched, ?_⟩
  intro pData _ m₂ sHat εScore hm hscore
  obtain ⟨hne, hle⟩ := hmain hd hδ0 hδ1 hT hK_d.le ⟨hc0, hc_half⟩ hgrid hsched
    pData m₂ sHat εScore hm hscore
  refine ⟨hne, hle.trans ?_⟩
  have hm₂_nn : 0 ≤ m₂ := by
    rw [← hm.second_moment_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_le : Real.exp (-2 * T) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hmono : ((d : ℝ) + m₂) * Real.exp (-2 * T) ≤ ((d : ℝ) + m₂) * Real.exp (-T) :=
    mul_le_mul_of_nonneg_left hexp_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact mul_le_mul_of_nonneg_left (by linarith) hC0.le

/-- **Theorem 3.1 (`main.tex`, lines 206–216, exact `d ≥ 2` form)**:
there exists an absolute constant `C > 0` such that for every dimension `d ≥ 2`, number
of steps `K`, early-stopping cutoff `0 < δ ≤ 1`, and terminal time `T ≥ 1` with `δ < T` and
`K > d (log(1/δ) + T)`, there exist `c ∈ (0, 1 / 2)` and a valid discretization grid
`0 < δ = t_0 < ... < t_{K+1} = T` satisfying `h_k = c min(1, t_k)` such that for every
probability distribution `pData` with `HasSecondMoment pData m₂` and every score estimator `sHat`
satisfying `ScoreEstimationBound pData sHat t K T ε_score`, `KL(p_{t_1} ‖ p̂_{t_1})` is finite
and at most `C * ((d + m₂) e^{-T} + d² c³ K + T ε_score²)`. -/
theorem main_theorem_non_smooth :
    ∃ C > 0, ∀ {d K : ℕ}, 2 ≤ d →
      ∀ {δ T : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ T → δ < T →
        (d : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) →
        ∃ c : ℝ, ∃ t : ℕ → ℝ,
          0 < c ∧ c < 1 / 2 ∧
          c < (Real.log (1 / δ) + T) / (K : ℝ) ∧
          IsValidGrid t K δ T ∧
          IsStepSchedule t K c ∧
          ∀ (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
            (m₂ : ℝ) (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
            (εScore : ℝ),
            HasSecondMoment pData m₂ →
            ScoreEstimationBound pData sHat t K T εScore →
            InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
            (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
              C * (((d : ℝ) + m₂) * Real.exp (-T) +
                (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) + T * εScore ^ 2) := by
  obtain ⟨C, hC0, hrep⟩ := exists_stepSchedule_klDiv_le
  refine ⟨C, hC0, fun {d K} hd {δ T} hδ0 hδ1 hT hδT hK ↦ ?_⟩
  have hmax : max (2 : ℝ) (d : ℝ) = (d : ℝ) := max_eq_right (by exact_mod_cast hd)
  exact hrep (by omega) hδ0 hδ1 hT hδT (by rwa [hmax])

/-! ### Corollary 3.2: Iteration Complexity for `Õ(ε_score^2)` KL Error -/

/-- **Corollary 3.2 (`main.tex`, lines 224–227)**: choosing terminal time
`T = log((d + m₂) / ε_score)` (with `e * ε_score ≤ d + m₂` so `T ≥ 1`, and `0 < δ < 1` so
`δ < T` and `δ ≤ 1`) and `K ≥ d (log(1/δ) + T)^{3/2} / ε_score` (with
`max 2 d * (log(1/δ) + T) < K`) yields `KL(p_{t_1} ‖ p̂_{t_1}) ≤ C * log((d + m₂) / ε_score) *
ε_score² = Õ(ε_score²)` for an absolute constant `C > 0`, using the sharp `(d + m₂) e^{-2T}`
initialization bound (`KLDecomposition.lean`). -/
theorem corollary_iteration_complexity :
    ∃ C > 0, ∀ {d K : ℕ}, 1 ≤ d →
      ∀ {δ εScore m₂ : ℝ},
        0 < δ → δ < 1 → 0 < εScore →
        Real.exp 1 * εScore ≤ (d : ℝ) + m₂ →
        let T := Real.log (((d : ℝ) + m₂) / εScore)
        max (2 : ℝ) (d : ℝ) * (Real.log (1 / δ) + T) < (K : ℝ) →
        (d : ℝ) * (Real.log (1 / δ) + T) ^ ((3 : ℝ) / 2) / εScore ≤ (K : ℝ) →
        ∃ c : ℝ, ∃ t : ℕ → ℝ,
          0 < c ∧ c < 1 / 2 ∧
          c < (Real.log (1 / δ) + T) / (K : ℝ) ∧
          IsValidGrid t K δ T ∧
          IsStepSchedule t K c ∧
          ∀ (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
            (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            HasSecondMoment pData m₂ →
            ScoreEstimationBound pData sHat t K T εScore →
            InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
            (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
              C * Real.log (((d : ℝ) + m₂) / εScore) * εScore ^ 2 := by
  obtain ⟨C₀, hC₀, hmain⟩ := klDiv_ouMarginal_algMarginal_le_of_stepSchedule
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro d K hd δ εScore m₂ hδ0 hδ1 hε hratio T hKd hK_comp
  have hT_ge1 : 1 ≤ T := by
    dsimp only [T]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hε).mpr hratio)
  have hδT : δ < T := hδ1.trans_le hT_ge1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set L := Real.log (1 / δ) + T
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hKd_single : (d : ℝ) * L < (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) d) hL_pos.le).trans_lt hKd
  have hK2_single : 2 * L < (K : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) d) hL_pos.le).trans_lt hKd
  obtain ⟨c, t, hc0, hc_lt, hgrid, hsched⟩ :=
    exists_validGrid_stepSchedule hd hT_ge1 hδ0 hδT hKd_single
  have hK_pos : (0 : ℝ) < K := (mul_pos zero_lt_two hL_pos).trans hK2_single
  have hc_half : c < 1 / 2 := by
    refine hc_lt.trans ?_
    rw [div_lt_div_iff₀ hK_pos zero_lt_two]
    linarith
  refine ⟨c, t, hc0, hc_half, hc_lt, hgrid, hsched, ?_⟩
  intro pData _ sHat hm hscore
  obtain ⟨hne, hle⟩ := hmain hd hδ0 hδ1.le hT_ge1 hKd_single.le ⟨hc0, hc_half⟩ hgrid hsched
    pData m₂ sHat εScore hm hscore
  refine ⟨hne, ?_⟩
  have hm₂_nn : 0 ≤ m₂ := by
    rw [← hm.second_moment_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdm_ge1 : 1 ≤ (d : ℝ) + m₂ := by linarith
  have hdm_pos : 0 < (d : ℝ) + m₂ := by linarith
  have hinit_le : ((d : ℝ) + m₂) * Real.exp (-2 * T) ≤ εScore ^ 2 := by
    have hexpT : Real.exp T = ((d : ℝ) + m₂) / εScore := by
      dsimp only [T]
      exact Real.exp_log (div_pos hdm_pos hε)
    have hexp2 : Real.exp (-2 * T) = (εScore / ((d : ℝ) + m₂)) ^ 2 := by
      rw [show (-2 : ℝ) * T = -(T + T) by ring, Real.exp_neg, Real.exp_add, hexpT]
      field_simp [hdm_pos.ne', hε.ne']
    rw [hexp2, div_pow]
    have hmul_eq : ((d : ℝ) + m₂) * (εScore ^ 2 / ((d : ℝ) + m₂) ^ 2) =
        εScore ^ 2 / ((d : ℝ) + m₂) := by
      field_simp [hdm_pos.ne']
    rw [hmul_eq]
    exact div_le_self (sq_nonneg _) hdm_ge1
  have hdisc_le : (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) ≤ εScore ^ 2 := by
    have hc3 : c ^ 3 ≤ (L / (K : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hc0.le hc_lt.le 3
    have hmul_c3 : (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) ≤ (d : ℝ) ^ 2 * L ^ 3 / (K : ℝ) ^ 2 := by
      calc (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ)
          ≤ (d : ℝ) ^ 2 * (L / (K : ℝ)) ^ 3 * (K : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc3 (sq_nonneg _)) hK_pos.le
        _ = (d : ℝ) ^ 2 * L ^ 3 / (K : ℝ) ^ 2 := by
            field_simp [hK_pos.ne']
    have hL3 : (L ^ ((3 : ℝ) / 2)) ^ 2 = L ^ 3 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL_pos.le,
        show ((3 : ℝ) / 2) * (2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsqrt_le : (d : ℝ) * L ^ ((3 : ℝ) / 2) / (K : ℝ) ≤ εScore := by
      rw [div_le_iff₀ hK_pos]
      rw [div_le_iff₀ hε] at hK_comp
      linarith
    have hsq_le : ((d : ℝ) * L ^ ((3 : ℝ) / 2) / (K : ℝ)) ^ 2 ≤ εScore ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsqrt_le 2
    have heq_sq : ((d : ℝ) * L ^ ((3 : ℝ) / 2) / (K : ℝ)) ^ 2 =
        (d : ℝ) ^ 2 * L ^ 3 / (K : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, hL3]
    linarith
  have hsum_le : ((d : ℝ) + m₂) * Real.exp (-2 * T) + (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) +
      T * εScore ^ 2 ≤ 3 * T * εScore ^ 2 := by
    have h2_le : 2 * εScore ^ 2 ≤ 2 * T * εScore ^ 2 := by
      have := mul_le_mul_of_nonneg_right hT_ge1 (sq_nonneg εScore)
      linarith
    linarith
  refine hle.trans ?_
  calc C₀ * (((d : ℝ) + m₂) * Real.exp (-2 * T) + (d : ℝ) ^ 2 * c ^ 3 * (K : ℝ) +
        T * εScore ^ 2)
      ≤ C₀ * (3 * T * εScore ^ 2) := mul_le_mul_of_nonneg_left hsum_le hC₀.le
    _ = 3 * C₀ * Real.log (((d : ℝ) + m₂) / εScore) * εScore ^ 2 := by ring

/-- Existential iteration-complexity form of Corollary 3.2 for `d ≥ 2` and `0 < ε_score ≤ 1`:
there exists `K ≤ d (log(1/δ) + T)^{3/2} / ε_score + 1` achieving KL error
`C * log((d + m₂) / ε_score) * ε_score²`. -/
theorem exists_iteration_complexity_klDiv_le :
    ∃ C > 0, ∀ {d : ℕ}, 2 ≤ d →
      ∀ {δ εScore m₂ : ℝ},
        0 < δ → δ < 1 → 0 < εScore → εScore ≤ 1 →
        Real.exp 1 * εScore ≤ (d : ℝ) + m₂ →
        let T := Real.log (((d : ℝ) + m₂) / εScore)
        ∃ K : ℕ, ∃ c : ℝ, ∃ t : ℕ → ℝ,
          (d : ℝ) * (Real.log (1 / δ) + T) ^ ((3 : ℝ) / 2) / εScore ≤ (K : ℝ) ∧
          (K : ℝ) ≤ (d : ℝ) * (Real.log (1 / δ) + T) ^ ((3 : ℝ) / 2) / εScore + 1 ∧
          0 < c ∧ c < 1 / 2 ∧
          IsValidGrid t K δ T ∧
          IsStepSchedule t K c ∧
          ∀ (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
            (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            HasSecondMoment pData m₂ →
            ScoreEstimationBound pData sHat t K T εScore →
            InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
            (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
              C * Real.log (((d : ℝ) + m₂) / εScore) * εScore ^ 2 := by
  obtain ⟨C, hC0, hcor⟩ := corollary_iteration_complexity
  refine ⟨C, hC0, ?_⟩
  intro d hd δ εScore m₂ hδ0 hδ1 hε hε1 hratio T
  have hT_ge1 : 1 ≤ T := by
    dsimp only [T]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hε).mpr hratio)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  set L := Real.log (1 / δ) + T
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pow : L ≤ L ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hL_div : L ≤ L ^ ((3 : ℝ) / 2) / εScore := by
    rw [le_div_iff₀ hε]
    calc L * εScore ≤ L * 1 := mul_le_mul_of_nonneg_left hε1 (by linarith)
      _ = L := mul_one _
      _ ≤ L ^ ((3 : ℝ) / 2) := hL_pow
  set B := (d : ℝ) * L ^ ((3 : ℝ) / 2) / εScore
  let K : ℕ := Nat.floor B + 1
  have hB_nn : 0 ≤ B := by positivity
  have hB_lt_K : B < (K : ℝ) := by
    dsimp only [K]
    push_cast
    exact Nat.lt_floor_add_one B
  have hK_le_B1 : (K : ℝ) ≤ B + 1 := by
    dsimp only [K]
    push_cast
    linarith [Nat.floor_le hB_nn]
  have hmax : max (2 : ℝ) (d : ℝ) = (d : ℝ) := max_eq_right (by exact_mod_cast hd)
  have hKd_lt : max (2 : ℝ) (d : ℝ) * L < (K : ℝ) := by
    rw [hmax]
    calc (d : ℝ) * L ≤ B := by
          rw [show B = (d : ℝ) * (L ^ ((3 : ℝ) / 2) / εScore) by dsimp only [B]; ring]
          exact mul_le_mul_of_nonneg_left hL_div (Nat.cast_nonneg d)
      _ < (K : ℝ) := hB_lt_K
  obtain ⟨c, t, hc0, hc_half, _, hgrid, hsched, hbd⟩ :=
    hcor (by omega) hδ0 hδ1 hε hratio hKd_lt hB_lt_K.le
  exact ⟨K, c, t, hB_lt_K.le, hK_le_B1, hc0, hc_half, hgrid, hsched, hbd⟩

/-! ### Joint Non-Vacuity Witness on a Non-Gaussian `d = 2` Mixture -/

/-- Non-Gaussian symmetric two-point mixture `pData = (1/2) δ_0 + (1/2) δ_{e_0}` in `ℝ^2` with
second moment `m₂ = 1 / 2`. -/
def twoPointMixture : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

theorem twoPointMixture_def :
    twoPointMixture =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rfl

instance instIsProbabilityMeasureTwoPointMixture : IsProbabilityMeasure twoPointMixture := by
  refine ⟨?_⟩
  rw [twoPointMixture_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Verification that `twoPointMixture` satisfies `HasSecondMoment twoPointMixture (1 / 2)`. -/
theorem hasSecondMoment_twoPointMixture : HasSecondMoment twoPointMixture (1 / 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [EuclideanSpace.norm_eq]
    simp
  have hmem_dirac : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 (Measure.dirac x₀) :=
    fun x₀ ↦ (memLp_congr_ae (ae_eq_dirac id)).mpr (memLp_const x₀)
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
      twoPointMixture := by
    rw [twoPointMixture_def]
    exact ((hmem_dirac 0).smul_measure hhalf_ne).add_measure ((hmem_dirac e₀).smul_measure hhalf_ne)
  refine ⟨hmem, ?_⟩
  have hint_dirac : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac x₀) := fun x₀ ↦
    ((hmem_dirac x₀).smul_measure hhalf_ne).integrable_norm_pow two_ne_zero
  rw [twoPointMixture_def, integral_add_measure (hint_dirac 0) (hint_dirac e₀),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [he₀_norm]

/-- **Joint non-vacuity theorem**: the non-Gaussian two-dimensional mixture `twoPointMixture`,
together with `δ = 1 / 2`, `T = 1`, `K = 10`, `m₂ = 1 / 2`, exact score `sHat = score pData`, and
`ε_score = 1`, jointly satisfies every hypothesis and conclusion of `main_theorem_non_smooth`. -/
theorem non_vacuity_main_theorem_twoPointMixture :
    ∃ (C : ℝ) (c : ℝ) (t : ℕ → ℝ),
      0 < C ∧ 0 < c ∧ c < 1 / 2 ∧
      IsValidGrid t 10 (1 / 2) 1 ∧
      IsStepSchedule t 10 c ∧
      HasSecondMoment twoPointMixture (1 / 2) ∧
      ScoreEstimationBound twoPointMixture (score twoPointMixture) t 10 1 1 ∧
      InformationTheory.klDiv (ouMarginal twoPointMixture (t 1))
        (algMarginal (score twoPointMixture) t 10 1) ≠ ⊤ ∧
      (InformationTheory.klDiv (ouMarginal twoPointMixture (t 1))
        (algMarginal (score twoPointMixture) t 10 1)).toReal ≤
        C * (((2 : ℝ) + (1 / 2 : ℝ)) * Real.exp (-1) +
          (2 : ℝ) ^ 2 * c ^ 3 * (10 : ℝ) + 1 * (1 : ℝ) ^ 2) := by
  obtain ⟨C, hC0, hmain⟩ := main_theorem_non_smooth
  have hlog2 : Real.log (1 / (1 / 2 : ℝ)) < 3 := by
    rw [one_div_one_div, Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_le_exp (3 : ℝ)]
  have hK : ((2 : ℕ) : ℝ) * (Real.log (1 / (1 / 2 : ℝ)) + 1) < ((10 : ℕ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨c, t, hc0, hc_half, _, hgrid, hsched, hbd⟩ :=
    hmain (d := 2) (K := 10) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) hK
  have hsBound : ScoreEstimationBound twoPointMixture (score twoPointMixture) t 10 1 1 := by
    refine ⟨fun k hk1 hkK ↦ ?_, fun k hk1 hkK ↦ ?_, ?_⟩
    · exact (contDiff_score twoPointMixture (hgrid.t_pos hkK)).continuous.measurable
    · have hzero : (fun x ↦ ‖score twoPointMixture (t k) x - score twoPointMixture (t k) x‖ ^ 2) =
          0 := by
        ext x; simp
      rw [hzero]
      exact integrable_zero _ _ _
    · have hsum0 : (∑ k ∈ Finset.Icc 1 (10 + 1), stepSize t k *
          ∫ x, ‖score twoPointMixture (t k) x - score twoPointMixture (t k) x‖ ^ 2
            ∂ouMarginal twoPointMixture (t k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [hsum0, mul_zero]
      norm_num
  obtain ⟨hne, hle⟩ := hbd twoPointMixture (1 / 2) (score twoPointMixture) 1
    hasSecondMoment_twoPointMixture hsBound
  refine ⟨C, c, t, hC0, hc0, hc_half, hgrid, hsched, hasSecondMoment_twoPointMixture, hsBound,
    hne, ?_⟩
  simpa using hle

end Papers.arxiv_2508_16306

end
