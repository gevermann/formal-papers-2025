module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2501_06349.GammaGLMSetup

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Robustness Characterization of Heavy-Tailed Gamma GLM (`arXiv:2501.06349`)

Formalization of Theorem 2 in Appendix C.2 (`\label{sec:resultGLM}`, `\label{thm:robustnessGLM}`)
of Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed linear regression models*
(`arXiv:2501.06349`): asymptotic marginal factorization, pointwise and $L^1$ posterior density
convergence, weak convergence of posterior probability laws, bounded-continuous-function expectation
convergence, and a concrete two-dimensional Gaussian-prior witness.

## Main declarations

- **Robustness characterization (`thm:robustnessGLM`)**:
  `ProbabilityTheory.tendsto_gammaGLMMarginal_div_prod_outliers`,
  `ProbabilityTheory.tendsto_gammaGLMPosteriorDensity`,
  `ProbabilityTheory.tendsto_integral_abs_sub_gammaGLMPosteriorDensity`,
  `ProbabilityTheory.tendsto_gammaGLMPosteriorProbMeasure`,
  `ProbabilityTheory.tendsto_integral_bcf_gammaGLMPosteriorMeasure`.
- **Intended-domain non-vacuity witness**:
  `ProbabilityTheory.exists_gammaGLM_robustness_witness`.

## Source correspondence

- Appendix C.2, Theorem 2 (`\label{thm:robustnessGLM}`):
  - Part (a): `ProbabilityTheory.tendsto_gammaGLMMarginal_div_prod_outliers`.
  - Part (b): `ProbabilityTheory.tendsto_gammaGLMPosteriorDensity`.
  - Part (c): `ProbabilityTheory.tendsto_integral_abs_sub_gammaGLMPosteriorDensity`,
    `ProbabilityTheory.tendsto_gammaGLMPosteriorProbMeasure`,
    `ProbabilityTheory.tendsto_integral_bcf_gammaGLMPosteriorMeasure`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Bulk set, tail-ratio domination, and polynomial-log growth bounds -/

private lemma measurable_dotProduct_right {p : ℕ} (v : Fin p → ℝ) :
    Measurable fun β : Fin p → ℝ ↦ v ⬝ᵥ β := by
  have heq : (fun β : Fin p → ℝ ↦ v ⬝ᵥ β) = fun β ↦ ∑ j : Fin p, v j * β j := rfl
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private def gammaGLMBulkSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) : Set (Fin p → ℝ) :=
  ⋂ i : Fin n, {β : Fin p → ℝ | |x i ⬝ᵥ β| ≤ Real.log ω / 2}

private lemma measurableSet_gammaGLMBulkSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) :
    MeasurableSet (gammaGLMBulkSet x ω) :=
  MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (measurable_dotProduct_right (x i)))
      measurable_const

private lemma compl_gammaGLMBulkSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) :
    (gammaGLMBulkSet x ω)ᶜ =
      ⋃ i : Fin n, {β : Fin p → ℝ | Real.log ω / 2 < |∑ j : Fin p, x i j * β j|} := by
  ext β
  simp only [gammaGLMBulkSet, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_forall, not_le]
  exact exists_congr fun _ ↦ Iff.rfl

private lemma eventually_mem_gammaGLMBulkSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (β : Fin p → ℝ) :
    ∀ᶠ ω : ℝ in atTop, β ∈ gammaGLMBulkSet x ω := by
  have hev : ∀ i : Fin n, ∀ᶠ ω : ℝ in atTop, 2 * |x i ⬝ᵥ β| ≤ Real.log ω := fun i ↦
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * |x i ⬝ᵥ β|))
  filter_upwards [eventually_all.mpr hev] with ω hω
  exact Set.mem_iInter.mpr fun i ↦ by
    simp only [Set.mem_ofPred_eq]
    linarith [hω i]

private lemma tendsto_outlier_pdf_ratio {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {p : ℕ} (v β : Fin p → ℝ) {k : GammaGLMOutlierKind}
    (hk : k.Valid) (hout : k.isOutlier = true) :
    Tendsto
      (fun ω : ℝ ↦
        (gammaGLMPDF ν c (k.obs ω / Real.exp (v ⬝ᵥ β)) / Real.exp (v ⬝ᵥ β)) /
          gammaGLMPDF ν c (k.obs ω))
      atTop (𝓝 1) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  cases k with
  | nonOutlier a => simp at hout
  | largeOutlier b =>
    have hb0 : 0 < b := zero_lt_one.trans_le (GammaGLMOutlierKind.valid_largeOutlier_iff.mp hk)
    have hy_top : Tendsto (fun ω : ℝ ↦ b * ω) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hb0 tendsto_id
    simpa only [GammaGLMOutlierKind.obs_largeOutlier, Function.comp_def] using
      (tendsto_gammaGLMPDF_ratio_atTop hν0 hc0 v β).comp hy_top
  | smallOutlier b =>
    have hb0 : 0 < b := zero_lt_one.trans_le (GammaGLMOutlierKind.valid_smallOutlier_iff.mp hk)
    have hy_top : Tendsto (fun ω : ℝ ↦ b * ω) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hb0 tendsto_id
    have hy_nhds : Tendsto (fun ω : ℝ ↦ (b * ω)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp hy_top
    simpa only [GammaGLMOutlierKind.obs_smallOutlier, Function.comp_def] using
      (tendsto_gammaGLMPDF_ratio_nhdsGT hν hc0 hc v β).comp hy_nhds

private lemma largeOutlier_ratio_le_four_rpow_on_bulk {ν c b : ℝ} (hν0 : 0 < ν) (hc0 : 0 < c)
    (hb1 : 1 ≤ b) {p : ℕ} (v : Fin p → ℝ) :
    ∀ᶠ ω : ℝ in atTop, ∀ β : Fin p → ℝ, |v ⬝ᵥ β| ≤ Real.log ω / 2 →
      (gammaGLMPDF ν c (b * ω / Real.exp (v ⬝ᵥ β)) / Real.exp (v ⬝ᵥ β)) /
        gammaGLMPDF ν c (b * ω) ≤ 4 ^ gammaGLMLambdaR ν c := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν0 hc0
  have hzr0 : 0 < gammaGLMZr ν c := zero_lt_one.trans hzr
  have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hmid_zr : 0 < gammaGLMMid ν (gammaGLMZr ν c) := gammaGLMMid_pos hν0 hzr0
  have hlamR_pos : 0 < gammaGLMLambdaR ν c :=
    zero_lt_one.trans (one_lt_gammaGLMLambdaR hν0 hc0)
  set M : ℝ := max 1 (max b (Real.exp (2 * Real.log (gammaGLMZr ν c))))
  filter_upwards [eventually_gt_atTop M] with ω hω β hβ
  have hω1 : 1 < ω := lt_of_le_of_lt (le_max_left _ _) hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hbω : b < ω := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hω
  have hexp_zr : Real.exp (2 * Real.log (gammaGLMZr ν c)) < ω :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hω
  have hlogω_pos : 0 < Real.log ω := Real.log_pos hω1
  have hlogb_lt : Real.log b < Real.log ω := Real.log_lt_log hb0 hbω
  have hlog_zr_lt : 2 * Real.log (gammaGLMZr ν c) < Real.log ω := by
    have := Real.log_lt_log (Real.exp_pos _) hexp_zr
    rwa [Real.log_exp] at this
  set y : ℝ := b * ω
  set μ : ℝ := Real.exp (v ⬝ᵥ β)
  have hμ : 0 < μ := Real.exp_pos _
  have hy0 : 0 < y := mul_pos hb0 hω0
  have hvb_le : v ⬝ᵥ β ≤ Real.log ω / 2 := (le_abs_self _).trans hβ
  have hlog_y : Real.log y = Real.log b + Real.log ω := Real.log_mul hb0.ne' hω0.ne'
  have hlog_div_eq : Real.log (y / μ) = Real.log b + Real.log ω - v ⬝ᵥ β := by
    rw [Real.log_div hy0.ne' hμ.ne', hlog_y, Real.log_exp]
  have hlog_div_ge : Real.log ω / 2 ≤ Real.log (y / μ) := by linarith
  have hlog_div_pos : 0 < Real.log (y / μ) := (half_pos hlogω_pos).trans_le hlog_div_ge
  have hlog_y_pos : 0 < Real.log y := by linarith
  have hy_zr : gammaGLMZr ν c < y := (Real.log_lt_log_iff hzr0 hy0).mp (by linarith)
  have hydiv_zr : gammaGLMZr ν c < y / μ :=
    (Real.log_lt_log_iff hzr0 (div_pos hy0 hμ)).mp (by linarith)
  change (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y ≤ 4 ^ gammaGLMLambdaR ν c
  rw [gammaGLMPDF_of_zr_lt_of_nonneg hc0.le hydiv_zr,
    gammaGLMPDF_of_zr_lt_of_nonneg hc0.le hy_zr, gammaGLMRight_def, gammaGLMRight_def]
  have hsimp : (gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / (y / μ)) *
      (Real.log (gammaGLMZr ν c) / Real.log (y / μ)) ^ gammaGLMLambdaR ν c / μ) /
      (gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / y) *
        (Real.log (gammaGLMZr ν c) / Real.log y) ^ gammaGLMLambdaR ν c) =
      (Real.log y / Real.log (y / μ)) ^ gammaGLMLambdaR ν c := by
    rw [Real.div_rpow hlog_zr.le hlog_div_pos.le, Real.div_rpow hlog_zr.le hlog_y_pos.le,
      Real.div_rpow hlog_y_pos.le hlog_div_pos.le]
    field_simp [hmid_zr.ne', hzr0.ne', hμ.ne', hy0.ne', hlog_zr.ne', hlog_y_pos.ne',
      hlog_div_pos.ne']
  rw [hsimp]
  exact Real.rpow_le_rpow (div_nonneg hlog_y_pos.le hlog_div_pos.le)
    ((div_le_iff₀ hlog_div_pos).mpr (by linarith)) hlamR_pos.le

private lemma smallOutlier_ratio_le_four_rpow_on_bulk {ν c b : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) (hb1 : 1 ≤ b) {p : ℕ} (v : Fin p → ℝ) :
    ∀ᶠ ω : ℝ in atTop, ∀ β : Fin p → ℝ, |v ⬝ᵥ β| ≤ Real.log ω / 2 →
      (gammaGLMPDF ν c ((b * ω)⁻¹ / Real.exp (v ⬝ᵥ β)) / Real.exp (v ⬝ᵥ β)) /
        gammaGLMPDF ν c (b * ω)⁻¹ ≤ 4 ^ gammaGLMLambdaL ν c := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) :=
    Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hmid_zl : 0 < gammaGLMMid ν (gammaGLMZl ν c) := gammaGLMMid_pos hν0 hzl_pos
  have hlamL_pos : 0 < gammaGLMLambdaL ν c :=
    zero_lt_one.trans (one_lt_gammaGLMLambdaL hν hc0 hc)
  set M : ℝ := max 1 (max b (Real.exp (2 * Real.log (1 / gammaGLMZl ν c))))
  filter_upwards [eventually_gt_atTop M] with ω hω β hβ
  have hω1 : 1 < ω := lt_of_le_of_lt (le_max_left _ _) hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hbω : b < ω := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hω
  have hexp_zl : Real.exp (2 * Real.log (1 / gammaGLMZl ν c)) < ω :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hω
  have hlogω_pos : 0 < Real.log ω := Real.log_pos hω1
  have hlogb_lt : Real.log b < Real.log ω := Real.log_lt_log hb0 hbω
  have hlog_zl_lt : 2 * Real.log (1 / gammaGLMZl ν c) < Real.log ω := by
    have := Real.log_lt_log (Real.exp_pos _) hexp_zl
    rwa [Real.log_exp] at this
  set y : ℝ := (b * ω)⁻¹
  set μ : ℝ := Real.exp (v ⬝ᵥ β)
  have hμ : 0 < μ := Real.exp_pos _
  have hy0 : 0 < y := inv_pos.mpr (mul_pos hb0 hω0)
  have hydiv0 : 0 < y / μ := div_pos hy0 hμ
  have hvb_ge : -(Real.log ω / 2) ≤ v ⬝ᵥ β := neg_le_of_abs_le hβ
  have hlog_invy : Real.log (1 / y) = Real.log b + Real.log ω := by
    dsimp only [y]
    rw [one_div, inv_inv, Real.log_mul hb0.ne' hω0.ne']
  have hlog_invdiv : Real.log (1 / (y / μ)) = Real.log b + Real.log ω + v ⬝ᵥ β := by
    have hlogy : Real.log y = -(Real.log b + Real.log ω) := by
      dsimp only [y]
      rw [Real.log_inv, Real.log_mul hb0.ne' hω0.ne']
    rw [one_div_div, Real.log_div hμ.ne' hy0.ne', Real.log_exp, hlogy]
    ring
  have hlog_invdiv_ge : Real.log ω / 2 ≤ Real.log (1 / (y / μ)) := by linarith
  have hlog_invdiv_pos : 0 < Real.log (1 / (y / μ)) :=
    (half_pos hlogω_pos).trans_le hlog_invdiv_ge
  have hlog_invy_pos : 0 < Real.log (1 / y) := by linarith
  have hy_zl : y < gammaGLMZl ν c := (one_div_lt_one_div hzl_pos hy0).mp
    ((Real.log_lt_log_iff (one_div_pos.mpr hzl_pos) (one_div_pos.mpr hy0)).mp (by linarith))
  have hydiv_zl : y / μ < gammaGLMZl ν c := (one_div_lt_one_div hzl_pos hydiv0).mp
    ((Real.log_lt_log_iff (one_div_pos.mpr hzl_pos) (one_div_pos.mpr hydiv0)).mp (by linarith))
  change (gammaGLMPDF ν c (y / μ) / μ) / gammaGLMPDF ν c y ≤ 4 ^ gammaGLMLambdaL ν c
  rw [gammaGLMPDF_of_lt_zl hydiv0 hydiv_zl, gammaGLMPDF_of_lt_zl hy0 hy_zl,
    gammaGLMLeft_def, gammaGLMLeft_def]
  have hsimp : (gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / (y / μ)) *
      (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / (y / μ))) ^ gammaGLMLambdaL ν c / μ) /
      (gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / y) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / y)) ^ gammaGLMLambdaL ν c) =
      (Real.log (1 / y) / Real.log (1 / (y / μ))) ^ gammaGLMLambdaL ν c := by
    rw [Real.div_rpow hlog_zl.le hlog_invdiv_pos.le, Real.div_rpow hlog_zl.le hlog_invy_pos.le,
      Real.div_rpow hlog_invy_pos.le hlog_invdiv_pos.le]
    field_simp [hmid_zl.ne', hzl_pos.ne', hμ.ne', hy0.ne', hlog_zl.ne', hlog_invy_pos.ne',
      hlog_invdiv_pos.ne']
  rw [hsimp]
  exact Real.rpow_le_rpow (div_nonneg hlog_invy_pos.le hlog_invdiv_pos.le)
    ((div_le_iff₀ hlog_invdiv_pos).mpr (by linarith)) hlamL_pos.le

private lemma outlier_ratio_le_four_rpow_on_bulk {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {p : ℕ} (v : Fin p → ℝ) {k : GammaGLMOutlierKind}
    (hk : k.Valid) (hout : k.isOutlier = true) :
    ∀ᶠ ω : ℝ in atTop, ∀ β : Fin p → ℝ, |v ⬝ᵥ β| ≤ Real.log ω / 2 →
      (gammaGLMPDF ν c (k.obs ω / Real.exp (v ⬝ᵥ β)) / Real.exp (v ⬝ᵥ β)) /
        gammaGLMPDF ν c (k.obs ω) ≤
        4 ^ max (gammaGLMLambdaR ν c) (gammaGLMLambdaL ν c) := by
  cases k with
  | nonOutlier a => simp at hout
  | largeOutlier b =>
    have hb1 : 1 ≤ b := GammaGLMOutlierKind.valid_largeOutlier_iff.mp hk
    refine (largeOutlier_ratio_le_four_rpow_on_bulk (zero_lt_one.trans hν) hc0 hb1 v).mono
      fun ω hω β hβ ↦ ?_
    simpa only [GammaGLMOutlierKind.obs_largeOutlier] using
      (hω β hβ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))
  | smallOutlier b =>
    have hb1 : 1 ≤ b := GammaGLMOutlierKind.valid_smallOutlier_iff.mp hk
    refine (smallOutlier_ratio_le_four_rpow_on_bulk hν hc0 hc hb1 v).mono
      fun ω hω β hβ ↦ ?_
    simpa only [GammaGLMOutlierKind.obs_smallOutlier] using
      (hω β hβ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _))

private lemma exists_largeOutlier_mode_div_pdf_poly_log_bound {ν c b : ℝ} (hν0 : 0 < ν)
    (hc0 : 0 < c) (hb1 : 1 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ ω : ℝ in atTop,
      ((Real.exp (-1) * ν) ^ ν / (b * ω * Real.Gamma ν)) / gammaGLMPDF ν c (b * ω) ≤
        A * (Real.log ω) ^ s := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hGamma : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  have hzr : 1 < gammaGLMZr ν c := one_lt_gammaGLMZr hν0 hc0
  have hzr0 : 0 < gammaGLMZr ν c := zero_lt_one.trans hzr
  have hlog_zr : 0 < Real.log (gammaGLMZr ν c) := Real.log_pos hzr
  have hmid_zr : 0 < gammaGLMMid ν (gammaGLMZr ν c) := gammaGLMMid_pos hν0 hzr0
  have hlamR_pos : 0 < gammaGLMLambdaR ν c :=
    zero_lt_one.trans (one_lt_gammaGLMLambdaR hν0 hc0)
  set A : ℝ := (Real.exp (-1) * ν) ^ ν /
    (Real.Gamma ν * gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c) *
    (2 / Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c
  refine ⟨A, by positivity, gammaGLMLambdaR ν c, hlamR_pos.le, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (max b (gammaGLMZr ν c)))] with ω hω
  have hω1 : 1 < ω := lt_of_le_of_lt (le_max_left _ _) hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hbω : b < ω := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hω
  have hzrω : gammaGLMZr ν c < ω :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hω
  have hlogω : 0 < Real.log ω := Real.log_pos hω1
  have hlogb_lt : Real.log b < Real.log ω := Real.log_lt_log hb0 hbω
  set y : ℝ := b * ω
  have hy0 : 0 < y := mul_pos hb0 hω0
  have hy_zr : gammaGLMZr ν c < y :=
    lt_of_lt_of_le hzrω (le_mul_of_one_le_left hω0.le hb1)
  have hlog_y : Real.log y = Real.log b + Real.log ω := Real.log_mul hb0.ne' hω0.ne'
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (hzr.trans hy_zr)
  change ((Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν)) / gammaGLMPDF ν c y ≤
    A * (Real.log ω) ^ gammaGLMLambdaR ν c
  rw [gammaGLMPDF_of_zr_lt_of_nonneg hc0.le hy_zr, gammaGLMRight_def]
  have hident : ((Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν)) /
      (gammaGLMMid ν (gammaGLMZr ν c) * (gammaGLMZr ν c / y) *
        (Real.log (gammaGLMZr ν c) / Real.log y) ^ gammaGLMLambdaR ν c) =
      (Real.exp (-1) * ν) ^ ν /
        (Real.Gamma ν * gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c) *
        (Real.log y / Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c := by
    rw [Real.div_rpow hlog_zr.le hlog_y_pos.le, Real.div_rpow hlog_y_pos.le hlog_zr.le]
    field_simp [hy0.ne', hGamma.ne', hmid_zr.ne', hzr0.ne', hlog_zr.ne', hlog_y_pos.ne']
  rw [hident]
  have hlogy_le : Real.log y / Real.log (gammaGLMZr ν c) ≤
      2 / Real.log (gammaGLMZr ν c) * Real.log ω := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog_zr.le
  calc
    (Real.exp (-1) * ν) ^ ν /
        (Real.Gamma ν * gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c) *
        (Real.log y / Real.log (gammaGLMZr ν c)) ^ gammaGLMLambdaR ν c
        ≤ (Real.exp (-1) * ν) ^ ν /
            (Real.Gamma ν * gammaGLMMid ν (gammaGLMZr ν c) * gammaGLMZr ν c) *
            (2 / Real.log (gammaGLMZr ν c) * Real.log ω) ^ gammaGLMLambdaR ν c :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hlog_y_pos.le hlog_zr.le) hlogy_le hlamR_pos.le)
            (by positivity)
    _ = A * (Real.log ω) ^ gammaGLMLambdaR ν c := by
          rw [Real.mul_rpow (by positivity) hlogω.le]
          dsimp only [A]
          ring

private lemma exists_smallOutlier_mode_div_pdf_poly_log_bound {ν c b : ℝ} (hν : 1 < ν)
    (hc0 : 0 < c) (hc : c < Real.sqrt ν) (hb1 : 1 ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ ω : ℝ in atTop,
      ((Real.exp (-1) * ν) ^ ν / ((b * ω)⁻¹ * Real.Gamma ν)) / gammaGLMPDF ν c (b * ω)⁻¹ ≤
        A * (Real.log ω) ^ s := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hGamma : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  have hzl_pos : 0 < gammaGLMZl ν c := gammaGLMZl_pos hν hc
  have hzl_lt : gammaGLMZl ν c < 1 := gammaGLMZl_lt_one hc0
  have hlog_zl : 0 < Real.log (1 / gammaGLMZl ν c) :=
    Real.log_pos ((one_lt_div hzl_pos).mpr hzl_lt)
  have hmid_zl : 0 < gammaGLMMid ν (gammaGLMZl ν c) := gammaGLMMid_pos hν0 hzl_pos
  have hlamL_pos : 0 < gammaGLMLambdaL ν c :=
    zero_lt_one.trans (one_lt_gammaGLMLambdaL hν hc0 hc)
  set A : ℝ := (Real.exp (-1) * ν) ^ ν /
    (Real.Gamma ν * gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c) *
    (2 / Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c
  refine ⟨A, by positivity, gammaGLMLambdaL ν c, hlamL_pos.le, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (max b (1 / gammaGLMZl ν c)))] with ω hω
  have hω1 : 1 < ω := lt_of_le_of_lt (le_max_left _ _) hω
  have hω0 : 0 < ω := zero_lt_one.trans hω1
  have hbω : b < ω := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hω
  have hzlω : 1 / gammaGLMZl ν c < ω :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hω
  have hlogω : 0 < Real.log ω := Real.log_pos hω1
  have hlogb_lt : Real.log b < Real.log ω := Real.log_lt_log hb0 hbω
  set y : ℝ := (b * ω)⁻¹
  have hy0 : 0 < y := inv_pos.mpr (mul_pos hb0 hω0)
  have hy_zl : y < gammaGLMZl ν c := by
    have h1 : 1 / gammaGLMZl ν c < b * ω :=
      lt_of_lt_of_le hzlω (le_mul_of_one_le_left hω0.le hb1)
    have h2 : 1 / gammaGLMZl ν c < 1 / y := by
      have hinv : 1 / y = b * ω := by dsimp only [y]; rw [one_div, inv_inv]
      rwa [hinv]
    exact (one_div_lt_one_div hzl_pos hy0).mp h2
  have hlog_invy : Real.log (1 / y) = Real.log b + Real.log ω := by
    dsimp only [y]
    rw [one_div, inv_inv, Real.log_mul hb0.ne' hω0.ne']
  have hlog_invy_pos : 0 < Real.log (1 / y) :=
    Real.log_pos ((one_lt_div hy0).mpr (hy_zl.trans hzl_lt))
  change ((Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν)) / gammaGLMPDF ν c y ≤
    A * (Real.log ω) ^ gammaGLMLambdaL ν c
  rw [gammaGLMPDF_of_lt_zl hy0 hy_zl, gammaGLMLeft_def]
  have hident : ((Real.exp (-1) * ν) ^ ν / (y * Real.Gamma ν)) /
      (gammaGLMMid ν (gammaGLMZl ν c) * (gammaGLMZl ν c / y) *
        (Real.log (1 / gammaGLMZl ν c) / Real.log (1 / y)) ^ gammaGLMLambdaL ν c) =
      (Real.exp (-1) * ν) ^ ν /
        (Real.Gamma ν * gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c) *
        (Real.log (1 / y) / Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c := by
    rw [Real.div_rpow hlog_zl.le hlog_invy_pos.le, Real.div_rpow hlog_invy_pos.le hlog_zl.le]
    field_simp [hy0.ne', hGamma.ne', hmid_zl.ne', hzl_pos.ne', hlog_zl.ne', hlog_invy_pos.ne']
  rw [hident]
  have hlogy_le : Real.log (1 / y) / Real.log (1 / gammaGLMZl ν c) ≤
      2 / Real.log (1 / gammaGLMZl ν c) * Real.log ω := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog_zl.le
  calc
    (Real.exp (-1) * ν) ^ ν /
        (Real.Gamma ν * gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c) *
        (Real.log (1 / y) / Real.log (1 / gammaGLMZl ν c)) ^ gammaGLMLambdaL ν c
        ≤ (Real.exp (-1) * ν) ^ ν /
            (Real.Gamma ν * gammaGLMMid ν (gammaGLMZl ν c) * gammaGLMZl ν c) *
            (2 / Real.log (1 / gammaGLMZl ν c) * Real.log ω) ^ gammaGLMLambdaL ν c :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hlog_invy_pos.le hlog_zl.le) hlogy_le hlamL_pos.le)
            (by positivity)
    _ = A * (Real.log ω) ^ gammaGLMLambdaL ν c := by
          rw [Real.mul_rpow (by positivity) hlogω.le]
          dsimp only [A]
          ring

private lemma exists_outlier_mode_div_pdf_poly_log_bound {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {k : GammaGLMOutlierKind} (hk : k.Valid)
    (hout : k.isOutlier = true) :
    ∃ A : ℝ, 0 < A ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ ω : ℝ in atTop,
      ((Real.exp (-1) * ν) ^ ν / (k.obs ω * Real.Gamma ν)) / gammaGLMPDF ν c (k.obs ω) ≤
        A * (Real.log ω) ^ s := by
  cases k with
  | nonOutlier a => simp at hout
  | largeOutlier b =>
    simpa only [GammaGLMOutlierKind.obs_largeOutlier] using
      exists_largeOutlier_mode_div_pdf_poly_log_bound (zero_lt_one.trans hν) hc0
        (GammaGLMOutlierKind.valid_largeOutlier_iff.mp hk)
  | smallOutlier b =>
    simpa only [GammaGLMOutlierKind.obs_smallOutlier] using
      exists_smallOutlier_mode_div_pdf_poly_log_bound hν hc0 hc
        (GammaGLMOutlierKind.valid_smallOutlier_iff.mp hk)

private lemma exists_prod_outlier_mode_div_pdf_poly_log_bound {n : ℕ} {ν c : ℝ} (hν : 1 < ν)
    (hc0 : 0 < c) (hc : c < Real.sqrt ν) {k : Fin n → GammaGLMOutlierKind}
    (hk : ∀ i, (k i).Valid) :
    ∃ A : ℝ, 0 < A ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ ω : ℝ in atTop,
      (∏ i ∈ gammaGLMOutlierSet k,
        ((Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)) /
          gammaGLMPDF ν c ((k i).obs ω)) ≤
        A * (Real.log ω) ^ s := by
  classical
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hGamma : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  have hmode_num : 0 < (Real.exp (-1) * ν) ^ ν :=
    Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hν0) _
  suffices ∀ u : Finset (Fin n), u ⊆ gammaGLMOutlierSet k →
      ∃ A : ℝ, 0 < A ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ ω : ℝ in atTop,
        (∏ i ∈ u,
          ((Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)) /
            gammaGLMPDF ν c ((k i).obs ω)) ≤
          A * (Real.log ω) ^ s from
    this (gammaGLMOutlierSet k) Subset.rfl
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, zero_lt_one, 0, le_rfl, Eventually.of_forall fun ω ↦ ?_⟩
    simp only [Finset.prod_empty, Real.rpow_zero, mul_one, le_rfl]
  | insert i₀ u hi₀ ih =>
    intro hsub
    have hi₀_mem : i₀ ∈ gammaGLMOutlierSet k := hsub (Finset.mem_insert_self i₀ u)
    obtain ⟨A₁, hA₁, s₁, hs₁, hev₁⟩ :=
      exists_outlier_mode_div_pdf_poly_log_bound hν hc0 hc (hk i₀)
        (mem_gammaGLMOutlierSet.mp hi₀_mem)
    obtain ⟨A₂, hA₂, s₂, hs₂, hev₂⟩ := ih (Subset.trans (Finset.subset_insert i₀ u) hsub)
    refine ⟨A₁ * A₂, mul_pos hA₁ hA₂, s₁ + s₂, add_nonneg hs₁ hs₂, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ), hev₁, hev₂] with ω hω1 h1 h2
    have hω0 : 0 < ω := zero_lt_one.trans hω1
    have hlogω : 0 < Real.log ω := Real.log_pos hω1
    have hterm_nn (i : Fin n) :
        0 ≤ ((Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)) /
          gammaGLMPDF ν c ((k i).obs ω) :=
      div_nonneg (div_nonneg hmode_num.le (mul_nonneg ((k i).obs_pos (hk i) hω0).le hGamma.le))
        (gammaGLMPDF_nonneg hν0 hc0 _)
    rw [Finset.prod_insert hi₀]
    calc
      (((Real.exp (-1) * ν) ^ ν / ((k i₀).obs ω * Real.Gamma ν)) /
          gammaGLMPDF ν c ((k i₀).obs ω)) *
          (∏ i ∈ u, ((Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)) /
            gammaGLMPDF ν c ((k i).obs ω))
          ≤ (A₁ * (Real.log ω) ^ s₁) * (A₂ * (Real.log ω) ^ s₂) :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ ↦ hterm_nn i)
              (mul_nonneg hA₁.le (Real.rpow_nonneg hlogω.le _))
      _ = (A₁ * A₂) * ((Real.log ω) ^ s₁ * (Real.log ω) ^ s₂) := by ring
      _ = (A₁ * A₂) * (Real.log ω) ^ (s₁ + s₂) := by rw [← Real.rpow_add hlogω]

/-! ### 2. Bulk and complement integral limits (`I₁(ω) → 1` and `I₂(ω) → 0`) -/

private def gammaGLMOutlierRatioProd {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) (β : Fin p → ℝ) : ℝ :=
  ∏ i ∈ gammaGLMOutlierSet k,
    (gammaGLMPDF ν c ((k i).obs ω / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β)) /
      gammaGLMPDF ν c ((k i).obs ω)

private lemma gammaGLMOutlierRatioProd_nonneg {n p : ℕ} {ν c : ℝ} (hν0 : 0 < ν) (hc0 : 0 < c)
    (x : Fin n → Fin p → ℝ) (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) (β : Fin p → ℝ) :
    0 ≤ gammaGLMOutlierRatioProd ν c x k ω β :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg
    (div_nonneg (gammaGLMPDF_nonneg hν0 hc0 _) (Real.exp_pos _).le)
    (gammaGLMPDF_nonneg hν0 hc0 _)

private lemma measurable_gammaGLMOutlierRatioProd {n p : ℕ} (ν c : ℝ) (x : Fin n → Fin p → ℝ)
    (k : Fin n → GammaGLMOutlierKind) (ω : ℝ) :
    Measurable (gammaGLMOutlierRatioProd ν c x k ω) := by
  unfold gammaGLMOutlierRatioProd
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hexp : Measurable fun β : Fin p → ℝ ↦ Real.exp (x i ⬝ᵥ β) :=
    Real.continuous_exp.measurable.comp (measurable_dotProduct_right (x i))
  exact (((measurable_gammaGLMPDF ν c).comp (measurable_const.div hexp)).div hexp).div
    measurable_const

private lemma tendsto_gammaGLMOutlierRatioProd {n p : ℕ} {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind}
    (hk : ∀ i, (k i).Valid) (β : Fin p → ℝ) :
    Tendsto (fun ω : ℝ ↦ gammaGLMOutlierRatioProd ν c x k ω β) atTop (𝓝 1) := by
  unfold gammaGLMOutlierRatioProd
  simpa using tendsto_finsetProd (gammaGLMOutlierSet k) fun i hi ↦
    tendsto_outlier_pdf_ratio hν hc0 hc (x i) β (hk i) (mem_gammaGLMOutlierSet.mp hi)

private lemma tendsto_gammaGLMBulkIntegral {n p : ℕ} {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Tendsto
      (fun ω : ℝ ↦ ∫ β : Fin p → ℝ,
        (gammaGLMBulkSet x ω).indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β)
      atTop (𝓝 1) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  set pLim : (Fin p → ℝ) → ℝ := gammaGLMLimitPosteriorDensity ν c π x k
  set C : ℝ := (4 ^ max (gammaGLMLambdaR ν c) (gammaGLMLambdaL ν c)) ^ (gammaGLMOutlierSet k).card
  have hC_pos : 0 < C := by positivity
  have hpLim_int : Integrable pLim := integrable_gammaGLMLimitPosteriorDensity hν0 hc0 hπ x hk
  have hpLim_nn : ∀ β, 0 ≤ pLim β := gammaGLMLimitPosteriorDensity_nonneg hν0 hc0 hπ x hk
  have hpLim_meas : Measurable pLim := by
    dsimp only [pLim]
    simp only [funext (gammaGLMLimitPosteriorDensity_def ν c π x k)]
    exact (hπ.measurable.mul (measurable_gammaGLMLikelihoodOn _ _ _ _ _)).div measurable_const
  have hev_ratio : ∀ᶠ ω : ℝ in atTop, ∀ i ∈ gammaGLMOutlierSet k,
      ∀ β ∈ gammaGLMBulkSet x ω,
        (gammaGLMPDF ν c ((k i).obs ω / Real.exp (x i ⬝ᵥ β)) / Real.exp (x i ⬝ᵥ β)) /
          gammaGLMPDF ν c ((k i).obs ω) ≤
          4 ^ max (gammaGLMLambdaR ν c) (gammaGLMLambdaL ν c) := by
    refine (Filter.eventually_all_finset (gammaGLMOutlierSet k)).mpr fun i hi ↦ ?_
    refine (outlier_ratio_le_four_rpow_on_bulk hν hc0 hc (x i) (hk i)
      (mem_gammaGLMOutlierSet.mp hi)).mono fun ω hω β hβ ↦ ?_
    exact hω β (Set.mem_iInter.mp hβ i)
  have hmeas_ev : ∀ᶠ ω : ℝ in atTop, AEStronglyMeasurable
      (fun β : Fin p → ℝ ↦ (gammaGLMBulkSet x ω).indicator
        (fun β ↦ pLim β * gammaGLMOutlierRatioProd ν c x k ω β) β) volume :=
    Eventually.of_forall fun ω ↦
      ((hpLim_meas.mul (measurable_gammaGLMOutlierRatioProd ν c x k ω)).indicator
        (measurableSet_gammaGLMBulkSet x ω)).aestronglyMeasurable
  have hbound_ev : ∀ᶠ ω : ℝ in atTop, ∀ᵐ β : Fin p → ℝ ∂volume,
      ‖(gammaGLMBulkSet x ω).indicator
        (fun β ↦ pLim β * gammaGLMOutlierRatioProd ν c x k ω β) β‖ ≤ C * pLim β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ratio] with ω _ hω_rat
    refine ae_of_all _ fun β ↦ ?_
    by_cases hβ : β ∈ gammaGLMBulkSet x ω
    · rw [Set.indicator_of_mem hβ]
      have hprod_nn := gammaGLMOutlierRatioProd_nonneg hν0 hc0 x k ω β
      rw [Real.norm_of_nonneg (mul_nonneg (hpLim_nn β) hprod_nn), mul_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (hpLim_nn β)
      calc
        gammaGLMOutlierRatioProd ν c x k ω β
            ≤ ∏ _i ∈ gammaGLMOutlierSet k,
                (4 : ℝ) ^ max (gammaGLMLambdaR ν c) (gammaGLMLambdaL ν c) :=
              Finset.prod_le_prod₀
                (fun i _ ↦ div_nonneg
                  (div_nonneg (gammaGLMPDF_nonneg hν0 hc0 _) (Real.exp_pos _).le)
                  (gammaGLMPDF_nonneg hν0 hc0 _))
                (fun i hi ↦ hω_rat i hi β hβ)
        _ = C := by rw [Finset.prod_const]
    · rw [Set.indicator_of_notMem hβ, norm_zero]
      exact mul_nonneg hC_pos.le (hpLim_nn β)
  have hlim_pt : ∀ᵐ β : Fin p → ℝ ∂volume,
      Tendsto (fun ω : ℝ ↦ (gammaGLMBulkSet x ω).indicator
        (fun β ↦ pLim β * gammaGLMOutlierRatioProd ν c x k ω β) β)
        atTop (𝓝 (pLim β)) := by
    refine ae_of_all _ fun β ↦ ?_
    have hmul : Tendsto (fun ω : ℝ ↦ pLim β * gammaGLMOutlierRatioProd ν c x k ω β)
        atTop (𝓝 (pLim β)) := by
      simpa only [mul_one] using
        (tendsto_gammaGLMOutlierRatioProd hν hc0 hc x hk β).const_mul (pLim β)
    refine hmul.congr' ?_
    filter_upwards [eventually_mem_gammaGLMBulkSet x β] with ω hω
    exact (Set.indicator_of_mem hω
      (fun u ↦ pLim u * gammaGLMOutlierRatioProd ν c x k ω u)).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun β ↦ C * pLim β) hmeas_ev hbound_ev (hpLim_int.const_mul C) hlim_pt
  rwa [integral_gammaGLMLimitPosteriorDensity_eq_one hν0 hc0 hπ x hk] at hdct

private lemma integral_indicator_prior_eq_measureReal {p : ℕ} {π : (Fin p → ℝ) → ℝ}
    (hπ : IsSubExponentialPriorGLM π) {S : Set (Fin p → ℝ)} (hS : MeasurableSet S) :
    ∫ β : Fin p → ℝ, S.indicator π β = (priorMeasureGLM π).real S := by
  have hprob := hπ.isProbabilityMeasure
  rw [measureReal_def, priorMeasureGLM_def, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hπ.integrable.integrableOn (ae_of_all _ hπ.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun β _ ↦ hπ.nonneg β),
    integral_indicator hS]

private lemma tendsto_gammaGLMComplementIntegral {n p : ℕ} {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Tendsto
      (fun ω : ℝ ↦ ∫ β : Fin p → ℝ,
        (gammaGLMBulkSet x ω)ᶜ.indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β)
      atTop (𝓝 0) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hmLim_pos : 0 < gammaGLMLimitMarginal ν c π x k :=
    gammaGLMLimitMarginal_pos hν0 hc0 hπ x hk
  have hprob : IsProbabilityMeasure (priorMeasureGLM π) := hπ.isProbabilityMeasure
  obtain ⟨C_tail, hC_tail, c_tail, hc_tail, hev_tail⟩ :=
    exists_measureReal_iUnion_abs_sum_mul_gt_half_eventually_le
      hπ.indep_priorMeasureGLM
      (fun j ↦ (measurable_pi_apply j).aestronglyMeasurable)
      hπ.subExp_priorMeasureGLM x
  obtain ⟨A_poly, hA_poly, s_poly, _, hev_poly⟩ :=
    exists_prod_outlier_mode_div_pdf_poly_log_bound hν hc0 hc hk
  set M_non : ℝ := ∏ i ∈ gammaGLMNonOutlierSet k,
    (Real.exp (-1) * ν) ^ ν / ((k i).obs 1 * Real.Gamma ν)
  have hM_non_pos : 0 < M_non := Finset.prod_pos fun i _ ↦
    div_pos (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hν0) _)
      (mul_pos ((k i).obs_pos (hk i) zero_lt_one) (Real.Gamma_pos_of_pos hν0))
  set B_const : ℝ := (M_non / gammaGLMLimitMarginal ν c π x k) * A_poly * C_tail
  have hev_log_tail : ∀ᶠ ω : ℝ in atTop,
      (priorMeasureGLM π).real (gammaGLMBulkSet x ω)ᶜ ≤
        C_tail * Real.exp (-c_tail * Real.log ω) := by
    filter_upwards [Real.tendsto_log_atTop.eventually hev_tail] with ω hω
    rwa [compl_gammaGLMBulkSet]
  have hbound : ∀ᶠ ω : ℝ in atTop,
      ∫ β : Fin p → ℝ,
        (gammaGLMBulkSet x ω)ᶜ.indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β ≤
        B_const * ((Real.log ω) ^ s_poly * Real.exp (-c_tail * Real.log ω)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hev_poly, hev_log_tail] with ω hω1 hpoly htail
    have hω0 : 0 < ω := zero_lt_one.trans hω1
    have hlogω : 0 < Real.log ω := Real.log_pos hω1
    set K_ω : ℝ := ∏ i ∈ gammaGLMOutlierSet k,
      ((Real.exp (-1) * ν) ^ ν / ((k i).obs ω * Real.Gamma ν)) /
        gammaGLMPDF ν c ((k i).obs ω)
    have hpt : ∀ β : Fin p → ℝ,
        (gammaGLMBulkSet x ω)ᶜ.indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β ≤
          (M_non / gammaGLMLimitMarginal ν c π x k * K_ω) *
            (gammaGLMBulkSet x ω)ᶜ.indicator π β := fun β ↦ by
      by_cases hβ : β ∈ (gammaGLMBulkSet x ω)ᶜ
      · rw [Set.indicator_of_mem hβ, Set.indicator_of_mem hβ, gammaGLMLimitPosteriorDensity_def]
        have h1 : gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β ≤
            M_non :=
          gammaGLMLikelihoodOn_le_mode_prod hν0 hc0 x
            (fun i _ ↦ (k i).obs_pos (hk i) zero_lt_one) β
        have h2 : gammaGLMOutlierRatioProd ν c x k ω β ≤ K_ω :=
          Finset.prod_le_prod₀
            (fun i _ ↦ div_nonneg
              (div_nonneg (gammaGLMPDF_nonneg hν0 hc0 _) (Real.exp_pos _).le)
              (gammaGLMPDF_nonneg hν0 hc0 _))
            (fun i _ ↦ div_le_div_of_nonneg_right
              (gammaGLMPDF_scale_le hν0 hc0 ((k i).obs_pos (hk i) hω0) (Real.exp_pos _))
              (gammaGLMPDF_nonneg hν0 hc0 _))
        have hprod_le : (π β *
            gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs 1) (gammaGLMNonOutlierSet k) β /
              gammaGLMLimitMarginal ν c π x k) * gammaGLMOutlierRatioProd ν c x k ω β ≤
            (π β * M_non / gammaGLMLimitMarginal ν c π x k) * K_ω :=
          mul_le_mul
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hπ.nonneg β)) hmLim_pos.le)
            h2 (gammaGLMOutlierRatioProd_nonneg hν0 hc0 x k ω β)
            (div_nonneg (mul_nonneg (hπ.nonneg β) hM_non_pos.le) hmLim_pos.le)
        exact hprod_le.trans_eq (by ring)
      · rw [Set.indicator_of_notMem hβ, Set.indicator_of_notMem hβ, mul_zero]
    have hS_meas : MeasurableSet (gammaGLMBulkSet x ω)ᶜ :=
      (measurableSet_gammaGLMBulkSet x ω).compl
    have hrhs_int : Integrable (fun β : Fin p → ℝ ↦
        (M_non / gammaGLMLimitMarginal ν c π x k * K_ω) *
          (gammaGLMBulkSet x ω)ᶜ.indicator π β) :=
      (hπ.integrable.indicator hS_meas).const_mul _
    have hlhs_meas : AEStronglyMeasurable (fun β : Fin p → ℝ ↦
        (gammaGLMBulkSet x ω)ᶜ.indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β) volume := by
      have hpLim_meas : Measurable (gammaGLMLimitPosteriorDensity ν c π x k) := by
        simp only [funext (gammaGLMLimitPosteriorDensity_def ν c π x k)]
        exact (hπ.measurable.mul (measurable_gammaGLMLikelihoodOn _ _ _ _ _)).div measurable_const
      exact ((hpLim_meas.mul (measurable_gammaGLMOutlierRatioProd ν c x k ω)).indicator
        hS_meas).aestronglyMeasurable
    have hlhs_nn : ∀ β : Fin p → ℝ, 0 ≤ (gammaGLMBulkSet x ω)ᶜ.indicator
        (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
          gammaGLMOutlierRatioProd ν c x k ω β) β := fun β ↦
      Set.indicator_nonneg (fun u _ ↦ mul_nonneg
        (gammaGLMLimitPosteriorDensity_nonneg hν0 hc0 hπ x hk u)
        (gammaGLMOutlierRatioProd_nonneg hν0 hc0 x k ω u)) β
    have hlhs_int : Integrable (fun β : Fin p → ℝ ↦
        (gammaGLMBulkSet x ω)ᶜ.indicator
          (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
            gammaGLMOutlierRatioProd ν c x k ω β) β) :=
      hrhs_int.mono' hlhs_meas (ae_of_all _ fun β ↦ by
        rw [Real.norm_of_nonneg (hlhs_nn β)]; exact hpt β)
    calc
      ∫ β : Fin p → ℝ,
          (gammaGLMBulkSet x ω)ᶜ.indicator
            (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
              gammaGLMOutlierRatioProd ν c x k ω β) β
          ≤ ∫ β : Fin p → ℝ,
              (M_non / gammaGLMLimitMarginal ν c π x k * K_ω) *
                (gammaGLMBulkSet x ω)ᶜ.indicator π β :=
            integral_mono hlhs_int hrhs_int hpt
      _ = (M_non / gammaGLMLimitMarginal ν c π x k * K_ω) *
            (priorMeasureGLM π).real (gammaGLMBulkSet x ω)ᶜ := by
            rw [integral_const_mul, integral_indicator_prior_eq_measureReal hπ hS_meas]
      _ ≤ (M_non / gammaGLMLimitMarginal ν c π x k * (A_poly * (Real.log ω) ^ s_poly)) *
            (C_tail * Real.exp (-c_tail * Real.log ω)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hpoly (div_nonneg hM_non_pos.le hmLim_pos.le))
              htail measureReal_nonneg (by positivity)
      _ = B_const * ((Real.log ω) ^ s_poly * Real.exp (-c_tail * Real.log ω)) := by
            dsimp only [B_const]; ring
  have hnn_ev : ∀ᶠ ω : ℝ in atTop, 0 ≤ ∫ β : Fin p → ℝ,
      (gammaGLMBulkSet x ω)ᶜ.indicator
        (fun β ↦ gammaGLMLimitPosteriorDensity ν c π x k β *
          gammaGLMOutlierRatioProd ν c x k ω β) β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω _
    exact integral_nonneg fun β ↦ Set.indicator_nonneg (fun u _ ↦ mul_nonneg
      (gammaGLMLimitPosteriorDensity_nonneg hν0 hc0 hπ x hk u)
      (gammaGLMOutlierRatioProd_nonneg hν0 hc0 x k ω u)) β
  have hrhs_tendsto : Tendsto
      (fun ω : ℝ ↦ B_const * ((Real.log ω) ^ s_poly * Real.exp (-c_tail * Real.log ω)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ s_poly * Real.exp (-c_tail * t)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s_poly c_tail hc_tail
    have hcomp : Tendsto (fun ω : ℝ ↦ (Real.log ω) ^ s_poly * Real.exp (-c_tail * Real.log ω))
        atTop (𝓝 0) := h1.comp Real.tendsto_log_atTop
    simpa only [mul_zero] using hcomp.const_mul B_const
  exact squeeze_zero' hnn_ev hbound hrhs_tendsto

/-! ### 3. Main robustness characterization theorem (`thm:robustnessGLM`) -/

/-- **Asymptotic marginal factorization for the heavy-tailed gamma GLM**:
for fixed `ν > 1` and `0 < c < √ν`, under `IsSubExponentialPriorGLM π` and valid observation
trajectories `k`, `m_ω(y) / ∏_{i ∈ O} f_{ν,c}(y_i(ω)) → m(y_{O^c})` as `ω → ∞`. -/
theorem tendsto_gammaGLMMarginal_div_prod_outliers {n p : ℕ} {ν c : ℝ} (hν : 1 < ν)
    (hc0 : 0 < c) (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ}
    (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Tendsto
      (fun ω : ℝ ↦ gammaGLMMarginal ν c π x k ω /
        ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω))
      atTop (𝓝 (gammaGLMLimitMarginal ν c π x k)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  set mLim : ℝ := gammaGLMLimitMarginal ν c π x k
  have hmLim_pos : 0 < mLim := gammaGLMLimitMarginal_pos hν0 hc0 hπ x hk
  have hf_ident : ∀ ω : ℝ, 0 < ω → ∀ β : Fin p → ℝ,
      gammaGLMLimitPosteriorDensity ν c π x k β * gammaGLMOutlierRatioProd ν c x k ω β =
        (π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β) /
          (mLim * ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω)) :=
    fun ω hω0 β ↦ by
      have hprod_pos : 0 < ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω) :=
        Finset.prod_pos fun i _ ↦ gammaGLMPDF_pos hν0 hc0 ((k i).obs_pos (hk i) hω0)
      have hrat_eq : gammaGLMOutlierRatioProd ν c x k ω β =
          gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs ω) (gammaGLMOutlierSet k) β /
            ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω) := by
        rw [gammaGLMOutlierRatioProd, gammaGLMLikelihoodOn_def, Finset.prod_div_distrib]
      dsimp only [mLim]
      rw [gammaGLMLimitPosteriorDensity_def, gammaGLMLikelihood_eq_mul_outliers, hrat_eq]
      field_simp [hmLim_pos.ne', hprod_pos.ne']
  have hI : Tendsto
      (fun ω : ℝ ↦ ∫ β : Fin p → ℝ,
        gammaGLMLimitPosteriorDensity ν c π x k β * gammaGLMOutlierRatioProd ν c x k ω β)
      atTop (𝓝 1) := by
    have hsum := (tendsto_gammaGLMBulkIntegral hν hc0 hc hπ x hk).add
      (tendsto_gammaGLMComplementIntegral hν hc0 hc hπ x hk)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω0
    set f : (Fin p → ℝ) → ℝ := fun β ↦
      gammaGLMLimitPosteriorDensity ν c π x k β * gammaGLMOutlierRatioProd ν c x k ω β
    have hf_fun : f = fun β ↦
        (π β * gammaGLMLikelihood ν c x (fun i ↦ (k i).obs ω) β) /
          (mLim * ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω)) :=
      funext (hf_ident ω hω0)
    have hf_int : Integrable f := by
      rw [hf_fun]
      exact (integrable_gammaGLMUnnormPosterior hν0 hc0 hπ x hk hω0).div_const _
    have hS_meas : MeasurableSet (gammaGLMBulkSet x ω) := measurableSet_gammaGLMBulkSet x ω
    rw [← integral_add (hf_int.indicator hS_meas) (hf_int.indicator hS_meas.compl)]
    refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
    exact congrFun (Set.indicator_self_add_compl (gammaGLMBulkSet x ω) f) β
  have hmul := hI.const_mul mLim
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω0
  have hprod_pos : 0 < ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω) :=
    Finset.prod_pos fun i _ ↦ gammaGLMPDF_pos hν0 hc0 ((k i).obs_pos (hk i) hω0)
  rw [funext (hf_ident ω hω0), integral_div, ← gammaGLMMarginal_def]
  field_simp [hmLim_pos.ne', hprod_pos.ne']

/-- **Pointwise posterior density convergence for the heavy-tailed gamma GLM**:
for fixed `ν > 1`, `0 < c < √ν`, `IsSubExponentialPriorGLM π`, valid trajectories `k`, and any
`β : Fin p → ℝ`, `π_ω(β ∣ y) → π(β ∣ y_{O^c})` as `ω → ∞`. -/
theorem tendsto_gammaGLMPosteriorDensity {n p : ℕ} {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid)
    (β : Fin p → ℝ) :
    Tendsto (fun ω : ℝ ↦ gammaGLMPosteriorDensity ν c π x k ω β) atTop
      (𝓝 (gammaGLMLimitPosteriorDensity ν c π x k β)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hmLim_pos : 0 < gammaGLMLimitMarginal ν c π x k :=
    gammaGLMLimitMarginal_pos hν0 hc0 hπ x hk
  have hmarg := tendsto_gammaGLMMarginal_div_prod_outliers hν hc0 hc hπ x hk
  have hquot : Tendsto
      (fun ω : ℝ ↦ gammaGLMLimitMarginal ν c π x k /
        (gammaGLMMarginal ν c π x k ω /
          ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω)))
      atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := gammaGLMLimitMarginal ν c π x k)).div
      hmarg hmLim_pos.ne'
    simpa only [Pi.div_def, div_self hmLim_pos.ne'] using hdiv
  have hrat := tendsto_gammaGLMOutlierRatioProd hν hc0 hc x hk β
  have hprod := (tendsto_const_nhds (x := gammaGLMLimitPosteriorDensity ν c π x k β)).mul
    (hquot.mul hrat)
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω0
  have hmω_pos : 0 < gammaGLMMarginal ν c π x k ω := gammaGLMMarginal_pos hν0 hc0 hπ x hk hω0
  have hout_pos : 0 < ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω) :=
    Finset.prod_pos fun i _ ↦ gammaGLMPDF_pos hν0 hc0 ((k i).obs_pos (hk i) hω0)
  have hrat_eq : gammaGLMOutlierRatioProd ν c x k ω β =
      gammaGLMLikelihoodOn ν c x (fun i ↦ (k i).obs ω) (gammaGLMOutlierSet k) β /
        ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω) := by
    rw [gammaGLMOutlierRatioProd, gammaGLMLikelihoodOn_def, Finset.prod_div_distrib]
  rw [gammaGLMPosteriorDensity_def, gammaGLMLimitPosteriorDensity_def,
    gammaGLMLikelihood_eq_mul_outliers, hrat_eq]
  field_simp [hmLim_pos.ne', hmω_pos.ne', hout_pos.ne']

/-- **`L¹` Scheffé posterior density convergence for the heavy-tailed gamma GLM**:
for fixed `ν > 1`, `0 < c < √ν`, `IsSubExponentialPriorGLM π`, and valid trajectories `k`,
`∫ β, |π_ω(β ∣ y) - π(β ∣ y_{O^c})| → 0` as `ω → ∞`. -/
theorem tendsto_integral_abs_sub_gammaGLMPosteriorDensity {n p : ℕ} {ν c : ℝ} (hν : 1 < ν)
    (hc0 : 0 < c) (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ}
    (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Tendsto
      (fun ω : ℝ ↦ ∫ β : Fin p → ℝ,
        |gammaGLMPosteriorDensity ν c π x k ω β - gammaGLMLimitPosteriorDensity ν c π x k β|)
      atTop (𝓝 0) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  let fPos : {r : ℝ // 0 < r} → (Fin p → ℝ) → ℝ :=
    fun ω β ↦ gammaGLMPosteriorDensity ν c π x k ω.1 β
  let gLim : (Fin p → ℝ) → ℝ := gammaGLMLimitPosteriorDensity ν c π x k
  have hl_cg : (Filter.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) atTop).IsCountablyGenerated :=
    Filter.comap.isCountablyGenerated _ _
  have hL1_sub : Tendsto (fun ω : {r : ℝ // 0 < r} ↦ ∫ β : Fin p → ℝ, ‖fPos ω β - gLim β‖)
      (Filter.comap Subtype.val atTop) (𝓝 0) :=
    MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
      (fun ω ↦ integrable_gammaGLMPosteriorDensity hν0 hc0 hπ x hk ω.2)
      (integrable_gammaGLMLimitPosteriorDensity hν0 hc0 hπ x hk)
      (fun ω ↦ ae_of_all _ (gammaGLMPosteriorDensity_nonneg hν0 hc0 hπ x hk ω.2))
      (ae_of_all _ fun β ↦ (tendsto_gammaGLMPosteriorDensity hν hc0 hc hπ x hk β).comp
        tendsto_comap)
      (by
        simp_rw [fPos, gLim,
          fun ω : {r : ℝ // 0 < r} ↦ integral_gammaGLMPosteriorDensity_eq_one hν0 hc0 hπ x hk ω.2,
          integral_gammaGLMLimitPosteriorDensity_eq_one hν0 hc0 hπ x hk]
        exact tendsto_const_nhds)
  rw [Metric.tendsto_nhds] at hL1_sub ⊢
  intro ε hε
  obtain ⟨t, ht, hsub⟩ := (Filter.eventually_comap.mp (hL1_sub ε hε)).exists_mem
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht] with ω hω0 hωt
  have hmem := hsub ω hωt ⟨ω, hω0⟩ rfl
  simpa only [fPos, gLim, Real.norm_eq_abs] using hmem

/-- **Weak convergence of posterior `ProbabilityMeasure` laws for the heavy-tailed gamma GLM**:
for fixed `ν > 1`, `0 < c < √ν`, `IsSubExponentialPriorGLM π`, and valid trajectories `k`, as
`ω → ∞` on `{ω : ℝ // 0 < ω}`, `gammaGLMPosteriorProbMeasure` converges weakly in
`ProbabilityMeasure (Fin p → ℝ)` to `gammaGLMLimitPosteriorProbMeasure`. -/
theorem tendsto_gammaGLMPosteriorProbMeasure {n p : ℕ} {ν c : ℝ} (hν : 1 < ν) (hc0 : 0 < c)
    (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ} (hπ : IsSubExponentialPriorGLM π)
    (x : Fin n → Fin p → ℝ) {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid) :
    Tendsto
      (fun ω : {r : ℝ // 0 < r} ↦
        gammaGLMPosteriorProbMeasure (zero_lt_one.trans hν) hc0 hπ x hk ω.1 ω.2)
      (Filter.comap Subtype.val atTop)
      (𝓝 (gammaGLMLimitPosteriorProbMeasure (zero_lt_one.trans hν) hc0 hπ x hk)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hl_cg : (Filter.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) atTop).IsCountablyGenerated :=
    Filter.comap.isCountablyGenerated _ _
  have hweak := MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (μ := (volume : Measure (Fin p → ℝ)))
    (l := Filter.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) atTop)
    (f := fun ω : {r : ℝ // 0 < r} ↦ gammaGLMPosteriorDensity ν c π x k ω.1)
    (g := gammaGLMLimitPosteriorDensity ν c π x k)
    (fun ω ↦ integrable_gammaGLMPosteriorDensity hν0 hc0 hπ x hk ω.2)
    (integrable_gammaGLMLimitPosteriorDensity hν0 hc0 hπ x hk)
    (fun ω ↦ ae_of_all _ (gammaGLMPosteriorDensity_nonneg hν0 hc0 hπ x hk ω.2))
    (ae_of_all _ (gammaGLMLimitPosteriorDensity_nonneg hν0 hc0 hπ x hk))
    (fun ω ↦ integral_gammaGLMPosteriorDensity_eq_one hν0 hc0 hπ x hk ω.2)
    (integral_gammaGLMLimitPosteriorDensity_eq_one hν0 hc0 hπ x hk)
    (ae_of_all _ fun β ↦ (tendsto_gammaGLMPosteriorDensity hν hc0 hc hπ x hk β).comp
      tendsto_comap)
  refine (hweak.congr fun ω ↦ ?_).trans_eq ?_
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure, coe_gammaGLMPosteriorProbMeasure,
      gammaGLMPosteriorMeasure_def]
  · congr 1

/-- **Bounded-continuous-function convergence of posterior expectations along `atTop` on `ℝ`**:
for fixed `ν > 1`, `0 < c < √ν`, `IsSubExponentialPriorGLM π`, valid trajectories `k`, and any
bounded continuous test function `φ : BoundedContinuousFunction (Fin p → ℝ) ℝ`,
`∫ β, φ β ∂gammaGLMPosteriorMeasure ν c π x k ω → ∫ β, φ β ∂gammaGLMLimitPosteriorMeasure ν c π x k`
as `ω → ∞`. -/
theorem tendsto_integral_bcf_gammaGLMPosteriorMeasure {n p : ℕ} {ν c : ℝ} (hν : 1 < ν)
    (hc0 : 0 < c) (hc : c < Real.sqrt ν) {π : (Fin p → ℝ) → ℝ}
    (hπ : IsSubExponentialPriorGLM π) (x : Fin n → Fin p → ℝ)
    {k : Fin n → GammaGLMOutlierKind} (hk : ∀ i, (k i).Valid)
    (φ : BoundedContinuousFunction (Fin p → ℝ) ℝ) :
    Tendsto
      (fun ω : ℝ ↦ ∫ β : Fin p → ℝ, φ β ∂gammaGLMPosteriorMeasure ν c π x k ω)
      atTop
      (𝓝 (∫ β : Fin p → ℝ, φ β ∂gammaGLMLimitPosteriorMeasure ν c π x k)) := by
  have hν0 : 0 < ν := zero_lt_one.trans hν
  have hL1 := tendsto_integral_abs_sub_gammaGLMPosteriorDensity hν hc0 hc hπ x hk
  have hLim_int : Integrable (gammaGLMLimitPosteriorDensity ν c π x k) :=
    integrable_gammaGLMLimitPosteriorDensity hν0 hc0 hπ x hk
  have hLim_meas : Measurable (gammaGLMLimitPosteriorDensity ν c π x k) := by
    simp only [funext (gammaGLMLimitPosteriorDensity_def ν c π x k)]
    exact (hπ.measurable.mul (measurable_gammaGLMLikelihoodOn _ _ _ _ _)).div measurable_const
  have hLim_eq : ∫ β : Fin p → ℝ, φ β ∂gammaGLMLimitPosteriorMeasure ν c π x k =
      ∫ β : Fin p → ℝ, φ β * gammaGLMLimitPosteriorDensity ν c π x k β := by
    rw [gammaGLMLimitPosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (f := fun β ↦ ENNReal.ofReal (gammaGLMLimitPosteriorDensity ν c π x k β))
      (ENNReal.measurable_ofReal.comp hLim_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal
      (gammaGLMLimitPosteriorDensity_nonneg hν0 hc0 hπ x hk β), mul_comm]
  rw [hLim_eq, tendsto_iff_norm_sub_tendsto_zero]
  set B : ℝ := ‖φ‖
  have hφ_le : ∀ β, |φ β| ≤ B := fun β ↦ by
    simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm β
  have hφ_ae : ∀ᵐ β : Fin p → ℝ ∂volume, ‖(φ : (Fin p → ℝ) → ℝ) β‖ ≤ B :=
    ae_of_all _ fun β ↦ φ.norm_coe_le_norm β
  have hbound : ∀ᶠ ω : ℝ in atTop,
      ‖(∫ β : Fin p → ℝ, φ β ∂gammaGLMPosteriorMeasure ν c π x k ω) -
        ∫ β : Fin p → ℝ, φ β * gammaGLMLimitPosteriorDensity ν c π x k β‖ ≤
        B * ∫ β : Fin p → ℝ,
          |gammaGLMPosteriorDensity ν c π x k ω β - gammaGLMLimitPosteriorDensity ν c π x k β| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω0
    have hω_int : Integrable (gammaGLMPosteriorDensity ν c π x k ω) :=
      integrable_gammaGLMPosteriorDensity hν0 hc0 hπ x hk hω0
    have hω_meas : Measurable (gammaGLMPosteriorDensity ν c π x k ω) := by
      simp only [funext (gammaGLMPosteriorDensity_def ν c π x k ω)]
      exact (hπ.measurable.mul (measurable_gammaGLMLikelihood _ _ _ _)).div measurable_const
    have hω_eq : ∫ β : Fin p → ℝ, φ β ∂gammaGLMPosteriorMeasure ν c π x k ω =
        ∫ β : Fin p → ℝ, φ β * gammaGLMPosteriorDensity ν c π x k ω β := by
      rw [gammaGLMPosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (f := fun β ↦ ENNReal.ofReal (gammaGLMPosteriorDensity ν c π x k ω β))
        (ENNReal.measurable_ofReal.comp hω_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal
        (gammaGLMPosteriorDensity_nonneg hν0 hc0 hπ x hk hω0 β), mul_comm]
    rw [hω_eq, ← integral_sub (hω_int.bdd_mul φ.continuous.aestronglyMeasurable hφ_ae)
      (hLim_int.bdd_mul φ.continuous.aestronglyMeasurable hφ_ae), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((hω_int.sub hLim_int).abs).const_mul B)
      (ae_of_all _ fun β ↦ ?_))
    dsimp only
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hφ_le β) (abs_nonneg _)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by simpa only [mul_zero] using hL1.const_mul B)

/-! ### 4. Concrete intended-domain witness (`p = 2` standard Gaussian product prior) -/

/-- Concrete non-vacuity witness on `p = 2` covariates and `n = 3` observations (one fixed
non-outlier, one large outlier, and one small outlier, with nontrivial design vectors, shape
`ν = 2 > 1`, and tuning constant `c = 1 < √2`), simultaneously inhabiting all three
`GammaGLMOutlierKind` regimes and all hypotheses and conclusions of the properness and robustness
characterization results for the heavy-tailed gamma GLM. -/
theorem exists_gammaGLM_robustness_witness :
    ∃ (ν c : ℝ) (π : (Fin 2 → ℝ) → ℝ) (x : Fin 3 → Fin 2 → ℝ)
      (k : Fin 3 → GammaGLMOutlierKind),
      1 < ν ∧ 0 < c ∧ c < Real.sqrt ν ∧
      IsSubExponentialPriorGLM π ∧
      (∀ i, (k i).Valid) ∧
      (gammaGLMOutlierSet k).Nonempty ∧
      (gammaGLMNonOutlierSet k).Nonempty ∧
      0 < gammaGLMLimitMarginal ν c π x k ∧
      (∀ ω > 0, 0 < gammaGLMMarginal ν c π x k ω) ∧
      Tendsto
        (fun ω : ℝ ↦ gammaGLMMarginal ν c π x k ω /
          ∏ i ∈ gammaGLMOutlierSet k, gammaGLMPDF ν c ((k i).obs ω))
        atTop (𝓝 (gammaGLMLimitMarginal ν c π x k)) ∧
      (∀ β : Fin 2 → ℝ,
        Tendsto (fun ω : ℝ ↦ gammaGLMPosteriorDensity ν c π x k ω β) atTop
          (𝓝 (gammaGLMLimitPosteriorDensity ν c π x k β))) ∧
      Tendsto
        (fun ω : ℝ ↦ ∫ β : Fin 2 → ℝ,
          |gammaGLMPosteriorDensity ν c π x k ω β - gammaGLMLimitPosteriorDensity ν c π x k β|)
        atTop (𝓝 0) := by
  let ν : ℝ := 2
  let c : ℝ := 1
  let π : (Fin 2 → ℝ) → ℝ := gaussianProductPriorGLM 2
  let x : Fin 3 → Fin 2 → ℝ := fun i j ↦ if j = 0 then 1 else (i : ℝ) + 1
  let k : Fin 3 → GammaGLMOutlierKind := ![.nonOutlier 1, .largeOutlier 2, .smallOutlier 3]
  have hν : 1 < ν := by norm_num [ν]
  have hc0 : 0 < c := by norm_num [c]
  have hc : c < Real.sqrt ν := by
    dsimp only [ν, c]
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hπ : IsSubExponentialPriorGLM π := isSubExponentialPriorGLM_gaussianProductPriorGLM 2
  have hk : ∀ i : Fin 3, (k i).Valid := by
    intro i
    fin_cases i <;> simp [k]
  have hout : (gammaGLMOutlierSet k).Nonempty := ⟨1, by simp [k]⟩
  have hnon : (gammaGLMNonOutlierSet k).Nonempty := ⟨0, by simp [k]⟩
  refine ⟨ν, c, π, x, k, hν, hc0, hc, hπ, hk, hout, hnon,
    gammaGLMLimitMarginal_pos (zero_lt_one.trans hν) hc0 hπ x hk,
    fun ω hω ↦ gammaGLMMarginal_pos (zero_lt_one.trans hν) hc0 hπ x hk hω,
    tendsto_gammaGLMMarginal_div_prod_outliers hν hc0 hc hπ x hk,
    tendsto_gammaGLMPosteriorDensity hν hc0 hc hπ x hk,
    tendsto_integral_abs_sub_gammaGLMPosteriorDensity hν hc0 hc hπ x hk⟩

end Papers.arxiv_2501_06349

end
