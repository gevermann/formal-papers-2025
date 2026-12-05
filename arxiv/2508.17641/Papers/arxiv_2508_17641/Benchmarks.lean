/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2508_17641.APDAGD
public import Papers.arxiv_2508_17641.ContinuousBridge
public import Papers.arxiv_2508_17641.DualCalculus
public import Papers.arxiv_2508_17641.StabilityAndConvergence

/-!
# Numerical Experiments and Source Discrepancy Counterexamples for Entropic MOT

Formalizes Section 6 (`\label{sec: experiments}`, lines 582–640) of
Tang–Shavlovsky–Rahmanian–Xiao–Ying, *An efficient algorithm for entropic optimal transport
under martingale-type constraints* (`arXiv:2508.17641`,
`main.tex`), together with compiling counterexamples documenting
the paper's source discrepancies, in `namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Continuation**: `geomEtaCount`, `geomEtaLevel`, `geomEtaLevel_pos`,
  `strictMono_geomEtaLevel`, `le_geomEtaLevel_geomEtaCount`, `geomEtaLevel_pred_lt`,
  `geomEta_experiment_params`.
- **Exp. 1 (Option pricing)**: `optionPayoffCost`, `optionPayoffCost_lipschitz`,
  `exists_mem_motApproxFeasible_optionPayoff`, `optionPricing_approx_error_le`, `unif01ToL1`,
  `unif01Measure`, `unif01QuantGrid`, `wassersteinEDist_unif01Measure_uniformProbMeasure_le`,
  `optionPricing_unif01_quantization_error_le`.
- **Exp. 2 (Balance)**: `balanceVec`, `balanceV`, `balanceW`, `uniformMarg`,
  `sum_balanceVec_eq_zero`, `balance_product_plan_exact_feasible`,
  `balance_motSlackStrictFeasible_nonempty`, `balance_exists_dualMax_and_unique_entropicOpt`,
  `balance_experiment_witness`.
- **Exp. 3 (NDCG)**: `ndcgCost`, `diversityThreshold`, `ndcg_smot_strictFeasible_of_avg_gt`,
  `ndcg_doublyStochastic_smot_strictFeasible_of_avg_gt`, `ndcg_experiment_witness`.
- **Errata**: `apdagd_last_iter_erratum_counterexample`, `motSlackNegEntropy`,
  `entropy_radius_bound_counterexample`.
-/

public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Geometric Regularization Continuation Schedule -/
section ContinuationSchedule

/-- Number of geometric continuation levels `N_η = ⌈log₂(η / η₀)⌉`. -/
def geomEtaCount (η₀ η : ℝ) : ℕ := Nat.ceil (Real.logb 2 (η / η₀))
/-- Definitional equation for `geomEtaCount`. -/
theorem geomEtaCount_def :
    geomEtaCount = fun η₀ η : ℝ ↦ Nat.ceil (Real.logb 2 (η / η₀)) := (rfl)
/-- Applied formula for `geomEtaCount`. -/
@[simp, grind =]
theorem geomEtaCount_apply (η₀ η : ℝ) :
    geomEtaCount η₀ η = Nat.ceil (Real.logb 2 (η / η₀)) := (rfl)

/-- Geometric regularization level `η_l = 2 ^ l * η₀` at stage `l`. -/
def geomEtaLevel (η₀ : ℝ) (l : ℕ) : ℝ := 2 ^ l * η₀
/-- Definitional equation for `geomEtaLevel`. -/
theorem geomEtaLevel_def (η₀ : ℝ) : geomEtaLevel η₀ = fun l : ℕ ↦ 2 ^ l * η₀ := (rfl)
/-- Applied formula for `geomEtaLevel`. -/
@[simp, grind =]
theorem geomEtaLevel_apply (η₀ : ℝ) (l : ℕ) : geomEtaLevel η₀ l = 2 ^ l * η₀ := (rfl)

/-- Base level `geomEtaLevel η₀ 0 = η₀`. -/
theorem geomEtaLevel_zero (η₀ : ℝ) : geomEtaLevel η₀ 0 = η₀ := by
  simp only [geomEtaLevel_apply, pow_zero, one_mul]
/-- Doubling recurrence `η_{l+1} = 2 * η_l`. -/
theorem geomEtaLevel_succ (η₀ : ℝ) (l : ℕ) :
    geomEtaLevel η₀ (l + 1) = 2 * geomEtaLevel η₀ l := by
  simp only [geomEtaLevel_apply, pow_succ']; ring
/-- Strict positivity of every geometric continuation level when `0 < η₀`. -/
theorem geomEtaLevel_pos {η₀ : ℝ} (hη₀ : 0 < η₀) (l : ℕ) : 0 < geomEtaLevel η₀ l := by
  rw [geomEtaLevel_apply]; positivity
/-- Strict monotonicity of the geometric continuation schedule when `0 < η₀`. -/
theorem strictMono_geomEtaLevel {η₀ : ℝ} (hη₀ : 0 < η₀) : StrictMono (geomEtaLevel η₀) :=
  strictMono_nat_of_lt_succ fun l ↦ by rw [geomEtaLevel_succ]; linarith [geomEtaLevel_pos hη₀ l]
/-- At `N_η = geomEtaCount η₀ η`, `geomEtaLevel η₀ N_η ≥ η` when `0 < η₀ ≤ η`. -/
theorem le_geomEtaLevel_geomEtaCount {η₀ η : ℝ} (hη₀ : 0 < η₀) (hη : η₀ ≤ η) :
    η ≤ geomEtaLevel η₀ (geomEtaCount η₀ η) := by
  have hceil : Real.logb 2 (η / η₀) ≤ (geomEtaCount η₀ η : ℝ) := by
    rw [geomEtaCount_apply]; exact Nat.le_ceil _
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hη₀.trans_le hη) hη₀),
    Real.rpow_natCast] at hrpow
  rw [geomEtaLevel_apply]; exact (div_le_iff₀ hη₀).mp hrpow
/-- When `0 < η₀ < η`, `geomEtaCount η₀ η ≥ 1` and the penultimate level is strictly below `η`. -/
theorem geomEtaLevel_pred_lt {η₀ η : ℝ} (hη₀ : 0 < η₀) (hη : η₀ < η) :
    0 < geomEtaCount η₀ η ∧ geomEtaLevel η₀ (geomEtaCount η₀ η - 1) < η := by
  have hlog_pos : 0 < Real.logb 2 (η / η₀) :=
    Real.logb_pos (by norm_num) ((one_lt_div hη₀).mpr hη)
  have hceil_pos : 0 < ⌈Real.logb 2 (η / η₀)⌉₊ := Nat.ceil_pos.mpr hlog_pos
  have hsub_lt : ((geomEtaCount η₀ η - 1 : ℕ) : ℝ) < Real.logb 2 (η / η₀) := by
    rw [geomEtaCount_apply, Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hlog_pos.le]
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hsub_lt
  rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hη₀.trans hη) hη₀),
    Real.rpow_natCast] at hrpow
  refine ⟨hceil_pos, ?_⟩; rw [geomEtaLevel_apply]; exact (lt_div_iff₀ hη₀).mp hrpow
/-- Experimental continuation parameters `η₀ = 25 / 2` and `η = 1200`: `N_η = 7` with
`η_6 = 800 < 1200 < 1600 = η_7`. -/
theorem geomEta_experiment_params :
    geomEtaCount (25 / 2) 1200 = 7 ∧ geomEtaLevel (25 / 2) 0 = 25 / 2 ∧
      geomEtaLevel (25 / 2) 6 = 800 ∧ geomEtaLevel (25 / 2) 7 = 1600 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt6 : (6 : ℝ) < Real.logb 2 (1200 / (25 / 2)) := by
    rw [Real.logb, lt_div_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hle7 : Real.logb 2 (1200 / (25 / 2)) ≤ 7 := by
    rw [Real.logb, div_le_iff₀ hlog2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨?_, by simp, by norm_num [geomEtaLevel_apply], by norm_num [geomEtaLevel_apply]⟩
  rw [geomEtaCount_apply]
  exact Nat.le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle7))
    (Nat.lt_ceil.mpr (by exact_mod_cast hgt6))
end ContinuationSchedule

/-! ### 2. Experiment 1: Option Pricing under Martingale Condition -/
section OptionPricing

/-- Option-pricing payoff cost `c(x, y) = ‖x - y‖₁` on `EuclideanL1 d`. -/
def optionPayoffCost {d : Type*} [Fintype d] (x y : EuclideanL1 d) : ℝ := dist x y
/-- Definitional equation for `optionPayoffCost`. -/
theorem optionPayoffCost_def {d : Type*} [Fintype d] :
    (optionPayoffCost (d := d)) = fun x y ↦ dist x y := (rfl)
/-- Applied formula for `optionPayoffCost`. -/
@[simp, grind =]
theorem optionPayoffCost_apply {d : Type*} [Fintype d] (x y : EuclideanL1 d) :
    optionPayoffCost x y = dist x y := (rfl)
/-- In dimension `1` (`d = Fin 1`), `optionPayoffCost x y = |x 0 - y 0|`. -/
theorem optionPayoffCost_fin_one (x y : EuclideanL1 (Fin 1)) :
    optionPayoffCost x y = |x 0 - y 0| := by
  rw [optionPayoffCost_apply, PiLp.dist_eq_of_L1]; simp only [Fin.sum_univ_one, Real.dist_eq]
/-- `optionPayoffCost` is jointly `1`-Lipschitz on `EuclideanL1 d × EuclideanL1 d`. -/
theorem optionPayoffCost_lipschitz {d : Type*} [Fintype d] (x₁ x₂ y₁ y₂ : EuclideanL1 d) :
    |optionPayoffCost x₁ y₁ - optionPayoffCost x₂ y₂| ≤ 1 * (dist x₁ x₂ + dist y₁ y₂) := by
  rw [optionPayoffCost_apply, optionPayoffCost_apply, one_mul]
  have h2 : |dist x₂ y₁ - dist x₂ y₂| ≤ dist y₁ y₂ := by
    rw [dist_comm x₂ y₁, dist_comm x₂ y₂]; exact abs_dist_sub_le y₁ y₂ x₂
  exact (by simpa [sub_add_sub_cancel] using
      abs_add_le (dist x₁ y₁ - dist x₂ y₁) (dist x₂ y₁ - dist x₂ y₂) :
      |dist x₁ y₁ - dist x₂ y₂| ≤ |dist x₁ y₁ - dist x₂ y₁| + |dist x₂ y₁ - dist x₂ y₂|).trans
    (add_le_add (abs_dist_sub_le x₁ x₂ y₁) h2)

/-- Approximate MOT feasibility and `ε`-error witness for `optionPayoffCost` when
`W₁(μ, μ̂) + W₁(ν, ν̂) ≤ ε`. -/
theorem exists_mem_motApproxFeasible_optionPayoff
    {ι κ δ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    {r : ι → ℝ} {c : κ → ℝ} (hr : MeasureTheory.IsWeightVec r) (hc : MeasureTheory.IsWeightVec c)
    (w : ι → EuclideanL1 δ) (v : κ → EuclideanL1 δ)
    {μ ν : Measure (EuclideanL1 δ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} (hπ : IsContinuousMartingaleCoupling π μ ν)
    {ε : ℝ} (hε : (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal ≤ ε) :
    let V : Matrix κ δ ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix ι δ ℝ := Matrix.of fun i k ↦ r i * w i k
    let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ optionPayoffCost (w i) (v j)
    ∃ P ∈ motApproxFeasible r c V W ε,
      |matrixDot C P - ∫ p, optionPayoffCost p.1 p.2 ∂π| ≤ ε := by
  obtain ⟨P, hP_mem, hP_err⟩ := exists_mem_motApproxFeasible_and_cost_error hr hc w v hμ hν hπ hε
  exact ⟨P, hP_mem, by simpa only [one_mul] using
    (hP_err zero_le_one optionPayoffCost optionPayoffCost_lipschitz).2⟩
/-- Option-pricing LP approximation upper bound: `sInf (matrixDot C '' motApproxFeasible ...) ≤
∫ p, optionPayoffCost p.1 p.2 ∂π + ε`. -/
theorem optionPricing_approx_error_le
    {ι κ δ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    {r : ι → ℝ} {c : κ → ℝ} (hr : MeasureTheory.IsWeightVec r) (hc : MeasureTheory.IsWeightVec c)
    (w : ι → EuclideanL1 δ) (v : κ → EuclideanL1 δ)
    {μ ν : Measure (EuclideanL1 δ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanL1 δ × EuclideanL1 δ)} (hπ : IsContinuousMartingaleCoupling π μ ν)
    {ε : ℝ} (hε : (TauCeti.wassersteinEDist 1 μ (MeasureTheory.finiteProbMeasure w r) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal ≤ ε) :
    let V : Matrix κ δ ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix ι δ ℝ := Matrix.of fun i k ↦ r i * w i k
    let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ optionPayoffCost (w i) (v j)
    sInf (matrixDot C '' motApproxFeasible r c V W ε) ≤
      ∫ p, optionPayoffCost p.1 p.2 ∂π + ε := by
  simpa only [one_mul] using sInf_motApproxFeasible_le_integral_add hr hc w v hμ hν hπ hε
    zero_le_one optionPayoffCost optionPayoffCost_lipschitz

/-- Isometric embedding `t ↦ (t)` from `ℝ` into `EuclideanL1 (Fin 1)`. -/
def unif01ToL1 (t : ℝ) : EuclideanL1 (Fin 1) := WithLp.toLp 1 (fun _ ↦ t)
/-- Definitional equation for `unif01ToL1`. -/
theorem unif01ToL1_def : unif01ToL1 = fun t : ℝ ↦ WithLp.toLp 1 (fun _ : Fin 1 ↦ t) := (rfl)
/-- Coordinate evaluation of `unif01ToL1`. -/
@[simp, grind =]
theorem unif01ToL1_apply (t : ℝ) (k : Fin 1) : unif01ToL1 t k = t := (rfl)
private lemma dist_unif01ToL1 (s t : ℝ) : dist (unif01ToL1 s) (unif01ToL1 t) = |s - t| := by
  rw [PiLp.dist_eq_of_L1]; simp [Real.dist_eq, unif01ToL1_apply]
private lemma measurable_unif01ToL1 : Measurable unif01ToL1 :=
  (continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun _ hy ↦ by simpa only [dist_unif01ToL1, Real.dist_eq] using hy⟩).measurable

/-- Uniform probability measure `Unif([0, 1])` on `EuclideanL1 (Fin 1)`. -/
def unif01Measure : Measure (EuclideanL1 (Fin 1)) :=
  (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).map unif01ToL1
/-- Definitional equation for `unif01Measure`. -/
theorem unif01Measure_def :
    unif01Measure = (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).map unif01ToL1 := (rfl)
/-- Uniform `n`-bin midpoint quantization grid on `[0, 1]` inside `EuclideanL1 (Fin 1)`. -/
def unif01QuantGrid (n : ℕ) : Fin n → EuclideanL1 (Fin 1) :=
  fun i : Fin n ↦ unif01ToL1 (((i : ℝ) + 1 / 2) / (n : ℝ))
/-- Definitional equation for `unif01QuantGrid`. -/
theorem unif01QuantGrid_def (n : ℕ) :
    unif01QuantGrid n = fun i : Fin n ↦ unif01ToL1 (((i : ℝ) + 1 / 2) / (n : ℝ)) := (rfl)
/-- Applied formula for `unif01QuantGrid`. -/
@[simp, grind =]
theorem unif01QuantGrid_apply (n : ℕ) (i : Fin n) :
    unif01QuantGrid n i = unif01ToL1 (((i : ℝ) + 1 / 2) / (n : ℝ)) := (rfl)

/-- `unif01Measure` is a Borel probability measure on `EuclideanL1 (Fin 1)`. -/
theorem isProbabilityMeasure_unif01Measure : IsProbabilityMeasure unif01Measure :=
  ⟨by rw [unif01Measure_def, Measure.map_apply measurable_unif01ToL1 MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
/-- `unif01Measure` has finite first moment. -/
theorem hasFiniteMoment_unif01Measure : TauCeti.HasFiniteMoment 1 unif01Measure := by
  have : IsProbabilityMeasure unif01Measure := isProbabilityMeasure_unif01Measure
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
    (s := Metric.closedBall (unif01ToL1 0) 1) (unif01ToL1 0) Metric.isBounded_closedBall ?_
  rw [unif01Measure_def, ae_map_iff measurable_unif01ToL1.aemeasurable
    (show MeasurableSet {y : EuclideanL1 (Fin 1) | y ∈ Metric.closedBall (unif01ToL1 0) 1} from
      Metric.isClosed_closedBall.measurableSet), ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun t ⟨ht0, ht1⟩ ↦ by
    rw [Metric.mem_closedBall, dist_unif01ToL1, sub_zero, abs_of_nonneg ht0]; exact ht1

/-- Exact $W_1$ quantization bound for `Unif([0, 1])` at scale `n`:
`W₁(unif01Measure, uniformProbMeasure (unif01QuantGrid n)) ≤ 1 / (2 * n)`. -/
theorem wassersteinEDist_unif01Measure_uniformProbMeasure_le {n : ℕ} (hn : 0 < n) :
    TauCeti.wassersteinEDist 1 unif01Measure
        (MeasureTheory.uniformProbMeasure (unif01QuantGrid n)) ≤
      ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let cell (i : Fin n) : Set ℝ := Set.Ico ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))
  have hcell_disj : Pairwise fun i j ↦ Disjoint (cell i) (cell j) := fun i j hij ↦ by
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    linarith [hti.2, htj.1, div_le_div_of_nonneg_right (by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)
      hn_pos.le]
  have hunion : (⋃ i : Fin n, cell i) = Set.Ico (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_iUnion, cell, Set.mem_Ico]
    refine ⟨fun ⟨i, hlo, hhi⟩ ↦ ⟨le_trans (by positivity) hlo,
        hhi.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast i.isLt))⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    let k := Nat.floor (t * (n : ℝ))
    have hk_lt : k < n := by
      have h : (k : ℝ) < n := (Nat.floor_le (mul_nonneg ht0 hn_pos.le)).trans_lt (by nlinarith)
      exact_mod_cast h
    exact ⟨⟨k, hk_lt⟩, (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg ht0 hn_pos.le)),
      (lt_div_iff₀ hn_pos).mpr (Nat.lt_floor_add_one (t * (n : ℝ)))⟩
  have hres_sum : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) =
      ∑ i : Fin n, MeasureTheory.volume.restrict (cell i) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm, ← hunion,
      Measure.restrict_iUnion hcell_disj (fun _ ↦ measurableSet_Ico), Measure.sum_fintype]
  have hvol (i : Fin n) : MeasureTheory.volume (cell i) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    dsimp [cell]; rw [Real.volume_Ico]; congr 1; field_simp; ring
  let f (i : Fin n) (t : ℝ) := (unif01ToL1 t, unif01QuantGrid n i)
  have hf_m (i : Fin n) : Measurable (f i) := measurable_unif01ToL1.prodMk measurable_const
  let σ := ∑ i : Fin n, (MeasureTheory.volume.restrict (cell i)).map (f i)
  have hfst : σ.fst = unif01Measure := by
    rw [Measure.fst, Measure.map_finset_sum' measurable_fst.aemeasurable]
    have ht (i : Fin n) : ((MeasureTheory.volume.restrict (cell i)).map (f i)).map Prod.fst =
        (MeasureTheory.volume.restrict (cell i)).map unif01ToL1 := by
      rw [Measure.map_map measurable_fst (hf_m i)]; rfl
    simp_rw [ht]
    rw [← Measure.map_finset_sum' measurable_unif01ToL1.aemeasurable, ← hres_sum,
      unif01Measure_def]
  have hsnd : σ.snd = MeasureTheory.uniformProbMeasure (unif01QuantGrid n) := by
    rw [Measure.snd, Measure.map_finset_sum' measurable_snd.aemeasurable,
      MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_map measurable_snd (hf_m i)]
    change (MeasureTheory.volume.restrict (cell i)).map (fun _ ↦ unif01QuantGrid n i) = _
    rw [Measure.map_const, Measure.restrict_apply_univ, hvol i, Fintype.card_fin]
  have hW_le := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist one_ne_zero
    ENNReal.one_ne_top ⟨hfst, hsnd⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW_le
  refine hW_le.trans ?_; rw [lintegral_finsetSum_measure]
  have hterm_le (i : Fin n) :
      ∫⁻ z, edist z.1 z.2 ∂((MeasureTheory.volume.restrict (cell i)).map (f i)) ≤
        ENNReal.ofReal (1 / (2 * (n : ℝ))) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [lintegral_map measurable_edist (hf_m i)]
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (cell i)),
        edist (unif01ToL1 t) (unif01QuantGrid n i) ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) := by
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [edist_dist, unif01QuantGrid_apply, dist_unif01ToL1]
      refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [ht.1, show -(1 / (2 * (n : ℝ))) =
          (i : ℝ) / (n : ℝ) - ((i : ℝ) + 1 / 2) / (n : ℝ) by field_simp; ring]
      · linarith [ht.2, show ((i : ℝ) + 1) / (n : ℝ) - ((i : ℝ) + 1 / 2) / (n : ℝ) =
          1 / (2 * (n : ℝ)) by field_simp; ring]
    exact (lintegral_mono_ae hae).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ, hvol i])
  refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm (n : ℝ≥0∞), mul_assoc,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one, mul_one]

/-- Option pricing LP approximation guarantee under `n`-bin uniform quantization of `Unif([0, 1])`
and any target quantization with `W₁(ν, ν̂) ≤ 1 / n` at tolerance `ε = 2 / n` (`0.0025` at
`n = 800`). -/
theorem optionPricing_unif01_quantization_error_le {n : ℕ} (hn : 0 < n) {κ : Type*} [Fintype κ]
    {c : κ → ℝ} (hc : MeasureTheory.IsWeightVec c) (v : κ → EuclideanL1 (Fin 1))
    {ν : Measure (EuclideanL1 (Fin 1))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 1 ν)
    (hWν : TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c) ≤
      ENNReal.ofReal (1 / (n : ℝ)))
    {π : Measure (EuclideanL1 (Fin 1) × EuclideanL1 (Fin 1))}
    (hπ : IsContinuousMartingaleCoupling π unif01Measure ν) :
    let w := unif01QuantGrid n
    let r := fun _ : Fin n ↦ (n : ℝ)⁻¹
    let V : Matrix κ (Fin 1) ℝ := Matrix.of fun j k ↦ v j k
    let W : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i k ↦ r i * w i k
    let C : Matrix (Fin n) κ ℝ := Matrix.of fun i j ↦ |v j 0 - w i 0|
    sInf (matrixDot C '' motApproxFeasible r c V W (2 / (n : ℝ))) ≤
      ∫ p, |p.1 0 - p.2 0| ∂π + 2 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty κ := hc.nonempty
  have : IsProbabilityMeasure unif01Measure := isProbabilityMeasure_unif01Measure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : MeasureTheory.IsWeightVec (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
    simpa only [Fintype.card_fin] using MeasureTheory.isWeightVec_uniform (ι := Fin n)
  have hWμ : TauCeti.wassersteinEDist 1 unif01Measure
      (MeasureTheory.finiteProbMeasure (unif01QuantGrid n) (fun _ : Fin n ↦ (n : ℝ)⁻¹)) ≤
      ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [show (fun _ : Fin n ↦ (n : ℝ)⁻¹) = fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹ by simp,
      ← MeasureTheory.uniformProbMeasure_def]
    exact (wassersteinEDist_unif01Measure_uniformProbMeasure_le hn).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith)))
  have hε : (TauCeti.wassersteinEDist 1 unif01Measure
      (MeasureTheory.finiteProbMeasure (unif01QuantGrid n) (fun _ : Fin n ↦ (n : ℝ)⁻¹)) +
      TauCeti.wassersteinEDist 1 ν (MeasureTheory.finiteProbMeasure v c)).toReal ≤
      2 / (n : ℝ) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((add_le_add hWμ hWν).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hC : (Matrix.of fun i j ↦ optionPayoffCost (unif01QuantGrid n i) (v j)) =
      Matrix.of fun i j ↦ |v j 0 - unif01QuantGrid n i 0| := by
    ext i j; rw [Matrix.of_apply, Matrix.of_apply, optionPayoffCost_fin_one, abs_sub_comm]
  have hint : ∫ p, optionPayoffCost p.1 p.2 ∂π = ∫ p, |p.1 0 - p.2 0| ∂π :=
    integral_congr_ae (.of_forall fun p ↦ optionPayoffCost_fin_one p.1 p.2)
  have hbound := optionPricing_approx_error_le hr hc (unif01QuantGrid n) v
    hasFiniteMoment_unif01Measure hν hπ hε
  dsimp only at hbound; rwa [hC, hint] at hbound
end OptionPricing

/-! ### 3. Experiment 2: Resource Allocation under Balance Constraints -/
section BalanceConstraint

/-- Subgroup balance constraint vector `(n / |S_A|) 1_{S_A} - (n / |S_B|) 1_{S_B}` on `n`. -/
def balanceVec {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n) : n → ℝ :=
  fun i ↦ (if i ∈ S_A then (Fintype.card n : ℝ) / (S_A.card : ℝ) else 0) -
    (if i ∈ S_B then (Fintype.card n : ℝ) / (S_B.card : ℝ) else 0)
/-- Definitional equation for `balanceVec`. -/
theorem balanceVec_def {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n) :
    balanceVec S_A S_B = fun i ↦
      (if i ∈ S_A then (Fintype.card n : ℝ) / (S_A.card : ℝ) else 0) -
        (if i ∈ S_B then (Fintype.card n : ℝ) / (S_B.card : ℝ) else 0) := (rfl)
/-- Applied formula for `balanceVec`. -/
@[simp, grind =]
theorem balanceVec_apply {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n) (i : n) :
    balanceVec S_A S_B i =
      (if i ∈ S_A then (Fintype.card n : ℝ) / (S_A.card : ℝ) else 0) -
        (if i ∈ S_B then (Fintype.card n : ℝ) / (S_B.card : ℝ) else 0) := (rfl)

/-- Balance constraint matrix `V ∈ ℝ^{|n| × 1}` for Experiment 2 (`P * V = 0`). -/
def balanceV {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n) : Matrix n (Fin 1) ℝ :=
  Matrix.of fun j _ ↦ balanceVec S_A S_B j
/-- Definitional equation for `balanceV`. -/
theorem balanceV_def {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n) :
    balanceV S_A S_B = Matrix.of fun j _ ↦ balanceVec S_A S_B j := (rfl)
/-- Applied entry formula for `balanceV`. -/
@[simp, grind =]
theorem balanceV_apply {n : Type*} [Fintype n] [DecidableEq n] (S_A S_B : Finset n)
    (j : n) (k : Fin 1) :
    balanceV S_A S_B j k =
      (if j ∈ S_A then (Fintype.card n : ℝ) / (S_A.card : ℝ) else 0) -
        (if j ∈ S_B then (Fintype.card n : ℝ) / (S_B.card : ℝ) else 0) := (rfl)

/-- Zero right-hand side matrix `W = 0 ∈ ℝ^{|n| × 1}` for the subgroup balance constraint. -/
def balanceW (n : Type*) : Matrix n (Fin 1) ℝ := 0
/-- Definitional equation for `balanceW`. -/
theorem balanceW_def (n : Type*) : balanceW n = 0 := (rfl)
/-- Applied entry formula for `balanceW`. -/
@[simp, grind =]
theorem balanceW_apply (n : Type*) (i : n) (k : Fin 1) : balanceW n i k = 0 := (rfl)

/-- Uniform marginal vector `(|n| : ℝ)⁻¹` on `n`. -/
def uniformMarg (n : Type*) [Fintype n] : n → ℝ := fun _ ↦ (Fintype.card n : ℝ)⁻¹
/-- Definitional equation for `uniformMarg`. -/
theorem uniformMarg_def (n : Type*) [Fintype n] :
    uniformMarg n = fun _ ↦ (Fintype.card n : ℝ)⁻¹ := (rfl)
/-- Applied entry formula for `uniformMarg`. -/
@[simp, grind =]
theorem uniformMarg_apply (n : Type*) [Fintype n] (i : n) :
    uniformMarg n i = (Fintype.card n : ℝ)⁻¹ := (rfl)

/-- The balance vector has total sum zero whenever both subgroups `S_A` and `S_B` are nonempty. -/
theorem sum_balanceVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {S_A S_B : Finset n}
    (hA : S_A.Nonempty) (hB : S_B.Nonempty) : ∑ i, balanceVec S_A S_B i = 0 := by
  simp only [balanceVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne'),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hB.card_pos.ne'), sub_self]

/-- The rank-1 uniform coupling `P₀ i j = (|n| : ℝ)⁻¹ ^ 2` is always exact-MOT feasible for the
subgroup balance constraint whenever `S_A` and `S_B` are nonempty. -/
theorem balance_product_plan_exact_feasible {n : Type*} [Fintype n] [DecidableEq n]
    {S_A S_B : Finset n} (hA : S_A.Nonempty) (hB : S_B.Nonempty) :
    (Matrix.of fun (_ _ : n) ↦ (Fintype.card n : ℝ)⁻¹ ^ 2) ∈
      motExactFeasible (uniformMarg n) (uniformMarg n) (balanceV S_A S_B) (balanceW n) := by
  have : Nonempty n := ⟨hA.choose⟩
  have hn0 : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine mem_motExactFeasible_iff.mpr ⟨fun _ _ ↦ sq_nonneg _, ?_, ?_⟩
  · refine (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;>
      · simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          uniformMarg_apply]; field_simp [hn0]
  · ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, balanceV_apply, balanceW_apply,
      ← Finset.mul_sum]
    have hsum : ∑ j, ((if j ∈ S_A then (Fintype.card n : ℝ) / (S_A.card : ℝ) else 0) -
        if j ∈ S_B then (Fintype.card n : ℝ) / (S_B.card : ℝ) else 0) = 0 := by
      simpa only [balanceVec_apply] using sum_balanceVec_eq_zero hA hB
    rw [hsum, mul_zero]

/-- For every `ε > 0` and nonempty subgroups `S_A, S_B`, the entropic MOT slack polytope for the
balance problem is strictly feasible. -/
theorem balance_motSlackStrictFeasible_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    {S_A S_B : Finset n} (hA : S_A.Nonempty) (hB : S_B.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (motSlackStrictFeasible (uniformMarg n) (uniformMarg n) (balanceV S_A S_B)
      (balanceW n) ε).Nonempty := by
  have : Nonempty n := ⟨hA.choose⟩
  let P₀ : Matrix n n ℝ := Matrix.of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹ ^ 2
  obtain ⟨_, hP₀marg, hP₀V⟩ :=
    mem_motExactFeasible_iff.mp (balance_product_plan_exact_feasible hA hB)
  have hP₀pos : ∀ i j, 0 < P₀ i j := fun _ _ ↦
    pow_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) 2
  have hPl1 : matrixL1Norm (P₀ * balanceV S_A S_B - balanceW n) < ε := by
    rwa [balanceW_def, sub_zero, hP₀V, balanceW_def, matrixL1Norm_zero]
  obtain ⟨z, hz⟩ := exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos
    ⟨P₀, hP₀pos, hP₀marg, hPl1⟩
  exact ⟨unpackMotVar z, mem_entropicLpStrictFeasible_motConstraintMatrix_iff.mp hz⟩

/-- Unconditional dual attainment and uniqueness of the entropic MOT optimizer for Experiment 2
for every `ε > 0`, `η > 0`, and nonempty subgroups `S_A, S_B`. -/
theorem balance_exists_dualMax_and_unique_entropicOpt {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) {S_A S_B : Finset n} (hA : S_A.Nonempty) (hB : S_B.Nonempty)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (∃ dStar : MotDualTuple n n (Fin 1),
        IsMaxOn (fun d : MotDualTuple n n (Fin 1) ↦
            motDual C (balanceV S_A S_B) (balanceW n) (uniformMarg n) (uniformMarg n)
              ε η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2) Set.univ dStar) ∧
      ∃! z : MotVar n n (Fin 1) → ℝ,
        z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix (balanceV S_A S_B))
          (motRhs (uniformMarg n) (uniformMarg n) (balanceW n) ε) ∧
        IsMinOn (motEntropicObj C η)
          (LinearProgramming.entropicLpFeasible (motConstraintMatrix (balanceV S_A S_B))
            (motRhs (uniformMarg n) (uniformMarg n) (balanceW n) ε)) z := by
  have hsf := balance_motSlackStrictFeasible_nonempty hA hB hε
  obtain ⟨xStar, yStar, AStar, BStar, uStar, hmax, -⟩ :=
    exists_isMaxOn_motDual_and_gibbs_isMinOn C hsf hη
  have hne : (motSlackFeasible (uniformMarg n) (uniformMarg n) (balanceV S_A S_B)
      (balanceW n) ε).Nonempty :=
    ⟨hsf.choose, motSlackStrictFeasible_subset_motSlackFeasible _ _ _ _ _ hsf.choose_spec⟩
  exact ⟨⟨(xStar, yStar, AStar, BStar, uStar), hmax⟩,
    existsUnique_motEntropicObj C (uniformMarg n) (uniformMarg n) (balanceV S_A S_B)
      (balanceW n) ε η hne hη⟩

/-- Concrete experimental witness for Experiment 2 (`n = 800`, disjoint `S_A`, `S_B` of
size `100`, `ε = 1 / 10`). -/
theorem balance_experiment_witness (C : Matrix (Fin 800) (Fin 800) ℝ) {η : ℝ} (hη : 0 < η) :
    let eA : Fin 100 ↪ Fin 800 := ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let eB : Fin 100 ↪ Fin 800 :=
      ⟨fun k ↦ ⟨100 + k.1, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    let S_A : Finset (Fin 800) := Finset.univ.map eA
    let S_B : Finset (Fin 800) := Finset.univ.map eB
    S_A.Nonempty ∧ S_B.Nonempty ∧ Disjoint S_A S_B ∧ S_A.card = 100 ∧ S_B.card = 100 ∧
      (Matrix.of fun (_ _ : Fin 800) ↦ (800 : ℝ)⁻¹ ^ 2) ∈
        motExactFeasible (uniformMarg (Fin 800)) (uniformMarg (Fin 800))
          (balanceV S_A S_B) (balanceW (Fin 800)) ∧
      (motSlackStrictFeasible (uniformMarg (Fin 800)) (uniformMarg (Fin 800))
        (balanceV S_A S_B) (balanceW (Fin 800)) (1 / 10)).Nonempty ∧
      ∃ dStar : MotDualTuple (Fin 800) (Fin 800) (Fin 1),
        IsMaxOn (fun d : MotDualTuple (Fin 800) (Fin 800) (Fin 1) ↦
            motDual C (balanceV S_A S_B) (balanceW (Fin 800)) (uniformMarg (Fin 800))
              (uniformMarg (Fin 800)) (1 / 10) η d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
          Set.univ dStar := by
  intro eA eB S_A S_B
  have hA : S_A.Nonempty := Finset.Nonempty.map (f := eA) Finset.univ_nonempty
  have hB : S_B.Nonempty := Finset.Nonempty.map (f := eB) Finset.univ_nonempty
  have hdisj : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxA
    obtain ⟨b, _, h⟩ := Finset.mem_map.mp hxB
    have hval : 100 + b.val = a.val := congrArg Fin.val h
    have ha := a.isLt; omega
  have hP := balance_product_plan_exact_feasible hA hB
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hP
  exact ⟨hA, hB, hdisj, by simp [S_A], by simp [S_B], hP,
    balance_motSlackStrictFeasible_nonempty hA hB (by norm_num),
    (balance_exists_dualMax_and_unique_entropicOpt C hA hB (by norm_num) hη).1⟩
end BalanceConstraint

/-! ### 4. Experiment 3: Stochastic Ranking under Diversity Constraint (NDCG) -/
section StochasticRankingNDCG

/-- NDCG objective matrix `C_{ij} = -(α * s_j / log₂(2 + i_idx i))`. -/
def ndcgCost {ι κ : Type*} (α : ℝ) (s : κ → ℝ) (i_idx : ι → ℕ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ -(α * s j / Real.logb 2 (2 + (i_idx i : ℝ)))
/-- Definitional equation for `ndcgCost`. -/
theorem ndcgCost_def {ι κ : Type*} (α : ℝ) (s : κ → ℝ) (i_idx : ι → ℕ) :
    ndcgCost α s i_idx = Matrix.of fun i j ↦ -(α * s j / Real.logb 2 (2 + (i_idx i : ℝ))) := (rfl)
/-- Applied entry formula for `ndcgCost`. -/
@[simp, grind =]
theorem ndcgCost_apply {ι κ : Type*} (α : ℝ) (s : κ → ℝ) (i_idx : ι → ℕ) (i : ι) (j : κ) :
    ndcgCost α s i_idx i j = -(α * s j / Real.logb 2 (2 + (i_idx i : ℝ))) := (rfl)

/-- Position-cutoff diversity threshold vector `w_i = τ` for `i_idx i < K` and `0` otherwise. -/
def diversityThreshold {ι : Type*} (i_idx : ι → ℕ) (K : ℕ) (τ : ℝ) : Matrix ι (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i_idx i < K then τ else 0
/-- Definitional equation for `diversityThreshold`. -/
theorem diversityThreshold_def {ι : Type*} (i_idx : ι → ℕ) (K : ℕ) (τ : ℝ) :
    diversityThreshold i_idx K τ = Matrix.of fun i _ ↦ if i_idx i < K then τ else 0 := (rfl)
/-- Applied entry formula for `diversityThreshold`. -/
@[simp, grind =]
theorem diversityThreshold_apply {ι : Type*} (i_idx : ι → ℕ) (K : ℕ) (τ : ℝ) (i : ι)
    (k : Fin 1) : diversityThreshold i_idx K τ i k = if i_idx i < K then τ else 0 := (rfl)

/-- Strict SMOT feasibility of the rank-1 coupling `P₀ i j = r i * c j * (∑ i', r i')⁻¹` when the
`c`-weighted average auxiliary utility exceeds `τ ≥ 0`. -/
theorem ndcg_smot_strictFeasible_of_avg_gt {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
    (hmass : ∑ i, r i = ∑ j, c j) (v : κ → ℝ) (i_idx : ι → ℕ) (K : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (havg : τ < (∑ j, c j * v j) / (∑ j, c j)) :
    let V : Matrix κ (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
    let W : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ r i * diversityThreshold i_idx K τ i 0
    let P₀ : Matrix ι κ ℝ := Matrix.of fun i j ↦ r i * c j * (∑ i', r i')⁻¹
    (∀ i j, 0 < P₀ i j) ∧ Matrix.HasMarginals P₀ r c ∧ P₀ ∈ smotFeasible r c V W ∧
      ∀ i, W i 0 < (P₀ * V) i 0 := by
  intro V W P₀
  have hsum_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hP₀pos : ∀ i j, 0 < P₀ i j := fun i j ↦
    mul_pos (mul_pos (hr i) (hc j)) (inv_pos.mpr hsum_pos)
  have hP₀marg : Matrix.HasMarginals P₀ r c := by
    rw [show P₀ = fun i j ↦ r i * (c j * (∑ i', r i')⁻¹) by
      ext i j; simp only [P₀, Matrix.of_apply, mul_assoc]]
    exact Matrix.hasMarginals_mul_mul_inv hmass hsum_pos.ne'
  have hstrict : ∀ i, W i 0 < (P₀ * V) i 0 := fun i ↦ by
    have hPV : (P₀ * V) i 0 = r i * ((∑ j, c j * v j) / (∑ j, c j)) := by
      calc (P₀ * V) i 0
          = ∑ j, r i * ((c j * v j) * (∑ i', r i')⁻¹) := by
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [P₀, V, Matrix.of_apply]; ring
        _ = r i * ((∑ j, c j * v j) / (∑ j, c j)) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv, hmass]
    have hWle : W i 0 ≤ r i * τ := by
      simp only [W, Matrix.of_apply, diversityThreshold_apply]
      refine mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (hr i).le
    rw [hPV]; exact hWle.trans_lt (mul_lt_mul_of_pos_left havg (hr i))
  exact ⟨hP₀pos, hP₀marg, mem_smotFeasible_iff.mpr ⟨fun i j ↦ (hP₀pos i j).le, hP₀marg,
    fun i k ↦ by have hk : k = 0 := Subsingleton.elim k 0; subst hk; exact (hstrict i).le⟩,
    hstrict⟩

/-- Doubly stochastic strict SMOT feasibility and Birkhoff permutation-mixture representation when
the uniform average auxiliary utility exceeds `τ ≥ 0`. -/
theorem ndcg_doublyStochastic_smot_strictFeasible_of_avg_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (v s : ι → ℝ) (α : ℝ) (i_idx : ι → ℕ) (K : ℕ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (havg : τ < (∑ j, v j) / (Fintype.card ι : ℝ)) :
    let V : Matrix ι (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
    let W : Matrix ι (Fin 1) ℝ := diversityThreshold i_idx K τ
    let P₀ : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹
    let C : Matrix ι ι ℝ := ndcgCost α s i_idx
    P₀ ∈ doublyStochastic ℝ ι ∧ P₀ ∈ smotFeasible (fun _ ↦ 1) (fun _ ↦ 1) V W ∧
      (∀ i, W i 0 < (P₀ * V) i 0) ∧
      ∃ p : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
        P₀ = ∑ σ, p σ • σ.permMatrix ℝ ∧ matrixDot C P₀ = ∑ σ, p σ * ∑ i, C i (σ i) := by
  intro V W P₀ C
  have havg1 : τ < (∑ j : ι, (1 : ℝ) * v j) / (∑ j : ι, (1 : ℝ)) := by
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using havg
  obtain ⟨hpos, hmarg, _, hstr⟩ := ndcg_smot_strictFeasible_of_avg_gt (ι := ι) (κ := ι)
    (r := fun _ ↦ 1) (c := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl v i_idx K
    hτ0 havg1
  have hPeq : (Matrix.of fun _ _ : ι ↦ (1 : ℝ) * (1 : ℝ) * (∑ _ : ι, (1 : ℝ))⁻¹) = P₀ := by
    ext i j; simp [P₀]
  have hWeq : (Matrix.of fun i (_ : Fin 1) ↦ (1 : ℝ) * diversityThreshold i_idx K τ i 0) = W := by
    ext i k; simp [W, diversityThreshold_apply]
  rw [hPeq] at hpos hmarg hstr; rw [hWeq] at hstr
  have hds : P₀ ∈ doublyStochastic ℝ ι := by
    rw [mem_doublyStochastic]
    have hm := (Matrix.hasMarginals_def P₀ (fun _ ↦ 1) (fun _ ↦ 1)).mp hmarg
    refine ⟨fun i j ↦ (hpos i j).le, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using hm.1 i
    · simpa [Matrix.vecMul, dotProduct] using hm.2 j
  have hfeas : P₀ ∈ smotFeasible (fun _ ↦ 1) (fun _ ↦ 1) V W :=
    mem_smotFeasible_iff.mpr ⟨fun i j ↦ (hpos i j).le, hmarg, fun i k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0; subst hk; exact (hstr i).le⟩
  exact ⟨hds, hfeas, hstr, exists_stochasticRanking_of_mem_doublyStochastic hds C⟩

/-- Concrete experimental witness for Experiment 3 (`n = 800`, 0-based cutoff `K = 39`,
`τ = 3 / 10`). -/
theorem ndcg_experiment_witness (α : ℝ) (s : Fin 800 → ℝ) :
    let v : Fin 800 → ℝ := fun j ↦ if j.val < 400 then 1 else 0
    let V : Matrix (Fin 800) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
    let W : Matrix (Fin 800) (Fin 1) ℝ := diversityThreshold Fin.val 39 (3 / 10)
    let P₀ : Matrix (Fin 800) (Fin 800) ℝ := Matrix.of fun _ _ ↦ (800 : ℝ)⁻¹
    (∀ i : Fin 800, 0 < Real.logb 2 (2 + (i.val : ℝ))) ∧
      (∀ i : Fin 800, i.val < 39 → W i 0 = 3 / 10) ∧
      (∀ i : Fin 800, 39 ≤ i.val → W i 0 = 0) ∧
      (0 ≤ α → (∀ j, 0 ≤ s j) → ∀ i j : Fin 800, ndcgCost α s Fin.val i j ≤ 0) ∧
      P₀ ∈ doublyStochastic ℝ (Fin 800) ∧ P₀ ∈ smotFeasible (fun _ ↦ 1) (fun _ ↦ 1) V W ∧
      ∀ i : Fin 800, W i 0 < (P₀ * V) i 0 := by
  intro v V W P₀
  have hlog : ∀ i : Fin 800, 0 < Real.logb 2 (2 + (i.val : ℝ)) := fun i ↦
    Real.logb_pos (by norm_num) (by linarith [show (0 : ℝ) ≤ i.val by positivity])
  have hndcg_neg : 0 ≤ α → (∀ j, 0 ≤ s j) → ∀ i j : Fin 800, ndcgCost α s Fin.val i j ≤ 0 :=
    fun hα hs i j ↦ by
      rw [ndcgCost_apply, neg_nonpos]; exact div_nonneg (mul_nonneg hα (hs j)) (hlog i).le
  have hsum : ∑ j : Fin 800, v j = 400 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < 400 then (1 : ℝ) else 0) 800,
      ← Finset.sum_filter, show (Finset.range 800).filter (· < 400) = Finset.range 400 by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; norm_num
  have havg1 : (3 / 10 : ℝ) < (∑ j : Fin 800, (1 : ℝ) * v j) / (∑ j : Fin 800, (1 : ℝ)) := by
    have havg : (3 / 10 : ℝ) < (∑ j : Fin 800, v j) / (Fintype.card (Fin 800) : ℝ) := by
      rw [hsum, Fintype.card_fin]; norm_num
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using havg
  obtain ⟨hpos, hmarg, _, hstr⟩ :=
    ndcg_smot_strictFeasible_of_avg_gt (ι := Fin 800) (κ := Fin 800)
      (r := fun _ ↦ 1) (c := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl v
      Fin.val 39 (by norm_num) havg1
  have hPeq : (Matrix.of fun _ _ : Fin 800 ↦ (1 : ℝ) * (1 : ℝ) * (∑ _ : Fin 800, (1 : ℝ))⁻¹) =
      P₀ := by ext i j; simp [P₀]
  have hWeq : (Matrix.of fun i (_ : Fin 1) ↦
      (1 : ℝ) * diversityThreshold Fin.val 39 (3 / 10) i 0) = W := by
    ext i k; simp [W, diversityThreshold_apply]
  rw [hPeq] at hpos hmarg hstr; rw [hWeq] at hstr
  have hds : P₀ ∈ doublyStochastic ℝ (Fin 800) := by
    rw [mem_doublyStochastic]
    have hm := (Matrix.hasMarginals_def P₀ (fun _ ↦ 1) (fun _ ↦ 1)).mp hmarg
    refine ⟨fun i j ↦ (hpos i j).le, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using hm.1 i
    · simpa [Matrix.vecMul, dotProduct] using hm.2 j
  have hfeas : P₀ ∈ smotFeasible (fun _ ↦ 1) (fun _ ↦ 1) V W :=
    mem_smotFeasible_iff.mpr ⟨fun i j ↦ (hpos i j).le, hmarg, fun i k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0; subst hk; exact (hstr i).le⟩
  refine ⟨hlog, fun i hi ↦ ?_, fun i hi ↦ ?_, hndcg_neg, hds, hfeas, hstr⟩
  · dsimp only [W]; rw [diversityThreshold_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
  · dsimp only [W]; rw [diversityThreshold_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)
end StochasticRankingNDCG

/-! ### 5. Verified Source Discrepancy Counterexamples -/
section ErrataCounterexamples

/-- **APDAGD Last-Iterate Erratum Counterexample**: at `N = 1` on `EuclideanSpace ℝ (Fin 2)` with
`f x = -(1 / 2) * ‖x‖ ^ 2` and `z₀ = !₂[1, 0]`, `z_{N - 1} = z₀` has suboptimality `1 / 2 > 0`,
whereas `apdagdOutput f gradF z₀ 1 = 0` achieves exact optimality `0`. -/
theorem apdagd_last_iter_erratum_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let zStar : EuclideanSpace ℝ (Fin 2) := 0
    ConcaveOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 (fun x ↦ -f x) (fun x ↦ -gradF x) ∧
      (apdagdIter f gradF z₀ (1 - 1)).z = z₀ ∧
      f zStar - f (apdagdIter f gradF z₀ (1 - 1)).z = 1 / 2 ∧
      0 < f zStar - f (apdagdIter f gradF z₀ (1 - 1)).z ∧
      apdagdOutput f gradF z₀ 1 = zStar ∧
      (apdagdIter f gradF z₀ (1 - 1)).z ≠ apdagdOutput f gradF z₀ 1 ∧
      f zStar - f (apdagdOutput f gradF z₀ 1) = 0 ∧
      f zStar - f (apdagdOutput f gradF z₀ 1) ≤
        2 * max 1 (2 * (1 : ℝ)) * ‖z₀ - zStar‖ ^ 2 / (1 : ℝ) ^ 2 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
  let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let zStar : EuclideanSpace ℝ (Fin 2) := 0
  obtain ⟨hconc, hsmooth, hne, hnorm, _, _, _, _, _, hz1, hrate⟩ := apdagd_euclidean_fin2_witness
  have hprev : (apdagdIter f gradF z₀ (1 - 1)).z = z₀ := by
    rw [Nat.sub_self, apdagdIter_zero, apdagdInit_z]
  have hgap_prev : f zStar - f (apdagdIter f gradF z₀ (1 - 1)).z = 1 / 2 := by
    rw [hprev]; simp only [f, zStar, norm_zero, sq, mul_zero]
    have hnorm0 : ‖z₀‖ ^ 2 = 1 := by simpa [zStar, sub_zero] using hnorm
    linarith [show -(1 / 2 : ℝ) * ‖z₀‖ ^ 2 = -(1 / 2) by rw [sq] at hnorm0; linarith]
  have hgap_out : f zStar - f (apdagdOutput f gradF z₀ 1) = 0 := by rw [hz1, sub_self]
  exact ⟨hconc, hsmooth, hprev, hgap_prev, by rw [hgap_prev]; norm_num,
    hz1, by rw [hprev, hz1]; exact hne, hgap_out,
    by simpa only [← apdagdOutput_def, Nat.cast_one] using hrate 1 le_rfl⟩

/-- Slack-block negative entropy `H(S, T, E, q)` on `(S, T, E, q)`. -/
def motSlackNegEntropy {ι δ : Type*} [Fintype ι] [Fintype δ]
    (S T E : Matrix ι δ ℝ) (q : ℝ) : ℝ :=
  (∑ i, ∑ k, S i k * Real.log (S i k)) + (∑ i, ∑ k, T i k * Real.log (T i k)) +
    (∑ i, ∑ k, E i k * Real.log (E i k)) + q * Real.log q
/-- Definitional equation for `motSlackNegEntropy`. -/
theorem motSlackNegEntropy_def {ι δ : Type*} [Fintype ι] [Fintype δ] :
    (motSlackNegEntropy (ι := ι) (δ := δ)) = fun S T E q ↦
      (∑ i, ∑ k, S i k * Real.log (S i k)) + (∑ i, ∑ k, T i k * Real.log (T i k)) +
        (∑ i, ∑ k, E i k * Real.log (E i k)) + q * Real.log q := (rfl)
/-- Applied formula for `motSlackNegEntropy`. -/
@[simp, grind =]
theorem motSlackNegEntropy_apply {ι δ : Type*} [Fintype ι] [Fintype δ]
    (S T E : Matrix ι δ ℝ) (q : ℝ) :
    motSlackNegEntropy S T E q =
      (∑ i, ∑ k, S i k * Real.log (S i k)) + (∑ i, ∑ k, T i k * Real.log (T i k)) +
        (∑ i, ∑ k, E i k * Real.log (E i k)) + q * Real.log q := (rfl)
/-- Decomposition of `LinearProgramming.lpNegEntropy` on `packMotVar (P, S, T, E, q)`. -/
theorem lpNegEntropy_packMotVar_eq_add_slack {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (P : Matrix ι κ ℝ) (S T E : Matrix ι δ ℝ) (q : ℝ) :
    LinearProgramming.lpNegEntropy (packMotVar (P, S, T, E, q)) =
      (∑ i, ∑ j, P i j * Real.log (P i j)) + motSlackNegEntropy S T E q := by
  rw [lpNegEntropy_packMotVar, motSlackNegEntropy_apply]; ring

/-- **Entropic-Radius Bound Erratum Counterexample**: on `n = 1, d = 1` with `ε = 1 / 100`, the
feasible slack pair `(z₁, z₂)` has `H(S₁,T₁,E₁,q₁) - H(S₂,T₂,E₂,q₂) = 2 * ε * log 100`
exceeding both `3 * ε * log (3 * 1 * 1 + 1)` and `log (1 ^ 2) + 3 * ε * log (3 * 1 * 1 + 1)`. -/
theorem entropy_radius_bound_counterexample :
    let r : Fin 1 → ℝ := ![1]; let c : Fin 1 → ℝ := ![1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 0; let W : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ε : ℝ := 1 / 100; let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let T₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let E₁ : Matrix (Fin 1) (Fin 1) ℝ := 0; let q₁ : ℝ := ε
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![ε]]
    let T₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![ε]]
    let E₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![ε]]; let q₂ : ℝ := 0
    let z₁ : MotVar (Fin 1) (Fin 1) (Fin 1) → ℝ := packMotVar (P, S₁, T₁, E₁, q₁)
    let z₂ : MotVar (Fin 1) (Fin 1) (Fin 1) → ℝ := packMotVar (P, S₂, T₂, E₂, q₂)
    z₁ ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) ∧
      z₂ ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) ∧
      motSlackNegEntropy S₁ T₁ E₁ q₁ - motSlackNegEntropy S₂ T₂ E₂ q₂ = 2 * ε * Real.log 100 ∧
      3 * ε * Real.log (3 * (1 : ℝ) * (1 : ℝ) + 1) <
        motSlackNegEntropy S₁ T₁ E₁ q₁ - motSlackNegEntropy S₂ T₂ E₂ q₂ ∧
      LinearProgramming.lpNegEntropy z₁ - LinearProgramming.lpNegEntropy z₂ =
        2 * ε * Real.log 100 ∧
      Real.log ((1 : ℝ) ^ 2) + 3 * ε * Real.log (3 * (1 : ℝ) * (1 : ℝ) + 1) <
        LinearProgramming.lpNegEntropy z₁ - LinearProgramming.lpNegEntropy z₂ := by
  intro r c V W ε P S₁ T₁ E₁ q₁ S₂ T₂ E₂ q₂ z₁ z₂
  have hPmarg : Matrix.HasMarginals P r c := (Matrix.hasMarginals_def _ _ _).mpr
    ⟨fun i ↦ by fin_cases i; simp [P, r], fun j ↦ by fin_cases j; simp [P, c]⟩
  have hz₁ : z₁ ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V)
      (motRhs r c W ε) := by
    dsimp only [z₁]
    rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar,
      mem_motSlackFeasible_iff]
    refine ⟨fun i j ↦ by fin_cases i; fin_cases j; norm_num [P],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, by norm_num [q₁, ε],
      hPmarg, ?_, ?_, ?_⟩
    · ext i k; simp [S₁, E₁, W, V]
    · ext i k; simp [T₁, E₁, W, V]
    · simp [E₁, q₁]
  have hz₂ : z₂ ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V)
      (motRhs r c W ε) := by
    dsimp only [z₂]
    rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar,
      mem_motSlackFeasible_iff]
    refine ⟨fun i j ↦ by fin_cases i; fin_cases j; norm_num [P],
      fun i k ↦ by fin_cases i; fin_cases k; norm_num [S₂, ε],
      fun i k ↦ by fin_cases i; fin_cases k; norm_num [T₂, ε],
      fun i k ↦ by fin_cases i; fin_cases k; norm_num [E₂, ε], le_rfl, hPmarg, ?_, ?_, ?_⟩
    · ext i k; fin_cases i; fin_cases k; simp [S₂, W, V, E₂]
    · ext i k; fin_cases i; fin_cases k; simp [T₂, W, V, E₂]
    · simp [E₂, q₂]
  have hlog_inv : Real.log ε = -Real.log 100 := by dsimp [ε]; rw [one_div, Real.log_inv]
  have hS1 : motSlackNegEntropy S₁ T₁ E₁ q₁ = -ε * Real.log 100 := by
    rw [motSlackNegEntropy_apply]; simp [S₁, T₁, E₁, q₁, hlog_inv]
  have hS2 : motSlackNegEntropy S₂ T₂ E₂ q₂ = -3 * ε * Real.log 100 := by
    rw [motSlackNegEntropy_apply]; simp [S₂, T₂, E₂, q₂, hlog_inv]; ring
  have hdiff_slack : motSlackNegEntropy S₁ T₁ E₁ q₁ - motSlackNegEntropy S₂ T₂ E₂ q₂ =
      2 * ε * Real.log 100 := by rw [hS1, hS2]; ring
  have hlog_lt : 3 * Real.log 4 < 2 * Real.log 100 := by
    rw [show (3 : ℝ) * Real.log 4 = Real.log (4 ^ 3) by rw [Real.log_pow]; norm_num,
      show (2 : ℝ) * Real.log 100 = Real.log (100 ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hbound : 3 * ε * Real.log (3 * (1 : ℝ) * (1 : ℝ) + 1) < 2 * ε * Real.log 100 := by
    have hmul := mul_lt_mul_of_pos_left hlog_lt (by norm_num [ε] : 0 < ε)
    rw [show 3 * (1 : ℝ) * (1 : ℝ) + 1 = 4 by norm_num]; linarith
  have hPent : ∑ i : Fin 1, ∑ j : Fin 1, P i j * Real.log (P i j) = 0 := by simp [P]
  have hdiff_full : LinearProgramming.lpNegEntropy z₁ - LinearProgramming.lpNegEntropy z₂ =
      2 * ε * Real.log 100 := by
    dsimp only [z₁, z₂]
    rw [lpNegEntropy_packMotVar_eq_add_slack, lpNegEntropy_packMotVar_eq_add_slack, hPent,
      zero_add, zero_add, hdiff_slack]
  refine ⟨hz₁, hz₂, hdiff_slack, hdiff_slack.symm ▸ hbound, hdiff_full, ?_⟩
  rw [one_pow, Real.log_one, zero_add, hdiff_full]; exact hbound
end ErrataCounterexamples

end Papers.arxiv_2508_17641
end
