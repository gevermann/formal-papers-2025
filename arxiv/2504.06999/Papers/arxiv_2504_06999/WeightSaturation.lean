module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Extremal Planar
   Matchings of Inhomogenous Random Bipartite Graphs", arXiv:2504.06999v1,
   https://arxiv.org/abs/2504.06999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06999.WeightSaturationLimit
public import PaperLib.Probability.Distributions.UniformSphere
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Saturation Bounds, Almost-Sure Convergence, and Theorem 3

This module completes the formalization of Section 3 Theorem 3 in Ganesan (`arXiv:2504.06999v1`):
Chernoff lower tail on matching weights (Eq. (3.26)), exponential lower tail (Eq. (3.29)), strict
positivity `0 < θ(ρ)`, strict sub-linear upper bound `θ(ρ) < μ * ρ` for `0 < ρ < 1` via convexity
and `E[M_r(1)] < μ` (`r ≥ 2`), Chatterjee–Dey fourth-moment bound (Eqs. (3.32)–(3.33)),
Borel–Cantelli almost-sure convergence under finite fourth moment, Theorem 3, and an
infinite-product `uniformMeasure 0 1` non-vacuity witness on `K_{tot}`.

## Main declarations

* `Papers.arxiv_2504_06999.planarMatchingWeight_lower_chernoff`: Chernoff lower-tail bound
  (Eq. (3.26)).
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_exp_neg_tail`: exponential lower-tail bound
  for `M_n(ρ n)` (Eq. (3.29)).
* `Papers.arxiv_2504_06999.weightSaturationLimit_pos`,
  `Papers.arxiv_2504_06999.expectedMinWeight_one_lt_mean`,
  `Papers.arxiv_2504_06999.weightSaturationLimit_lt_mul`: strict saturation bounds
  `0 < θ(ρ) < μ * ρ` for `0 < ρ < 1`.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_fourth_moment_pivotal_le`,
  `Papers.arxiv_2504_06999.minWeightPlanarMatching_fourth_moment_le`: Chatterjee–Dey
  fourth-moment bounds (Eqs. (3.32)–(3.33)).
* `Papers.arxiv_2504_06999.tendsto_ae_minWeightPlanarMatching_saturation`: Theorem 3(b)
  almost-sure convergence `M_n(ρ n) / n → θ(ρ)`.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_theorem_three`: combined Theorem 3.
* `Papers.arxiv_2504_06999.nonvacuity_theorem_three_uniformMeasure`: joint non-vacuity witness
  on `Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)`.

## Source correspondence

* Section 3, Theorem 3, and Eqs. (3.26)–(3.33) in `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06999

/-! ### 1. Lower-Tail Chernoff Bound and Positivity of `θ(ρ)` -/

section LowerTailAndPositivity

private lemma cdf_zero_eq_zero_of_ae_nonneg_of_hasContinuousCDF {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y)
    (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν) :
    cdf ν 0 = 0 := by
  have hns : NullSingletonClass ν := by
    simpa only [Measure.map_id] using hν_cdf.nullSingletonClass_map
  have hsub : Set.Iic (0 : ℝ) ⊆ {y : ℝ | ¬ (0 ≤ y)} ∪ {0} := fun y hy ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hlt | rfl
    · exact Or.inl (not_le_of_gt hlt)
    · exact Or.inr rfl
  have hnull1 : ν {y : ℝ | ¬ (0 ≤ y)} = 0 := ae_iff.mp hν_nn
  have hnull2 : ν {0} = 0 := @measure_singleton ℝ _ ν hns 0
  have hIic0 : ν (Set.Iic 0) = 0 := by
    have hle : ν (Set.Iic 0) ≤ ν {y : ℝ | ¬ (0 ≤ y)} + ν {0} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hnull1, hnull2, zero_add] at hle
    exact le_antisymm hle (by simp)
  rw [cdf_eq_real, measureReal_def, hIic0, ENNReal.toReal_zero]

/-- Chernoff lower-tail estimate for finite edge-weight sums: for every `ε > 0`, there exists
`δ = δ(ν, ε) > 0` depending only on `ν` and `ε` such that
`P(∑_{e ∈ M} w(e) ≤ δ * M.card) ≤ exp(-ε * M.card)` for all finite edge sets `M`. -/
theorem planarMatchingWeight_lower_chernoff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ} {w : Fin n × Fin n → Ω → ℝ},
        (∀ e, Measurable (w e)) → iIndepFun w P → (∀ e, P.map (w e) = ν) →
        ∀ M : Finset (Fin n × Fin n),
          P.real {ω | ∑ e ∈ M, w e ω ≤ δ * (M.card : ℝ)} ≤ Real.exp (-(ε * (M.card : ℝ))) := by
  have h0 : cdf ν 0 = 0 := cdf_zero_eq_zero_of_ae_nonneg_of_hasContinuousCDF hν_nn hν_cdf
  have hcont : Continuous (cdf ν) := by
    simpa only [Measure.map_id] using hν_cdf.continuous_cdf
  have htend : Tendsto (cdf ν) (𝓝 0) (𝓝 0) := by
    simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have htarget_pos : 0 < Real.exp (-(2 * ε)) / 2 := by positivity
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (htend (Metric.ball_mem_nhds (0 : ℝ) htarget_pos))
  let η : ℝ := r / 2
  have hη : 0 < η := half_pos hr_pos
  have hmem_ball : η ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη]
    exact half_lt_self hr_pos
  have hcdf_η : cdf ν η ≤ Real.exp (-(2 * ε)) / 2 := by
    have hlt : dist (cdf ν η) 0 < Real.exp (-(2 * ε)) / 2 := hr_ball hmem_ball
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  let s : ℝ := max 1 ((2 * ε + Real.log 2) / η)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs_mul : 2 * ε + Real.log 2 ≤ s * η := (div_le_iff₀ hη).mp (le_max_right _ _)
  have hexp_sη : Real.exp (-(s * η)) ≤ Real.exp (-(2 * ε)) / 2 := by
    have hdiv : Real.exp (-(2 * ε)) / 2 = Real.exp (-(2 * ε) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log two_pos]
    rw [hdiv]
    exact Real.exp_le_exp.mpr (by linarith)
  let δ : ℝ := ε / s
  have hδ_pos : 0 < δ := div_pos hε hs_pos
  have hsδ : s * δ = ε := mul_div_cancel₀ ε hs_pos.ne'
  let φ : ℝ → ℝ := fun y ↦ min (Real.exp (-(s * y))) 1
  have hφ_meas : Measurable φ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).min
      continuous_const).measurable
  have hφ_01 : ∀ y : ℝ, 0 ≤ φ y ∧ φ y ≤ 1 := fun y ↦
    ⟨le_min (Real.exp_pos _).le zero_le_one, min_le_right _ _⟩
  have hφ_int_ν : Integrable φ ν :=
    (integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2)
  have hφ_pt : ∀ y : ℝ,
      φ y ≤ (Set.Iic η).indicator (fun _ ↦ (1 : ℝ)) y + Real.exp (-(s * η)) := fun y ↦ by
    by_cases hy : y ≤ η
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
      linarith [(hφ_01 y).2, Real.exp_pos (-(s * η))]
    · push Not at hy
      rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le_of_gt hy)), zero_add]
      exact (min_le_left _ _).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hφ_int_le : ∫ y, φ y ∂ν ≤ Real.exp (-(2 * ε)) := by
    have hind_int : Integrable (fun y ↦ (Set.Iic η).indicator (fun _ ↦ (1 : ℝ)) y) ν :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hrhs_int : Integrable
        (fun y ↦ (Set.Iic η).indicator (fun _ ↦ (1 : ℝ)) y + Real.exp (-(s * η))) ν :=
      hind_int.add (integrable_const _)
    have hmono := integral_mono hφ_int_ν hrhs_int hφ_pt
    rw [integral_add hind_int (integrable_const _),
      show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one measurableSet_Iic,
      ← cdf_eq_real, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hmono
    linarith
  refine ⟨δ, hδ_pos, fun {Ω} _ {P} _ {n} {w} hw_meas hw_indep hw_law M ↦ ?_⟩
  let X_M : ↥M → Ω → ℝ := fun e ↦ w e.1
  have hX_indep : iIndepFun X_M P := hw_indep.precomp Subtype.coe_injective
  have hprod_eq : ∫ ω, ∏ e ∈ M, φ (w e ω) ∂P = ∏ e ∈ M, ∫ ω, φ (w e ω) ∂P := by
    have hl : (fun ω ↦ ∏ e ∈ M, φ (w e ω)) = fun ω ↦ ∏ e : ↥M, φ (X_M e ω) :=
      funext fun ω ↦ (Finset.prod_coe_sort M (fun e ↦ φ (w e ω))).symm
    have hr : ∏ e ∈ M, ∫ ω, φ (w e ω) ∂P = ∏ e : ↥M, ∫ ω, φ (X_M e ω) ∂P :=
      (Finset.prod_coe_sort M (fun e ↦ ∫ ω, φ (w e ω) ∂P)).symm
    rw [hl, hr]
    exact hX_indep.integral_fun_prod_comp (fun e ↦ (hw_meas e.1).aemeasurable)
      (fun _ ↦ hφ_meas.aestronglyMeasurable)
  have hprod_le : ∫ ω, ∏ e ∈ M, φ (w e ω) ∂P ≤ Real.exp (-(2 * ε * (M.card : ℝ))) := by
    rw [hprod_eq]
    have hfac : ∀ e ∈ M, ∫ ω, φ (w e ω) ∂P ≤ Real.exp (-(2 * ε)) := fun e _ ↦ by
      have heq : ∫ ω, φ (w e ω) ∂P = ∫ y, φ y ∂(P.map (w e)) :=
        (integral_map (hw_meas e).aemeasurable hφ_meas.aestronglyMeasurable).symm
      rw [heq, hw_law e]
      exact hφ_int_le
    have hfac_nn : ∀ e ∈ M, 0 ≤ ∫ ω, φ (w e ω) ∂P := fun e _ ↦
      integral_nonneg fun ω ↦ (hφ_01 (w e ω)).1
    calc ∏ e ∈ M, ∫ ω, φ (w e ω) ∂P
        ≤ ∏ _e ∈ M, Real.exp (-(2 * ε)) := Finset.prod_le_prod₀ hfac_nn hfac
      _ = Real.exp (-(2 * ε)) ^ M.card := Finset.prod_const _
      _ = Real.exp (-(2 * ε * (M.card : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hw_nn : ∀ᵐ ω ∂P, ∀ e : Fin n × Fin n, 0 ≤ w e ω := by
    rw [ae_all_iff]
    intro e
    exact (ae_map_iff (hw_meas e).aemeasurable measurableSet_Ici).mp (hw_law e ▸ hν_nn)
  have hsub_ae : ∀ᵐ ω ∂P, ∑ e ∈ M, w e ω ≤ δ * (M.card : ℝ) →
      Real.exp (-(ε * (M.card : ℝ))) ≤ ∏ e ∈ M, φ (w e ω) := by
    filter_upwards [hw_nn] with ω hω hsum
    have hfac_eq : ∀ e ∈ M, φ (w e ω) = Real.exp (-(s * w e ω)) := fun e _ ↦ by
      dsimp only [φ]
      exact min_eq_left (Real.exp_le_one_iff.mpr (by nlinarith [hω e, hs_pos]))
    rw [Finset.prod_congr rfl hfac_eq, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_neg : ∑ e ∈ M, -(s * w e ω) = -(s * ∑ e ∈ M, w e ω) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hsum_neg]
    have hmul_le : s * ∑ e ∈ M, w e ω ≤ s * (δ * (M.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hs_pos.le
    nlinarith [hsδ]
  have hmeas_le : P.real {ω | ∑ e ∈ M, w e ω ≤ δ * (M.card : ℝ)} ≤
      P.real {ω | Real.exp (-(ε * (M.card : ℝ))) ≤ ∏ e ∈ M, φ (w e ω)} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have hprod_meas : Measurable (fun ω ↦ ∏ e ∈ M, φ (w e ω)) :=
    Finset.measurable_prod M fun e _ ↦ hφ_meas.comp (hw_meas e)
  have hprod_int : Integrable (fun ω ↦ ∏ e ∈ M, φ (w e ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' hprod_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have h0 : 0 ≤ ∏ e ∈ M, φ (w e ω) := Finset.prod_nonneg fun e _ ↦ (hφ_01 (w e ω)).1
    have h1 : ∏ e ∈ M, φ (w e ω) ≤ 1 := by
      calc ∏ e ∈ M, φ (w e ω)
          ≤ ∏ _e ∈ M, (1 : ℝ) := Finset.prod_le_prod₀ (fun e _ ↦ (hφ_01 _).1)
            (fun e _ ↦ (hφ_01 _).2)
        _ = 1 := Finset.prod_const_one
    rw [Real.norm_of_nonneg h0]; exact h1
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ Finset.prod_nonneg fun e _ ↦ (hφ_01 (w e ω)).1)
    hprod_int (Real.exp (-(ε * (M.card : ℝ))))
  have hdiv : P.real {ω | Real.exp (-(ε * (M.card : ℝ))) ≤ ∏ e ∈ M, φ (w e ω)} ≤
      Real.exp (-(2 * ε * (M.card : ℝ))) / Real.exp (-(ε * (M.card : ℝ))) :=
    (le_div_iff₀' (Real.exp_pos _)).mpr (hmark.trans hprod_le)
  have hrhs : Real.exp (-(2 * ε * (M.card : ℝ))) / Real.exp (-(ε * (M.card : ℝ))) =
      Real.exp (-(ε * (M.card : ℝ))) := by
    rw [← Real.exp_sub]; ring_nf
  exact hmeas_le.trans (hdiv.trans_eq hrhs)

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · norm_num
    · calc n + 1 ≤ n + n := by omega
        _ = 2 * n := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring

private lemma nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    exact Nat.zero_le _

/-- Exponential lower tail for `M_n(ρ n)`: for every `0 < ρ ≤ 1`, there exists `δ = δ(ν, ρ) > 0`
such that `P(M_n(ρ n) ≤ δ n) ≤ exp(-n)` for all `n ≥ 1`. -/
theorem minWeightPlanarMatching_exp_neg_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 1 ≤ n → ∀ {w : Fin n × Fin n → Ω → ℝ},
        (∀ e, Measurable (w e)) → iIndepFun w P → (∀ e, P.map (w e) = ν) →
        P.real {ω | minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω) ≤ δ * (n : ℝ)} ≤
          Real.exp (-(n : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hchernoff⟩ :=
    planarMatchingWeight_lower_chernoff hν_nn hν_cdf (by positivity : 0 < 4 / ρ)
  let δ : ℝ := δ₀ * ρ
  have hδ : 0 < δ := mul_pos hδ₀ hρ0
  refine ⟨δ, hδ, fun {Ω} _ {P} _ {n} hn1 {w} hw_meas hw_indep hw_law ↦ ?_⟩
  have hτn : ρ * (n : ℝ) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let k₀ : ℕ := Nat.ceil (ρ * (n : ℝ))
  let cands : Finset (Finset (Fin n × Fin n)) :=
    (Finset.Icc k₀ n).biUnion (planarMatchingsOfCard n)
  have hsub :
      {ω | minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω) ≤ δ * (n : ℝ)} ⊆
        ⋃ M ∈ cands, {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)} := by
    intro ω hω
    let x : Fin n × Fin n → ℝ := fun e ↦ w e ω
    let M := optPlanarMatching n (ρ * (n : ℝ)) x
    have hspec := optPlanarMatching_spec hτn x
    have hk_ge : k₀ ≤ M.card := Nat.ceil_le.mpr hspec.2.1
    have hk_le : M.card ≤ n := hspec.1.card_le
    have hM_mem : M ∈ cands :=
      Finset.mem_biUnion.mpr ⟨M.card, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩,
        mem_planarMatchingsOfCard.mpr ⟨hspec.1, rfl⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨M, hM_mem, ?_⟩
    have hwt : ∑ e ∈ M, w e ω ≤ δ * (n : ℝ) := by
      rw [Set.mem_ofPred_eq] at hω
      calc ∑ e ∈ M, w e ω = matchingWeight x M := (matchingWeight_def x M).symm
        _ = minWeightPlanarMatching n (ρ * (n : ℝ)) x := hspec.2.2.1
        _ ≤ δ * (n : ℝ) := hω
    have hδ_le : δ * (n : ℝ) ≤ δ₀ * (M.card : ℝ) := by
      calc δ * (n : ℝ) = δ₀ * (ρ * (n : ℝ)) := by dsimp only [δ]; ring
        _ ≤ δ₀ * (M.card : ℝ) := mul_le_mul_of_nonneg_left hspec.2.1 hδ₀.le
    exact hwt.trans hδ_le
  have hterm : ∀ M ∈ cands,
      P.real {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)} ≤ Real.exp (-(4 * (n : ℝ))) := by
    intro M hM
    rcases Finset.mem_biUnion.mp hM with ⟨k, hk, hMk⟩
    have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hMk_card : M.card = k := (mem_planarMatchingsOfCard.mp hMk).2
    have hρn_le_M : ρ * (n : ℝ) ≤ (M.card : ℝ) := by
      rw [hMk_card]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hk_ge)
    have hrate : 4 * (n : ℝ) ≤ (4 / ρ) * (M.card : ℝ) := by
      calc 4 * (n : ℝ) = (4 / ρ) * (ρ * (n : ℝ)) := by field_simp [hρ0.ne']
        _ ≤ (4 / ρ) * (M.card : ℝ) := mul_le_mul_of_nonneg_left hρn_le_M (by positivity)
    exact (hchernoff hw_meas hw_indep hw_law M).trans (Real.exp_le_exp.mpr (by linarith))
  have hcands_card : (cands.card : ℝ) ≤ (n : ℝ) * (4 : ℝ) ^ n := by
    have hcard_nat : cands.card ≤ n * 4 ^ n := by
      calc cands.card
          ≤ ∑ k ∈ Finset.Icc k₀ n, (planarMatchingsOfCard n k).card := Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc k₀ n, (n.choose k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ card_planarMatchingsOfCard n k
        _ ≤ ∑ _k ∈ Finset.Icc k₀ n, (2 ^ n) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_left (nat_choose_le_two_pow n k) 2
        _ = (Finset.Icc k₀ n).card * 4 ^ n := by
            rw [Finset.sum_const, smul_eq_mul, show (2 ^ n) ^ 2 = 4 ^ n by
              rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
        _ ≤ n * 4 ^ n := by
            refine Nat.mul_le_mul_right _ ?_
            have hk0_pos : 1 ≤ k₀ := Nat.ceil_pos.mpr (mul_pos hρ0 (Nat.cast_pos.mpr hn1))
            exact (Finset.card_le_card (Finset.Icc_subset_Icc_left hk0_pos)).trans_eq
              (by simp [Nat.card_Icc])
    exact_mod_cast hcard_nat
  have hr_le :
      P.real (⋃ M ∈ cands, {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)}) ≤
        ∑ M ∈ cands, P.real {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)} := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le _ _)).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  have hexp_bound : (n : ℝ) * (4 : ℝ) ^ n * Real.exp (-(4 * (n : ℝ))) ≤ Real.exp (-(n : ℝ)) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_le_two_pow n
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_exp 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h8_pow : (n : ℝ) * (4 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
      calc (n : ℝ) * (4 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        _ ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) h8_le_exp3 n
        _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    calc (n : ℝ) * (4 : ℝ) ^ n * Real.exp (-(4 * (n : ℝ)))
        ≤ Real.exp (3 * (n : ℝ)) * Real.exp (-(4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h8_pow (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_add]; ring_nf
  calc P.real {ω | minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω) ≤ δ * (n : ℝ)}
      ≤ P.real (⋃ M ∈ cands, {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ M ∈ cands, P.real {ω | ∑ e ∈ M, w e ω ≤ δ₀ * (M.card : ℝ)} := hr_le
    _ ≤ ∑ _M ∈ cands, Real.exp (-(4 * (n : ℝ))) := Finset.sum_le_sum hterm
    _ = (cands.card : ℝ) * Real.exp (-(4 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (4 : ℝ) ^ n * Real.exp (-(4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcands_card (Real.exp_pos _).le
    _ ≤ Real.exp (-(n : ℝ)) := hexp_bound

/-- Strict positivity `0 < θ(ρ)` whenever `0 < ρ ≤ 1`, edge weights are nonnegative a.s.,
integrable, and have a continuous CDF. -/
theorem weightSaturationLimit_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν)
    (hν_int : Integrable (id : ℝ → ℝ) ν) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    0 < weightSaturationLimit ν ρ := by
  obtain ⟨δ, hδ, htail⟩ := minWeightPlanarMatching_exp_neg_tail hν_nn hν_cdf hρ0 hρ1
  have hθ_tend := (tendsto_expectedMinWeight_div hν_nn hν_int hρ0.le hρ1).1
  have hlow : ∀ᶠ n : ℕ in atTop, δ * (1 - Real.exp (-(n : ℝ))) ≤
      expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    let π : Measure (Fin n × Fin n → ℝ) := Measure.pi (fun _ ↦ ν)
    let w : Fin n × Fin n → (Fin n × Fin n → ℝ) → ℝ := fun e x ↦ x e
    have hw_meas : ∀ e, Measurable (w e) := fun e ↦ measurable_pi_apply e
    have hw_indep : iIndepFun w π :=
      iIndepFun_pi (μ := fun _ : Fin n × Fin n ↦ ν) (X := fun _ (y : ℝ) ↦ y)
        (fun _ ↦ measurable_id.aemeasurable)
    have hw_law : ∀ e, π.map (w e) = ν := fun e ↦
      (measurePreserving_eval (fun _ ↦ ν) e).map_eq
    have hbad := htail hn1 hw_meas hw_indep hw_law
    let Ebad : Set (Fin n × Fin n → ℝ) :=
      {x | minWeightPlanarMatching n (ρ * (n : ℝ)) x ≤ δ * (n : ℝ)}
    have hEbad_m : MeasurableSet Ebad :=
      (measurable_minWeightPlanarMatching n (ρ * (n : ℝ))) measurableSet_Iic
    have hgood : 1 - Real.exp (-(n : ℝ)) ≤ π.real Ebadᶜ := by
      rw [measureReal_compl hEbad_m, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    have hae_nn : ∀ᵐ x ∂π, ∀ e : Fin n × Fin n, 0 ≤ x e := by
      rw [ae_all_iff]
      intro e
      exact (measurePreserving_eval (fun _ ↦ ν) e).quasiMeasurePreserving.ae hν_nn
    have hM_nn : 0 ≤ᵐ[π] fun x ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) x :=
      hae_nn.mono fun x hx ↦ minWeightPlanarMatching_nonneg x hx
    have hM_int : Integrable (fun x ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) x) π := by
      have hm := memLp_minWeightPlanarMatching (P := π) (n := n) (ρ * (n : ℝ)) hw_meas
        (fun e ↦ (memLp_one_iff_integrable.mpr hν_int).comp_measurePreserving
          (measurePreserving_eval (fun _ ↦ ν) e))
      exact hm.integrable le_rfl
    have hmark := mul_meas_ge_le_integral_of_nonneg hM_nn hM_int (δ * (n : ℝ))
    have hsub_compl : Ebadᶜ ⊆ {x | δ * (n : ℝ) ≤ minWeightPlanarMatching n (ρ * (n : ℝ)) x} :=
      fun x hx ↦ le_of_not_ge (by simpa [Ebad] using hx)
    have hprob_le : 1 - Real.exp (-(n : ℝ)) ≤
        π.real {x | δ * (n : ℝ) ≤ minWeightPlanarMatching n (ρ * (n : ℝ)) x} :=
      hgood.trans (measureReal_mono hsub_compl)
    have hE_ge : (δ * (n : ℝ)) * (1 - Real.exp (-(n : ℝ))) ≤
        expectedMinWeight ν n (ρ * (n : ℝ)) := by
      rw [expectedMinWeight_def]
      calc (δ * (n : ℝ)) * (1 - Real.exp (-(n : ℝ)))
          ≤ (δ * (n : ℝ)) * π.real {x | δ * (n : ℝ) ≤ minWeightPlanarMatching n (ρ * (n : ℝ)) x} :=
            mul_le_mul_of_nonneg_left hprob_le (by positivity)
        _ ≤ ∫ x, minWeightPlanarMatching n (ρ * (n : ℝ)) x ∂π := hmark
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    calc δ * (1 - Real.exp (-(n : ℝ)))
        = ((δ * (n : ℝ)) * (1 - Real.exp (-(n : ℝ)))) / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hE_ge hn_pos.le
  have hlhs_tend : Tendsto (fun n : ℕ ↦ δ * (1 - Real.exp (-(n : ℝ)))) atTop (𝓝 δ) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul δ
  have hδ_le : δ ≤ weightSaturationLimit ν ρ := le_of_tendsto_of_tendsto hlhs_tend hθ_tend hlow
  exact lt_of_lt_of_le hδ hδ_le

end LowerTailAndPositivity

/-! ### 2. Strict Upper Saturation Bound `θ(ρ) < μ * ρ` -/

section StrictUpperBound

/-- For `r ≥ 2`, a single-edge planar matching on `K_{r,r}` has strictly smaller expected weight
than the common mean `μ = E[w]` whenever the edge-weight distribution has a continuous CDF:
`expectedMinWeight ν r 1 < ∫ y, y ∂ν`. -/
theorem expectedMinWeight_one_lt_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν) (hν_int : Integrable (id : ℝ → ℝ) ν)
    {r : ℕ} (hr : 2 ≤ r) :
    expectedMinWeight ν r 1 < ∫ y, y ∂ν := by
  let π : Measure (Fin r × Fin r → ℝ) := Measure.pi (fun _ ↦ ν)
  let w : Fin r × Fin r → (Fin r × Fin r → ℝ) → ℝ := fun e x ↦ x e
  let avg : (Fin r × Fin r → ℝ) → ℝ := fun x ↦ (∑ e : Fin r × Fin r, x e) / ((r : ℝ) ^ 2)
  have hw_meas : ∀ e, Measurable (w e) := fun e ↦ measurable_pi_apply e
  have hw_indep : iIndepFun w π :=
    iIndepFun_pi (μ := fun _ : Fin r × Fin r ↦ ν) (X := fun _ (y : ℝ) ↦ y)
      (fun _ ↦ measurable_id.aemeasurable)
  have hw_law : ∀ e, π.map (w e) = ν := fun e ↦
    (measurePreserving_eval (fun _ ↦ ν) e).map_eq
  have hw_cdf : ∀ e, HasContinuousCDF (w e) π := fun e ↦
    ⟨(hw_meas e).aemeasurable, by
      rw [hw_law e]; simpa only [Measure.map_id] using hν_cdf.continuous_cdf⟩
  have hcoord_int : ∀ e : Fin r × Fin r, Integrable (w e) π := fun e ↦
    ((memLp_one_iff_integrable.mpr hν_int).comp_measurePreserving
      (measurePreserving_eval (fun _ ↦ ν) e)).integrable le_rfl
  have havg_int : Integrable avg π :=
    (integrable_finsetSum Finset.univ fun e _ ↦ hcoord_int e).div_const _
  have hM_int : Integrable (fun x ↦ minWeightPlanarMatching r 1 x) π := by
    have hm := memLp_minWeightPlanarMatching (P := π) (n := r) (1 : ℝ) hw_meas
      (fun e ↦ (memLp_one_iff_integrable.mpr hν_int).comp_measurePreserving
        (measurePreserving_eval (fun _ ↦ ν) e))
    exact hm.integrable le_rfl
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hle_pt : ∀ x : Fin r × Fin r → ℝ, minWeightPlanarMatching r 1 x ≤ avg x := fun x ↦ by
    have heach : ∀ e : Fin r × Fin r, minWeightPlanarMatching r 1 x ≤ x e := fun e ↦ by
      have h := minWeightPlanarMatching_le (n := r) (τ := 1) x (isPlanarMatching_singleton e)
        (by simp)
      simpa [matchingWeight_def] using h
    have hsum_le : ((r : ℝ) ^ 2) * minWeightPlanarMatching r 1 x ≤ ∑ e : Fin r × Fin r, x e := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r × Fin r)))
        fun e _ ↦ heach e
      simpa [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, sq] using h1
    exact (le_div_iff₀' hr2_pos).mpr hsum_le
  let e₀ : Fin r × Fin r := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let e₁ : Fin r × Fin r := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have he_ne : ({e₀} : Finset (Fin r × Fin r)) ≠ {e₁} := by
    intro h
    have hmem : e₀ ∈ ({e₁} : Finset (Fin r × Fin r)) := h ▸ Finset.mem_singleton_self e₀
    rw [Finset.mem_singleton] at hmem
    have h2 : (0 : ℕ) = 1 := congrArg (fun p : Fin r × Fin r ↦ p.2.1) hmem
    omega
  have hzero : π {x | x e₀ = x e₁} = 0 := by
    simpa using measure_finset_sum_eq_zero_of_hasContinuousCDF hw_indep hw_cdf he_ne
  have hae_ne : ∀ᵐ x ∂π, x e₀ ≠ x e₁ := by
    rw [ae_iff]
    simpa [Set.compl_ofPred] using hzero
  have hae_lt : ∀ᵐ x ∂π, 0 < avg x - minWeightPlanarMatching r 1 x := by
    filter_upwards [hae_ne] with x hx
    have hdiff_nn : 0 ≤ avg x - minWeightPlanarMatching r 1 x := sub_nonneg.mpr (hle_pt x)
    refine lt_of_le_of_ne hdiff_nn ?_
    intro heq0
    have hsum_eq : ∑ e : Fin r × Fin r, (x e - minWeightPlanarMatching r 1 x) = 0 := by
      have heq_avg : avg x = minWeightPlanarMatching r 1 x := by linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      have : ∑ e : Fin r × Fin r, x e = ((r : ℝ) ^ 2) * minWeightPlanarMatching r 1 x := by
        dsimp only [avg] at heq_avg
        field_simp [hr2_pos.ne'] at heq_avg
        linarith
      push_cast; rw [this]; ring
    have heach_nn : ∀ e ∈ (Finset.univ : Finset (Fin r × Fin r)),
        0 ≤ x e - minWeightPlanarMatching r 1 x := fun e _ ↦ by
      have h := minWeightPlanarMatching_le (n := r) (τ := 1) x (isPlanarMatching_singleton e)
        (by simp)
      simp only [matchingWeight_def, Finset.sum_singleton] at h
      exact sub_nonneg.mpr h
    have hall := Finset.sum_eq_zero_iff_of_nonneg heach_nn |>.mp hsum_eq
    have h0 := hall e₀ (Finset.mem_univ e₀)
    have h1 := hall e₁ (Finset.mem_univ e₁)
    exact hx (by linarith)
  have hdiff_int : Integrable (fun x ↦ avg x - minWeightPlanarMatching r 1 x) π :=
    havg_int.sub hM_int
  have hdiff_pos : 0 < ∫ x, (avg x - minWeightPlanarMatching r 1 x) ∂π := by
    have hnn : 0 ≤ ∫ x, (avg x - minWeightPlanarMatching r 1 x) ∂π :=
      integral_nonneg fun x ↦ sub_nonneg.mpr (hle_pt x)
    refine lt_of_le_of_ne hnn ?_
    intro hint0
    have hae0 : (fun x ↦ avg x - minWeightPlanarMatching r 1 x) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ sub_nonneg.mpr (hle_pt x))
        hdiff_int).mp hint0.symm
    have hae_bad : ∀ᵐ x ∂π, (0 : ℝ) < 0 := by
      filter_upwards [hae_lt, hae0] with x hx1 hx0
      rw [hx0] at hx1
      exact hx1
    obtain ⟨x, hx⟩ := hae_bad.exists
    exact lt_irrefl (0 : ℝ) hx
  have havg_eval : ∫ x, avg x ∂π = ∫ y, y ∂ν := by
    dsimp only [avg]
    rw [integral_div, integral_finsetSum Finset.univ fun e _ ↦ hcoord_int e]
    have heach : ∀ e : Fin r × Fin r, ∫ x, w e x ∂π = ∫ y, y ∂ν := fun e ↦ by
      have hid : AEStronglyMeasurable (fun y : ℝ ↦ y) (π.map (w e)) :=
        measurable_id.aestronglyMeasurable
      rw [← hw_law e, integral_map (hw_meas e).aemeasurable hid]
    rw [Finset.sum_congr rfl fun e _ ↦ heach e, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hr2_pos.ne']
  rw [integral_sub havg_int hM_int, havg_eval, ← expectedMinWeight_def] at hdiff_pos
  linarith

private lemma expectedMinWeight_mul_nat_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable (id : ℝ → ℝ) ν) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    expectedMinWeight ν (r * k) (k : ℝ) ≤ (k : ℝ) * expectedMinWeight ν r 1 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, expectedMinWeight_def]
    have h0 : (fun x : Fin 0 × Fin 0 → ℝ ↦ minWeightPlanarMatching 0 0 x) = fun _ ↦ 0 := by
      ext x
      have heq : minWeightPlanarMatching 0 0 x ≤ 0 := by
        simpa [matchingWeight_def] using
          minWeightPlanarMatching_le x (isPlanarMatching_empty 0) (by simp)
      have hge : 0 ≤ minWeightPlanarMatching 0 0 x :=
        minWeightPlanarMatching_nonneg x (fun e ↦ False.elim (Fin.elim0 e.1))
      exact le_antisymm heq hge
    rw [h0, integral_zero]
  | succ k ih =>
    have h1 : r * (k + 1) = r * k + r := by ring
    have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have h3 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hle_rk : (k : ℝ) ≤ ((r * k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [h1, h2]
    have hsub := expectedMinWeight_add_le hν_int (n₁ := r * k) (n₂ := r) (τ₁ := (k : ℝ))
      (τ₂ := 1) hle_rk h3
    linarith

/-- Strict saturation inequality `θ(ρ) < μ * ρ` for `0 < ρ < 1`. -/
theorem weightSaturationLimit_lt_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν)
    (hν_int : Integrable (id : ℝ → ℝ) ν) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    weightSaturationLimit ν ρ < (∫ y, y ∂ν) * ρ := by
  let r : ℕ := Nat.floor (1 / ρ) + 1
  have hr2 : 2 ≤ r := by
    have h1 : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
    have hfl : 1 ≤ Nat.floor (1 / ρ) := Nat.le_floor (by push_cast; exact h1.le)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hinv_lt : 1 / (r : ℝ) < ρ := by
    have hgt : 1 / ρ < (r : ℝ) := by simpa [r] using Nat.lt_floor_add_one (1 / ρ)
    exact (div_lt_iff₀ hr_pos).mpr ((div_lt_iff₀ hρ0).mp hgt |>.trans_eq (mul_comm _ _))
  have hinv_nn : 0 ≤ 1 / (r : ℝ) := by positivity
  have hinv_le1 : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
    hr_pos.le
  have hθ_inv_lt : weightSaturationLimit ν (1 / (r : ℝ)) < (∫ y, y ∂ν) * (1 / (r : ℝ)) := by
    have ht_inv := (tendsto_expectedMinWeight_div hν_nn hν_int hinv_nn hinv_le1).1
    have hsub_seq : Tendsto (fun k : ℕ ↦ expectedMinWeight ν (r * k) (1 / (r : ℝ) *
        ((r * k : ℕ) : ℝ)) / ((r * k : ℕ) : ℝ)) atTop
        (𝓝 (weightSaturationLimit ν (1 / (r : ℝ)))) :=
      ht_inv.comp (tendsto_id.const_mul_atTop' (by omega : 0 < r))
    have hle_seq : ∀ᶠ k : ℕ in atTop,
        expectedMinWeight ν (r * k) (1 / (r : ℝ) * ((r * k : ℕ) : ℝ)) / ((r * k : ℕ) : ℝ) ≤
          expectedMinWeight ν r 1 / (r : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have harg : 1 / (r : ℝ) * ((r * k : ℕ) : ℝ) = (k : ℝ) := by
        push_cast; field_simp [hr_pos.ne']
      rw [harg]
      have hnum := expectedMinWeight_mul_nat_le hν_int (by omega : 1 ≤ r) k
      have hden_pos : (0 : ℝ) < ((r * k : ℕ) : ℝ) := by push_cast; positivity
      calc expectedMinWeight ν (r * k) (k : ℝ) / ((r * k : ℕ) : ℝ)
          ≤ ((k : ℝ) * expectedMinWeight ν r 1) / ((r * k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = expectedMinWeight ν r 1 / (r : ℝ) := by
            push_cast; field_simp [hr_pos.ne', hk_pos.ne']
    have hθ_le_avg : weightSaturationLimit ν (1 / (r : ℝ)) ≤ expectedMinWeight ν r 1 / (r : ℝ) :=
      le_of_tendsto hsub_seq hle_seq
    have hmean_lt := expectedMinWeight_one_lt_mean hν_cdf hν_int hr2
    have hdiv_lt : expectedMinWeight ν r 1 / (r : ℝ) < (∫ y, y ∂ν) / (r : ℝ) :=
      div_lt_div_of_pos_right hmean_lt hr_pos
    exact hθ_le_avg.trans_lt (hdiv_lt.trans_eq (by ring))
  have hθ_one_le : weightSaturationLimit ν 1 ≤ (∫ y, y ∂ν) * 1 :=
    (tendsto_expectedMinWeight_div hν_nn hν_int zero_le_one le_rfl).2.2
  let t : ℝ := (1 - ρ) / (1 - 1 / (r : ℝ))
  have hden_pos : 0 < 1 - 1 / (r : ℝ) := by linarith
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hcomb : t • (1 / (r : ℝ)) + (1 - t) • (1 : ℝ) = ρ := by
    simp only [smul_eq_mul, mul_one]
    dsimp only [t]
    field_simp [hden_pos.ne', hr_pos.ne', hr1_pos.ne']
    ring
  have hconv := (convexOn_weightSaturationLimit hν_nn hν_int).2
    (show (1 / (r : ℝ)) ∈ Set.Icc (0 : ℝ) 1 from ⟨hinv_nn, hinv_le1⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    ht_pos.le h1t_pos.le (add_sub_cancel t 1)
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hstrict : t * weightSaturationLimit ν (1 / (r : ℝ)) + (1 - t) * weightSaturationLimit ν 1 <
      t * ((∫ y, y ∂ν) * (1 / (r : ℝ))) + (1 - t) * ((∫ y, y ∂ν) * 1) := by
    have ht1 : t * weightSaturationLimit ν (1 / (r : ℝ)) < t * ((∫ y, y ∂ν) * (1 / (r : ℝ))) :=
      mul_lt_mul_of_pos_left hθ_inv_lt ht_pos
    have ht2 : (1 - t) * weightSaturationLimit ν 1 ≤ (1 - t) * ((∫ y, y ∂ν) * 1) :=
      mul_le_mul_of_nonneg_left hθ_one_le h1t_pos.le
    linarith
  have hrhs_eq : t * ((∫ y, y ∂ν) * (1 / (r : ℝ))) + (1 - t) * ((∫ y, y ∂ν) * 1) =
      (∫ y, y ∂ν) * ρ := by
    simp only [smul_eq_mul] at hcomb
    calc t * ((∫ y, y ∂ν) * (1 / (r : ℝ))) + (1 - t) * ((∫ y, y ∂ν) * 1)
        = (∫ y, y ∂ν) * (t * (1 / (r : ℝ)) + (1 - t) * 1) := by ring
      _ = (∫ y, y ∂ν) * ρ := by rw [hcomb]
  exact hconv.trans_lt (hstrict.trans_eq hrhs_eq)

end StrictUpperBound

/-! ### 3. Chatterjee–Dey Fourth-Moment Bound and Almost-Sure Convergence -/

section FourthMomentAndAlmostSure

/-- Chatterjee–Dey fourth-moment inequality expressed in terms of the number of pivotal edges
`L_n = numPivotalEdges` when edge weights have continuous CDFs. -/
theorem minWeightPlanarMatching_fourth_moment_pivotal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ} (hτn : τ ≤ (n : ℝ))
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_cdf : ∀ e, HasContinuousCDF (w e) P) (hw_nn : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω)
    (hw4 : ∀ e, MemLp (w e) 4 P) {M2 M4 : ℝ} (hM2_nn : 0 ≤ M2) (hM4_nn : 0 ≤ M4)
    (hM2 : ∀ e, ∫ ω, w e ω ^ 2 ∂P ≤ M2) (hM4 : ∀ e, ∫ ω, w e ω ^ 4 ∂P ≤ M4) :
    let M_n : Ω → ℝ := fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)
    let L_n : Ω → ℝ := fun ω ↦ (numPivotalEdges n τ (fun e ↦ w e ω) : ℝ)
    ∫ ω, (M_n ω - ∫ ω', M_n ω' ∂P) ^ 4 ∂P ≤
      chatterjeeDeyConst * (∫ ω, L_n ω ^ 2 ∂P) * M2 ^ 2 +
        chatterjeeDeyConst * (∫ ω, L_n ω ∂P) * M4 := by
  intro M_n L_n
  let g : Fin n × Fin n → (Fin n × Fin n → ℝ) → ℝ :=
    fun e x ↦ if e ∈ optPlanarMatching n τ x then 1 else 0
  have hg_m : ∀ e, Measurable (g e) := fun e ↦
    Measurable.ite (measurable_mem_optPlanarMatching n τ e) measurable_const measurable_const
  have hg01 : ∀ e x, 0 ≤ g e x ∧ g e x ≤ 1 := fun e x ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hup : ∀ e x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      minWeightPlanarMatching n τ (Function.update x e y) - minWeightPlanarMatching n τ x ≤
        y * g e x :=
    fun e x y hx _ ↦ minWeightPlanarMatching_update_sub_le hτn (hx e) y
  have hdn : ∀ e x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      minWeightPlanarMatching n τ x - minWeightPlanarMatching n τ (Function.update x e y) ≤
        x e * g e (Function.update x e y) :=
    fun e x y _ hy ↦ minWeightPlanarMatching_sub_update_le hτn x e hy
  have hM4_mem : MemLp M_n 4 P := memLp_minWeightPlanarMatching τ hw_meas hw4
  have hbd := iIndepFun_chatterjeeDey_fourth_moment_bound
    (fun e ↦ (hw_meas e).aemeasurable) hw_indep hw_nn hw4 hM2_nn hM4_nn hM2 hM4
    (measurable_minWeightPlanarMatching n τ) hM4_mem hg_m hg01 hup hdn
  have hsum_eq : ∀ x, (∑ e : Fin n × Fin n, g e x) =
      ((optPlanarMatching n τ x).card : ℝ) := fun x ↦ by
    simp [g]
  have hae_piv := (ae_card_pivotalEdges_eq_of_hasContinuousCDF hτn hw_indep hw_cdf).2.2
  have hae_L : (fun ω ↦ ∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) =ᵐ[P] L_n := by
    filter_upwards [hae_piv] with ω hω
    rw [hsum_eq]; dsimp only [L_n]; exact_mod_cast hω.symm
  have hL2_eq : ∫ ω, (∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) ^ 2 ∂P = ∫ ω, L_n ω ^ 2 ∂P :=
    integral_congr_ae (hae_L.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
  have hL1_eq : ∫ ω, (∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) ∂P = ∫ ω, L_n ω ∂P :=
    integral_congr_ae hae_L
  simpa only [hL2_eq, hL1_eq] using hbd

/-- Quadratic fourth-moment upper bound for `M_n(ρ n)`:
`E[(M_n(ρ n) - E[M_n(ρ n)])^4] ≤ C₁ * (M₂^2 + M₄) * n^2` for all `n` and `ρ ≤ 1`. -/
theorem minWeightPlanarMatching_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν4 : MemLp (id : ℝ → ℝ) 4 ν) (n : ℕ) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_law : ∀ e, P.map (w e) = ν) :
    let M_n : Ω → ℝ := fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w e ω)
    let M₂ : ℝ := ∫ y, y ^ 2 ∂ν
    let M₄ : ℝ := ∫ y, y ^ 4 ∂ν
    ∫ ω, (M_n ω - ∫ ω', M_n ω' ∂P) ^ 4 ∂P ≤
      chatterjeeDeyConst * (M₂ ^ 2 + M₄) * (n : ℝ) ^ 2 := by
  intro M_n M₂ M₄
  have hτn : ρ * (n : ℝ) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_nn : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦
    (ae_map_iff (hw_meas e).aemeasurable measurableSet_Ici).mp (hw_law e ▸ hν_nn)
  have hw4 : ∀ e, MemLp (w e) 4 P := fun e ↦
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hw_meas e).aemeasurable).mp
      (hw_law e ▸ hν4)
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun (y : ℝ) ↦ sq_nonneg y
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun (y : ℝ) ↦ Even.pow_nonneg (by decide) y
  have hM₂ : ∀ e, ∫ ω, w e ω ^ 2 ∂P ≤ M₂ := fun e ↦ by
    have heq : ∫ ω, w e ω ^ 2 ∂P = ∫ y, y ^ 2 ∂(P.map (w e)) :=
      (integral_map (hw_meas e).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [heq, hw_law e]
  have hM₄ : ∀ e, ∫ ω, w e ω ^ 4 ∂P ≤ M₄ := fun e ↦ by
    have heq : ∫ ω, w e ω ^ 4 ∂P = ∫ y, y ^ 4 ∂(P.map (w e)) :=
      (integral_map (hw_meas e).aemeasurable
        (measurable_id.pow_const 4).aestronglyMeasurable).symm
    rw [heq, hw_law e]
  let g : Fin n × Fin n → (Fin n × Fin n → ℝ) → ℝ :=
    fun e x ↦ if e ∈ optPlanarMatching n (ρ * (n : ℝ)) x then 1 else 0
  have hg_m : ∀ e, Measurable (g e) := fun e ↦
    Measurable.ite (measurable_mem_optPlanarMatching n (ρ * (n : ℝ)) e)
      measurable_const measurable_const
  have hg01 : ∀ e x, 0 ≤ g e x ∧ g e x ≤ 1 := fun e x ↦ by
    dsimp only [g]; split_ifs <;> norm_num
  have hup : ∀ e x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      minWeightPlanarMatching n (ρ * (n : ℝ)) (Function.update x e y) -
          minWeightPlanarMatching n (ρ * (n : ℝ)) x ≤ y * g e x :=
    fun e x y hx _ ↦ minWeightPlanarMatching_update_sub_le hτn (hx e) y
  have hdn : ∀ e x y, (∀ i, 0 ≤ x i) → 0 ≤ y →
      minWeightPlanarMatching n (ρ * (n : ℝ)) x -
          minWeightPlanarMatching n (ρ * (n : ℝ)) (Function.update x e y) ≤
        x e * g e (Function.update x e y) :=
    fun e x y _ hy ↦ minWeightPlanarMatching_sub_update_le hτn x e hy
  have hbd := iIndepFun_chatterjeeDey_fourth_moment_bound
    (fun e ↦ (hw_meas e).aemeasurable) hw_indep hw_nn hw4 hM₂_nn hM₄_nn hM₂ hM₄
    (measurable_minWeightPlanarMatching n (ρ * (n : ℝ)))
    (memLp_minWeightPlanarMatching (ρ * (n : ℝ)) hw_meas hw4)
    hg_m hg01 hup hdn
  have hL_le : ∀ x : Fin n × Fin n → ℝ, (∑ e : Fin n × Fin n, g e x) ≤ (n : ℝ) := fun x ↦ by
    have hsum : ∑ e : Fin n × Fin n, g e x =
        ((optPlanarMatching n (ρ * (n : ℝ)) x).card : ℝ) := by simp [g]
    rw [hsum]
    exact_mod_cast (optPlanarMatching_spec hτn x).1.card_le
  have hL_nn : ∀ x : Fin n × Fin n → ℝ, 0 ≤ ∑ e : Fin n × Fin n, g e x := fun x ↦
    Finset.sum_nonneg fun e _ ↦ (hg01 e x).1
  have hL_m : Measurable (fun ω ↦ ∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) :=
    Finset.measurable_sum _ fun e _ ↦ (hg_m e).comp (Measurable.of_eval hw_meas)
  have hL_int : Integrable (fun ω ↦ ∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) P :=
    (integrable_const (n : ℝ)).mono' hL_m.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hL_nn _)]; exact hL_le _)
  have hL2_int : Integrable (fun ω ↦ (∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) ^ 2) P :=
    (integrable_const ((n : ℝ) ^ 2)).mono' (hL_m.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hL_nn _) (hL_le _) 2)
  have hEL1 : ∫ ω, ∑ e : Fin n × Fin n, g e (fun i ↦ w i ω) ∂P ≤ (n : ℝ) :=
    (integral_mono hL_int (integrable_const _) fun ω ↦ hL_le _).trans_eq
      (by simp [Measure.real, measure_univ])
  have hEL2 : ∫ ω, (∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) ^ 2 ∂P ≤ (n : ℝ) ^ 2 :=
    (integral_mono hL2_int (integrable_const _) fun ω ↦
      pow_le_pow_left₀ (hL_nn _) (hL_le _) 2).trans_eq (by simp [Measure.real, measure_univ])
  have hn_le_nsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
  have hC₁ : 0 ≤ chatterjeeDeyConst := chatterjeeDeyConst_pos.le
  calc ∫ ω, (M_n ω - ∫ ω', M_n ω' ∂P) ^ 4 ∂P
      ≤ chatterjeeDeyConst * (∫ ω, (∑ e : Fin n × Fin n, g e (fun i ↦ w i ω)) ^ 2 ∂P) * M₂ ^ 2 +
          chatterjeeDeyConst * (∫ ω, ∑ e : Fin n × Fin n, g e (fun i ↦ w i ω) ∂P) * M₄ := hbd
    _ ≤ chatterjeeDeyConst * (n : ℝ) ^ 2 * M₂ ^ 2 + chatterjeeDeyConst * (n : ℝ) * M₄ := by
        refine add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEL2 hC₁) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEL1 hC₁) hM₄_nn)
    _ ≤ chatterjeeDeyConst * (n : ℝ) ^ 2 * M₂ ^ 2 + chatterjeeDeyConst * (n : ℝ) ^ 2 * M₄ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn_le_nsq hC₁) hM₄_nn)
    _ = chatterjeeDeyConst * (M₂ ^ 2 + M₄) * (n : ℝ) ^ 2 := by ring

/-- Almost-sure convergence `M_n(ρ n) / n → θ(ρ)` for i.i.d. nonnegative edge weights with
finite fourth moment (`MemLp id 4 ν`). -/
theorem tendsto_ae_minWeightPlanarMatching_saturation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν4 : MemLp (id : ℝ → ℝ) 4 ν) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {w : ℕ × ℕ → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hw_indep : iIndepFun w P) (hw_law : ∀ e, P.map (w e) = ν) :
    let M : ℕ → Ω → ℝ := fun n ω ↦
      minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w (e.1.1, e.2.1) ω)
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M n ω / (n : ℝ)) atTop (𝓝 (weightSaturationLimit ν ρ)) := by
  intro M
  have hν_int : Integrable (id : ℝ → ℝ) ν := hν4.integrable (by norm_num)
  have hθ_tend := (tendsto_expectedMinWeight_div hν_nn hν_int hρ0 hρ1).1
  let M₂ : ℝ := ∫ y, y ^ 2 ∂ν
  let M₄ : ℝ := ∫ y, y ^ 4 ∂ν
  let C₂ : ℝ := chatterjeeDeyConst * (M₂ ^ 2 + M₄)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg chatterjeeDeyConst_pos.le
    (add_nonneg (sq_nonneg _) (integral_nonneg fun (y : ℝ) ↦ Even.pow_nonneg (by decide) y))
  let w_n : ∀ n, Fin n × Fin n → Ω → ℝ := fun n e ω ↦ w (e.1.1, e.2.1) ω
  have hinj : ∀ n : ℕ, Function.Injective (fun e : Fin n × Fin n ↦ (e.1.1, e.2.1)) :=
    fun n _ _ h ↦ Prod.ext (Fin.ext (Prod.ext_iff.mp h).1) (Fin.ext (Prod.ext_iff.mp h).2)
  have hw_n_meas : ∀ n e, Measurable (w_n n e) := fun n e ↦ hw_meas (e.1.1, e.2.1)
  have hw_n_indep : ∀ n, iIndepFun (w_n n) P := fun n ↦ hw_indep.precomp (hinj n)
  have hw_n_law : ∀ n e, P.map (w_n n e) = ν := fun n e ↦ hw_law (e.1.1, e.2.1)
  have hlimsup_null : ∀ k : ℕ, P (limsup (fun n : ℕ ↦
      {ω | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        |(M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) / (n : ℝ)|}) atTop) = 0 := fun k ↦ by
    let ε : ℝ := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun n ↦
      {ω | ε ≤ |(M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) / (n : ℝ)|}
    have hprob_le : ∀ n : ℕ, 1 ≤ n → P.real (E n) ≤ (C₂ / ε ^ 4) * (1 / (n : ℝ) ^ 2) :=
      fun n hn1 ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hmean_eq : ∫ ω', M n ω' ∂P = expectedMinWeight ν n (ρ * (n : ℝ)) :=
          integral_minWeightPlanarMatching_eq_expectedMinWeight (ρ * (n : ℝ))
            (hw_n_meas n) (hw_n_indep n) (hw_n_law n)
        have h4 := minWeightPlanarMatching_fourth_moment_le hν_nn hν4 n hρ1
          (hw_n_meas n) (hw_n_indep n) (hw_n_law n)
        dsimp only at h4
        rw [show (fun ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) fun e ↦ w_n n e ω) = M n
            from rfl, hmean_eq] at h4
        let f : Ω → ℝ := fun ω ↦ (M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) ^ 4
        have hw4 : ∀ e, MemLp (w_n n e) 4 P := fun e ↦
          (memLp_map_measure_iff measurable_id.aestronglyMeasurable
            (hw_n_meas n e).aemeasurable).mp (hw_n_law n e ▸ hν4)
        have hM4 : MemLp (M n) 4 P := memLp_minWeightPlanarMatching (ρ * (n : ℝ)) (hw_n_meas n) hw4
        have hf_int : Integrable f P := by
          have hdiff4 : MemLp (fun ω ↦ M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) 4 P :=
            hM4.sub (memLp_const _)
          simpa [f, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using
            hdiff4.integrable_norm_pow (by norm_num : 4 ≠ 0)
        have hmark := mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun ω ↦ Even.pow_nonneg (by decide)
            (M n ω - expectedMinWeight ν n (ρ * (n : ℝ))))
          hf_int ((ε * (n : ℝ)) ^ 4)
        have hsub : E n ⊆ {ω | (ε * (n : ℝ)) ^ 4 ≤ f ω} := fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hω
          have hpow := pow_le_pow_left₀ (by positivity) hω 4
          simpa [f, Even.pow_abs (by decide : Even 4)] using hpow
        have hden_pos : 0 < (ε * (n : ℝ)) ^ 4 := by positivity
        calc P.real (E n)
            ≤ P.real {ω | (ε * (n : ℝ)) ^ 4 ≤ f ω} := measureReal_mono hsub
          _ ≤ (∫ ω, f ω ∂P) / (ε * (n : ℝ)) ^ 4 :=
              (le_div_iff₀' hden_pos).mpr hmark
          _ ≤ (C₂ * (n : ℝ) ^ 2) / (ε * (n : ℝ)) ^ 4 :=
              div_le_div_of_nonneg_right h4 hden_pos.le
          _ = (C₂ / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by
              field_simp [hε.ne', hn_pos.ne']
    have hsum_p : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hsum_tail : Summable (fun n : ℕ ↦ P.real (E n)) :=
      (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun n ↦ hprob_le (n + 1) (Nat.succ_pos n))
        ((summable_nat_add_iff 1).mpr (hsum_p.mul_left (C₂ / ε ^ 4))))
    have hreal0 := measureReal_limsup_eq_zero_of_summable hsum_tail
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top P _)
  have hae_k : ∀ᵐ ω ∂P, ∀ k : ℕ, ω ∉ limsup (fun n : ℕ ↦
      {ω | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        |(M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) / (n : ℝ)|}) atTop :=
    ae_all_iff.mpr fun k ↦ by
      rw [ae_iff]; simpa [Set.compl_ofPred] using hlimsup_null k
  filter_upwards [hae_k] with ω hω
  have hdiff0 : Tendsto
      (fun n : ℕ ↦ M n ω / (n : ℝ) - expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hnot := hω k
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hnot
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : |(M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) / (n : ℝ)| <
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := lt_of_not_ge (hN n hn)
    rw [Real.dist_eq, sub_zero, show M n ω / (n : ℝ) -
        expectedMinWeight ν n (ρ * (n : ℝ)) / (n : ℝ) =
        (M n ω - expectedMinWeight ν n (ρ * (n : ℝ))) / (n : ℝ) by ring]
    exact hlt.trans (by simpa using hk)
  have hsum := hdiff0.add hθ_tend
  simpa using hsum

end FourthMomentAndAlmostSure

/-! ### 4. Combined Theorem 3 and Non-Vacuity Witness on `K_{tot}` -/

section TheoremThreeAndWitness

/-- Combined saturation limit result for i.i.d. nonnegative edge weights on `K_{tot}` with
continuous CDF (`HasContinuousCDF`) and finite second moment: for every `ρ ∈ [0, 1]`, the scaled
minimum planar matching weight `M_n(ρ n) / n` converges in `L²` and in probability to
`θ(ρ) = weightSaturationLimit ν ρ`; moreover `θ` is non-decreasing and convex on `[0, 1]` with
`θ(0) = 0` and `0 < θ(ρ) < μ ρ` strictly for `0 < ρ < 1`, and under finite fourth moment
(`MemLp id 4 ν`) convergence holds almost surely. -/
theorem minWeightPlanarMatching_theorem_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nn : ∀ᵐ y ∂ν, 0 ≤ y) (hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν)
    (hν2 : MemLp (id : ℝ → ℝ) 2 ν) {w : ℕ × ℕ → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_law : ∀ e, P.map (w e) = ν) :
    let θ : ℝ → ℝ := weightSaturationLimit ν
    let μ : ℝ := ∫ y, y ∂ν
    let M : ℝ → ℕ → Ω → ℝ :=
      fun ρ n ω ↦ minWeightPlanarMatching n (ρ * (n : ℝ)) (fun e ↦ w (e.1.1, e.2.1) ω)
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ∫ ω, (M ρ n ω / (n : ℝ) - θ ρ) ^ 2 ∂P) atTop (𝓝 0) ∧
        TendstoInMeasure P (fun n ω ↦ M ρ n ω / (n : ℝ)) atTop (fun _ ↦ θ ρ)) ∧
      MonotoneOn θ (Set.Icc (0 : ℝ) 1) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) θ ∧
      θ 0 = 0 ∧
      (∀ ρ, 0 < ρ → ρ < 1 → 0 < θ ρ ∧ θ ρ < μ * ρ) ∧
      (MemLp (id : ℝ → ℝ) 4 ν → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M ρ n ω / (n : ℝ)) atTop (𝓝 (θ ρ))) := by
  intro θ μ M
  have hν_int : Integrable (id : ℝ → ℝ) ν := hν2.integrable one_le_two
  refine ⟨?_, monotoneOn_weightSaturationLimit hν_nn hν_int,
    convexOn_weightSaturationLimit hν_nn hν_int, weightSaturationLimit_zero hν_nn, ?_, ?_⟩
  · intro ρ ⟨hρ0, hρ1⟩
    exact tendstoInMeasure_minWeightPlanarMatching_saturation hν_nn hν2 hρ0 hρ1
      hw_meas hw_indep hw_law
  · intro ρ hρ0 hρ1
    exact ⟨weightSaturationLimit_pos hν_nn hν_cdf hν_int hρ0 hρ1.le,
      weightSaturationLimit_lt_mul hν_nn hν_cdf hν_int hρ0 hρ1⟩
  · intro hν4 ρ ⟨hρ0, hρ1⟩
    exact tendsto_ae_minWeightPlanarMatching_saturation hν_nn hν4 hρ0 hρ1
      hw_meas hw_indep hw_law

/-- Joint non-vacuity witness on the infinite bipartite graph `K_{tot}` equipped with i.i.d.
`TauCeti.Probability.uniformMeasure 0 1` edge weights (`Measure.infinitePi`), verifying every
hypothesis of `minWeightPlanarMatching_theorem_three` (including `MemLp id 4 ν`) together with
`μ = 1 / 2` and `0 < θ(1 / 2) < 1 / 4`. -/
theorem nonvacuity_theorem_three_uniformMeasure :
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let Ω : Type := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ ν)
    let w : ℕ × ℕ → Ω → ℝ := fun e ω ↦ ω e
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure P ∧
      (∀ᵐ y ∂ν, 0 ≤ y) ∧ HasContinuousCDF (id : ℝ → ℝ) ν ∧
      MemLp (id : ℝ → ℝ) 4 ν ∧
      (∀ e, Measurable (w e)) ∧ iIndepFun w P ∧ (∀ e, P.map (w e) = ν) ∧
      (∫ y, y ∂ν) = 1 / 2 ∧
      0 < weightSaturationLimit ν (1 / 2) ∧ weightSaturationLimit ν (1 / 2) < 1 / 4 := by
  intro ν Ω P w
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hν_nn : ∀ᵐ y ∂ν, 0 ≤ y :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ hx.1.le
  have hν_cdf : HasContinuousCDF (id : ℝ → ℝ) ν :=
    ProbabilityTheory.hasContinuousCDF_id_uniformMeasure_zero_one
  have hν4 : MemLp (id : ℝ → ℝ) 4 ν :=
    ((ProbabilityTheory.isUniform_Icc_iff_hasLaw_uniformMeasure 0 1).mpr
      (HasLaw.id (μ := ν))).memLp_of_Icc zero_lt_one 4
  have hν_int : Integrable (id : ℝ → ℝ) ν := hν4.integrable (by norm_num)
  have hw_meas : ∀ e, Measurable (w e) := fun e ↦ measurable_pi_apply e
  have hw_indep : iIndepFun w P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ ν)
      (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ measurable_id)
  have hw_law : ∀ e, P.map (w e) = ν := fun e ↦ Measure.infinitePi_map_eval _ e
  have hmean : (∫ y, y ∂ν) = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
    norm_num
  have hpos : 0 < weightSaturationLimit ν (1 / 2) :=
    weightSaturationLimit_pos hν_nn hν_cdf hν_int (by norm_num) (by norm_num)
  have hlt : weightSaturationLimit ν (1 / 2) < 1 / 4 := by
    have h1 := weightSaturationLimit_lt_mul hν_nn hν_cdf hν_int
      (ρ := 1 / 2) (by norm_num) (by norm_num)
    rw [hmean] at h1
    linarith
  exact ⟨hν_prob, hP_prob, hν_nn, hν_cdf, hν4, hw_meas, hw_indep, hw_law, hmean, hpos, hlt⟩

end TheoremThreeAndWitness

end Papers.arxiv_2504_06999
