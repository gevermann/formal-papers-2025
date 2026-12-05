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

public import Papers.arxiv_2504_06999.Combinatorics
public import Papers.arxiv_2504_06999.ProbabilityTools
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Minimum Weight Planar Matchings and Quantile Deviation Bounds

This module formalizes Section 3 (Eq. (3.10)) and the Appendix (Eq. (A.1)) of Ganesan
(`arXiv:2504.06999v1`): tail and expectation bounds for maximum planar matching size under an
upper edge-probability bound, standing CDF-envelope and second-moment hypotheses, quantile bounds
(`s_n`, `t_n`), and Theorem 2 (parts (a) and (b)). Theorem 2(c) and the power-law edge-weight
example (Eq. (3.6)) are formalized in `Papers/arxiv_2504_06999/MinimumWeightVariance.lean`.

## Main declarations

* `Papers.arxiv_2504_06999.measureReal_maxPlanarMatchingSize_ge_le`: tail bound for the maximum
  planar matching size under independent upper edge-probability bounds (Eq. (3.10)).
* `Papers.arxiv_2504_06999.integral_maxPlanarMatchingSize_le`: expectation bound
  `E[R_n] ≤ 16 e n √p_up` (Eq. (3.10)).
* `Papers.arxiv_2504_06999.HasWeightCdfBounds`,
  `Papers.arxiv_2504_06999.minWeightLowerQuantile_ne_top`,
  `Papers.arxiv_2504_06999.minWeightUpperQuantile_pos`,
  `Papers.arxiv_2504_06999.minWeightUpperQuantile_eq_top_of_ge_div_eight`,
  `Papers.arxiv_2504_06999.minWeightLowerQuantile_le_minWeightUpperQuantile`: standing edge-weight
  CDF envelope (Eq. (3.1)) and quantile boundary API.
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_ennreal`,
  `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top`:
  Theorem 2(a) (Eq. (3.3)).
* `Papers.arxiv_2504_06999.minWeightPlanarMatching_expectation_ge`,
  `Papers.arxiv_2504_06999.minWeightPlanarMatching_lower_tail_and_expectation`:
  Theorem 2(b) (Eq. (3.4)).

## Source correspondence

* Section 3, Eqs. (3.1)–(3.2), Theorem 2(a)–(b) (Eqs. (3.3)–(3.4)), Eq. (3.10), and Appendix
  Eq. (A.1) in `arXiv:2504.06999v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06999

/-! ### 1. Max Size under Upper Probability Bound (Eq. (3.10) / Appendix Eq. (A.1)) -/

section MaxSizeTail

private lemma measurable_maxPlanarMatchingSize_filter {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {Z : Fin n × Fin n → Ω → Bool} (hZ_meas : ∀ e, Measurable (Z e)) :
    Measurable (fun ω ↦
      (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ)) := by
  have hdisc : Measurable (fun y : Fin n × Fin n → Bool ↦
      (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ y e = true)) : ℝ)) :=
    Measurable.of_discrete
  exact hdisc.comp (Measurable.of_eval hZ_meas)

private lemma measureReal_maxPlanarMatchingSize_ge_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Z : Fin n × Fin n → Ω → Bool} (hZ_indep : iIndepFun Z P) {p_up : ℝ} (hp0 : 0 ≤ p_up)
    (hp_le : ∀ e, P.real {ω | Z e ω = true} ≤ p_up) :
    P.real {ω | k ≤ maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true))} ≤
      ((4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up) / (4 * (k : ℝ))) ^ (2 * k) := by
  let S : Ω → Finset (Fin n × Fin n) := fun ω ↦
    Finset.univ.filter (fun e ↦ Z e ω = true)
  have hsub : {ω | k ≤ maxPlanarMatchingSize (S ω)} ⊆
      ⋃ M ∈ planarMatchingsOfCard n k, ⋂ e ∈ M, {ω | Z e ω = true} := by
    intro ω hω
    obtain ⟨M, hMS, hM_pm, hM_card⟩ := exists_isPlanarMatching_card_eq_maxPlanarMatchingSize (S ω)
    have hkM : k ≤ M.card := hM_card.symm ▸ hω
    obtain ⟨M', hM'M, hM'_card⟩ := Finset.exists_subset_card_eq hkM
    refine Set.mem_iUnion₂.mpr ⟨M', mem_planarMatchingsOfCard.mpr
      ⟨hM_pm.subset hM'M, hM'_card⟩, Set.mem_iInter₂.mpr fun e he ↦ ?_⟩
    exact (Finset.mem_filter.mp (hMS (hM'M he))).2
  have hterm : ∀ M ∈ planarMatchingsOfCard n k,
      P.real (⋂ e ∈ M, {ω | Z e ω = true}) ≤ p_up ^ k := by
    intro M hM
    rw [mem_planarMatchingsOfCard] at hM
    have hmeas_sets : ∀ e ∈ M,
        MeasurableSet[MeasurableSpace.comap (Z e) ⊤] {ω | Z e ω = true} :=
      fun e _ ↦ ⟨{true}, measurableSet_singleton true, rfl⟩
    have hmeas_eq := hZ_indep.meas_biInter hmeas_sets
    have hreal_eq : P.real (⋂ e ∈ M, {ω | Z e ω = true}) =
        ∏ e ∈ M, P.real {ω | Z e ω = true} := by
      rw [measureReal_def, hmeas_eq, ENNReal.toReal_prod]
      rfl
    rw [hreal_eq]
    calc ∏ e ∈ M, P.real {ω | Z e ω = true}
        ≤ ∏ _e ∈ M, p_up := Finset.prod_le_prod₀ (fun e _ ↦ measureReal_nonneg)
          (fun e _ ↦ hp_le e)
      _ = p_up ^ k := by rw [Finset.prod_const, hM.2]
  have hunion : P.real {ω | k ≤ maxPlanarMatchingSize (S ω)} ≤
      (n.choose k : ℝ) ^ 2 * p_up ^ k := by
    have hm_le : P (⋃ M ∈ planarMatchingsOfCard n k, ⋂ e ∈ M, {ω | Z e ω = true}) ≤
        ∑ M ∈ planarMatchingsOfCard n k, P (⋂ e ∈ M, {ω | Z e ω = true}) :=
      measure_biUnion_finset_le _ _
    have hr_le : P.real (⋃ M ∈ planarMatchingsOfCard n k, ⋂ e ∈ M, {ω | Z e ω = true}) ≤
        ∑ M ∈ planarMatchingsOfCard n k, P.real (⋂ e ∈ M, {ω | Z e ω = true}) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        hm_le).trans_eq ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      rfl
    calc P.real {ω | k ≤ maxPlanarMatchingSize (S ω)}
        ≤ P.real (⋃ M ∈ planarMatchingsOfCard n k, ⋂ e ∈ M, {ω | Z e ω = true}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ M ∈ planarMatchingsOfCard n k, P.real (⋂ e ∈ M, {ω | Z e ω = true}) := hr_le
      _ ≤ ∑ _M ∈ planarMatchingsOfCard n k, p_up ^ k := Finset.sum_le_sum hterm
      _ = (n.choose k : ℝ) ^ 2 * p_up ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, card_planarMatchingsOfCard]
          push_cast; rfl
  have hchoose := choose_le_mul_exp_div_pow n hk1
  have hchoose_nn : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
  have hbase_nn : 0 ≤ (n : ℝ) * Real.exp 1 / (k : ℝ) := by positivity
  have hchoose_sq : (n.choose k : ℝ) ^ 2 ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) := by
    calc (n.choose k : ℝ) ^ 2
        ≤ (((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) ^ 2 := pow_le_pow_left₀ hchoose_nn hchoose 2
      _ = ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hpow_eq : ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) * p_up ^ k =
      ((4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up) / (4 * (k : ℝ))) ^ (2 * k) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : Real.sqrt p_up ^ 2 = p_up := Real.sq_sqrt hp0
    calc ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) * p_up ^ k
        = ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) * (Real.sqrt p_up) ^ (2 * k) := by
          conv_lhs => rw [← hsq, ← pow_mul]
      _ = ((n : ℝ) * Real.exp 1 / (k : ℝ) * Real.sqrt p_up) ^ (2 * k) := by rw [← mul_pow]
      _ = ((4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up) / (4 * (k : ℝ))) ^ (2 * k) := by
          congr 1; field_simp [hk_ne]
  have hp_pow_nn : 0 ≤ p_up ^ k := pow_nonneg hp0 k
  have _ := hkn
  calc P.real {ω | k ≤ maxPlanarMatchingSize (S ω)}
      ≤ (n.choose k : ℝ) ^ 2 * p_up ^ k := hunion
    _ ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ (2 * k) * p_up ^ k :=
        mul_le_mul_of_nonneg_right hchoose_sq hp_pow_nn
    _ = ((4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up) / (4 * (k : ℝ))) ^ (2 * k) := hpow_eq

/-- Tail bound for maximum planar matching size under independent upper edge-probability
bounds: for mutually independent Boolean variables `Z` with `P(Z e = true) ≤ p_up`, the
maximum planar matching size `R_n` satisfies
`P(R_n ≥ t) ≤ (1 / 2) ^ (2 * t) ≤ 1 / 2 ^ (4 * e * n * √p_up)` for all
`t ≥ 4 * e * n * √p_up`. -/
theorem measureReal_maxPlanarMatchingSize_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n × Fin n → Ω → Bool}
    (hZ_indep : iIndepFun Z P) {p_up : ℝ} (hp0 : 0 ≤ p_up)
    (hp_le : ∀ e, P.real {ω | Z e ω = true} ≤ p_up)
    {t : ℝ} (ht : 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up ≤ t) :
    let R_n : Ω → ℝ := fun ω ↦
      (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ)
    P.real {ω | t ≤ R_n ω} ≤ (1 / 2 : ℝ) ^ (2 * t) ∧
      P.real {ω | t ≤ R_n ω} ≤ 1 / (2 : ℝ) ^ (4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up) := by
  intro R_n
  set A : ℝ := 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up
  have hA0 : 0 ≤ A := by positivity
  have ht0 : 0 ≤ t := hA0.trans ht
  have hmain : P.real {ω | t ≤ R_n ω} ≤ (1 / 2 : ℝ) ^ (2 * t) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp only [mul_zero, Real.rpow_zero]
      exact measureReal_le_one
    · by_cases htn : (n : ℝ) < t
      · have hempty : {ω | t ≤ R_n ω} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, R_n]
          have hle := (maxPlanarMatchingSize_le
            (Finset.univ.filter (fun e ↦ Z e ω = true))).2
          exact lt_of_le_of_lt (Nat.cast_le.mpr hle) htn
        rw [hempty, measureReal_empty]
        exact Real.rpow_nonneg (by norm_num) _
      · push Not at htn
        let k : ℕ := Nat.ceil t
        have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr ht_pos
        have hkn : k ≤ n := Nat.ceil_le.mpr htn
        have htk : t ≤ (k : ℝ) := Nat.le_ceil t
        have hsub : {ω | t ≤ R_n ω} ⊆
            {ω | k ≤ maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true))} :=
          fun _ hω ↦ Nat.ceil_le.mpr hω
        have hbd := measureReal_maxPlanarMatchingSize_ge_nat_le hk1 hkn hZ_indep hp0 hp_le
        have hAk : A / (4 * (k : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [ht.trans htk]
        have hpow_le : (A / (4 * (k : ℝ))) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hAk (2 * k)
        have hquarter : (1 / 4 : ℝ) ^ (2 * k) = (1 / 2 : ℝ) ^ (4 * k) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← mul_assoc]
          norm_num
        have hhalf_mono : (1 / 2 : ℝ) ^ (4 * k) ≤ (1 / 2 : ℝ) ^ (2 * t) := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) (4 * k)]
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          push_cast
          linarith
        exact (measureReal_mono hsub).trans (hbd.trans (hpow_le.trans (hquarter ▸ hhalf_mono)))
  refine ⟨hmain, hmain.trans ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (2 * t) = 1 / (2 : ℝ) ^ (2 * t) := by
    rw [one_div, Real.inv_rpow (by norm_num), one_div]
  rw [hpow]
  gcongr
  · norm_num
  · linarith

/-- Expectation upper bound for maximum planar matching size under independent upper
edge-probability bounds `P(Z e = true) ≤ p_up`: `E[R_n] ≤ 16 * e * n * √p_up`. -/
theorem integral_maxPlanarMatchingSize_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Z : Fin n × Fin n → Ω → Bool}
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_indep : iIndepFun Z P)
    {p_up : ℝ} (hp0 : 0 ≤ p_up) (hp_le : ∀ e, P.real {ω | Z e ω = true} ≤ p_up) :
    ∫ ω, (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ) ∂P ≤
      16 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up := by
  let S : Ω → Finset (Fin n × Fin n) := fun ω ↦ Finset.univ.filter (fun e ↦ Z e ω = true)
  let N : Ω → ℕ := fun ω ↦ maxPlanarMatchingSize (S ω)
  set A : ℝ := 4 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up
  have hA0 : 0 ≤ A := by positivity
  have hN_le : ∀ ω, N ω ≤ n := fun ω ↦ (maxPlanarMatchingSize_le (S ω)).2
  have hN_sum : (fun ω ↦ (N ω : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.Icc 1 n, (Set.indicator {ω' | k ≤ N ω'} (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    have heq : (Finset.Icc 1 n).filter (fun k ↦ k ≤ N ω) = Finset.Icc 1 (N ω) := by
      have hle := hN_le ω
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
  have hmeas_ind : ∀ k ∈ Finset.Icc 1 n,
      MeasurableSet {ω | k ≤ N ω} := fun k _ ↦ by
    have hset : {ω | k ≤ N ω} =
        {ω | (k : ℝ) ≤ (maxPlanarMatchingSize (S ω) : ℝ)} := by
      ext ω; simp [N, S]
    rw [hset]
    exact (measurable_maxPlanarMatchingSize_filter hZ_meas) measurableSet_Ici
  have hint_ind : ∀ k ∈ Finset.Icc 1 n,
      Integrable (Set.indicator {ω' | k ≤ N ω'} (fun _ ↦ (1 : ℝ))) P := fun k hk ↦
    (integrable_const (1 : ℝ)).indicator (hmeas_ind k hk)
  have hE_eq : ∫ ω, (N ω : ℝ) ∂P = ∑ k ∈ Finset.Icc 1 n, P.real {ω | k ≤ N ω} := by
    rw [hN_sum, integral_finsetSum _ hint_ind]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_indicator (hmeas_ind k hk), setIntegral_const, smul_eq_mul, mul_one]
  rw [show (fun ω ↦ (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ)) =
      fun ω ↦ (N ω : ℝ) from rfl, hE_eq]
  have htarget : 4 * A = 16 * Real.exp 1 * (n : ℝ) * Real.sqrt p_up := by dsimp [A]; ring
  rw [← htarget]
  by_cases hA1 : A < 1
  · have hterm : ∀ k ∈ Finset.Icc 1 n,
        P.real {ω | k ≤ N ω} ≤ (A / 16) * (1 / 16 : ℝ) ^ (k - 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hbd := measureReal_maxPlanarMatchingSize_ge_nat_le hk.1 hk.2 hZ_indep hp0 hp_le
      have hdiv : A / (4 * (k : ℝ)) ≤ A / 4 := by
        refine div_le_div_of_nonneg_left hA0 (by positivity) ?_
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
        linarith
      have hpow : (A / (4 * (k : ℝ))) ^ (2 * k) ≤ (A / 4) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hdiv (2 * k)
      have hpow_split : (A / 4) ^ (2 * k) = (A / 4) ^ 2 * ((A / 4) ^ 2) ^ (k - 1) := by
        have hk_eq : 2 * k = 2 + 2 * (k - 1) := by omega
        rw [hk_eq, pow_add, pow_mul]
      have hsq1 : (A / 4) ^ 2 ≤ A / 16 := by nlinarith
      have hsq2 : ((A / 4) ^ 2) ^ (k - 1) ≤ (1 / 16 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) (k - 1)
      calc P.real {ω | k ≤ N ω}
          ≤ (A / (4 * (k : ℝ))) ^ (2 * k) := hbd
        _ ≤ (A / 4) ^ (2 * k) := hpow
        _ = (A / 4) ^ 2 * ((A / 4) ^ 2) ^ (k - 1) := hpow_split
        _ ≤ (A / 16) * (1 / 16 : ℝ) ^ (k - 1) :=
            mul_le_mul hsq1 hsq2 (pow_nonneg (sq_nonneg _) _) (by positivity)
    have hgeom : ∑ k ∈ Finset.Icc 1 n, (1 / 16 : ℝ) ^ (k - 1) ≤ 16 / 15 := by
      have hshift : ∑ k ∈ Finset.Icc 1 n, (1 / 16 : ℝ) ^ (k - 1) =
          ∑ j ∈ Finset.range n, (1 / 16 : ℝ) ^ j := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h₁ k₂ h₂ heq
          rw [Finset.mem_Icc] at h₁ h₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift, geom_sum_eq (by norm_num : (1 / 16 : ℝ) ≠ 1)]
      have hpos : 0 ≤ (1 / 16 : ℝ) ^ n := by positivity
      have h15 : ((1 / 16 : ℝ) ^ n - 1) / (1 / 16 - 1) =
          (1 - (1 / 16 : ℝ) ^ n) * (16 / 15) := by ring
      linarith
    calc ∑ k ∈ Finset.Icc 1 n, P.real {ω | k ≤ N ω}
        ≤ ∑ k ∈ Finset.Icc 1 n, (A / 16) * (1 / 16 : ℝ) ^ (k - 1) := Finset.sum_le_sum hterm
      _ = (A / 16) * ∑ k ∈ Finset.Icc 1 n, (1 / 16 : ℝ) ^ (k - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A / 16) * (16 / 15) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 4 * A := by linarith
  · push Not at hA1
    set m : ℕ := Nat.floor A
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hA1)
    have hmA : (m : ℝ) ≤ A := Nat.floor_le hA0
    have hAm : A < (m : ℝ) + 1 := Nat.lt_floor_add_one A
    let S₁ := (Finset.Icc 1 n).filter (fun k ↦ k ≤ m)
    let S₂ := (Finset.Icc 1 n).filter (fun k ↦ m < k)
    have hsplit : Finset.Icc 1 n = S₁ ∪ S₂ := by
      ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
    have hS₁ : ∑ k ∈ S₁, P.real {ω | k ≤ N ω} ≤ A := by
      calc ∑ k ∈ S₁, P.real {ω | k ≤ N ω}
          ≤ ∑ _k ∈ S₁, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = (S₁.card : ℝ) := by simp
        _ ≤ (m : ℝ) := by
            have hsub : S₁ ⊆ Finset.Icc 1 m := fun k hk ↦ by
              simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
        _ ≤ A := hmA
    have hS₂_term : ∀ k ∈ S₂,
        P.real {ω | k ≤ N ω} ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - (m + 1)) := by
      intro k hk
      simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hk
      have hbd := measureReal_maxPlanarMatchingSize_ge_nat_le hk.1.1 hk.1.2 hZ_indep hp0 hp_le
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1.1
      have hAk : A / (4 * (k : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hkm : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk.2
        linarith
      have hpow : (A / (4 * (k : ℝ))) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hAk (2 * k)
      have hpow2 : (1 / 4 : ℝ) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow3 : (1 / 4 : ℝ) ^ k ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - (m + 1)) := by
        have hk_eq : k = (m + 1) + (k - (m + 1)) := by omega
        nth_rw 1 [hk_eq]
        rw [pow_add]
        have hm2 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        norm_num only at hm2
        exact mul_le_mul_of_nonneg_right hm2 (by positivity)
      exact hbd.trans (hpow.trans (hpow2.trans hpow3))
    have hS₂ : ∑ k ∈ S₂, P.real {ω | k ≤ N ω} ≤ A := by
      have hgeom : ∑ k ∈ S₂, (1 / 4 : ℝ) ^ (k - (m + 1)) ≤ 4 / 3 := by
        have hsub : S₂ ⊆ Finset.Icc (m + 1) n := fun k hk ↦ by
          simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
        calc ∑ k ∈ S₂, (1 / 4 : ℝ) ^ (k - (m + 1))
            ≤ ∑ k ∈ Finset.Icc (m + 1) n, (1 / 4 : ℝ) ^ (k - (m + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = ∑ j ∈ Finset.range (n + 1 - (m + 1)), (1 / 4 : ℝ) ^ j := by
              refine Finset.sum_bij (fun k _ ↦ k - (m + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
              · intro k₁ h₁ k₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨j + (m + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
          _ ≤ 4 / 3 := by
              rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
              have hpos : 0 ≤ (1 / 4 : ℝ) ^ (n + 1 - (m + 1)) := by positivity
              have h43 : ((1 / 4 : ℝ) ^ (n + 1 - (m + 1)) - 1) / (1 / 4 - 1) =
                  (1 - (1 / 4 : ℝ) ^ (n + 1 - (m + 1))) * (4 / 3) := by ring
              linarith
      calc ∑ k ∈ S₂, P.real {ω | k ≤ N ω}
          ≤ ∑ k ∈ S₂, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - (m + 1)) := Finset.sum_le_sum hS₂_term
        _ = (1 / 16 : ℝ) * ∑ k ∈ S₂, (1 / 4 : ℝ) ^ (k - (m + 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 16 : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ A := by linarith
    rw [hsplit, Finset.sum_union hdisj]
    linarith

end MaxSizeTail

/-! ### 2. Standing Edge-Weight Hypotheses and Quantile API -/

section WeightHypotheses

/-- Standing edge-weight CDF envelope hypothesis: `F_low ≤ F_up` are non-decreasing `[0, 1]`-valued
functions bounding `P(w(e) ≤ x)` uniformly across all edges `e : Fin n × Fin n`, with
`F_up 0 = 0`. -/
structure HasWeightCdfBounds {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F_low F_up : ℝ → ℝ) (w : Fin n × Fin n → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Lower CDF envelope `F_low` is non-decreasing. -/
  mono_low : Monotone F_low
  /-- Upper CDF envelope `F_up` is non-decreasing. -/
  mono_up : Monotone F_up
  /-- Nonnegativity of `F_low`. -/
  nonneg_low : ∀ x, 0 ≤ F_low x
  /-- Ordering `F_low ≤ F_up`. -/
  le_up : ∀ x, F_low x ≤ F_up x
  /-- Upper bound `F_up ≤ 1`. -/
  up_le_one : ∀ x, F_up x ≤ 1
  /-- Uniform lower CDF bound `F_low x ≤ P(w e ≤ x)`. -/
  cdf_low_le : ∀ e x, F_low x ≤ P.real {ω | w e ω ≤ x}
  /-- Uniform upper CDF bound `P(w e ≤ x) ≤ F_up x`. -/
  cdf_le_up : ∀ e x, P.real {ω | w e ω ≤ x} ≤ F_up x
  /-- Vanishing at zero `F_up 0 = 0`. -/
  up_zero : F_up 0 = 0

/-- Definitional expansion of `HasWeightCdfBounds`. -/
theorem hasWeightCdfBounds_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F_low F_up : ℝ → ℝ) (w : Fin n × Fin n → Ω → ℝ) (P : Measure Ω) :
    HasWeightCdfBounds F_low F_up w P =
      (Monotone F_low ∧ Monotone F_up ∧ (∀ x, 0 ≤ F_low x) ∧ (∀ x, F_low x ≤ F_up x) ∧
        (∀ x, F_up x ≤ 1) ∧ (∀ e x, F_low x ≤ P.real {ω | w e ω ≤ x}) ∧
        (∀ e x, P.real {ω | w e ω ≤ x} ≤ F_up x) ∧ F_up 0 = 0) := by
  refine propext ⟨fun h ↦ ⟨h.mono_low, h.mono_up, h.nonneg_low, h.le_up, h.up_le_one,
    h.cdf_low_le, h.cdf_le_up, h.up_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Unfolding equivalence for `HasWeightCdfBounds`. -/
@[simp, grind =]
theorem hasWeightCdfBounds_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (F_low F_up : ℝ → ℝ) (w : Fin n × Fin n → Ω → ℝ) (P : Measure Ω) :
    HasWeightCdfBounds F_low F_up w P ↔
      Monotone F_low ∧ Monotone F_up ∧ (∀ x, 0 ≤ F_low x) ∧ (∀ x, F_low x ≤ F_up x) ∧
        (∀ x, F_up x ≤ 1) ∧ (∀ e x, F_low x ≤ P.real {ω | w e ω ≤ x}) ∧
        (∀ e x, P.real {ω | w e ω ≤ x} ≤ F_up x) ∧ F_up 0 = 0 := by
  rw [hasWeightCdfBounds_def]

/-- Whenever `1 ≤ τ ≤ n` and each edge weight has second moment at most `M₂`, the lower quantile
`minWeightLowerQuantile n τ F_up` is finite (`≠ ∞`). -/
theorem minWeightLowerQuantile_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) {F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_mem2 : ∀ e, MemLp (w e) 2 P)
    {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hF_up : ∀ e x, P.real {ω | w e ω ≤ x} ≤ F_up x) :
    minWeightLowerQuantile n τ F_up ≠ ∞ := by
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := hτ1.trans hτn
    exact_mod_cast this
  let e₀ : Fin n × Fin n := (⟨0, hn1⟩, ⟨0, hn1⟩)
  have hM₂_nn : 0 ≤ M₂ := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hM₂ e₀)
  let x : ℝ := Real.sqrt (2 * M₂) + 1
  have hx_pos : 0 < x := by positivity
  have hx_sq : 2 * M₂ < x ^ 2 := by
    have hsq : Real.sqrt (2 * M₂) ^ 2 = 2 * M₂ := Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt (2 * M₂) := Real.sqrt_nonneg _
    nlinarith
  have hmarkov : P.real {ω | x < w e₀ ω} ≤ M₂ / x ^ 2 := by
    have hsub : {ω | x < w e₀ ω} ⊆
        {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal ((w e₀ ω) ^ 2)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hmeas_sq : Measurable (fun ω ↦ ENNReal.ofReal ((w e₀ ω) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hw_meas e₀).pow_const 2)
    have hmark := mul_meas_ge_le_lintegral (μ := P) hmeas_sq (ENNReal.ofReal (x ^ 2))
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_mem2 e₀).integrable_sq
      (.of_forall fun ω ↦ sq_nonneg _)] at hmark
    have hx_enn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (x ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos hx_pos)
    have hdiv : P {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal ((w e₀ ω) ^ 2)} ≤
        ENNReal.ofReal (M₂ / x ^ 2) := by
      have hle_m2 : ENNReal.ofReal (∫ ω, (w e₀ ω) ^ 2 ∂P) ≤ ENNReal.ofReal M₂ :=
        ENNReal.ofReal_le_ofReal (hM₂ e₀)
      rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hx_pos)]
      refine (ENNReal.le_div_iff_mul_le (Or.inl hx_enn_pos.ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
      rw [mul_comm]
      exact hmark.trans hle_m2
    calc P.real {ω | x < w e₀ ω}
        ≤ P.real {ω | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal ((w e₀ ω) ^ 2)} :=
          measureReal_mono hsub
      _ ≤ (ENNReal.ofReal (M₂ / x ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv
      _ = M₂ / x ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hcomp : P.real {ω | w e₀ ω ≤ x} = 1 - P.real {ω | x < w e₀ ω} := by
    have hset : {ω | w e₀ ω ≤ x} = {ω | x < w e₀ ω}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    have hmeas_gt : MeasurableSet {ω | x < w e₀ ω} := (hw_meas e₀) measurableSet_Ioi
    rw [hset, measureReal_compl hmeas_gt]
    simp
  have hlt_half : M₂ / x ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hx_pos) two_pos]
    linarith
  have htau_le : (τ / (64 * (n : ℝ))) ^ 2 ≤ 1 / 2 := by
    have h1 : τ / (64 * (n : ℝ)) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h0 : 0 ≤ τ / (64 * (n : ℝ)) := by positivity
    nlinarith
  have hmem : ENNReal.ofReal x ∈
      {y : ℝ≥0∞ | 0 < y ∧ y ≠ ∞ ∧ (τ / (64 * (n : ℝ))) ^ 2 ≤ F_up y.toReal} := by
    refine ⟨ENNReal.ofReal_pos.mpr hx_pos, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal hx_pos.le]
    have hF_half : 1 / 2 ≤ F_up x := by
      calc (1 / 2 : ℝ) ≤ 1 - M₂ / x ^ 2 := by linarith
        _ ≤ 1 - P.real {ω | x < w e₀ ω} := by linarith
        _ = P.real {ω | w e₀ ω ≤ x} := hcomp.symm
        _ ≤ F_up x := hF_up e₀ x
    exact htau_le.trans hF_half
  have hs_le : minWeightLowerQuantile n τ F_up ≤ ENNReal.ofReal x := by
    rw [minWeightLowerQuantile_def]
    exact sInf_le hmem
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs_le

private lemma tendsto_measureReal_le_inv_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun k : ℕ ↦ P.real {ω | f ω ≤ 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (P.real {ω | f ω ≤ 0})) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | f ω ≤ 1 / ((k : ℝ) + 1)}
  have hA_anti : Antitone A := fun k m hkm ω hω ↦ by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hkm 1
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ hf measurableSet_Iic
  have hInter : ⋂ k : ℕ, A k = {ω | f ω ≤ 0} := by
    ext ω
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hlim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall h)
    · intro h k
      exact h.trans (by positivity)
  have htend : Tendsto (fun k : ℕ ↦ P (A k)) atTop (𝓝 (P {ω | f ω ≤ 0})) := by
    rw [← hInter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top P _⟩
  simp only [measureReal_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp htend

private lemma HasWeightCdfBounds.ae_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {F_low F_up : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hbounds : HasWeightCdfBounds F_low F_up w P)
    (e : Fin n × Fin n) : ∀ᵐ ω ∂P, 0 < w e ω := by
  have hr : P.real {ω | w e ω ≤ 0} = 0 :=
    le_antisymm ((hbounds.cdf_le_up e 0).trans_eq hbounds.up_zero) measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
  have hnull : P {ω | w e ω ≤ 0} = 0 := hr.resolve_right (measure_ne_top P _)
  rw [ae_iff]
  convert hnull using 2
  ext ω; simp

/-- Under `1 ≤ τ`, `1 ≤ n`, and `F_up 0 = 0`, `minWeightUpperQuantile n τ F_low` is strictly
positive. -/
theorem minWeightUpperQuantile_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 1 ≤ τ)
    {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hbounds : HasWeightCdfBounds F_low F_up w P) :
    0 < minWeightUpperQuantile n τ F_low := by
  let e₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hmeas_zero : P.real {ω | w e₀ ω ≤ 0} = 0 :=
    le_antisymm ((hbounds.cdf_le_up e₀ 0).trans_eq hbounds.up_zero) measureReal_nonneg
  have htend_real := hmeas_zero ▸ tendsto_measureReal_le_inv_succ (P := P) (hw_meas e₀)
  have hq_pos : 0 < (8 * τ / (n : ℝ)) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend_real).2 _ hq_pos).exists
  let x : ℝ := 1 / ((k : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hmem : ENNReal.ofReal x ∈
      {y : ℝ≥0∞ | 0 < y ∧ y ≠ ∞ ∧ F_low y.toReal ≤ (8 * τ / (n : ℝ)) ^ 2} := by
    refine ⟨ENNReal.ofReal_pos.mpr hx_pos, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal hx_pos.le]
    exact (hbounds.cdf_low_le e₀ x).trans hk.le
  rw [minWeightUpperQuantile_def]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hx_pos) (le_sSup hmem)

/-- Whenever `τ ≥ n / 8` (`n ≥ 1`) and `F_low ≤ 1`, the upper quantile
`minWeightUpperQuantile n τ F_low` equals `∞` (`⊤`). -/
theorem minWeightUpperQuantile_eq_top_of_ge_div_eight {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ : (n : ℝ) / 8 ≤ τ) {F_low : ℝ → ℝ} (hF1 : ∀ x, F_low x ≤ 1) :
    minWeightUpperQuantile n τ F_low = ∞ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hge1 : 1 ≤ (8 * τ / (n : ℝ)) ^ 2 := by
    have h1 : 1 ≤ 8 * τ / (n : ℝ) := (one_le_div hn_pos).mpr (by linarith)
    nlinarith
  rw [minWeightUpperQuantile_def, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  let b : ℝ≥0∞ := ENNReal.ofReal (a.toReal + 1)
  have hb_pos : 0 < b := ENNReal.ofReal_pos.mpr (by linarith [ENNReal.toReal_nonneg (a := a)])
  have hab : a < b := by
    rw [← ENNReal.ofReal_toReal ha.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr
      (by linarith)
  have hb_mem : b ∈ {y : ℝ≥0∞ | 0 < y ∧ y ≠ ∞ ∧ F_low y.toReal ≤ (8 * τ / (n : ℝ)) ^ 2} :=
    ⟨hb_pos, ENNReal.ofReal_ne_top, (hF1 b.toReal).trans hge1⟩
  exact lt_of_lt_of_le hab (le_sSup hb_mem)

/-- Whenever `F_low` is monotone and eventually exceeds `(8 * τ / n) ^ 2` (in particular when
`0 ≤ τ < n / 8` and `F_low x → 1` as `x → ∞`), `minWeightUpperQuantile n τ F_low` is finite. -/
theorem minWeightUpperQuantile_ne_top_of_exists_lt {n : ℕ} {τ : ℝ} {F_low : ℝ → ℝ}
    (hmono : Monotone F_low) (hgt : ∃ x : ℝ, (8 * τ / (n : ℝ)) ^ 2 < F_low x) :
    minWeightUpperQuantile n τ F_low ≠ ∞ := by
  obtain ⟨x, hx⟩ := hgt
  have hle : minWeightUpperQuantile n τ F_low ≤ ENNReal.ofReal (max x 0) := by
    rw [minWeightUpperQuantile_def]
    refine sSup_le fun y hy ↦ ?_
    rcases hy with ⟨_, hy_top, hyF⟩
    have hy_le : y.toReal ≤ max x 0 := by
      by_contra hlt
      push Not at hlt
      have hxy : x ≤ y.toReal := (le_max_left x 0).trans hlt.le
      exact not_le_of_gt (lt_of_lt_of_le hx (hmono hxy)) hyF
    calc y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy_top).symm
      _ ≤ ENNReal.ofReal (max x 0) := ENNReal.ofReal_le_ofReal hy_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- If `1 ≤ n`, `0 ≤ τ < n / 8`, and `F_low` is monotone with `F_low x → 1` as `x → ∞`, then
`minWeightUpperQuantile n τ F_low ≠ ∞`. -/
theorem minWeightUpperQuantile_ne_top_of_tendsto_one {n : ℕ} (hn : 1 ≤ n) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ8 : τ < (n : ℝ) / 8) {F_low : ℝ → ℝ} (hmono : Monotone F_low)
    (htend : Tendsto F_low atTop (𝓝 1)) :
    minWeightUpperQuantile n τ F_low ≠ ∞ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_lt : (8 * τ / (n : ℝ)) ^ 2 < 1 := by
    have h1 : 8 * τ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    have h0 : 0 ≤ 8 * τ / (n : ℝ) := by positivity
    nlinarith
  exact minWeightUpperQuantile_ne_top_of_exists_lt hmono ((tendsto_order.mp htend).1 _ hq_lt).exists

/-- Order comparison `minWeightLowerQuantile n τ F_up ≤ minWeightUpperQuantile n τ F_low`
whenever `F_low ≤ F_up`. -/
theorem minWeightLowerQuantile_le_minWeightUpperQuantile (n : ℕ) (τ : ℝ)
    {F_low F_up : ℝ → ℝ} (hF : ∀ x, F_low x ≤ F_up x) :
    minWeightLowerQuantile n τ F_up ≤ minWeightUpperQuantile n τ F_low :=
  minWeightLowerQuantile_le_upperQuantile n τ hF

/-- Monotonicity of `minWeightLowerQuantile` in `τ` for `0 ≤ τ₁ ≤ τ₂`. -/
theorem minWeightLowerQuantile_mono_size {n : ℕ} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₁ ≤ τ₂) (F_up : ℝ → ℝ) :
    minWeightLowerQuantile n τ₁ F_up ≤ minWeightLowerQuantile n τ₂ F_up := by
  rw [minWeightLowerQuantile_def, minWeightLowerQuantile_def]
  refine sInf_le_sInf fun x hx ↦ ?_
  refine ⟨hx.1, hx.2.1, le_trans ?_ hx.2.2⟩
  have h1 : τ₁ / (64 * (n : ℝ)) ≤ τ₂ / (64 * (n : ℝ)) :=
    div_le_div_of_nonneg_right hτ (by positivity)
  have h0 : 0 ≤ τ₁ / (64 * (n : ℝ)) := by positivity
  nlinarith

/-- Whenever `t_n := minWeightUpperQuantile n τ F_low < ∞`, every edge satisfies
`(8 * τ / n)^2 ≤ P(w e ≤ 2 * t_n.toReal)` (covering both `t_n = 0` and `0 < t_n < ∞`). -/
theorem sq_eight_mul_div_le_measureReal_two_mul_upperQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ} {F_low : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (hF_low : ∀ e x, F_low x ≤ P.real {ω | w e ω ≤ x})
    (ht_fin : minWeightUpperQuantile n τ F_low ≠ ∞) (e : Fin n × Fin n) :
    (8 * τ / (n : ℝ)) ^ 2 ≤
      P.real {ω | w e ω ≤ 2 * (minWeightUpperQuantile n τ F_low).toReal} := by
  let t : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht0 | ht_pos
  · rw [show (minWeightUpperQuantile n τ F_low).toReal = 0 by
      change t.toReal = 0; rw [← ht0, ENNReal.toReal_zero], mul_zero]
    have htend_real := tendsto_measureReal_le_inv_succ (P := P) (hw_meas e)
    have hbound : ∀ k : ℕ, (8 * τ / (n : ℝ)) ^ 2 ≤ P.real {ω | w e ω ≤ 1 / ((k : ℝ) + 1)} :=
      fun k ↦ by
        let x : ℝ := 1 / ((k : ℝ) + 1)
        have hx_pos : 0 < x := by positivity
        have hnot : ENNReal.ofReal x ∉
            {y : ℝ≥0∞ | 0 < y ∧ y ≠ ∞ ∧ F_low y.toReal ≤ (8 * τ / (n : ℝ)) ^ 2} := by
          intro hmem
          have hle := le_sSup hmem
          rw [← minWeightUpperQuantile_def] at hle
          change ENNReal.ofReal x ≤ t at hle
          rw [← ht0] at hle
          exact not_le_of_gt (ENNReal.ofReal_pos.mpr hx_pos) hle
        simp only [Set.mem_ofPred_eq, not_and, not_le] at hnot
        have hlt := hnot (ENNReal.ofReal_pos.mpr hx_pos) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hx_pos.le] at hlt
        exact hlt.le.trans (hF_low e x)
    exact ge_of_tendsto htend_real (.of_forall hbound)
  · exact (minWeightUpperQuantile_lt_cdf ht_pos ht_fin).le.trans (hF_low e _)

end WeightHypotheses

/-! ### 3. Theorem 2(a): Upper Tail and Upper Expectation Bound -/

section Theorem2a

private lemma exp_neg_four_le_one_div_32 : Real.exp (-4) ≤ 1 / 32 := by
  have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (32 : ℝ) ≤ Real.exp 4 := by
    have h1 : (32 : ℝ) ≤ (5 / 2 : ℝ) ^ 4 := by norm_num
    have h2 : (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    have h3 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)

private lemma integral_indicator_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∫ ω, f ω ^ 2 ∂P ≤ M₂)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫ ω, E.indicator (fun ω' ↦ |f ω'|) ω ∂P ≤ Real.sqrt M₂ * Real.sqrt (P.real E) := by
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hind_int : Integrable (E.indicator (fun ω' ↦ |f ω'|)) P := hf_int.abs.indicator hE
  rcases eq_or_lt_of_le hM₂_nn with rfl | hM₂_pos
  · have hsq_zero : ∫ ω, f ω ^ 2 ∂P = 0 :=
      le_antisymm hM₂ (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_sq : (fun ω ↦ f ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hf.integrable_sq).mp
        hsq_zero
    have hae_ind : E.indicator (fun ω' ↦ |f ω'|) =ᵐ[P] 0 := by
      filter_upwards [hae_sq] with ω hω
      have hfw : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [hfw]
    have h0 : ∫ ω, E.indicator (fun ω' ↦ |f ω'|) ω ∂P = 0 :=
      (integral_congr_ae hae_ind).trans (MeasureTheory.integral_zero Ω ℝ)
    rw [h0]
    simp
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := E)) with hp0 | hp_pos
    · have hP0 : P E = 0 := by
        have hp0' : (P E).toReal = 0 := hp0.symm
        rw [ENNReal.toReal_eq_zero_iff] at hp0'
        exact hp0'.resolve_right (measure_ne_top P E)
      have hae_ind : E.indicator (fun ω' ↦ |f ω'|) =ᵐ[P] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hP0
        by_contra hnot
        exact hω (by simp [hnot])
      have h0 : ∫ ω, E.indicator (fun ω' ↦ |f ω'|) ω ∂P = 0 :=
        (integral_congr_ae hae_ind).trans (MeasureTheory.integral_zero Ω ℝ)
      rw [h0, ← hp0]
      simp
    · set t : ℝ := Real.sqrt (M₂ / P.real E)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM₂_pos hp_pos)
      have hpt : ∀ ω, E.indicator (fun ω' ↦ |f ω'|) ω ≤
          (1 / (2 * t)) * f ω ^ 2 + (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
        by_cases hω : ω ∈ E
        · simp only [Set.indicator_of_mem hω]
          have hsq : 0 ≤ (|f ω| - t) ^ 2 := sq_nonneg _
          have h2 : 2 * t * |f ω| ≤ f ω ^ 2 + t ^ 2 := by
            have := sq_abs (f ω); nlinarith
          have hdiv : |f ω| ≤ (f ω ^ 2 + t ^ 2) / (2 * t) := (le_div_iff₀ (by positivity)).mpr
            (by linarith)
          have heq : (f ω ^ 2 + t ^ 2) / (2 * t) = (1 / (2 * t)) * f ω ^ 2 + (t / 2) * 1 := by
            field_simp [ht_pos.ne']
          linarith
        · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
          positivity
      have hrhs_int : Integrable
          (fun ω ↦ (1 / (2 * t)) * f ω ^ 2 + (t / 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
        (hf.integrable_sq.const_mul _).add (((integrable_const (1 : ℝ)).indicator hE).const_mul _)
      have hint_mono := integral_mono hind_int hrhs_int hpt
      rw [integral_add (hf.integrable_sq.const_mul _)
          (((integrable_const (1 : ℝ)).indicator hE).const_mul _),
        integral_const_mul, integral_const_mul,
        show (fun _ : Ω ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hE] at hint_mono
      have hbound : (1 / (2 * t)) * ∫ ω, f ω ^ 2 ∂P + (t / 2) * P.real E ≤
          (1 / (2 * t)) * M₂ + (t / 2) * P.real E := by
        gcongr
      have halg : (1 / (2 * t)) * M₂ + (t / 2) * P.real E =
          Real.sqrt M₂ * Real.sqrt (P.real E) := by
        have ht_eq : t = Real.sqrt M₂ / Real.sqrt (P.real E) :=
          Real.sqrt_div hM₂_nn (P.real E)
        have hsq_M : Real.sqrt M₂ ^ 2 = M₂ := Real.sq_sqrt hM₂_nn
        have hsq_p : Real.sqrt (P.real E) ^ 2 = P.real E := Real.sq_sqrt hp_pos.le
        have hsM : Real.sqrt M₂ ≠ 0 := (Real.sqrt_pos.mpr hM₂_pos).ne'
        have hsp : Real.sqrt (P.real E) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        rw [ht_eq]
        field_simp [hsM, hsp]
        nlinarith [hsq_M, hsq_p]
      exact hint_mono.trans (hbound.trans_eq halg)

private lemma block_k_ge_three {n : ℕ} {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ8 : τ < (n : ℝ) / 8) :
    let K : ℕ := Nat.ceil (2 * τ)
    let k : ℕ := n / K
    2 ≤ K ∧ (K : ℝ) < 3 * τ ∧ 3 ≤ k ∧ K * k ≤ n ∧ (n : ℝ) ≤ 4 * τ * (k : ℝ) := by
  intro K k
  have h2K : 2 ≤ K := by exact_mod_cast (by linarith [Nat.le_ceil (2 * τ)] : (2 : ℝ) ≤ K)
  have hK_lt_2p1 : (K : ℝ) < 2 * τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_lt_3 : (K : ℝ) < 3 * τ := by linarith
  have h3K_le_n : 3 * K ≤ n := by
    by_cases hτ32 : τ < 3 / 2
    · have hK3 : K ≤ 3 := Nat.ceil_le.mpr (by push_cast; linarith)
      have hn9 : 9 ≤ n := by
        have h8 : (8 : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 8 < 9) (by
          have : (8 : ℕ) < n := by exact_mod_cast h8
          exact this)
      omega
    · push Not at hτ32
      have hK_lt_n3 : (K : ℝ) < (n : ℝ) / 3 := by linarith
      have h3K_lt_n : (3 * K : ℝ) < (n : ℝ) := by linarith
      exact Nat.le_of_lt (by exact_mod_cast h3K_lt_n)
  have hk3 : 3 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [h3K_le_n])
  have hKk : K * k ≤ n := Nat.mul_div_le n K
  have hn_lt : n < K * (k + 1) := Nat.lt_mul_div_succ n (by omega)
  have hk1_le : 3 * (k + 1) ≤ 4 * k := by omega
  have hk1_real : (k : ℝ) + 1 ≤ (4 / 3 : ℝ) * (k : ℝ) := by
    have : ((3 * (k + 1) : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast hk1_le
    push_cast at this; linarith
  have hn_le_4 : (n : ℝ) ≤ 4 * τ * (k : ℝ) := by
    have hn_real : (n : ℝ) < (K : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hn_lt
    have hmul : (K : ℝ) * ((k : ℝ) + 1) ≤ (3 * τ) * ((4 / 3 : ℝ) * (k : ℝ)) :=
      mul_le_mul hK_lt_3.le hk1_real (by positivity) (by positivity)
    linarith
  exact ⟨h2K, hK_lt_3, hk3, hKk, hn_le_4⟩

/-- Upper tail and expectation bound for `M_n(τ)`, finite-quantile form: whenever `1 ≤ τ ≤ n`,
`t_n := minWeightUpperQuantile n τ F_low < ∞`, edge weights have second moment at most `M₂`, and
`HasWeightCdfBounds F_low F_up w P` holds, with `α₁ := max 4 (Real.sqrt M₂)` and
`α₂ := 31 / 1024`:
`1 - exp (-α₂ τ) ≤ P(M_n(τ) ≤ α₁ τ t_n.toReal)` and
`E[M_n(τ)] ≤ α₁ τ t_n.toReal + α₁ n^2 exp (-α₂ τ)`. -/
theorem minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) {F_low F_up : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hbounds : HasWeightCdfBounds F_low F_up w P)
    (ht_fin : minWeightUpperQuantile n τ F_low ≠ ∞) :
    let α₁ : ℝ := max 4 (Real.sqrt M₂)
    let α₂ : ℝ := 31 / 1024
    let t_real : ℝ := (minWeightUpperQuantile n τ F_low).toReal
    1 - Real.exp (-(α₂ * τ)) ≤
        P.real {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_real} ∧
      ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P ≤
        α₁ * τ * t_real + α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ)) := by
  intro α₁ α₂ t_real
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM₂_nn : 0 ≤ M₂ :=
    le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hM₂ (⟨0, hn1⟩, ⟨0, hn1⟩))
  have hτ8 : τ < (n : ℝ) / 8 := by
    by_contra hge
    push Not at hge
    exact ht_fin (minWeightUpperQuantile_eq_top_of_ge_div_eight hn1 hge
      fun x ↦ (hbounds.le_up x).trans (hbounds.up_le_one x))
  set K : ℕ := Nat.ceil (2 * τ)
  set k : ℕ := n / K
  obtain ⟨h2K, _, hk3, hKk, hn_le_4⟩ := block_k_ge_three hτ1 hτ8
  have hK_pos : 0 < K := lt_of_lt_of_le (by omega) h2K
  have hk_pos : 0 < k := lt_of_lt_of_le (by omega) hk3
  have hidx : ∀ (i : Fin K) (a : Fin k), i.1 * k + a.1 < n := fun i a ↦ by
    calc i.1 * k + a.1 < i.1 * k + k := Nat.add_lt_add_left a.isLt _
      _ = (i.1 + 1) * k := by rw [add_mul, one_mul]
      _ ≤ K * k := Nat.mul_le_mul_right k i.isLt
      _ ≤ n := hKk
  let blockEdge : Fin K → Fin k → Fin k → Fin n × Fin n := fun i a b ↦
    (⟨i.1 * k + a.1, hidx i a⟩, ⟨i.1 * k + b.1, hidx i b⟩)
  have hblock_inj : ∀ i₁ i₂ a₁ a₂ b₁ b₂,
      blockEdge i₁ a₁ b₁ = blockEdge i₂ a₂ b₂ → i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
    intro i₁ i₂ a₁ a₂ b₁ b₂ heq
    have h1 : i₁.1 * k + a₁.1 = i₂.1 * k + a₂.1 := congrArg Fin.val (Prod.ext_iff.mp heq).1
    have h2 : i₁.1 * k + b₁.1 = i₂.1 * k + b₂.1 := congrArg Fin.val (Prod.ext_iff.mp heq).2
    have hi : i₁ = i₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : i₁.1 * k + a₁.1 < (i₁.1 + 1) * k :=
          (Nat.add_lt_add_left a₁.isLt _).trans_eq (by rw [add_mul, one_mul])
        have : (i₁.1 + 1) * k ≤ i₂.1 * k := Nat.mul_le_mul_right k hlt
        omega
      · have : i₂.1 * k + a₂.1 < (i₂.1 + 1) * k :=
          (Nat.add_lt_add_left a₂.isLt _).trans_eq (by rw [add_mul, one_mul])
        have : (i₂.1 + 1) * k ≤ i₁.1 * k := Nat.mul_le_mul_right k hlt
        omega
    subst hi
    exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega)⟩
  let blockPairs : Fin K → Finset (Fin n × Fin n) := fun i ↦
    Finset.univ.image (fun p : Fin k × Fin k ↦ blockEdge i p.1 p.2)
  have hblockPairs_card : ∀ i : Fin K, (blockPairs i).card = k ^ 2 := fun i ↦ by
    rw [Finset.card_image_of_injective _ fun p q hpq ↦ by
      have h := hblock_inj i i p.1 q.1 p.2 q.2 hpq
      exact Prod.ext h.2.1 h.2.2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hblockPairs_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin K)) blockPairs := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨p₂, _, hp⟩
    exact hne (hblock_inj i₂ i₁ p₂.1 p₁.1 p₂.2 p₁.2 hp).1.symm
  let badBlock : Fin K → Set Ω := fun i ↦ ⋂ e ∈ blockPairs i, {ω | 2 * t_real < w e ω}
  let goodBlock : Fin K → Set Ω := fun i ↦ (badBlock i)ᶜ
  have hbad_meas : ∀ i : Fin K, MeasurableSet (badBlock i) := fun i ↦
    Finset.measurableSet_biInter _ fun e _ ↦ (hw_meas e) measurableSet_Ioi
  have hgood_meas : ∀ i : Fin K, MeasurableSet (goodBlock i) := fun i ↦ (hbad_meas i).compl
  have hbad_prod : ∀ s : Finset (Fin K),
      P (⋂ i ∈ s, badBlock i) = ∏ i ∈ s, P (badBlock i) := by
    intro s
    have hset_eq :
        (⋂ i ∈ s, badBlock i) = ⋂ e ∈ s.biUnion blockPairs, {ω | 2 * t_real < w e ω} := by
      ext ω; simp [badBlock]
    have hmeas_sets : ∀ e ∈ s.biUnion blockPairs,
        MeasurableSet[MeasurableSpace.comap (w e) Real.measurableSpace]
          {ω | 2 * t_real < w e ω} :=
      fun e _ ↦ ⟨Set.Ioi (2 * t_real), measurableSet_Ioi, rfl⟩
    rw [hset_eq, hw_indep.meas_biInter hmeas_sets]
    rw [Finset.prod_biUnion fun i₁ _ i₂ _ hne ↦
      hblockPairs_disj (Set.mem_univ i₁) (Set.mem_univ i₂) hne]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 := hw_indep.meas_biInter (S := blockPairs i)
      (s := fun e ↦ {ω | 2 * t_real < w e ω})
      fun e _ ↦ ⟨Set.Ioi (2 * t_real), measurableSet_Ioi, rfl⟩
    exact h1.symm
  have hbad_indepSet : iIndepSet badBlock P :=
    (iIndepSet_iff_meas_biInter hbad_meas).mpr hbad_prod
  let X : Fin K → Ω → ℝ := fun i ω ↦ (goodBlock i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hX_meas : ∀ i : Fin K, Measurable (X i) := fun i ↦
    measurable_const.indicator (hgood_meas i)
  have hX_eq_sub : ∀ i : Fin K,
      X i = (fun x ↦ 1 - x) ∘ (badBlock i).indicator (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    ext ω
    by_cases hω : ω ∈ badBlock i <;> simp [X, goodBlock, hω]
  have hX_indep : iIndepFun X P := by
    have hX_fun : X = fun i ↦ (fun x ↦ 1 - x) ∘ (badBlock i).indicator (fun _ ↦ (1 : ℝ)) :=
      funext hX_eq_sub
    rw [hX_fun]
    exact (hbad_indepSet.iIndepFun_indicator).comp (fun _ x ↦ 1 - x)
      fun _ ↦ measurable_const.sub measurable_id
  have hX01 : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ .of_forall fun ω ↦ by
      dsimp only [X]
      by_cases hω : ω ∈ goodBlock i <;> simp [hω]
  have hbad_le_32 : ∀ i : Fin K, P.real (badBlock i) ≤ 1 / 32 := fun i ↦ by
    have hpi : P (badBlock i) = ∏ e ∈ blockPairs i, P {ω | 2 * t_real < w e ω} :=
      hw_indep.meas_biInter fun e _ ↦ ⟨Set.Ioi (2 * t_real), measurableSet_Ioi, rfl⟩
    have hpi_real : P.real (badBlock i) = ∏ e ∈ blockPairs i, P.real {ω | 2 * t_real < w e ω} := by
      rw [measureReal_def, hpi, ENNReal.toReal_prod]
      rfl
    have hfactor : ∀ e : Fin n × Fin n,
        P.real {ω | 2 * t_real < w e ω} ≤ 1 - (8 * τ / (n : ℝ)) ^ 2 := fun e ↦ by
      have hm_le : MeasurableSet {ω | w e ω ≤ 2 * t_real} := (hw_meas e) measurableSet_Iic
      have hcomp : P.real {ω | 2 * t_real < w e ω} = 1 - P.real {ω | w e ω ≤ 2 * t_real} := by
        have hs : {ω | 2 * t_real < w e ω} = {ω | w e ω ≤ 2 * t_real}ᶜ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        rw [hs, measureReal_compl hm_le]
        simp
      rw [hcomp]
      linarith [sq_eight_mul_div_le_measureReal_two_mul_upperQuantile hw_meas hbounds.cdf_low_le
        ht_fin e]
    have h1_sub_nn : 0 ≤ 1 - (8 * τ / (n : ℝ)) ^ 2 := by
      have h1 : 8 * τ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
      have h0 : 0 ≤ 8 * τ / (n : ℝ) := by positivity
      nlinarith
    have hprod_le : P.real (badBlock i) ≤ (1 - (8 * τ / (n : ℝ)) ^ 2) ^ (k ^ 2) := by
      rw [hpi_real]
      calc ∏ e ∈ blockPairs i, P.real {ω | 2 * t_real < w e ω}
          ≤ ∏ _e ∈ blockPairs i, (1 - (8 * τ / (n : ℝ)) ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun e _ ↦ hfactor e
        _ = (1 - (8 * τ / (n : ℝ)) ^ 2) ^ (k ^ 2) := by
            rw [Finset.prod_const, hblockPairs_card]
    have hexp_bound : (1 - (8 * τ / (n : ℝ)) ^ 2) ^ (k ^ 2) ≤
        Real.exp (-((k : ℝ) * (8 * τ / (n : ℝ))) ^ 2) := by
      have h1 : 1 - (8 * τ / (n : ℝ)) ^ 2 ≤ Real.exp (-((8 * τ / (n : ℝ)) ^ 2)) := by
        linarith [Real.add_one_le_exp (-((8 * τ / (n : ℝ)) ^ 2))]
      calc (1 - (8 * τ / (n : ℝ)) ^ 2) ^ (k ^ 2)
          ≤ (Real.exp (-((8 * τ / (n : ℝ)) ^ 2))) ^ (k ^ 2) :=
            pow_le_pow_left₀ h1_sub_nn h1 (k ^ 2)
        _ = Real.exp (-((k : ℝ) * (8 * τ / (n : ℝ))) ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 1; push_cast; ring
    have harg_ge : 4 ≤ ((k : ℝ) * (8 * τ / (n : ℝ))) ^ 2 := by
      have h2 : 2 ≤ (k : ℝ) * (8 * τ / (n : ℝ)) := by
        have hdiv : (k : ℝ) * (8 * τ / (n : ℝ)) = 8 * τ * (k : ℝ) / (n : ℝ) := by ring
        rw [hdiv, le_div_iff₀ hn_pos]
        linarith
      nlinarith
    exact hprod_le.trans (hexp_bound.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      exp_neg_four_le_one_div_32))
  have hEX_ge : (31 / 16 : ℝ) * τ ≤ ∑ i : Fin K, ∫ ω, X i ω ∂P := by
    have hterm : ∀ i : Fin K, (31 / 32 : ℝ) ≤ ∫ ω, X i ω ∂P := fun i ↦ by
      have hint : ∫ ω, X i ω ∂P = P.real (goodBlock i) := integral_indicator_one (hgood_meas i)
      have hcomp : P.real (goodBlock i) = 1 - P.real (badBlock i) := by
        rw [show goodBlock i = (badBlock i)ᶜ from rfl, measureReal_compl (hbad_meas i)]
        simp
      rw [hint, hcomp]
      linarith [hbad_le_32 i]
    calc (31 / 16 : ℝ) * τ = (31 / 32 : ℝ) * (2 * τ) := by ring
      _ ≤ (31 / 32 : ℝ) * (K : ℝ) := by gcongr; exact Nat.le_ceil _
      _ = ∑ _i : Fin K, (31 / 32 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i : Fin K, ∫ ω, X i ω ∂P := Finset.sum_le_sum fun i _ ↦ hterm i
  let m_sum : ℝ := ∑ i : Fin K, ∫ ω, X i ω ∂P
  let E_bad : Set Ω := {ω | ∑ i : Fin K, X i ω ≤ (3 / 4 : ℝ) * m_sum}
  have hE_bad_meas : MeasurableSet E_bad :=
    (Finset.measurable_sum _ fun i _ ↦ hX_meas i) measurableSet_Iic
  have hch : P.real E_bad ≤ Real.exp (-(m_sum * (1 / 4 : ℝ) ^ 2 / 2)) := by
    have hch0 := hX_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
      (fun i _ ↦ (hX_meas i).aemeasurable) hX01 (δ := 1 / 4) (by norm_num)
    rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] at hch0
    exact hch0.trans_eq (congrArg Real.exp (by ring))
  have hE_bad_exp : P.real E_bad ≤ Real.exp (-((31 / 512 : ℝ) * τ)) := by
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hgood_impl : ∀ ω, ω ∉ E_bad →
      minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_real := by
    intro ω hω
    simp only [E_bad, Set.mem_ofPred_eq, not_le] at hω
    classical
    let goodSet : Finset (Fin K) := Finset.univ.filter (fun i ↦ ω ∈ goodBlock i)
    have hcard_eq : (goodSet.card : ℝ) = ∑ i : Fin K, X i ω := by
      simp [goodSet, X, Set.indicator_apply]
    have hcard_gt : τ < (goodSet.card : ℝ) := by
      rw [hcard_eq]
      have h93 : τ < (3 / 4 : ℝ) * ((31 / 16 : ℝ) * τ) := by linarith
      exact h93.trans (lt_of_le_of_lt (by gcongr) hω)
    let m : ℕ := Nat.ceil τ
    have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
    have hm_le_card : m ≤ goodSet.card := Nat.ceil_le.mpr hcard_gt.le
    have hm_le_2τ : (m : ℝ) ≤ 2 * τ := by
      have hm_lt : (m : ℝ) < τ + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le_card
    let edgeOf : Fin K → Fin n × Fin n := fun i ↦
      if h : ∃ p : Fin k × Fin k, w (blockEdge i p.1 p.2) ω ≤ 2 * t_real then
        blockEdge i (Classical.choose h).1 (Classical.choose h).2
      else blockEdge i ⟨0, hk_pos⟩ ⟨0, hk_pos⟩
    have hedge_inj : Function.Injective edgeOf := fun i₁ i₂ heq ↦ by
      dsimp only [edgeOf] at heq
      split_ifs at heq with h1 h2 h2 <;>
        exact (hblock_inj i₁ i₂ _ _ _ _ heq).1
    have hedge_bounds : ∀ i : Fin K,
        i.1 * k ≤ (edgeOf i).1.1 ∧ (edgeOf i).1.1 < (i.1 + 1) * k ∧
        i.1 * k ≤ (edgeOf i).2.1 ∧ (edgeOf i).2.1 < (i.1 + 1) * k := fun i ↦ by
      dsimp only [edgeOf]
      split_ifs with h
      · refine ⟨Nat.le_add_right _ _, ?_, Nat.le_add_right _ _, ?_⟩ <;>
          exact (Nat.add_lt_add_left (Fin.isLt _) (i.1 * k)).trans_eq (by rw [add_mul, one_mul])
      · refine ⟨Nat.le_add_right _ _, ?_, Nat.le_add_right _ _, ?_⟩ <;>
          exact (Nat.add_lt_add_left hk_pos (i.1 * k)).trans_eq (by rw [add_mul, one_mul])
    let M : Finset (Fin n × Fin n) := S.image edgeOf
    have hM_pm : IsPlanarMatching M := by
      rw [isPlanarMatching_iff]
      intro e₁ he₁ e₂ he₂ hne
      rw [planarCompatible_iff]
      rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
      have hine : i₁ ≠ i₂ := fun h ↦ hne (congrArg edgeOf h)
      have hb1 := hedge_bounds i₁
      have hb2 := hedge_bounds i₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hlt | hlt
      · have hmul : (i₁.1 + 1) * k ≤ i₂.1 * k := Nat.mul_le_mul_right k hlt
        exact Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
      · have hmul : (i₂.1 + 1) * k ≤ i₁.1 * k := Nat.mul_le_mul_right k hlt
        exact Or.inr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    have hM_card : τ ≤ (M.card : ℝ) := by
      rw [Finset.card_image_of_injective _ hedge_inj, hS_card]
      exact Nat.le_ceil τ
    have hedge_wt : ∀ i ∈ S, w (edgeOf i) ω ≤ 2 * t_real := fun i hi ↦ by
      have hig : i ∈ goodSet := hS_sub hi
      have hmem_good : ω ∈ goodBlock i := (Finset.mem_filter.mp hig).2
      have hex : ∃ p : Fin k × Fin k, w (blockEdge i p.1 p.2) ω ≤ 2 * t_real := by
        by_contra hno
        apply hmem_good
        simp only [badBlock, Set.mem_iInter, Set.mem_ofPred_eq]
        intro e he
        rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
        exact lt_of_not_ge fun hle ↦ hno ⟨p, hle⟩
      simp only [edgeOf, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hM_wt : matchingWeight (fun e ↦ w e ω) M ≤ α₁ * τ * t_real := by
      rw [matchingWeight_def, Finset.sum_image fun a _ b _ hab ↦ hedge_inj hab]
      calc ∑ i ∈ S, w (edgeOf i) ω
          ≤ ∑ _i ∈ S, (2 * t_real) := Finset.sum_le_sum hedge_wt
        _ = (m : ℝ) * (2 * t_real) := by rw [Finset.sum_const, hS_card, nsmul_eq_mul]
        _ ≤ (2 * τ) * (2 * t_real) :=
            mul_le_mul_of_nonneg_right hm_le_2τ (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
        _ = 4 * τ * t_real := by ring
        _ ≤ α₁ * τ * t_real := by
            have h4 : (4 : ℝ) ≤ α₁ := le_max_left _ _
            have hnn : 0 ≤ τ * t_real := mul_nonneg (by linarith) ENNReal.toReal_nonneg
            nlinarith
    exact (minWeightPlanarMatching_le _ hM_pm hM_card).trans hM_wt
  have htail : 1 - Real.exp (-(α₂ * τ)) ≤
      P.real {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_real} := by
    have hsub : E_badᶜ ⊆
        {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_real} :=
      fun ω hω ↦ hgood_impl ω hω
    have hcomp : P.real E_badᶜ = 1 - P.real E_bad := by
      rw [measureReal_compl hE_bad_meas]; simp
    have hrate : Real.exp (-((31 / 512 : ℝ) * τ)) ≤ Real.exp (-(α₂ * τ)) :=
      Real.exp_le_exp.mpr (by dsimp only [α₂]; linarith)
    calc 1 - Real.exp (-(α₂ * τ)) ≤ 1 - Real.exp (-((31 / 512 : ℝ) * τ)) := by linarith
      _ ≤ 1 - P.real E_bad := by linarith
      _ = P.real E_badᶜ := hcomp.symm
      _ ≤ P.real {ω | minWeightPlanarMatching n τ (fun e ↦ w e ω) ≤ α₁ * τ * t_real} :=
          measureReal_mono hsub
  refine ⟨htail, ?_⟩
  let M_n : Ω → ℝ := fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)
  have hM_int : Integrable M_n P :=
    (memLp_minWeightPlanarMatching τ hw_meas hw_mem2).integrable one_le_two
  have hdiag := diagPlanarMatching_spec n
  have hpt_bd : ∀ ω, M_n ω ≤ α₁ * τ * t_real +
      ∑ e ∈ diagPlanarMatching n, E_bad.indicator (fun ω' ↦ |w e ω'|) ω := fun ω ↦ by
    by_cases hω : ω ∈ E_bad
    · have hM_diag : M_n ω ≤ ∑ e ∈ diagPlanarMatching n, |w e ω| := by
        have hle := minWeightPlanarMatching_le (n := n) (τ := τ) (fun e ↦ w e ω)
          hdiag.1 (hdiag.2.symm ▸ hτn)
        rw [matchingWeight_def] at hle
        exact hle.trans (Finset.sum_le_sum fun e _ ↦ le_abs_self _)
      have hsum_eq : ∑ e ∈ diagPlanarMatching n, E_bad.indicator (fun ω' ↦ |w e ω'|) ω =
          ∑ e ∈ diagPlanarMatching n, |w e ω| :=
        Finset.sum_congr rfl fun e _ ↦ Set.indicator_of_mem hω _
      have hnn : 0 ≤ α₁ * τ * t_real :=
        mul_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_left 4 _)) (by linarith))
          ENNReal.toReal_nonneg
      linarith
    · have hle := hgood_impl ω hω
      have hsum_nn : 0 ≤ ∑ e ∈ diagPlanarMatching n, E_bad.indicator (fun ω' ↦ |w e ω'|) ω :=
        Finset.sum_nonneg fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
      linarith
  have hrhs_int : Integrable (fun ω ↦ α₁ * τ * t_real +
      ∑ e ∈ diagPlanarMatching n, E_bad.indicator (fun ω' ↦ |w e ω'|) ω) P :=
    (integrable_const _).add (integrable_finsetSum _ fun e _ ↦
      ((hw_mem2 e).integrable one_le_two).abs.indicator hE_bad_meas)
  have hint_mono := integral_mono hM_int hrhs_int hpt_bd
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun e _ ↦
      ((hw_mem2 e).integrable one_le_two).abs.indicator hE_bad_meas),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    integral_finsetSum _ fun e _ ↦
      ((hw_mem2 e).integrable one_le_two).abs.indicator hE_bad_meas] at hint_mono
  have hsqrt_p : Real.sqrt (P.real E_bad) ≤ Real.exp (-(α₂ * τ)) := by
    have h1 : Real.sqrt (P.real E_bad) ≤ Real.sqrt (Real.exp (-((31 / 512 : ℝ) * τ))) :=
      Real.sqrt_le_sqrt hE_bad_exp
    have h2 : Real.sqrt (Real.exp (-((31 / 512 : ℝ) * τ))) = Real.exp (-(α₂ * τ)) := by
      rw [← Real.exp_half]
      congr 1; dsimp only [α₂]; ring
    exact h1.trans_eq h2
  have hsum_le : ∑ e ∈ diagPlanarMatching n, ∫ ω, E_bad.indicator (fun ω' ↦ |w e ω'|) ω ∂P ≤
      α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ)) := by
    have hterm : ∀ e ∈ diagPlanarMatching n,
        ∫ ω, E_bad.indicator (fun ω' ↦ |w e ω'|) ω ∂P ≤ α₁ * Real.exp (-(α₂ * τ)) := fun e _ ↦
      (integral_indicator_abs_le_sqrt (hw_mem2 e) hM₂_nn (hM₂ e) hE_bad_meas).trans
        (mul_le_mul (le_max_right 4 _) hsqrt_p (Real.sqrt_nonneg _)
          (le_trans (by norm_num) (le_max_left 4 _)))
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    calc ∑ e ∈ diagPlanarMatching n, ∫ ω, E_bad.indicator (fun ω' ↦ |w e ω'|) ω ∂P
        ≤ ∑ _e ∈ diagPlanarMatching n, (α₁ * Real.exp (-(α₂ * τ))) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * (α₁ * Real.exp (-(α₂ * τ))) := by
          rw [Finset.sum_const, hdiag.2, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (α₁ * Real.exp (-(α₂ * τ))) :=
          mul_le_mul_of_nonneg_right hn_le_sq
            (mul_nonneg (le_trans (by norm_num) (le_max_left 4 _)) (Real.exp_pos _).le)
      _ = α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ)) := by ring
  linarith

/-- Upper tail and expectation bound for `M_n(τ)` in `ℝ≥0∞`-safe form valid for all `1 ≤ τ ≤ n`
(including `τ ≥ n / 8` where `t_n = ∞`). -/
theorem minWeightPlanarMatching_upper_tail_and_expectation_ennreal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) {F_low F_up : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_mem2 : ∀ e, MemLp (w e) 2 P) {M₂ : ℝ} (hM₂ : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ M₂)
    (hbounds : HasWeightCdfBounds F_low F_up w P) :
    let α₁ : ℝ := max 4 (Real.sqrt M₂)
    let α₂ : ℝ := 31 / 1024
    let t_n : ℝ≥0∞ := minWeightUpperQuantile n τ F_low
    1 - Real.exp (-(α₂ * τ)) ≤
        P.real {ω | ENNReal.ofReal (minWeightPlanarMatching n τ (fun e ↦ w e ω)) ≤
          ENNReal.ofReal (α₁ * τ) * t_n} ∧
      ENNReal.ofReal (∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P) ≤
        ENNReal.ofReal (α₁ * τ) * t_n +
          ENNReal.ofReal (α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ))) := by
  intro α₁ α₂ t_n
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by norm_num) (le_max_left 4 _)
  by_cases htop : t_n = ∞
  · have hmul_top : ENNReal.ofReal (α₁ * τ) * t_n = ∞ := by
      rw [htop]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hα₁_pos (by linarith))).ne'
    have huniv : {ω | ENNReal.ofReal (minWeightPlanarMatching n τ (fun e ↦ w e ω)) ≤
        ENNReal.ofReal (α₁ * τ) * t_n} = Set.univ := by
      ext ω; simp [hmul_top]
    refine ⟨?_, ?_⟩
    · rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith [Real.exp_pos (-(α₂ * τ))]
    · rw [hmul_top, top_add]
      exact le_top
  · obtain ⟨htail, hexp⟩ := minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top
      hτ1 hτn hw_meas hw_indep hw_mem2 hM₂ hbounds htop
    have hmul_eq : ENNReal.ofReal (α₁ * τ * t_n.toReal) = ENNReal.ofReal (α₁ * τ) * t_n := by
      rw [ENNReal.ofReal_mul (mul_nonneg hα₁_pos.le (by linarith)), ENNReal.ofReal_toReal htop]
    refine ⟨htail.trans (measureReal_mono fun ω hω ↦ ?_), ?_⟩
    · rw [← hmul_eq]
      exact ENNReal.ofReal_le_ofReal hω
    · calc ENNReal.ofReal (∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P)
          ≤ ENNReal.ofReal (α₁ * τ * t_n.toReal +
              α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ))) := ENNReal.ofReal_le_ofReal hexp
        _ = ENNReal.ofReal (α₁ * τ) * t_n +
              ENNReal.ofReal (α₁ * (n : ℝ) ^ 2 * Real.exp (-(α₂ * τ))) := by
            rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg hα₁_pos.le (by linarith))
              ENNReal.toReal_nonneg) (by positivity), hmul_eq]

end Theorem2a

/-! ### 4. Theorem 2(b): Lower Tail and Lower Expectation Bound -/

section Theorem2b

private lemma redEdges_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {τ s_real : ℝ}
    {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hbounds : HasWeightCdfBounds F_low F_up w P)
    (hs_pos : 0 < minWeightLowerQuantile n τ F_up)
    (hs_fin : minWeightLowerQuantile n τ F_up ≠ ∞)
    (hs_eq : s_real = (minWeightLowerQuantile n τ F_up).toReal) :
    let Z : Fin n × Fin n → Ω → Bool := fun e ω ↦
      @ite Bool (w e ω ≤ s_real / 2) (Classical.propDecidable _) true false
    (∀ e, Measurable (Z e)) ∧ iIndepFun Z P ∧
      (∀ e, P.real {ω | Z e ω = true} ≤ (τ / (64 * (n : ℝ))) ^ 2) := by
  intro Z
  have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦
    Measurable.ite ((hw_meas e) measurableSet_Iic) measurable_const measurable_const
  have hZ_indep : iIndepFun Z P :=
    hw_indep.comp (fun _ x ↦ @ite Bool (x ≤ s_real / 2) (Classical.propDecidable _) true false)
      fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hZ_prob : ∀ e, P.real {ω | Z e ω = true} ≤ (τ / (64 * (n : ℝ))) ^ 2 := fun e ↦ by
    have hset : {ω | Z e ω = true} = {ω | w e ω ≤ s_real / 2} := by
      ext ω; simp [Z]
    rw [hset]
    have hcdf := minWeightLowerQuantile_cdf_lt hs_pos hs_fin
    rw [← hs_eq] at hcdf
    exact (hbounds.cdf_le_up e (s_real / 2)).trans hcdf.le
  exact ⟨hZ_meas, hZ_indep, hZ_prob⟩

private lemma minWeight_ge_of_redCard_lt {n : ℕ} {τ s_real : ℝ} (hs0 : 0 ≤ s_real)
    (hτn : τ ≤ (n : ℝ)) {w : Fin n × Fin n → ℝ} (hw_nn : ∀ e, 0 ≤ w e)
    (Z : Fin n × Fin n → Bool) (hZ_true : ∀ e, Z e = true ↔ w e ≤ s_real / 2) :
    let R := maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e = true))
    (τ - (R : ℝ)) * (s_real / 2) ≤ minWeightPlanarMatching n τ w := by
  intro R
  let M := optPlanarMatching n τ w
  have hspec := optPlanarMatching_spec hτn w
  let M_red := M.filter (fun e ↦ Z e = true)
  let M_blue := M.filter (fun e ↦ Z e ≠ true)
  have hpart : M_red.card + M_blue.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun e ↦ Z e = true)
  have hred_le : M_red.card ≤ R := card_le_maxPlanarMatchingSize
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    (hspec.1.subset (Finset.filter_subset _ _))
  have hblue_ge : τ - (R : ℝ) ≤ (M_blue.card : ℝ) := by
    have h1 : (M_red.card : ℝ) + (M_blue.card : ℝ) = (M.card : ℝ) := by exact_mod_cast hpart
    have h2 : (M_red.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hred_le
    linarith [hspec.2.1]
  have hsum_split : ∑ e ∈ M, w e = ∑ e ∈ M_red, w e + ∑ e ∈ M_blue, w e :=
    (Finset.sum_filter_add_sum_filter_not M (fun e ↦ Z e = true) w).symm
  have hred_nn : 0 ≤ ∑ e ∈ M_red, w e := Finset.sum_nonneg fun e _ ↦ hw_nn e
  have hblue_ge_sum : (M_blue.card : ℝ) * (s_real / 2) ≤ ∑ e ∈ M_blue, w e := by
    calc (M_blue.card : ℝ) * (s_real / 2)
        = ∑ _e ∈ M_blue, (s_real / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ M_blue, w e := Finset.sum_le_sum fun e he ↦ by
          have hnt : Z e ≠ true := (Finset.mem_filter.mp he).2
          exact (lt_of_not_ge (fun hle ↦ hnt ((hZ_true e).mpr hle))).le
  rw [← hspec.2.2.1, matchingWeight_def, hsum_split]
  have hmul : (τ - (R : ℝ)) * (s_real / 2) ≤ (M_blue.card : ℝ) * (s_real / 2) :=
    mul_le_mul_of_nonneg_right hblue_ge (by positivity)
  linarith

/-- Expectation lower bound for `M_n(τ)`: for all `1 ≤ τ ≤ n`,
`(1 / 32) * τ * s_n.toReal ≤ E[M_n(τ)]`. -/
theorem minWeightPlanarMatching_expectation_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) {F_low F_up : ℝ → ℝ}
    {w : Fin n × Fin n → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_int : ∀ e, Integrable (w e) P) (hbounds : HasWeightCdfBounds F_low F_up w P) :
    (1 / 32 : ℝ) * τ * (minWeightLowerQuantile n τ F_up).toReal ≤
      ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P := by
  have hae_nn : ∀ᵐ ω ∂P, ∀ e, 0 ≤ w e ω :=
    ae_all_iff.mpr fun e ↦ (hbounds.ae_pos e).mono fun _ h ↦ h.le
  let M_n : Ω → ℝ := fun ω ↦ minWeightPlanarMatching n τ (fun e ↦ w e ω)
  let s_n : ℝ≥0∞ := minWeightLowerQuantile n τ F_up
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s_n) with hs0 | hs_pos
  · rw [show (minWeightLowerQuantile n τ F_up).toReal = 0 by
      change s_n.toReal = 0; rw [← hs0, ENNReal.toReal_zero]]
    simp only [mul_zero]
    exact integral_nonneg_of_ae (hae_nn.mono fun ω hω ↦ minWeightPlanarMatching_nonneg _ hω)
  · by_cases htop : s_n = ∞
    · rw [show (minWeightLowerQuantile n τ F_up).toReal = 0 by
        change s_n.toReal = 0; rw [htop, ENNReal.toReal_top]]
      simp only [mul_zero]
      exact integral_nonneg_of_ae (hae_nn.mono fun ω hω ↦ minWeightPlanarMatching_nonneg _ hω)
    · let s_real : ℝ := s_n.toReal
      have hs_nn : 0 ≤ s_real := ENNReal.toReal_nonneg
      obtain ⟨hZ_meas, hZ_indep, hZ_prob⟩ :=
        redEdges_setup hw_meas hw_indep hbounds hs_pos htop rfl
      let Z : Fin n × Fin n → Ω → Bool := fun e ω ↦
        @ite Bool (w e ω ≤ s_real / 2) (Classical.propDecidable _) true false
      let R_n : Ω → ℝ := fun ω ↦
        (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ)
      have hp_up_nn : 0 ≤ (τ / (64 * (n : ℝ))) ^ 2 := by positivity
      have hER := integral_maxPlanarMatchingSize_le hZ_meas hZ_indep hp_up_nn hZ_prob
      have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_eq : Real.sqrt ((τ / (64 * (n : ℝ))) ^ 2) = τ / (64 * (n : ℝ)) :=
        Real.sqrt_sq (by positivity)
      have hER_le : ∫ ω, R_n ω ∂P ≤ (3 / 4 : ℝ) * τ := by
        rw [hsqrt_eq] at hER
        have heq : 16 * Real.exp 1 * (n : ℝ) * (τ / (64 * (n : ℝ))) = (Real.exp 1 / 4) * τ := by
          field_simp [hn_pos.ne']; ring
        rw [heq] at hER
        have hexp3 : Real.exp 1 / 4 ≤ 3 / 4 := by linarith [Real.exp_one_lt_three]
        exact hER.trans (mul_le_mul_of_nonneg_right hexp3 (by linarith))
      have hR_meas : Measurable R_n := measurable_maxPlanarMatchingSize_filter hZ_meas
      have hR_int : Integrable R_n P := by
        refine (integrable_const (n : ℝ)).mono' hR_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (maxPlanarMatchingSize_le _).2
      have hM_int : Integrable M_n P :=
        (memLp_minWeightPlanarMatching τ hw_meas
          (fun e ↦ memLp_one_iff_integrable.mpr (hw_int e))).integrable le_rfl
      have hpt_ae : (fun ω ↦ (τ - R_n ω) * (s_real / 2)) ≤ᵐ[P] M_n :=
        hae_nn.mono fun ω hω ↦ minWeight_ge_of_redCard_lt hs_nn hτn hω (fun e ↦ Z e ω)
          (fun e ↦ by simp [Z])
      have hpt_int : Integrable (fun ω ↦ (τ - R_n ω) * (s_real / 2)) P :=
        ((integrable_const τ).sub hR_int).mul_const _
      have hmono := integral_mono_ae hpt_int hM_int hpt_ae
      have hsub_int : ∫ ω, (τ - R_n ω) ∂P = τ - ∫ ω, R_n ω ∂P := by
        rw [integral_sub (integrable_const τ) hR_int, integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [integral_mul_const, hsub_int] at hmono
      have hlow : (1 / 32 : ℝ) * τ * s_real ≤ (τ - ∫ ω, R_n ω ∂P) * (s_real / 2) := by
        have h1 : (1 / 4 : ℝ) * τ ≤ τ - ∫ ω, R_n ω ∂P := by linarith
        nlinarith
      exact hlow.trans hmono

/-- Lower tail and expectation bound for `M_n(τ)`: with absolute constants `β₁ = 1 / 32` and
`β₂ = 1 / 4`, for all `n ≥ 1` and `(log n)^6 ≤ τ ≤ n` with `1 ≤ τ`,
`1 - exp (-β₂ (log n)^2) ≤ P(M_n(τ) ≥ β₁ τ s_n.toReal)` and `β₁ τ s_n.toReal ≤ E[M_n(τ)]`. -/
theorem minWeightPlanarMatching_lower_tail_and_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ (n : ℝ)) (hlog : (Real.log (n : ℝ)) ^ 6 ≤ τ)
    {F_low F_up : ℝ → ℝ} {w : Fin n × Fin n → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_int : ∀ e, Integrable (w e) P) (hbounds : HasWeightCdfBounds F_low F_up w P) :
    let β₁ : ℝ := 1 / 32
    let β₂ : ℝ := 1 / 4
    let s_real : ℝ := (minWeightLowerQuantile n τ F_up).toReal
    1 - Real.exp (-(β₂ * (Real.log (n : ℝ)) ^ 2)) ≤
        P.real {ω | β₁ * τ * s_real ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} ∧
      β₁ * τ * s_real ≤ ∫ ω, minWeightPlanarMatching n τ (fun e ↦ w e ω) ∂P := by
  intro β₁ β₂ s_real
  refine ⟨?_, minWeightPlanarMatching_expectation_ge hτ1 hτn hw_meas hw_indep hw_int hbounds⟩
  have hn1 : 1 ≤ n := by exact_mod_cast hτ1.trans hτn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hae_nn : ∀ᵐ ω ∂P, ∀ e, 0 ≤ w e ω :=
    ae_all_iff.mpr fun e ↦ (hbounds.ae_pos e).mono fun _ h ↦ h.le
  let s_n : ℝ≥0∞ := minWeightLowerQuantile n τ F_up
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s_n) with hs0 | hs_pos
  · have hs_r0 : s_real = 0 := by
      dsimp only [s_real]; change s_n.toReal = 0; rw [← hs0, ENNReal.toReal_zero]
    rw [hs_r0, mul_zero]
    have hprob1 : P.real {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} = 1 := by
      have hcomp0 : P {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)}ᶜ = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_nn)
        intro hnn
        exact hω (minWeightPlanarMatching_nonneg _ hnn)
      have hmeas_set : MeasurableSet {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} :=
        ((measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas))
          measurableSet_Ici
      have hp1 : P {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} = 1 := by
        rw [← compl_compl {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)},
          measure_compl hmeas_set.compl (measure_ne_top P _), hcomp0, measure_univ]
        simp
      rw [measureReal_def, hp1, ENNReal.toReal_one]
    rw [hprob1]
    linarith [Real.exp_pos (-(β₂ * (Real.log (n : ℝ)) ^ 2))]
  · by_cases htop : s_n = ∞
    · have hs_r0 : s_real = 0 := by
        dsimp only [s_real]; change s_n.toReal = 0; rw [htop, ENNReal.toReal_top]
      rw [hs_r0, mul_zero]
      have hprob1 : P.real {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} = 1 := by
        have hcomp0 : P {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)}ᶜ = 0 := by
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_nn)
          intro hnn
          exact hω (minWeightPlanarMatching_nonneg _ hnn)
        have hmeas_set : MeasurableSet {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} :=
          ((measurable_minWeightPlanarMatching n τ).comp (Measurable.of_eval hw_meas))
            measurableSet_Ici
        have hp1 : P {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} = 1 := by
          rw [← compl_compl {ω | 0 ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)},
            measure_compl hmeas_set.compl (measure_ne_top P _), hcomp0, measure_univ]
          simp
        rw [measureReal_def, hp1, ENNReal.toReal_one]
      rw [hprob1]
      linarith [Real.exp_pos (-(β₂ * (Real.log (n : ℝ)) ^ 2))]
    · obtain ⟨hZ_meas, hZ_indep, hZ_prob⟩ :=
        redEdges_setup hw_meas hw_indep hbounds hs_pos htop rfl
      let Z : Fin n × Fin n → Ω → Bool := fun e ω ↦
        @ite Bool (w e ω ≤ s_real / 2) (Classical.propDecidable _) true false
      let R_n : Ω → ℝ := fun ω ↦
        (maxPlanarMatchingSize (Finset.univ.filter (fun e ↦ Z e ω = true)) : ℝ)
      have hsqrt_eq : Real.sqrt ((τ / (64 * (n : ℝ))) ^ 2) = τ / (64 * (n : ℝ)) :=
        Real.sqrt_sq (by positivity)
      have ht_ge : 4 * Real.exp 1 * (n : ℝ) * Real.sqrt ((τ / (64 * (n : ℝ))) ^ 2) ≤ τ / 4 := by
        rw [hsqrt_eq]
        have heq : 4 * Real.exp 1 * (n : ℝ) * (τ / (64 * (n : ℝ))) = (Real.exp 1 / 16) * τ := by
          field_simp [hn_pos.ne']; ring
        rw [heq]
        have hexp4 : Real.exp 1 / 16 ≤ 1 / 4 := by linarith [Real.exp_one_lt_three]
        exact (mul_le_mul_of_nonneg_right hexp4 (zero_le_one.trans hτ1)).trans_eq (by ring)
      have htail :=
        (measureReal_maxPlanarMatchingSize_ge_le hZ_indep (by positivity) hZ_prob ht_ge).1
      have hlog_sq_le : (Real.log (n : ℝ)) ^ 2 ≤ τ := by
        rcases eq_or_lt_of_le hn1 with rfl | hn2
        · simp [Real.log_one]; linarith
        · by_cases hn2_eq : n = 2
          · subst hn2_eq
            have hlt1 : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
            have hnn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
            norm_num at hlt1 hnn ⊢
            nlinarith
          · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
            have hlog1 : 1 ≤ Real.log (n : ℝ) := by
              have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
              exact h3.trans (Real.log_le_log (by norm_num) hn3)
            have hpow : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 6 := by
              have h1 : 1 ≤ (Real.log (n : ℝ)) ^ 4 := one_le_pow₀ hlog1
              nlinarith [sq_nonneg (Real.log (n : ℝ))]
            exact hpow.trans hlog
      have hrate : (1 / 2 : ℝ) ^ (2 * (τ / 4)) ≤ Real.exp (-(β₂ * (Real.log (n : ℝ)) ^ 2)) := by
        rw [show (2 * (τ / 4)) = τ / 2 by ring,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h1 : (1 / 4 : ℝ) * τ ≤ (Real.log 2) * (τ / 2) := by nlinarith [hτ1, hlog2]
        have h2 : β₂ * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * τ := by
          dsimp only [β₂]; linarith
        linarith
      have hbad_le : P.real {ω | τ / 4 ≤ R_n ω} ≤ Real.exp (-(β₂ * (Real.log (n : ℝ)) ^ 2)) :=
        htail.trans hrate
      have hR_meas : MeasurableSet {ω | τ / 4 ≤ R_n ω} :=
        (measurable_maxPlanarMatchingSize_filter hZ_meas) measurableSet_Ici
      have hsub_good : {ω | τ / 4 ≤ R_n ω}ᶜ ∩ {ω | ∀ e, 0 ≤ w e ω} ⊆
          {ω | β₁ * τ * s_real ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} := by
        rintro ω ⟨hRlt, hnn⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hRlt
        have hge := minWeight_ge_of_redCard_lt (ENNReal.toReal_nonneg (a := s_n)) hτn hnn
          (fun e ↦ Z e ω) (fun e ↦ by simp [Z, s_real, s_n])
        change (τ - R_n ω) * (s_real / 2) ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω) at hge
        have h1 : β₁ * τ * s_real ≤ (τ - R_n ω) * (s_real / 2) := by
          have hs_nn : 0 ≤ s_real := ENNReal.toReal_nonneg
          have hcoef : (2 : ℝ) * β₁ * τ ≤ τ - R_n ω := by dsimp only [β₁]; linarith
          nlinarith
        exact h1.trans hge
      have hprob_inter : P.real ({ω | τ / 4 ≤ R_n ω}ᶜ ∩ {ω | ∀ e, 0 ≤ w e ω}) =
          1 - P.real {ω | τ / 4 ≤ R_n ω} := by
        have heq_p : P ({ω | τ / 4 ≤ R_n ω}ᶜ ∩ {ω | ∀ e, 0 ≤ w e ω}) = P {ω | τ / 4 ≤ R_n ω}ᶜ :=
          measure_congr (hae_nn.mono fun _ hω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩)
        rw [measureReal_def, heq_p, ← measureReal_def, measureReal_compl hR_meas]
        simp
      have hmono : P.real ({ω | τ / 4 ≤ R_n ω}ᶜ ∩ {ω | ∀ e, 0 ≤ w e ω}) ≤
          P.real {ω | β₁ * τ * s_real ≤ minWeightPlanarMatching n τ (fun e ↦ w e ω)} :=
        measureReal_mono hsub_good
      linarith

end Theorem2b

end Papers.arxiv_2504_06999
