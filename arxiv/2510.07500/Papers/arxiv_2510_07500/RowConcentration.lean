module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.StatisticalError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationary `L¹` State Estimation and Conditional Row Hoeffding Concentration

Shared finite-sample concentration infrastructure for `arXiv:2510.07500v1`, used across both
Theorem 3.2 (`TransitionError.lean`) and Theorem D.14 (`AsymptoticNormality.lean`):

## Main declarations

* `expected_l1_empStateFreq_sub_stationary_le` (Appendix D.2.3, `example_paper.tex:L1670–1683`):
  expected `L¹` estimation error `E[∑_s |π̂(s) - π(s)|] ≤ 144 * ‖φ‖_π * √(T * k / N)` proved by
  integrating the upper and lower Markov Chernoff tails (`markov_state_visit_chernoff_upper`,
  `markov_state_visit_chernoff_lower`) across shell levels and applying Cauchy–Schwarz.
* `prob_row_subset_dev_of_min_visit` and `prob_row_entry_dev_of_min_visit`
  (Appendix D.2.1 Lemma D.6 & Appendix D.3.3 `example_paper.tex:L1921–1923`):
  exponential supermartingale Hoeffding bound on empirical transition rows on minimum-visit events,
  `P(N(s) ≥ m₀ ∧ |M̂(B|s) - M(B|s)| ≥ ε) ≤ 2 * exp (-2 * m₀ * ε²)`.

## Source correspondence

* `example_paper.tex`:
  - Appendix D.2.3, `example_paper.tex:L1660–1684` (`\label{eq:exp-pi}`).
  - Appendix D.2.1, Lemma D.6 (`\label{conditional-row-tv-bound}`) and Appendix D.3.3,
    `example_paper.tex:L1921–1923` (`\label{hoeffding}`).

## Formalization notes

* None in these concentration bounds.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Expected `L¹` Error of Empirical State Frequencies (`example_paper.tex:L1670–1683`) -/

section StationaryL1Error

private theorem integral_finset_sum_real' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

private theorem sum_half_pow_succ_le_one (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
  have hident : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hident M]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]

/-- **Expected `L¹` error of empirical state frequencies** (Appendix D.2.3,
`example_paper.tex:L1670–1683`): integrating the upper and lower Markov Chernoff tails (Lemma D.8)
across shell levels and applying Cauchy–Schwarz over `s : Fin k` yields
`E[∑_s |π̂(s) - π(s)|] ≤ 144 * ‖φ‖_π * √(T * k / N)`. -/
theorem expected_l1_empStateFreq_sub_stationary_le {k N : ℕ} (hN : 0 < N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ)
    {ε : ℝ} (hε : ε ≤ 1 / 8) (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ ε)
    (hT_pos : 0 < M.mixingTime π ε) :
    let T := M.mixingTime π ε
    ∫ ω, (∑ s : Fin k, |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π s|)
        ∂(markovPathLaw hφ hM) ≤
      144 * piNorm π φ * Real.sqrt ((T : ℝ) * (k : ℝ) / (N : ℝ)) := by
  intro T
  let P := markovPathLaw hφ hM
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h0 := hπ.sum_eq_one
    simp at h0
  have h1_norm : 1 ≤ piNorm π φ := one_le_piNorm hπ hpos hφ
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let Z : Fin k → (ℕ → Fin k) → ℝ :=
    fun s ω ↦ |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π s|
  have hZ_meas (s : Fin k) : Measurable (Z s) := by
    have hm_cnt : Measurable fun ω : ℕ → Fin k ↦
        (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) := by
      simp only [transitionVisitCount_def, Nat.cast_sum]
      exact Finset.measurable_sum _ fun t _ ↦
        (Measurable.of_discrete (f := fun x : Fin k ↦ ((if x = s then 1 else 0 : ℕ) : ℝ))).comp
          (measurable_pi_apply t.1)
    dsimp only [Z]
    simp_rw [empStateFreq_apply]
    exact continuous_abs.measurable.comp ((hm_cnt.div_const (N : ℝ)).sub measurable_const)
  have hZ_bd (s : Fin k) (ω : ℕ → Fin k) : Z s ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
    have he0 : 0 ≤ empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s := by
      rw [empStateFreq_def]; positivity
    have he1 : empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s ≤ 1 := by
      have hsum : ∑ x : Fin k, empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) x = 1 := by
        simp_rw [empStateFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_transitionVisitCount_eq,
          div_self hN_real.ne']
      exact (Finset.single_le_sum (fun x _ ↦ by rw [empStateFreq_def]; positivity)
        (Finset.mem_univ s)).trans_eq hsum
    have hp1 : π s ≤ 1 :=
      (Finset.single_le_sum (fun x _ ↦ hπ.nonneg x) (Finset.mem_univ s)).trans_eq hπ.sum_eq_one
    exact ⟨by linarith [hπ.nonneg s], by linarith [hπ.nonneg s]⟩
  have hZ_int (s : Fin k) : Integrable (Z s) P :=
    Integrable.of_bound (hZ_meas s).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hZ_bd s ω).1]; exact (hZ_bd s ω).2)
  by_cases hregime : (N : ℝ) < 544 * (T : ℝ) * (k : ℝ)
  · have hsum_le2 (ω : ℕ → Fin k) : ∑ s : Fin k, Z s ω ≤ 2 := by
      have he_sum : ∑ s : Fin k, empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s = 1 := by
        simp_rw [empStateFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_transitionVisitCount_eq,
          div_self hN_real.ne']
      calc
        ∑ s : Fin k, Z s ω
            ≤ ∑ s : Fin k, (empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s + π s) :=
              Finset.sum_le_sum fun s _ ↦ (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (by rw [empStateFreq_def]; positivity),
                  abs_of_nonneg (hπ.nonneg s)])
        _ = 2 := by rw [Finset.sum_add_distrib, he_sum, hπ.sum_eq_one]; norm_num
    obtain ⟨hsum_int, _⟩ := integral_finset_sum_real' Finset.univ fun s _ ↦ hZ_int s
    have hint_le : ∫ ω, (∑ s : Fin k, Z s ω) ∂P ≤ 2 :=
      (integral_mono hsum_int (integrable_const 2) hsum_le2).trans_eq (by simp [P])
    have hsqrt_gt : (1 : ℝ) / 24 ≤ Real.sqrt ((T : ℝ) * (k : ℝ) / (N : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 24)]
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hN_real]
      nlinarith
    exact hint_le.trans (by nlinarith)
  · push Not at hregime
    have hper_state (s : Fin k) :
        ∫ ω, Z s ω ∂P ≤
          3 * piNorm π φ *
            (Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) + 544 * (T : ℝ) / (N : ℝ)) := by
      have hps : 0 < π s := hpos s
      set r₀ := Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) + 544 * (T : ℝ) / (N : ℝ)
      have hr0_pos : 0 < r₀ := by
        have : 0 < 544 * (T : ℝ) / (N : ℝ) := by positivity
        linarith [Real.sqrt_nonneg (544 * (T : ℝ) * π s / (N : ℝ))]
      let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
      have hfs_Icc (x : Fin k) : f_s x ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [f_s]; split_ifs <;> norm_num
      have hμ_eq : ∑ x : Fin k, π x * f_s x = π s := by simp [f_s]
      have hcnt_eq (ω : ℕ → Fin k) :
          (∑ i : Fin N, f_s (ω i.1)) =
            (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) := by
        simp [f_s, transitionVisitCount_def]
      have htail (m : ℕ) :
          P.real {ω | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω} ≤
            2 * piNorm π φ * (1 / 2 : ℝ) ^ (m + 1) := by
        set a := ((m + 1 : ℕ) : ℝ) * r₀
        have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hr0_pos
        set δ := a / π s
        have hδ_pos : 0 < δ := div_pos ha_pos hps
        have hunion : {ω | a ≤ Z s ω} ⊆
            {ω | (1 + δ) * π s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} ∪
              {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ)} := by
          intro ω hω
          change a ≤ |empStateFreq (fun i : Fin (N + 1) ↦ ω i.1) s - π s| at hω
          rw [empStateFreq_def, le_abs] at hω
          change ((1 + δ) * π s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)) ∨
            (∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ))
          rw [hcnt_eq]
          rcases hω with hhi | hlo
          · left
            have h1 : π s + a ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) /
                (N : ℝ) := by linarith
            have h2 := (le_div_iff₀ hN_real).mp h1
            have h3 : (π s + a) * (N : ℝ) = (1 + δ) * π s * (N : ℝ) := by
              dsimp only [δ]; field_simp [hps.ne']
            linarith
          · right
            have h1 : (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) / (N : ℝ) ≤
                π s - a := by linarith
            have h2 := (div_le_iff₀ hN_real).mp h1
            have h3 : (π s - a) * (N : ℝ) = (1 - δ) * π s * (N : ℝ) := by
              dsimp only [δ]; field_simp [hps.ne']
            linarith
        have hup : P.real {ω | (1 + δ) * π s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} ≤
            piNorm π φ * Real.exp (-min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ))) := by
          have hu0 := markov_state_visit_chernoff_upper (N := N) hM hπ hstat hpos hφ hε hmix_ex
            hT_pos hfs_Icc hδ_pos.le
          dsimp only at hu0
          rw [hμ_eq] at hu0
          refine hu0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (piNorm_nonneg π φ))
          have hnn : 0 ≤ min (δ ^ 2) δ * π s * (N : ℝ) :=
            mul_nonneg (mul_nonneg (le_min (sq_nonneg δ) hδ_pos.le) hps.le) hN_real.le
          rw [show -min (δ ^ 2) δ * π s * (N : ℝ) / (72 * (T : ℝ)) =
              -(min (δ ^ 2) δ * π s * (N : ℝ) / (72 * (T : ℝ))) by ring,
            show -min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ)) =
              -(min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ))) by ring, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
        have hlo : P.real {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ)} ≤
            piNorm π φ * Real.exp (-min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ))) := by
          by_cases hδ1 : δ ≤ 1
          · have hl := markov_state_visit_chernoff_lower (N := N) hM hπ hstat hpos hφ hε hmix_ex
              hT_pos hfs_Icc hδ_pos.le hδ1
            dsimp only at hl
            rw [hμ_eq] at hl
            rw [min_eq_left (show δ ^ 2 ≤ δ by nlinarith)]
            refine hl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (piNorm_nonneg π φ))
            have hnn : 0 ≤ δ ^ 2 * π s * (N : ℝ) := by positivity
            rw [show -δ ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ)) =
                -(δ ^ 2 * π s * (N : ℝ) / (72 * (T : ℝ))) by ring,
              show -δ ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
                -(δ ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ))) by ring, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
          · push Not at hδ1
            have hemp : {ω : ℕ → Fin k | ∑ i : Fin N, f_s (ω i.1) ≤
                (1 - δ) * π s * (N : ℝ)} = ∅ := by
              ext ω
              simp only [Set.mem_empty_iff_false, iff_false]
              change ¬(∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ))
              rw [not_le]
              have hneg : (1 - δ) * π s * (N : ℝ) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hps) hN_real
              exact hneg.trans_le (Finset.sum_nonneg fun i _ ↦ (hfs_Icc (ω i.1)).1)
            rw [hemp, measureReal_empty]
            exact mul_nonneg (piNorm_nonneg π φ) (Real.exp_pos _).le
        have hrate_ge : ((m + 1 : ℕ) : ℝ) ≤ min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ)) := by
          by_cases hδ1 : δ ≤ 1
          · rw [min_eq_left (show δ ^ 2 ≤ δ by nlinarith)]
            have hr_ge : Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) ≤ r₀ := by
              dsimp only [r₀]; linarith [show 0 ≤ 544 * (T : ℝ) / (N : ℝ) by positivity]
            have ha_ge : ((m + 1 : ℕ) : ℝ) * Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) ≤ a :=
              mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg _)
            have hsq := pow_le_pow_left₀ (by positivity) ha_ge 2
            rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
            have hm_sq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
              nlinarith
            have heq : δ ^ 2 * π s * (N : ℝ) / (544 * (T : ℝ)) =
                a ^ 2 / (544 * (T : ℝ) * π s / (N : ℝ)) := by
              dsimp only [δ]; field_simp [hps.ne', hT_real.ne', hN_real.ne']
            rw [heq, le_div_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right hm_sq (by positivity)).trans hsq
          · push Not at hδ1
            rw [min_eq_right (show δ ≤ δ ^ 2 by nlinarith)]
            have hr_ge : 544 * (T : ℝ) / (N : ℝ) ≤ r₀ := by
              dsimp only [r₀]; linarith [Real.sqrt_nonneg (544 * (T : ℝ) * π s / (N : ℝ))]
            have ha_ge : ((m + 1 : ℕ) : ℝ) * (544 * (T : ℝ) / (N : ℝ)) ≤ a :=
              mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg _)
            have heq : δ * π s * (N : ℝ) / (544 * (T : ℝ)) =
                a / (544 * (T : ℝ) / (N : ℝ)) := by
              dsimp only [δ]; field_simp [hps.ne', hT_real.ne', hN_real.ne']
            rwa [heq, le_div_iff₀ (by positivity)]
        have hexp_half : Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hinv : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he2
          calc
            Real.exp (-((m + 1 : ℕ) : ℝ))
                = (Real.exp (-1)) ^ (m + 1) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hinv (m + 1)
        calc
          P.real {ω | a ≤ Z s ω}
              ≤ P.real ({ω | (1 + δ) * π s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} ∪
                  {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ)}) :=
                measureReal_mono hunion
          _ ≤ P.real {ω | (1 + δ) * π s * (N : ℝ) ≤ ∑ i : Fin N, f_s (ω i.1)} +
              P.real {ω | ∑ i : Fin N, f_s (ω i.1) ≤ (1 - δ) * π s * (N : ℝ)} :=
                measureReal_union_le _ _
          _ ≤ 2 * piNorm π φ * Real.exp (-min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ))) := by
              linarith
          _ ≤ 2 * piNorm π φ * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                (mul_nonneg zero_le_two (piNorm_nonneg π φ))
              rw [show -min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ)) =
                -(min (δ ^ 2) δ * π s * (N : ℝ) / (544 * (T : ℝ))) by ring]
              exact neg_le_neg hrate_ge
          _ ≤ 2 * piNorm π φ * (1 / 2 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hexp_half (mul_nonneg zero_le_two (piNorm_nonneg π φ))
      let M_sh := Nat.floor (1 / r₀) + 1
      let ind_m (m : ℕ) : (ℕ → Fin k) → ℝ :=
        {ω | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω}.indicator (fun _ ↦ 1)
      have hind_int (m : ℕ) : Integrable (ind_m m) P ∧
          ∫ ω, ind_m m ω ∂P = P.real {ω | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω} := by
        have hms : MeasurableSet {ω : ℕ → Fin k | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω} :=
          measurableSet_le measurable_const (hZ_meas s)
        refine ⟨(integrable_const (1 : ℝ)).indicator hms, ?_⟩
        dsimp only [ind_m]
        rw [integral_indicator_const _ hms, smul_eq_mul, mul_one]
      obtain ⟨hsh_int, hsh_eq⟩ := integral_finset_sum_real' (Finset.range M_sh)
        fun m _ ↦ (hind_int m).1
      have hpt_sh (ω : ℕ → Fin k) :
          Z s ω ≤ r₀ + r₀ * ∑ m ∈ Finset.range M_sh, ind_m m ω := by
        set z := Z s ω
        rcases hZ_bd s ω with ⟨hz0, hz1⟩
        let j := Nat.floor (z / r₀)
        have hj_lt : j < M_sh :=
          Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hz1 hr0_pos.le))
        have hzr : z < ((j : ℝ) + 1) * r₀ :=
          (div_lt_iff₀ hr0_pos).mp (Nat.lt_floor_add_one (z / r₀))
        have hcard_le : (j : ℝ) ≤ ∑ m ∈ Finset.range M_sh, ind_m m ω := by
          have hsub_r : Finset.range j ⊆ Finset.range M_sh := Finset.range_mono hj_lt.le
          calc
            (j : ℝ) = ∑ m ∈ Finset.range j, (1 : ℝ) := by simp
            _ ≤ ∑ m ∈ Finset.range j, ind_m m ω := Finset.sum_le_sum fun m hm ↦ by
                have hm_lt := Finset.mem_range.mp hm
                have hm_le : ((m + 1 : ℕ) : ℝ) * r₀ ≤ z := by
                  have h1 : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm_lt
                  exact (mul_le_mul_of_nonneg_right h1 hr0_pos.le).trans
                    ((le_div_iff₀ hr0_pos).mp (Nat.floor_le (div_nonneg hz0 hr0_pos.le)))
                dsimp only [ind_m]
                rw [Set.indicator_of_mem hm_le]
            _ ≤ ∑ m ∈ Finset.range M_sh, ind_m m ω :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun m _ _ ↦
                  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
        have hmul := mul_le_mul_of_nonneg_left hcard_le hr0_pos.le
        linarith
      have hmaj_int : Integrable (fun ω ↦ r₀ + r₀ * ∑ m ∈ Finset.range M_sh, ind_m m ω) P :=
        (integrable_const r₀).add (hsh_int.const_mul r₀)
      calc
        ∫ ω, Z s ω ∂P
            ≤ ∫ ω, (r₀ + r₀ * ∑ m ∈ Finset.range M_sh, ind_m m ω) ∂P :=
              integral_mono (hZ_int s) hmaj_int hpt_sh
        _ = r₀ + r₀ * ∑ m ∈ Finset.range M_sh, P.real {ω | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω} := by
              rw [integral_add (integrable_const r₀) (hsh_int.const_mul r₀),
                integral_const_mul, hsh_eq]
              simp_rw [(hind_int _).2]
              simp [P]
        _ ≤ r₀ * piNorm π φ +
              r₀ * (2 * piNorm π φ * ∑ m ∈ Finset.range M_sh, (1 / 2 : ℝ) ^ (m + 1)) := by
              have h1 : r₀ ≤ r₀ * piNorm π φ := by nlinarith
              have h2 : ∑ m ∈ Finset.range M_sh, P.real {ω | ((m + 1 : ℕ) : ℝ) * r₀ ≤ Z s ω} ≤
                  2 * piNorm π φ * ∑ m ∈ Finset.range M_sh, (1 / 2 : ℝ) ^ (m + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun m _ ↦ htail m
              linarith [mul_le_mul_of_nonneg_left h2 hr0_pos.le]
        _ ≤ 3 * piNorm π φ * r₀ := by
              have hgeom := mul_le_mul_of_nonneg_left (sum_half_pow_succ_le_one M_sh)
                (mul_nonneg (mul_nonneg hr0_pos.le zero_le_two) (piNorm_nonneg π φ))
              linarith
    obtain ⟨_, hsum_eq⟩ := integral_finset_sum_real' Finset.univ fun s _ ↦ hZ_int s
    have hsum_sqrt : ∑ s : Fin k, Real.sqrt (π s) ≤ Real.sqrt (k : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ)) (fun s : Fin k ↦ Real.sqrt (π s))
      have hr : (∑ s : Fin k, (Real.sqrt (π s)) ^ 2) = 1 :=
        (Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (hπ.nonneg s)).trans hπ.sum_eq_one
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hr] at hcs
      have hs := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun s _ ↦ Real.sqrt_nonneg _)] at hs
    set u := 544 * (T : ℝ) * (k : ℝ) / (N : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hu_le1 : u ≤ 1 := by dsimp only [u]; rwa [div_le_one hN_real]
    have hu_le_sqrt : u ≤ Real.sqrt u := by
      have hsq : u ^ 2 ≤ u := by nlinarith
      simpa [Real.sqrt_sq hu_nn] using Real.sqrt_le_sqrt hsq
    have hsum_r0 : ∑ s : Fin k,
        (Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) + 544 * (T : ℝ) / (N : ℝ)) ≤
        2 * Real.sqrt u := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ s : Fin k, Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) ≤ Real.sqrt u := by
        have hrew (s : Fin k) : Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) =
            Real.sqrt (544 * (T : ℝ) / (N : ℝ)) * Real.sqrt (π s) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
        simp_rw [hrew, ← Finset.mul_sum]
        calc
          Real.sqrt (544 * (T : ℝ) / (N : ℝ)) * ∑ s : Fin k, Real.sqrt (π s)
              ≤ Real.sqrt (544 * (T : ℝ) / (N : ℝ)) * Real.sqrt (k : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg _)
          _ = Real.sqrt u := by
                rw [← Real.sqrt_mul (by positivity)]; dsimp only [u]; congr 1; ring
      have h2 : ∑ _s : Fin k, 544 * (T : ℝ) / (N : ℝ) = u := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, u]
        ring
      linarith
    have h544 : Real.sqrt u ≤ 24 * Real.sqrt ((T : ℝ) * (k : ℝ) / (N : ℝ)) := by
      rw [show (24 : ℝ) = Real.sqrt (24 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [u]
      rw [show 544 * (T : ℝ) * (k : ℝ) / (N : ℝ) = 544 * ((T : ℝ) * (k : ℝ) / (N : ℝ)) by ring]
      have htk_nn : 0 ≤ (T : ℝ) * (k : ℝ) / (N : ℝ) := by positivity
      nlinarith
    calc
      ∫ ω, (∑ s : Fin k, Z s ω) ∂P
          = ∑ s : Fin k, ∫ ω, Z s ω ∂P := hsum_eq
      _ ≤ 3 * piNorm π φ *
            ∑ s : Fin k,
              (Real.sqrt (544 * (T : ℝ) * π s / (N : ℝ)) + 544 * (T : ℝ) / (N : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun s _ ↦ hper_state s
      _ ≤ 3 * piNorm π φ * (2 * Real.sqrt u) :=
            mul_le_mul_of_nonneg_left hsum_r0 (mul_nonneg (by norm_num) (piNorm_nonneg π φ))
      _ ≤ 144 * piNorm π φ * Real.sqrt ((T : ℝ) * (k : ℝ) / (N : ℝ)) := by
            nlinarith [piNorm_nonneg π φ]

end StationaryL1Error

/-! ### 2. Conditional Row-Transition Hoeffding Concentration on Minimum-Visit Events -/

section RowHoeffding

private theorem hoeffding_bernoulli_mgf_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  rcases hp with ⟨hp0, hp1⟩
  have hden_pos (x : ℝ) : 0 < 1 - p + p * Real.exp x := by
    rcases eq_or_lt_of_le hp1 with rfl | hlt
    · simp [Real.exp_pos x]
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlt) (mul_nonneg hp0 (Real.exp_pos x).le)
  let h : ℝ → ℝ := fun x ↦ x ^ 2 / 8 + p * x - Real.log (1 - p + p * Real.exp x)
  let g : ℝ → ℝ := fun x ↦ x / 4 + p - p * Real.exp x / (1 - p + p * Real.exp x)
  have hderiv_h (x : ℝ) : HasDerivAt h (g x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 8) (x / 4) x :=
      ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun y : ℝ ↦ 1 - p + p * Real.exp y) (p * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    exact (h1.add h2).sub (h3.log (hden_pos x).ne')
  have hderiv_g_nn (x : ℝ) :
      ∃ d : ℝ, HasDerivAt g d x ∧ 0 ≤ d := by
    set D := 1 - p + p * Real.exp x
    have hD : D ≠ 0 := (hden_pos x).ne'
    have hnum : HasDerivAt (fun y : ℝ ↦ p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - p + p * Real.exp y) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden hD
    have hlin : HasDerivAt (fun y : ℝ ↦ y / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).add_const p
    refine ⟨1 / 4 - (p * Real.exp x * D - p * Real.exp x * (p * Real.exp x)) / D ^ 2,
      hlin.sub hq, ?_⟩
    set θ := p * Real.exp x / D
    have hident : 1 / 4 - (p * Real.exp x * D - p * Real.exp x * (p * Real.exp x)) / D ^ 2 =
        (θ - 1 / 2) ^ 2 := by
      dsimp only [θ]; field_simp [hD]; ring
    rw [hident]; exact sq_nonneg _
  have hg_diff : Differentiable ℝ g := fun x ↦ (hderiv_g_nn x).choose_spec.1.differentiableAt
  have hg_mono : Monotone g := monotone_of_deriv_nonneg hg_diff fun x ↦ by
    obtain ⟨d, hd, hd0⟩ := hderiv_g_nn x
    rwa [hd.deriv]
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hh_diff : Differentiable ℝ h := fun x ↦ (hderiv_h x).differentiableAt
  have hh0 : h 0 = 0 := by dsimp only [h]; simp
  have hh_nn : 0 ≤ h t := by
    rcases le_total 0 t with ht0 | ht0
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_diff.continuous.continuousOn
        hh_diff.differentiableOn fun x hx ↦ by
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [(hderiv_h x).deriv, ← hg0]
          exact hg_mono hx.le
      rw [← hh0]; exact hm (le_rfl : (0 : ℝ) ≤ 0) ht0 ht0
    · have ha := antitoneOn_of_deriv_nonpos (convex_Iic 0) hh_diff.continuous.continuousOn
        hh_diff.differentiableOn fun x hx ↦ by
          rw [interior_Iic, Set.mem_Iio] at hx
          rw [(hderiv_h x).deriv, ← hg0]
          exact hg_mono hx.le
      rw [← hh0]; exact ha ht0 (le_rfl : (0 : ℝ) ≤ 0) ht0
  have hlog_le : Real.log (1 - p + p * Real.exp t) ≤ t ^ 2 / 8 + p * t := by
    dsimp only [h] at hh_nn; linarith
  have hexp_le := (Real.log_le_iff_le_exp (hden_pos t)).mp hlog_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-t * p)).le
  calc
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)
        = (1 - p + p * Real.exp t) * Real.exp (-t * p) := by
          rw [add_mul, mul_assoc, ← Real.exp_add, show t + -t * p = t * (1 - p) by ring, add_comm]
    _ ≤ Real.exp (t ^ 2 / 8 + p * t) * Real.exp (-t * p) := hmul
    _ = Real.exp (t ^ 2 / 8) := by
          rw [← Real.exp_add, show t ^ 2 / 8 + p * t + -t * p = t ^ 2 / 8 by ring]

private theorem sum_finitePathWeight_row_supermartingale {k : ℕ} {φ : Fin k → ℝ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M)
    (s : Fin k) (B : Finset (Fin k)) (t : ℝ) :
    ∀ m : ℕ,
      (∑ q : Fin (m + 1) → Fin k,
          finitePathWeight φ M q *
            Real.exp
              (t * ((∑ b ∈ B, (transitionPairCount q s b : ℝ)) -
                  (transitionVisitCount q s : ℝ) * ∑ b ∈ B, M s b) -
                t ^ 2 / 8 * (transitionVisitCount q s : ℝ))) ≤ 1
  | 0 => by
    rw [← (Equiv.funUnique (Fin 1) (Fin k)).symm.sum_comp]
    have h1 (x : Fin k) :
        finitePathWeight φ M ((Equiv.funUnique (Fin 1) (Fin k)).symm x) *
          Real.exp
            (t * ((∑ b ∈ B, (transitionPairCount
                ((Equiv.funUnique (Fin 1) (Fin k)).symm x) s b : ℝ)) -
              (transitionVisitCount ((Equiv.funUnique (Fin 1) (Fin k)).symm x) s : ℝ) *
                ∑ b ∈ B, M s b) -
              t ^ 2 / 8 *
                (transitionVisitCount ((Equiv.funUnique (Fin 1) (Fin k)).symm x) s : ℝ)) =
          φ x := by
      simp [finitePathWeight_def, transitionPairCount_def, transitionVisitCount_def]
    simp_rw [h1]
    exact hφ.sum_eq_one.le
  | m + 1 => by
    set p_B := ∑ b ∈ B, M s b
    have hpB_Icc : p_B ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Finset.sum_nonneg fun b _ ↦ hM.nonneg s b,
        (Finset.sum_le_univ_sum_of_nonneg fun b ↦ hM.nonneg s b).trans_eq (hM.row_sum s)⟩
    let E : (Fin (m + 1) → Fin k) → ℝ := fun r ↦
      Real.exp (t * ((∑ b ∈ B, (transitionPairCount r s b : ℝ)) -
          (transitionVisitCount r s : ℝ) * p_B) -
        t ^ 2 / 8 * (transitionVisitCount r s : ℝ))
    let stepFactor : Fin k → Fin k → ℝ := fun u y ↦
      Real.exp ((if u = s then (1 : ℝ) else 0) *
        (t * ((if y ∈ B then (1 : ℝ) else 0) - p_B) - t ^ 2 / 8))
    have hsplit (q : Fin (m + 2) → Fin k) :
        Real.exp (t * ((∑ b ∈ B, (transitionPairCount q s b : ℝ)) -
            (transitionVisitCount q s : ℝ) * p_B) -
          t ^ 2 / 8 * (transitionVisitCount q s : ℝ)) =
          E (fun i : Fin (m + 1) ↦ q i.castSucc) *
            stepFactor (q (Fin.last m).castSucc) (q (Fin.last (m + 1))) := by
      let r : Fin (m + 1) → Fin k := fun i ↦ q i.castSucc
      have hvisit : (transitionVisitCount q s : ℝ) =
          (transitionVisitCount r s : ℝ) + if r (Fin.last m) = s then 1 else 0 := by
        simp only [transitionVisitCount_def, Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rfl
      have hpair : (∑ b ∈ B, (transitionPairCount q s b : ℝ)) =
          (∑ b ∈ B, (transitionPairCount r s b : ℝ)) +
            (if r (Fin.last m) = s then (1 : ℝ) else 0) *
              (if q (Fin.last (m + 1)) ∈ B then 1 else 0) := by
        have hp_b (b : Fin k) : (transitionPairCount q s b : ℝ) =
            (transitionPairCount r s b : ℝ) +
              if r (Fin.last m) = s ∧ q (Fin.last (m + 1)) = b then 1 else 0 := by
          simp only [transitionPairCount_def, Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum,
            Fin.succ_last, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
          have hsucc : i.castSucc.succ = i.succ.castSucc := by ext; rfl
          rw [hsucc]
        simp_rw [hp_b, Finset.sum_add_distrib]
        congr 1
        by_cases hs : r (Fin.last m) = s
        · simp [hs, Finset.sum_ite_eq]
        · simp [hs]
      have hcast_last : q (Fin.last m).castSucc = r (Fin.last m) := rfl
      rw [hcast_last, hvisit, hpair]
      dsimp only [E, stepFactor]
      rw [← Real.exp_add]
      congr 1; ring
    simp_rw [hsplit]
    have hpeel := sum_finitePathWeight_succ φ M m
      (fun r y ↦ E r * stepFactor (r (Fin.last m)) y)
    have hrew : (∑ q : Fin (m + 2) → Fin k,
        finitePathWeight φ M q *
          (E (fun i : Fin (m + 1) ↦ q i.castSucc) *
            stepFactor (q (Fin.last m).castSucc) (q (Fin.last (m + 1))))) =
        ∑ r : Fin (m + 1) → Fin k,
          finitePathWeight φ M r * (E r * ∑ y : Fin k, M (r (Fin.last m)) y *
            stepFactor (r (Fin.last m)) y) := by
      refine hpeel.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hrew]
    have hcond_le (u : Fin k) : ∑ y : Fin k, M u y * stepFactor u y ≤ 1 := by
      dsimp only [stepFactor]
      by_cases hu : u = s
      · subst hu
        simp only [↓reduceIte, one_mul]
        have hpart : (∑ y : Fin k, M u y *
            Real.exp (t * ((if y ∈ B then (1 : ℝ) else 0) - p_B) - t ^ 2 / 8)) =
            Real.exp (-t ^ 2 / 8) *
              (p_B * Real.exp (t * (1 - p_B)) + (1 - p_B) * Real.exp (-t * p_B)) := by
          have hexp_split (y : Fin k) :
              M u y * Real.exp (t * ((if y ∈ B then (1 : ℝ) else 0) - p_B) - t ^ 2 / 8) =
                Real.exp (-t ^ 2 / 8) *
                  (if y ∈ B then M u y * Real.exp (t * (1 - p_B))
                    else M u y * Real.exp (-t * p_B)) := by
            by_cases hy : y ∈ B
            · simp only [hy, ↓reduceIte]
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            · simp only [hy, ↓reduceIte, zero_sub]
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          simp_rw [hexp_split, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
          have hf1 : (∑ y ∈ Finset.univ.filter (· ∈ B),
              if y ∈ B then M u y * Real.exp (t * (1 - p_B)) else M u y * Real.exp (-t * p_B)) =
              p_B * Real.exp (t * (1 - p_B)) := by
            have h1 : (∑ y ∈ Finset.univ.filter (· ∈ B),
                if y ∈ B then M u y * Real.exp (t * (1 - p_B)) else M u y * Real.exp (-t * p_B)) =
                ∑ y ∈ B, M u y * Real.exp (t * (1 - p_B)) := by
              rw [show Finset.univ.filter (· ∈ B) = B by ext y; simp]
              exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
            rw [h1, ← Finset.sum_mul]
          have hf2 : (∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ B),
              if y ∈ B then M u y * Real.exp (t * (1 - p_B)) else M u y * Real.exp (-t * p_B)) =
              (1 - p_B) * Real.exp (-t * p_B) := by
            have h1 : (∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ B),
                if y ∈ B then M u y * Real.exp (t * (1 - p_B)) else M u y * Real.exp (-t * p_B)) =
                (∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ B), M u y) * Real.exp (-t * p_B) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun y hy ↦ by
                have hyn : y ∉ B := (Finset.mem_filter.mp hy).2
                simp [hyn]
            have hcomp : ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ B), M u y = 1 - p_B := by
              have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B) (M u)
              rw [show Finset.univ.filter (· ∈ B) = B by ext y; simp, hM.row_sum u] at htot
              dsimp only [p_B]; linarith
            rw [h1, hcomp]
          rw [hf1, hf2]
        rw [hpart]
        calc
          Real.exp (-t ^ 2 / 8) *
              (p_B * Real.exp (t * (1 - p_B)) + (1 - p_B) * Real.exp (-t * p_B))
              ≤ Real.exp (-t ^ 2 / 8) * Real.exp (t ^ 2 / 8) :=
                mul_le_mul_of_nonneg_left (hoeffding_bernoulli_mgf_le hpB_Icc t)
                  (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, show -t ^ 2 / 8 + t ^ 2 / 8 = 0 by ring, Real.exp_zero]
      · simp [hu, hM.row_sum u]
    have hfw_nn (r : Fin (m + 1) → Fin k) : 0 ≤ finitePathWeight φ M r := by
      rw [finitePathWeight_def]
      exact mul_nonneg (hφ.nonneg _) (Finset.prod_nonneg fun i _ ↦ hM.nonneg _ _)
    calc
      (∑ r : Fin (m + 1) → Fin k,
          finitePathWeight φ M r *
            (E r * ∑ y : Fin k, M (r (Fin.last m)) y * stepFactor (r (Fin.last m)) y))
          ≤ ∑ r : Fin (m + 1) → Fin k, finitePathWeight φ M r * E r :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left (hcond_le _) (Real.exp_pos _).le).trans_eq (mul_one _))
                (hfw_nn r)
      _ ≤ 1 := sum_finitePathWeight_row_supermartingale hφ hM s B t m

/-- **Conditional row-subset Hoeffding concentration** on minimum-visit events:
for any Markov chain `(φ, M)` on `Fin k`, state `s`, target subset `B ⊆ Fin k`, minimum visit
threshold `m₀ > 0`, and `ε ≥ 0`,
`P(N(s) ≥ m₀ ∧ |M̂(B|s) - M(B|s)| ≥ ε) ≤ 2 * exp (-2 * m₀ * ε²)`. -/
theorem prob_row_subset_dev_of_min_visit {k N : ℕ} {φ : Fin k → ℝ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M)
    (s : Fin k) (B : Finset (Fin k)) {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hε : 0 ≤ ε) :
    (markovPathLaw hφ hM).real
        {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
          ε ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
            ∑ b ∈ B, M s b|} ≤
      2 * Real.exp (-2 * m₀ * ε ^ 2) := by
  let P := markovPathLaw hφ hM
  have hone_side (C : Finset (Fin k)) :
      P.real {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
          ε ≤ (∑ b ∈ C, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
            ∑ b ∈ C, M s b} ≤
        Real.exp (-2 * m₀ * ε ^ 2) := by
    let t : ℝ := 4 * ε
    let E_path : (Fin (N + 1) → Fin k) → ℝ := fun q ↦
      Real.exp (t * ((∑ b ∈ C, (transitionPairCount q s b : ℝ)) -
          (transitionVisitCount q s : ℝ) * ∑ b ∈ C, M s b) -
        t ^ 2 / 8 * (transitionVisitCount q s : ℝ))
    let S_set : Set (Fin (N + 1) → Fin k) :=
      {q | m₀ ≤ (transitionVisitCount q s : ℝ) ∧
        ε ≤ (∑ b ∈ C, empTransitionMatrix q s b) - ∑ b ∈ C, M s b}
    rw [show {ω : ℕ → Fin k |
        m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
          ε ≤ (∑ b ∈ C, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
            ∑ b ∈ C, M s b} =
        {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ S_set} from rfl,
      measureReal_markovPathLaw_prefix hφ hM N S_set]
    have hpt (q : Fin (N + 1) → Fin k) :
        S_set.indicator (finitePathWeight φ M) q ≤
          Real.exp (-2 * m₀ * ε ^ 2) * (finitePathWeight φ M q * E_path q) := by
      have hfw_nn : 0 ≤ finitePathWeight φ M q := by
        rw [finitePathWeight_def]
        exact mul_nonneg (hφ.nonneg _) (Finset.prod_nonneg fun i _ ↦ hM.nonneg _ _)
      by_cases hq : q ∈ S_set
      · have hvis := hq.1
        have hdev := hq.2
        have hvis_pos : 0 < (transitionVisitCount q s : ℝ) := hm₀.trans_le hvis
        have hemp_sum : ∑ b ∈ C, empTransitionMatrix q s b =
            (∑ b ∈ C, (transitionPairCount q s b : ℝ)) / (transitionVisitCount q s : ℝ) := by
          simp_rw [empTransitionMatrix_apply, ← Finset.sum_div]
        rw [hemp_sum] at hdev
        have hdiff_ge : (transitionVisitCount q s : ℝ) * ε ≤
            (∑ b ∈ C, (transitionPairCount q s b : ℝ)) -
              (transitionVisitCount q s : ℝ) * ∑ b ∈ C, M s b := by
          have h1 := mul_le_mul_of_nonneg_left hdev hvis_pos.le
          rw [mul_sub, mul_div_cancel₀ _ hvis_pos.ne'] at h1
          exact h1
        have hexp_ge : 2 * m₀ * ε ^ 2 ≤
            t * ((∑ b ∈ C, (transitionPairCount q s b : ℝ)) -
                (transitionVisitCount q s : ℝ) * ∑ b ∈ C, M s b) -
              t ^ 2 / 8 * (transitionVisitCount q s : ℝ) := by
          have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
          have h1 := mul_le_mul_of_nonneg_left hdiff_ge ht_nn
          dsimp only [t] at h1 ⊢
          nlinarith [sq_nonneg ε]
        have h1_le : 1 ≤ Real.exp (-2 * m₀ * ε ^ 2) * E_path q := by
          dsimp only [E_path]
          rw [← Real.exp_add, Real.one_le_exp_iff]
          linarith
        rw [Set.indicator_of_mem hq]
        calc
          finitePathWeight φ M q = finitePathWeight φ M q * 1 := (mul_one _).symm
          _ ≤ finitePathWeight φ M q * (Real.exp (-2 * m₀ * ε ^ 2) * E_path q) :=
                mul_le_mul_of_nonneg_left h1_le hfw_nn
          _ = Real.exp (-2 * m₀ * ε ^ 2) * (finitePathWeight φ M q * E_path q) := by ring
      · rw [Set.indicator_of_notMem hq]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hfw_nn (Real.exp_pos _).le)
    calc
      (∑ q : Fin (N + 1) → Fin k, S_set.indicator (finitePathWeight φ M) q)
          ≤ Real.exp (-2 * m₀ * ε ^ 2) *
              ∑ q : Fin (N + 1) → Fin k, finitePathWeight φ M q * E_path q := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ ↦ hpt q
      _ ≤ Real.exp (-2 * m₀ * ε ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left
              (sum_finitePathWeight_row_supermartingale hφ hM s C t N) (Real.exp_pos _).le
      _ = Real.exp (-2 * m₀ * ε ^ 2) := mul_one _
  have hunion :
      {ω : ℕ → Fin k | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
          ε ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
            ∑ b ∈ B, M s b|} ⊆
        {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
            ε ≤ (∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
              ∑ b ∈ B, M s b} ∪
          {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
            ε ≤ (∑ b ∈ Finset.univ \ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
              ∑ b ∈ Finset.univ \ B, M s b} := by
    rintro ω ⟨hvis, habs⟩
    rw [le_abs] at habs
    rcases habs with hpos | hneg
    · exact Or.inl ⟨hvis, hpos⟩
    · refine Or.inr ⟨hvis, ?_⟩
      let q : Fin (N + 1) → Fin k := fun i ↦ ω i.1
      have hvis_pos : 0 < (transitionVisitCount q s : ℝ) := hm₀.trans_le hvis
      have hemp_row : ∑ b : Fin k, empTransitionMatrix q s b = 1 := by
        simp_rw [empTransitionMatrix_apply, ← Finset.sum_div, ← Nat.cast_sum,
          sum_transitionPairCount_eq_transitionVisitCount, div_self hvis_pos.ne']
      have h1 := Finset.sum_sdiff (Finset.subset_univ B) (f := fun b ↦ empTransitionMatrix q s b)
      have h2 := Finset.sum_sdiff (Finset.subset_univ B) (f := fun b ↦ M s b)
      rw [hemp_row] at h1
      rw [hM.row_sum s] at h2
      change ε ≤ (∑ b ∈ Finset.univ \ B, empTransitionMatrix q s b) -
        ∑ b ∈ Finset.univ \ B, M s b
      change ε ≤ -((∑ b ∈ B, empTransitionMatrix q s b) - ∑ b ∈ B, M s b) at hneg
      linarith
  calc
    P.real {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
        ε ≤ |(∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
          ∑ b ∈ B, M s b|}
        ≤ P.real {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
              ε ≤ (∑ b ∈ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
                ∑ b ∈ B, M s b} +
            P.real {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
              ε ≤ (∑ b ∈ Finset.univ \ B, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s b) -
                ∑ b ∈ Finset.univ \ B, M s b} :=
          (measureReal_mono hunion).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-2 * m₀ * ε ^ 2) + Real.exp (-2 * m₀ * ε ^ 2) :=
          add_le_add (hone_side B) (hone_side (Finset.univ \ B))
    _ = 2 * Real.exp (-2 * m₀ * ε ^ 2) := (two_mul _).symm

/-- Entrywise specialization of `prob_row_subset_dev_of_min_visit` (Appendix D.3.3,
`example_paper.tex:L1922`):
`P(N(s) ≥ m₀ ∧ |M̂(a|s) - M(a|s)| ≥ ε) ≤ 2 * exp (-2 * m₀ * ε²)`. -/
theorem prob_row_entry_dev_of_min_visit {k N : ℕ} {φ : Fin k → ℝ}
    {M : Matrix (Fin k) (Fin k) ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M)
    (s a : Fin k) {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hε : 0 ≤ ε) :
    (markovPathLaw hφ hM).real
        {ω | m₀ ≤ (transitionVisitCount (fun i : Fin (N + 1) ↦ ω i.1) s : ℝ) ∧
          ε ≤ |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|} ≤
      2 * Real.exp (-2 * m₀ * ε ^ 2) := by
  simpa using prob_row_subset_dev_of_min_visit hφ hM s {a} hm₀ hε

end RowHoeffding

end Papers.arxiv_2510_07500
