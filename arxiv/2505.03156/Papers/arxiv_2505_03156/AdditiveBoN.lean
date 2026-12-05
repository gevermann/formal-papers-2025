module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Mayrink Verdun, Alex Oesterling,
   Himabindu Lakkaraju, Flavio P. Calmon, "Soft Best-of-n Sampling for Model Alignment",
   arXiv:2505.03156 (v1), https://arxiv.org/abs/2505.03156. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03156.Defs
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Additive Rewards: Blockwise Tilting, Blockwise BoN, and Symbolwise BoN

This module formalizes Sections IV.A and IV.B of `arXiv:2505.03156v1` (`additive_reward.tex`) on
finite spaces with additive sequence rewards: blockwise vs. symbolwise tilting identities
(Section IV.A), blockwise Best-of-`n` Hoeffding concentration (Proposition 1)
with its three `n → ∞` regimes, and symbolwise Best-of-`n` for `{0, 1}` rewards together with
counterexamples to `additive_reward.tex:51,53`, three sharp Chernoff repairs, and sample
complexity bounds and equivalence (`additive_reward.tex:53`).

## Main declarations

* `Papers.arxiv_2505_03156.integral_additiveReward_blockwiseTiltedDist_eq`,
  `Papers.arxiv_2505_03156.klDiv_blockwiseTiltedDist_pi_eq`.
* `Papers.arxiv_2505_03156.hoeffding_additiveReward_ge_le`,
  `Papers.arxiv_2505_03156.prop_blockwise_bon_hoeffding`,
  `Papers.arxiv_2505_03156.tendsto_blockwise_bon_bound_lt_one`,
  `Papers.arxiv_2505_03156.tendsto_blockwise_bon_bound_eq_one`,
  `Papers.arxiv_2505_03156.tendsto_blockwise_bon_bound_gt_one`.
* `Papers.arxiv_2505_03156.symbolwiseBonMeasure`, `Papers.arxiv_2505_03156.bonMeasure_one`,
  `Papers.arxiv_2505_03156.bonMeasure_real_reward_eq_one`,
  `Papers.arxiv_2505_03156.integral_zero_one_bonMeasure`,
  `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_literal_counterexample`,
  `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_mul`,
  `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_div_m`,
  `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_additive`,
  `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m_literal_counterexample`,
  `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m`,
  `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m_additive`,
  `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_n_iff`,
  `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_n`.

## Source correspondence

* `arxiv/additive_reward.tex:4-19`: Section IV.A (blockwise tilting equivalence).
* `arxiv/additive_reward.tex:21-41`: Proposition 1.
* `arxiv/additive_reward.tex:45-53`: symbolwise BoN & Chernoff.

## Formalization notes

* In `arxiv/additive_reward.tex:51`, the Chernoff bound writes
  `Pr((1/m) ∑ r(Y_i) ≤ p_n - δ/m) ≤ exp(-(δ^2 / 2) m p_n)`, conflating additive deviation
  `δ / m` with relative factor `(1 - δ)` (`symbolwise_bon_chernoff_literal_counterexample`). The
  sharp repairs are `symbolwise_bon_chernoff_repaired_div_m`,
  `symbolwise_bon_chernoff_repaired_mul`, and `symbolwise_bon_chernoff_repaired_additive`.
* In `arxiv/additive_reward.tex:53`, `m ≥ -2 log(1 - τ)/(δ^2 μ)`
  ensures failure probability `≤ 1 - τ` for thresholds `(1 - δ) p_n` and `p_n - δ`, not
  `p_n - δ / m` (`symbolwise_bon_sample_complexity_m_literal_counterexample`).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2505_03156

section Helpers

private lemma integral_eval_pi {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (Q : Measure X) [IsProbabilityMeasure Q]
    (m : ℕ) (i : Fin m) (f : X → ℝ) :
    ∫ xs : Fin m → X, f (xs i) ∂(Measure.pi fun _ : Fin m ↦ Q) = ∫ x : X, f x ∂Q := by
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ Q) i
  calc
    ∫ xs : Fin m → X, f (xs i) ∂(Measure.pi fun _ : Fin m ↦ Q)
        = ∫ x : X, f x ∂Measure.map (Function.eval i) (Measure.pi fun _ : Fin m ↦ Q) :=
          (integral_map (μ := Measure.pi fun _ : Fin m ↦ Q) (φ := Function.eval i) (f := f)
            (measurable_pi_apply i).aemeasurable
            (measurable_of_finite f).aestronglyMeasurable).symm
    _ = ∫ x : X, f x ∂Q := by rw [hmp.map_eq]

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  rw [Measure.real, ← sum_measure_singleton (μ := μ) (s := s),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)]
  rfl

private lemma natCast_rpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    (n : ℝ) ^ (-α) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.rpow_neg hn_pos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn1 hα)

private lemma natCast_mul_rpow_neg {n : ℕ} (hn : 0 < n) (α : ℝ) :
    (n : ℝ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 - α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (n : ℝ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-α) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 - α) := by rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

end Helpers

section TiltedBlocks

/-- Expected additive reward under `P^{*m}_λ` equals expected reward under `P^*_{m λ}`
(`additive_reward.tex:4-19`). -/
theorem integral_additiveReward_blockwiseTiltedDist_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    {m : ℕ} (hm : 0 < m) (lam : ℝ) :
    ∫ xs : Fin m → X, additiveReward r m xs ∂(blockwiseTiltedDist P r m lam) =
      ∫ x : X, r x ∂(tiltedDist P r (m * lam)) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [blockwiseTiltedDist_eq_pi_tiltedDist]
  set Q := tiltedDist P r (m * lam)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [additiveReward_apply]
  rw [integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_eval_pi Q m _ r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hm_ne

/-- Blockwise KL divergence from `P^{⊗ m}` equals `m * KL(P^*_{m λ} ‖ P)`
(`additive_reward.tex:4-19`). -/
theorem klDiv_blockwiseTiltedDist_pi_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (m : ℕ) (lam : ℝ) :
    klDiv (blockwiseTiltedDist P r m lam) (Measure.pi fun _ : Fin m ↦ P) =
      (m : ℝ≥0∞) * klDiv (tiltedDist P r (m * lam)) P := by
  rw [blockwiseTiltedDist_eq_pi_tiltedDist, klDiv_pi_const, Fintype.card_fin]

end TiltedBlocks

section BlockwiseBoN

/-- Hoeffding tail inequality for `additiveReward r m` under `P^{⊗ m}` when `0 ≤ r ≤ 1`. -/
theorem hoeffding_additiveReward_ge_le {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {ys | (∫ x, r x ∂P) + t ≤ additiveReward r m ys} ≤
      Real.exp (-2 * m * t ^ 2) := by
  let _ : Fintype X := Fintype.ofFinite X
  set μ : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  set mean : ℝ := ∫ x, r x ∂P
  set Z : Fin m → (Fin m → X) → ℝ := fun i ys ↦ r (ys i) - mean
  have h_indep : iIndepFun Z μ :=
    iIndepFun_pi fun _ ↦ (measurable_of_finite (fun x ↦ r x - mean)).aemeasurable
  have hsg_val : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
  have h_subG : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Z i) (1 / 4 : ℝ≥0) μ := by
    intro i _
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun ys ↦ r (ys i))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun ys ↦ hr (ys i))
    rw [hsg_val, integral_eval_pi P m i r] at hsg
    exact hsg
  have h_event : {ys : Fin m → X | mean + t ≤ additiveReward r m ys} =
      {ys : Fin m → X | (m : ℝ) * t ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), Z i ys} := by
    ext ys
    simp only [Set.mem_ofPred_eq, additiveReward_apply]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
    have hsum : (∑ i : Fin m, Z i ys) = (∑ i : Fin m, r (ys i)) - (m : ℝ) * mean := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum]
    constructor <;> intro h <;> linarith
  have h_hoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep h_subG
    (mul_nonneg (Nat.cast_nonneg m) ht)
  rw [h_event]
  refine h_hoeff.trans_eq ?_
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  field_simp [hm_ne]
  ring

/-- **Proposition 1** (`additive_reward.tex:23-41`): blockwise Best-of-`n` Hoeffding bound for
`additiveReward r m` when `0 ≤ r ≤ 1`, `0 < m`, `0 < n`, and `0 < α`. -/
theorem prop_blockwise_bon_hoeffding {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr : ∀ x : X, 0 ≤ r x ∧ r x ≤ 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α : ℝ} (hα : 0 < α) :
    (bonMeasure (Measure.pi fun _ : Fin m ↦ P) (additiveReward r m) n).real
        {ys | (∫ x, r x ∂P) + Real.sqrt (α * Real.log n / (2 * m)) ≤
          additiveReward r m ys} ≤
      1 - (1 - (n : ℝ) ^ (-α)) ^ n := by
  let _ : Fintype X := Fintype.ofFinite X
  set Q : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  have _ : IsProbabilityMeasure (bonMeasure Q (additiveReward r m) n) :=
    isProbabilityMeasure_bonMeasure Q (additiveReward r m) hn
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | _
  · rw [show (1 : ℝ) - (1 - ((1 : ℕ) : ℝ) ^ (-α)) ^ (1 : ℕ) = 1 by norm_num]
    exact measureReal_le_one
  · have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
    have harg_nn : 0 ≤ α * Real.log n / (2 * m) := by positivity
    set eps : ℝ := Real.sqrt (α * Real.log n / (2 * m))
    set thr : ℝ := (∫ x, r x ∂P) + eps
    set S : Set (Fin m → X) := {ys | thr ≤ additiveReward r m ys}
    have hS_compl : Sᶜ = {ys | additiveReward r m ys < thr} := by ext ys; simp [S, not_le]
    have hbon_compl :
        (bonMeasure Q (additiveReward r m) n).real S =
          1 - (bonMeasure Q (additiveReward r m) n).real {ys | additiveReward r m ys < thr} := by
      rw [← hS_compl, measureReal_compl (Set.toFinite S).measurableSet, probReal_univ]; ring
    have h_map_lt :
        (bonMeasure Q (additiveReward r m) n).real {ys | additiveReward r m ys < thr} =
          (Q.real {ys | additiveReward r m ys < thr}) ^ n := by
      rw [bonMeasure_of_pos Q (additiveReward r m) hn, Measure.real,
        Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
      have h_pre : (bonSample (additiveReward r m) hn) ⁻¹' {ys | additiveReward r m ys < thr} =
          Set.pi Set.univ (fun _ : Fin n ↦ {ys | additiveReward r m ys < thr}) := by
        ext xss
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
        exact reward_bonSample_lt_iff (additiveReward r m) hn xss thr
      rw [h_pre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      rfl
    have h_hoeff := hoeffding_additiveReward_ge_le P r hr hm (t := eps) (Real.sqrt_nonneg _)
    have hexp_eq : Real.exp (-2 * m * eps ^ 2) = (n : ℝ) ^ (-α) := by
      rw [Real.sq_sqrt harg_nn]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have h_alg : -2 * (m : ℝ) * (α * Real.log n / (2 * m)) = Real.log n * (-α) := by
        field_simp [hm_ne]
      rw [h_alg, Real.rpow_def_of_pos hn_pos]
    have hQ_lt : 1 - (n : ℝ) ^ (-α) ≤ Q.real {ys | additiveReward r m ys < thr} := by
      have hQc : Q.real {ys | additiveReward r m ys < thr} = 1 - Q.real S := by
        rw [← hS_compl, measureReal_compl (Set.toFinite S).measurableSet, probReal_univ]
      rw [hQc]
      linarith [hexp_eq ▸ h_hoeff]
    have h_pow_le := pow_le_pow_left₀
      (sub_nonneg.mpr (natCast_rpow_neg_le_one hn hα.le)) hQ_lt n
    rw [hbon_compl, h_map_lt]
    linarith

/-- First asymptotic regime of Proposition 1 (`additive_reward.tex:29`): if `0 < α < 1`, then
`1 - (1 - n ^ (-α)) ^ n → 1` as `n → ∞`. -/
theorem tendsto_blockwise_bon_bound_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (n : ℝ) ^ (-α)) ^ n) atTop (𝓝 1) := by
  have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα1)).comp tendsto_natCast_atTop_atTop
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (1 - α)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hrpow_atTop)
  have h_pow_zero : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-α)) ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact pow_nonneg (sub_nonneg.mpr (natCast_rpow_neg_le_one hn hα0.le)) n
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h_base : 1 - (n : ℝ) ^ (-α) ≤ Real.exp (-((n : ℝ) ^ (-α))) := by
        linarith [Real.add_one_le_exp (-((n : ℝ) ^ (-α)))]
      calc
        (1 - (n : ℝ) ^ (-α)) ^ n
            ≤ (Real.exp (-((n : ℝ) ^ (-α)))) ^ n :=
              pow_le_pow_left₀ (sub_nonneg.mpr (natCast_rpow_neg_le_one hn hα0.le)) h_base n
        _ = Real.exp (-((n : ℝ) * (n : ℝ) ^ (-α))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (-((n : ℝ) ^ (1 - α))) := by rw [natCast_mul_rpow_neg hn α]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_pow_zero

/-- Second asymptotic regime of Proposition 1 (`additive_reward.tex:30`): for `α = 1`,
`1 - (1 - n ^ (-1)) ^ n → 1 - exp (-1)` as `n → ∞`. -/
theorem tendsto_blockwise_bon_bound_eq_one :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (n : ℝ) ^ (-1 : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-1))) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-1 : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    refine (Real.tendsto_one_add_div_pow_exp (-1)).congr fun n ↦ ?_
    rw [Real.rpow_neg_one]; ring
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- Third asymptotic regime of Proposition 1 (`additive_reward.tex:31`): if `1 < α`, then
`1 - (1 - n ^ (-α)) ^ n → 0` as `n → ∞`. -/
theorem tendsto_blockwise_bon_bound_gt_one {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - (n : ℝ) ^ (-α)) ^ n) atTop (𝓝 0) := by
  have hrpow_pos : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    refine hrpow_pos.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Pi.inv_apply]
    rw [← Real.rpow_neg hn_pos.le, neg_sub]
  have h_lower_one : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (1 - α)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow_zero
  have h_pow_one : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-α)) ^ n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_one tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle := natCast_rpow_neg_le_one hn (by positivity : 0 ≤ α)
      have h_bern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((n : ℝ) ^ (-α)) by linarith) n
      rw [show 1 + -((n : ℝ) ^ (-α)) = 1 - (n : ℝ) ^ (-α) by ring] at h_bern
      linarith [natCast_mul_rpow_neg hn α]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle := natCast_rpow_neg_le_one hn (by positivity : 0 ≤ α)
      have hnn : 0 ≤ (n : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      exact pow_le_one₀ (sub_nonneg.mpr hle) (by linarith)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_pow_one

end BlockwiseBoN

section SymbolwiseBoN

/-- Symbolwise Best-of-`n` distribution over `Fin m → X`: independent coordinates from
`bonMeasure P r n` (`additive_reward.tex:45-53`). -/
noncomputable def symbolwiseBonMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    (r : X → ℝ) (m n : ℕ) : Measure (Fin m → X) :=
  Measure.pi (fun _ : Fin m ↦ bonMeasure P r n)

/-- Definitional unfolding of `symbolwiseBonMeasure`. -/
theorem symbolwiseBonMeasure_def {X : Type*} [MeasurableSpace X] (P : Measure X) (r : X → ℝ)
    (m n : ℕ) :
    symbolwiseBonMeasure P r m n = Measure.pi (fun _ : Fin m ↦ bonMeasure P r n) := by rfl

/-- `symbolwiseBonMeasure P r m n` is a probability measure whenever `P` is a probability measure
and `0 < n`. -/
theorem isProbabilityMeasure_symbolwiseBonMeasure {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (r : X → ℝ) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (symbolwiseBonMeasure P r m n) := by
  have _ := isProbabilityMeasure_bonMeasure P r hn
  rw [symbolwiseBonMeasure_def]
  infer_instance

/-- Best-of-`1` sampling recovers the base distribution `P`. -/
theorem bonMeasure_one {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (r : X → ℝ) :
    bonMeasure P r 1 = P := by
  rw [bonMeasure_of_pos P r Nat.one_pos]
  have hfun : bonSample r Nat.one_pos = Function.eval (0 : Fin 1) := by
    ext xs; rw [bonSample_def, Function.eval]; congr 1; exact Fin.eq_zero _
  rw [hfun]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).map_eq

private lemma integral_eq_measureReal_eq_one_of_zero_one {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (Q : Measure X) [IsFiniteMeasure Q]
    (r : X → ℝ) (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) :
    ∫ x, r x ∂Q = Q.real {x | r x = 1} := by
  let _ : Fintype X := Fintype.ofFinite X
  classical
  rw [integral_eq_sum_measureReal]
  have hset : ({x : X | r x = 1} : Set X) = ↑(Finset.univ.filter (fun x : X ↦ r x = 1)) := by
    ext x; simp
  rw [hset, measureReal_coe_finset]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : X ↦ r x = 1)]
  have h1 : (∑ x ∈ Finset.univ.filter (fun x : X ↦ r x = 1), Q.real {x} * r x) =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ r x = 1), Q.real {x} :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, mul_one]
  have h0 : (∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬r x = 1), Q.real {x} * r x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases hr01 x with hrx | hrx
    · simp [hrx]
    · exact absurd hrx (Finset.mem_filter.mp hx).2
  rw [h1, h0, add_zero]

private lemma zero_one_mem_Icc {X : Type*} (r : X → ℝ) (hr01 : ∀ x : X, r x = 0 ∨ r x = 1)
    (x : X) : 0 ≤ r x ∧ r x ≤ 1 := by
  rcases hr01 x with h | h <;> simp [h]

private lemma zero_one_integral_bounds {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) :
    0 ≤ ∫ x, r x ∂P ∧ ∫ x, r x ∂P ≤ 1 := by
  refine ⟨integral_nonneg fun x ↦ (zero_one_mem_Icc r hr01 x).1, ?_⟩
  calc
    ∫ x, r x ∂P ≤ ∫ _ : X, (1 : ℝ) ∂P :=
      integral_mono Integrable.of_finite (integrable_const _) fun x ↦
        (zero_one_mem_Icc r hr01 x).2
    _ = 1 := by simp

/-- For `{0, 1}`-valued rewards, `(bonMeasure P r n).real {x | r x = 1} = 1 - (1 - μ) ^ n`
(`additive_reward.tex:47`). -/
theorem bonMeasure_real_reward_eq_one {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {n : ℕ} (hn : 0 < n) :
    (bonMeasure P r n).real {x | r x = 1} = 1 - (1 - ∫ x, r x ∂P) ^ n := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_bonMeasure P r hn
  have hμ := integral_eq_measureReal_eq_one_of_zero_one P r hr01
  have hcompl_set : ({x : X | r x = 1} : Set X)ᶜ = {x : X | r x < 1} := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; rcases hr01 x with h | h <;> simp [h]
  have hbon_c : (bonMeasure P r n).real {x | r x = 1} =
      1 - (bonMeasure P r n).real {x | r x < 1} := by
    rw [← hcompl_set, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]; ring
  have hP_c : 1 - ∫ x, r x ∂P = P.real {x | r x < 1} := by
    rw [hμ, ← hcompl_set, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  have h_map : (bonMeasure P r n).real {x | r x < 1} = (P.real {x | r x < 1}) ^ n := by
    rw [bonMeasure_of_pos P r hn, Measure.real,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
    have hpre : (bonSample r hn) ⁻¹' {x | r x < 1} =
        Set.pi Set.univ (fun _ : Fin n ↦ {x | r x < 1}) := by
      ext xs; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact reward_bonSample_lt_iff r hn xs 1
    rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    rfl
  rw [hbon_c, h_map, hP_c]

/-- For `{0, 1}`-valued rewards, `∫ x, r x ∂(bonMeasure P r n) = 1 - (1 - μ) ^ n`
(`additive_reward.tex:47`). -/
theorem integral_zero_one_bonMeasure {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {n : ℕ} (hn : 0 < n) :
    ∫ x, r x ∂(bonMeasure P r n) = 1 - (1 - ∫ x, r x ∂P) ^ n := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_bonMeasure P r hn
  rw [integral_eq_measureReal_eq_one_of_zero_one (bonMeasure P r n) r hr01]
  exact bonMeasure_real_reward_eq_one P r hr01 hn

/-- Lower bound `μ ≤ 1 - (1 - μ) ^ n` for `{0, 1}`-valued rewards (`additive_reward.tex:53`). -/
theorem integral_le_one_sub_one_sub_pow {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {n : ℕ} (hn : 0 < n) :
    ∫ x, r x ∂P ≤ 1 - (1 - ∫ x, r x ∂P) ^ n := by
  obtain ⟨hμ0, hμ1⟩ := zero_one_integral_bounds P r hr01
  have hpow := pow_le_pow_of_le_one (sub_nonneg.mpr hμ1) (by linarith : 1 - ∫ x, r x ∂P ≤ 1) hn
  rw [pow_one] at hpow
  linarith

/-- Upper bound `1 - (1 - μ) ^ n ≤ 1` for `{0, 1}`-valued rewards (`additive_reward.tex:53`). -/
theorem one_sub_one_sub_pow_le_one {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) (n : ℕ) :
    1 - (1 - ∫ x, r x ∂P) ^ n ≤ 1 := by
  linarith [pow_nonneg (sub_nonneg.mpr (zero_one_integral_bounds P r hr01).2) n]

private lemma fairCoin_symbolwiseBon_tail_eq :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let r : Bool → ℝ := fun b ↦ if b then 1 else 0
    ∫ x, r x ∂P = 1 / 2 ∧
      (symbolwiseBonMeasure P r 10 1).real
        {xs | additiveReward r 10 xs ≤ (1 - (1 - ∫ x, r x ∂P) ^ 1) - (1 : ℝ) / ((10 : ℕ) : ℝ)} =
      386 / 1024 := by
  intro P r
  have hP : IsProbabilityMeasure P := inferInstance
  have hP_false : P.real {false} = 1 / 2 := by simp [P]; norm_num
  have hP_true : P.real {true} = 1 / 2 := by simp [P]
  have hP_bool : ∀ b : Bool, P.real {b} = 1 / 2 := fun b ↦ by cases b <;> assumption
  have hμ : ∫ x, r x ∂P = 1 / 2 := by
    rw [integral_eq_sum_measureReal, Fintype.sum_bool, hP_false, hP_true]; simp [r]
  refine ⟨hμ, ?_⟩
  rw [show 1 - (1 - ∫ x, r x ∂P) ^ 1 = (1 / 2 : ℝ) by rw [hμ]; norm_num]
  rw [symbolwiseBonMeasure_def, bonMeasure_one]
  let f : Finset (Fin 10) → (Fin 10 → Bool) := fun s i ↦ decide (i ∈ s)
  let T : Finset (Finset (Fin 10)) :=
    (Finset.range 5).biUnion (fun k ↦ Finset.powersetCard k Finset.univ)
  set S : Finset (Fin 10 → Bool) := T.image f
  have hS_set :
      ({xs : Fin 10 → Bool | additiveReward r 10 xs ≤ 1 / 2 - (1 : ℝ) / ((10 : ℕ) : ℝ)}) =
      (S : Set (Fin 10 → Bool)) := by
    ext xs
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, T, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      additiveReward_apply]
    rw [show (∑ i : Fin 10, r (xs i)) =
        ((Finset.univ.filter (fun i : Fin 10 ↦ xs i = true)).card : ℝ) by
      simp [r, Finset.sum_boole]]
    constructor
    · intro h
      have hle : (Finset.univ.filter (fun i : Fin 10 ↦ xs i = true)).card ≤ 4 := by
        exact_mod_cast (by linarith :
          ((Finset.univ.filter (fun i : Fin 10 ↦ xs i = true)).card : ℝ) ≤ 4)
      refine ⟨Finset.univ.filter (fun i : Fin 10 ↦ xs i = true),
        ⟨_, Nat.lt_succ_of_le hle, rfl⟩, ?_⟩
      funext i; cases hxi : xs i <;> simp [f, hxi]
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      have hflt : (Finset.univ.filter (fun i : Fin 10 ↦ f s i = true)) = s := by
        ext i; simp [f]
      rw [hflt]
      have hcard : (s.card : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hk
      linarith
  have h_meas_S : (Measure.pi fun _ : Fin 10 ↦ P).real (S : Set (Fin 10 → Bool)) =
      (S.card : ℝ) / 1024 := by
    rw [measureReal_coe_finset]
    have hterm : ∀ xs : Fin 10 → Bool,
        (Measure.pi fun _ : Fin 10 ↦ P).real {xs} = (1 / 1024 : ℝ) := by
      intro xs
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      have hprod : (∏ i : Fin 10, (P {xs i}).toReal) = ∏ _ : Fin 10, (1 / 2 : ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ hP_bool (xs i)
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
    ext i; simpa [f] using congr_fun h i
  have hT : T.card = 386 := by
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      norm_num [Finset.sum_range_succ, Nat.choose]
    · intro k _ l _ hkl
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hsk hsl
      rw [Finset.mem_powersetCard] at hsk hsl
      exact hkl (hsk.2.symm.trans hsl.2)
  rw [hS_set, h_meas_S, Finset.card_image_of_injective T hf_inj, hT]
  norm_num

/-- Counterexample on `Bool` refuting the literal Chernoff bound in `additive_reward.tex:51`:
with fair coin `P`, `r b = if b then 1 else 0`, `m = 10`, `n = 1`, `δ = 1` (`p_n = 1/2`),
`exp (-5 / 2) < 386 / 1024 = Pr(r(X^{10}) ≤ 1/2 - 1/10)`. -/
theorem symbolwise_bon_chernoff_literal_counterexample :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧ ∃ (r : Bool → ℝ) (m n : ℕ) (δ : ℝ),
      0 < m ∧ 0 < n ∧ 0 < δ ∧ (∀ x : Bool, r x = 0 ∨ r x = 1) ∧
        let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
        Real.exp (-(δ ^ 2 / 2) * m * p_n) <
          (symbolwiseBonMeasure P r m n).real
            {xs | additiveReward r m xs ≤ p_n - δ / m} := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  let r : Bool → ℝ := fun b ↦ if b then 1 else 0
  obtain ⟨hμ, hprob⟩ := fairCoin_symbolwiseBon_tail_eq
  refine ⟨P, hP, r, 10, 1, 1, by norm_num, Nat.one_pos, one_pos, ?_, ?_⟩
  · intro x; cases x <;> simp [r]
  · dsimp only
    have h_lhs : Real.exp (-((1 : ℝ) ^ 2 / 2) * ((10 : ℕ) : ℝ) *
        (1 - (1 - ∫ x, r x ∂P) ^ 1)) ≤ 2 / 7 := by
      rw [show -((1 : ℝ) ^ 2 / 2) * ((10 : ℕ) : ℝ) * (1 - (1 - ∫ x, r x ∂P) ^ 1) =
          -(5 / 2 : ℝ) by rw [hμ]; norm_num, Real.exp_neg]
      exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (5 / 2 : ℝ))).trans_eq (by norm_num)
    rw [hprob]
    linarith

/-- Sharp repair of `additive_reward.tex:51` keeping the relative threshold `(1 - δ) * p_n`:
`Pr(additiveReward ≤ (1 - δ) * p_n) ≤ exp (-(δ ^ 2 / 2) * m * p_n)`. -/
theorem symbolwise_bon_chernoff_repaired_mul {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
    (symbolwiseBonMeasure P r m n).real
        {xs | additiveReward r m xs ≤ (1 - δ) * p_n} ≤
      Real.exp (-(δ ^ 2 / 2) * m * p_n) := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_bonMeasure P r hn
  dsimp only
  set μ : Measure (Fin m → X) := symbolwiseBonMeasure P r m n
  set p_n : ℝ := 1 - (1 - ∫ x, r x ∂P) ^ n
  set Z : Fin m → (Fin m → X) → ℝ := fun i xs ↦ r (xs i)
  have h_indep : iIndepFun Z μ :=
    iIndepFun_pi fun _ ↦ (measurable_of_finite r).aemeasurable
  have h_meas : ∀ i ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (Z i) μ :=
    fun _ _ ↦ (measurable_of_finite _).aemeasurable
  have h_01 : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ xs ∂μ, Z i xs ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun xs ↦ zero_one_mem_Icc r hr01 (xs i)
  have h_int : ∀ i : Fin m, (∫ xs, Z i xs ∂μ) = p_n := fun i ↦
    (integral_eval_pi (bonMeasure P r n) m i r).trans (integral_zero_one_bonMeasure P r hr01 hn)
  have h_sum_int : (∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ xs, Z i xs ∂μ) = m * p_n := by
    simp [h_int]
  have h_event : {xs : Fin m → X | additiveReward r m xs ≤ (1 - δ) * p_n} =
      {xs : Fin m → X | ∑ i ∈ (Finset.univ : Finset (Fin m)), Z i xs ≤
        (1 - δ) * ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ xs, Z i xs ∂μ} := by
    ext xs
    simp only [Set.mem_ofPred_eq, additiveReward_apply, h_sum_int]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
    constructor <;> intro h <;> linarith
  have h_chernoff := h_indep.measureReal_sum_le_one_sub_mul_le_exp h_meas h_01 hδ
  rw [h_event]
  refine h_chernoff.trans_eq ?_
  rw [h_sum_int]
  congr 1
  ring

/-- Sharp repair of `additive_reward.tex:51` keeping the threshold `p_n - δ / m`:
`Pr(additiveReward ≤ p_n - δ / m) ≤ exp (-δ ^ 2 / (2 * m * p_n))`. -/
theorem symbolwise_bon_chernoff_repaired_div_m {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) (hp : 0 < 1 - (1 - ∫ x, r x ∂P) ^ n) :
    let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
    (symbolwiseBonMeasure P r m n).real
        {xs | additiveReward r m xs ≤ p_n - δ / m} ≤
      Real.exp (-δ ^ 2 / (2 * m * p_n)) := by
  dsimp only
  set p_n : ℝ := 1 - (1 - ∫ x, r x ∂P) ^ n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set η : ℝ := δ / (m * p_n)
  have hη : 0 ≤ η := div_nonneg hδ (mul_pos hm_pos hp).le
  have h_thr : (1 - η) * p_n = p_n - δ / m := by dsimp only [η]; field_simp [hm_pos.ne', hp.ne']
  have h_exp : -(η ^ 2 / 2) * m * p_n = -δ ^ 2 / (2 * m * p_n) := by
    dsimp only [η]; field_simp [hm_pos.ne', hp.ne']
  have h := symbolwise_bon_chernoff_repaired_mul P r hr01 hm hn hη
  dsimp only at h
  rwa [h_thr, h_exp] at h

/-- Sharp repair of `additive_reward.tex:51` for additive deviation `p_n - δ`:
`Pr(additiveReward ≤ p_n - δ) ≤ exp (-m * δ ^ 2 / (2 * p_n))`. -/
theorem symbolwise_bon_chernoff_repaired_additive {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) (hp : 0 < 1 - (1 - ∫ x, r x ∂P) ^ n) :
    let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
    (symbolwiseBonMeasure P r m n).real
        {xs | additiveReward r m xs ≤ p_n - δ} ≤
      Real.exp (-m * δ ^ 2 / (2 * p_n)) := by
  dsimp only
  set p_n : ℝ := 1 - (1 - ∫ x, r x ∂P) ^ n
  set η : ℝ := δ / p_n
  have hη : 0 ≤ η := div_nonneg hδ hp.le
  have h_thr : (1 - η) * p_n = p_n - δ := by dsimp only [η]; field_simp [hp.ne']
  have h_exp : -(η ^ 2 / 2) * m * p_n = -m * δ ^ 2 / (2 * p_n) := by
    dsimp only [η]; field_simp [hp.ne']
  have h := symbolwise_bon_chernoff_repaired_mul P r hr01 hm hn hη
  dsimp only at h
  rwa [h_thr, h_exp] at h

private lemma exp_chernoff_le_one_sub {μ p_n δ τ : ℝ} {m : ℕ} (hδ : 0 < δ) (hτ1 : τ < 1)
    (hμ : 0 < μ) (hμp : μ ≤ p_n)
    (hm_ge : -2 * Real.log (1 - τ) / (δ ^ 2 * μ) ≤ (m : ℝ)) :
    Real.exp (-(δ ^ 2 / 2) * m * p_n) ≤ 1 - τ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have h1 : -2 * Real.log (1 - τ) ≤ (m : ℝ) * (δ ^ 2 * μ) :=
    (div_le_iff₀ (by positivity : 0 < δ ^ 2 * μ)).mp hm_ge
  have h2 : (m : ℝ) * (δ ^ 2 * μ) ≤ (m : ℝ) * (δ ^ 2 * p_n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμp (sq_nonneg δ)) (Nat.cast_nonneg m)
  calc
    Real.exp (-(δ ^ 2 / 2) * m * p_n) ≤ Real.exp (Real.log (1 - τ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 - τ := Real.exp_log h1τ

/-- Counterexample on `Bool` refuting the literal sample-complexity bound in `m` from
`additive_reward.tex:53` for threshold `p_n - δ / m`: with fair coin `P`,
`r b = if b then 1 else 0`, `m = 10`, `n = 1`, `δ = 1`, and `τ = 4 / 5` (`μ = p_n = 1 / 2`),
`-2 log (1 - τ) / (δ^2 μ) = 4 log 5 < 8 ≤ 10 = m`, while
`1 - τ = 1 / 5 < 386 / 1024 = Pr(r(X^{10}) ≤ 1 / 2 - 1 / 10)`. -/
theorem symbolwise_bon_sample_complexity_m_literal_counterexample :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧ ∃ (r : Bool → ℝ) (m n : ℕ) (δ τ : ℝ),
      0 < m ∧ 0 < n ∧ 0 < δ ∧ 0 < τ ∧ τ < 1 ∧ (∀ x : Bool, r x = 0 ∨ r x = 1) ∧
        0 < ∫ x, r x ∂P ∧ -2 * Real.log (1 - τ) / (δ ^ 2 * ∫ x, r x ∂P) ≤ (m : ℝ) ∧
        1 - τ < (symbolwiseBonMeasure P r m n).real
          {xs | additiveReward r m xs ≤ (1 - (1 - ∫ x, r x ∂P) ^ n) - δ / m} := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsProbabilityMeasure P := inferInstance
  let r : Bool → ℝ := fun b ↦ if b then 1 else 0
  obtain ⟨hμ, hprob⟩ := fairCoin_symbolwiseBon_tail_eq
  refine ⟨P, hP, r, 10, 1, 1, 4 / 5, by norm_num, Nat.one_pos, one_pos, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · intro x; cases x <;> simp [r]
  · linarith
  · have h_exp1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h_exp2 : (5 : ℝ) < Real.exp 2 := by
      calc
        (5 : ℝ) < (3 / 2) ^ 4 := by norm_num
        _ ≤ Real.exp (1 / 2) ^ 4 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h_log5 : Real.log 5 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h_exp2
    have h_log_inv5 : Real.log (1 - (4 / 5 : ℝ)) = -Real.log 5 := by
      rw [show (1 : ℝ) - 4 / 5 = 5⁻¹ by norm_num, Real.log_inv]
    rw [hμ, h_log_inv5, show -2 * -Real.log 5 / ((1 : ℝ) ^ 2 * (1 / 2)) = 4 * Real.log 5 by ring,
      show ((10 : ℕ) : ℝ) = 10 by norm_num]
    linarith
  · rw [hprob]
    norm_num

/-- Sample-complexity bound in `m` (`additive_reward.tex:53`) for repaired threshold `(1 - δ) p_n`:
`m ≥ -2 log (1 - τ) / (δ^2 μ)` implies failure probability `≤ 1 - τ`. -/
theorem symbolwise_bon_sample_complexity_m {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ1 : τ < 1) (hμ : 0 < ∫ x, r x ∂P)
    (hm_ge : -2 * Real.log (1 - τ) / (δ ^ 2 * ∫ x, r x ∂P) ≤ (m : ℝ)) :
    let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
    (symbolwiseBonMeasure P r m n).real
        {xs | additiveReward r m xs ≤ (1 - δ) * p_n} ≤
      1 - τ :=
  (symbolwise_bon_chernoff_repaired_mul P r hr01 hm hn hδ.le).trans
    (exp_chernoff_le_one_sub hδ hτ1 hμ (integral_le_one_sub_one_sub_pow P r hr01 hn) hm_ge)

/-- Sample-complexity bound in `m` (`additive_reward.tex:53`) for additive threshold `p_n - δ`:
`m ≥ -2 log (1 - τ) / (δ^2 μ)` implies failure probability `≤ 1 - τ`. -/
theorem symbolwise_bon_sample_complexity_m_additive {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (r : X → ℝ)
    (hr01 : ∀ x : X, r x = 0 ∨ r x = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ1 : τ < 1) (hμ : 0 < ∫ x, r x ∂P)
    (hm_ge : -2 * Real.log (1 - τ) / (δ ^ 2 * ∫ x, r x ∂P) ≤ (m : ℝ)) :
    let p_n := 1 - (1 - ∫ x, r x ∂P) ^ n
    (symbolwiseBonMeasure P r m n).real
        {xs | additiveReward r m xs ≤ p_n - δ} ≤
      1 - τ := by
  let _ : Fintype X := Fintype.ofFinite X
  have _ := isProbabilityMeasure_symbolwiseBonMeasure P r m hn
  set p_n : ℝ := 1 - (1 - ∫ x, r x ∂P) ^ n
  have hpn_le : p_n ≤ 1 := one_sub_one_sub_pow_le_one P r hr01 n
  have h_sub : {xs : Fin m → X | additiveReward r m xs ≤ p_n - δ} ⊆
      {xs : Fin m → X | additiveReward r m xs ≤ (1 - δ) * p_n} := by
    intro xs hxs
    simp only [Set.mem_ofPred_eq] at hxs ⊢
    nlinarith
  exact (measureReal_mono h_sub).trans
    (symbolwise_bon_sample_complexity_m P r hr01 hm hn hδ hτ1 hμ hm_ge)

/-- Necessary and sufficient sample-complexity condition in `n` (`additive_reward.tex:53`):
for `0 < μ`, `0 < ε`, and `μ + ε < 1`, `μ + ε ≤ 1 - (1 - μ) ^ n` if and only if
`log (1 - μ - ε) / log (1 - μ) ≤ n`. -/
theorem symbolwise_bon_sample_complexity_n_iff {X : Type*} [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) {n : ℕ} (hμ : 0 < ∫ x, r x ∂P) {ε : ℝ} (hε : 0 < ε)
    (hμε : (∫ x, r x ∂P) + ε < 1) :
    (∫ x, r x ∂P) + ε ≤ 1 - (1 - ∫ x, r x ∂P) ^ n ↔
      Real.log (1 - (∫ x, r x ∂P) - ε) / Real.log (1 - ∫ x, r x ∂P) ≤ (n : ℝ) := by
  set μ : ℝ := ∫ x, r x ∂P
  have h1μ_pos : 0 < 1 - μ := by linarith
  have h1μ_lt : 1 - μ < 1 := by linarith
  have h1με_pos : 0 < 1 - μ - ε := by linarith
  calc
    μ + ε ≤ 1 - (1 - μ) ^ n ↔ (1 - μ) ^ n ≤ 1 - μ - ε := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ Real.log ((1 - μ) ^ n) ≤ Real.log (1 - μ - ε) :=
      (Real.log_le_log_iff (pow_pos h1μ_pos n) h1με_pos).symm
    _ ↔ (n : ℝ) * Real.log (1 - μ) ≤ Real.log (1 - μ - ε) := by rw [Real.log_pow]
    _ ↔ Real.log (1 - μ - ε) / Real.log (1 - μ) ≤ (n : ℝ) :=
      (div_le_iff_of_neg (Real.log_neg h1μ_pos h1μ_lt)).symm

/-- Sample-complexity bound in `n` (`additive_reward.tex:53`): for `0 < μ`, `0 < ε`, and
`μ + ε < 1`, `n ≥ log (1 - μ - ε) / log (1 - μ)` ensures `μ + ε ≤ 1 - (1 - μ) ^ n`. -/
theorem symbolwise_bon_sample_complexity_n {X : Type*} [MeasurableSpace X]
    (P : Measure X) (r : X → ℝ) {n : ℕ} (hμ : 0 < ∫ x, r x ∂P) {ε : ℝ} (hε : 0 < ε)
    (hμε : (∫ x, r x ∂P) + ε < 1)
    (hn_ge : Real.log (1 - (∫ x, r x ∂P) - ε) / Real.log (1 - ∫ x, r x ∂P) ≤ (n : ℝ)) :
    (∫ x, r x ∂P) + ε ≤ 1 - (1 - ∫ x, r x ∂P) ^ n :=
  (symbolwise_bon_sample_complexity_n_iff P r hμ hε hμε).mpr hn_ge

end SymbolwiseBoN

end Papers.arxiv_2505_03156
