module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08599.Preliminaries

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Second-Order Normal Approximation to Optimal BEC Rates and Oracle Throughput

Formalization of the second-order normal approximation and oracle throughput expansion from
Section 2 of *Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
Feedback* (`arXiv:2507.08599v3`):

- Quantitative Berry–Esseen and local CLT normal approximation to `becOptAvgErrProb`
  (`exists_abs_becOptAvgErrProb_sub_gaussianQ_le`).
- Comparison `optimalRate_le_optimalAvgRate` and $O(1/n)$ second-order normal approximations to
  `optimalAvgRate` and `optimalRate`.
- Quantitative $O(1)$ second-order expansion of `oracleSuccessBits` around `capacityOracleBits`.

## Main declarations

- `Papers.arxiv_2507_08599.exists_abs_becOptAvgErrProb_sub_gaussianQ_le`,
  `Papers.arxiv_2507_08599.optimalRate_le_optimalAvgRate`,
  `Papers.arxiv_2507_08599.exists_abs_optimalAvgRate_sub_normalApproxRate_le`,
  `Papers.arxiv_2507_08599.exists_abs_optimalRate_sub_normalApproxRate_le`,
  `Papers.arxiv_2507_08599.exists_abs_oracleSuccessBits_sub_capacityOracleBits_le`

## Source correspondence

- `2_preliminaries_and_problem_statement.tex`:
  `\label{eqn:polyanskiy_opt_rate}`, `\label{eqn:optimal_oracle}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### Second-Order Normal Approximation to Optimal Rate and Oracle Throughput -/

private lemma binomial_real_setOf_eq_sum_filter (n : ℕ) (δ : unitInterval)
    (p : ℕ → Prop) [DecidablePred p] :
    Bin(n, δ).real {t : ℕ | p t} = ∑ t ∈ (Finset.range (n + 1)).filter p, binomialPMF n δ t := by
  rw [(integral_indicator_one (μ := Bin(n, δ)) (s := {t : ℕ | p t})
    MeasurableSet.of_discrete).symm, integral_binomial, ← n.range_succ_eq_Iic, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Set.indicator_apply, smul_eq_mul, ← binomialPMF_def]
  by_cases hpt : p t
  · have hmem : t ∈ {t : ℕ | p t} := hpt; simp [hmem, hpt]
  · have hmem : t ∉ {t : ℕ | p t} := hpt; simp [hmem, hpt]
private lemma binomialPMF_le_div_sqrt {δ : unitInterval} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1)
    {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    binomialPMF n δ t ≤
      (1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))) /
        Real.sqrt (n : ℝ) := by
  set v : ℝ := (δ : ℝ) * (1 - (δ : ℝ)); have hv_pos : 0 < v := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hllt := abs_binomial_real_singleton_sub_gaussian_le hn hδ0 hδ1 t
  rw [binomial_real_singleton_eq_binomialPMF,
    show (n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)) = (n : ℝ) * v by dsimp [v]; ring] at hllt
  have hle := sub_le_iff_le_add.mp (abs_le.mp hllt).2
  have hexp_le : Real.exp (-((t : ℝ) - (n : ℝ) * (δ : ℝ)) ^ 2 / (2 * ((n : ℝ) * v))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have h2pi : Real.sqrt (n : ℝ) * Real.sqrt v ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) * v)) := by
    rw [← Real.sqrt_mul hn_pos.le v]
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi]))
  have h1 : (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * v))) *
      Real.exp (-((t : ℝ) - (n : ℝ) * (δ : ℝ)) ^ 2 / (2 * ((n : ℝ) * v))) ≤
      (1 / Real.sqrt v) / Real.sqrt (n : ℝ) := by
    refine (( by simpa using mul_le_mul_of_nonneg_left hexp_le (by positivity) :
      _ ≤ 1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * v))).trans
      (one_div_le_one_div_of_le (by positivity) h2pi)).trans_eq (by rw [div_div, mul_comm])
  have h2 : 10000 / ((n : ℝ) * v) ≤ (10000 / v) / Real.sqrt (n : ℝ) := by
    rw [div_div, mul_comm v (Real.sqrt (n : ℝ))]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right ?_ hv_pos.le)
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  linarith [hle, h1, h2, add_div (1 / Real.sqrt v) (10000 / v) (Real.sqrt (n : ℝ))]
private lemma sum_range_half_pow_le_two (N : ℕ) : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hid : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hid N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
private lemma two_rpow_neg_natCast (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2 : ℝ) ^ k := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
private lemma sum_filter_le_two_rpow_sub_le_two (n : ℕ) (a : ℝ) :
    (∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ a),
      (2 : ℝ) ^ ((t : ℝ) - a)) ≤ 2 := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [Finset.filter_eq_empty_iff.mpr fun t _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) t],
      Finset.sum_empty]; norm_num
  · let m : ℕ := ⌊a⌋₊
    have hsub : (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ a) ⊆
        Finset.range (m + 1) := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_floor_iff ha).mpr
        (Finset.mem_filter.mp ht).2))
    have hrefl := Finset.sum_range_reflect (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (m + 1)
    simp only [Nat.add_sub_cancel_right] at hrefl
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ Real.rpow_nonneg two_pos.le _).trans ((Finset.sum_le_sum fun t ht ↦ ?_).trans
      (hrefl.trans_le (sum_range_half_pow_le_two (m + 1))))
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hexp : (t : ℝ) - a ≤ -((m - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub htm]; linarith [Nat.floor_le ha]
    exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr hexp).trans_eq (two_rpow_neg_natCast (m - t))
private lemma sum_Ico_two_rpow_div_le_two (n : ℕ) (a : ℝ) :
    (∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1), (2 : ℝ) ^ a / (2 : ℝ) ^ t) ≤ 2 := by
  let m1 : ℕ := ⌊a⌋₊ + 1
  have ha_le : a ≤ (m1 : ℝ) := by
    dsimp only [m1]; push_cast
    rcases lt_or_ge a 0 with ha | ha
    · linarith [Nat.cast_nonneg (α := ℝ) ⌊a⌋₊]
    · exact (Nat.lt_floor_add_one a).le
  change (∑ t ∈ Finset.Ico m1 (n + 1), (2 : ℝ) ^ a / (2 : ℝ) ^ t) ≤ 2
  refine (Finset.sum_le_sum (g := fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t - m1)) fun t ht ↦ ?_).trans ?_
  · have htm : m1 ≤ t := (Finset.mem_Ico.mp ht).1
    rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_sub two_pos]
    have hexp : a - (t : ℝ) ≤ -((t - m1 : ℕ) : ℝ) := by rw [Nat.cast_sub htm]; linarith
    exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr hexp).trans_eq
      (two_rpow_neg_natCast (t - m1))
  · rw [Finset.sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left]
    exact sum_range_half_pow_le_two (n + 1 - m1)
private lemma ppvUpperBound_sub_tail_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ppvUpperBound δ n r -
        ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)),
          binomialPMF n δ t ≤
      2 * (1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))) /
        Real.sqrt (n : ℝ) := by
  classical
  set Mδ : ℝ := 1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))
  set step : ℝ := Mδ / Real.sqrt (n : ℝ)
  have hMδ_nn : 0 ≤ Mδ := by
    have : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1); dsimp only [Mδ]; positivity
  have hstep_nn : 0 ≤ step := div_nonneg hMδ_nn (Real.sqrt_nonneg _)
  set a : ℝ := (n : ℝ) * (1 - r)
  let Sgt : Finset ℕ := (Finset.range (n + 1)).filter (fun t : ℕ ↦ a < (t : ℝ))
  let Sle : Finset ℕ := (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ a)
  let tail : ℝ := ∑ t ∈ Sgt, binomialPMF n δ t
  have hupp_eq : ppvUpperBound δ n r =
      tail + ∑ t ∈ Sle, binomialPMF n δ t * (2 : ℝ) ^ ((t : ℝ) - a) := by
    rw [ppvUpperBound_eq_sum_binomialPMF, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1)) (fun t : ℕ ↦ a < (t : ℝ))]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [max_eq_right (sub_neg.mpr (Finset.mem_filter.mp ht).2).le, neg_zero, Real.rpow_zero,
        mul_one]
    · refine Finset.sum_congr (by ext t; simp [Sle, not_lt]) fun t ht ↦ ?_
      rw [max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp ht).2), neg_sub]
  have hupp_le : ppvUpperBound δ n r - tail ≤ 2 * step := by
    rw [hupp_eq, add_sub_cancel_left]
    refine ((Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_right (binomialPMF_le_div_sqrt hδ0 hδ1 hn t)
        (Real.rpow_nonneg two_pos.le _)).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_filter_le_two_rpow_sub_le_two n a) hstep_nn).trans_eq
        (by ring))
  exact hupp_le.trans_eq (by dsimp only [step]; ring)
private lemma abs_becOptAvgErrProb_sub_tail_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    |becOptAvgErrProb δ n r -
        ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)),
          binomialPMF n δ t| ≤
      3 * (1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))) /
        Real.sqrt (n : ℝ) := by
  classical
  set Mδ : ℝ := 1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))
  set step : ℝ := Mδ / Real.sqrt (n : ℝ)
  have hMδ_nn : 0 ≤ Mδ := by
    have : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1); dsimp only [Mδ]; positivity
  have hstep_nn : 0 ≤ step := div_nonneg hMδ_nn (Real.sqrt_nonneg _); set a : ℝ := (n : ℝ) * (1 - r)
  let Sgt : Finset ℕ := (Finset.range (n + 1)).filter (fun t : ℕ ↦ a < (t : ℝ))
  let tail : ℝ := ∑ t ∈ Sgt, binomialPMF n δ t
  have hupp_le : ppvUpperBound δ n r - tail ≤ 2 * step :=
    (ppvUpperBound_sub_tail_le hδ0 hδ1 hn r).trans_eq (by dsimp only [step]; ring)
  have hIco_sub : Finset.Ico (⌊a⌋₊ + 1) (n + 1) ⊆ Sgt := fun t ht ↦ by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨(Finset.mem_Ico.mp ht).2, ?_⟩
    have h2 : a < ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      rcases lt_or_ge a 0 with ha | ha
      · linarith [Nat.cast_nonneg (α := ℝ) ⌊a⌋₊]
      · exact Nat.lt_floor_add_one a
    exact h2.trans_le (by exact_mod_cast (Finset.mem_Ico.mp ht).1)
  have hsdiff_sub : Sgt \ Finset.Ico (⌊a⌋₊ + 1) (n + 1) ⊆ {0} := fun t ht ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, not_and_or,
      not_le] at ht
    rcases ht.2 with hlt | hge
    · have ht_le : t ≤ ⌊a⌋₊ := Nat.lt_succ_iff.mp hlt
      have ha_neg : a < 0 := by
        by_contra hnn; push Not at hnn; linarith [(Nat.le_floor_iff hnn).mp ht_le, ht.1.2]
      rw [Nat.floor_eq_zero.mpr (by linarith), Nat.le_zero] at ht_le
      exact Finset.mem_singleton.mpr ht_le
    · omega
  have htail_sdiff : tail - ∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1), binomialPMF n δ t ≤ step := by
    rw [← Finset.sum_sdiff_eq_sub hIco_sub]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub
      fun t _ _ ↦ binomialPMF_nonneg n δ t).trans_eq (Finset.sum_singleton _ _)).trans
      (binomialPMF_le_div_sqrt hδ0 hδ1 hn 0)
  have hlow_ge : tail - ppvLowerBound δ n r ≤ 3 * step := by
    rw [ppvLowerBound_eq_sum_binomialPMF]
    have hsplit : (∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1),
        binomialPMF n δ t * (1 - (2 : ℝ) ^ a / (2 : ℝ) ^ t)) =
        (∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1), binomialPMF n δ t) -
          ∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1), binomialPMF n δ t * ((2 : ℝ) ^ a / (2 : ℝ) ^ t) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpen : (∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1),
        binomialPMF n δ t * ((2 : ℝ) ^ a / (2 : ℝ) ^ t)) ≤ 2 * step :=
      ((Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
        (binomialPMF_le_div_sqrt hδ0 hδ1 hn t) (by positivity)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_Ico_two_rpow_div_le_two n a) hstep_nn).trans_eq (by ring))
    change tail - ∑ t ∈ Finset.Ico (⌊a⌋₊ + 1) (n + 1),
      binomialPMF n δ t * (1 - (2 : ℝ) ^ a / (2 : ℝ) ^ t) ≤ _
    rw [hsplit]; linarith only [htail_sdiff, hpen]
  have h1 := becOptAvgErrProb_le_ppvUpperBound δ n r
  have h2 := ppvLowerBound_le_becOptAvgErrProb δ n r
  have habs : |becOptAvgErrProb δ n r - tail| ≤ 3 * step := by
    rw [abs_le]; constructor <;> linarith only [h1, h2, hupp_le, hlow_ge, hstep_nn]
  exact habs.trans_eq (by dsimp only [step]; ring)
private lemma exists_abs_binomial_tail_sub_gaussianQ_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    ∃ B > 0, ∀ (n : ℕ), 1 ≤ n → ∀ r : ℝ,
      |(∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)),
          binomialPMF n δ t) -
        gaussianQ (Real.sqrt ((n : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) * (1 - (δ : ℝ) - r))| ≤
        B / Real.sqrt (n : ℝ) := by
  let ρ : Measure ℕ := Ber((1 : ℕ), 0, δ)
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Y : ℕ → (ℕ → ℕ) → ℕ := fun j ω ↦ ω j; let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hlaw_Y (j : ℕ) : HasLaw (Y j) ρ P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j).hasLaw
  have hlaw_X (j : ℕ) : HasLaw (X j) Ber((1 : ℝ), 0, δ) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure δ).comp (hlaw_Y j)
  have hind_Y : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (k : ℕ) ↦ k) fun _ ↦ measurable_id
  have hind_X : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (k : ℕ) ↦ (k : ℝ))
      fun _ ↦ Measurable.of_discrete
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hlaw_X j).aemeasurable, (hlaw_X 0).aemeasurable,
      (hlaw_X j).map_eq.trans (hlaw_X 0).map_eq.symm⟩
  have hint3_map : Integrable (fun u : ℝ ↦ |u| ^ 3) (P.map (X 0)) := by
    rw [(hlaw_X 0).map_eq]; exact integrable_bernoulliMeasure (1 : ℝ) 0 δ (fun u : ℝ ↦ |u| ^ 3)
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hlaw_X 0).aemeasurable).mp hint3_map
  have hmean0 : P[X 0] = (δ : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_X 0)
  have hvar0 : Var[X 0; P] = (δ : ℝ) * (1 - (δ : ℝ)) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_X 0)
  set v : ℝ := (δ : ℝ) * (1 - (δ : ℝ)); have hv_pos : 0 < v := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hvar_pos : 0 < Var[X 0; P] := by rw [hvar0]; exact hv_pos
  let B : ℝ := 27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / (√Var[X 0; P]) ^ 3 + 1
  have hB_pos : 0 < B := by
    have h1 : 0 ≤ ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    have h2 : 0 < √Var[X 0; P] := Real.sqrt_pos.mpr hvar_pos; dsimp only [B]; positivity
  refine ⟨B, hB_pos, fun n hn r ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind_X hident hint3 hvar_pos hn
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) := by
    refine ⟨2, ?_⟩; rintro _ ⟨x, rfl⟩
    let E_x : Set (ℕ → ℕ) :=
      {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x}
    rw [abs_le]
    constructor <;>
      linarith [measureReal_nonneg (μ := P) (s := E_x), measureReal_le_one (μ := P) (s := E_x),
        cdf_nonneg (gaussianReal 0 1) x, cdf_le_one (gaussianReal 0 1) x]
  let u : ℝ := Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r)
  have hpt : |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ u} - cdf (gaussianReal 0 1) u| ≤
      B / Real.sqrt (n : ℝ) := by
    refine (le_csSup hbdd (Set.mem_range_self u)).trans (hbe.trans ?_)
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by dsimp only [B]; linarith) (Real.sqrt_nonneg _)
  have hsum_law : HasLaw (fun ω : ℕ → ℕ ↦ ∑ i : Fin n, Y i.1 ω) Bin(n, δ) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        (hind_Y.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw_Y i.1)
  have hset_eq : {ω : ℕ → ℕ | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ u} =
      {ω : ℕ → ℕ | (((∑ i : Fin n, Y i.1 ω : ℕ) : ℝ) ≤ (n : ℝ) * (1 - r))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (Y j ω : ℝ)),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hmean0]
    rw [inv_mul_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hvar_pos) (Real.sqrt_pos.mpr hn_pos))]
    have hscale : √Var[X 0; P] * √(n : ℝ) * u = (n : ℝ) * (1 - r) - (n : ℝ) * (δ : ℝ) := by
      dsimp only [u]; rw [hvar0, Real.sqrt_div hn_pos.le]
      have hv_sq : √v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc √v * √(n : ℝ) * (√(n : ℝ) / √v * (1 - (δ : ℝ) - r))
          = (√v / √v) * (√(n : ℝ) * √(n : ℝ)) * (1 - (δ : ℝ) - r) := by ring
        _ = (n : ℝ) * (1 - r) - (n : ℝ) * (δ : ℝ) := by rw [div_self hv_sq, hn_sq]; ring
    rw [hscale]; exact sub_le_iff_le_add.trans (by constructor <;> intro h <;> linarith)
  have hP_eq : P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ u} =
      ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ (n : ℝ) * (1 - r)),
        binomialPMF n δ t := by
    rw [hset_eq]; exact (hsum_law.measureReal_eq
      (p := fun t : ℕ ↦ (t : ℝ) ≤ (n : ℝ) * (1 - r)) MeasurableSet.of_discrete).trans
      (binomial_real_setOf_eq_sum_filter n δ (fun t : ℕ ↦ (t : ℝ) ≤ (n : ℝ) * (1 - r)))
  have htail_compl : (∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)),
      binomialPMF n δ t) =
      1 - ∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ (n : ℝ) * (1 - r)),
        binomialPMF n δ t := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
      (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)) (binomialPMF n δ)
    rw [sum_range_binomialPMF] at hpart
    have hnot : (Finset.range (n + 1)).filter (fun t : ℕ ↦ ¬(n : ℝ) * (1 - r) < (t : ℝ)) =
        (Finset.range (n + 1)).filter (fun t : ℕ ↦ (t : ℝ) ≤ (n : ℝ) * (1 - r)) := by
      ext t; simp [not_lt]
    rw [hnot] at hpart; linarith
  rw [htail_compl, ← hP_eq, gaussianQ_eq_one_sub_cdf u,
    show (1 - P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ u}) - (1 - cdf (gaussianReal 0 1) u) =
      -(P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ u} - cdf (gaussianReal 0 1) u) by ring, abs_neg]
  exact hpt

/-- **Normal approximation to the optimal finite-blocklength BEC block error probability**: for any
erasure probability $\delta \in (0, 1)$, there exists a constant $K > 0$ such that for all
blocklengths $n \ge 1$ and all rates $r \in \mathbb{R}$,
$|\epsilon_{\mathrm{av}}(\delta, n, r) - Q(\sqrt{n / (\delta(1 - \delta))}\,(1 - \delta - r))| \le
K / \sqrt{n}$. -/
theorem exists_abs_becOptAvgErrProb_sub_gaussianQ_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    ∃ K > 0, ∀ (n : ℕ), 1 ≤ n → ∀ r : ℝ,
      |becOptAvgErrProb δ n r -
        gaussianQ (Real.sqrt ((n : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) * (1 - (δ : ℝ) - r))| ≤
        K / Real.sqrt (n : ℝ) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_binomial_tail_sub_gaussianQ_le hδ0 hδ1
  let Mδ : ℝ := 1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))
  have hMδ_pos : 0 < Mδ := by
    have : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1); dsimp only [Mδ]; positivity
  refine ⟨3 * Mδ + B, by positivity, fun n hn r ↦ ?_⟩
  have htri := abs_sub_le (becOptAvgErrProb δ n r)
    (∑ t ∈ (Finset.range (n + 1)).filter (fun t : ℕ ↦ (n : ℝ) * (1 - r) < (t : ℝ)),
      binomialPMF n δ t)
    (gaussianQ (Real.sqrt ((n : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) * (1 - (δ : ℝ) - r)))
  exact htri.trans ((add_le_add (abs_becOptAvgErrProb_sub_tail_le hδ0 hδ1 hn r)
    (hB n hn r)).trans_eq (add_div _ _ _).symm)
private lemma exists_ppvUpperBound_le_gaussianQ_add {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) :
    ∃ K > 0, ∀ (n : ℕ), 1 ≤ n → ∀ r : ℝ,
      ppvUpperBound δ n r ≤
        gaussianQ (Real.sqrt ((n : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) * (1 - (δ : ℝ) - r)) +
        K / Real.sqrt (n : ℝ) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_binomial_tail_sub_gaussianQ_le hδ0 hδ1
  let Mδ : ℝ := 1 / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) + 10000 / ((δ : ℝ) * (1 - (δ : ℝ)))
  have hMδ_pos : 0 < Mδ := by
    have : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1); dsimp only [Mδ]; positivity
  refine ⟨2 * Mδ + B, by positivity, fun n hn r ↦ ?_⟩
  have h1 := ppvUpperBound_sub_tail_le hδ0 hδ1 hn r
  have h2 := (abs_le.mp (hB n hn r)).2
  have hadd : 2 * Mδ / Real.sqrt (n : ℝ) + B / Real.sqrt (n : ℝ) =
      (2 * Mδ + B) / Real.sqrt (n : ℝ) := (add_div _ _ _).symm
  dsimp only [Mδ] at hadd; linarith only [h1, h2, hadd]
private lemma gaussianQ_add_sub_bounds (q₀ : ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|q₀| + 1) ^ 2 / 2)
    gaussianQ (q₀ + Δ) ≤ gaussianQ q₀ - c₀ * Δ ∧ gaussianQ q₀ + c₀ * Δ ≤ gaussianQ (q₀ - Δ) := by
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|q₀| + 1) ^ 2 / 2)
  let f : ℝ → ℝ := fun x ↦ gaussianQ x + c₀ * x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-gaussianPDFReal 0 1 x + c₀) x := fun x ↦
    (hasDerivAt_gaussianQ x).add ((hasDerivAt_id x).const_mul c₀ |>.congr_deriv (mul_one c₀))
  have hf_anti : AntitoneOn f (Set.Icc (q₀ - 1) (q₀ + 1)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (q₀ - 1) (q₀ + 1))
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_abs : |x| ≤ |q₀| + 1 := by
      have h1 := abs_add_le (x - q₀) q₀; rw [sub_add_cancel] at h1
      have h2 : |x - q₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩; linarith
    have hx_sq : -(|q₀| + 1) ^ 2 / 2 ≤ -x ^ 2 / 2 := by
      have hsq : |x| ^ 2 ≤ (|q₀| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
      rw [sq_abs] at hsq; linarith
    have hc_le : c₀ ≤ gaussianPDFReal 0 1 x := by
      dsimp only [c₀]
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_sq) (by positivity)
    linarith only [hc_le]
  have hq_mem : q₀ ∈ Set.Icc (q₀ - 1) (q₀ + 1) := ⟨by linarith, by linarith⟩
  have h1 := hf_anti hq_mem ⟨by linarith, by linarith⟩ (by linarith : q₀ ≤ q₀ + Δ)
  have h2 := hf_anti ⟨by linarith, by linarith⟩ hq_mem (by linarith : q₀ - Δ ≤ q₀)
  dsimp only [f] at h1 h2; constructor <;> linarith only [h1, h2]
private lemma optimalAvgRate_bddAbove_and_bounds (δ : unitInterval) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Rmax : ℝ := 1 - Real.logb 2 (1 - ε)
    0 ∈ {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε} ∧
      (∀ r ∈ {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε}, r ≤ Rmax) ∧
      BddAbove {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε} ∧
      0 ≤ optimalAvgRate δ n ε ∧ optimalAvgRate δ n ε ≤ Rmax := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε}
  let Rmax : ℝ := 1 - Real.logb 2 (1 - ε)
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨le_rfl, (becOptAvgErrProb_eq_zero_of_nonpos δ n le_rfl).trans_le hε0.le⟩
  have hle_Rmax : ∀ r ∈ S, r ≤ Rmax := fun r hr ↦ by
    have h1 := (one_sub_two_rpow_le_becOptAvgErrProb δ n r).trans hr.2
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hlog := (Real.logb_le_iff_le_rpow one_lt_two h1ε_pos).mpr (by linarith)
    have hlog_neg : Real.logb 2 (1 - ε) ≤ 0 := Real.logb_nonpos one_lt_two h1ε_pos.le (by linarith)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv := le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * Real.logb 2 (1 - ε) ≤
      (n : ℝ) * (1 - r)) (Nat.cast_pos.mpr hn)
    dsimp only [Rmax]; linarith only [hdiv]
  have hbdd : BddAbove S := ⟨Rmax, hle_Rmax⟩
  refine ⟨h0_mem, hle_Rmax, hbdd, ?_, ?_⟩
  · rw [optimalAvgRate_def]; exact le_csSup hbdd h0_mem
  · rw [optimalAvgRate_def]; exact csSup_le ⟨0, h0_mem⟩ hle_Rmax

/-- The maximum-error optimal rate `optimalRate δ n ε` never exceeds the average-error optimal
rate `optimalAvgRate δ n ε` for `1 ≤ n` and `ε ∈ (0, 1)`. -/
theorem optimalRate_le_optimalAvgRate (δ : unitInterval) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    optimalRate δ n ε ≤ optimalAvgRate δ n ε := by
  obtain ⟨_, _, hbdd_avg, _, _⟩ := optimalAvgRate_bddAbove_and_bounds δ hn hε0 hε1
  have h0_max : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} :=
    ⟨le_rfl, (becOptMaxErrProb_eq_zero_of_nonpos δ n le_rfl).trans_le hε0.le⟩
  have hsub : {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} ⊆
      {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε} :=
    fun r hr ↦ ⟨hr.1, (becOptAvgErrProb_le_becOptMaxErrProb δ n r).trans hr.2⟩
  rw [optimalRate_def, optimalAvgRate_def]
  exact csSup_le_csSup hbdd_avg ⟨0, h0_max⟩ hsub

/-- **Polyanskiy–Poor–Verdú second-order normal approximation (average block error)**: for any
erasure probability $\delta \in (0, 1)$ and target average error probability
$\epsilon \in (0, 1)$, there exists $C > 0$ such that for all $n \ge 1$,
$|r_{\mathrm{av}}^*(\delta, n, \epsilon) - ((1 - \delta) - \sqrt{\delta(1 - \delta) / n}\,
Q^{-1}(\epsilon))| \le C / n$. -/
theorem exists_abs_optimalAvgRate_sub_normalApproxRate_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |optimalAvgRate δ n ε - normalApproxRate δ n ε| ≤ C / (n : ℝ) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_abs_becOptAvgErrProb_sub_gaussianQ_le hδ0 hδ1
  set v : ℝ := (δ : ℝ) * (1 - (δ : ℝ)); set sd : ℝ := Real.sqrt v
  have hv_pos : 0 < v := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos; set q₀ : ℝ := gaussianQInv ε
  have hQq₀ : gaussianQ q₀ = ε := gaussianQ_gaussianQInv ⟨hε0, hε1⟩
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|q₀| + 1) ^ 2 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set Rmax : ℝ := 1 - Real.logb 2 (1 - ε)
  have hRmax_pos : 0 < Rmax := by
    have hlog_neg : Real.logb 2 (1 - ε) ≤ 0 :=
      Real.logb_nonpos one_lt_two (sub_pos.mpr hε1).le (by linarith)
    dsimp only [Rmax]; linarith only [hlog_neg]
  set s₀ : ℝ := max (K / c₀) ((sd * |q₀| + sd * K / c₀) / (1 - (δ : ℝ))) + 1
  have hs₀_le1 : K / c₀ ≤ s₀ := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hs₀_le2 : (sd * |q₀| + sd * K / c₀) / (1 - (δ : ℝ)) ≤ s₀ :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (div_pos hK_pos hc₀_pos) hs₀_le1
  let C : ℝ := max (sd * K / c₀) (s₀ ^ 2 * (Rmax + 1 + sd * |q₀|)) + 1
  have hC_le1 : sd * K / c₀ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC_le2 : s₀ ^ 2 * (Rmax + 1 + sd * |q₀|) ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, lt_of_lt_of_le (by positivity) hC_le1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  obtain ⟨h0_mem, _, hbdd, hopt_nn, hopt_le⟩ := optimalAvgRate_bddAbove_and_bounds δ hn hε0 hε1
  rcases lt_or_ge (Real.sqrt (n : ℝ)) s₀ with hsmall | hlarge
  · have hn_lt : (n : ℝ) ≤ s₀ ^ 2 := by
      rw [← hsqn_sq]; exact pow_le_pow_left₀ hsqn_pos.le hsmall.le 2
    have hnorm_abs : |normalApproxRate δ n ε| ≤ 1 + sd * |q₀| := by
      rw [normalApproxRate_def, Real.sqrt_div hv_pos.le]
      have h1 : |1 - (δ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hδ0, hδ1], by linarith [hδ0, hδ1]⟩
      have h2 : |sd / Real.sqrt (n : ℝ) * q₀| ≤ sd * |q₀| := by
        rw [abs_mul, abs_of_pos (div_pos hsd_pos hsqn_pos)]; exact mul_le_mul_of_nonneg_right
          (div_le_self hsd_pos.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn))) (abs_nonneg q₀)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hdiff_le : |optimalAvgRate δ n ε - normalApproxRate δ n ε| ≤ Rmax + 1 + sd * |q₀| := by
      have hopt_abs : |optimalAvgRate δ n ε| ≤ Rmax := by rw [abs_of_nonneg hopt_nn]; exact hopt_le
      have htri := abs_sub (optimalAvgRate δ n ε) (normalApproxRate δ n ε)
      linarith only [hopt_abs, hnorm_abs, htri]
    rw [le_div_iff₀ hn_pos]
    have hprod_le : |optimalAvgRate δ n ε - normalApproxRate δ n ε| * (n : ℝ) ≤
        s₀ ^ 2 * (Rmax + 1 + sd * |q₀|) := by
      rw [mul_comm (s₀ ^ 2)]; exact mul_le_mul hdiff_le hn_lt hn_pos.le (by positivity)
    exact hprod_le.trans hC_le2
  · set Δ : ℝ := (K / c₀) / Real.sqrt (n : ℝ)
    have hΔ0 : 0 ≤ Δ := by positivity
    have hΔ1 : Δ ≤ 1 := (div_le_one hsqn_pos).mpr (hs₀_le1.trans hlarge)
    obtain ⟨hQ_add, hQ_sub⟩ := gaussianQ_add_sub_bounds q₀ hΔ0 hΔ1; rw [hQq₀] at hQ_add hQ_sub
    have hcΔ : c₀ * Δ = K / Real.sqrt (n : ℝ) := by
      dsimp only [Δ]; field_simp [hc₀_pos.ne', hsqn_pos.ne']
    rw [hcΔ] at hQ_add hQ_sub; let r_low : ℝ := normalApproxRate δ n ε - (sd * K / c₀) / (n : ℝ)
    let r_high : ℝ := normalApproxRate δ n ε + (sd * K / c₀) / (n : ℝ)
    have hr_low_nn : 0 ≤ r_low := by
      dsimp only [r_low]; rw [normalApproxRate_def, Real.sqrt_div hv_pos.le]
      have hs_bound := (div_le_iff₀ (sub_pos.mpr hδ1)).mp (hs₀_le2.trans hlarge)
      have hdiv_sq : (sd * K / c₀) / (n : ℝ) ≤ (sd * K / c₀) / Real.sqrt (n : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hsqn_pos ?_
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              le_mul_of_one_le_right hsqn_pos.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hq_le : sd / Real.sqrt (n : ℝ) * q₀ ≤ (sd * |q₀|) / Real.sqrt (n : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self q₀) hsd_pos.le) hsqn_pos.le
      have hsum_le : (sd * |q₀|) / Real.sqrt (n : ℝ) + (sd * K / c₀) / Real.sqrt (n : ℝ) ≤
          1 - (δ : ℝ) := by rw [← add_div, div_le_iff₀ hsqn_pos]; linarith only [hs_bound]
      linarith only [hdiv_sq, hq_le, hsum_le]
    have hu_low : Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r_low) = q₀ + Δ := by
      dsimp only [r_low, Δ]; rw [normalApproxRate_def, Real.sqrt_div hv_pos.le,
        Real.sqrt_div hn_pos.le]
      change (Real.sqrt (n : ℝ) / sd) *
        (1 - (δ : ℝ) - (1 - (δ : ℝ) - sd / Real.sqrt (n : ℝ) * q₀ - (sd * K / c₀) / (n : ℝ))) =
        q₀ + K / c₀ / Real.sqrt (n : ℝ)
      field_simp [hsd_pos.ne', hsqn_pos.ne', hc₀_pos.ne', hn_pos.ne']
      linear_combination (sd * K) * hsqn_sq
    have hr_low_mem : r_low ∈ {r : ℝ | 0 ≤ r ∧ becOptAvgErrProb δ n r ≤ ε} := by
      refine ⟨hr_low_nn, ?_⟩
      have happrox := sub_le_iff_le_add.mp (abs_le.mp (hK n hn r_low)).2
      rw [hu_low] at happrox; linarith only [hQ_add, happrox]
    have hlow_le_opt : r_low ≤ optimalAvgRate δ n ε := by
      rw [optimalAvgRate_def]; exact le_csSup hbdd hr_low_mem
    have hu_high : Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r_high) = q₀ - Δ := by
      dsimp only [r_high, Δ]; rw [normalApproxRate_def, Real.sqrt_div hv_pos.le,
        Real.sqrt_div hn_pos.le]
      change (Real.sqrt (n : ℝ) / sd) *
        (1 - (δ : ℝ) - (1 - (δ : ℝ) - sd / Real.sqrt (n : ℝ) * q₀ + (sd * K / c₀) / (n : ℝ))) =
        q₀ - K / c₀ / Real.sqrt (n : ℝ)
      field_simp [hsd_pos.ne', hsqn_pos.ne', hc₀_pos.ne', hn_pos.ne']
      linear_combination (-(sd * K)) * hsqn_sq
    have hopt_le_high : optimalAvgRate δ n ε ≤ r_high := by
      rw [optimalAvgRate_def]
      refine csSup_le ⟨0, h0_mem⟩ fun r hr ↦ ?_
      by_contra hgt; push Not at hgt
      have hu_lt : Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r) < q₀ - Δ := by
        rw [← hu_high]; exact mul_lt_mul_of_pos_left (by linarith only [hgt])
          (Real.sqrt_pos.mpr (div_pos hn_pos hv_pos))
      have hQ_gt := strictAnti_gaussianQ hu_lt; have happrox := (abs_le.mp (hK n hn r)).1
      linarith only [hr.2, hQ_sub, hQ_gt, happrox]
    have habs : |optimalAvgRate δ n ε - normalApproxRate δ n ε| ≤ (sd * K / c₀) / (n : ℝ) := by
      rw [abs_le]; dsimp only [r_low, r_high] at hlow_le_opt hopt_le_high
      constructor <;> linarith only [hlow_le_opt, hopt_le_high]
    exact habs.trans (div_le_div_of_nonneg_right hC_le1 hn_pos.le)

/-- **Polyanskiy–Poor–Verdú second-order normal approximation to the optimal BEC coding rate
(maximum block error)**: for any erasure probability $\delta \in (0, 1)$ and target maximum block
error probability $\epsilon \in (0, 1)$, there exists $C > 0$ such that for all $n \ge 1$,
$|r^*(\delta, n, \epsilon) - ((1 - \delta) - \sqrt{\delta(1 - \delta) / n}\,Q^{-1}(\epsilon))| \le
C / n$. -/
theorem exists_abs_optimalRate_sub_normalApproxRate_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |optimalRate δ n ε - normalApproxRate δ n ε| ≤ C / (n : ℝ) := by
  obtain ⟨Cavg, hCavg_pos, hCavg⟩ :=
    exists_abs_optimalAvgRate_sub_normalApproxRate_le hδ0 hδ1 hε0 hε1
  obtain ⟨K, hK_pos, hK⟩ := exists_ppvUpperBound_le_gaussianQ_add hδ0 hδ1
  set v : ℝ := (δ : ℝ) * (1 - (δ : ℝ)); set sd : ℝ := Real.sqrt v
  have hv_pos : 0 < v := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos; set q₀ : ℝ := gaussianQInv ε
  have hQq₀ : gaussianQ q₀ = ε := gaussianQ_gaussianQInv ⟨hε0, hε1⟩
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(|q₀| + 1) ^ 2 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  set Rmax : ℝ := 1 - Real.logb 2 (1 - ε)
  have hRmax_pos : 0 < Rmax := by
    have hlog_neg : Real.logb 2 (1 - ε) ≤ 0 :=
      Real.logb_nonpos one_lt_two (sub_pos.mpr hε1).le (by linarith)
    dsimp only [Rmax]; linarith only [hlog_neg]
  set s₀ : ℝ := max (K / c₀) ((sd * |q₀| + sd * K / c₀) / (1 - (δ : ℝ))) + 1
  have hs₀_le1 : K / c₀ ≤ s₀ := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hs₀_le2 : (sd * |q₀| + sd * K / c₀) / (1 - (δ : ℝ)) ≤ s₀ :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  let C : ℝ := max (max Cavg (sd * K / c₀ + 1)) (s₀ ^ 2 * (Rmax + 1 + sd * |q₀|)) + 1
  have hC_ge_avg : Cavg ≤ C :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hC_ge_low : sd * K / c₀ + 1 ≤ C :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hC_ge_small : s₀ ^ 2 * (Rmax + 1 + sd * |q₀|) ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, lt_of_lt_of_le hCavg_pos hC_ge_avg, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  obtain ⟨_, hle_Rmax, _, _, havg_le⟩ := optimalAvgRate_bddAbove_and_bounds δ hn hε0 hε1
  have h0_max : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} :=
    ⟨le_rfl, (becOptMaxErrProb_eq_zero_of_nonpos δ n le_rfl).trans_le hε0.le⟩
  have hbdd_max : BddAbove {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} :=
    ⟨Rmax, fun r hr ↦ hle_Rmax r ⟨hr.1, (becOptAvgErrProb_le_becOptMaxErrProb δ n r).trans hr.2⟩⟩
  have hopt_nn : 0 ≤ optimalRate δ n ε := by rw [optimalRate_def]; exact le_csSup hbdd_max h0_max
  have hopt_le_avg : optimalRate δ n ε ≤ optimalAvgRate δ n ε :=
    optimalRate_le_optimalAvgRate δ hn hε0 hε1
  have hopt_le_Rmax : optimalRate δ n ε ≤ Rmax := hopt_le_avg.trans havg_le
  rcases lt_or_ge (Real.sqrt (n : ℝ)) s₀ with hsmall | hlarge
  · have hn_lt : (n : ℝ) ≤ s₀ ^ 2 := by
      rw [← hsqn_sq]; exact pow_le_pow_left₀ hsqn_pos.le hsmall.le 2
    have hnorm_abs : |normalApproxRate δ n ε| ≤ 1 + sd * |q₀| := by
      rw [normalApproxRate_def, Real.sqrt_div hv_pos.le]
      have h1 : |1 - (δ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hδ0, hδ1], by linarith [hδ0, hδ1]⟩
      have h2 : |sd / Real.sqrt (n : ℝ) * q₀| ≤ sd * |q₀| := by
        rw [abs_mul, abs_of_pos (div_pos hsd_pos hsqn_pos)]; exact mul_le_mul_of_nonneg_right
          (div_le_self hsd_pos.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn))) (abs_nonneg q₀)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hdiff_le : |optimalRate δ n ε - normalApproxRate δ n ε| ≤ Rmax + 1 + sd * |q₀| := by
      have hopt_abs : |optimalRate δ n ε| ≤ Rmax := by
        rw [abs_of_nonneg hopt_nn]; exact hopt_le_Rmax
      have htri := abs_sub (optimalRate δ n ε) (normalApproxRate δ n ε)
      linarith only [hopt_abs, hnorm_abs, htri]
    rw [le_div_iff₀ hn_pos]
    have hprod_le : |optimalRate δ n ε - normalApproxRate δ n ε| * (n : ℝ) ≤
        s₀ ^ 2 * (Rmax + 1 + sd * |q₀|) := by
      rw [mul_comm (s₀ ^ 2)]; exact mul_le_mul hdiff_le hn_lt hn_pos.le (by positivity)
    exact hprod_le.trans hC_ge_small
  · set Δ : ℝ := (K / c₀) / Real.sqrt (n : ℝ)
    have hΔ0 : 0 ≤ Δ := by positivity
    have hΔ1 : Δ ≤ 1 := (div_le_one hsqn_pos).mpr (hs₀_le1.trans hlarge)
    obtain ⟨hQ_add, _⟩ := gaussianQ_add_sub_bounds q₀ hΔ0 hΔ1; rw [hQq₀] at hQ_add
    have hcΔ : c₀ * Δ = K / Real.sqrt (n : ℝ) := by
      dsimp only [Δ]; field_simp [hc₀_pos.ne', hsqn_pos.ne']
    rw [hcΔ] at hQ_add
    let r_low : ℝ := normalApproxRate δ n ε - (sd * K / c₀) / (n : ℝ)
    have hr_low_nn : 0 ≤ r_low := by
      dsimp only [r_low]; rw [normalApproxRate_def, Real.sqrt_div hv_pos.le]
      have hs_bound := (div_le_iff₀ (sub_pos.mpr hδ1)).mp (hs₀_le2.trans hlarge)
      have hdiv_sq : (sd * K / c₀) / (n : ℝ) ≤ (sd * K / c₀) / Real.sqrt (n : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hsqn_pos ?_
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              le_mul_of_one_le_right hsqn_pos.le (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hq_le : sd / Real.sqrt (n : ℝ) * q₀ ≤ (sd * |q₀|) / Real.sqrt (n : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self q₀) hsd_pos.le) hsqn_pos.le
      have hsum_le : (sd * |q₀|) / Real.sqrt (n : ℝ) + (sd * K / c₀) / Real.sqrt (n : ℝ) ≤
          1 - (δ : ℝ) := by rw [← add_div, div_le_iff₀ hsqn_pos]; linarith only [hs_bound]
      linarith only [hdiv_sq, hq_le, hsum_le]
    let k : ℕ := ⌊(n : ℝ) * r_low⌋₊
    let r_dy : ℝ := (k : ℝ) / (n : ℝ)
    have hr_dy_le : r_dy ≤ r_low := by
      dsimp only [r_dy, k]; rw [div_le_iff₀ hn_pos]
      exact (Nat.floor_le (mul_nonneg hn_pos.le hr_low_nn)).trans_eq (mul_comm _ _)
    have hr_dy_gt : r_low - 1 / (n : ℝ) ≤ r_dy := by
      dsimp only [r_dy, k]
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * r_low)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]; linarith only [hlt]
    have hu_low : Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r_low) = q₀ + Δ := by
      dsimp only [r_low, Δ]; rw [normalApproxRate_def, Real.sqrt_div hv_pos.le,
        Real.sqrt_div hn_pos.le]
      change (Real.sqrt (n : ℝ) / sd) *
        (1 - (δ : ℝ) - (1 - (δ : ℝ) - sd / Real.sqrt (n : ℝ) * q₀ - (sd * K / c₀) / (n : ℝ))) =
        q₀ + K / c₀ / Real.sqrt (n : ℝ)
      field_simp [hsd_pos.ne', hsqn_pos.ne', hc₀_pos.ne', hn_pos.ne']
      linear_combination (sd * K) * hsqn_sq
    have hr_dy_mem : r_dy ∈ {r : ℝ | 0 ≤ r ∧ becOptMaxErrProb δ n r ≤ ε} := by
      refine ⟨by dsimp only [r_dy]; positivity, ?_⟩
      have h1 : becOptMaxErrProb δ n r_dy ≤ ppvUpperBound δ n r_dy :=
        becOptMaxErrProb_div_nat_le_ppvUpperBound δ n k hn
      have h2 := hK n hn r_dy
      have hQ_le : gaussianQ (Real.sqrt ((n : ℝ) / v) * (1 - (δ : ℝ) - r_dy)) ≤
          gaussianQ (q₀ + Δ) := by
        rw [← hu_low]
        exact strictAnti_gaussianQ.antitone (mul_le_mul_of_nonneg_left (by linarith only [hr_dy_le])
          (Real.sqrt_nonneg _))
      linarith only [h1, h2, hQ_le, hQ_add]
    have hlow_le_opt : normalApproxRate δ n ε - (sd * K / c₀ + 1) / (n : ℝ) ≤
        optimalRate δ n ε := by
      have hle_sup : r_dy ≤ optimalRate δ n ε := by
        rw [optimalRate_def]; exact le_csSup hbdd_max hr_dy_mem
      have hsub_eq : r_low - 1 / (n : ℝ) =
          normalApproxRate δ n ε - (sd * K / c₀ + 1) / (n : ℝ) := by
        dsimp only [r_low]; rw [add_div]; ring
      linarith only [hr_dy_gt, hle_sup, hsub_eq]
    have hopt_le_high : optimalRate δ n ε ≤ normalApproxRate δ n ε + Cavg / (n : ℝ) := by
      have havg_ub := (abs_le.mp (hCavg n hn)).2
      linarith only [hopt_le_avg, havg_ub]
    rw [abs_le]
    have h1 : (sd * K / c₀ + 1) / (n : ℝ) ≤ C / (n : ℝ) :=
      div_le_div_of_nonneg_right hC_ge_low hn_pos.le
    have h2 : Cavg / (n : ℝ) ≤ C / (n : ℝ) :=
      div_le_div_of_nonneg_right hC_ge_avg hn_pos.le
    constructor <;> linarith only [hlow_le_opt, hopt_le_high, h1, h2]

/-- **Second-order oracle throughput expansion**: for any erasure probability $\delta \in (0, 1)$
and effective block error probability $\epsilon_{\mathrm{eff}} \in (0, 1)$, there exists $C > 0$
such that for all horizons $T \ge 1$, the oracle throughput `oracleSuccessBits δ T εeff` is within
$C$ bits of $T(1 - \delta)(1 - \epsilon_{\mathrm{eff}}) -
\sqrt{T\delta(1 - \delta)}\,Q^{-1}(\epsilon_{\mathrm{eff}})(1 - \epsilon_{\mathrm{eff}})$. -/
theorem exists_abs_oracleSuccessBits_sub_capacityOracleBits_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {εeff : ℝ} (hε0 : 0 < εeff) (hε1 : εeff < 1) :
    ∃ C > 0, ∀ T : ℕ, 1 ≤ T →
      |oracleSuccessBits δ T εeff -
        (capacityOracleBits δ T εeff -
          Real.sqrt ((T : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) * gaussianQInv εeff * (1 - εeff))| ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_optimalRate_sub_normalApproxRate_le hδ0 hδ1 hε0 hε1
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_id : (T : ℝ) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (T : ℝ)) =
      Real.sqrt ((T : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
    calc (T : ℝ) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (T : ℝ))
        = Real.sqrt ((T : ℝ) ^ 2) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (T : ℝ)) := by
          rw [Real.sqrt_sq hT_pos.le]
      _ = Real.sqrt ((T : ℝ) ^ 2 * ((δ : ℝ) * (1 - (δ : ℝ)) / (T : ℝ))) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((T : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
          congr 1; field_simp [hT_pos.ne']
  have hid : oracleSuccessBits δ T εeff - (capacityOracleBits δ T εeff -
        Real.sqrt ((T : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) * gaussianQInv εeff * (1 - εeff)) =
      (T : ℝ) * (optimalRate δ T εeff - normalApproxRate δ T εeff) * (1 - εeff) := by
    rw [oracleSuccessBits_def, capacityOracleBits_def, normalApproxRate_def, ← hsqrt_id]; ring
  rw [hid, abs_mul, abs_mul, abs_of_pos hT_pos, abs_of_pos (sub_pos.mpr hε1)]
  calc (T : ℝ) * |optimalRate δ T εeff - normalApproxRate δ T εeff| * (1 - εeff)
      ≤ (T : ℝ) * (C / (T : ℝ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hC T hT) hT_pos.le) (by linarith)
          (sub_nonneg.mpr hε1.le) (by positivity)
    _ = C := by rw [mul_one, mul_div_cancel₀ _ hT_pos.ne']

end Papers.arxiv_2507_08599

end
