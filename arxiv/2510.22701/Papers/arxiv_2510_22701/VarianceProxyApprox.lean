module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.VarianceProxyResampling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.HasLaw
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Variance Proxy Approximation for Bulk Martingale Differences

Sharp linear, pointwise-quadratic, indicator-quadratic, and $L^1$-integrated variance-proxy
approximations for the bulk martingale differences
$\widehat{\Delta}_{n,k} = \mathbb{E}[W_{n,2} - W_{n,2}^k \mid \mathcal{F}_k]$ on the
concentration event $\mathcal{A}_{n,k}$, proved under standard Lean axioms (`arXiv:2510.22701v2`).
See `Papers/arxiv_2510_22701/VarianceProxyResampling.lean` for the uncentered companion
$\widetilde{V}_{n,k}$ and resampling decomposition, and
`Papers/arxiv_2510_22701/VarianceProxyCounterexample.lean` for the sharpness result showing why
the additive $\mathbb{E} V_{n,k}$ error term is needed.

## Main declarations

* `Papers.arxiv_2510_22701.exists_tendsto_zero_abs_martingaleDiff_sub_le`: sharp linear
  approximation $|\widehat{\Delta}_{n,k} - (\Xi_k / d)(X_k - \mathbb{E} X_k)| \le \varepsilon_n
  (\Xi_k / d)(X_k + \mathbb{E} X_k)$ on $\mathcal{A}_{n,k}$ with $\varepsilon_n \to 0$.
* `Papers.arxiv_2510_22701.exists_tendsto_zero_martingaleDiff_sq_approx`: sharp pointwise
  quadratic approximation $|\widehat{\Delta}_{n,k}^2 - V_{n,k}| \le \varepsilon_n
  \widetilde{V}_{n,k}$ on $\mathcal{A}_{n,k}$.
* `Papers.arxiv_2510_22701.exists_tendsto_zero_martingaleDiff_sq_indicator_approx`: global
  indicator-weighted quadratic bound $|\mathbf{1}[\mathcal{A}_{n,k}]\widehat{\Delta}_{n,k}^2 -
  \mathbf{1}[\mathcal{A}_{n,k}] V_{n,k}| \le \varepsilon_n \widetilde{V}_{n,k}$.
* `exists_tendsto_zero_abs_integral_indicator_martingaleDiff_sq_sub_le`: $L^1$-integrated
  approximation $|\mathbb{E}[\mathbf{1}[\mathcal{A}_{n,k}]\widehat{\Delta}_{n,k}^2] -
  \mathbb{E}[\mathbf{1}[\mathcal{A}_{n,k}] V_{n,k}]| \le \varepsilon_n \mathbb{E} V_{n,k}$.
* `Papers.arxiv_2510_22701.varianceProxyAux_le_three_mul_add_integral`,
  `Papers.arxiv_2510_22701.exists_tendsto_zero_indicator_martingaleDiff_sq_sub_le`: pointwise
  domination $\widetilde{V}_{n,k} \le 3 (V_{n,k} + \mathbb{E} V_{n,k})$ and literal
  Proposition 3.3 (`\label{Ldel}`, equation `\label{Du}`):
  $\mathbf{1}[\mathcal{A}_{n,k}] |\widehat{\Delta}_{n,k}^2 - V_{n,k}| \le \varepsilon_n
  (V_{n,k} + \mathbb{E} V_{n,k})$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: Proposition 3.3 (`\label{Ldel}`, equation `\label{Du}`).
* Section 7: proof of Proposition 3.3 (equations `\label{d1}`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Good-Event Concentration and Difference-Quotient Tail Integrals -/

private lemma exists_seq_tendsto_zero_of_forall_pos {P : ℕ → ℝ → Prop}
    (hev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, P n ε) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, P n (δ n) := by
  classical
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter fun m ↦ P n (1 / ((m : ℝ) + 1))
  let δ : ℕ → ℝ := fun n ↦ if h : (S n).Nonempty then 1 / (((S n).max' h : ℝ) + 1) else 1
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by dsimp [δ]; split_ifs <;> positivity
  refine ⟨δ, hδ_nn, tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    lt_of_lt_of_le ha (hδ_nn n), fun b hb ↦ ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt (1 / b)
    have hm_lt : 1 / ((m : ℝ) + 1) < b :=
      (one_div_lt (by positivity) hb).mpr (by linarith)
    filter_upwards [hev (1 / ((m : ℝ) + 1)) (by positivity), eventually_ge_atTop m] with n hP hnm
    have hmem : m ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
    have hne : (S n).Nonempty := ⟨m, hmem⟩
    have hle : (m : ℝ) + 1 ≤ ((S n).max' hne : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Finset.le_max' (S n) m hmem) 1
    rw [show δ n = 1 / (((S n).max' hne : ℝ) + 1) by simp [δ, hne]]
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hm_lt
  · filter_upwards [hev 1 one_pos] with n hP1
    have hmem0 : 0 ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩
    have hne : (S n).Nonempty := ⟨0, hmem0⟩
    rw [show δ n = 1 / (((S n).max' hne : ℝ) + 1) by simp [δ, hne]]
    exact (Finset.mem_filter.mp (Finset.max'_mem (S n) hne)).2

private def goodTailEvent (n κ : ℕ) : Set (ExpResampleSample n) :=
  {z | ∀ j ∈ Finset.Icc 1 (bulkCutoff n κ), |expMatchedCost j z - expMean n j| ≤ concRadius n κ j}

private def goodResampleEvent (n κ k : ℕ) : Set (ExpResampleSample n) :=
  goodTailEvent n κ ∩ {z | expStepCopy k z ≤ 14 * Real.log (n : ℝ) * expStepMean n k}

private lemma measurableSet_goodResampleEvent (n κ k : ℕ) :
    MeasurableSet (goodResampleEvent n κ k) := by
  have h1 : goodTailEvent n κ = ⋂ j ∈ Finset.Icc 1 (bulkCutoff n κ),
      {z | |expMatchedCost j z - expMean n j| ≤ concRadius n κ j} := by
    ext z; simp [goodTailEvent]
  rw [goodResampleEvent, h1]
  exact (Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_Iic.preimage (((measurable_expMatchedCost j).sub measurable_const).norm)).inter
      (measurableSet_Iic.preimage (measurable_expStepCopy k))

private lemma integral_compl_goodResampleEvent_le :
    ∃ C > 0, ∀ {n κ k : ℕ}, 4 ≤ n → 1 ≤ κ → 1 ≤ k → k ≤ bulkCutoff n κ →
      (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ) → 10 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 7) →
      ∫ z, (goodResampleEvent n κ k)ᶜ.indicator (fun z' ↦ 5 + expStepCopy k z') z
        ∂expResampleMeasure n ≤ C / (n : ℝ) ^ 6 := by
  obtain ⟨C₀, hC₀_pos, h_abs⟩ := measureReal_abs_expMatchedCost_sub_ge_le
  refine ⟨6 * C₀ + 8, by positivity, fun {n κ k} hn4 hκ1 hk1 hkm hlog4 hlog10 ↦ ?_⟩
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hexp14 : Real.exp (-14 * Real.log (n : ℝ)) = ((n : ℝ) ^ 14)⁻¹ := by
    rw [show -14 * Real.log (n : ℝ) = -((14 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  have hκ_exp : Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) ≤ ((n : ℝ) ^ 14)⁻¹ := by
    rw [← hexp14]; refine Real.exp_le_exp.mpr ?_
    have h1 : (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) ≤ (κ : ℝ) ^ ((2 : ℝ) / 7) := by
      calc (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7)
          = ((Real.log (n : ℝ)) ^ (4 : ℕ)) ^ ((2 : ℝ) / 7) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
        _ ≤ (κ : ℝ) ^ ((2 : ℝ) / 7) := Real.rpow_le_rpow (by positivity) hlog4 (by norm_num)
    have h2 : 10 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) := by
      calc 10 * Real.log (n : ℝ)
          ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 7) * (Real.log (n : ℝ)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; nlinarith
        _ = (Real.log (n : ℝ)) ^ ((8 : ℝ) / 7) := by
            rw [← Real.rpow_add hlog_pos]; norm_num
    linarith
  have hprob_tail : (expResampleMeasure n).real (goodTailEvent n κ)ᶜ ≤ C₀ / (n : ℝ) ^ 13 := by
    let a : ℝ := (κ : ℝ) ^ ((1 : ℝ) / 7)
    have ha_sq : a ^ 2 = (κ : ℝ) ^ ((2 : ℝ) / 7) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg κ)]; norm_num
    have hsub : (goodTailEvent n κ)ᶜ ⊆ ⋃ j ∈ Finset.Icc 1 (bulkCutoff n κ),
        {z | concRadius n κ j ≤ |expMatchedCost j z - expMean n j|} := fun z hz ↦ by
      simp only [goodTailEvent, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hz
      rcases hz with ⟨j, hj, hlt⟩
      exact mem_biUnion hj (mem_ofPred_eq.mpr hlt.le)
    have hterm : ∀ j ∈ Finset.Icc 1 (bulkCutoff n κ),
        (expResampleMeasure n).real {z | concRadius n κ j ≤ |expMatchedCost j z - expMean n j|} ≤
          C₀ * ((n : ℝ) ^ 14)⁻¹ := fun j hj ↦ by
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      rw [bulkCutoff_def] at hjm
      have hrad : concRadius n κ j =
          (2 : ℝ) ^ ((3 : ℝ) / 2) * a * ((n - j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [concRadius_def, show (n : ℝ) - (j : ℝ) + 1 = ((n - j + 1 : ℕ) : ℝ) by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]]; dsimp [a]; ring
      have ha_le : a ≤ ((n - j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hκ1) (by norm_num))
          (Real.rpow_le_rpow (Nat.cast_nonneg κ) (Nat.cast_le.mpr (by omega)) (by norm_num))
      have hb := h_abs n j a hj1 (by omega) (by positivity) ha_le
      rw [← hrad, ha_sq] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hκ_exp hC₀_pos.le)
    calc (expResampleMeasure n).real (goodTailEvent n κ)ᶜ
        ≤ (expResampleMeasure n).real (⋃ j ∈ Finset.Icc 1 (bulkCutoff n κ),
            {z | concRadius n κ j ≤ |expMatchedCost j z - expMean n j|}) :=
          measureReal_mono (h₂ := measure_ne_top _ _) hsub
      _ ≤ ∑ j ∈ Finset.Icc 1 (bulkCutoff n κ), (expResampleMeasure n).real
            {z | concRadius n κ j ≤ |expMatchedCost j z - expMean n j|} :=
          (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
            (measure_biUnion_finset_le _ _)).trans_eq
              (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _)
      _ ≤ ∑ _ ∈ Finset.Icc 1 (bulkCutoff n κ), (C₀ * ((n : ℝ) ^ 14)⁻¹) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (bulkCutoff n κ)).card : ℝ) * (C₀ * ((n : ℝ) ^ 14)⁻¹) := by
          simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (C₀ * ((n : ℝ) ^ 14)⁻¹) :=
          mul_le_mul_of_nonneg_right (by
            rw [Nat.card_Icc]
            exact_mod_cast (by simp [bulkCutoff_def] : bulkCutoff n κ + 1 - 1 ≤ n))
            (by positivity)
      _ = C₀ / (n : ℝ) ^ 13 := by field_simp [hn_pos.ne']
  have hprob_copy : (expResampleMeasure n).real
      {z | 14 * Real.log (n : ℝ) * expStepMean n k < expStepCopy k z} ≤ 1 / (n : ℝ) ^ 13 := by
    set r : ℝ := ((n - k + 1 : ℕ) : ℝ) ^ 2
    have hr : 0 < r := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    have hμ : expStepMean n k = r⁻¹ := by simp [expStepMean_def, hk1, hkn, r]
    set t : ℝ := 14 * Real.log (n : ℝ) * r⁻¹
    have ht_nn : 0 ≤ t := by positivity
    have hmap : (expResampleMeasure n).real ((expStepCopy k) ⁻¹' Ioi t) =
        (expMeasure r).real (Ioi t) := by
      rw [← map_measureReal_apply (measurable_expStepCopy k) measurableSet_Ioi,
        (hasLaw_expStepCopy hk1 hkn).map_eq]
    have hval : (expResampleMeasure n).real {z | t < expStepCopy k z} = ((n : ℝ) ^ 14)⁻¹ := by
      have h1 := hmap.trans (TauCeti.Probability.measureReal_Ioi_expMeasure hr t)
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht_nn),
        show -(r * t) = -14 * Real.log (n : ℝ) by dsimp [t]; field_simp [hr.ne'], hexp14] at h1
      exact h1
    rw [hμ, hval, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by omega))
  set E := (goodResampleEvent n κ k)ᶜ
  have hE_m : MeasurableSet E := (measurableSet_goodResampleEvent n κ k).compl
  have hprob_E : (expResampleMeasure n).real E ≤ (C₀ + 1) / (n : ℝ) ^ 13 := by
    have hsub : E ⊆ (goodTailEvent n κ)ᶜ ∪
        {z | 14 * Real.log (n : ℝ) * expStepMean n k < expStepCopy k z} := fun z hz ↦ by
      simp only [E, goodResampleEvent, compl_inter, mem_union, mem_compl_iff, mem_ofPred_eq,
        not_le] at hz ⊢
      exact hz
    calc (expResampleMeasure n).real E
        ≤ (expResampleMeasure n).real (goodTailEvent n κ)ᶜ +
            (expResampleMeasure n).real
              {z | 14 * Real.log (n : ℝ) * expStepMean n k < expStepCopy k z} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ C₀ / (n : ℝ) ^ 13 + 1 / (n : ℝ) ^ 13 := add_le_add hprob_tail hprob_copy
      _ = (C₀ + 1) / (n : ℝ) ^ 13 := by ring
  have hint_lhs : Integrable (E.indicator fun z' ↦ 5 + expStepCopy k z') (expResampleMeasure n) :=
    ((integrable_const 5).add (integrable_expStepCopy n k)).indicator hE_m
  have hint_dom : Integrable (fun z ↦ E.indicator (fun _ ↦ 5 + (n : ℝ) ^ 6) z +
      (expStepCopy k z) ^ 2 / (n : ℝ) ^ 6) (expResampleMeasure n) :=
    ((integrable_const _).indicator hE_m).add ((integrable_pow_expStepCopy n k 2).div_const _)
  have hae_le : ∀ᵐ z ∂expResampleMeasure n, E.indicator (fun z' ↦ 5 + expStepCopy k z') z ≤
      E.indicator (fun _ ↦ 5 + (n : ℝ) ^ 6) z + (expStepCopy k z) ^ 2 / (n : ℝ) ^ 6 := by
    filter_upwards [ae_nonneg_expStepCopy (n := n) k] with z hc
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have hmul : expStepCopy k z * (n : ℝ) ^ 6 ≤
          ((n : ℝ) ^ 6) ^ 2 + (expStepCopy k z) ^ 2 := by
        nlinarith [sq_nonneg (expStepCopy k z - (n : ℝ) ^ 6), hc, pow_pos hn_pos 6]
      have hdiv : expStepCopy k z ≤ (n : ℝ) ^ 6 + (expStepCopy k z) ^ 2 / (n : ℝ) ^ 6 := by
        rw [add_div' _ _ _ (pow_pos hn_pos 6).ne', le_div_iff₀ (pow_pos hn_pos 6)]
        linarith [show (n : ℝ) ^ 6 * (n : ℝ) ^ 6 = ((n : ℝ) ^ 6) ^ 2 by ring]
      linarith
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; positivity
  have hint_sq : ∫ z, (expStepCopy k z) ^ 2 ∂expResampleMeasure n ≤ 2 := by
    set r : ℝ := ((n - k + 1 : ℕ) : ℝ) ^ 2
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega); nlinarith
    have hcomp := (hasLaw_expStepCopy hk1 hkn).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).aestronglyMeasurable
    change ∫ z, (expStepCopy k z) ^ 2 ∂expResampleMeasure n = _ at hcomp
    rw [hcomp, TauCeti.Probability.integral_pow_expMeasure (by linarith : 0 < r) 2,
      show (Nat.factorial 2 : ℝ) = 2 by norm_num]
    exact div_le_self (by norm_num) (by nlinarith)
  calc ∫ z, E.indicator (fun z' ↦ 5 + expStepCopy k z') z ∂expResampleMeasure n
      ≤ ∫ z, (E.indicator (fun _ ↦ 5 + (n : ℝ) ^ 6) z +
          (expStepCopy k z) ^ 2 / (n : ℝ) ^ 6) ∂expResampleMeasure n :=
        integral_mono_ae hint_lhs hint_dom hae_le
    _ = (5 + (n : ℝ) ^ 6) * (expResampleMeasure n).real E +
          (∫ z, (expStepCopy k z) ^ 2 ∂expResampleMeasure n) / (n : ℝ) ^ 6 := by
        rw [integral_add ((integrable_const _).indicator hE_m)
          ((integrable_pow_expStepCopy n k 2).div_const _),
          integral_indicator_const _ hE_m, smul_eq_mul, mul_comm, integral_div]
    _ ≤ (6 * (n : ℝ) ^ 6) * ((C₀ + 1) / (n : ℝ) ^ 13) + 2 / (n : ℝ) ^ 6 := by
        have h5 : 5 + (n : ℝ) ^ 6 ≤ 6 * (n : ℝ) ^ 6 := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1; linarith
        exact add_le_add (mul_le_mul h5 hprob_E measureReal_nonneg (by positivity))
          (div_le_div_of_nonneg_right hint_sq (by positivity))
    _ = 6 * (C₀ + 1) / (n : ℝ) ^ 7 + 2 / (n : ℝ) ^ 6 := by field_simp [hn_pos.ne']
    _ ≤ 6 * (C₀ + 1) / (n : ℝ) ^ 6 + 2 / (n : ℝ) ^ 6 :=
        add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hn1 (by norm_num : 6 ≤ 7))) le_rfl
    _ = (6 * C₀ + 8) / (n : ℝ) ^ 6 := by ring

private noncomputable def rpowRelErr (d η : ℝ) : ℝ :=
  max ((1 - η) ^ (1 / d - 1) - 1) (1 - (1 + η) ^ (1 / d - 1))

private lemma rpowRelErr_nonneg {d η : ℝ} (hd : 1 < d) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    0 ≤ rpowRelErr d η := by
  have h1d : 1 / d - 1 ≤ 0 := by linarith [(div_lt_one (by linarith)).mpr hd]
  have hge1 : 1 ≤ (1 - η) ^ (1 / d - 1) := by
    have := Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by linarith)
      (by linarith : 1 - η ≤ 1) h1d
    rwa [Real.one_rpow] at this
  exact le_trans (by linarith) (le_max_left _ _)

private lemma tendsto_rpowRelErr_zero {d : ℝ} :
    Tendsto (rpowRelErr d) (𝓝 0) (𝓝 0) := by
  have hc1 : ContinuousAt (fun η : ℝ ↦ (1 - η) ^ (1 / d - 1) - 1) 0 :=
    (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
      continuousAt_const)
  have hc2 : ContinuousAt (fun η : ℝ ↦ 1 - (1 + η) ^ (1 / d - 1)) 0 :=
    continuousAt_const.sub
      (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))))
  have ht : Tendsto (fun η : ℝ ↦ max ((1 - η) ^ (1 / d - 1) - 1) (1 - (1 + η) ^ (1 / d - 1)))
      (𝓝 0) (𝓝 0) := by
    simpa using hc1.max hc2
  exact ht

private lemma abs_integral_tail_sub_linear_le {n : ℕ} {d : ℝ} (hd : 1 < d) {k i : ℕ}
    (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) {A u η : ℝ} (hA : 0 < A) (hu0 : 0 ≤ u)
    (hu3 : u ≤ 3) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) {G : Set (ExpResampleSample n)}
    (hGm : MeasurableSet G)
    (hG_bd : ∀ z ∈ G, 0 ≤ expTailSum k i z → 0 ≤ expStepCopy k z →
      (1 - η) * expMean n i ≤ A + expTailSum k i z ∧
        A + expTailSum k i z + u + expStepCopy k z ≤ (1 + η) * expMean n i) :
    |∫ z, ((A + expTailSum k i z + u) ^ (1 / d) -
        (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n -
      (1 / d) * (expMean n i) ^ (1 / d - 1) * (u - expStepMean n k)| ≤
      rpowRelErr d η * ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + expStepMean n k)) +
        2 * (n : ℝ) ^ 2 *
          ∫ z, Gᶜ.indicator (fun z' ↦ 5 + expStepCopy k z') z ∂expResampleMeasure n := by
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  have hq1 : 1 / d < 1 := (div_lt_one hd_pos).mpr hd
  have hn1 : 1 ≤ n := le_trans hk1 (le_trans hki hin)
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  set μi : ℝ := expMean n i
  have hμ1_le : expStepMean n 1 ≤ μi := by
    dsimp [μi]; rw [expMean_def]
    exact Finset.single_le_sum (f := fun j ↦ expStepMean n j)
      (fun j _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity)
      (Finset.mem_Icc.mpr ⟨le_rfl, le_trans hk1 hki⟩)
  have hμi_pos : 0 < μi := lt_of_lt_of_le (expStepMean_pos le_rfl hn1) hμ1_le
  set ci : ℝ := (1 / d) * μi ^ (1 / d - 1)
  have hci_nn : 0 ≤ ci := by positivity
  have hci_le : 1 + ci ≤ 2 * (n : ℝ) ^ 2 := by
    have hm1 : expStepMean n 1 = ((n : ℝ) ^ 2)⁻¹ := by
      simp [expStepMean_def, hn1, show n - 1 + 1 = n by omega]
    have hrp : μi ^ (1 / d - 1) ≤ (n : ℝ) ^ 2 := by
      calc μi ^ (1 / d - 1)
          ≤ (((n : ℝ) ^ 2)⁻¹) ^ (1 / d - 1) :=
            Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by positivity)
              (hm1 ▸ hμ1_le) (by linarith)
        _ = ((n : ℝ) ^ 2) ^ (1 - 1 / d) := by
            rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
        _ ≤ (n : ℝ) ^ 2 := (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hnR1)
            (by linarith : 1 - 1 / d ≤ (1 : ℝ))).trans_eq (Real.rpow_one _)
    have hci_n2 : ci ≤ (n : ℝ) ^ 2 := by
      dsimp [ci]; nlinarith [Real.rpow_nonneg hμi_pos.le (1 / d - 1)]
    nlinarith [one_le_pow₀ (n := 2) hnR1]
  have hint_f := integrable_tail_rpow_diff (n := n) hd A u hA hu0 k i
  have hint_lin : Integrable (fun z : ExpResampleSample n ↦ ci * (u - expStepCopy k z))
      (expResampleMeasure n) :=
    (integrable_fun_sub (integrable_const u) (integrable_expStepCopy n k)).const_mul ci
  have hint_lin_eq : ∫ z, ci * (u - expStepCopy k z) ∂expResampleMeasure n =
      ci * (u - expStepMean n k) := by
    rw [integral_const_mul, integral_sub (integrable_const u) (integrable_expStepCopy n k),
      integral_const, probReal_univ, one_smul, integral_expStepCopy n k]
  rw [← hint_lin_eq, ← integral_sub hint_f hint_lin, ← Real.norm_eq_abs]
  have hint_rhs1 : Integrable (fun z : ExpResampleSample n ↦
      rpowRelErr d η * (ci * (u + expStepCopy k z))) (expResampleMeasure n) :=
    (((integrable_const u).add (integrable_expStepCopy n k)).const_mul ci).const_mul _
  have hint_rhs2 : Integrable (fun z : ExpResampleSample n ↦
      2 * (n : ℝ) ^ 2 * Gᶜ.indicator (fun z' ↦ 5 + expStepCopy k z') z) (expResampleMeasure n) :=
    (((integrable_const 5).add (integrable_expStepCopy n k)).indicator hGm.compl).const_mul _
  have hrhs_eq : ∫ z, (rpowRelErr d η * (ci * (u + expStepCopy k z)) +
      2 * (n : ℝ) ^ 2 * Gᶜ.indicator (fun z' ↦ 5 + expStepCopy k z') z) ∂expResampleMeasure n =
      rpowRelErr d η * (ci * (u + expStepMean n k)) +
        2 * (n : ℝ) ^ 2 * ∫ z, Gᶜ.indicator (fun z' ↦ 5 + expStepCopy k z') z
          ∂expResampleMeasure n := by
    rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul,
      integral_add (integrable_const u) (integrable_expStepCopy n k), integral_const,
      probReal_univ, one_smul, integral_expStepCopy n k, integral_const_mul]
  rw [← hrhs_eq]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (integrable_fun_sub hint_f hint_lin).norm (hint_rhs1.add hint_rhs2) ?_)
  filter_upwards [ae_nonneg_expTailSum (n := n) k i, ae_nonneg_expStepCopy (n := n) k]
    with z hz hc
  rw [Real.norm_eq_abs]
  by_cases hzG : z ∈ G
  · rw [indicator_of_notMem (fun h : z ∈ Gᶜ ↦ h hzG), mul_zero, add_zero,
      rpow_sub_eq_mul_rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z),
      show (u - expStepCopy k z) * rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) -
        ci * (u - expStepCopy k z) =
        (u - expStepCopy k z) * (rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) - ci)
        by ring, abs_mul]
    obtain ⟨hlow, hhigh⟩ := hG_bd z hzG hz hc
    have hbds := rpowDiffQuot_bounds hd ((by nlinarith : 0 < (1 - η) * μi).trans_le hlow) hu0 hc
    have hlo : (1 + η) ^ (1 / d - 1) * ci ≤
        rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) := by
      calc (1 + η) ^ (1 / d - 1) * ci
          = (1 / d) * ((1 + η) * μi) ^ (1 / d - 1) := by
            dsimp [ci]; rw [Real.mul_rpow (by linarith) hμi_pos.le]; ring
        _ ≤ (1 / d) * (A + expTailSum k i z + u + expStepCopy k z) ^ (1 / d - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by nlinarith) hhigh (by linarith))
              hq0.le
        _ ≤ _ := hbds.1
    have hhi : rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) ≤
        (1 - η) ^ (1 / d - 1) * ci := by
      calc rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z)
          ≤ (1 / d) * (A + expTailSum k i z) ^ (1 / d - 1) := hbds.2
        _ ≤ (1 / d) * ((1 - η) * μi) ^ (1 / d - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (z := 1 / d - 1) (by nlinarith) hlow (by linarith))
              hq0.le
        _ = (1 - η) ^ (1 / d - 1) * ci := by
            dsimp [ci]; rw [Real.mul_rpow (by linarith) hμi_pos.le]; ring
    have hq_err : |rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) - ci| ≤
        rpowRelErr d η * ci := abs_le.mpr ⟨by
      have := le_max_right ((1 - η) ^ (1 / d - 1) - 1) (1 - (1 + η) ^ (1 / d - 1))
      dsimp [rpowRelErr]; nlinarith, by
      have := le_max_left ((1 - η) ^ (1 / d - 1) - 1) (1 - (1 + η) ^ (1 / d - 1))
      dsimp [rpowRelErr]; nlinarith⟩
    calc |u - expStepCopy k z| *
          |rpowDiffQuot d (A + expTailSum k i z) u (expStepCopy k z) - ci|
        ≤ (u + expStepCopy k z) * (rpowRelErr d η * ci) :=
          mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hq_err (abs_nonneg _) (by positivity)
      _ = rpowRelErr d η * (ci * (u + expStepCopy k z)) := by ring
  · rw [indicator_of_mem (mem_compl hzG)]
    have hrel_nn : 0 ≤ rpowRelErr d η * (ci * (u + expStepCopy k z)) :=
      mul_nonneg (rpowRelErr_nonneg hd hη0 hη) (by positivity)
    have hf_le : |(A + expTailSum k i z + u) ^ (1 / d) -
        (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)| ≤ 5 + expStepCopy k z := by
      have h1 := abs_add_rpow_sub_le (B := A + expTailSum k i z) (by linarith) hu0 hc hq0 hq1.le
      have h2 := rpow_le_one_add hu0 hq0.le hq1.le
      have h3 := rpow_le_one_add hc hq0.le hq1.le
      linarith
    have hlin_le : |ci * (u - expStepCopy k z)| ≤ ci * (5 + expStepCopy k z) := by
      rw [abs_mul, abs_of_nonneg hci_nn]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hci_nn
    have hab1 := abs_le.mp hf_le
    have hab2 := abs_le.mp hlin_le
    have htot : |((A + expTailSum k i z + u) ^ (1 / d) -
          (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) - ci * (u - expStepCopy k z)| ≤
        2 * (n : ℝ) ^ 2 * (5 + expStepCopy k z) :=
      abs_le.mpr ⟨by nlinarith [hab1.1, hab2.2], by nlinarith [hab1.2, hab2.1]⟩
    linarith

/-! ### Section 2: Sharp Linear and Quadratic Variance-Proxy Approximations -/

private lemma incompleteBeta_quarter_half_pos {d : ℝ} (hd : 1 < d) :
    0 < incompleteBeta d (1 / 4) (1 / 2) := by
  have h1d_le : 0 ≤ 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd; linarith
  rw [incompleteBeta_def]
  have hint := intervalIntegrable_incompleteBeta_integrand (a := 1 / 4) (t := 1 / 2) hd
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hle := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
    intervalIntegrable_const hint fun x hx ↦ by
      have hx_rpow := Real.rpow_le_rpow (by norm_num) hx.1 h1d_le
      have h1x_rpow : 1 ≤ (1 - x) ^ (1 / d - 1) := by
        have h := Real.rpow_le_rpow_of_nonpos (by linarith [hx.2] : 0 < 1 - x)
          (by linarith [hx.1] : 1 - x ≤ 1) (by linarith : 1 / d - 1 ≤ 0)
        rwa [Real.one_rpow] at h
      simpa only [mul_one] using mul_le_mul hx_rpow h1x_rpow (by norm_num)
        (Real.rpow_nonneg (by linarith [hx.1]) _)
  have hpos : 0 < ∫ _ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 / 4 : ℝ) ^ (1 - 1 / d) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; positivity
  exact lt_of_lt_of_le hpos hle

private lemma sum_Icc_rpow_le {d : ℝ} (hd : 1 < d) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ (1 / d - 1)) ≤ d * (M : ℝ) ^ (1 / d) := by
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  have htel : ∑ j ∈ Finset.Icc 1 M,
        (d * ((j : ℝ) ^ (1 / d) - ((j - 1 : ℕ) : ℝ) ^ (1 / d))) =
      d * (M : ℝ) ^ (1 / d) := by
    induction M with
    | zero => rw [Nat.cast_zero, Real.zero_rpow hq0.ne', mul_zero]; simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  have hterm : ∀ j ∈ Finset.Icc 1 M,
      (j : ℝ) ^ (1 / d - 1) ≤
        d * ((j : ℝ) ^ (1 / d) - ((j - 1 : ℕ) : ℝ) ^ (1 / d)) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow hq0.ne', sub_zero, mul_one]; linarith
    · set A : ℝ := ((j - 1 : ℕ) : ℝ)
      have hA_pos : 0 < A := Nat.cast_pos.mpr (by omega)
      have hA1 : A + 1 = (j : ℝ) := by dsimp [A]; norm_cast; omega
      have hq := rpow_sub_eq_mul_rpowDiffQuot d A 1 0
      have hb := (rpowDiffQuot_bounds hd hA_pos zero_le_one le_rfl).1
      rw [sub_zero, one_mul, add_zero, hA1] at hq; rw [add_zero, hA1] at hb
      have hmul := mul_le_mul_of_nonneg_left (hb.trans_eq hq.symm) hd_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul] at hmul
  exact (Finset.sum_le_sum hterm).trans_eq htel

private lemma concRadius_mono {n κ j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    concRadius n κ j ≤ concRadius n κ i := by
  rw [concRadius_def, concRadius_def]
  have hi_pos : (0 : ℝ) < (n : ℝ) - (i : ℝ) + 1 := by
    have : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin; linarith
  have hle : (n : ℝ) - (i : ℝ) + 1 ≤ (n : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hi_pos hle (by norm_num)) (by positivity)) (by positivity)

private lemma measurableSet_concEvent {n : ℕ} (κ k : ℕ) : MeasurableSet (concEvent n κ k) := by
  have heq : concEvent n κ k =
      {ω | |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k} ∩
        {ω | |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)} := by
    ext ω; simp [concEvent_def]
  rw [heq]
  exact (measurableSet_Iic.preimage
    (((measurable_expMatchedCost k).sub measurable_const).norm)).inter
    (measurableSet_Iic.preimage
      (((measurable_expMatchedCost (k - 1)).sub measurable_const).norm))

private lemma stronglyMeasurable_bulkCondExp {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable (bulkCondExp (n := n) d α κ k) := by
  have hfn : bulkCondExp (n := n) d α κ k =
      fun ω ↦ ∫ z, bulkCost d α κ (spliceExp k ω.1 z, z) ∂expIncrementMeasure n :=
    funext (bulkCondExp_def d α κ k)
  rw [hfn]
  have hm : Measurable (fun p : ExpResampleSample n × ExpSample n ↦
      bulkCost d α κ (spliceExp k p.1.1 p.2, p.2)) := by
    simp only [bulkCost_def, weibullMatchedCost_def, expMatchedCost_def]
    refine Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const _
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · have heq : (fun p : ExpResampleSample n × ExpSample n ↦
          expStep j (spliceExp k p.1.1 p.2, p.2)) =
          fun p ↦ if j - 1 < k then p.1.1 ⟨j - 1, by omega⟩ else p.2 ⟨j - 1, by omega⟩ := by
        ext p; simp [expStep_def, hj, spliceExp_apply]
      rw [heq]
      by_cases hjk : j - 1 < k
      · simp only [hjk, ite_true]
        exact ((measurable_pi_apply _).comp measurable_fst).comp measurable_fst
      · simp only [hjk, ite_false]
        exact (measurable_pi_apply _).comp measurable_snd
    · have heq : (fun p : ExpResampleSample n × ExpSample n ↦
          expStep j (spliceExp k p.1.1 p.2, p.2)) = fun _ ↦ 0 := by
        ext p; simp [expStep_def, hj]
      rw [heq]; exact measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'

private lemma stronglyMeasurable_martingaleDiff {n : ℕ} (d α : ℝ) (κ k : ℕ) :
    StronglyMeasurable (martingaleDiff (n := n) d α κ k) := by
  rw [show martingaleDiff (n := n) d α κ k =
      fun ω ↦ bulkCondExp d α κ k ω - bulkCondExp d α κ (k - 1) ω from
    funext (martingaleDiff_def d α κ k)]
  exact (stronglyMeasurable_bulkCondExp d α κ k).sub
    (stronglyMeasurable_bulkCondExp d α κ (k - 1))

private lemma goodResampleEvent_bounds {n κ k i : ℕ} {η : ℝ}
    (hκ1 : 1 ≤ κ) (hk1 : 1 ≤ k) (hki : k ≤ i) (him : i ≤ bulkCutoff n κ)
    (hlog4 : (Real.log (n : ℝ)) ^ 4 ≤ (κ : ℝ)) (hlog14 : 14 ≤ Real.log (n : ℝ))
    (hgood_i : 4 * concRadius n κ i ≤ η * expMean n i)
    {ω : ExpResampleSample n} (hck : |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k)
    (hck1 : |expMatchedCost (k - 1) ω - expMean n (k - 1)| ≤ concRadius n κ (k - 1)) :
    ∀ z ∈ goodResampleEvent n κ k, 0 ≤ expTailSum k i z → 0 ≤ expStepCopy k z →
      (1 - η) * expMean n i ≤ expMatchedCost (k - 1) ω + expTailSum k i z ∧
        expMatchedCost (k - 1) ω + expTailSum k i z + expStep k ω + expStepCopy k z ≤
          (1 + η) * expMean n i := by
  intro z ⟨hz_tail, hz_copy⟩ _ _
  have hkm : k ≤ bulkCutoff n κ := le_trans hki him
  have hin : i ≤ n := le_trans him (by simp [bulkCutoff_def])
  have hkn : k ≤ n := le_trans hki hin
  have hiz := hz_tail i (Finset.mem_Icc.mpr ⟨by omega, him⟩)
  have hkz := hz_tail k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)
  have hrad_k1 : concRadius n κ (k - 1) ≤ concRadius n κ i := concRadius_mono (by omega) hin
  have hrad_k : concRadius n κ k ≤ concRadius n κ i := concRadius_mono hki hin
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμk_14 : 14 * Real.log (n : ℝ) * expStepMean n k ≤ concRadius n κ k := by
    have hnk_ge : (Real.log (n : ℝ)) ^ 4 ≤ ((n - k + 1 : ℕ) : ℝ) :=
      le_trans hlog4 (Nat.cast_le.mpr (by rw [bulkCutoff_def] at hkm; omega))
    have hnk_pow : ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ (Real.log (n : ℝ)) ^ (-2 : ℝ) := by
      calc ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)
          ≤ ((Real.log (n : ℝ)) ^ (4 : ℕ)) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hnk_ge (by norm_num)
        _ = (Real.log (n : ℝ)) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    have h14_le : 14 * Real.log (n : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc 14 * Real.log (n : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)
          ≤ 14 * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hnk_pow (by positivity)
        _ = 14 / Real.log (n : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
              Real.rpow_natCast]; field_simp [hlog_pos.ne']
        _ ≤ 1 := (div_le_one hlog_pos).mpr hlog14
    have hμk_eq : expStepMean n k = ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      simp only [expStepMean_def, hk1, hkn, and_self, ite_true]
      rw [← Real.rpow_add hnk_pos, show (-(1 : ℝ) / 2 + -(3 : ℝ) / 2) = -((2 : ℕ) : ℝ) by
        norm_num, Real.rpow_neg hnk_pos.le, Real.rpow_natCast]
    have h1_le_2κ : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
      have h1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 := Real.one_le_rpow (Nat.one_le_cast.mpr hκ1) (by norm_num : (0 : ℝ) ≤ 1 / 7)
      nlinarith
    have hrad_k_eq : concRadius n κ k =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) *
          ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [concRadius_def, show (n : ℝ) - (k : ℝ) + 1 = ((n - k + 1 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]]; ring
    calc 14 * Real.log (n : ℝ) * expStepMean n k
        = (14 * Real.log (n : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by rw [hμk_eq]; ring
      _ ≤ 1 * ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h14_le (by positivity)
      _ ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7)) *
            ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1_le_2κ (by positivity)
      _ = concRadius n κ k := hrad_k_eq.symm
  have hcopy_le : expStepCopy k z ≤ concRadius n κ i := hz_copy.trans (hμk_14.trans hrad_k)
  have hμk_le_rad : expStepMean n k ≤ concRadius n κ i :=
    (le_mul_of_one_le_left (expStepMean_pos hk1 hkn).le (by linarith)).trans
      (hμk_14.trans hrad_k)
  have hmc_k_eq : expMatchedCost k ω = expMatchedCost (k - 1) ω + expStep k ω := by
    rw [expMatchedCost_def, expMatchedCost_def,
      show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    ring
  have hmean_k_eq : expMean n k = expMean n (k - 1) + expStepMean n k := by
    rw [expMean_def, expMean_def,
      show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    ring
  have htail_eq := expTailSum_eq_sub hki z
  refine ⟨?_, ?_⟩
  · linarith [(abs_le.mp hiz).1, (abs_le.mp hkz).2, (abs_le.mp hck1).1]
  · linarith [(abs_le.mp hiz).2, (abs_le.mp hkz).1, (abs_le.mp hck).2]

private lemma bad_index_bounds {n κ i : ℕ} {η : ℝ} (hη0 : 0 < η) (hκ1 : 1 ≤ κ) (hk2 : 2 ≤ i)
    (him : i ≤ bulkCutoff n κ) (hκ514 : (κ : ℝ) ^ (-(5 : ℝ) / 14) ≤ η / 48)
    (hbad : η * expMean n i < 4 * concRadius n κ i) :
    2 * i < n ∧
      ((i - 1 : ℕ) : ℝ) < (18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
  have him' : i ≤ n - κ := by rwa [bulkCutoff_def] at him
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ1
  have hni_pos : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow2 : ((i - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - i + 1 : ℕ) : ℝ)) ≤ expMean n i := by
    refine le_trans ?_ (expMean_lower_bound (by omega : 1 ≤ i) (by omega : i < n))
    rw [div_sub_div _ _ hni_pos.ne' hn_pos.ne', one_mul, mul_one, mul_comm _ (n : ℝ)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have hni_eq : (n : ℝ) - (i : ℝ) + 1 = ((n - i + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hcr_le : concRadius n κ i ≤
      3 * ((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
    rw [concRadius_def, hni_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h23 (by positivity)) (by positivity)
  have hcomb : η * ((i - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - i + 1 : ℕ) : ℝ)) <
      12 * ((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
    have := mul_le_mul_of_nonneg_left hlow2 hη0.le
    rw [mul_div_assoc'] at this; linarith
  have hmul_ni : η * ((i - 1 : ℕ) : ℝ) <
      12 * (n : ℝ) * ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
    have h1 := (div_lt_iff₀ (mul_pos hn_pos hni_pos)).mp hcomb
    refine h1.trans_eq ?_
    have hp : ((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * ((n - i + 1 : ℕ) : ℝ) =
        ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      nth_rw 2 [← Real.rpow_one ((n - i + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hni_pos]; congr 1; norm_num
    calc 12 * ((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) *
          ((n : ℝ) * ((n - i + 1 : ℕ) : ℝ))
        = 12 * (n : ℝ) * (((n - i + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
            ((n - i + 1 : ℕ) : ℝ)) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by ring
      _ = _ := by rw [hp]
  have h2i_lt : 2 * i < n := by
    by_contra! hn_le_2i
    have hi1_ge : (n : ℝ) / 4 ≤ ((i - 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * (i : ℝ) := by exact_mod_cast hn_le_2i
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hk2
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]; linarith
    have hpow_le : ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤ (κ : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hκ_pos (Nat.cast_le.mpr (by omega)) (by norm_num)
    have hrhs_le : 12 * (n : ℝ) * ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
          (κ : ℝ) ^ ((1 : ℝ) / 7) ≤ 12 * (n : ℝ) * (κ : ℝ) ^ (-(5 : ℝ) / 14) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        (by positivity : 0 ≤ (κ : ℝ) ^ ((1 : ℝ) / 7))).trans_eq ?_
      rw [mul_assoc (12 * (n : ℝ)), ← Real.rpow_add hκ_pos]; congr 2; norm_num
    have h4 : (n : ℝ) * (η / 4) < (n : ℝ) * (12 * (κ : ℝ) ^ (-(5 : ℝ) / 14)) := by
      nlinarith [hmul_ni, hrhs_le]
    have h5 := lt_of_mul_lt_mul_left h4 hn_pos.le
    linarith
  refine ⟨h2i_lt, ?_⟩
  have hni_ge_half : (n : ℝ) / 2 ≤ ((n - i + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n - i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - i + 1))
    linarith
  have hpow_ni : ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)
        ≤ ((n : ℝ) / 2) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hni_ge_half (by norm_num)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), mul_comm]
          congr 2; norm_num
  have h21_lt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 2 := by
    have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
  have hn_half : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hmul_bound : 12 * (n : ℝ) * ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
        (κ : ℝ) ^ ((1 : ℝ) / 7) ≤
      18 * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
    calc 12 * (n : ℝ) * ((n - i + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7)
        ≤ 12 * (n : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) *
            (κ : ℝ) ^ ((1 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ni (by positivity))
            (by positivity)
      _ = 12 * (2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
          rw [show 12 * (n : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
            12 * (2 : ℝ) ^ ((1 : ℝ) / 2) * ((n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) by ring,
            hn_half]
      _ ≤ 18 * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  have hlt_eta : ((i - 1 : ℕ) : ℝ) * η <
      18 * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by
    linarith [hmul_ni.trans_le hmul_bound]
  calc ((i - 1 : ℕ) : ℝ)
      < (18 * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7)) / η :=
        (lt_div_iff₀ hη0).mpr hlt_eta
    _ = (18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) := by ring

private lemma xiSum_ge_of_two_mul_lt {d : ℝ} (hd : 1 < d) {n κ k : ℕ}
    (hκ1 : 1 ≤ κ) (hk2 : 2 ≤ k) (hkm : k ≤ bulkCutoff n κ)
    (hκ_le : (κ : ℝ) / (n : ℝ) ≤ 1 / 4) (h2k : 2 * k < n) :
    incompleteBeta d (1 / 4) (1 / 2) * (n : ℝ) ^ (2 - 1 / d) ≤ xiSum n κ d k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ := incompleteBeta_le_xiSum (n := n) (κ := κ) (k := k) hd hκ1 hk2 hkm
  have hkm' : k ≤ n - κ := by rwa [bulkCutoff_def] at hkm
  have hκ_mem : ((κ - 1 : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
  have hnk_mem : ((n - k : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
  have hleft_le : ((κ - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 4 :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le) hκ_le
  have hright_ge : (1 : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
    linarith
  have hmono := (incompleteBeta_anti_left hd hκ_mem.1 hleft_le (by norm_num)
    ⟨by norm_num, by norm_num⟩).trans
    (incompleteBeta_mono_right hd hκ_mem (by norm_num) hright_ge hnk_mem.2)
  calc incompleteBeta d (1 / 4) (1 / 2) * (n : ℝ) ^ (2 - 1 / d)
      = (n : ℝ) ^ (2 - 1 / d) * incompleteBeta d (1 / 4) (1 / 2) := mul_comm _ _
    _ ≤ (n : ℝ) ^ (2 - 1 / d) * incompleteBeta d (((κ - 1 : ℕ) : ℝ) / (n : ℝ))
          (((n - k : ℕ) : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ xiSum n κ d k := hβ

private lemma bad_index_sum_le {d η C_tail ε u μk : ℝ} (hd : 1 < d) (hη0 : 0 < η)
    (hCt_pos : 0 < C_tail) (hu_nn : 0 ≤ u) (hμk_nn : 0 ≤ μk)
    {n κ k : ℕ} (hn16 : 16 ≤ n) (hκ1 : 1 ≤ κ) (hκ_le_n : κ ≤ n) (hk2 : 2 ≤ k)
    (hkm : k ≤ bulkCutoff n κ) (hκ_lt : (κ : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hκ514 : (κ : ℝ) ^ (-(5 : ℝ) / 14) ≤ η / 48)
    (hbad_eps : ((C_tail * d + 4) * d / incompleteBeta d (1 / 4) (1 / 2)) *
      (18 / η) ^ (1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) ≤ ε / 3)
    {T L : ℕ → ℝ}
    (hT_eq : |T k| ≤ 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk))
    (hT_gt : ∀ i, k < i → i ≤ n →
      |T i| ≤ C_tail * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) * (u + μk))
    (hL_bd : ∀ i, |L i| ≤ (1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) :
    ∑ i ∈ (Finset.Icc k (bulkCutoff n κ)).filter
        (fun i ↦ ¬ (4 * concRadius n κ i ≤ η * expMean n i)), |T i - L i| ≤
      (ε / 3) * ((xiSum n κ d k / d) * (u + μk)) := by
  classical
  have hd_pos : 0 < d := by linarith
  have hq0 : 0 < 1 / d := div_pos one_pos hd_pos
  have h1d_sub : 1 / d - 1 ≤ 0 := by linarith [(div_lt_one hd_pos).mpr hd]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcd_pos : 0 < incompleteBeta d (1 / 4) (1 / 2) := incompleteBeta_quarter_half_pos hd
  let S_bad : Finset ℕ := (Finset.Icc k (bulkCutoff n κ)).filter
    (fun i ↦ ¬ (4 * concRadius n κ i ≤ η * expMean n i))
  by_cases hne : S_bad.Nonempty
  · have hbad_prop : ∀ i ∈ S_bad, 2 * i < n ∧
        ((i - 1 : ℕ) : ℝ) < (18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) :=
      fun i hi ↦ bad_index_bounds hη0 hκ1 (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1; omega)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2 hκ514
        (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    obtain ⟨i₀, hi₀⟩ := hne
    have hk_half : 2 * k < n := by
      have hk_le_i₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₀).1).1
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hk_le_i₀) (hbad_prop i₀ hi₀).1
    have hxi_ge_cd : incompleteBeta d (1 / 4) (1 / 2) * (n : ℝ) ^ (2 - 1 / d) ≤ xiSum n κ d k :=
      xiSum_ge_of_two_mul_lt hd hκ1 hk2 hkm hκ_lt hk_half
    set M : ℕ := Nat.floor ((18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7))
    have hM_le_real :
        (M : ℝ) ≤ (18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (κ : ℝ) ^ ((1 : ℝ) / 7) :=
      Nat.floor_le (by positivity)
    have hM_ge1 : 1 ≤ M := by
      have hi₀_1 : 1 ≤ i₀ - 1 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₀).1).1; omega
      exact hi₀_1.trans (Nat.le_floor (hbad_prop i₀ hi₀).2.le)
    have hM_pow_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / d) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hM_ge1) hq0.le
    have hterm_bad : ∀ i ∈ S_bad, |T i - L i| ≤
        (if i = k then 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) else 0) +
        (if k < i then C_tail * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) *
          (u + μk) else 0) +
        (1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk) := fun i hi ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1 with ⟨hki, him⟩
      have hin : i ≤ n := le_trans him (by simp [bulkCutoff_def])
      have hT_bd : |T i| ≤
          (if i = k then 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) else 0) +
          (if k < i then C_tail * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) *
            (u + μk) else 0) := by
        rcases eq_or_lt_of_le hki with rfl | hk_lt
        · simp only [ite_true, lt_self_iff_false, ite_false, add_zero]; exact hT_eq
        · simp only [hk_lt.ne', ite_false, hk_lt, ite_true, zero_add]; exact hT_gt i hk_lt hin
      exact (abs_sub _ _).trans (add_le_add hT_bd (hL_bd i))
    have hbad1 : ∑ i ∈ S_bad, (if i = k then 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) else 0) ≤
        3 * (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by
      have hle1 : ∑ i ∈ S_bad, (if i = k then 3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) else 0) ≤
          3 * (n : ℝ) ^ (2 - 2 / d) * (u + μk) := by
        by_cases hk_mem : k ∈ S_bad
        · rw [Finset.sum_eq_single k
              (fun _ _ hik ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hik h))
              (fun h ↦ False.elim (h hk_mem)), ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
            False.elim (hk_mem (by subst h; exact hi))]
          positivity
      exact hle1.trans ((le_mul_of_one_le_right (by positivity) hM_pow_ge1).trans_eq (by ring))
    have hbad2 : ∑ i ∈ S_bad, (if k < i then
          C_tail * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) * (u + μk)
          else 0) ≤
        C_tail * d * (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by
      rw [← Finset.sum_filter]
      have hsub : (S_bad.filter (fun i ↦ k < i)).image (fun i ↦ i - k) ⊆ Finset.Icc 1 M := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have hi_bad := (Finset.mem_filter.mp hi).1
        have hki_lt := (Finset.mem_filter.mp hi).2
        have hi1_M : i - 1 ≤ M := Nat.le_floor (hbad_prop i hi_bad).2.le
        exact Finset.mem_Icc.mpr ⟨by omega, le_trans (by omega : i - k ≤ i - 1) hi1_M⟩
      have hinj : Set.InjOn (fun i : ℕ ↦ i - k) ↑(S_bad.filter (fun i ↦ k < i)) := by
        intro a ha b hb hab
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have himg : ∑ j ∈ (S_bad.filter (fun i ↦ k < i)).image (fun i : ℕ ↦ i - k),
            (j : ℝ) ^ (1 / d - 1) =
          ∑ i ∈ S_bad.filter (fun i ↦ k < i), ((i - k : ℕ) : ℝ) ^ (1 / d - 1) :=
        Finset.sum_image hinj
      have hsum_idx : ∑ i ∈ S_bad.filter (fun i ↦ k < i), ((i - k : ℕ) : ℝ) ^ (1 / d - 1) ≤
          d * (M : ℝ) ^ (1 / d) := by
        rw [← himg]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (sum_Icc_rpow_le hd M)
      calc ∑ i ∈ S_bad.filter (fun i ↦ k < i),
            C_tail * (n : ℝ) ^ (2 - 2 / d) * ((i - k : ℕ) : ℝ) ^ (1 / d - 1) * (u + μk)
          = (C_tail * (n : ℝ) ^ (2 - 2 / d) * (u + μk)) *
              ∑ i ∈ S_bad.filter (fun i ↦ k < i), ((i - k : ℕ) : ℝ) ^ (1 / d - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (C_tail * (n : ℝ) ^ (2 - 2 / d) * (u + μk)) * (d * (M : ℝ) ^ (1 / d)) :=
            mul_le_mul_of_nonneg_left hsum_idx (by positivity)
        _ = C_tail * d * (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by ring
    have hbad3 : ∑ i ∈ S_bad, (1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk) ≤
        (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by
      have hterm_L : ∀ i ∈ S_bad, (expMean n i) ^ (1 / d - 1) ≤
          (n : ℝ) ^ (2 - 2 / d) * ((i - 1 : ℕ) : ℝ) ^ (1 / d - 1) := fun i hi ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1 with ⟨hki, him⟩
        have hi_lt_n : i < n := by rw [bulkCutoff_def] at him; omega
        have hi1_pos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlow_n2 : ((i - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 ≤ expMean n i := by
          refine le_trans ?_ (expMean_lower_bound (by omega : 1 ≤ i) hi_lt_n)
          have hni_pos : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_sub_div _ _ hni_pos.ne' hn_pos.ne', one_mul, mul_one, mul_comm _ (n : ℝ)]
          rw [show (n : ℝ) - ((n - i + 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) by
            rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            linarith]
          exact div_le_div_of_nonneg_left hi1_pos.le (by positivity)
            ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hn_pos.le).trans_eq
              (sq _).symm)
        calc (expMean n i) ^ (1 / d - 1)
            ≤ (((i - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) ^ (1 / d - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlow_n2 h1d_sub
          _ = (n : ℝ) ^ (2 - 2 / d) * ((i - 1 : ℕ) : ℝ) ^ (1 / d - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hi1_pos.le (by positivity),
                Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le, mul_comm]
              congr 2; push_cast; ring
      have hsub : S_bad.image (fun i : ℕ ↦ i - 1) ⊆ Finset.Icc 1 M := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hbad_prop i hi).2.le⟩
      have hinj : Set.InjOn (fun i : ℕ ↦ i - 1) ↑S_bad := by
        intro a ha b hb hab
        dsimp only at hab
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1; omega
      have himgL : ∑ j ∈ S_bad.image (fun i : ℕ ↦ i - 1), (j : ℝ) ^ (1 / d - 1) =
          ∑ i ∈ S_bad, ((i - 1 : ℕ) : ℝ) ^ (1 / d - 1) := Finset.sum_image hinj
      have hsum_L : ∑ i ∈ S_bad, (expMean n i) ^ (1 / d - 1) ≤
          (n : ℝ) ^ (2 - 2 / d) * (d * (M : ℝ) ^ (1 / d)) := by
        calc ∑ i ∈ S_bad, (expMean n i) ^ (1 / d - 1)
            ≤ ∑ i ∈ S_bad, (n : ℝ) ^ (2 - 2 / d) * ((i - 1 : ℕ) : ℝ) ^ (1 / d - 1) :=
              Finset.sum_le_sum hterm_L
          _ = (n : ℝ) ^ (2 - 2 / d) *
                ∑ j ∈ S_bad.image (fun i : ℕ ↦ i - 1), (j : ℝ) ^ (1 / d - 1) := by
              rw [← Finset.mul_sum, ← himgL]
          _ ≤ (n : ℝ) ^ (2 - 2 / d) * (d * (M : ℝ) ^ (1 / d)) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ ↦ by positivity).trans (sum_Icc_rpow_le hd M)) (by positivity)
      calc ∑ i ∈ S_bad, (1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)
          = ((1 / d) * (u + μk)) * ∑ i ∈ S_bad, (expMean n i) ^ (1 / d - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ((1 / d) * (u + μk)) * ((n : ℝ) ^ (2 - 2 / d) * (d * (M : ℝ) ^ (1 / d))) :=
            mul_le_mul_of_nonneg_left hsum_L (by positivity)
        _ = (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by field_simp [hd_pos.ne']
    have hbad_tot : ∑ i ∈ S_bad, |T i - L i| ≤
        (C_tail * d + 4) * (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) * (u + μk) := by
      have h1 := Finset.sum_le_sum hterm_bad
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1; linarith
    have hM_rpow : (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d) ≤
        (18 / η) ^ (1 / d) * (n : ℝ) ^ (2 - 1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) := by
      have hκn_pow : (κ : ℝ) ^ ((1 : ℝ) / 7) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hκ_le_n) (by norm_num)
      have hM_le_n : (M : ℝ) ≤ (18 / η) * (n : ℝ) ^ ((9 : ℝ) / 14) := by
        calc (M : ℝ) ≤ (18 / η) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 7) :=
              hM_le_real.trans (mul_le_mul_of_nonneg_left hκn_pow (by positivity))
          _ = (18 / η) * (n : ℝ) ^ ((9 : ℝ) / 14) := by
              rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
      have hMp := (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le_n hq0.le).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
      calc (n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d)
          ≤ (n : ℝ) ^ (2 - 2 / d) *
              ((18 / η) ^ (1 / d) * ((n : ℝ) ^ ((9 : ℝ) / 14)) ^ (1 / d)) :=
            mul_le_mul_of_nonneg_left hMp (by positivity)
        _ = (18 / η) ^ (1 / d) *
              ((n : ℝ) ^ (2 - 2 / d) * (n : ℝ) ^ (((9 : ℝ) / 14) * (1 / d))) := by
            rw [← Real.rpow_mul hn_pos.le]; ring
        _ = (18 / η) ^ (1 / d) * (n : ℝ) ^ (2 - 1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) := by
            rw [← Real.rpow_add hn_pos, mul_assoc ((18 / η) ^ (1 / d)),
              ← Real.rpow_add hn_pos]
            congr 2; field_simp [hd_pos.ne']; ring
    have hxi_n : (n : ℝ) ^ (2 - 1 / d) ≤
        (d / incompleteBeta d (1 / 4) (1 / 2)) * (xiSum n κ d k / d) := by
      rw [show (d / incompleteBeta d (1 / 4) (1 / 2)) * (xiSum n κ d k / d) =
          xiSum n κ d k / incompleteBeta d (1 / 4) (1 / 2) by
        field_simp [hd_pos.ne', hcd_pos.ne']]
      exact (le_div_iff₀ hcd_pos).mpr (by linarith)
    have hbad_tot' : ∑ i ∈ S_bad, |T i - L i| ≤
        (C_tail * d + 4) * ((n : ℝ) ^ (2 - 2 / d) * (M : ℝ) ^ (1 / d)) * (u + μk) :=
      hbad_tot.trans_eq (by ring)
    calc ∑ i ∈ S_bad, |T i - L i|
        ≤ (C_tail * d + 4) *
            ((18 / η) ^ (1 / d) * (n : ℝ) ^ (2 - 1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d))) *
            (u + μk) := hbad_tot'.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_rpow (by positivity)) (by positivity))
      _ ≤ (C_tail * d + 4) *
            ((18 / η) ^ (1 / d) *
              ((d / incompleteBeta d (1 / 4) (1 / 2)) * (xiSum n κ d k / d)) *
              (n : ℝ) ^ (-(5 : ℝ) / (14 * d))) * (u + μk) := by
          have hfac : (18 / η) ^ (1 / d) * (n : ℝ) ^ (2 - 1 / d) *
                (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) ≤
              (18 / η) ^ (1 / d) *
                ((d / incompleteBeta d (1 / 4) (1 / 2)) * (xiSum n κ d k / d)) *
                (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hxi_n (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
            (by positivity)
      _ = (((C_tail * d + 4) * d / incompleteBeta d (1 / 4) (1 / 2)) *
            (18 / η) ^ (1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d))) *
            ((xiSum n κ d k / d) * (u + μk)) := by ring
      _ ≤ (ε / 3) * ((xiSum n κ d k / d) * (u + μk)) :=
          mul_le_mul_of_nonneg_right hbad_eps
            (mul_nonneg (div_nonneg (xiSum_nonneg _ _ _ _) hd_pos.le) (by positivity))
  · change ∑ i ∈ S_bad, |T i - L i| ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (by linarith [hbad_eps, show (0 : ℝ) ≤
      ((C_tail * d + 4) * d / incompleteBeta d (1 / 4) (1 / 2)) *
        (18 / η) ^ (1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d)) by positivity])
      (mul_nonneg (div_nonneg (xiSum_nonneg _ _ _ _) hd_pos.le) (by positivity))

/-- Sharp linear approximation for the bulk martingale difference: for $d > 1$, $\alpha > 0$,
and $\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$, there exists a
non-negative sequence $\varepsilon_n \to 0$ such that on $\mathcal{A}_{n,k}$,
$|\widehat{\Delta}_{n,k} - (\Xi_k / d)(X_k - \mathbb{E} X_k)| \le \varepsilon_n (\Xi_k / d)
(X_k + \mathbb{E} X_k)$ almost surely across $k \in [\lambda_n, m_n]$. -/
theorem exists_tendsto_zero_abs_martingaleDiff_sub_le
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ᵐ ω ∂expResampleMeasure n, ω ∈ concEvent n (κ n) k →
          |martingaleDiff d α (κ n) k ω -
            (xiSum n (κ n) d k / d) * (expStep k ω - expStepMean n k)| ≤
            ε n * ((xiSum n (κ n) d k / d) * (expStep k ω + expStepMean n k)) := by
  refine exists_seq_tendsto_zero_of_forall_pos
    (P := fun n δ ↦ ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      ∀ᵐ ω ∂expResampleMeasure n, ω ∈ concEvent n (κ n) k →
        |martingaleDiff d α (κ n) k ω -
          (xiSum n (κ n) d k / d) * (expStep k ω - expStepMean n k)| ≤
          δ * ((xiSum n (κ n) d k / d) * (expStep k ω + expStepMean n k)))
    fun ε hε ↦ ?_
  have hd_pos : 0 < d := by linarith
  have hη_ev := tendsto_rpowRelErr_zero (d := d) |>.eventually
    (gt_mem_nhds (by positivity : 0 < ε / 3))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hη_ev
  set η : ℝ := min (δ / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_err : rpowRelErr d η ≤ ε / 3 := by
    refine (hδ ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨C_good, hCg_pos, hgood⟩ := integral_compl_goodResampleEvent_le
  obtain ⟨C_tail, hCt_pos, htail_gt⟩ := abs_integral_tail_gt_k_le hd
  set c_d : ℝ := incompleteBeta d (1 / 4) (1 / 2)
  have hcd_pos : 0 < c_d := incompleteBeta_quarter_half_pos hd
  set c_0 : ℝ := (Real.pi ^ 2 / 6) ^ (1 / d - 1)
  have hc0_pos : 0 < c_0 := Real.rpow_pos_of_pos (by positivity) _
  have hlog_inf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_rpow_inf : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 7)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp hlog_inf
  have hκ_inf : Tendsto (fun n : ℕ ↦ (κ n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hκ_log ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hlog_inf)
  have hκ_514 : Tendsto (fun n : ℕ ↦ (κ n : ℝ) ^ (-(5 : ℝ) / 14)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (κ n : ℝ) ^ (-(5 : ℝ) / 14)) =
      fun n : ℕ ↦ (κ n : ℝ) ^ (-(5 / 14 : ℝ)) from funext fun _ ↦ by ring_nf]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 14)).comp hκ_inf
  have hκ_1914 : Tendsto (fun n : ℕ ↦ (κ n : ℝ) ^ (-(19 : ℝ) / 14)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ (κ n : ℝ) ^ (-(19 : ℝ) / 14)) =
      fun n : ℕ ↦ (κ n : ℝ) ^ (-(19 / 14 : ℝ)) from funext fun _ ↦ by ring_nf]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 14)).comp hκ_inf
  have hgood_t : Tendsto (fun n : ℕ ↦ 2 * (C_good * d / c_0) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbad_t : Tendsto (fun n : ℕ ↦
      ((C_tail * d + 4) * d / c_d) * (18 / η) ^ (1 / d) * (n : ℝ) ^ (-(5 : ℝ) / (14 * d)))
      atTop (𝓝 0) := by
    rw [show -(5 : ℝ) / (14 * d) = -((5 : ℝ) / (14 * d)) by ring]
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < (5 : ℝ) / (14 * d))).comp
      tendsto_natCast_atTop_atTop).const_mul (((C_tail * d + 4) * d / c_d) * (18 / η) ^ (1 / d))
  filter_upwards [eventually_ge_atTop 16, hκ_log,
    hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hlog_rpow_inf.eventually_ge_atTop 10,
    hκ_514.eventually (gt_mem_nhds (by positivity : 0 < η / 48)),
    hκ_1914.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    hgood_t.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)),
    hbad_t.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with
      n hn16 hlog4 hκ_lt hlog10 hκ514 hκ1914 hgood_eps hbad_eps
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hlog14 : 14 ≤ Real.log (n : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hlog10 (by norm_num : (0 : ℝ) ≤ 7)
    rw [← Real.rpow_mul (by linarith [hlog_gt1] : (0 : ℝ) ≤ Real.log (n : ℝ))] at h1
    norm_num at h1; linarith
  have hκ1 : 1 ≤ κ n := by
    have : 1 < κ n := by exact_mod_cast lt_of_lt_of_le (one_lt_pow₀ hlog_gt1 (by norm_num)) hlog4
    omega
  have hκ_posR : (0 : ℝ) < (κ n : ℝ) := Nat.cast_pos.mpr hκ1
  have hκ_le_n : κ n ≤ n := by
    have : (κ n : ℝ) < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hκ_lt
    exact_mod_cast (by linarith : (κ n : ℝ) ≤ (n : ℝ))
  have hlam2 : 2 ≤ lambdaCutoff α n := by
    rw [lambdaCutoff_def]
    have hpow2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) := by
      calc (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n)) (by norm_num)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
              (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + α)
    exact_mod_cast le_trans hpow2 (Nat.le_ceil _)
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hkl, hkm⟩
  have hk2 : 2 ≤ k := le_trans hlam2 hkl
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hμk_pos : 0 < expStepMean n k := expStepMean_pos hk1 hkn
  have hμk_ge : (n : ℝ) ^ (-2 : ℝ) ≤ expStepMean n k := by
    have hm1 : expStepMean n 1 = (n : ℝ) ^ (-2 : ℝ) := by
      simp only [expStepMean_def, show 1 ≤ 1 ∧ 1 ≤ n from ⟨le_rfl, by omega⟩, and_self, ite_true,
        show n - 1 + 1 = n by omega]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    exact hm1 ▸ expStepMean_one_le hk1 hkn
  have hxi_ge_c0 : c_0 ≤ xiSum n (κ n) d k := by
    have hmean_pos : 0 < expMean n k := lt_of_lt_of_le
      (expStepMean_pos (n := n) (j := 1) le_rfl (by omega)) (by
        rw [expMean_def]
        exact Finset.single_le_sum (f := fun j ↦ expStepMean n j)
          (fun j _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity)
          (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
    exact (Real.rpow_le_rpow_of_nonpos hmean_pos (expMean_le_pi_sq_div_six n k)
      (by linarith [(div_lt_one hd_pos).mpr hd] : 1 / d - 1 ≤ 0)).trans (by
      rw [xiSum_def]
      exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (expMean_nonneg n j) _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hkm⟩))
  have hrad_bulk_le : concRadius n (κ n) (bulkCutoff n (κ n)) ≤ 1 := by
    rw [concRadius_def, bulkCutoff_def, show (n : ℝ) - ((n - κ n : ℕ) : ℝ) + 1 = (κ n : ℝ) + 1 by
      rw [Nat.cast_sub hκ_le_n]; ring]
    have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
    have hpow_le := Real.rpow_le_rpow_of_nonpos hκ_posR
      (by linarith : (κ n : ℝ) ≤ (κ n : ℝ) + 1) (by norm_num : -(3 : ℝ) / 2 ≤ 0)
    calc (2 : ℝ) ^ ((3 : ℝ) / 2) * ((κ n : ℝ) + 1) ^ (-(3 : ℝ) / 2) * (κ n : ℝ) ^ ((1 : ℝ) / 7)
        ≤ (3 * (κ n : ℝ) ^ (-(3 : ℝ) / 2)) * (κ n : ℝ) ^ ((1 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h23 hpow_le (by positivity) (by positivity))
            (by positivity)
      _ = 3 * (κ n : ℝ) ^ (-(19 : ℝ) / 14) := by
          rw [mul_assoc, ← Real.rpow_add hκ_posR]; congr 2; norm_num
      _ ≤ 1 := by linarith
  filter_upwards [ae_pos_expMatchedCost (n := n) (k := k - 1) (by omega) (by omega),
    ae_nonneg_expStep (n := n) k] with ω hA_pos hu_nn hconc
  set A : ℝ := expMatchedCost (k - 1) ω
  set u : ℝ := expStep k ω
  set μk : ℝ := expStepMean n k
  rcases mem_concEvent_iff.mp hconc with ⟨hck, hck1⟩
  have hu3 : u ≤ 3 := by
    have hrad_k1 := (concRadius_mono (by omega : k - 1 ≤ bulkCutoff n (κ n))
      (by simp [bulkCutoff_def])).trans hrad_bulk_le
    have hrad_k := (concRadius_mono hkm (by simp [bulkCutoff_def])).trans hrad_bulk_le
    have hμk_le1 : μk ≤ 1 := by
      simp only [μk, expStepMean_def, hk1, hkn, and_self, ite_true]
      exact inv_le_one_of_one_le₀ (by
        have : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega); nlinarith)
    have hmc_k_eq : expMatchedCost k ω = A + u := by
      dsimp [A, u]; rw [expMatchedCost_def, expMatchedCost_def,
        show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)]
      ring
    have hmean_k_eq : expMean n k = expMean n (k - 1) + μk := by
      dsimp [μk]
      rw [expMean_def, expMean_def,
        show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega)]
      ring
    linarith [(abs_le.mp hck).2, (abs_le.mp hck1).1]
  rw [martingaleDiff_eq_sum_integral_tail hd α hk1 hkl hkm hA_pos hu_nn]
  have hxi_lin : (xiSum n (κ n) d k / d) * (u - μk) =
      ∑ i ∈ Finset.Icc k (bulkCutoff n (κ n)),
        (1 / d) * (expMean n i) ^ (1 / d - 1) * (u - μk) := by
    rw [xiSum_def, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hxi_lin, ← Finset.sum_sub_distrib]
  let S : Finset ℕ := Finset.Icc k (bulkCutoff n (κ n))
  let T : ℕ → ℝ := fun i ↦ ∫ z, ((A + expTailSum k i z + u) ^ (1 / d) -
    (A + expTailSum k i z + expStepCopy k z) ^ (1 / d)) ∂expResampleMeasure n
  let L : ℕ → ℝ := fun i ↦ (1 / d) * (expMean n i) ^ (1 / d - 1) * (u - μk)
  let isGood : ℕ → Prop := fun i ↦ 4 * concRadius n (κ n) i ≤ η * expMean n i
  classical
  have hsplit : ∑ i ∈ S, |T i - L i| =
      (∑ i ∈ S.filter isGood, |T i - L i|) +
        ∑ i ∈ S.filter (fun i ↦ ¬ isGood i), |T i - L i| :=
    (Finset.sum_filter_add_sum_filter_not S isGood fun i ↦ |T i - L i|).symm
  have hsum_abs : |∑ i ∈ S, (T i - L i)| ≤ ∑ i ∈ S, |T i - L i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hgood_sum : ∑ i ∈ S.filter isGood, |T i - L i| ≤
      (2 * ε / 3) * ((xiSum n (κ n) d k / d) * (u + μk)) := by
    have hgood_term : ∀ i ∈ S.filter isGood, |T i - L i| ≤
        rpowRelErr d η * ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) +
          2 * C_good / (n : ℝ) ^ 4 := fun i hi ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1 with ⟨hki, him⟩
      have hin : i ≤ n := le_trans him (by simp [bulkCutoff_def])
      have hG_bd := goodResampleEvent_bounds hκ1 hk1 hki him hlog4 hlog14
        (Finset.mem_filter.mp hi).2 hck hck1
      have hsub_bd := abs_integral_tail_sub_linear_le hd hk1 hki hin hA_pos hu_nn hu3 hη0.le
        (by linarith [min_le_right (δ / 2) (1 / 4)])
        (measurableSet_goodResampleEvent n (κ n) k) hG_bd
      have h2n : 2 * (n : ℝ) ^ 2 * ∫ z, (goodResampleEvent n (κ n) k)ᶜ.indicator
            (fun z' ↦ 5 + expStepCopy k z') z ∂expResampleMeasure n ≤
          2 * C_good / (n : ℝ) ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left
          (hgood (by omega) hκ1 hk1 hkm hlog4 hlog10) (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
        refine hmul.trans_eq ?_; field_simp [hn_pos.ne']
      dsimp [T, L, μk] at hsub_bd ⊢
      exact hsub_bd.trans (add_le_add le_rfl h2n)
    have hsum_le := (Finset.sum_le_sum hgood_term).trans_eq Finset.sum_add_distrib
    have hp1 : ∑ i ∈ S.filter isGood,
          rpowRelErr d η * ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) ≤
        (ε / 3) * ((xiSum n (κ n) d k / d) * (u + μk)) := by
      have hsub_sum : ∑ i ∈ S.filter isGood,
            rpowRelErr d η * ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) ≤
          ∑ i ∈ S, rpowRelErr d η * ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          mul_nonneg (rpowRelErr_nonneg hd hη0.le (by linarith [min_le_right (δ / 2) (1 / 4)]))
            (by have := Real.rpow_nonneg (expMean_nonneg n i) (1 / d - 1); positivity)
      have hsum_eq : ∑ i ∈ S, rpowRelErr d η *
            ((1 / d) * (expMean n i) ^ (1 / d - 1) * (u + μk)) =
          rpowRelErr d η * ((xiSum n (κ n) d k / d) * (u + μk)) := by
        rw [← Finset.mul_sum, xiSum_def, Finset.sum_div, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      refine hsub_sum.trans (hsum_eq.symm ▸ mul_le_mul_of_nonneg_right hη_err ?_)
      exact mul_nonneg (div_nonneg (xiSum_nonneg _ _ _ _) hd_pos.le) (by positivity)
    have hp2 : ∑ _ ∈ S.filter isGood, (2 * C_good / (n : ℝ) ^ 4) ≤
        (ε / 3) * ((xiSum n (κ n) d k / d) * (u + μk)) := by
      have hcard : ((S.filter isGood).card : ℝ) ≤ (n : ℝ) := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) ?_
        rw [Nat.card_Icc]
        exact_mod_cast (by simp [bulkCutoff_def]; omega : bulkCutoff n (κ n) + 1 - k ≤ n)
      have h1 : ∑ _ ∈ S.filter isGood, (2 * C_good / (n : ℝ) ^ 4) ≤ 2 * C_good / (n : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
        field_simp [hn_pos.ne']
      have hlow : (c_0 / d) * (n : ℝ) ^ (-2 : ℝ) ≤ (xiSum n (κ n) d k / d) * (u + μk) :=
        mul_le_mul (div_le_div_of_nonneg_right hxi_ge_c0 hd_pos.le) (by linarith)
          (Real.rpow_nonneg hn_pos.le _) (div_nonneg (xiSum_nonneg _ _ _ _) hd_pos.le)
      have hlow_nn : 0 ≤ (c_0 / d) * (n : ℝ) ^ (-2 : ℝ) :=
        mul_nonneg (div_nonneg hc0_pos.le hd_pos.le) (Real.rpow_nonneg hn_pos.le _)
      have h2 : 2 * C_good / (n : ℝ) ^ 3 =
          (2 * (C_good * d / c_0) / (n : ℝ)) * ((c_0 / d) * (n : ℝ) ^ (-2 : ℝ)) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast]
        field_simp [hn_pos.ne', hc0_pos.ne', hd_pos.ne']
      exact h1.trans (h2 ▸ mul_le_mul hgood_eps.le hlow hlow_nn (by positivity))
    linarith
  have hbad_sum : ∑ i ∈ S.filter (fun i ↦ ¬ isGood i), |T i - L i| ≤
      (ε / 3) * ((xiSum n (κ n) d k / d) * (u + μk)) :=
    bad_index_sum_le hd hη0 hCt_pos hu_nn hμk_pos.le hn16 hκ1 hκ_le_n hk2 hkm hκ_lt.le
      hκ514.le hbad_eps.le
      (abs_integral_tail_eq_k_le hd hk1 hkn hA_pos hu_nn)
      (fun i hki hin ↦ htail_gt hk1 hki hin hA_pos hu_nn)
      (fun i ↦ by
        dsimp [L]; rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg one_pos.le hd_pos.le)
          (Real.rpow_nonneg (expMean_nonneg n i) _))]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          (mul_nonneg (div_nonneg one_pos.le hd_pos.le)
            (Real.rpow_nonneg (expMean_nonneg n i) _)))
  linarith

/-- Sharp pointwise quadratic variance-proxy approximation: for $d > 1$, $\alpha > 0$, and
$\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$, there exists a
non-negative sequence $\varepsilon_n \to 0$ such that on $\mathcal{A}_{n,k}$,
$|\widehat{\Delta}_{n,k}^2 - V_{n,k}| \le \varepsilon_n \widetilde{V}_{n,k}$ almost surely
across $k \in [\lambda_n, m_n]$. -/
theorem exists_tendsto_zero_martingaleDiff_sq_approx
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ᵐ ω ∂expResampleMeasure n, ω ∈ concEvent n (κ n) k →
          |(martingaleDiff d α (κ n) k ω) ^ 2 - varianceProxy d (κ n) k ω| ≤
            ε n * varianceProxyAux d (κ n) k ω := by
  obtain ⟨δ, hδ_nn, hδ_tend, hδ_ev⟩ :=
    exists_tendsto_zero_abs_martingaleDiff_sub_le hd hα0 hκ_log hκ_div
  refine ⟨fun n ↦ 2 * (δ n ^ 2 + 2 * δ n), fun n ↦ by positivity [hδ_nn n], ?_, ?_⟩
  · simpa using ((hδ_tend.pow 2).add (hδ_tend.const_mul 2)).const_mul 2
  filter_upwards [hδ_ev] with n h_all k hk
  filter_upwards [h_all k hk, ae_nonneg_expStep (n := n) k] with ω hlin hu_nn hconc
  have hlin' := hlin hconc
  set Δ : ℝ := martingaleDiff d α (κ n) k ω
  set L : ℝ := (xiSum n (κ n) d k / d) * (expStep k ω - expStepMean n k)
  set P : ℝ := (xiSum n (κ n) d k / d) * (expStep k ω + expStepMean n k)
  have hμk_nn : 0 ≤ expStepMean n k := by rw [expStepMean_def]; split_ifs <;> positivity
  have hP_nn : 0 ≤ P := mul_nonneg (div_nonneg (xiSum_nonneg _ _ _ _) (by linarith))
    (add_nonneg hu_nn hμk_nn)
  have hL_le_P : |L| ≤ P := by
    dsimp [L, P]
    rw [abs_mul, abs_of_nonneg (div_nonneg (xiSum_nonneg _ _ _ _) (by linarith))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (div_nonneg (xiSum_nonneg _ _ _ _) (by linarith))
  have hL_sq : L ^ 2 = varianceProxy d (κ n) k ω := by dsimp [L]; rw [varianceProxy_def]; ring
  have hP_sq : P ^ 2 ≤ 2 * varianceProxyAux d (κ n) k ω := by
    dsimp [P]; rw [varianceProxyAux_def]
    have h1 : (expStep k ω + expStepMean n k) ^ 2 ≤
        2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2) := by
      nlinarith [sq_nonneg (expStep k ω - expStepMean n k)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (xiSum n (κ n) d k / d))
    calc ((xiSum n (κ n) d k / d) * (expStep k ω + expStepMean n k)) ^ 2
        = (xiSum n (κ n) d k / d) ^ 2 * (expStep k ω + expStepMean n k) ^ 2 := by ring
      _ ≤ (xiSum n (κ n) d k / d) ^ 2 * (2 * ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2)) := h2
      _ = 2 * ((xiSum n (κ n) d k) ^ 2 / d ^ 2 *
            ((expStep k ω) ^ 2 + (expStepMean n k) ^ 2)) := by ring
  have hsum_le : |Δ + L| ≤ (δ n + 2) * P := by
    calc |Δ + L| = |(Δ - L) + 2 * L| := by ring_nf
      _ ≤ |Δ - L| + |2 * L| := abs_add_le _ _
      _ = |Δ - L| + 2 * |L| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ δ n * P + 2 * P := add_le_add hlin' (by linarith)
      _ = (δ n + 2) * P := by ring
  calc |Δ ^ 2 - varianceProxy d (κ n) k ω|
      = |(Δ - L) * (Δ + L)| := by rw [← hL_sq]; ring_nf
    _ = |Δ - L| * |Δ + L| := abs_mul _ _
    _ ≤ (δ n * P) * ((δ n + 2) * P) :=
        mul_le_mul hlin' hsum_le (abs_nonneg _) (mul_nonneg (hδ_nn n) hP_nn)
    _ = (δ n ^ 2 + 2 * δ n) * P ^ 2 := by ring
    _ ≤ (δ n ^ 2 + 2 * δ n) * (2 * varianceProxyAux d (κ n) k ω) :=
        mul_le_mul_of_nonneg_left hP_sq (by positivity [hδ_nn n])
    _ = 2 * (δ n ^ 2 + 2 * δ n) * varianceProxyAux d (κ n) k ω := by ring

/-- Global indicator-weighted quadratic variance-proxy approximation: for $d > 1$, $\alpha > 0$,
and $\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$, there exists a
non-negative sequence $\varepsilon_n \to 0$ such that
$|\mathbf{1}[\mathcal{A}_{n,k}]\widehat{\Delta}_{n,k}^2 - \mathbf{1}[\mathcal{A}_{n,k}] V_{n,k}|
\le \varepsilon_n \widetilde{V}_{n,k}$ almost surely across $k \in [\lambda_n, m_n]$. -/
theorem exists_tendsto_zero_martingaleDiff_sq_indicator_approx
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ᵐ ω ∂expResampleMeasure n,
          |(concEvent n (κ n) k).indicator
              (fun ω' ↦ (martingaleDiff d α (κ n) k ω') ^ 2) ω -
            (concEvent n (κ n) k).indicator (varianceProxy d (κ n) k) ω| ≤
            ε n * varianceProxyAux d (κ n) k ω := by
  obtain ⟨ε, hε_nn, hε_tend, hε_ev⟩ :=
    exists_tendsto_zero_martingaleDiff_sq_approx hd hα0 hκ_log hκ_div
  refine ⟨ε, hε_nn, hε_tend, ?_⟩
  filter_upwards [hε_ev] with n h_all k hk
  filter_upwards [h_all k hk] with ω hω
  by_cases hconc : ω ∈ concEvent n (κ n) k
  · rw [indicator_of_mem hconc, indicator_of_mem hconc]; exact hω hconc
  · rw [indicator_of_notMem hconc, indicator_of_notMem hconc, sub_self, abs_zero]
    exact mul_nonneg (hε_nn n) (varianceProxyAux_nonneg d (κ n) k ω)

/-- Integrated $L^1$ variance-proxy approximation on $\mathcal{A}_{n,k}$: for $d > 1$,
$\alpha > 0$, and $\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$,
there exists a non-negative sequence $\varepsilon_n \to 0$ such that
$|\mathbb{E}[\mathbf{1}[\mathcal{A}_{n,k}]\widehat{\Delta}_{n,k}^2] -
\mathbb{E}[\mathbf{1}[\mathcal{A}_{n,k}] V_{n,k}]| \le \varepsilon_n \mathbb{E} V_{n,k}$
across $k \in [\lambda_n, m_n]$. -/
theorem exists_tendsto_zero_abs_integral_indicator_martingaleDiff_sq_sub_le
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        |∫ ω, (concEvent n (κ n) k).indicator
            (fun ω' ↦ (martingaleDiff d α (κ n) k ω') ^ 2) ω ∂expResampleMeasure n -
          ∫ ω, (concEvent n (κ n) k).indicator
            (varianceProxy d (κ n) k) ω ∂expResampleMeasure n| ≤
          ε n * ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n := by
  obtain ⟨ε, hε_nn, hε_tend, hε_ev⟩ :=
    exists_tendsto_zero_martingaleDiff_sq_indicator_approx hd hα0 hκ_log hκ_div
  refine ⟨fun n ↦ 3 * ε n, fun n ↦ by positivity [hε_nn n], ?_, ?_⟩
  · simpa using hε_tend.const_mul 3
  filter_upwards [eventually_ge_atTop 1, hε_ev] with n hn1 h_all k hk
  rcases Finset.mem_Icc.mp hk with ⟨hkl, hkm⟩
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hk1 : 1 ≤ k := by
    have hlam1 : 1 ≤ lambdaCutoff α n := by
      rw [lambdaCutoff_def]
      exact_mod_cast (Nat.one_le_cast.mp (by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
        exact le_trans (Real.one_le_rpow this (by linarith)) (Nat.le_ceil _)))
    omega
  have hA_m : MeasurableSet (concEvent n (κ n) k) := measurableSet_concEvent (κ n) k
  let f : ExpResampleSample n → ℝ :=
    (concEvent n (κ n) k).indicator (fun ω' ↦ (martingaleDiff d α (κ n) k ω') ^ 2)
  let g : ExpResampleSample n → ℝ :=
    (concEvent n (κ n) k).indicator (varianceProxy d (κ n) k)
  have hg_int : Integrable g (expResampleMeasure n) :=
    (integrable_varianceProxy_all n (κ n) k d).indicator hA_m
  have hf_meas : AEStronglyMeasurable f (expResampleMeasure n) :=
    (((stronglyMeasurable_martingaleDiff d α (κ n) k).pow 2).indicator hA_m).aestronglyMeasurable
  have hf_int : Integrable f (expResampleMeasure n) := by
    refine (hg_int.add ((integrable_varianceProxyAux n (κ n) k d).const_mul (ε n))).mono'
      hf_meas ?_
    filter_upwards [h_all k hk] with ω hω
    have hg_nn : 0 ≤ g ω := indicator_nonneg (fun _ _ ↦ by rw [varianceProxy_def]; positivity) _
    have hf_nn : 0 ≤ f ω := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    change ‖f ω‖ ≤ g ω + ε n * varianceProxyAux d (κ n) k ω
    rw [Real.norm_of_nonneg hf_nn]; linarith [(abs_le.mp hω).2]
  have hsub_int : Integrable (fun ω ↦ f ω - g ω) (expResampleMeasure n) := hf_int.sub hg_int
  calc |∫ ω, f ω ∂expResampleMeasure n - ∫ ω, g ω ∂expResampleMeasure n|
      = ‖∫ ω, (f ω - g ω) ∂expResampleMeasure n‖ := by
        rw [integral_sub hf_int hg_int, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖f ω - g ω‖ ∂expResampleMeasure n := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ε n * varianceProxyAux d (κ n) k ω ∂expResampleMeasure n :=
        integral_mono_ae hsub_int.norm
          ((integrable_varianceProxyAux n (κ n) k d).const_mul (ε n))
          (by filter_upwards [h_all k hk] with ω hω; simpa [Real.norm_eq_abs] using hω)
    _ = ε n * ∫ ω, varianceProxyAux d (κ n) k ω ∂expResampleMeasure n := integral_const_mul _ _
    _ = (3 * ε n) * ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n := by
        rw [integral_varianceProxyAux_eq_three_mul d hk1 hkn]; ring

/-- Pointwise domination of the uncentered companion by $3(V_{n,k} + \mathbb{E} V_{n,k})$:
for $1 \le k \le n$,
$\widetilde{V}_{n,k}(\omega) \le 3 (V_{n,k}(\omega) + \mathbb{E} V_{n,k})$. -/
theorem varianceProxyAux_le_three_mul_add_integral {n κ k : ℕ} {d : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : ExpResampleSample n) :
    varianceProxyAux d κ k ω ≤
      3 * (varianceProxy d κ k ω + ∫ z, varianceProxy d κ k z ∂expResampleMeasure n) := by
  rw [varianceProxyAux_def, varianceProxy_def, integral_varianceProxy d hk1 hkn]
  have hμ : expStepMean n k = (((n - k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    simp [expStepMean_def, hk1, hkn]
  have hint_eq : (xiSum n κ d k) ^ 2 / (d ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 4) =
      (xiSum n κ d k) ^ 2 / d ^ 2 * (expStepMean n k) ^ 2 := by
    rw [hμ, inv_pow, show (((n - k + 1 : ℕ) : ℝ) ^ 2) ^ 2 = ((n - k + 1 : ℕ) : ℝ) ^ 4 by ring,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hint_eq, ← mul_add, ← mul_assoc,
    mul_comm (3 : ℝ) ((xiSum n κ d k) ^ 2 / d ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (2 * expStep k ω - 3 * expStepMean n k), sq_nonneg (expStepMean n k)]

/-- Literal Proposition 3.3 (`\label{Ldel}`, equation `\label{Du}`): for $d > 1$, $\alpha > 0$,
and $\kappa_n$ with $(\log n)^4 \le \kappa_n$ eventually and $\kappa_n / n \to 0$, there exists a
non-negative sequence $\varepsilon_n \to 0$ such that almost surely across
$k \in [\lambda_n, m_n]$,
$\mathbf{1}[\mathcal{A}_{n,k}] |\widehat{\Delta}_{n,k}^2 - V_{n,k}| \le
\varepsilon_n (V_{n,k} + \mathbb{E} V_{n,k})$. -/
theorem exists_tendsto_zero_indicator_martingaleDiff_sq_sub_le
    {d α : ℝ} (hd : 1 < d) (hα0 : 0 < α) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_div : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∀ᵐ ω ∂expResampleMeasure n,
          (concEvent n (κ n) k).indicator
            (fun ω' ↦ |(martingaleDiff d α (κ n) k ω') ^ 2 -
              varianceProxy d (κ n) k ω'|) ω ≤
          ε n * (varianceProxy d (κ n) k ω +
            ∫ z, varianceProxy d (κ n) k z ∂expResampleMeasure n) := by
  obtain ⟨ε, hε_nn, hε_tend, hε_ev⟩ :=
    exists_tendsto_zero_martingaleDiff_sq_approx hd hα0 hκ_log hκ_div
  refine ⟨fun n ↦ 3 * ε n, fun n ↦ by positivity [hε_nn n], ?_, ?_⟩
  · simpa using hε_tend.const_mul 3
  filter_upwards [eventually_ge_atTop 1, hε_ev] with n hn1 h_all k hk
  rcases Finset.mem_Icc.mp hk with ⟨hkl, hkm⟩
  have hkn : k ≤ n := le_trans hkm (by simp [bulkCutoff_def])
  have hk1 : 1 ≤ k := by
    have hlam1 : 1 ≤ lambdaCutoff α n := by
      rw [lambdaCutoff_def]
      exact_mod_cast (Nat.one_le_cast.mp (by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
        exact le_trans (Real.one_le_rpow this (by linarith)) (Nat.le_ceil _)))
    omega
  filter_upwards [h_all k hk] with ω hω
  have hV_nn : 0 ≤ varianceProxy d (κ n) k ω := by rw [varianceProxy_def]; positivity
  have hEV_nn : 0 ≤ ∫ z, varianceProxy d (κ n) k z ∂expResampleMeasure n :=
    integral_nonneg fun z ↦ by rw [varianceProxy_def]; positivity
  by_cases hconc : ω ∈ concEvent n (κ n) k
  · rw [indicator_of_mem hconc]
    calc |(martingaleDiff d α (κ n) k ω) ^ 2 - varianceProxy d (κ n) k ω|
        ≤ ε n * varianceProxyAux d (κ n) k ω := hω hconc
      _ ≤ ε n * (3 * (varianceProxy d (κ n) k ω +
            ∫ z, varianceProxy d (κ n) k z ∂expResampleMeasure n)) :=
          mul_le_mul_of_nonneg_left (varianceProxyAux_le_three_mul_add_integral hk1 hkn ω)
            (hε_nn n)
      _ = (3 * ε n) * (varianceProxy d (κ n) k ω +
            ∫ z, varianceProxy d (κ n) k z ∂expResampleMeasure n) := by ring
  · rw [indicator_of_notMem hconc]
    exact mul_nonneg (mul_nonneg (by norm_num) (hε_nn n)) (add_nonneg hV_nn hEV_nn)

end Papers.arxiv_2510_22701
