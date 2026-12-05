module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.GeneralOpt
public import Papers.arxiv_2509_18709.CensoredBase
public import Papers.arxiv_2509_18709.CensoredWitness
public import Papers.arxiv_2509_18709.CensoredAlg
public import Papers.arxiv_2509_18709.CensoredGeneral

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Censored Nonstationary Newsvendor: PL Regret Guarantees and Section 4 Exports

Completes Section `\ref{sec:censored}` and Section `\ref{sec: Proofs Omitted in sec:censored}` of
`arXiv:2509.18709v1`, re-exporting `CensoredBase`, `CensoredWitness`, `CensoredAlg`, and
`CensoredGeneral`, and proving:
* High-probability and expected dynamic regret upper bounds under global minimal separation / PL for
  sequential censored-feedback repaired Algorithm 2 (`thm_censored_nvp_ub_pl`,
  `expected_regret_censored_nvp_ub_pl`, `\label{thm:censored-nvp-ub-pl}`,
  `\label{alg:saacensored}`), discrete lost-sale feedback (`thm_censored_nvp_ub_pl_lostSale`,
  `expected_regret_censored_nvp_ub_pl_lostSale`), and the uncensored `alg2Rep` surrogate
  (`thm_censored_nvp_ub_pl_rep`, `expected_regret_censored_nvp_ub_pl_rep`).
* Counterexamples (`not_thm_censored_nvp_ub_pl_sqrt_log`,
  `not_thm_censored_nvp_ub_pl_sqrt_log_printed`) refuting the printed
  `\ln T \ln^{1/2}(2 T^2 / \delta)` total-variation dependence in
  `\label{thm:censored-nvp-ub-pl}` (2) (`main.tex:866`) directly for `alg2RepCensoredDecision`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 7. Dynamic Regret under Global Minimal Separation / PL (`\label{thm:censored-nvp-ub-pl}`) -/

section RegretPL

private lemma two_le_log_two_mul_sq_div {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 2 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hexp := Real.exp_one_lt_d9
  have h2 : Real.exp 2 < (2.7182818286 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by norm_num)
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have h8 : 8 ≤ 2 * (T : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  linarith [show (2.7182818286 : ℝ) ^ 2 < 8 by norm_num]

private lemma thirteen_twentieths_le_log_two : (13 : ℝ) / 20 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le zero_lt_two]
  have hexp := Real.exp_one_lt_d9
  have hpow : (Real.exp ((13 : ℝ) / 20)) ^ (20 : ℕ) < (68 / 25 : ℝ) ^ (13 : ℕ) := by
    rw [← Real.exp_nat_mul, show (20 : ℕ) * ((13 : ℝ) / 20) = (13 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
  have hnum : (68 / 25 : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
  by_contra! hgt
  exact not_lt_of_ge (pow_le_pow_left₀ zero_le_two hgt.le 20) (hpow.trans hnum)

private lemma sqrt_div_le_mul_sqrt_div {L a b r : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (hba : b ≤ r ^ 2 * a) : Real.sqrt (L / a) ≤ r * Real.sqrt (L / b) := by
  have hsq : Real.sqrt (L / a) ≤ Real.sqrt (r ^ 2 * (L / b)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ ha, show r ^ 2 * (L / b) * a = (r ^ 2 * a * L) / b by ring, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right hba hL]
  rwa [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at hsq

private lemma abs_newsvendorGrad_alg2RepDecision_le_pl_far {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hG : ∀ k < T, IsProbabilityMeasure (G k))
    (hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ k < T, Continuous (cdf (G k)))
    {d : ℕ → ℝ} (hgood : ∀ s t, s ≤ t → t < T →
      ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : ∀ (k : Fin Q.numParts) {a b' c : ℕ}, Q.partStart k ≤ a → a ≤ b' → b' ≤ c →
      c < Q.partEnd k → ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G c) y| ≤
        cAvg * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ)))
    (τ : Fin (alg2RepEpochPartition T xBar h b δ d).numParts) {u : ℕ} (hu_T : u < T)
    (hu_P : (alg2RepEpochPartition T xBar h b δ d).partStart τ + 8 ≤ u)
    (hu_lt : u < (alg2RepEpochPartition T xBar h b δ d).partEnd τ)
    (hu_R : (refinePartitions (alg2RepEpochPartition T xBar h b δ d) Q).partStart
      ((refinePartitions (alg2RepEpochPartition T xBar h b δ d) Q).partIndex hu_T) + 8 ≤ u) :
    let P := alg2RepEpochPartition T xBar h b δ d
    let R := refinePartitions P Q
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    |newsvendorGrad h b (G u) (alg2RepDecision T xBar h b δ d u)| ≤
      (h + b) * ((123 / 28) * Real.sqrt (L / ((u - P.partStart τ : ℕ) : ℝ)) +
        (45 / 14 + cAvg) *
          Real.sqrt (L / ((u - R.partStart (R.partIndex hu_T) + 1 : ℕ) : ℝ))) := by
  intro P R L
  have _ : IsProbabilityMeasure (G u) := hG u hu_T
  let l := P.partStart τ; let t := u - 1; let m := R.partIndex hu_T; let s := R.partStart m
  have hu_P' : l + 8 ≤ u := hu_P
  have hu_R' : s + 8 ≤ u := hu_R
  have hlt : l ≤ t := by dsimp [t]; omega
  have hlt_strict : l < t := by dsimp [t]; omega
  have htu : t + 1 = u := by dsimp [t]; omega
  have hst : s ≤ t := by dsimp [t]; omega
  have htu_le : t ≤ u := by dsimp [t]; omega
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  have hL_ge2 := two_le_log_two_mul_sq_div hT hδ0 hδ1
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  have hnot_res := not_alg2RepRestartAt_of_interior (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := δ) (D := d) τ hlt (htu.symm ▸ hu_lt)
  have hstart_t : alg2RepEpochStart T xBar h b δ d t = l :=
    alg2RepEpochStart_eq_partStart τ hlt (by dsimp [t]; omega)
  have hstart_u : alg2RepEpochStart T xBar h b δ d u = l :=
    alg2RepEpochStart_eq_partStart τ (by omega) hu_lt
  let X' := alg2ActiveSet T xBar h b δ d l u
  have hact_u : alg2RepActiveSet T xBar h b δ d u = X' := by rw [alg2RepActiveSet_eq, hstart_u]
  have hX'_eq : {y ∈ alg2RepActiveSet T xBar h b δ d t |
      empGradInterval (newsvendorSubgrad h b) d l t y ≤
        2 * (h + b) * Real.sqrt (L / ((t - l + 1 : ℕ) : ℝ))} = X' := by
    rw [alg2RepActiveSet_eq, hstart_t]
    dsimp only [X', L]
    rw [← htu, alg2ActiveSet_succ_of_ge hlt]
  have hx_u_eq : alg2RepDecision T xBar h b δ d u = sSup X' := by rw [alg2RepDecision_def, hact_u]
  have hX'_ne : X'.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hem; apply hnot_res
    rw [alg2RepRestartAt_iff]; dsimp only; rw [hstart_t]
    dsimp only [L] at hX'_eq; rw [hX'_eq]; exact Or.inl hem
  have hx_u_mem : sSup X' ∈ Set.Icc 0 xBar := sSup_alg2ActiveSet_mem_Icc hX'_ne
  have hgrad_lower : -2 * (h + b) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) ≤
      empGradInterval (newsvendorSubgrad h b) d l t (sSup X') := by
    by_contra! hlt_g; apply hnot_res
    rw [alg2RepRestartAt_iff]; dsimp only; rw [hstart_t]
    dsimp only [L] at hX'_eq hlt_g
    rw [hX'_eq, show t - l + 1 = u - l by omega]
    exact Or.inr (Or.inr ⟨hlt, hlt_g⟩)
  have hgrad_upper_Ico : ∀ y ∈ Set.Ico 0 (sSup X'),
      empGradInterval (newsvendorSubgrad h b) d l t y ≤
        2 * (h + b) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hX'_ne hy.2
    have hy_in : y ∈ alg2ActiveSet T xBar h b δ d l u := alg2ActiveSet_downward hhb hz hy.1 hyz.le
    rw [← htu, mem_alg2ActiveSet_iff] at hy_in
    simpa [L, show t - l + 1 = u - l by omega] using
      hy_in.2 t (Finset.mem_Ico.mpr ⟨hlt, Nat.lt_succ_self t⟩)
  let B : ℝ := (67 / 28) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) +
    (45 / 14 + cAvg) * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ))
  have hcdf_close : ∀ y ∈ Set.Icc 0 (sSup X'), |empCdfInterval d l t y - cdf (G u) y| ≤ B := by
    intro y hy
    have hidx := R.partIndex_spec hu_T
    obtain ⟨τ', hτ1, hτ2⟩ := refinePartitions_sub_left P Q m
    obtain ⟨k, hk1, hk2⟩ := refinePartitions_sub_right P Q m
    have hτ_eq := P.part_unique_of_mem ⟨hτ1.trans hidx.1, lt_of_lt_of_le hidx.2 hτ2⟩
      ⟨by omega, hu_lt⟩
    rw [hτ_eq] at hτ1
    have hpred : |empCdfInterval d l t y - empCdfInterval d l (t - 1) y| ≤
        (1 / 4) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) := by
      refine (abs_empCdfInterval_sub_pred_le d hlt y).trans ?_
      rw [show t - l + 1 = u - l by omega]
      have hul_pos : (0 : ℝ) < ((u - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hul_ge8 : (8 : ℝ) ≤ ((u - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ u - l)
      have hsq : (((u - l : ℕ) : ℝ)⁻¹) ^ 2 ≤
          ((1 / 4 : ℝ) * Real.sqrt (L / ((u - l : ℕ) : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, inv_eq_one_div,
          div_le_iff₀ (sq_pos_of_pos hul_pos),
          show (1 / 4 : ℝ) ^ 2 * (L / ((u - l : ℕ) : ℝ)) * ((u - l : ℕ) : ℝ) ^ 2 =
            (1 / 16 : ℝ) * L * ((u - l : ℕ) : ℝ) by field_simp [hul_pos.ne']; ring]
        nlinarith
      exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((u - l : ℕ) : ℝ)⁻¹)) ▸
        (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity))
    have hx_u_le_t : sSup X' ≤ alg2RepDecision T xBar h b δ d t := by
      rw [alg2RepDecision_def, alg2RepActiveSet_eq, hstart_t]
      exact csSup_le_csSup
        ⟨xBar, fun _ hz ↦ (alg2ActiveSet_subset_Icc T xBar h b δ d l t hz).2⟩
        hX'_ne (by dsimp only [X']; rw [← htu]; exact alg2ActiveSet_antitone (Nat.le_succ t))
    have hy_t : y ∈ Set.Icc 0 (alg2RepDecision T xBar h b δ d t) := ⟨hy.1, hy.2.trans hx_u_le_t⟩
    have hls : l ≤ s := hτ1
    have hno_ks : ¬ (detectThreshold T δ (t - l) (t - s + 1) <
        empKsDiffOn d (alg2RepDecision T xBar h b δ d t) l (t - 1) s t) := fun hgt ↦
      hnot_res (by
        rw [alg2RepRestartAt_iff]; dsimp only; rw [← alg2RepDecision_def, hstart_t]
        dsimp only [L] at hX'_eq; rw [hX'_eq]
        exact Or.inr (Or.inl ⟨hlt_strict, s, Finset.mem_Icc.mpr ⟨hls, hst⟩, hgt⟩))
    push Not at hno_ks
    have hks1 := (abs_empCdf_sub_le_empKsDiffOn d hy_t l (t - 1) s t).trans hno_ks
    rw [detectThreshold_def] at hks1
    have hsc_l : Real.sqrt (L / ((t - l : ℕ) : ℝ)) ≤
        (15 / 14) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) := by
      refine sqrt_div_le_mul_sqrt_div hL_nn (Nat.cast_pos.mpr (by omega))
        (Nat.cast_pos.mpr (by omega)) (by norm_num) ?_
      have h1 : (8 : ℝ) * ((t - l : ℕ) : ℝ) ≥ 7 * ((u - l : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [t]; omega : 7 * (u - l) ≤ 8 * (t - l))
      nlinarith
    have hsc_s : Real.sqrt (L / ((t - s + 1 : ℕ) : ℝ)) ≤
        (15 / 14) * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := by
      refine sqrt_div_le_mul_sqrt_div hL_nn (Nat.cast_pos.mpr (by omega))
        (Nat.cast_pos.mpr (by omega)) (by norm_num) ?_
      have h1 : (9 : ℝ) * ((t - s + 1 : ℕ) : ℝ) ≥ 8 * ((u - s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [t]; omega : 8 * (u - s + 1) ≤ 9 * (t - s + 1))
      nlinarith
    have hks_st := (abs_empCdf_sub_avgCdf_le_ksSupInterval d G s t y).trans
      (hgood s t hst (htu_le.trans_lt hu_T))
    have havg_st : |avgCdfInterval G s t y - cdf (G u) y| ≤
        cAvg * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) :=
      hAvg k hk1 hst htu_le (lt_of_lt_of_le hidx.2 hk2) y
    have hnn2 : 0 ≤ Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
    have htri0 := abs_sub_le (empCdfInterval d l t y) (empCdfInterval d s t y) (cdf (G u) y)
    have htri1 := abs_sub_le (empCdfInterval d l t y) (empCdfInterval d l (t - 1) y)
      (empCdfInterval d s t y)
    have htri2 := abs_sub_le (empCdfInterval d s t y) (avgCdfInterval G s t y) (cdf (G u) y)
    dsimp [B, L] at hpred hks1 hks_st havg_st hsc_l hsc_s hnn2 ⊢; linarith
  have hgrad_lb : -((h + b) * (2 * Real.sqrt (L / ((u - l : ℕ) : ℝ)) + B)) ≤
      newsvendorGrad h b (G u) (sSup X') := by
    have hcdf_x := (abs_le.mp (hcdf_close (sSup X') ⟨hx_u_mem.1, le_rfl⟩)).2
    rw [empGradInterval_newsvendorSubgrad h b d hlt (sSup X')] at hgrad_lower
    rw [newsvendorGrad_def]; nlinarith
  have hgrad_ub : newsvendorGrad h b (G u) (sSup X') ≤
      (h + b) * (2 * Real.sqrt (L / ((u - l : ℕ) : ℝ)) + B) := by
    rcases eq_or_lt_of_le hx_u_mem.1 with hzero | hpos
    · rw [← hzero, newsvendorGrad_def,
        (cdf_eq_zero_and_xBar_of_continuous (hsupp u hu_T) (hcont u hu_T)).1, mul_zero, zero_sub]
      have hnn : 0 ≤ (h + b) * (2 * Real.sqrt (L / ((u - l : ℕ) : ℝ)) + B) := by
        dsimp [B]; positivity
      linarith
    · obtain ⟨v, _, hv_lt, hv_lim⟩ := exists_seq_strictMono_tendsto (sSup X')
      have hev_pos : ∀ᶠ n in atTop, 0 < v n := hv_lim.eventually (eventually_gt_nhds hpos)
      have hev_le : ∀ᶠ n in atTop, newsvendorGrad h b (G u) (v n) ≤
          (h + b) * (2 * Real.sqrt (L / ((u - l : ℕ) : ℝ)) + B) :=
        hev_pos.mono fun n hvn0 ↦ by
          have hg_emp := hgrad_upper_Ico (v n) ⟨hvn0.le, hv_lt n⟩
          rw [empGradInterval_newsvendorSubgrad h b d hlt (v n)] at hg_emp
          have hcdf_n := (abs_le.mp (hcdf_close (v n) ⟨hvn0.le, (hv_lt n).le⟩)).1
          rw [newsvendorGrad_def]; nlinarith
      have hgrad_cont : Continuous (newsvendorGrad h b (G u)) :=
        (continuous_const.mul (hcont u hu_T)).sub continuous_const
      exact le_of_tendsto ((hgrad_cont.tendsto (sSup X')).comp hv_lim) hev_le
  rw [hx_u_eq, abs_le]
  refine ⟨?_, ?_⟩ <;> (dsimp [B, l, s, m] at hgrad_lb hgrad_ub ⊢; linarith)

private lemma sum_censored_pl_regret_of_avg_bound {T : ℕ} (hT : 2 ≤ T) {α xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ k < T, IsProbabilityMeasure (G k))
    (hsep : ∀ k < T, IsGlobalMinSep α xBar (G k))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {d : ℕ → ℝ} (hgood : ∀ s t, s ≤ t → t < T →
      ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : ∀ (k : Fin Q.numParts) {a b' c : ℕ}, Q.partStart k ≤ a → a ≤ b' → b' ≤ c →
      c < Q.partEnd k → ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G c) y| ≤
        cAvg * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ))) :
    let P := alg2RepEpochPartition T xBar h b δ d
    let R := refinePartitions P Q
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x) (alg2RepDecision T xBar h b δ d) xStar T ≤
      8 * ((h + b) / α) * (P.numParts : ℝ) + 8 * ((h + b) / α) * (R.numParts : ℝ) +
        ((h + b) / α) * L * ((123 / 28) ^ 2 *
            (∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ))) +
          (45 / 14 + cAvg) ^ 2 *
            (∑ m : Fin R.numParts, (1 + Real.log (R.partLen m : ℝ)))) := by
  intro P R L
  have hL_ge2 := two_le_log_two_mul_sq_div hT hδ0 hδ1
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  have hα : 0 < α := (hsep 0 (by omega)).1
  have hαx : α * xBar ≤ 1 := (hsep 0 (by omega)).alpha_mul_xBar_le_one
  have hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0 := fun k hk ↦ (hsep k hk).2.2.1
  have hcont : ∀ k < T, Continuous (cdf (G k)) := fun k hk ↦ (hsep k hk).2.2.2.1
  let c : ℝ := (h + b) / α
  have hc_ge : 0 ≤ c := div_nonneg hhb hα.le
  let reg : ℕ → ℝ := fun u ↦
    newsvendorCost h b (G u) (alg2RepDecision T xBar h b δ d u) - newsvendorCost h b (G u) (xStar u)
  have hreg_le_c : ∀ u < T, reg u ≤ c := fun u hu_T ↦ by
    have _ : IsProbabilityMeasure (G u) := hG u hu_T
    have h1 := newsvendorCost_sub_le_xBar_mul_hb (y := xStar u) hh hb hxBar (hsupp u hu_T)
      (alg2RepDecision_mem_Icc (T := T) (h := h) (b := b) (δ := δ) hxBar d u)
    have h2 : xBar * (h + b) ≤ c := by dsimp [c]; rw [le_div_iff₀ hα]; nlinarith
    exact h1.trans h2
  let initP : ℕ → ℝ := fun u ↦
    if hu : u < T then (if u < P.partStart (P.partIndex hu) + 8 then c else 0) else 0
  let initR : ℕ → ℝ := fun u ↦
    if hu : u < T then (if u < R.partStart (R.partIndex hu) + 8 then c else 0) else 0
  let termP : ℕ → ℝ := fun u ↦
    if hu : u < T then
      (if P.partStart (P.partIndex hu) + 1 ≤ u then
        c * L * (123 / 28) ^ 2 * (((u - P.partStart (P.partIndex hu) : ℕ) : ℝ))⁻¹ else 0)
    else 0
  let termR : ℕ → ℝ := fun u ↦
    if hu : u < T then
      c * L * (45 / 14 + cAvg) ^ 2 * (((u - R.partStart (R.partIndex hu) + 1 : ℕ) : ℝ))⁻¹
    else 0
  have hstep : ∀ u ∈ Finset.range T, reg u ≤ initP u + initR u + termP u + termR u := by
    intro u hu_mem
    have hu_T : u < T := Finset.mem_range.mp hu_mem
    have hP_nn : 0 ≤ termP u := by dsimp [termP]; split_ifs <;> positivity
    have hR_nn : 0 ≤ termR u := by dsimp [termR]; split_ifs; positivity
    have hiP_nn : 0 ≤ initP u := by dsimp [initP]; split_ifs <;> positivity
    have hiR_nn : 0 ≤ initR u := by dsimp [initR]; split_ifs <;> positivity
    by_cases h1 : u < P.partStart (P.partIndex hu_T) + 8
    · have : initP u = c := by simp [initP, hu_T, h1]
      linarith [hreg_le_c u hu_T]
    · by_cases h2 : u < R.partStart (R.partIndex hu_T) + 8
      · have : initR u = c := by simp [initR, hu_T, h2]
        linarith [hreg_le_c u hu_T]
      · push Not at h1 h2
        let τ := P.partIndex hu_T
        have hspec := P.partIndex_spec hu_T
        have hu1 : P.partStart τ + 1 ≤ u := by dsimp [τ]; omega
        rcases eq_or_lt_of_le hhb with hhb0 | hhb_pos
        · have hh0 : h = 0 := by linarith
          have hb0 : b = 0 := by linarith
          have hr0 : reg u = 0 := by simp [reg, newsvendorCost_def, newsvendorLoss_def, hh0, hb0]
          linarith
        · have _ : IsProbabilityMeasure (G u) := hG u hu_T
          have hpl := (hsep u hu_T).pl_inequality hh hb
            (alg2RepDecision_mem_Icc (T := T) (h := h) (b := b) (δ := δ) hxBar d u)
            (hxStar u hu_T)
          have hg := abs_newsvendorGrad_alg2RepDecision_le_pl_far hT hδ0 hδ1 hh hb hG hsupp
            hcont hgood Q hc_nn hAvg τ hu_T h1 hspec.2 h2
          let A : ℝ := (123 / 28) * Real.sqrt (L / ((u - P.partStart τ : ℕ) : ℝ))
          let B : ℝ := (45 / 14 + cAvg) *
            Real.sqrt (L / ((u - R.partStart (R.partIndex hu_T) + 1 : ℕ) : ℝ))
          have hsq_le : (newsvendorGrad h b (G u) (alg2RepDecision T xBar h b δ d u)) ^ 2 ≤
              (h + b) ^ 2 * (2 * A ^ 2 + 2 * B ^ 2) := by
            have hAB_nn : 0 ≤ (h + b) * (A + B) := by dsimp [A, B]; positivity
            have hsq1 : (newsvendorGrad h b (G u) (alg2RepDecision T xBar h b δ d u)) ^ 2 ≤
                ((h + b) * (A + B)) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg hAB_nn]
                dsimp only [A, B, P, R, L, τ] at hg ⊢; exact hg)
            nlinarith [sq_nonneg (A - B), sq_nonneg (h + b)]
          have hA_sq : A ^ 2 = (123 / 28) ^ 2 * (L * (((u - P.partStart τ : ℕ) : ℝ))⁻¹) := by
            dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hB_sq : B ^ 2 = (45 / 14 + cAvg) ^ 2 *
              (L * (((u - R.partStart (R.partIndex hu_T) + 1 : ℕ) : ℝ))⁻¹) := by
            dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hdiv_eq : (2 * α * (h + b))⁻¹ * ((h + b) ^ 2 * (2 * A ^ 2 + 2 * B ^ 2)) =
              c * (A ^ 2 + B ^ 2) := by
            dsimp only [c]; field_simp [hα.ne', hhb_pos.ne']
          have hfin := hpl.trans ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq
            hdiv_eq)
          rw [hA_sq, hB_sq] at hfin
          have htP : termP u = c * L * (123 / 28) ^ 2 * (((u - P.partStart τ : ℕ) : ℝ))⁻¹ := by
            simp only [termP, hu_T, ↓reduceDIte]
            exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu1)
          have htR : termR u =
              c * L * (45 / 14 + cAvg) ^ 2 *
                (((u - R.partStart (R.partIndex hu_T) + 1 : ℕ) : ℝ))⁻¹ := by
            simp [termR, hu_T]
          change reg u ≤ _ at hfin; linarith
  have hinit_bound : ∀ (M : IntervalPartition T) (f : ℕ → ℝ),
      (∀ u (hu : u < T), f u = if u < M.partStart (M.partIndex hu) + 8 then c else 0) →
      ∑ u ∈ Finset.range T, f u ≤ 8 * c * (M.numParts : ℝ) := fun M f hf ↦ by
    rw [M.sum_range_eq_sum_Ico]
    refine (Finset.sum_le_sum (g := fun _ ↦ 8 * c) fun k _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    have hcongr : ∑ u ∈ Finset.Ico (M.partStart k) (M.partEnd k), f u =
        ∑ u ∈ Finset.Ico (M.partStart k) (M.partEnd k),
          (if u < M.partStart k + 8 then c else 0) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hm := Finset.mem_Ico.mp hu; have huT := hm.2.trans_le (M.partEnd_le k)
        rw [hf u huT, (M.partIndex_eq_iff huT k).mpr hm]
    rw [hcongr, ← Finset.sum_filter]
    have hsub : (Finset.Ico (M.partStart k) (M.partEnd k)).filter
        (fun u ↦ u < M.partStart k + 8) ⊆ Finset.Ico (M.partStart k) (M.partStart k + 8) :=
      fun u hu ↦ by
        have := Finset.mem_filter.mp hu; have := Finset.mem_Ico.mp this.1
        exact Finset.mem_Ico.mpr ⟨this.1, (Finset.mem_filter.mp hu).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hc_ge).trans_eq ?_
    simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hiP_sum : ∑ u ∈ Finset.range T, initP u ≤ 8 * c * (P.numParts : ℝ) :=
    hinit_bound P initP fun u hu ↦ by simp [initP, hu]
  have hiR_sum : ∑ u ∈ Finset.range T, initR u ≤ 8 * c * (R.numParts : ℝ) :=
    hinit_bound R initR fun u hu ↦ by simp [initR, hu]
  have htP_sum : ∑ u ∈ Finset.range T, termP u ≤
      c * L * (123 / 28) ^ 2 * ∑ τ : Fin P.numParts, (1 + Real.log (P.partLen τ : ℝ)) := by
    rw [P.sum_range_eq_sum_Ico]
    refine (Finset.sum_le_sum fun τ _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
    have hlog_nn : 0 ≤ 1 + Real.log (P.partLen τ : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr (P.partLen_pos τ))]
    rw [Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ)]
    have hbot0 : termP (P.partStart τ) = 0 := by
      have huT := P.partStart_lt τ
      have hidx : P.partIndex huT = τ :=
        (P.partIndex_eq_iff huT τ).mpr ⟨le_rfl, P.partStart_lt_partEnd τ⟩
      simp [termP, huT, hidx]
    rw [hbot0, zero_add]
    have hcongr : ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ), termP u =
        c * L * (123 / 28) ^ 2 * ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ),
          (((u - (P.partStart τ + 1) + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hm := Finset.mem_Ico.mp hu; have huT := hm.2.trans_le (P.partEnd_le τ)
      have hidx : P.partIndex huT = τ :=
        (P.partIndex_eq_iff huT τ).mpr ⟨(Nat.le_succ _).trans hm.1, hm.2⟩
      simp only [termP, huT, ↓reduceDIte, hidx, hm.1, ↓reduceIte,
        show u - (P.partStart τ + 1) + 1 = u - P.partStart τ by omega]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt (P.partEnd τ) (P.partStart τ + 1) with hem | hne
    · simpa [Finset.Ico_eq_empty_of_le hem] using hlog_nn
    · exact (sum_Ico_inv_le_one_add_log hne).trans (add_le_add_right (Real.log_le_log
        (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (by rw [P.partLen_def]; omega))) 1)
  have htR_sum : ∑ u ∈ Finset.range T, termR u ≤
      c * L * (45 / 14 + cAvg) ^ 2 * ∑ m : Fin R.numParts, (1 + Real.log (R.partLen m : ℝ)) := by
    rw [R.sum_range_eq_sum_Ico]
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
    have hcongr : ∑ u ∈ Finset.Ico (R.partStart m) (R.partEnd m), termR u =
        c * L * (45 / 14 + cAvg) ^ 2 * ∑ u ∈ Finset.Ico (R.partStart m) (R.partEnd m),
          (((u - R.partStart m + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hm := Finset.mem_Ico.mp hu; have huT := hm.2.trans_le (R.partEnd_le m)
      simp [termR, huT, (R.partIndex_eq_iff huT m).mpr hm]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_left
      ((R.partLen_def m).symm ▸ sum_Ico_inv_le_one_add_log (R.partStart_lt_partEnd m))
      (by positivity)
  have htot := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at htot
  rw [dynamicRegret_def]; dsimp only [reg, c] at htot hiP_sum hiR_sum htP_sum htR_sum; linarith

private lemma switchCount_le_sub_one_censored (G : ℕ → Measure ℝ) (T : ℕ) :
    switchCount G 0 (T - 1) ≤ T - 1 := by
  rw [switchCount_def]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq
    (by simp [Nat.card_Ioc])

private lemma sum_partLen_log_le_switch_censored {T S_sw K : ℕ} (hT : 1 ≤ T) (hS_le : S_sw ≤ T - 1)
    (hSK : S_sw < K) (M : IntervalPartition T) (hM_le : M.numParts ≤ K) :
    ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤
      (K : ℝ) * (1 + Real.log ((T : ℝ) / ((max S_sw 1 : ℕ) : ℝ))) := by
  have _ : Nonempty (Fin M.numParts) := Fin.pos_iff_nonempty.mp (M.numParts_pos hT)
  have hjensen : ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤
      (M.numParts : ℝ) * (1 + Real.log ((T : ℝ) / (M.numParts : ℝ))) := by
    simpa [Finset.card_univ, Fintype.card_fin, (by exact_mod_cast M.sum_partLen :
      ∑ i : Fin M.numParts, (M.partLen i : ℝ) = T)] using
      sum_one_add_log_le_mul_one_add_log_div (Finset.univ : Finset (Fin M.numParts))
        Finset.univ_nonempty (fun i ↦ (M.partLen i : ℝ))
        fun i _ ↦ Nat.cast_pos.mpr (M.partLen_pos i)
  have hmax_pos : (0 : ℝ) < ((max S_sw 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax_le_T : ((max S_sw 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr (by omega)
  have hlog_max : 1 ≤ 1 + Real.log ((T : ℝ) / ((max S_sw 1 : ℕ) : ℝ)) := by
    linarith [Real.log_nonneg ((one_le_div hmax_pos).mpr hmax_le_T)]
  rcases le_or_gt K T with hKT | hKT
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega : 0 < K)
    have h2 := mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT))
      (Nat.cast_le.mpr hM_le) (Nat.cast_le.mpr hKT)
    have hlog := Real.log_le_log (div_pos (Nat.cast_pos.mpr hT) hK_pos)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg T) hmax_pos
        (Nat.cast_le.mpr (by omega : max S_sw 1 ≤ K)))
    exact hjensen.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hK_pos.le))
  · have h2 := mul_one_add_log_div_mono (Nat.cast_pos.mpr (M.numParts_pos hT))
      (Nat.cast_le.mpr M.numParts_le) le_rfl
    rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.log_one, add_zero, mul_one] at h2
    have hTK : (T : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hKT.le
    exact hjensen.trans (h2.trans
      (by linarith [mul_le_mul hTK hlog_max zero_le_one (Nat.cast_nonneg (α := ℝ) K)]))

private lemma thm_censored_nvp_ub_pl_of_goodEvent {Ω : Type*} {T : ℕ} (hT : 2 ≤ T)
    {α xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodEvent T δ G D) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
      64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
        (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) ∧
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
      128 * ((h + b) / α) *
        (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
        (1 + Real.log (T : ℝ)) * L := by
  let d : ℕ → ℝ := fun k ↦ D k ω
  let P := alg2RepEpochPartition T xBar h b δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
  let c := (h + b) / α
  have hα : 0 < α := (hsep 0 (by omega)).1
  have hc_nn : 0 ≤ c := div_nonneg (add_nonneg hh hb) hα.le
  have hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0 := fun k hk ↦ (hsep k hk).2.2.1
  have hcont : ∀ k < T, Continuous (cdf (G k)) := fun k hk ↦ (hsep k hk).2.2.2.1
  have hL_ge2 : 2 ≤ L := two_le_log_two_mul_sq_div hT hδ0 hδ1
  refine ⟨?_, ?_⟩
  · let S_sw := switchCount G 0 (T - 1)
    let M : ℝ := ((S_sw + 1 : ℕ) : ℝ)
    let Λ := 1 + Real.log ((T : ℝ) / ((max S_sw 1 : ℕ) : ℝ))
    have hS_le : S_sw ≤ T - 1 := switchCount_le_sub_one_censored G T
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp only [Λ]
      linarith [Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr
        (Nat.cast_le.mpr (by omega : max S_sw 1 ≤ T)))]
    obtain ⟨Q_sw, hQ_num, hQ_avg⟩ := exists_switch_avg_partition (by omega : 1 ≤ T) G δ
    have hdec := sum_censored_pl_regret_of_avg_bound hT hδ0 hδ1 hh hb hxBar hG hsep hxStar
      (mem_goodEvent_iff.mp hω) Q_sw le_rfl hQ_avg
    have hP_le : P.numParts ≤ S_sw + 1 :=
      alg2Rep_numParts_le_switch (by omega) hδ0 hδ1 hh hb hxBar hG hsupp hcont hω
    have hR_le : (refinePartitions P Q_sw).numParts ≤ 2 * (S_sw + 1) :=
      (numParts_refinePartitions_le P Q_sw).trans (by omega)
    have hP_real : (P.numParts : ℝ) ≤ M := Nat.cast_le.mpr hP_le
    have hR_real : ((refinePartitions P Q_sw).numParts : ℝ) ≤ 2 * M := by
      dsimp [M]; exact_mod_cast hR_le
    have hP_harm := sum_partLen_log_le_switch_censored (by omega) hS_le (Nat.lt_succ_self S_sw)
      P hP_le
    have hR_harm : ∑ m : Fin (refinePartitions P Q_sw).numParts,
          (1 + Real.log ((refinePartitions P Q_sw).partLen m : ℝ)) ≤ 2 * M * Λ :=
      (sum_partLen_log_le_switch_censored (by omega) hS_le (K := 2 * (S_sw + 1)) (by omega)
        (refinePartitions P Q_sw) hR_le).trans_eq (by dsimp only [M, Λ]; push_cast; ring)
    have hLΛ : 2 ≤ L * Λ := by nlinarith
    have hi1 : 8 * c * (P.numParts : ℝ) ≤ 4 * c * M * L * Λ := by
      refine (mul_le_mul_of_nonneg_left hP_real (by positivity)).trans ?_
      rw [show 8 * c * M = 2 * c * M * 2 * 2 by ring,
        show 4 * c * M * L * Λ = 2 * c * M * 2 * (L * Λ) by ring]
      exact mul_le_mul_of_nonneg_left hLΛ (by positivity)
    have hi2 : 8 * c * ((refinePartitions P Q_sw).numParts : ℝ) ≤ 8 * c * M * L * Λ := by
      refine (mul_le_mul_of_nonneg_left hR_real (by positivity)).trans ?_
      rw [show 8 * c * (2 * M) = 8 * c * M * 2 by ring, mul_assoc (8 * c * M)]
      exact mul_le_mul_of_nonneg_left hLΛ (by positivity)
    have hm1 := mul_le_mul_of_nonneg_left hP_harm (by positivity : 0 ≤ c * L * (123 / 28) ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left hR_harm (by positivity : 0 ≤ c * L * (45 / 14 + 0) ^ 2)
    have hrem : 0 ≤ c * M * L * Λ := by positivity
    dsimp only [d, P, L, c, S_sw, M, Λ] at hdec hi1 hi2 hm1 hm2 hrem
    change dynamicRegret _ (alg2RepDecision T xBar h b δ (fun k ↦ D k ω)) _ _ ≤ _
    nlinarith
  · let V := tvVariation G 0 (T - 1); have hV_nn := tvVariation_nonneg G 0 (T - 1)
    let W := V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1
    let Λ_T := 1 + Real.log (T : ℝ)
    have hW_pos : 0 < W := by positivity
    have hlogT : (13 : ℝ) / 20 ≤ Real.log (T : ℝ) :=
      thirteen_twentieths_le_log_two.trans
        (Real.log_le_log zero_lt_two (by exact_mod_cast hT))
    have hΛ_ge : (33 : ℝ) / 20 ≤ Λ_T := by dsimp [Λ_T]; linarith
    have hLΛ : (33 : ℝ) / 10 ≤ Λ_T * L := by nlinarith
    obtain ⟨Q_tv, hQ_num, hQ_avg⟩ := exists_tv_avg_partition hT hδ0 hδ1 hG
    have hdec := sum_censored_pl_regret_of_avg_bound hT hδ0 hδ1 hh hb hxBar hG hsep hxStar
      (mem_goodEvent_iff.mp hω) Q_tv zero_le_one hQ_avg
    have hP_le_V := alg2Rep_numParts_le_tv (by omega) hδ0 hδ1 hh hb hxBar hG hsupp hcont hω
    have hP_bd : (P.numParts : ℝ) ≤ 2 * W := by dsimp [W, V] at hP_le_V ⊢; linarith
    have hR_bd : ((refinePartitions P Q_tv).numParts : ℝ) ≤ 4 * W := by
      have hsub : ((refinePartitions P Q_tv).numParts : ℝ) ≤
          (P.numParts : ℝ) + (Q_tv.numParts : ℝ) := by
        exact_mod_cast (numParts_refinePartitions_le P Q_tv).trans (Nat.sub_le _ _)
      dsimp [W, V] at hP_le_V hQ_num ⊢; linarith
    have hharm_le : ∀ M : IntervalPartition T,
        ∑ i : Fin M.numParts, (1 + Real.log (M.partLen i : ℝ)) ≤ (M.numParts : ℝ) * Λ_T := fun M ↦
      (Finset.sum_le_sum fun i _ ↦ add_le_add_right (Real.log_le_log
        (Nat.cast_pos.mpr (M.partLen_pos i)) (Nat.cast_le.mpr (M.sum_partLen ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))) 1).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hi1 : 8 * c * (P.numParts : ℝ) ≤ (160 / 33) * c * W * Λ_T * L := by
      refine (mul_le_mul_of_nonneg_left hP_bd (by positivity)).trans ?_
      rw [show 8 * c * (2 * W) = (160 / 33) * c * W * (33 / 10) by ring,
        mul_assoc ((160 / 33) * c * W)]
      exact mul_le_mul_of_nonneg_left hLΛ (by positivity)
    have hi2 : 8 * c * ((refinePartitions P Q_tv).numParts : ℝ) ≤ (320 / 33) * c * W * Λ_T * L := by
      refine (mul_le_mul_of_nonneg_left hR_bd (by positivity)).trans ?_
      rw [show 8 * c * (4 * W) = (320 / 33) * c * W * (33 / 10) by ring,
        mul_assoc ((320 / 33) * c * W)]
      exact mul_le_mul_of_nonneg_left hLΛ (by positivity)
    have hm1 := mul_le_mul_of_nonneg_left ((hharm_le P).trans
      (mul_le_mul_of_nonneg_right hP_bd (by linarith)))
      (by positivity : 0 ≤ c * L * (123 / 28) ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left ((hharm_le (refinePartitions P Q_tv)).trans
      (mul_le_mul_of_nonneg_right hR_bd (by linarith)))
      (by positivity : 0 ≤ c * L * (45 / 14 + 1) ^ 2)
    have hrem : 0 ≤ c * W * Λ_T * L := by positivity
    dsimp only [d, P, L, c, V, W, Λ_T] at hdec hi1 hi2 hm1 hm2 hrem
    change dynamicRegret _ (alg2RepDecision T xBar h b δ (fun k ↦ D k ω)) _ _ ≤ _
    nlinarith

/-- High-probability switch-number and repaired total-variation dynamic regret bounds for the
uncensored `alg2RepDecision` surrogate under `IsGlobalMinSep` (`\label{thm:censored-nvp-ub-pl}`). -/
theorem thm_censored_nvp_ub_pl_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
        64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
        128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L} := by
  have hG : ∀ t < T, IsProbabilityMeasure (G t) := fun t ht ↦
    (hmap t ht) ▸ (Measure.isProbabilityMeasure_map_iff (hD t ht).aemeasurable).mpr inferInstance
  have hxBar : 0 ≤ xBar := (hsep 0 (by omega)).2.1.le
  exact (goodEvent_measureReal_ge (by omega : 1 ≤ T) hδ0 hδ1 hD hindep hmap).trans
    (measureReal_mono fun _ hω ↦
      thm_censored_nvp_ub_pl_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG hsep hxStar hω)

/-- Expected dynamic regret corollary for the uncensored `alg2RepDecision` surrogate under
`IsGlobalMinSep` at `δ = 1 / T` (`\label{thm:censored-nvp-ub-pl}`). -/
theorem expected_regret_censored_nvp_ub_pl_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L + xBar * (h + b)) := by
  have hTpos : (0 : ℝ) < T := by positivity
  have hδ0 : 0 < 1 / (T : ℝ) := one_div_pos.mpr hTpos
  have hδ1 : 1 / (T : ℝ) < 1 := (div_lt_one hTpos).mpr (by exact_mod_cast hT)
  have h2T3 : 2 * (T : ℝ) ^ 2 / (1 / (T : ℝ)) = 2 * (T : ℝ) ^ 3 := by field_simp [hTpos.ne']
  have hG : ∀ t < T, IsProbabilityMeasure (G t) := fun t ht ↦
    (hmap t ht) ▸ (Measure.isProbabilityMeasure_map_iff (hD t ht).aemeasurable).mpr inferInstance
  have hα : 0 < α := (hsep 0 (by omega)).1
  have hxBar : 0 ≤ xBar := (hsep 0 (by omega)).2.1.le
  have hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0 := fun t ht ↦ (hsep t ht).2.2.1
  have hV_nn := tvVariation_nonneg G 0 (T - 1)
  have hL_nn : 0 ≤ Real.log (2 * (T : ℝ) ^ 3) :=
    h2T3 ▸ log_two_mul_sq_div_nonneg (by omega) hδ0 hδ1
  have hlogT_nn : 0 ≤ 1 + Real.log (T : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ T)]
  have hS_le : ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ) ≤ T := by
    have := switchCount_le_sub_one_censored G T; exact_mod_cast (by omega : max _ 1 ≤ T)
  have hlogS_nn : 0 ≤ 1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ)) := by
    linarith [Real.log_nonneg ((one_le_div (Nat.cast_pos.mpr (by omega))).mpr hS_le)]
  refine ⟨expected_regret_alg2Rep_of_goodEvent hT hh hb hxBar (by positivity) hG hsupp hxStar hD
      hindep hmap fun ω hω ↦ h2T3 ▸ (thm_censored_nvp_ub_pl_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG
        hsep hxStar hω).1,
    expected_regret_alg2Rep_of_goodEvent hT hh hb hxBar (by positivity) hG hsupp hxStar hD
      hindep hmap fun ω hω ↦ h2T3 ▸ (thm_censored_nvp_ub_pl_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG
        hsep hxStar hω).2⟩

private lemma dynamicRegret_congr_lt_pl {E : Type*} (f : ℕ → E → ℝ) {x₁ x₂ xStar : ℕ → E}
    {T : ℕ} (hx : ∀ t < T, x₁ t = x₂ t) :
    dynamicRegret f x₁ xStar T = dynamicRegret f x₂ xStar T := by
  rw [dynamicRegret_def, dynamicRegret_def]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hx t (Finset.mem_range.mp ht)]

private lemma dynamicRegret_alg2RepCensored_ae_eq_pl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    (fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
      (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T) =ᵐ[μ]
    (fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
      (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T) :=
  (alg2RepCensored_ae_eq_alg2Rep hxBar hhb hcont hD hindep hmap).mono fun _ hω ↦
    dynamicRegret_congr_lt_pl _ hω.1

/-- High-probability switch-number and repaired total-variation dynamic regret bounds for
sequential censored-feedback repaired Algorithm 2 (`alg2RepCensoredDecision`) under
`IsGlobalMinSep` (`\label{thm:censored-nvp-ub-pl}`, `\label{alg:saacensored}`). -/
theorem thm_censored_nvp_ub_pl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepCensoredDecision T xBar h b δ
            (fun k x ↦ min x (D k ω)) t) xStar T ≤
        64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepCensoredDecision T xBar h b δ
            (fun k x ↦ min x (D k ω)) t) xStar T ≤
        128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L} := by
  have hae := dynamicRegret_alg2RepCensored_ae_eq_pl (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := δ) (xStar := xStar) (hsep 0 (by omega)).2.1.le (add_nonneg hh hb)
    (fun t ht ↦ (hsep t ht).2.2.2.1) hD hindep hmap
  have hrep := thm_censored_nvp_ub_pl_rep hT hδ0 hδ1 hh hb hsep hxStar hD hindep hmap
  refine hrep.trans_eq ?_
  rw [measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr (hae.mono fun _ hω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hω]

/-- Expected dynamic regret corollary for sequential censored-feedback repaired Algorithm 2
(`alg2RepCensoredDecision`) under `IsGlobalMinSep` at `δ = 1 / T` (`\label{thm:censored-nvp-ub-pl}`,
`\label{alg:saacensored}`). -/
theorem expected_regret_censored_nvp_ub_pl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepCensoredDecision T xBar h b δ
          (fun k x ↦ min x (D k ω)) t) xStar T ∂μ ≤
      64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepCensoredDecision T xBar h b δ
          (fun k x ↦ min x (D k ω)) t) xStar T ∂μ ≤
      128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L + xBar * (h + b)) := by
  have hae := dynamicRegret_alg2RepCensored_ae_eq_pl (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := 1 / (T : ℝ)) (xStar := xStar) (hsep 0 (by omega)).2.1.le (add_nonneg hh hb)
    (fun t ht ↦ (hsep t ht).2.2.2.1) hD hindep hmap
  have hrep := expected_regret_censored_nvp_ub_pl_rep hT hh hb hsep hxStar hD hindep hmap
  exact ⟨(integral_congr_ae hae).trans_le hrep.1, (integral_congr_ae hae).trans_le hrep.2⟩

attribute [local instance] Classical.propDecidable in
/-- High-probability switch-number and repaired total-variation dynamic regret bounds for discrete
lost-sale repaired Algorithm 2 (`alg2RepLostSaleDecision`) under `IsGlobalMinSep`
(`\label{thm:censored-nvp-ub-pl}`, `\label{alg:saacensored}` lost-sale subroutine). -/
theorem thm_censored_nvp_ub_pl_lostSale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
            (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ≤
        64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
            (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ≤
        128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L} := by
  simp_rw [alg2RepLostSaleDecision_eq_alg2Rep]
  exact thm_censored_nvp_ub_pl_rep hT hδ0 hδ1 hh hb hsep hxStar hD hindep hmap

attribute [local instance] Classical.propDecidable in
/-- Expected dynamic regret corollary for discrete lost-sale repaired Algorithm 2
(`alg2RepLostSaleDecision`) under `IsGlobalMinSep` at `δ = 1 / T` (`\label{thm:censored-nvp-ub-pl}`,
`\label{alg:saacensored}` lost-sale subroutine). -/
theorem expected_regret_censored_nvp_ub_pl_lostSale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {α xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hsep : ∀ t < T, IsGlobalMinSep α xBar (G t))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
          (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ∂μ ≤
      64 * ((h + b) / α) * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * L *
          (1 + Real.log ((T : ℝ) / ((max (switchCount G 0 (T - 1)) 1 : ℕ) : ℝ))) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
          (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ∂μ ≤
      128 * ((h + b) / α) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * L + xBar * (h + b)) := by
  simp_rw [alg2RepLostSaleDecision_eq_alg2Rep]
  exact expected_regret_censored_nvp_ub_pl_rep hT hh hb hsep hxStar hD hindep hmap

end RegretPL

/-! ### 8. Counterexample to the Printed `ln T ln^{1/2}(2 T^2 / δ)` Bound in
`\label{thm:censored-nvp-ub-pl}` (2) -/

section PLCounterexample

private def coordDemandCens (T t : ℕ) (ω : Fin T → ℝ) : ℝ := if ht : t < T then ω ⟨t, ht⟩ else 0

private lemma coordDemandCens_eq {T t : ℕ} (ht : t < T) :
    coordDemandCens T t = Function.eval ⟨t, ht⟩ :=
  funext fun ω ↦ by simp [coordDemandCens, ht]

private lemma measurable_coordDemandCens {T t : ℕ} (ht : t < T) :
    Measurable (coordDemandCens T t) :=
  coordDemandCens_eq ht ▸ measurable_pi_apply (⟨t, ht⟩ : Fin T)

private lemma iIndepFun_coordDemandCens (T : ℕ) (ν : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun i : Fin T ↦ coordDemandCens T i.val) (Measure.pi ν) :=
  (show (fun i : Fin T ↦ coordDemandCens T i.val) = fun i ω ↦ ω i by
    ext i ω; simp [coordDemandCens, i.isLt]) ▸ iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma map_coordDemandCens {T t : ℕ} (ht : t < T) (ν : Fin T → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi ν).map (coordDemandCens T t) = ν ⟨t, ht⟩ :=
  coordDemandCens_eq ht ▸ (measurePreserving_eval ν ⟨t, ht⟩).map_eq

/-- Refutes the printed `\ln T \ln^{1/2}(2 T^2 / \delta)` total-variation dependence in
`\label{thm:censored-nvp-ub-pl}` (2) (`main.tex:866`) for sequential censored-feedback repaired
Algorithm 2 (`alg2RepCensoredDecision`) on stationary `Uniform[0, 1]` demand (`α = 1`, `xBar = 1`,
`h = b = 1`, `V = 0`, `T = 2 ^ 40`, `δ = exp (-T)`). -/
theorem not_thm_censored_nvp_ub_pl_sqrt_log :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : ℕ) (δ α h b xBar : ℝ) (G : ℕ → Measure ℝ) (xStar : ℕ → ℝ) (D : ℕ → Ω → ℝ),
      2 ≤ T → 0 < δ → δ < 1 → 0 < h → 0 < b →
      (∀ t < T, IsGlobalMinSep α xBar (G t)) →
      (∀ t < T, xStar t ∈ Set.Icc 0 xBar ∧
        IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) →
      (∀ t < T, Measurable (D t)) → iIndepFun (fun i : Fin T ↦ D i.val) μ →
      (∀ t < T, μ.map (D t) = G t) →
      1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RepCensoredDecision T xBar h b δ
              (fun k x ↦ min x (D k ω)) t) xStar T ≤
          128 * ((h + b) / α) *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            (1 + Real.log (T : ℝ)) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))}) := by
  classical
  intro hall
  suffices hfalse : ∀ T : ℕ, (T : ℝ) = (2 : ℝ) ^ 40 → False from
    hfalse (2 ^ 40) (by push_cast; norm_num)
  intro T hT_eq
  have hT2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by rw [hT_eq]; norm_num)
  have hTpos : (0 : ℝ) < T := by positivity
  let δ : ℝ := Real.exp (-(T : ℝ))
  let μ₀ : Measure ℝ := (ENNReal.ofReal 1)⁻¹ • volume.restrict (Set.Icc 0 1)
  obtain ⟨hprob₀, hsep₀'⟩ := isGlobalMinSep_uniformOn_Icc (xBar := 1) zero_lt_one
  have hsep₀ : IsGlobalMinSep 1 1 μ₀ := by rwa [inv_one] at hsep₀'
  let G : ℕ → Measure ℝ := fun _ ↦ μ₀
  let μ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦ μ₀)
  have hcdf₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, cdf μ₀ u = u := fun u hu ↦ by
    rw [cdf_eq_real, measureReal_def]
    simp only [μ₀, ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 u := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu.1]
  have hcost_diff : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      newsvendorCost 1 1 μ₀ x - newsvendorCost 1 1 μ₀ (1 / 2) = (x - 1 / 2) ^ 2 := fun x hx ↦ by
    rw [newsvendorCost_sub_eq_integral_grad hsep₀.2.2.1 x (1 / 2),
      intervalIntegral.integral_congr (g := fun u ↦ 2 * u - 1) fun u hu ↦ by
        rw [newsvendorGrad_def, hcdf₀ u (Set.uIcc_subset_Icc (by norm_num) hx hu)]; ring]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ (u - 1 / 2) ^ 2) (f' := fun u : ℝ ↦ 2 * u - 1)
      (fun u _ ↦ (((hasDerivAt_id' u).sub_const (1 / 2 : ℝ)).pow 2).congr_deriv (by ring))
      (((continuous_const.mul continuous_id').sub continuous_const).intervalIntegrable (1 / 2) x)
    rw [hftc]; ring
  have hxStar_min : IsMinOn (newsvendorCost 1 1 μ₀) (Set.Icc 0 1) (1 / 2) := fun x hx ↦ by
    change newsvendorCost 1 1 μ₀ (1 / 2) ≤ newsvendorCost 1 1 μ₀ x
    linarith [hcost_diff x hx, sq_nonneg (x - 1 / 2)]
  have hindCens := hall μ T δ 1 1 1 1 G (fun _ ↦ 1 / 2) (coordDemandCens T) hT2 (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith)) zero_lt_one zero_lt_one (fun _ _ ↦ hsep₀)
    (fun _ _ ↦ ⟨by norm_num, hxStar_min⟩) (fun _ ht ↦ measurable_coordDemandCens ht)
    (iIndepFun_coordDemandCens T _) (fun _ ht ↦ map_coordDemandCens ht _)
  have hae := dynamicRegret_alg2RepCensored_ae_eq_pl (T := T) (xBar := 1) (h := 1) (b := 1)
    (δ := δ) (G := G) (xStar := fun _ ↦ 1 / 2) zero_le_one (by norm_num)
    (fun _ _ ↦ hsep₀.2.2.2.1) (fun _ ht ↦ measurable_coordDemandCens ht)
    (iIndepFun_coordDemandCens T (fun _ ↦ μ₀))
    (fun _ ht ↦ map_coordDemandCens ht (fun _ ↦ μ₀))
  have hind : 1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost 1 1 (G t) x)
          (fun t ↦ alg2RepDecision T 1 1 1 δ (fun k ↦ coordDemandCens T k ω) t)
          (fun _ ↦ 1 / 2) T ≤
        128 * ((1 + 1 : ℝ) / 1) *
          (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
          (1 + Real.log (T : ℝ)) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))} := by
    refine hindCens.trans_eq ?_
    rw [measureReal_def, measureReal_def]
    refine congrArg ENNReal.toReal (measure_congr (hae.mono fun _ hω ↦ ?_))
    simp only [Set.mem_ofPred_eq, hω]
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
  have hlogT : Real.log (T : ℝ) < 40 := by
    rw [hT_eq, Real.log_pow]; push_cast; linarith
  have hL_gt_T : (T : ℝ) ≤ L := by
    dsimp only [L, δ]
    rw [Real.exp_neg, div_inv_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp]
    have hge1 : 1 ≤ 2 * (T : ℝ) ^ 2 := by rw [hT_eq]; norm_num
    linarith [Real.log_nonneg hge1]
  have hL_nn : 0 ≤ L := hTpos.le.trans hL_gt_T
  have hL_le : L ≤ 2 * (T : ℝ) := by
    dsimp only [L, δ]
    rw [Real.exp_neg, div_inv_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul zero_lt_two.ne' (pow_ne_zero 2 hTpos.ne'), Real.log_pow, Real.log_exp]
    have hT_big : (100 : ℝ) ≤ (T : ℝ) := by rw [hT_eq]; norm_num
    push_cast; linarith
  have hsqrtL_le : Real.sqrt L ≤ (2 : ℝ) ^ 21 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hL_le.trans (by rw [hT_eq]; norm_num)⟩
  set rhs : ℝ := 128 * ((1 + 1 : ℝ) / 1) *
    (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
    (1 + Real.log (T : ℝ)) * Real.sqrt L
  have hrhs_lt : rhs < (T : ℝ) / 16 := by
    dsimp only [rhs]
    rw [show tvVariation G 0 (T - 1) = 0 by
      rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [G]],
      Real.zero_rpow (by norm_num), zero_mul, zero_add]
    have hprod := mul_le_mul (by linarith : 1 + Real.log (T : ℝ) ≤ 41) hsqrtL_le
      (Real.sqrt_nonneg _) (by norm_num)
    have h1 : 128 * ((1 + 1 : ℝ) / 1) * 1 * (1 + Real.log (T : ℝ)) * Real.sqrt L ≤
        256 * (41 * (2 : ℝ) ^ 21) := by
      have : 128 * ((1 + 1 : ℝ) / 1) * 1 * (1 + Real.log (T : ℝ)) * Real.sqrt L =
          256 * ((1 + Real.log (T : ℝ)) * Real.sqrt L) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
    have h2 : 256 * (41 * (2 : ℝ) ^ 21) < (T : ℝ) / 16 := by rw [hT_eq]; norm_num
    linarith
  have hgood_xt : ∀ ω ∈ goodEvent T δ G (coordDemandCens T), ∀ t < T,
      alg2RepDecision T 1 1 1 δ (fun k ↦ coordDemandCens T k ω) t = 1 := by
    intro ω hω
    let d : ℕ → ℝ := fun k ↦ coordDemandCens T k ω
    have hgood := mem_goodEvent_iff.mp hω
    have hstart0 : ∀ t ≤ T, alg2RepEpochStart T 1 1 1 δ d t = 0 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ m ih =>
        have hm_lt : m < T := Nat.lt_of_succ_le ht
        have hm0 : alg2RepEpochStart T 1 1 1 δ d m = 0 := ih hm_lt.le
        have hsq_ge1 : 1 ≤ Real.sqrt (L / ((m - 0 + 1 : ℕ) : ℝ)) := by
          rw [Real.le_sqrt zero_le_one (div_nonneg hL_nn (by positivity)), one_pow,
            one_le_div (Nat.cast_pos.mpr (by omega))]
          have hm1_le : ((m - 0 + 1 : ℕ) : ℝ) ≤ T := Nat.cast_le.mpr (by omega)
          exact hm1_le.trans hL_gt_T
        have h1_in : (1 : ℝ) ∈ alg2ActiveSet T 1 1 1 δ d 0 (m + 1) := by
          rw [mem_alg2ActiveSet_iff]
          refine ⟨⟨zero_le_one, le_rfl⟩, fun j hj ↦ ?_⟩
          have hj_lt : j < m + 1 := (Finset.mem_Ico.mp hj).2
          have hsq_j : 1 ≤ Real.sqrt (L / ((j - 0 + 1 : ℕ) : ℝ)) := by
            rw [Real.le_sqrt zero_le_one (div_nonneg hL_nn (by positivity)), one_pow,
              one_le_div (Nat.cast_pos.mpr (by omega))]
            exact (Nat.cast_le.mpr (by omega : j - 0 + 1 ≤ T)).trans hL_gt_T
          rw [empGradInterval_newsvendorSubgrad 1 1 d (Nat.zero_le j) 1]
          have hemp_le1 : empCdfInterval d 0 j 1 ≤ 1 := by
            rw [empCdfInterval_def]
            have hsum : ∑ i ∈ Finset.Icc 0 j, (if d i ≤ 1 then (1 : ℝ) else 0) ≤
                ((j - 0 + 1 : ℕ) : ℝ) :=
              (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
                fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
                (by simp [Nat.card_Icc])
            exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
              (inv_mul_cancel₀ (by positivity))
          dsimp only [L] at hsq_j; linarith
        have hX'_eq : {y ∈ alg2RepActiveSet T 1 1 1 δ d m |
            empGradInterval (newsvendorSubgrad 1 1) d 0 m y ≤
              2 * (1 + 1) * Real.sqrt (L / ((m - 0 + 1 : ℕ) : ℝ))} =
            alg2ActiveSet T 1 1 1 δ d 0 (m + 1) := by
          rw [alg2RepActiveSet_eq, hm0, alg2ActiveSet_succ_of_ge (Nat.zero_le m)]
        have hsSup1 : sSup (alg2ActiveSet T 1 1 1 δ d 0 (m + 1)) = 1 :=
          le_antisymm (csSup_le ⟨1, h1_in⟩ fun y hy ↦
            (alg2ActiveSet_subset_Icc T 1 1 1 δ d 0 (m + 1) hy).2)
            (le_csSup ⟨1, fun y hy ↦ (alg2ActiveSet_subset_Icc T 1 1 1 δ d 0 (m + 1) hy).2⟩ h1_in)
        have hno_res : ¬ alg2RepRestartAt T 1 1 1 δ d m := by
          rw [alg2RepRestartAt_iff]
          dsimp only
          rw [hm0]
          dsimp only [L] at hX'_eq
          rw [hX'_eq, hsSup1]
          push Not
          refine ⟨⟨1, h1_in⟩, fun hm_pos s hs ↦ ?_, fun _ ↦ ?_⟩
          · have hs_le : s ≤ m := (Finset.mem_Icc.mp hs).2
            refine (empKsDiffOn_le_empKsDiff d _ 0 (m - 1) s m).trans ?_
            refine (empKsDiff_le_ksSup_add_ksSup_add_tvVariation
              (D := d) (G := G) (a := 0) (b := m) (s₁ := 0) (t₁ := m - 1) (s₂ := s) (t₂ := m)
              (fun _ _ ↦ hprob₀) le_rfl (by omega) (by omega)
              (Nat.zero_le s) hs_le le_rfl).trans ?_
            have htv0 : tvVariation G 0 m = 0 := by
              rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [G]]
            rw [htv0, add_zero, detectThreshold_def]
            have hg1 := hgood 0 (m - 1) (Nat.zero_le _) (by omega)
            have hg2 := hgood s m hs_le hm_lt
            rw [show m - 1 - 0 + 1 = m - 0 by omega] at hg1
            have hnn1 := Real.sqrt_nonneg (L / ((m - 0 : ℕ) : ℝ))
            have hnn2 := Real.sqrt_nonneg (L / ((m - s + 1 : ℕ) : ℝ))
            dsimp only [L] at hnn1 hnn2 ⊢; linarith
          · rw [empGradInterval_newsvendorSubgrad 1 1 d (Nat.zero_le m) 1]
            have hemp_nn : 0 ≤ empCdfInterval d 0 m 1 := by
              rw [empCdfInterval_def]
              exact mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            dsimp only [L] at hsq_ge1; linarith
        rw [alg2RepEpochStart_succ, ite_eq_right_iff.mpr fun hres ↦ False.elim (hno_res hres), hm0]
    intro t ht
    have ht0 := hstart0 t ht.le
    rw [alg2RepDecision_def, alg2RepActiveSet_eq, ht0]
    have h1_in : (1 : ℝ) ∈ alg2ActiveSet T 1 1 1 δ d 0 t := by
      rw [mem_alg2ActiveSet_iff]
      refine ⟨⟨zero_le_one, le_rfl⟩, fun j hj ↦ ?_⟩
      have hj_lt : j < t := (Finset.mem_Ico.mp hj).2
      have hsq_j : 1 ≤ Real.sqrt (L / ((j - 0 + 1 : ℕ) : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (div_nonneg hL_nn (by positivity)), one_pow,
          one_le_div (Nat.cast_pos.mpr (by omega))]
        exact (Nat.cast_le.mpr (by omega : j - 0 + 1 ≤ T)).trans hL_gt_T
      rw [empGradInterval_newsvendorSubgrad 1 1 d (Nat.zero_le j) 1]
      have hemp_le1 : empCdfInterval d 0 j 1 ≤ 1 := by
        rw [empCdfInterval_def]
        have hsum : ∑ i ∈ Finset.Icc 0 j, (if d i ≤ 1 then (1 : ℝ) else 0) ≤
            ((j - 0 + 1 : ℕ) : ℝ) :=
          (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
            fun _ _ ↦ by split_ifs <;> norm_num).trans_eq (by simp [Nat.card_Icc])
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
          (inv_mul_cancel₀ (by positivity))
      dsimp only [L] at hsq_j; linarith
    exact le_antisymm
      (csSup_le ⟨1, h1_in⟩ fun y hy ↦ (alg2ActiveSet_subset_Icc T 1 1 1 δ d 0 t hy).2)
      (le_csSup ⟨1, fun y hy ↦ (alg2ActiveSet_subset_Icc T 1 1 1 δ d 0 t hy).2⟩ h1_in)
  let Good := goodEvent T δ G (coordDemandCens T)
  have hG_meas : MeasurableSet Good :=
    measurableSet_goodEvent (δ := δ) (fun _ _ ↦ hprob₀) (fun _ ht ↦ measurable_coordDemandCens ht)
  have hG_prob : 1 - δ ≤ μ.real Good :=
    goodEvent_measureReal_ge (by omega : 1 ≤ T) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by linarith)) (fun _ ht ↦ measurable_coordDemandCens ht)
      (iIndepFun_coordDemandCens T _) (fun _ ht ↦ map_coordDemandCens ht _)
  have hsub : {ω : Fin T → ℝ | dynamicRegret (fun t x ↦ newsvendorCost 1 1 (G t) x)
      (fun t ↦ alg2RepDecision T 1 1 1 δ (fun k ↦ coordDemandCens T k ω) t)
      (fun _ ↦ 1 / 2) T ≤ rhs} ⊆ Goodᶜ := fun ω hω hmem ↦ by
    have hreg_eq : dynamicRegret (fun t x ↦ newsvendorCost 1 1 (G t) x)
        (fun t ↦ alg2RepDecision T 1 1 1 δ (fun k ↦ coordDemandCens T k ω) t)
        (fun _ ↦ 1 / 2) T = (T : ℝ) / 4 := by
      rw [dynamicRegret_def, Finset.sum_congr rfl (g := fun _ ↦ (1 / 4 : ℝ)) fun t ht ↦ by
        rw [hgood_xt ω hmem t (Finset.mem_range.mp ht)]
        dsimp only [G]
        rw [hcost_diff 1 ⟨zero_le_one, le_rfl⟩]; norm_num]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hle : dynamicRegret _ _ _ T ≤ rhs := hω
    linarith
  have hprob_le := hind.trans
    ((measureReal_mono hsub).trans (probReal_compl_eq_one_sub hG_meas).le)
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_lt_one_div_of_lt zero_lt_two ?_
    have hexp := Real.exp_one_gt_d9
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith
    exact h1.trans (Real.exp_lt_exp.mpr (by rw [hT_eq]; norm_num))
  linarith

/-- Refutes the literal printed `\ln T \ln^{1/2}(2 T^2 / \delta)` total-variation bound in
`\label{thm:censored-nvp-ub-pl}` (2) (`main.tex:866`) for sequential censored-feedback repaired
Algorithm 2 (`alg2RepCensoredDecision`). -/
theorem not_thm_censored_nvp_ub_pl_sqrt_log_printed :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : ℕ) (δ α h b xBar : ℝ) (G : ℕ → Measure ℝ) (xStar : ℕ → ℝ) (D : ℕ → Ω → ℝ),
      2 ≤ T → 0 < δ → δ < 1 → 0 < h → 0 < b →
      (∀ t < T, IsGlobalMinSep α xBar (G t)) →
      (∀ t < T, xStar t ∈ Set.Icc 0 xBar ∧
        IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) →
      (∀ t < T, Measurable (D t)) → iIndepFun (fun i : Fin T ↦ D i.val) μ →
      (∀ t < T, μ.map (D t) = G t) →
      1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RepCensoredDecision T xBar h b δ
              (fun k x ↦ min x (D k ω)) t) xStar T ≤
          128 * ((h + b) / α) *
            (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) *
            Real.log (T : ℝ) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))}) := by
  intro hall
  refine not_thm_censored_nvp_ub_pl_sqrt_log ?_
  intro Ω _ μ _ T δ α h b xBar G xStar D hT2 hδ0 hδ1 hh hb hsep hxStar hD hindep hmap
  refine (hall μ T δ α h b xBar G xStar D hT2 hδ0 hδ1 hh hb hsep hxStar hD hindep hmap).trans
    (measureReal_mono fun ω hω ↦ ?_)
  have hα : 0 < α := (hsep 0 (by omega)).1
  have hV : 0 ≤ tvVariation G 0 (T - 1) := tvVariation_nonneg G 0 (T - 1)
  have hpref : 0 ≤ 128 * ((h + b) / α) *
      (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) := by positivity
  have hlog : Real.log (T : ℝ) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) ≤
      (1 + Real.log (T : ℝ)) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hlog hpref
  change dynamicRegret _ _ _ _ ≤ _ at hω ⊢
  linarith

end PLCounterexample

end Papers.arxiv_2509_18709

end
