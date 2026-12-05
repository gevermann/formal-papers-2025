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
public import Papers.arxiv_2509_18709.CensoredAlg

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Censored Nonstationary Newsvendor: Interior Gradient and General Regret Guarantees

Formalizes the interior true-gradient bound and general nonstationary dynamic regret guarantees
(`\label{thm:censored-nvp-ub-general}`) for repaired Algorithm 2 (`\label{alg:saacensored}`) in
Section `\ref{sec:censored}` and Section `\ref{sec: Proofs Omitted in sec:censored}` of
`arXiv:2509.18709v1`:
* High-probability and expected switch-number and total-variation dynamic regret bounds for
  sequential censored-feedback `alg2RepCensoredDecision` (`thm_censored_nvp_ub_general`,
  `expected_regret_censored_nvp_ub_general`).
* Discrete lost-sale subroutine (`alg2RepLostSaleDecision`) high-probability and expected dynamic
  regret guarantees (`thm_censored_nvp_ub_general_lostSale`,
  `expected_regret_censored_nvp_ub_general_lostSale`).
* Uncensored `alg2RepDecision` surrogate guarantees (`thm_censored_nvp_ub_general_rep`,
  `expected_regret_censored_nvp_ub_general_rep`) and shared `goodEvent` expectation bridge
  (`expected_regret_alg2Rep_of_goodEvent`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 6. Interior Gradient Bound and General Dynamic Regret
(`\label{thm:censored-nvp-ub-general}`) -/

section RegretGeneral

lemma log_two_mul_sq_div_nonneg {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) := by
  refine Real.log_nonneg ?_
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hnum : 1 ≤ 2 * (T : ℝ) ^ 2 := by nlinarith
  rw [one_le_div hδ0]; linarith

private lemma one_le_sqrt_log_two_mul_sq_div {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  rw [Real.le_sqrt (by norm_num) (log_two_mul_sq_div_nonneg (by omega) hδ0 hδ1),
    Real.le_log_iff_exp_le (by positivity)]
  have hexp := Real.exp_one_lt_d9
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hnum : 8 ≤ 2 * (T : ℝ) ^ 2 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  linarith

lemma abs_empCdfInterval_sub_pred_le (d : ℕ → ℝ) {l t : ℕ} (hlt : l ≤ t) (y : ℝ) :
    |empCdfInterval d l t y - empCdfInterval d l (t - 1) y| ≤ ((t - l + 1 : ℕ) : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hlt with rfl | hlt_strict
  · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp only [Nat.zero_sub, sub_self, abs_zero, Nat.zero_add, Nat.cast_one, inv_one,
        zero_le_one]
    · rw [empCdfInterval_def, empCdfInterval_def]
      have hempty : Finset.Icc l (l - 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc l l, (if d k ≤ y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have hinv_nn : (0 : ℝ) ≤ ((l - l + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      rw [hempty, Finset.sum_empty, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hinv_nn hsum_nn)]
      have hsum : ∑ k ∈ Finset.Icc l l, (if d k ≤ y then (1 : ℝ) else 0) ≤
          ((l - l + 1 : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
          fun _ _ ↦ by split_ifs <;> norm_num).trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; norm_num
      simpa using mul_le_mul_of_nonneg_left hsum hinv_nn
  · have hico : Finset.Icc l t = insert t (Finset.Icc l (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : t ∉ Finset.Icc l (t - 1) := by simp; omega
    let S : ℝ := ∑ k ∈ Finset.Icc l (t - 1), (if d k ≤ y then (1 : ℝ) else 0)
    let c : ℝ := if d t ≤ y then (1 : ℝ) else 0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hS_le : S ≤ ((t - l : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
        fun _ _ ↦ by split_ifs <;> norm_num).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show t - 1 + 1 - l = t - l by omega]
    have hc_nn : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
    have hc_le : c ≤ 1 := by dsimp [c]; split_ifs <;> norm_num
    have hn1 : (0 : ℝ) < ((t - l + 1 : ℕ) : ℝ) := by positivity
    have hn2 : (0 : ℝ) < ((t - l : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((t - l + 1 : ℕ) : ℝ) = ((t - l : ℕ) : ℝ) + 1 := by push_cast; ring
    have hdiff : empCdfInterval d l t y - empCdfInterval d l (t - 1) y =
        (c * ((t - l : ℕ) : ℝ) - S) / (((t - l + 1 : ℕ) : ℝ) * ((t - l : ℕ) : ℝ)) := by
      rw [empCdfInterval_def, empCdfInterval_def, hico, Finset.sum_insert hnot,
        show t - 1 - l + 1 = t - l by omega]
      change ((t - l + 1 : ℕ) : ℝ)⁻¹ * (c + S) - ((t - l : ℕ) : ℝ)⁻¹ * S = _
      rw [hcast]; field_simp [hn2.ne', (by linarith : ((t - l : ℕ) : ℝ) + 1 ≠ 0)]; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hn1 hn2), div_le_iff₀ (mul_pos hn1 hn2),
      inv_mul_cancel_left₀ hn1.ne', abs_le]
    refine ⟨?_, ?_⟩ <;> nlinarith

private lemma sqrt_div_le_ten_sevenths_sqrt_div {L a b : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ 2 * a) : Real.sqrt (L / a) ≤ (10 / 7) * Real.sqrt (L / b) := by
  have hsq : Real.sqrt (L / a) ≤ Real.sqrt (((10 : ℝ) / 7) ^ 2 * (L / b)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ ha,
      show ((10 : ℝ) / 7) ^ 2 * (L / b) * a = (((10 : ℝ) / 7) ^ 2 * L * a) / b by ring,
      le_div_iff₀ hb]
    have : 2 * L ≤ ((10 : ℝ) / 7) ^ 2 * L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hba hL]
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at hsq

private lemma sum_partition_sqrt_div_le_rep {T : ℕ} (P : IntervalPartition T)
    (a b : Fin P.numParts → ℕ)
    (ha : ∀ k, P.partStart k ≤ a k) (hb : ∀ k, b k ≤ P.partEnd k) {L : ℝ} (hL : 0 ≤ L) :
    ∑ k : Fin P.numParts, ∑ t ∈ Finset.Ico (a k) (b k),
        Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) := by
  have h1 : ∀ k : Fin P.numParts,
      ∑ t ∈ Finset.Ico (a k) (b k), Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ)) ≤
        2 * Real.sqrt L * Real.sqrt ((b k - a k : ℕ) : ℝ) := fun k ↦ by
    have hrew : ∀ t ∈ Finset.Ico (a k) (b k),
        Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ)) =
          Real.sqrt L * (Real.sqrt ((t - a k + 1 : ℕ) : ℝ))⁻¹ := fun t _ ↦ by
      rw [Real.sqrt_div hL, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_Ico_inv_sqrt_le (a k) (b k))
      (Real.sqrt_nonneg L)).trans_eq (by ring)
  have h2 : ∑ k : Fin P.numParts, Real.sqrt ((b k - a k : ℕ) : ℝ) ≤
      Real.sqrt ((P.numParts : ℝ) * (T : ℝ)) := by
    refine (sum_sqrt_le_sqrt_mul_sum Finset.univ _ fun _ _ ↦ Nat.cast_nonneg _).trans
      (Real.sqrt_le_sqrt ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsum_le : ∑ k : Fin P.numParts, (b k - a k) ≤ ∑ k : Fin P.numParts, P.partLen k :=
      Finset.sum_le_sum fun k _ ↦ by have := ha k; have := hb k; rw [P.partLen_def]; omega
    exact_mod_cast hsum_le.trans_eq P.sum_partLen
  calc ∑ k : Fin P.numParts, ∑ t ∈ Finset.Ico (a k) (b k),
          Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ))
      ≤ ∑ k : Fin P.numParts, (2 * Real.sqrt L * Real.sqrt ((b k - a k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = 2 * Real.sqrt L * ∑ k : Fin P.numParts, Real.sqrt ((b k - a k : ℕ) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt L * Real.sqrt ((P.numParts : ℝ) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) := by
        rw [mul_assoc, ← Real.sqrt_mul hL, mul_comm L]

private lemma abs_newsvendorGrad_alg2RepDecision_le {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b)
    {G : ℕ → Measure ℝ} (hG : ∀ k < T, IsProbabilityMeasure (G k))
    (hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ k < T, Continuous (cdf (G k)))
    {d : ℕ → ℝ} (hgood : ∀ s t, s ≤ t → t < T →
      ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : ∀ (k : Fin Q.numParts) {a b' c : ℕ}, Q.partStart k ≤ a → a ≤ b' → b' ≤ c →
      c < Q.partEnd k → ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G c) y| ≤
        cAvg * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ)))
    (τ : Fin (alg2RepEpochPartition T xBar h b δ d).numParts)
    {u : ℕ} (hu : u ∈ Finset.Ico ((alg2RepEpochPartition T xBar h b δ d).partStart τ + 1)
      ((alg2RepEpochPartition T xBar h b δ d).partEnd τ)) :
    let P := alg2RepEpochPartition T xBar h b δ d
    let R := refinePartitions P Q
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    ∀ hu_T : u < T,
      |newsvendorGrad h b (G u) (alg2RepDecision T xBar h b δ d u)| ≤
        (h + b) * ((41 / 7) * Real.sqrt (L / ((u - P.partStart τ : ℕ) : ℝ)) +
          (61 / 14 + cAvg) *
            Real.sqrt (L / ((u - R.partStart (R.partIndex hu_T) + 1 : ℕ) : ℝ))) := by
  intro P R L hu_T
  have _ : IsProbabilityMeasure (G u) := hG u hu_T
  let l := P.partStart τ
  let t := u - 1
  let m := R.partIndex hu_T
  let s := R.partStart m
  obtain ⟨hu_gt, hu_lt⟩ := Finset.mem_Ico.mp hu
  have hu_gt' : l + 1 ≤ u := hu_gt
  have hu_lt' : u < (alg2RepEpochPartition T xBar h b δ d).partEnd τ := hu_lt
  have hlt : l ≤ t := by dsimp [t]; omega
  have htu : t + 1 = u := by dsimp [t]; omega
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  have hL_nn := log_two_mul_sq_div_nonneg (by omega : 1 ≤ T) hδ0 hδ1
  have hL1 := one_le_sqrt_log_two_mul_sq_div hT hδ0 hδ1
  have hnot_res := not_alg2RepRestartAt_of_interior (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := δ) (D := d) τ hlt (htu.symm ▸ hu_lt')
  have hstart_t : alg2RepEpochStart T xBar h b δ d t = l :=
    alg2RepEpochStart_eq_partStart τ hlt (by dsimp [t]; omega)
  have hstart_u : alg2RepEpochStart T xBar h b δ d u = l :=
    alg2RepEpochStart_eq_partStart τ (Nat.le_of_succ_le hu_gt) hu_lt'
  let X' := alg2ActiveSet T xBar h b δ d l u
  have hact_u : alg2RepActiveSet T xBar h b δ d u = X' := by
    rw [alg2RepActiveSet_eq, hstart_u]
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
  let B : ℝ := (27 / 7) * Real.sqrt (L / ((u - l : ℕ) : ℝ)) +
    (61 / 14 + cAvg) * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ))
  have hcdf_close : ∀ y ∈ Set.Icc 0 (sSup X'), |empCdfInterval d l t y - cdf (G u) y| ≤ B := by
    intro y hy
    have hidx := R.partIndex_spec hu_T
    obtain ⟨τ', hτ1, hτ2⟩ := refinePartitions_sub_left P Q m
    obtain ⟨k, hk1, hk2⟩ := refinePartitions_sub_right P Q m
    have hτ_eq := P.part_unique_of_mem ⟨hτ1.trans hidx.1, lt_of_lt_of_le hidx.2 hτ2⟩
      ⟨by omega, hu_lt⟩
    rw [hτ_eq] at hτ1
    have hsu_le : s ≤ u := hidx.1
    rcases eq_or_lt_of_le hsu_le with hsu | hsu_lt
    · have hus1 : ((u - s + 1 : ℕ) : ℝ) = 1 := by
        exact_mod_cast (show u - s + 1 = 1 by omega)
      have h1_le : (1 : ℝ) ≤ Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := by
        rw [hus1, div_one]; exact hL1
      have hdiff1 : |empCdfInterval d l t y - cdf (G u) y| ≤ 1 := by
        rw [abs_le, empCdfInterval_def]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc l t, (if d j ≤ y then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        refine ⟨by linarith [cdf_le_one (G u) y,
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (t - l + 1))) hsum_nn], ?_⟩
        have hsum : ∑ j ∈ Finset.Icc l t, (if d j ≤ y then (1 : ℝ) else 0) ≤
            ((t - l + 1 : ℕ) : ℝ) := by
          refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
            fun _ _ ↦ by split_ifs <;> norm_num).trans_eq ?_
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
            show t + 1 - l = t - l + 1 by omega]
        have hmul := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
          (inv_mul_cancel₀ (by positivity : ((t - l + 1 : ℕ) : ℝ) ≠ 0))
        linarith [cdf_nonneg (G u) y]
      have hnn1 : 0 ≤ Real.sqrt (L / ((u - l : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
      dsimp [B]; nlinarith
    · have hst : s ≤ t := by dsimp [t]; omega
      have htu_le : t ≤ u := by dsimp [t]; omega
      have hks_st := (abs_empCdf_sub_avgCdf_le_ksSupInterval d G s t y).trans
        (hgood s t hst (htu_le.trans_lt hu_T))
      have havg_st : |avgCdfInterval G s t y - cdf (G u) y| ≤
          cAvg * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) :=
        hAvg k hk1 hst htu_le (lt_of_lt_of_le hidx.2 hk2) y
      have hks_st_sc : Real.sqrt (L / ((t - s + 1 : ℕ) : ℝ)) ≤
          (10 / 7) * Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) :=
        sqrt_div_le_ten_sevenths_sqrt_div hL_nn (Nat.cast_pos.mpr (by omega))
          (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (by dsimp [t]; omega : u - s + 1 ≤ 2 * (t - s + 1)))
      have htri2 := abs_sub_le (empCdfInterval d s t y) (avgCdfInterval G s t y) (cdf (G u) y)
      rcases eq_or_lt_of_le hlt with hlt_eq | hlt_strict
      · have hsl : s = l := by
          have hl_le_s : l ≤ s := hτ1
          omega
        have heq_lt : empCdfInterval d l t y = empCdfInterval d s t y := by rw [hsl]
        rw [heq_lt]
        have hnn1 : 0 ≤ Real.sqrt (L / ((u - l : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
        dsimp [B, L] at hks_st havg_st hks_st_sc hnn1 hnn2 ⊢; linarith
      · have htl_pos : 1 ≤ t - l + 1 := by omega
        have htl_sq : Real.sqrt ((t - l + 1 : ℕ) : ℝ) ≤ ((t - l + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]
          have h1 : (1 : ℝ) ≤ ((t - l + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr htl_pos
          exact ⟨by positivity, by nlinarith⟩
        have hpred : |empCdfInterval d l t y - empCdfInterval d l (t - 1) y| ≤
            1 / Real.sqrt ((t - l + 1 : ℕ) : ℝ) := by
          refine (abs_empCdfInterval_sub_pred_le d hlt y).trans ?_
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr htl_pos)) htl_sq
        have hpred_sc : 1 / Real.sqrt ((t - l + 1 : ℕ) : ℝ) ≤
            Real.sqrt (L / ((u - l : ℕ) : ℝ)) := by
          rw [Real.sqrt_div hL_nn, show t - l + 1 = u - l by omega]
          exact div_le_div_of_nonneg_right hL1 (Real.sqrt_nonneg _)
        have hx_u_le_t : sSup X' ≤ alg2RepDecision T xBar h b δ d t := by
          rw [alg2RepDecision_def, alg2RepActiveSet_eq, hstart_t]
          exact csSup_le_csSup
            ⟨xBar, fun _ hz ↦ (alg2ActiveSet_subset_Icc T xBar h b δ d l t hz).2⟩
            hX'_ne (by dsimp only [X']; rw [← htu]; exact alg2ActiveSet_antitone (Nat.le_succ t))
        have hy_t : y ∈ Set.Icc 0 (alg2RepDecision T xBar h b δ d t) :=
          ⟨hy.1, hy.2.trans hx_u_le_t⟩
        have hls : l ≤ s := hτ1
        have hno_ks : ¬ (detectThreshold T δ (t - l) (t - s + 1) <
            empKsDiffOn d (alg2RepDecision T xBar h b δ d t) l (t - 1) s t) := fun hgt ↦
          hnot_res (by
            rw [alg2RepRestartAt_iff]; dsimp only; rw [← alg2RepDecision_def, hstart_t]
            dsimp only [L] at hX'_eq; rw [hX'_eq]
            exact Or.inr (Or.inl ⟨hlt_strict, s, Finset.mem_Icc.mpr ⟨hls, hst⟩, hgt⟩))
        push Not at hno_ks
        have h1 := (abs_empCdf_sub_le_empKsDiffOn d hy_t l (t - 1) s t).trans hno_ks
        rw [detectThreshold_def] at h1
        have hsc1 := sqrt_div_le_ten_sevenths_sqrt_div
          (a := ((t - l : ℕ) : ℝ)) (b := ((u - l : ℕ) : ℝ)) hL_nn
          (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (by dsimp [t]; omega : u - l ≤ 2 * (t - l)))
        have hnn2 : 0 ≤ Real.sqrt (L / ((u - s + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have htri0 := abs_sub_le (empCdfInterval d l t y) (empCdfInterval d s t y) (cdf (G u) y)
        have htri1 := abs_sub_le (empCdfInterval d l t y) (empCdfInterval d l (t - 1) y)
          (empCdfInterval d s t y)
        dsimp [B, L] at hks_st havg_st hks_st_sc hpred hpred_sc h1 hsc1 hnn2 ⊢; linarith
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
          have hvn_ico : v n ∈ Set.Ico 0 (sSup X') := ⟨hvn0.le, hv_lt n⟩
          have hvn_icc : v n ∈ Set.Icc 0 (sSup X') := ⟨hvn0.le, (hv_lt n).le⟩
          have hg_emp := hgrad_upper_Ico (v n) hvn_ico
          rw [empGradInterval_newsvendorSubgrad h b d hlt (v n)] at hg_emp
          have hcdf_n := (abs_le.mp (hcdf_close (v n) hvn_icc)).1
          rw [newsvendorGrad_def]; nlinarith
      have hgrad_cont : Continuous (newsvendorGrad h b (G u)) :=
        (continuous_const.mul (hcont u hu_T)).sub continuous_const
      exact le_of_tendsto ((hgrad_cont.tendsto (sSup X')).comp hv_lim) hev_le
  rw [hx_u_eq, abs_le]
  refine ⟨?_, ?_⟩ <;> (dsimp [B, l, s, m] at hgrad_lb hgrad_ub ⊢; linarith)

lemma newsvendorCost_sub_le_xBar_mul_hb {h b xBar : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (_hxBar : 0 ≤ xBar) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc 0 xBar)ᶜ = 0)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 xBar) :
    newsvendorCost h b ν x - newsvendorCost h b ν y ≤ xBar * (h + b) := by
  have hae : ∀ᵐ d ∂ν, d ∈ Set.Icc 0 xBar := by rwa [ae_iff]
  have h1 : newsvendorCost h b ν x ≤ (h + b) * xBar := by
    rw [newsvendorCost_def]
    refine (integral_mono_ae (integrable_newsvendorLoss hsupp x) (integrable_const _)
      (hae.mono fun d hd ↦ newsvendorLoss_le_of_mem_Icc hh hb hx hd)).trans_eq ?_
    simp
  have h2 : 0 ≤ newsvendorCost h b ν y := by
    rw [newsvendorCost_def]; exact integral_nonneg fun d ↦ newsvendorLoss_nonneg hh hb y d
  linarith

private lemma sum_censored_general_regret_of_avg_bound {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ k < T, IsProbabilityMeasure (G k))
    (hsupp : ∀ k < T, G k (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ k < T, Continuous (cdf (G k)))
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
      xBar * (h + b) * ((89 / 7) * Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) +
        2 * (61 / 14 + cAvg) * Real.sqrt ((R.numParts : ℝ) * (T : ℝ) * L)) := by
  intro P R L
  have hL_nn := log_two_mul_sq_div_nonneg (by omega : 1 ≤ T) hδ0 hδ1
  have hL1 := one_le_sqrt_log_two_mul_sq_div hT hδ0 hδ1
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  let tail : ℕ → ℝ := fun u ↦
    if hu : u < T then Real.sqrt (L / ((u - R.partStart (R.partIndex hu) + 1 : ℕ) : ℝ)) else 0
  have hepoch : ∀ τ : Fin P.numParts,
      ∑ u ∈ Finset.Ico (P.partStart τ) (P.partEnd τ),
        (newsvendorCost h b (G u) (alg2RepDecision T xBar h b δ d u) -
          newsvendorCost h b (G u) (xStar u)) ≤
      xBar * (h + b) * Real.sqrt L +
        xBar * (h + b) * (41 / 7) * ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ),
          Real.sqrt (L / ((u - (P.partStart τ + 1) + 1 : ℕ) : ℝ)) +
        xBar * (h + b) * (61 / 14 + cAvg) *
          ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ), tail u := fun τ ↦ by
    rw [Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ)]
    have _ : IsProbabilityMeasure (G (P.partStart τ)) := hG _ (P.partStart_lt τ)
    have hbot : newsvendorCost h b (G (P.partStart τ))
          (alg2RepDecision T xBar h b δ d (P.partStart τ)) -
        newsvendorCost h b (G (P.partStart τ)) (xStar (P.partStart τ)) ≤
        xBar * (h + b) * Real.sqrt L :=
      (newsvendorCost_sub_le_xBar_mul_hb (y := xStar (P.partStart τ))
        hh hb hxBar (hsupp _ (P.partStart_lt τ))
        (alg2RepDecision_mem_Icc (T := T) (h := h) (b := b) (δ := δ) hxBar d _)).trans
        (le_mul_of_one_le_right (by positivity) hL1)
    have hint : ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ),
          (newsvendorCost h b (G u) (alg2RepDecision T xBar h b δ d u) -
            newsvendorCost h b (G u) (xStar u)) ≤
        ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ),
          (xBar * (h + b) * (41 / 7) *
              Real.sqrt (L / ((u - (P.partStart τ + 1) + 1 : ℕ) : ℝ)) +
            xBar * (h + b) * (61 / 14 + cAvg) * tail u) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_T : u < T := (Finset.mem_Ico.mp hu).2.trans_le (P.partEnd_le τ)
      have _ : IsProbabilityMeasure (G u) := hG u hu_T
      have h1 := newsvendorCost_sub_le_xBar_mul_abs_grad (hsupp u hu_T) hh hb
        (alg2RepDecision_mem_Icc (T := T) (h := h) (b := b) (δ := δ) hxBar d u) (hxStar u hu_T)
      have h2 := abs_newsvendorGrad_alg2RepDecision_le hT hδ0 hδ1 hh hb hG hsupp hcont
        hgood Q hc_nn hAvg τ hu hu_T
      have hu_eq : u - (P.partStart τ + 1) + 1 = u - P.partStart τ := by
        have hu1 := (Finset.mem_Ico.mp hu).1
        change P.partStart τ + 1 ≤ u at hu1; omega
      have h3 := mul_le_mul_of_nonneg_left h2 hxBar
      simp only [tail, hu_T, ↓reduceDIte, hu_eq]
      dsimp only [P, R, L] at h3 ⊢
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hint
    linarith
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hepoch τ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hP_bd := sum_partition_sqrt_div_le_rep P (fun τ ↦ P.partStart τ + 1) P.partEnd
    (fun _ ↦ Nat.le_succ _) (fun _ ↦ le_rfl) hL_nn
  have hR_bd : ∑ τ : Fin P.numParts, ∑ u ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ), tail u ≤
      2 * Real.sqrt ((R.numParts : ℝ) * (T : ℝ) * L) := by
    refine ((P.sum_range_eq_sum_Ico tail).symm ▸ Finset.sum_le_sum fun τ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_succ _) le_rfl)
        fun u _ _ ↦ by dsimp [tail]; split_ifs <;> positivity).trans ?_
    rw [show ∑ u ∈ Finset.range T, tail u = ∑ m : Fin R.numParts, ∑ u ∈ Finset.Ico
        (R.partStart m) (R.partEnd m), Real.sqrt (L / ((u - R.partStart m + 1 : ℕ) : ℝ)) from by
      rw [R.sum_range_eq_sum_Ico]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun u hu ↦ ?_; have hm := Finset.mem_Ico.mp hu; have huT := hm.2.trans_le (R.partEnd_le m)
      simp [tail, huT, (R.partIndex_eq_iff huT m).mpr hm]]
    exact sum_partition_sqrt_div_le_rep R R.partStart R.partEnd
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hL_nn
  have hP_top : (P.numParts : ℝ) * Real.sqrt L ≤ Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) := by
    have h2 : (P.numParts : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr P.numParts_le
    exact (by rw [Real.sqrt_mul (sq_nonneg _) L, Real.sqrt_sq (Nat.cast_nonneg _)] :
      (P.numParts : ℝ) * Real.sqrt L = Real.sqrt (((P.numParts : ℝ) ^ 2) * L)) ▸
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by nlinarith) hL_nn)
  rw [dynamicRegret_def, P.sum_range_eq_sum_Ico]
  have hm_top := mul_le_mul_of_nonneg_left hP_top (by positivity : 0 ≤ xBar * (h + b))
  have hm_P := mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ xBar * (h + b) * (41 / 7))
  have hm_R := mul_le_mul_of_nonneg_left hR_bd
    (by positivity : 0 ≤ xBar * (h + b) * (61 / 14 + cAvg))
  dsimp only [L] at hsum hP_bd hR_bd hP_top hm_top hm_P hm_R ⊢
  linarith

lemma exists_switch_avg_partition {T : ℕ} (hT : 1 ≤ T) (G : ℕ → Measure ℝ) (δ : ℝ) :
    ∃ Q : IntervalPartition T, Q.numParts ≤ switchCount G 0 (T - 1) + 1 ∧
      ∀ (k : Fin Q.numParts) {a b' c : ℕ}, Q.partStart k ≤ a → a ≤ b' → b' ≤ c →
        c < Q.partEnd k → ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G c) y| ≤
          0 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G (switchCount_ge_sum_ite_rep G)
  refine ⟨Q, hQ_num, fun k {a b' c} ha hab hbc hc y ↦ ?_⟩
  rw [avgCdfInterval_def, Finset.sum_congr rfl fun u hu ↦ by
      rw [hQ_const k u c (ha.trans (Finset.mem_Icc.mp hu).1)
        (((Finset.mem_Icc.mp hu).2.trans hbc).trans_lt hc) (ha.trans (hab.trans hbc)) hc],
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show b' + 1 - a = b' - a + 1 by omega,
    ← mul_assoc, inv_mul_cancel₀ (by positivity : ((b' - a + 1 : ℕ) : ℝ) ≠ 0),
    one_mul, sub_self, abs_zero]
  positivity

lemma exists_tv_avg_partition {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t)) :
    ∃ Q : IntervalPartition T,
      (Q.numParts : ℝ) ≤
        2 * tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 ∧
      ∀ (k : Fin Q.numParts) {a b' c : ℕ}, Q.partStart k ≤ a → a ≤ b' → b' ≤ c →
        c < Q.partEnd k → ∀ y : ℝ, |avgCdfInterval G a b' y - cdf (G c) y| ≤
          1 * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ)) := by
  obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition (by omega : 1 ≤ T) (v := fun t ↦
    probTvDist (G t) (G (t - 1))) (fun _ ↦ probTvDist_nonneg _ _)
    (tvVariation_nonneg G 0 (T - 1)) (by simp [tvVariation_def])
  refine ⟨Q, hQ_num, fun k {a b' c} ha hab hbc hc y ↦ ?_⟩
  have hsub := abs_avgCdfInterval_sub_le_tvVariation
    (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt (hc.trans_le (Q.partEnd_le k))))
    le_rfl hab hbc (hab.trans hbc) le_rfl le_rfl y
  rw [avgCdfInterval_self] at hsub
  rw [one_mul]
  have hvar_k : tvVariation G (Q.partStart k) (Q.partEnd k - 1) ≤
      1 / Real.sqrt (Q.partLen k : ℝ) := by simpa [tvVariation_def] using hQ_var k
  have h1 : 1 / Real.sqrt ((c - a + 1 : ℕ) : ℝ) ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((c - a + 1 : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (log_two_mul_sq_div_nonneg (by omega) hδ0 hδ1), one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_sqrt_log_two_mul_sq_div hT hδ0 hδ1)
      (Real.sqrt_nonneg _)
  exact hsub.trans ((tvVariation_mono ha (by omega : c ≤ Q.partEnd k - 1)).trans
    (hvar_k.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by rw [Q.partLen_def]; omega)))).trans h1)))

private lemma thm_censored_nvp_ub_general_of_goodEvent {Ω : Type*} {T : ℕ} (hT : 2 ≤ T)
    {xBar h b δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodEvent T δ G D) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
      32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) ∧
    dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
      80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L := by
  let d : ℕ → ℝ := fun k ↦ D k ω
  let P := alg2RepEpochPartition T xBar h b δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
  have hL_nn := log_two_mul_sq_div_nonneg (by omega : 1 ≤ T) hδ0 hδ1
  have hhb_nn : 0 ≤ xBar * (h + b) := mul_nonneg hxBar (add_nonneg hh hb)
  refine ⟨?_, ?_⟩
  · obtain ⟨Q_sw, hQ_num, hQ_avg⟩ := exists_switch_avg_partition (by omega : 1 ≤ T) G δ
    have hdec := sum_censored_general_regret_of_avg_bound hT hδ0 hδ1 hh hb hxBar hG hsupp hcont
      hxStar (mem_goodEvent_iff.mp hω) Q_sw le_rfl hQ_avg
    let M : ℝ := ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ)
    have hP_le : P.numParts ≤ switchCount G 0 (T - 1) + 1 :=
      alg2Rep_numParts_le_switch (by omega) hδ0 hδ1 hh hb hxBar hG hsupp hcont hω
    have hP_real : (P.numParts : ℝ) ≤ M := Nat.cast_le.mpr hP_le
    have hP_sqrt : Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) ≤ Real.sqrt (M * (T : ℝ) * L) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP_real (Nat.cast_nonneg T)) hL_nn)
    have hR_sqrt : Real.sqrt (((refinePartitions P Q_sw).numParts : ℝ) * (T : ℝ) * L) ≤
        2 * Real.sqrt (M * (T : ℝ) * L) := by
      rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
      have hR_le : ((refinePartitions P Q_sw).numParts : ℝ) ≤ 4 * M := by
        dsimp [M]; exact_mod_cast (numParts_refinePartitions_le P Q_sw).trans (by omega)
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR_le (Nat.cast_nonneg T)) hL_nn).trans_eq (by ring))
    have hm1 := mul_le_mul_of_nonneg_left hP_sqrt hhb_nn
    have hm2 := mul_le_mul_of_nonneg_left hR_sqrt hhb_nn
    have hrem : 0 ≤ xBar * (h + b) * Real.sqrt (M * (T : ℝ) * L) := by positivity
    dsimp only [d, P, L, M] at hdec hm1 hm2 hrem
    change dynamicRegret _ (alg2RepDecision T xBar h b δ (fun k ↦ D k ω)) _ _ ≤ _
    linarith
  · let V := tvVariation G 0 (T - 1); have hV_nn := tvVariation_nonneg G 0 (T - 1)
    obtain ⟨Q_tv, hQ_num, hQ_avg⟩ := exists_tv_avg_partition hT hδ0 hδ1 hG
    have hdec := sum_censored_general_regret_of_avg_bound hT hδ0 hδ1 hh hb hxBar hG hsupp hcont
      hxStar (mem_goodEvent_iff.mp hω) Q_tv zero_le_one hQ_avg
    have hP_le_V := alg2Rep_numParts_le_tv (by omega) hδ0 hδ1 hh hb hxBar hG hsupp hcont hω
    have hsqrt_bd : ∀ {m : ℕ}, (m : ℝ) ≤ 4 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 3 →
        Real.sqrt ((m : ℝ) * (T : ℝ) * L) ≤
          2 * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L := fun hm ↦
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm
        (Nat.cast_nonneg T))).trans (sqrt_four_mul_v_add_three_mul_T_le hV_nn (by omega)))
        (Real.sqrt_nonneg L)).trans_eq' (Real.sqrt_mul (by positivity) L).symm
    have hVT : 0 ≤ V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have h2a := hsqrt_bd (by linarith :
      (P.numParts : ℝ) ≤ 4 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 3)
    have h2b := hsqrt_bd (m := (refinePartitions P Q_tv).numParts) (by linarith
      [(by exact_mod_cast (numParts_refinePartitions_le P Q_tv).trans (Nat.sub_le _ _) :
        ((refinePartitions P Q_tv).numParts : ℝ) ≤ (P.numParts : ℝ) + (Q_tv.numParts : ℝ))])
    have hm1 := mul_le_mul_of_nonneg_left h2a hhb_nn
    have hm2 := mul_le_mul_of_nonneg_left h2b hhb_nn
    have hrem : 0 ≤ xBar * (h + b) * (V ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L := by positivity
    dsimp only [d, P, L, V] at hdec hm1 hm2 hrem
    change dynamicRegret _ (alg2RepDecision T xBar h b δ (fun k ↦ D k ω)) _ _ ≤ _
    linarith

/-- High-probability switch-number and total-variation dynamic regret bounds for the uncensored
repaired Algorithm 2 surrogate (`alg2RepDecision`, `\label{thm:censored-nvp-ub-general}`). -/
theorem thm_censored_nvp_ub_general_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
        32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
        80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L} :=
  (goodEvent_measureReal_ge (by omega : 1 ≤ T) hδ0 hδ1 hD hindep hmap).trans
    (measureReal_mono fun _ hω ↦
      thm_censored_nvp_ub_general_of_goodEvent hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hxStar hω)

lemma expected_regret_alg2Rep_of_goodEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b R : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar) (hR : 0 ≤ R)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0)
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hgood_bd : ∀ ω ∈ goodEvent T (1 / (T : ℝ)) G D,
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b (1 / (T : ℝ)) (fun k ↦ D k ω) t) xStar T ≤ R) :
    ∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b (1 / (T : ℝ)) (fun k ↦ D k ω) t) xStar T ∂μ ≤
      R + xBar * (h + b) := by
  let δ : ℝ := 1 / (T : ℝ); have hTpos : (0 : ℝ) < T := by positivity
  have hδ0 : 0 < δ := one_div_pos.mpr hTpos
  have hδ1 : δ < 1 := (div_lt_one hTpos).mpr (by exact_mod_cast hT)
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  let E_good := goodEvent T δ G D
  have hE_meas : MeasurableSet E_good := measurableSet_goodEvent hG hD
  have hEc_prob : μ.real E_goodᶜ ≤ δ := (probReal_compl_eq_one_sub hE_meas).trans_le
    (sub_le_comm.mp (goodEvent_measureReal_ge (by omega : 1 ≤ T) hδ0 hδ1 hD hindep hmap))
  let reg : Ω → ℝ := fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
    (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T
  have hreg_bd : ∀ ω, |reg ω| ≤ xBar * (h + b) * (T : ℝ) := fun ω ↦ by
    dsimp [reg]; rw [dynamicRegret_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ xBar * (h + b)) fun t ht ↦ ?_).trans_eq (by simp; ring))
    have ht_T := Finset.mem_range.mp ht; have _ : IsProbabilityMeasure (G t) := hG t ht_T
    rw [abs_le]
    have hlow := newsvendorCost_sub_le_xBar_mul_hb
      (y := alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) hh hb hxBar (hsupp t ht_T)
      (hxStar t ht_T)
    have hhigh := newsvendorCost_sub_le_xBar_mul_hb (y := xStar t) hh hb hxBar (hsupp t ht_T)
      (alg2RepDecision_mem_Icc (T := T) (h := h) (b := b) (δ := δ) hxBar (fun k ↦ D k ω) t)
    exact ⟨by linarith, hhigh⟩
  have hmeas : Measurable reg := by
    simp_rw [reg, dynamicRegret_def]
    refine Finset.measurable_sum (Finset.range T) fun t ht ↦ ?_
    have ht_T := Finset.mem_range.mp ht; have _ : IsProbabilityMeasure (G t) := hG t ht_T
    have hcont_c : Continuous (newsvendorCost h b (G t)) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        rw [Metric.continuousAt_iff]; intro ε hε
        refine ⟨ε / (h + b + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
        rw [Real.dist_eq, newsvendorCost_def, newsvendorCost_def,
          ← integral_sub (integrable_newsvendorLoss (hsupp t ht_T) y)
            (integrable_newsvendorLoss (hsupp t ht_T) x), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_lt ?_
        have hpt : ∀ d, ‖newsvendorLoss h b y d - newsvendorLoss h b x d‖ ≤ (h + b) * |y - x| :=
          fun d ↦ (Real.norm_eq_abs _).trans_le (abs_newsvendorLoss_sub_le hh hb y x d)
        refine (integral_mono ((integrable_newsvendorLoss (hsupp t ht_T) y).sub
          (integrable_newsvendorLoss (hsupp t ht_T) x)).norm
          (integrable_const _) hpt).trans_lt ?_
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [Real.dist_eq] at hy
        have hlt1 : (h + b) * |y - x| ≤ (h + b) * (ε / (h + b + 1)) :=
          mul_le_mul_of_nonneg_left hy.le hhb
        have hlt2 : (h + b) * (ε / (h + b + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
        linarith
    exact (hcont_c.measurable.comp (measurable_alg2RepDecision hxBar hhb hD ht_T)).sub
      measurable_const
  have hint : Integrable reg μ := Integrable.of_bound hmeas.aestronglyMeasurable
    (xBar * (h + b) * (T : ℝ)) (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hreg_bd ω))
  have hbad_int : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ xBar * (h + b) := by
    have hmono : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ ∫ _ in E_goodᶜ, (xBar * (h + b) * (T : ℝ)) ∂μ :=
      integral_mono_ae hint.integrableOn (integrable_const _).integrableOn
        (ae_of_all _ fun ω ↦ (le_abs_self _).trans (hreg_bd ω))
    rw [setIntegral_const, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_right hEc_prob (by positivity : 0 ≤ xBar * (h + b) * (T : ℝ)),
      (by dsimp [δ]; field_simp [hTpos.ne'] : δ * (xBar * (h + b) * (T : ℝ)) = xBar * (h + b))]
  have hm := integral_mono_ae hint.integrableOn (integrable_const R).integrableOn
    (ae_restrict_of_forall_mem hE_meas hgood_bd)
  rw [setIntegral_const, smul_eq_mul] at hm
  linarith [integral_add_compl hE_meas hint,
    mul_le_mul_of_nonneg_right (measureReal_le_one : μ.real E_good ≤ 1) hR]

/-- Expected dynamic regret corollary for the uncensored `alg2RepDecision` surrogate at
`δ = 1 / T` (`\label{thm:censored-nvp-ub-general}`). -/
theorem expected_regret_censored_nvp_ub_general_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ∂μ ≤
      80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L + xBar * (h + b)) := by
  have hTpos : (0 : ℝ) < T := by positivity
  have h2T3 : 2 * (T : ℝ) ^ 2 / (1 / (T : ℝ)) = 2 * (T : ℝ) ^ 3 := by field_simp [hTpos.ne']
  have hV_nn := tvVariation_nonneg G 0 (T - 1)
  have hL_nn : 0 ≤ Real.log (2 * (T : ℝ) ^ 3) := h2T3 ▸ log_two_mul_sq_div_nonneg (by omega)
    (one_div_pos.mpr hTpos) ((div_lt_one hTpos).mpr (by exact_mod_cast hT))
  refine ⟨expected_regret_alg2Rep_of_goodEvent hT hh hb hxBar (by positivity) hG hsupp hxStar hD
      hindep hmap fun ω hω ↦ h2T3 ▸ (thm_censored_nvp_ub_general_of_goodEvent hT
        (one_div_pos.mpr hTpos) ((div_lt_one hTpos).mpr (by exact_mod_cast hT)) hh hb hxBar hG
        hsupp hcont hxStar hω).1,
    expected_regret_alg2Rep_of_goodEvent hT hh hb hxBar (by positivity) hG hsupp hxStar hD
      hindep hmap fun ω hω ↦ h2T3 ▸ (thm_censored_nvp_ub_general_of_goodEvent hT
        (one_div_pos.mpr hTpos) ((div_lt_one hTpos).mpr (by exact_mod_cast hT)) hh hb hxBar hG
        hsupp hcont hxStar hω).2⟩

private lemma dynamicRegret_congr_lt {E : Type*} (f : ℕ → E → ℝ) {x₁ x₂ xStar : ℕ → E}
    {T : ℕ} (hx : ∀ t < T, x₁ t = x₂ t) :
    dynamicRegret f x₁ xStar T = dynamicRegret f x₂ xStar T := by
  rw [dynamicRegret_def, dynamicRegret_def]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hx t (Finset.mem_range.mp ht)]

private lemma dynamicRegret_alg2RepCensored_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {G : ℕ → Measure ℝ} (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    (fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
      (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T) =ᵐ[μ]
    (fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
      (fun t ↦ alg2RepDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T) :=
  (alg2RepCensored_ae_eq_alg2Rep hxBar hhb hcont hD hindep hmap).mono fun _ hω ↦
    dynamicRegret_congr_lt _ hω.1

/-- High-probability switch-number and total-variation dynamic regret bounds for sequential
censored-feedback repaired Algorithm 2 (`alg2RepCensoredDecision`,
`\label{thm:censored-nvp-ub-general}`, `\label{alg:saacensored}`). -/
theorem thm_censored_nvp_ub_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T ≤
        32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T ≤
        80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L} := by
  have hae := dynamicRegret_alg2RepCensored_ae_eq (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := δ) (xStar := xStar) hxBar (add_nonneg hh hb) hcont hD hindep hmap
  have hrep := thm_censored_nvp_ub_general_rep hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hxStar hD
    hindep hmap
  refine hrep.trans_eq ?_
  rw [measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr (hae.mono fun _ hω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hω]

/-- Expected dynamic regret corollary for sequential censored-feedback repaired Algorithm 2
(`alg2RepCensoredDecision`) at `δ = 1 / T` (`\label{thm:censored-nvp-ub-general}`,
`\label{alg:saacensored}`). -/
theorem expected_regret_censored_nvp_ub_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T ∂μ ≤
      32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepCensoredDecision T xBar h b δ (fun k x ↦ min x (D k ω)) t) xStar T ∂μ ≤
      80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L + xBar * (h + b)) := by
  have hae := dynamicRegret_alg2RepCensored_ae_eq (T := T) (xBar := xBar) (h := h) (b := b)
    (δ := 1 / (T : ℝ)) (xStar := xStar) hxBar (add_nonneg hh hb) hcont hD hindep hmap
  have hrep := expected_regret_censored_nvp_ub_general_rep hT hh hb hxBar hG hsupp hcont hxStar hD
    hindep hmap
  exact ⟨(integral_congr_ae hae).trans_le hrep.1, (integral_congr_ae hae).trans_le hrep.2⟩

attribute [local instance] Classical.propDecidable in
/-- High-probability switch-number and total-variation dynamic regret bounds for discrete lost-sale
repaired Algorithm 2 (`alg2RepLostSaleDecision`, `\label{thm:censored-nvp-ub-general}`,
`\label{alg:saacensored}` lost-sale subroutine). -/
theorem thm_censored_nvp_ub_general_lostSale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
            (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ≤
        32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) ∧
      dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
          (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
            (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ≤
        80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L} := by
  simp_rw [alg2RepLostSaleDecision_eq_alg2Rep]
  exact thm_censored_nvp_ub_general_rep hT hδ0 hδ1 hh hb hxBar hG hsupp hcont hxStar hD hindep
    hmap

attribute [local instance] Classical.propDecidable in
/-- Expected dynamic regret corollary for discrete lost-sale repaired Algorithm 2
(`alg2RepLostSaleDecision`) at `δ = 1 / T` (`\label{thm:censored-nvp-ub-general}`,
`\label{alg:saacensored}` lost-sale subroutine). -/
theorem expected_regret_censored_nvp_ub_general_lostSale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ} (hT : 2 ≤ T) {xBar h b : ℝ}
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hxBar : 0 ≤ xBar)
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t))
    (hsupp : ∀ t < T, G t (Set.Icc 0 xBar)ᶜ = 0) (hcont : ∀ t < T, Continuous (cdf (G t)))
    {xStar : ℕ → ℝ} (hxStar : ∀ t < T, xStar t ∈ Set.Icc 0 xBar)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    let δ : ℝ := 1 / (T : ℝ)
    let L := Real.log (2 * (T : ℝ) ^ 3)
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
          (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ∂μ ≤
      32 * xBar * (h + b) * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L) +
        xBar * (h + b)) ∧
    (∫ ω, dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
        (fun t ↦ alg2RepLostSaleDecision T xBar h b δ
          (fun k x ↦ (min x (D k ω), decide (x < D k ω))) t) xStar T ∂μ ≤
      80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L + xBar * (h + b)) := by
  simp_rw [alg2RepLostSaleDecision_eq_alg2Rep]
  exact expected_regret_censored_nvp_ub_general_rep hT hh hb hxBar hG hsupp hcont hxStar hD
    hindep hmap

end RegretGeneral

end Papers.arxiv_2509_18709

end
