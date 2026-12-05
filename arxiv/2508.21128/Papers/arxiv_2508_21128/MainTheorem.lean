module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Papers.arxiv_2508_21128.VarianceAndDiff
public import Papers.arxiv_2508_21128.SamplingAndDeterminant
public import Papers.arxiv_2508_21128.NoiseAndMissCp
public import Papers.arxiv_2508_21128.MatrixAndTrendSingle
public import Papers.arxiv_2508_21128.CostAndFinalTrend
public import Papers.arxiv_2508_21128.FinalTrend
public import Papers.arxiv_2508_21128.FinalTrendProb
public import Papers.arxiv_2508_21128.Seasonality
public import Papers.arxiv_2508_21128.SeasonalityMedian
public import Papers.arxiv_2508_21128.AnomalyAndBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Main STAD Consistency Theorem (`Theorem 1`)

This module formalizes the complete end-to-end consistency theorem (**Theorem 1**) of Zhang,
Pein, and Eckley (`arXiv:2508.21128v1`, Sections 3 and 8.8)
under standard Lean axioms, combining all stages in `stadTheoreticalEstimate` (Steps 0–4: IQR
variance estimation, lag-`D` differenced trend recovery, initial seasonal median estimation,
full-series trend and anomaly selection, final seasonal median estimation, and final CAPA
collective anomaly detection and amplitude estimation):

- `Papers.arxiv_2508_21128.stadFinalErrorConst`: explicit positive constant `C₃ > 0`
  bounding `max {‖Â - A‖₂², ‖T̂ - T‖₂², ‖Ŝ - S‖₂²} / (σ₀² log n)` across Steps 0–4.
- `Papers.arxiv_2508_21128.theorem_main_finite`: finite-sample high-probability bound for
  `stadTheoreticalEstimate` combining the six uniform events of Steps 0–4.
- `Papers.arxiv_2508_21128.theorem_main`: asymptotic consistency (`P_n(Â_n ∈ B_n) → 1` and
  `P_n(max {‖Â_n - A_n‖₂², ‖T̂_n - T_n‖₂², ‖Ŝ_n - S_n‖₂²} ≤ C₃ σ₀² log n) → 1`).

Uses repaired `capaCost` (`sigmaHat ^ 2`), `SegmentLengthAssump` (`μ k ^ 2`), ambient-length
bounds in `AnomalyLengthCombinedAssump`, proportional lag ratio `(max 2 (Q + 1)) * D ≤ n`,
`c_D * n ≤ D`, explicit differenced grid condition, and `σ_min ≤ σ₀` (see `## Formalization Notes`
in `README.md`).
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Auxiliary Monotonicity, Measurability, and Probability Helpers -/

section Helpers

lemma missCpConst_antitone {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : missCpConst d₂ ≤ missCpConst d₁ := by
  rw [missCpConst_def, missCpConst_def]
  have hp1 : 0 < 2 * ((d₁ + 1 : ℕ) : ℝ) ^ 2 * ((4 ^ (d₁ + 1) : ℕ) : ℝ) := by positivity
  refine one_div_le_one_div_of_le hp1 ?_
  have hsq : ((d₁ + 1 : ℕ) : ℝ) ^ 2 ≤ ((d₂ + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : d₁ + 1 ≤ d₂ + 1) 2
  have hpow : ((4 ^ (d₁ + 1) : ℕ) : ℝ) ≤ ((4 ^ (d₂ + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega : d₁ + 1 ≤ d₂ + 1)
  gcongr

lemma anomalyLengthSeasonAssump_of_combined {n Q : ℕ} {γ : ℝ} {A : AnomalyPartition n}
    (hcomb : AnomalyLengthCombinedAssump A Q γ) : AnomalyLengthSeasonAssump A := by
  refine ⟨lt_of_lt_of_le hcomb.htotal ?_⟩
  have hγ0 : 0 < γ := hcomb.hγ₀
  have hγ1 : γ < 1 := hcomb.hγ₁
  have h8 : (8 : ℝ) ≤ (max (4 * (Q + 1)) 8 : ℝ) := by
    exact_mod_cast le_max_right (4 * (Q + 1)) 8
  have hnum : γ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) hγ1.le
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) h8)

lemma segmentLengthTrendAssump_of_segmentLengthAssump {n P D : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D) :
    SegmentLengthTrendAssump A μ σ₀ δ deltaTilde n := by
  have hgap_dom : ∀ k : Fin A.K,
      A.stop k - A.start k ≤ A.gapStop k.1 - A.gapStart k.1 ∧
      A.stop k - A.start k ≤ A.gapStop (k.1 + 1) - A.gapStart (k.1 + 1) := fun k ↦ by
    have hsup : A.stop k - A.start k ≤ Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j :=
      Finset.le_sup (f := fun j : Fin A.K ↦ A.stop j - A.start j) (Finset.mem_univ k)
    have hL := hseg.hsep k.1 k.2.le
    have hR := hseg.hsep (k.1 + 1) (Nat.succ_le_of_lt k.2)
    omega
  refine ⟨hseg.hδ, hseg.hdeltaTilde, hseg.hμ_ne, hseg.hlen, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine (hseg.hlen k).trans ?_
    rw [← Nat.cast_sub (A.lt_of k).le, ← Nat.cast_sub (A.gapStart_le_gapStop k.2.le)]
    exact Nat.cast_le.mpr (hgap_dom k).1
  · refine (hseg.hlen k).trans ?_
    rw [← Nat.cast_sub (A.lt_of k).le, ← Nat.cast_sub (A.gapStart_le_gapStop (by omega))]
    exact Nat.cast_le.mpr (hgap_dom k).2

private lemma diffCostsLogDeltaThresh_antitone_sigma0 (K_bound q_pen : ℕ)
    {C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₁ σ₂ : ℝ}
    (hC₅ : 0 ≤ C₅) (hlam : 0 < lamColl) (hC₄ : 0 < C₄) (hσ₁ : 0 < σ₁) (hσ_le : σ₁ ≤ σ₂) :
    diffCostsLogDeltaThresh K_bound q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₂ ≤
      diffCostsLogDeltaThresh K_bound q_pen C₁₃ C₁₄ C₄ C₅ C₆ lamColl σ₁ := by
  rw [diffCostsLogDeltaThresh_def, diffCostsLogDeltaThresh_def]
  have hc_pos : 0 < min (1 / 2 : ℝ) ((1 / 2) * costExtraCpConst lamColl C₄) :=
    lt_min (by norm_num) (mul_pos (by norm_num) (costExtraCpConst_pos hlam hC₄))
  have hdiv : (q_pen : ℝ) * C₅ / σ₂ ≤ (q_pen : ℝ) * C₅ / σ₁ :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hC₅) hσ₁ hσ_le
  exact max_le_max le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hc_pos.le))

private lemma measurable_iqrScaleEstimate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {y : Ω → Fin n → ℝ} (hy : ∀ i : Fin n, Measurable (fun ω ↦ y ω i)) :
    Measurable (fun ω ↦ iqrScaleEstimate (y ω)) := by
  by_cases hn : 1 < n
  · have hmy : Measurable y := measurable_pi_iff.mpr hy
    have hm_pos : 0 < n - 1 := Nat.sub_pos_of_lt hn
    have hfd : Measurable (fun ω ↦ firstDiff (y ω)) := measurable_pi_iff.mpr fun i ↦ by
      simp_rw [firstDiff_apply]
      exact ((measurable_pi_apply _).comp hmy).sub ((measurable_pi_apply _).comp hmy)
    have hqU : Measurable (fun ω ↦ sampleQuantileUpper (firstDiff (y ω)) hm_pos) := by
      simp_rw [sampleQuantileUpper_def]
      exact (TauCeti.measurable_orderStatistic _).comp hfd
    have hqL : Measurable (fun ω ↦ sampleQuantileLower (firstDiff (y ω)) hm_pos) := by
      simp_rw [sampleQuantileLower_def]
      exact (TauCeti.measurable_orderStatistic _).comp hfd
    simp_rw [iqrScaleEstimate_of_one_lt hn, sampleIQR_def]
    exact measurable_const.mul ((hqU.sub hqL).div_const _)
  · simp_rw [iqrScaleEstimate_def, dite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact measurable_const

private lemma probReal_iInter_fin_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (E : Fin m → Set Ω)
    (hE : ∀ k : Fin m, NullMeasurableSet (E k) P) :
    NullMeasurableSet (⋂ k : Fin m, E k) P ∧
      1 - ∑ k : Fin m, P.real (E k)ᶜ ≤ P.real (⋂ k : Fin m, E k) := by
  have h_null : NullMeasurableSet (⋂ k : Fin m, E k) P := NullMeasurableSet.iInter hE
  refine ⟨h_null, ?_⟩
  have hcompl_eq : (⋂ k : Fin m, E k)ᶜ = ⋃ k : Fin m, (E k)ᶜ := by ext ω; simp
  have hcompl_le : P.real (⋂ k : Fin m, E k)ᶜ ≤ ∑ k : Fin m, P.real (E k)ᶜ := by
    rw [hcompl_eq]
    exact measureReal_iUnion_fintype_le fun k ↦ (E k)ᶜ
  rw [measureReal_compl₀ h_null, probReal_univ] at hcompl_le
  linarith only [hcompl_le]

private lemma min_len_with_gaps_of_segmentLengthAssump {n P D d : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D)
    (hmin : ∀ j : Fin A.K, 3 * 4 ^ (d + 1) ≤ A.stop j - A.start j) :
    ∀ j : Fin A.K,
      3 * 4 ^ (d + 1) ≤ A.stop j - A.start j ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop j.1 - A.gapStart j.1 ∧
      3 * 4 ^ (d + 1) ≤ A.gapStop (j.1 + 1) - A.gapStart (j.1 + 1) := by
  intro j
  have hsup : A.stop j - A.start j ≤ Finset.univ.sup fun k : Fin A.K ↦ A.stop k - A.start k :=
    Finset.le_sup (f := fun k : Fin A.K ↦ A.stop k - A.start k) (Finset.mem_univ j)
  have hL := hseg.hsep j.1 j.2.le
  have hR := hseg.hsep (j.1 + 1) (Nat.succ_le_of_lt j.2)
  have hm := hmin j
  exact ⟨hm, by omega, by omega⟩

private lemma diffAnomalyPartition_min_len_le {n P D d_diff d_full : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ}
    (hseg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D)
    (hd : d_diff ≤ d_full)
    (hmin : ∀ j : Fin A.K, 3 * 4 ^ (d_full + 1) ≤ A.stop j - A.start j) :
    ∀ j : Fin (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).K,
      3 * 4 ^ (d_diff + 1) ≤
        (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).stop j -
          (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).start j ∧
      3 * 4 ^ (d_diff + 1) ≤
        (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).gapStop j.1 -
          (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).gapStart j.1 ∧
      3 * 4 ^ (d_diff + 1) ≤
        (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).gapStop (j.1 + 1) -
          (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap).gapStart
            (j.1 + 1) := by
  set A_D := diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap with hA_D_def
  intro j
  have hK : A_D.K = 2 * A.K := diffAnomalyPartition_K D A _ _
  have hk_lt : j.1 / 2 < A.K := by have := Nat.lt_of_lt_of_eq j.isLt hK; omega
  let k : Fin A.K := ⟨j.1 / 2, hk_lt⟩
  let M_len := Finset.univ.sup fun i : Fin A.K ↦ A.stop i - A.start i
  have hstart_ev : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 = 0 →
      A_D.start k' = A.start ⟨k'.1 / 2, hk⟩ - D := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_start_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hstart_od : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 ≠ 0 →
      A_D.start k' = A.start ⟨k'.1 / 2, hk⟩ := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_start_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hstop_ev : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 = 0 →
      A_D.stop k' = A.stop ⟨k'.1 / 2, hk⟩ - D := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_stop_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hstop_od : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 ≠ 0 →
      A_D.stop k' = A.stop ⟨k'.1 / 2, hk⟩ := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_stop_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hlen_eq : A_D.stop j - A_D.start j = A.stop k - A.start k := by
    have hD_le : D ≤ A.start k := by
      have h0 := hseg.lag_le_gap 0 (Nat.zero_le A.K)
      have hk_pos : 0 < A.K := Nat.lt_of_le_of_lt (Nat.zero_le _) hk_lt
      rw [A.gapStart_zero, A.gapStop_lt hk_pos, Nat.sub_zero] at h0
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_gt
      · have : (⟨0, hk_pos⟩ : Fin A.K) = k := Fin.ext hk0.symm
        rwa [← this]
      · have := A.start_lt_stop_of_lt (k₁ := ⟨0, hk_pos⟩) (k₂ := k) (Fin.mk_lt_mk.mpr hk_gt)
        have := A.lt_of ⟨0, hk_pos⟩
        omega
    have hlt_k : A.start ⟨j.1 / 2, hk_lt⟩ < A.stop ⟨j.1 / 2, hk_lt⟩ := A.lt_of k
    have hD_k : D ≤ A.start ⟨j.1 / 2, hk_lt⟩ := hD_le
    by_cases hm : j.1 % 2 = 0
    · rw [hstop_ev j hk_lt hm, hstart_ev j hk_lt hm]
      change A.stop ⟨j.1 / 2, hk_lt⟩ - D - (A.start ⟨j.1 / 2, hk_lt⟩ - D) =
        A.stop ⟨j.1 / 2, hk_lt⟩ - A.start ⟨j.1 / 2, hk_lt⟩
      omega
    · rw [hstop_od j hk_lt hm, hstart_od j hk_lt hm]
  have hgap_ge_M : ∀ r : ℕ, r ≤ A_D.K → M_len ≤ A_D.gapStop r - A_D.gapStart r := by
    intro r hr; have hDpos := hseg.hD_pos
    rcases Nat.eq_zero_or_pos A.K with hK0 | hKpos
    · have : M_len = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ Fin.elim0 (hK0 ▸ i))
      omega
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have h0lt : 0 < A_D.K := by omega
        have hf0 : (⟨(⟨0, h0lt⟩ : Fin A_D.K).1 / 2, by simp only [Nat.zero_div]; exact hKpos⟩ :
            Fin A.K) = ⟨0, hKpos⟩ := Fin.ext (by simp)
        rw [A_D.gapStart_zero, A_D.gapStop_lt h0lt, Nat.sub_zero,
          hstart_ev ⟨0, h0lt⟩ (by simp only [Nat.zero_div]; exact hKpos) (by simp), hf0]
        have hhi0 := hseg.hlag_hi 0 (Nat.zero_le _)
        rw [A.gapStart_zero, A.gapStop_lt hKpos, Nat.sub_zero] at hhi0; omega
      · rcases Nat.lt_or_eq_of_le hr with hr_lt | rfl
        · rw [← Nat.sub_add_cancel hr_pos, A_D.gapStart_succ (by omega : r - 1 < A_D.K),
            Nat.sub_add_cancel hr_pos, A_D.gapStop_lt hr_lt]
          have hdiv_r : r / 2 < A.K := by omega
          by_cases hmod : r % 2 = 0
          · have hdiv_p : (r - 1) / 2 < A.K := by omega
            rw [hstart_ev ⟨r, hr_lt⟩ hdiv_r hmod,
              hstop_od ⟨r - 1, by omega⟩ hdiv_p (by simp; omega)]
            have hhi := hseg.hlag_hi (r / 2) (by omega)
            have hgs : A.gapStart (r / 2) = A.stop ⟨(r - 1) / 2, hdiv_p⟩ := by
              simpa [show (r - 1) / 2 + 1 = r / 2 by omega] using
                A.gapStart_succ (k := (r - 1) / 2) (by omega)
            rw [hgs, A.gapStop_lt hdiv_r] at hhi; dsimp only [M_len] at *; omega
          · have hf : (⟨(r - 1) / 2, by omega⟩ : Fin A.K) = ⟨r / 2, hdiv_r⟩ :=
              Fin.ext (by simp; omega)
            rw [hstart_od ⟨r, hr_lt⟩ hdiv_r hmod,
              hstop_ev ⟨r - 1, by omega⟩ (by omega) (by simp; omega), hf]
            have := Finset.le_sup (f := fun i : Fin A.K ↦ A.stop i - A.start i)
              (Finset.mem_univ ⟨r / 2, hdiv_r⟩)
            have := hseg.hlag_lo
            have h0 := hseg.lag_le_gap 0 (Nat.zero_le A.K)
            have hk_pos : 0 < A.K := Nat.lt_of_le_of_lt (Nat.zero_le _) hdiv_r
            rw [A.gapStart_zero, A.gapStop_lt hk_pos, Nat.sub_zero] at h0
            have hD_le : D ≤ A.start ⟨r / 2, hdiv_r⟩ := by
              rcases Nat.eq_zero_or_pos (r / 2) with h0r | hposr
              · have : (⟨0, hk_pos⟩ : Fin A.K) = ⟨r / 2, hdiv_r⟩ := Fin.ext h0r.symm
                rwa [← this]
              · have := A.start_lt_stop_of_lt (k₁ := ⟨0, hk_pos⟩) (k₂ := ⟨r / 2, hdiv_r⟩)
                  (Fin.mk_lt_mk.mpr hposr)
                have := A.lt_of ⟨0, hk_pos⟩
                omega
            dsimp only [M_len] at *; omega
        · have hAD_pos : 0 < A_D.K := by omega
          have hgs : A_D.gapStart A_D.K = A_D.stop ⟨A_D.K - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hAD_pos] using A_D.gapStart_succ (k := A_D.K - 1) (by omega)
          have hfp : (⟨(A_D.K - 1) / 2, by omega⟩ : Fin A.K) = ⟨A.K - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [A_D.gapStop_K, hgs, hstop_od ⟨A_D.K - 1, by omega⟩ (by omega) (by simp; omega), hfp]
          have hhi := hseg.hlag_hi A.K le_rfl; have := A.stop_le ⟨A.K - 1, by omega⟩
          have hgsA : A.gapStart A.K = A.stop ⟨A.K - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hKpos] using A.gapStart_succ (k := A.K - 1) (by omega)
          rw [A.gapStop_K, hgsA] at hhi; dsimp only [M_len] at *; omega
  have hpow : 3 * 4 ^ (d_diff + 1) ≤ 3 * 4 ^ (d_full + 1) :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 1 ≤ 4) (by omega))
  have hsup_k : A.stop k - A.start k ≤ M_len :=
    Finset.le_sup (f := fun i : Fin A.K ↦ A.stop i - A.start i) (Finset.mem_univ k)
  have hbase : 3 * 4 ^ (d_diff + 1) ≤ A.stop k - A.start k := hpow.trans (hmin k)
  exact ⟨by rw [hlen_eq]; exact hbase,
    hbase.trans (hsup_k.trans (hgap_ge_M j.1 (by omega))),
    hbase.trans (hsup_k.trans (hgap_ge_M (j.1 + 1) (by omega)))⟩

private lemma two_mul_totalLength_le_of_gridBandQ_aux {m rQ : ℕ} (A : AnomalyPartition m)
    {B_grid Q_grid : Finset ℕ} {γ : ℝ} (hm : 0 < m) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hgrid : GridBandQAssump A rQ B_grid Q_grid γ) :
    2 * A.totalLength ≤ m := by
  obtain ⟨_, _, _, hpos, _⟩ := hgrid.hB_exists
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hγm : 0 < γ * (m : ℝ) := mul_pos hγ₀ hm_pos
  have hden : (2 : ℝ) ≤ ((2 * (rQ + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ 2 * (rQ + 1))
  have hinv : (1 : ℝ) / ((2 * (rQ + 1) : ℕ) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hlt : (A.totalLength : ℝ) / (γ * (m : ℝ)) < 1 / 2 := by linarith only [hpos, hinv]
  have hmul : (A.totalLength : ℝ) < (1 / 2) * (γ * (m : ℝ)) := (div_lt_iff₀ hγm).mp hlt
  have hle : (2 * A.totalLength : ℝ) ≤ (m : ℝ) := by nlinarith
  exact_mod_cast hle

private lemma eventually_mul_log_le (c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, c * Real.log n ≤ (n : ℝ) := by
  let M : ℝ := max c 0
  have hM : 0 ≤ M := le_max_right c 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4 * M + 1) ^ 2)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq_lt := Real.log_le_rpow_div (Nat.cast_nonneg n) (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hsq_lt
  have hsqrt_le : 4 * M + 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 4 * M + 1)]
    exact Real.sqrt_le_sqrt hn
  have hlog_le : Real.log n ≤ 2 * Real.sqrt n := by linarith
  have hM_le : M * Real.log n ≤ 2 * M * Real.sqrt n :=
    (mul_le_mul_of_nonneg_left hlog_le hM).trans_eq (by ring)
  have hrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hcmp : 2 * M * Real.sqrt n ≤ (n : ℝ) := by nlinarith [Real.sqrt_nonneg n]
  exact (mul_le_mul_of_nonneg_right (le_max_left c 0) hlog_nn).trans (hM_le.trans hcmp)

private lemma poly_eval_zero_sum_fin {N : ℕ} (c : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), Polynomial.C (c j) * Polynomial.X ^ j.1).eval 0 = c 0 := by
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma poly_natDegree_sum_fin_le {d_max N : ℕ} (hd : N ≤ d_max) (c : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), Polynomial.C (c j) * Polynomial.X ^ j.1).natDegree ≤ d_max := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine Polynomial.natDegree_C_mul_X_pow_le (c j) j.1 |>.trans ?_
  omega

end Helpers

/-! ### Theorem 1 Error Constants, Finite-Sample Event, and Asymptotic Consistency -/

section MainTheorem

/-- Step 1(a) trend-error constant on `Fin (n - D)`. -/
noncomputable def stadTrend1Const (K_bound Q : ℕ) (B_grid : Finset ℕ) (hB : B_grid.Nonempty)
    (Q_grid : Finset ℕ) (C₂ σ_min : ℝ) : ℝ :=
  let D_grid := Q_grid.image (fun q : ℕ ↦ q - 1)
  let d_max_D := D_grid.sup id
  let C₁₃_D : ℝ := 72 * ((d_max_D : ℝ) + 2)
  let C₁₄_B_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingB 0 B (Q - 1) else 0
  finalTrendConst (2 * K_bound) (Q - 1) d_max_D C₁₃_D C₁₄_B_sup (varianceUpperConst C₂) 0 σ_min

/-- Step 1(b) initial-seasonality error constant. -/
noncomputable def stadSeason1Const (K_bound P_per Q : ℕ) (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min c_D : ℝ) : ℝ :=
  let d_init := max 1 (Q_grid.sup id)
  let C_trend1 := stadTrend1Const K_bound Q B_grid hB Q_grid C₂ σ_min
  let C₁₉_init := diffPolySupConst d_init c_D * Real.sqrt C_trend1
  (40 * Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P_per : ℝ)) + C₁₉_init) ^ 2

/-- Step 2 final-trend error constant on `Fin n`. -/
noncomputable def stadTrend2Const (K_bound P_per Q : ℕ) (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min c_D : ℝ) : ℝ :=
  let d_max := Q_grid.sup id
  let C_s1 := stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₃_A : ℝ := 18 * ((d_max : ℝ) + 2)
  let C₁₄_A_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingA C_s1 B Q else 0
  finalTrendConst K_bound Q d_max C₁₃_A C₁₄_A_sup (varianceUpperConst C₂) C_s1 σ_min

/-- Step 3 final-seasonality error constant on `Fin n`. -/
noncomputable def stadSeason3Const (K_bound P_per Q : ℕ) (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min c_D : ℝ) : ℝ :=
  let d_max := Q_grid.sup id
  let C_trend2 := stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₉_fin := polySupOfL2Const d_max 1 * Real.sqrt C_trend2
  (40 * Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P_per : ℝ)) + C₁₉_fin) ^ 2

/-- Explicit positive error constant `C₃ > 0` for `theorem_main` across Steps 0–4. -/
noncomputable def stadFinalErrorConst (K_bound P_per Q : ℕ) (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min c_D : ℝ) : ℝ :=
  let C_trend2 := stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C_s3 := stadSeason3Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₃_A : ℝ := 18 * (((Q_grid.sup id : ℕ) : ℝ) + 2)
  let C_anom : ℝ := 48 * (K_bound : ℝ) * C₁₃_A + 12 * C_trend2 + 12 * C_s3 + 1
  max C_trend2 (max C_s3 C_anom)

private lemma stadSeason1Const_pos (K_bound P_per Q : ℕ) [NeZero P_per] (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min : ℝ) {c_D : ℝ} (hcD : 0 < c_D) :
    0 < stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D := by
  dsimp only [stadSeason1Const]
  have hP_pos : (0 : ℝ) < (P_per : ℝ) := Nat.cast_pos.mpr (NeZero.pos P_per)
  have hK1_pos : (0 : ℝ) < ((K_bound + 1 : ℕ) : ℝ) := by positivity
  have hrt : 0 < Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P_per : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hK1_pos hP_pos)
  have hd_nn : 0 ≤ diffPolySupConst (max 1 (Q_grid.sup id)) c_D :=
    diffPolySupConst_nonneg _ hcD
  have hc19_nn : 0 ≤ diffPolySupConst (max 1 (Q_grid.sup id)) c_D *
      Real.sqrt (stadTrend1Const K_bound Q B_grid hB Q_grid C₂ σ_min) :=
    mul_nonneg hd_nn (Real.sqrt_nonneg _)
  exact sq_pos_of_pos (by linarith)

private lemma stadTrend2Const_pos (K_bound P_per Q : ℕ) [NeZero P_per] (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) {C₂ σ_min c_D : ℝ}
    (hσ_min : 0 < σ_min) (hcD : 0 < c_D) :
    0 < stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D := by
  dsimp only [stadTrend2Const]
  let C_s1 := stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₄_A_sup := B_grid.sup' hB fun B ↦
    if 0 < B then trendErrorConstSettingA C_s1 B Q else 0
  have hCs1 : 0 < C_s1 := stadSeason1Const_pos K_bound P_per Q B_grid hB Q_grid C₂ σ_min hcD
  have hC₅_pos := varianceUpperConst_pos C₂
  have hC14_nn : 0 ≤ C₁₄_A_sup := by
    obtain ⟨b, hb⟩ := hB
    refine le_trans ?_ (Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingA C_s1 B Q else 0) hb)
    split_ifs with hbp
    · exact (trendErrorConstSettingA_pos hCs1 hbp Q).le
    · exact le_rfl
  change 0 < finalTrendConst K_bound Q (Q_grid.sup id) (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))
    C₁₄_A_sup (varianceUpperConst C₂) C_s1 σ_min
  rw [finalTrendConst_def]
  dsimp only
  have hc_lin_pos :
      0 < Real.sqrt ((4 * (K_bound : ℝ) + 1) * (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))) +
        Real.sqrt C_s1 :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have hsq_pos :
      0 < 4 * (Real.sqrt ((4 * (K_bound : ℝ) + 1) * (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))) +
        Real.sqrt C_s1) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hc_lin_pos)
  have hrem_nn : 0 ≤ 2 * ((2 * Real.sqrt ((18 * (((Q_grid.sup id : ℕ) : ℝ) + 2)) * C₁₄_A_sup) +
      2 * Real.sqrt (C_s1 * C₁₄_A_sup) + C₁₄_A_sup) +
      (Q : ℝ) * varianceUpperConst C₂ / σ_min) := by
    have hdiv_nn : 0 ≤ (Q : ℝ) * varianceUpperConst C₂ / σ_min := by positivity
    positivity
  have htot_pos : 0 < 4 * (Real.sqrt ((4 * (K_bound : ℝ) + 1) *
        (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))) + Real.sqrt C_s1) ^ 2 +
      2 * ((2 * Real.sqrt ((18 * (((Q_grid.sup id : ℕ) : ℝ) + 2)) * C₁₄_A_sup) +
        2 * Real.sqrt (C_s1 * C₁₄_A_sup) + C₁₄_A_sup) +
        (Q : ℝ) * varianceUpperConst C₂ / σ_min) :=
    add_pos_of_pos_of_nonneg hsq_pos hrem_nn
  exact mul_pos (by positivity) htot_pos

private lemma stadSeason3Const_pos (K_bound P_per Q : ℕ) [NeZero P_per] (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) (C₂ σ_min c_D : ℝ) :
    0 < stadSeason3Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D := by
  dsimp only [stadSeason3Const]
  have hP_pos : (0 : ℝ) < (P_per : ℝ) := Nat.cast_pos.mpr (NeZero.pos P_per)
  have hK1_pos : (0 : ℝ) < ((K_bound + 1 : ℕ) : ℝ) := by positivity
  have hrt : 0 < Real.sqrt (((K_bound + 1 : ℕ) : ℝ) * (P_per : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hK1_pos hP_pos)
  have hc19_nn : 0 ≤ polySupOfL2Const (Q_grid.sup id) 1 *
      Real.sqrt (stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D) :=
    mul_nonneg (polySupOfL2Const_pos _ zero_lt_one).le (Real.sqrt_nonneg _)
  exact sq_pos_of_pos (by linarith)

lemma stadFinalErrorConst_pos (K_bound P_per Q : ℕ) [NeZero P_per] (B_grid : Finset ℕ)
    (hB : B_grid.Nonempty) (Q_grid : Finset ℕ) {C₂ σ_min c_D : ℝ}
    (hσ_min : 0 < σ_min) (hcD : 0 < c_D) :
    0 < stadFinalErrorConst K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D :=
  lt_of_lt_of_le
    (stadTrend2Const_pos K_bound P_per Q B_grid hB Q_grid (C₂ := C₂) hσ_min hcD)
    (le_max_left _ _)

/-- Finite-sample high-probability event underlying **Theorem 1**:
on a single null-measurable noise-and-sampling event `E_ok` whose complement probability is bounded
by the explicit union-bound tail over Steps 0–4, `stadTheoreticalEstimate` simultaneously recovers
`goodAnomalySet` and satisfies the `O(σ₀² log n)` error bound for all three components `(Â, T̂, Ŝ)`
with constant `stadFinalErrorConst`. -/
theorem theorem_main_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n J : ℕ} [NeZero J] (model : STADNoiseModel P n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (l_rng_diff : Ω → (B : ℕ) → (d : ℕ) → Fin J → Bool)
    (mk_rng_diff : Ω → (B : ℕ) → 0 < B → (d : ℕ) → Fin J → (Fin (d + 1) → Fin B))
    (l_rng_full : Ω → (B : ℕ) → (d : ℕ) → Fin J → Bool)
    (mk_rng_full : Ω → (B : ℕ) → 0 < B → (d : ℕ) → Fin J → (Fin (d + 1) → Fin B))
    (K_bound P_per Q D : ℕ) [NeZero P_per]
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (θ : Fin P_per → ℝ) (β : Fin (Q + 1) → ℝ)
    (y : Ω → Fin n → ℝ)
    (hy : ∀ ω, y ω = A.signal μ + trendDesignMatrix n Q *ᵥ β + seasonVector n P_per θ + model.ε ω)
    {C₁ C₂ lamColl δ deltaTilde γ σ_min c_D : ℝ}
    (hlam : 0 < lamColl) (hσ_min : 0 < σ_min) (hσ_lo : σ_min ≤ model.σ₀)
    (hcD : 0 < c_D) (hcD_n : c_D * (n : ℝ) ≤ (D : ℝ))
    (hC₁ : (lamColl * varianceUpperConst C₂ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hl_diff : ∀ B ∈ B_grid, ∀ j : Fin J, HasLaw (fun ω ↦ l_rng_diff ω B (Q - 1) j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) P)
    (hmk_diff : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J, ∀ k : Fin (Q - 1 + 1),
      HasLaw (fun ω ↦ mk_rng_diff ω B hBp (Q - 1) j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) P)
    (hl_indep_diff : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J,
      (fun ω ↦ l_rng_diff ω B (Q - 1) j) ⟂ᵢ[P] (fun ω ↦ mk_rng_diff ω B hBp (Q - 1) j))
    (hmk_indep_diff : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J,
      iIndepFun (fun k ω ↦ mk_rng_diff ω B hBp (Q - 1) j k) P)
    (hj_indep_diff : ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng_diff ω B (Q - 1) j, mk_rng_diff ω B hBp (Q - 1) j)) P)
    (hl_full : ∀ B ∈ B_grid, ∀ j : Fin J, HasLaw (fun ω ↦ l_rng_full ω B Q j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) P)
    (hmk_full : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J, ∀ k : Fin (Q + 1),
      HasLaw (fun ω ↦ mk_rng_full ω B hBp Q j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) P)
    (hl_indep_full : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J,
      (fun ω ↦ l_rng_full ω B Q j) ⟂ᵢ[P] (fun ω ↦ mk_rng_full ω B hBp Q j))
    (hmk_indep_full : ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin J,
      iIndepFun (fun k ω ↦ mk_rng_full ω B hBp Q j k) P)
    (hj_indep_full : ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng_full ω B Q j, mk_rng_full ω B hBp Q j)) P)
    (hK : A.K ≤ K_bound)
    (hS_zero : IsZeroMeanSeason (seasonVector n P_per θ))
    (hseg : SegmentLengthAssump A μ model.σ₀ δ deltaTilde P_per D)
    (hcomb : AnomalyLengthCombinedAssump A Q γ)
    (hgrid : GridBandQAssump A Q B_grid Q_grid γ)
    (hGridDiff : GridBandQAssump
      (diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap) (Q - 1) B_grid
      (Q_grid.image (fun q : ℕ ↦ q - 1)) γ)
    (hTS : TrendSeasonalBoundAssump (trendDesignMatrix n Q *ᵥ β) (seasonVector n P_per θ)
      model.σ₀ C₂)
    (hDn : (max 2 (Q + 1)) * D ≤ n)
    (hmin_len : ∀ j : Fin A.K, 3 * 4 ^ (Q_grid.sup id + 1) ≤ A.stop j - A.start j)
    (hn_var : max 3 (40 * K_bound + 41) ≤ n)
    (hn_init : 24 * (max 1 (Q_grid.sup id) + 1) ≤ n)
    (hn_B : 2 * (Nat.ceil (((B_grid.sup id * 2 * (max (Q - 1 + 1) (Q + 1)) : ℕ) : ℝ) /
      (1 - γ)) + 4 * B_grid.sup id * (max (Q - 1 + 1) (Q + 1))) + 6 ≤ n)
    (hlog_tilde : 48 * max C₁ 0 ≤ (Real.log n) ^ deltaTilde)
    (hn_kappa : 55 * (K_bound : ℝ) * (1 + ((4 ^ (Q_grid.sup id + 1) : ℕ) : ℝ)) ≤ (n : ℝ))
    (hnP : 48 * (2 * (K_bound : ℝ) + 2) ≤ (n : ℝ) / (P_per : ℝ))
    (hlog_lo : (6 * (K_bound : ℝ) + 3) ^ 2 ≤ ((n : ℝ) / (P_per : ℝ)) * Real.log n)
    (hlog_hi : 40000 * ((K_bound + 1 : ℕ) : ℝ) * (P_per : ℝ) * Real.log n ≤ (n : ℝ))
    (hlog_d1 : diffCostsLogDeltaThresh (2 * K_bound) (Q - 1)
      (72 * ((((Q_grid.image (fun q : ℕ ↦ q - 1)).sup id : ℕ) : ℝ) + 2))
      (B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingB 0 B (Q - 1) else 0)
      varianceLowerConst (varianceUpperConst C₂) 0 lamColl σ_min ≤ (Real.log n) ^ δ)
    (hlog_d2 : diffCostsLogDeltaThresh K_bound Q (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))
      (B_grid.sup' hB fun B ↦ if 0 < B then
        trendErrorConstSettingA (stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D)
          B Q
        else 0)
      varianceLowerConst (varianceUpperConst C₂)
      (stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D) lamColl σ_min ≤
      (Real.log n) ^ δ)
    (hlog_d3 : diffCostsLogDeltaThresh K_bound 0 (18 * (((Q_grid.sup id : ℕ) : ℝ) + 2))
      (stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D)
      varianceLowerConst (varianceUpperConst C₂)
      (stadSeason3Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D) lamColl σ_min ≤
      (Real.log n) ^ δ) :
    let d_max := Q_grid.sup id
    let d₀ := Q - 1
    let C_tr_B : ℝ := B_grid.sup' hB fun B ↦
      if 0 < B then 2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0
    let C_tr_A : ℝ := B_grid.sup' hB fun B ↦
      if 0 < B then 2 * (B : ℝ) ^ (Q + 1) * traceConstSettingA B Q else 0
    let C₃ := stadFinalErrorConst K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
    0 < C₃ ∧ ∃ E_ok : Set Ω, NullMeasurableSet E_ok P ∧
      1 - (varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) +
        3 * (n : ℝ)⁻¹ + (C_tr_B + C_tr_A) / Real.log n +
        2 * (1 / 2 : ℝ) ^ J + 2 * ((4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ))) ≤
        P.real E_ok ∧
      ∀ ω ∈ E_ok,
        let U_diff : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin (n - D)) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion (n - D) B d (l_rng_diff ω B d j) (mk_rng_diff ω B hBp d j)
          else ∅
        let U_full : (B : ℕ) → (d : ℕ) → Fin J → Finset (Fin n) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion n B d (l_rng_full ω B d j) (mk_rng_full ω B hBp d j)
          else ∅
        let est := stadTheoreticalEstimate P_per D B_grid Q_grid hB hQ U_diff U_full
          (y ω) lamColl δ
        est.2.2.1.1 ∈ goodAnomalySet A
          (fun j ↦ kappaBound C₁ model.σ₀ (μ j) δ n d_max) ∧
        max (∑ i : Fin n, (est.2.2.2 i - A.signal μ i) ^ 2)
          (max (∑ i : Fin n, (est.1 i - (trendDesignMatrix n Q *ᵥ β) i) ^ 2)
            (∑ i : Fin n, (est.2.1 i - seasonVector n P_per θ i) ^ 2)) ≤
          C₃ * model.σ₀ ^ 2 * Real.log n := by
  intro d_max d₀ C_tr_B C_tr_A C₃
  have hC₃_pos : 0 < C₃ := stadFinalErrorConst_pos K_bound P_per Q B_grid hB Q_grid hσ_min hcD
  refine ⟨hC₃_pos, ?_⟩
  let D_grid := Q_grid.image (fun q : ℕ ↦ q - 1)
  have hDg : D_grid.Nonempty := hQ.image _
  let d_max_D := D_grid.sup id
  let d_init := max 1 d_max
  let C₄ := varianceLowerConst
  let C₅ := varianceUpperConst C₂
  have hC₄_pos : 0 < C₄ := varianceLowerConst_pos
  have hC₅_ge : C₄ ≤ C₅ := varianceLowerConst_le_one.trans (one_le_varianceUpperConst C₂)
  have hC₅_pos : 0 < C₅ := hC₄_pos.trans_le hC₅_ge
  let C₁₃_D : ℝ := 72 * ((d_max_D : ℝ) + 2)
  let C₁₄_B_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingB 0 B d₀ else 0
  let C_trend1 := stadTrend1Const K_bound Q B_grid hB Q_grid C₂ σ_min
  let C₁₉_init : ℝ := diffPolySupConst d_init c_D * Real.sqrt C_trend1
  let C_s1 := stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₃_A : ℝ := 18 * ((d_max : ℝ) + 2)
  let C₁₄_A_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingA C_s1 B Q else 0
  let C_trend2 := stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₉_fin : ℝ := polySupOfL2Const d_max 1 * Real.sqrt C_trend2
  let C_s3 := stadSeason3Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C_anom : ℝ := 48 * (K_bound : ℝ) * C₁₃_A + 12 * C_trend2 + 12 * C_s3 + 1
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_var
  have hn_varA : 40 * A.K + 41 ≤ n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 40 hK) 41).trans (le_trans (le_max_right _ _) hn_var)
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hδ : 0 < δ := hseg.hδ
  have hdeltaTilde : 0 < deltaTilde := hseg.hdeltaTilde
  have hγ₀ : 0 < γ := hcomb.hγ₀
  have hγ₁ : γ < 1 := hcomb.hγ₁
  have hD_pos : 0 < D := hseg.hD_pos
  have h2D : 2 * D ≤ n := le_trans (Nat.mul_le_mul_right D (le_max_left 2 (Q + 1))) hDn
  have hσ₀ : 0 < model.σ₀ := model.hσ₀
  have hd_max_D_le : d_max_D ≤ d_max := by
    refine Finset.sup_le fun d hd ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    exact le_trans (Nat.sub_le q 1) (Finset.le_sup (f := id) hq)
  have hC₁_D : (lamColl * C₅ ^ 2 + 2) / missCpConst d_max_D ≤ C₁ := by
    have hmc : 0 < missCpConst d_max := missCpConst_pos d_max
    exact (div_le_div_of_nonneg_left (by positivity) hmc
      (missCpConst_antitone hd_max_D_le)).trans hC₁
  have hC₁_pos : 0 < C₁ := by
    have hmc := missCpConst_pos d_max
    exact lt_of_lt_of_le (by positivity) hC₁
  have hlog_tilde4 : 4 * C₁ ≤ (Real.log n) ^ deltaTilde := by
    have : 4 * C₁ ≤ 48 * max C₁ 0 := by linarith [le_max_left C₁ 0]
    exact this.trans hlog_tilde
  have hseg_trend := segmentLengthTrendAssump_of_segmentLengthAssump hseg
  have hlen_seas := anomalyLengthSeasonAssump_of_combined hcomb
  have hκ_sum : ∑ k : Fin A.K, 2 * kappaBound C₁ model.σ₀ (μ k) δ n d_max ≤ (n : ℝ) / 24 :=
    sum_two_mul_kappaBound_le hseg_trend hlen_seas hK (by omega) hlog_tilde hn_kappa
  have hnP_A : 48 * (2 * (A.K : ℝ) + 2) ≤ (n : ℝ) / (P_per : ℝ) := by
    have hKr : (A.K : ℝ) ≤ (K_bound : ℝ) := Nat.cast_le.mpr hK
    linarith [hnP]
  have hlog_lo_A : (6 * (A.K : ℝ) + 3) ^ 2 ≤ ((n : ℝ) / (P_per : ℝ)) * Real.log n := by
    have hKr : (A.K : ℝ) ≤ (K_bound : ℝ) := Nat.cast_le.mpr hK
    have hsq : (6 * (A.K : ℝ) + 3) ^ 2 ≤ (6 * (K_bound : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact hsq.trans hlog_lo
  have h24_K_d : 24 * (2 * K_bound + 1) * (d_max + 1) ≤ n := by
    rcases Nat.eq_zero_or_pos K_bound with rfl | hKp
    · have : d_max + 1 ≤ max 1 d_max + 1 := by omega
      omega
    · have h4pow_ge : ∀ m : ℕ, 4 * (m + 1) ≤ 1 + 4 ^ (m + 1) := fun m ↦ by
        induction m with
        | zero => decide
        | succ m ih =>
          rw [pow_succ']
          have : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
          omega
      have hnat_kap : 55 * K_bound * (1 + 4 ^ (d_max + 1)) ≤ n := by
        exact_mod_cast hn_kappa
      have hK1 : 24 * (2 * K_bound + 1) ≤ 55 * K_bound * 4 := by omega
      have hmul1 : 24 * (2 * K_bound + 1) * (d_max + 1) ≤
          55 * K_bound * (4 * (d_max + 1)) := by
        rw [← Nat.mul_assoc (55 * K_bound) 4 (d_max + 1)]
        exact Nat.mul_le_mul_right (d_max + 1) hK1
      exact (hmul1.trans (Nat.mul_le_mul_left (55 * K_bound) (h4pow_ge d_max))).trans hnat_kap
  have hm_big_A : 12 * (A.K + 1) * (d_max + 1) ≤ n :=
    (Nat.mul_le_mul_right (d_max + 1) (by omega : 12 * (A.K + 1) ≤ 24 * (2 * K_bound + 1))).trans
      h24_K_d
  have hA_half_A : 2 * A.totalLength ≤ n :=
    two_mul_totalLength_le_of_gridBandQ_aux A (by omega : 0 < n) hγ₀ hγ₁ hgrid
  have hmin_len_gaps := min_len_with_gaps_of_segmentLengthAssump hseg hmin_len
  let T := trendDesignMatrix n Q *ᵥ β
  let S := seasonVector n P_per θ
  -- Step 0 event (`E₀`)
  let E₀ : Set Ω := {ω | C₄ * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
    iqrScaleEstimate (y ω) ≤ C₅ * model.σ₀}
  have hy_coord : ∀ ω i, y ω i = A.signal μ i + T i + S i + model.ε ω i := fun ω i ↦ by
    rw [hy ω]; rfl
  have hy_meas : ∀ i : Fin n, Measurable (fun ω ↦ y ω i) := fun i ↦ by
    simp_rw [hy_coord _ i]
    exact measurable_const.add (model.hmeas i)
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_Ici.preimage (measurable_iqrScaleEstimate hy_meas)).inter
      (measurableSet_Iic.preimage (measurable_iqrScaleEstimate hy_meas))
  have hE₀_prob : 1 - varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) ≤ P.real E₀ :=
    proposition_varianceEstimate_bound model A μ T S y hy_coord hTS hn_varA
  have hE₀_compl : P.real E₀ᶜ ≤ varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) := by
    rw [probReal_compl_eq_one_sub hE₀_meas]; linarith only [hE₀_prob]
  -- Step 1(a) event (`E₁`)
  let B_sup := B_grid.sup id
  let M_Q := max (Q - 1 + 1) (Q + 1)
  let N_ceil := Nat.ceil (((B_sup * 2 * M_Q : ℕ) : ℝ) / (1 - γ))
  have hB_pos : ∀ B ∈ B_grid, B ≤ B_sup := fun _ h ↦ Finset.le_sup (f := id) h
  have hN_ceil_2 : 2 * N_ceil ≤ n :=
    (Nat.mul_le_mul_left 2 (Nat.le_add_right N_ceil (4 * B_sup * M_Q))).trans
      (le_trans (Nat.le_add_right _ 6) hn_B)
  have h4B_sup_2 : 2 * (4 * B_sup * M_Q) ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ N_ceil))
      (le_trans (Nat.le_add_right _ 6) hn_B)
  have hn_half : (n : ℝ) / 2 ≤ ((n - D : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n - D) := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n - D : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  let A_D := diffAnomalyPartition D A hseg.stop_sub_start_le_lag hseg.lag_le_gap
  let μ_D : Fin A_D.K → ℝ := fun k' ↦
    diffAnomalyMu A μ
      (k'.cast (diffAnomalyPartition_K D A hseg.stop_sub_start_le_lag hseg.lag_le_gap))
  obtain ⟨B₀_D, hB₀_D_mem, hB₀_D_pos, hB₀_D_anom⟩ := lemma_intersectionAnomaly_of_gridBandQ A_D
    hγ₀ hγ₁ hGridDiff fun B hBm ↦ by
      have h1 : B ≤ B_sup := hB_pos B hBm
      have h2 : ((B * 2 * (d₀ + 1) : ℕ) : ℝ) / (1 - γ) ≤ ((B_sup * 2 * M_Q : ℕ) : ℝ) / (1 - γ) := by
        have hmul : B * 2 * (d₀ + 1) ≤ B_sup * 2 * M_Q :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 2 h1) (le_max_left _ _)
        gcongr
      have hceil_le : (N_ceil : ℝ) ≤ (n : ℝ) / 2 := by
        have hNR : 2 * (N_ceil : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN_ceil_2
        linarith
      exact h2.trans ((Nat.le_ceil _).trans (hceil_le.trans hn_half))
  have h4B_D : 4 * B₀_D * (d₀ + 1) ≤ n - D := by
    have hmul : 4 * B₀_D * (d₀ + 1) ≤ 4 * B_sup * M_Q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hB_pos B₀_D hB₀_D_mem)) (le_max_left _ _)
    have h2x : 2 * (4 * B₀_D * (d₀ + 1)) ≤ n :=
      (Nat.mul_le_mul_left 2 hmul).trans h4B_sup_2
    omega
  have hC₁₃_D_pos : 0 < C₁₃_D := by dsimp [C₁₃_D]; positivity
  have hC₁₄_B_nn : 0 ≤ trendErrorConstSettingB 0 B₀_D d₀ := by
    rw [trendErrorConstSettingB_def]
    have := traceConstSettingB_pos hB₀_D_pos d₀
    positivity
  have hC₁₄_B_le : trendErrorConstSettingB 0 B₀_D d₀ ≤ C₁₄_B_sup := by
    simpa [hB₀_D_pos] using Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingB 0 B d₀ else 0) hB₀_D_mem
  have hAK_D : A_D.K ≤ 2 * K_bound := by
    rw [diffAnomalyPartition_K]; exact Nat.mul_le_mul_left 2 hK
  have hmin_len_D := diffAnomalyPartition_min_len_le hseg hd_max_D_le hmin_len
  have hA_half_D : 2 * A_D.totalLength ≤ n - D :=
    two_mul_totalLength_le_of_gridBandQ_aux A_D (by omega : 0 < n - D) hγ₀ hγ₁ hGridDiff
  have hm_big_D : 12 * (A_D.K + 1) * (d_max_D + 1) ≤ n - D := by
    have h1 : 12 * (A_D.K + 1) * (d_max_D + 1) ≤ 12 * (2 * K_bound + 1) * (d_max + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.add_le_add_right hAK_D 1))
        (Nat.add_le_add_right hd_max_D_le 1)
    have h2 : 2 * (12 * (2 * K_bound + 1) * (d_max + 1)) ≤ n := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 * 12 = 24 by decide]
      exact h24_K_d
    omega
  have hlogδ_D : diffCostsLogDeltaThresh A_D.K d₀ C₁₃_D (trendErrorConstSettingB 0 B₀_D d₀)
      C₄ C₅ 0 lamColl model.σ₀ ≤ (Real.log n) ^ δ := by
    have h1 := diffCostsLogDeltaThresh_mono_K hAK_D d₀ (C₁₃ := C₁₃_D)
      (C₁₄ := trendErrorConstSettingB 0 B₀_D d₀) (C₅ := C₅) (C₆ := 0) (σ₀ := model.σ₀) hlam hC₄_pos
    have h2 := diffCostsLogDeltaThresh_mono_C14 (2 * K_bound) d₀ (C₅ := C₅) (σ₀ := model.σ₀)
      hC₁₃_D_pos.le hC₁₄_B_nn hC₁₄_B_le le_rfl hlam hC₄_pos
    have h3 := diffCostsLogDeltaThresh_antitone_sigma0 (2 * K_bound) d₀ (C₁₃ := C₁₃_D)
      (C₁₄ := C₁₄_B_sup) (C₆ := 0) hC₅_pos.le hlam hC₄_pos hσ_min hσ_lo
    exact h1.trans (h2.trans (h3.trans hlog_d1))
  have hd₀_mem : d₀ ∈ D_grid := Finset.mem_image_of_mem _ hgrid.hrQ_mem
  have hseg_D := segmentLengthTrendAssump_diffAnomalyPartition hseg
  obtain ⟨E₁, hE₁_null, hE₁_prob, hE₁_body⟩ := proposition_trendAndSetB_uniform_settingB hn3 hD_pos
    h2D model B_grid D_grid hB hDg l_rng_diff mk_rng_diff A_D μ_D hB₀_D_mem hd₀_mem hB₀_D_pos
    h4B_D hB₀_D_anom hC₄_pos hC₅_ge le_rfl hlam hδ hdeltaTilde (hl_diff B₀_D hB₀_D_mem)
    (hmk_diff B₀_D hB₀_D_mem hB₀_D_pos) (hl_indep_diff B₀_D hB₀_D_mem hB₀_D_pos)
    (hmk_indep_diff B₀_D hB₀_D_mem hB₀_D_pos) (hj_indep_diff B₀_D hB₀_D_mem hB₀_D_pos)
    hseg_D hC₁_D hlog_tilde4 hmin_len_D hA_half_D hm_big_D hlogδ_D
  have hE₁_compl : P.real E₁ᶜ ≤ (n : ℝ)⁻¹ + C_tr_B / Real.log n + (1 / 2 : ℝ) ^ J := by
    have htr_le : 2 * (B₀_D : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀_D d₀) ≤ C_tr_B := by
      simpa [hB₀_D_pos] using Finset.le_sup' (fun B : ℕ ↦ if 0 < B then
        2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0) hB₀_D_mem
    have hdiv_le : (2 * (B₀_D : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B₀_D d₀)) / Real.log n ≤
        C_tr_B / Real.log n := div_le_div_of_nonneg_right htr_le hlog_pos.le
    rw [measureReal_compl₀ hE₁_null, probReal_univ]; linarith only [hE₁_prob, hdiv_le]
  have hC_trend1_nn : 0 ≤ C_trend1 := by
    have h1 : 0 ≤ finalTrendConst A_D.K d₀ d_max_D C₁₃_D (trendErrorConstSettingB 0 B₀_D d₀) C₅ 0
        model.σ₀ := by
      rw [finalTrendConst_def]; have := missCpConst_pos d_max_D; positivity
    have hK_m := finalTrendConst_mono_K hAK_D d₀ d_max_D hC₁₃_D_pos.le hC₁₄_B_nn hC₅_pos.le le_rfl
      hσ₀
    have hC14_m := finalTrendConst_mono_C14 (2 * K_bound) d₀ d_max_D (C₅ := C₅) (σ₀ := model.σ₀)
      hC₁₃_D_pos.le hC₁₄_B_nn hC₁₄_B_le le_rfl
    have hσ_m := finalTrendConst_antitone_sigma0 (2 * K_bound) d₀ d_max_D (C₁₃ := C₁₃_D)
      (C₁₄ := C₁₄_B_sup) (C₆ := 0) hC₅_pos.le hσ_min hσ_lo
    exact h1.trans (hK_m.trans (hC14_m.trans hσ_m))
  -- Step 1(b) event (`E₂`)
  have hC₁₉_init_nn : 0 ≤ C₁₉_init :=
    mul_nonneg (diffPolySupConst_nonneg d_init hcD) (Real.sqrt_nonneg _)
  have hC_s1_pos : 0 < C_s1 :=
    stadSeason1Const_pos K_bound P_per Q B_grid hB Q_grid C₂ σ_min hcD
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂_body⟩ := proposition_estSeasonality_uniform P_per K_bound
    model μ hC₁₉_init_nn hS_zero ⟨θ, rfl⟩ hlen_seas hK hκ_sum hnP_A hlog_lo_A hlog_hi
  have hE₂_compl : P.real E₂ᶜ ≤ (4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ) := by
    rw [probReal_compl_eq_one_sub hE₂_meas]; linarith only [hE₂_prob]
  -- Step 2 event (`E₃`, Setting 1(a))
  obtain ⟨B₀_A, hB₀_A_mem, hB₀_A_pos, hB₀_A_anom⟩ :=
    lemma_intersectionAnomaly_of_gridBandQ A hγ₀ hγ₁ hgrid fun B hBm ↦ by
      have h1 : B ≤ B_sup := hB_pos B hBm
      have h2 : ((B * 2 * (Q + 1) : ℕ) : ℝ) / (1 - γ) ≤ ((B_sup * 2 * M_Q : ℕ) : ℝ) / (1 - γ) := by
        have hmul : B * 2 * (Q + 1) ≤ B_sup * 2 * M_Q :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 2 h1) (le_max_right _ _)
        gcongr
      have hceil_le : (N_ceil : ℝ) ≤ (n : ℝ) := by
        have h1_le : N_ceil ≤ n := by omega
        exact_mod_cast h1_le
      exact h2.trans ((Nat.le_ceil _).trans hceil_le)
  have h4B_A : 4 * B₀_A * (Q + 1) ≤ n := by
    have hmul : 4 * B₀_A * (Q + 1) ≤ 4 * B_sup * M_Q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hB_pos B₀_A hB₀_A_mem)) (le_max_right _ _)
    omega
  have hC₁₃_A_pos : 0 < C₁₃_A := by dsimp [C₁₃_A]; positivity
  have hC₁₄_A_nn : 0 ≤ trendErrorConstSettingA C_s1 B₀_A Q :=
    (trendErrorConstSettingA_pos hC_s1_pos hB₀_A_pos Q).le
  have hC₁₄_A_le : trendErrorConstSettingA C_s1 B₀_A Q ≤ C₁₄_A_sup := by
    simpa [hB₀_A_pos] using Finset.le_sup' (fun B ↦ if 0 < B then
      trendErrorConstSettingA C_s1 B Q else 0) hB₀_A_mem
  have hlogδ_A : diffCostsLogDeltaThresh A.K Q C₁₃_A (trendErrorConstSettingA C_s1 B₀_A Q)
      C₄ C₅ C_s1 lamColl model.σ₀ ≤ (Real.log n) ^ δ := by
    have h1 := diffCostsLogDeltaThresh_mono_K hK Q (C₁₃ := C₁₃_A)
      (C₁₄ := trendErrorConstSettingA C_s1 B₀_A Q) (C₅ := C₅) (C₆ := C_s1)
      (σ₀ := model.σ₀) hlam hC₄_pos
    have h2 := diffCostsLogDeltaThresh_mono_C14 K_bound Q (C₅ := C₅) (σ₀ := model.σ₀)
      hC₁₃_A_pos.le hC₁₄_A_nn hC₁₄_A_le hC_s1_pos.le hlam hC₄_pos
    have h3 := diffCostsLogDeltaThresh_antitone_sigma0 K_bound Q (C₁₃ := C₁₃_A)
      (C₁₄ := C₁₄_A_sup) (C₆ := C_s1) hC₅_pos.le hlam hC₄_pos hσ_min hσ_lo
    exact h1.trans (h2.trans (h3.trans hlog_d2))
  obtain ⟨E₃, hE₃_null, hE₃_prob, hE₃_body⟩ := proposition_trendAndSetB_uniform_settingA hn3 model
    B_grid Q_grid hB hQ l_rng_full mk_rng_full A μ hB₀_A_mem hgrid.hrQ_mem hB₀_A_pos h4B_A
    hB₀_A_anom hC₄_pos hC₅_ge hC_s1_pos.le hlam hδ hdeltaTilde (hl_full B₀_A hB₀_A_mem)
    (hmk_full B₀_A hB₀_A_mem hB₀_A_pos) (hl_indep_full B₀_A hB₀_A_mem hB₀_A_pos)
    (hmk_indep_full B₀_A hB₀_A_mem hB₀_A_pos) (hj_indep_full B₀_A hB₀_A_mem hB₀_A_pos)
    hseg_trend hC₁ hlog_tilde4 hmin_len_gaps hA_half_A hm_big_A hlogδ_A
  have hE₃_compl : P.real E₃ᶜ ≤ (n : ℝ)⁻¹ + C_tr_A / Real.log n + (1 / 2 : ℝ) ^ J := by
    have htr_le : 2 * (B₀_A : ℝ) ^ (Q + 1) * traceConstSettingA B₀_A Q ≤ C_tr_A := by
      simpa [hB₀_A_pos] using Finset.le_sup' (fun B : ℕ ↦ if 0 < B then
        2 * (B : ℝ) ^ (Q + 1) * traceConstSettingA B Q else 0) hB₀_A_mem
    have hdiv_le : (2 * (B₀_A : ℝ) ^ (Q + 1) * traceConstSettingA B₀_A Q) / Real.log n ≤
        C_tr_A / Real.log n := div_le_div_of_nonneg_right htr_le hlog_pos.le
    rw [measureReal_compl₀ hE₃_null, probReal_univ]; linarith only [hE₃_prob, hdiv_le]
  have hC_trend2_pos : 0 < C_trend2 :=
    stadTrend2Const_pos K_bound P_per Q B_grid hB Q_grid hσ_min hcD
  -- Step 3 event (`E₄`)
  have hC₁₉_fin_nn : 0 ≤ C₁₉_fin :=
    mul_nonneg (polySupOfL2Const_pos d_max zero_lt_one).le (Real.sqrt_nonneg _)
  have hC_s3_pos : 0 < C_s3 :=
    stadSeason3Const_pos K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  obtain ⟨E₄, hE₄_meas, hE₄_prob, hE₄_body⟩ := proposition_estSeasonality_uniform P_per K_bound
    model μ hC₁₉_fin_nn hS_zero ⟨θ, rfl⟩ hlen_seas hK hκ_sum hnP_A hlog_lo_A hlog_hi
  have hE₄_compl : P.real E₄ᶜ ≤ (4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ) := by
    rw [probReal_compl_eq_one_sub hE₄_meas]; linarith only [hE₄_prob]
  -- Step 4 event (`E₅`, Setting 3)
  have hlogδ_3 : diffCostsLogDeltaThresh A.K 0 C₁₃_A C_trend2 C₄ C₅ C_s3 lamColl model.σ₀ ≤
      (Real.log n) ^ δ := by
    have h1 := diffCostsLogDeltaThresh_mono_K hK 0 (C₁₃ := C₁₃_A) (C₁₄ := C_trend2)
      (C₅ := C₅) (C₆ := C_s3) (σ₀ := model.σ₀) hlam hC₄_pos
    have h2 := diffCostsLogDeltaThresh_antitone_sigma0 K_bound 0 (C₁₃ := C₁₃_A) (C₁₄ := C_trend2)
      (C₆ := C_s3) hC₅_pos.le hlam hC₄_pos hσ_min hσ_lo
    exact h1.trans (h2.trans hlog_d3)
  obtain ⟨E₅, hE₅_meas, hE₅_prob, hE₅_body⟩ := proposition_goodFinalAnomaly_uniform hn3 model A μ
    d_max hC₄_pos hC₅_ge hC_trend2_pos.le hC_s3_pos.le hlam hδ hdeltaTilde hseg_trend hC₁
    hlog_tilde4 hmin_len_gaps hlogδ_3
  have hE₅_compl : P.real E₅ᶜ ≤ (n : ℝ)⁻¹ := by
    rw [probReal_compl_eq_one_sub hE₅_meas]; linarith only [hE₅_prob]
  -- Combine all 6 events via `probReal_iInter_fin_ge`
  let E_vec : Fin 6 → Set Ω := ![E₀, E₁, E₂, E₃, E₄, E₅]
  have hE_vec_null : ∀ k : Fin 6, NullMeasurableSet (E_vec k) P := fun k ↦ by
    fin_cases k
    · exact hE₀_meas.nullMeasurableSet
    · exact hE₁_null
    · exact hE₂_meas.nullMeasurableSet
    · exact hE₃_null
    · exact hE₄_meas.nullMeasurableSet
    · exact hE₅_meas.nullMeasurableSet
  obtain ⟨hE_all_null, hE_all_prob⟩ := probReal_iInter_fin_ge P E_vec hE_vec_null
  have hsum_compl : ∑ k : Fin 6, P.real (E_vec k)ᶜ ≤
      varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) +
        3 * (n : ℝ)⁻¹ + (C_tr_B + C_tr_A) / Real.log n +
        2 * (1 / 2 : ℝ) ^ J + 2 * ((4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ)) := by
    rw [Fin.sum_univ_six]
    dsimp only [E_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdiv_sum : C_tr_B / Real.log n + C_tr_A / Real.log n = (C_tr_B + C_tr_A) / Real.log n :=
      (add_div C_tr_B C_tr_A (Real.log n)).symm
    linarith only [hE₀_compl, hE₁_compl, hE₂_compl, hE₃_compl, hE₄_compl, hE₅_compl, hdiv_sum]
  refine ⟨⋂ k : Fin 6, E_vec k, hE_all_null, by linarith only [hE_all_prob, hsum_compl], ?_⟩
  intro ω hω U_diff U_full est
  have hω0 : ω ∈ E₀ := Set.mem_iInter.mp hω 0
  have hω1 : ω ∈ E₁ := Set.mem_iInter.mp hω 1
  have hω2 : ω ∈ E₂ := Set.mem_iInter.mp hω 2
  have hω3 : ω ∈ E₃ := Set.mem_iInter.mp hω 3
  have hω4 : ω ∈ E₄ := Set.mem_iInter.mp hω 4
  have hω5 : ω ∈ E₅ := Set.mem_iInter.mp hω 5
  obtain ⟨hσ_lo_hat, hσ_hi_hat⟩ := hω0
  let sigmaHat := iqrScaleEstimate (y ω)
  -- Step 1(a) execution
  let β_D : Fin (d₀ + 1) → ℝ :=
    if hQ0 : Q = 0 then 0 else fun q ↦ Fin.tail β (q.cast (by dsimp [d₀]; omega))
  have hβ_D_eq : diffDesignMatrix n D (d₀ + 1) *ᵥ β_D = diffDesignMatrix n D Q *ᵥ Fin.tail β := by
    by_cases hQ0 : Q = 0
    · ext i
      simp [β_D, hQ0, Matrix.mulVec, dotProduct]
    · ext i
      simp only [β_D, hQ0, ↓reduceDIte, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (finCongr (by dsimp [d₀]; omega : d₀ + 1 = Q)) _ _ fun q ↦ ?_
      simp [diffDesignMatrix_apply]
  have hdiff_y : ∀ l : Fin (n - D), diffVec n D (y ω) l =
      A_D.signal μ_D l + (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) l + (0 : Fin (n - D) → ℝ) l +
        diffVec n D (model.ε ω) l := by
    intro l
    have hlem := (lemma_differencedSequence model A μ θ β y hy hseg hcomb hDn).1 ω
    have hl := congrFun hlem l
    have hT := congrFun hβ_D_eq l
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hl ⊢
    rw [hT, hl]
  obtain ⟨_, hstep1a_err⟩ := hE₁_body ω hω1 (0 : Fin (n - D) → ℝ)
    (by simp) sigmaHat hσ_lo_hat hσ_hi_hat β_D
  let T_D := diffDesignMatrix n D (d₀ + 1) *ᵥ β_D
  let T₀ := stadInitialTrend D B_grid Q_grid hB hQ U_diff (y ω) lamColl δ
  have hdiff_T0 : diffVec n D T₀ =
      (selectTrendAndAnomalies B_grid D_grid hB hDg U_diff
        (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D (y ω)) lamColl δ sigmaHat n).1 :=
    diffVec_stadInitialTrend_eq B_grid Q_grid hB hQ U_diff (y ω) lamColl δ
  have hT₀_diff_err : ∑ i : Fin (n - D), (diffVec n D T₀ i - T_D i) ^ 2 ≤
      C_trend1 * model.σ₀ ^ 2 * Real.log n := by
    have hfun_eq : (fun l ↦ A_D.signal μ_D l + (diffDesignMatrix n D (d₀ + 1) *ᵥ β_D) l +
        (0 : Fin (n - D) → ℝ) l + diffVec n D (model.ε ω) l) = diffVec n D (y ω) :=
      funext fun l ↦ (hdiff_y l).symm
    rw [hfun_eq] at hstep1a_err
    have hstep1a_err' : ∑ i : Fin (n - D), (diffVec n D T₀ i - T_D i) ^ 2 ≤
        finalTrendConst A_D.K d₀ d_max_D C₁₃_D (trendErrorConstSettingB 0 B₀_D d₀)
          C₅ 0 model.σ₀ * model.σ₀ ^ 2 * Real.log n := by
      rw [hdiff_T0]; exact hstep1a_err
    have hC1_le : finalTrendConst A_D.K d₀ d_max_D C₁₃_D (trendErrorConstSettingB 0 B₀_D d₀)
        C₅ 0 model.σ₀ ≤ C_trend1 := by
      have h1 := finalTrendConst_mono_K hAK_D d₀ d_max_D hC₁₃_D_pos.le hC₁₄_B_nn hC₅_pos.le le_rfl
        hσ₀
      have h2 := finalTrendConst_mono_C14 (2 * K_bound) d₀ d_max_D (C₅ := C₅) (σ₀ := model.σ₀)
        hC₁₃_D_pos.le hC₁₄_B_nn hC₁₄_B_le le_rfl
      have h3 := finalTrendConst_antitone_sigma0 (2 * K_bound) d₀ d_max_D (C₁₃ := C₁₃_D)
        (C₁₄ := C₁₄_B_sup) (C₆ := 0) hC₅_pos.le hσ_min hσ_lo
      exact h1.trans (h2.trans h3)
    have hSL : 0 ≤ model.σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hlog_pos.le
    exact hstep1a_err'.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C_trend1]
      exact mul_le_mul_of_nonneg_right hC1_le hSL)
  -- Polynomial bridge for Step 1(a) -> Step 1(b)
  let k_D := stadStep1Key D B_grid Q_grid hB hQ U_diff (y ω) lamColl δ
  let βhat_D := l2TrendParam (diffDesignMatrix n D (k_D.deg + 1))
    (U_diff k_D.B k_D.deg k_D.trial) (diffVec n D (y ω))
  let βhat_ext : Fin (k_D.deg + 1 + 1) → ℝ := Fin.cons 0 βhat_D
  let T_poly : Polynomial ℝ := ∑ j : Fin (Q + 1), Polynomial.C (β j) * Polynomial.X ^ j.1
  let That0_poly : Polynomial ℝ :=
    ∑ j : Fin (k_D.deg + 1 + 1), Polynomial.C (βhat_ext j) * Polynomial.X ^ j.1
  let P_poly : Polynomial ℝ := T_poly - That0_poly
  have hk_D_deg : k_D.deg + 1 ≤ d_init := by
    have hk_mem := (selectTrendKey_mem B_grid D_grid hB hDg U_diff
      (fun d ↦ diffDesignMatrix n D (d + 1)) (diffVec n D (y ω)) lamColl δ sigmaHat n).2
    obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hk_mem
    have hq_le : q ≤ d_max := Finset.le_sup (f := id) hq
    have hk_eq : k_D.deg = q - 1 := by
      dsimp only [k_D]
      rw [stadStep1Key_def]
      exact hq_eq.symm
    omega
  have hQ_le : Q ≤ d_max := Finset.le_sup (f := id) hgrid.hrQ_mem
  have hP_deg : P_poly.natDegree ≤ d_init :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (poly_natDegree_sum_fin_le (le_trans hQ_le (le_max_right 1 d_max)) β)
      (poly_natDegree_sum_fin_le hk_D_deg βhat_ext))
  have hP_zero : P_poly.eval 0 = β 0 := by
    rw [Polynomial.eval_sub, poly_eval_zero_sum_fin, poly_eval_zero_sum_fin]
    simp [βhat_ext]
  have hP_eval : ∀ l : Fin n, P_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) = T l - T₀ l := fun l ↦ by
    have hT0_eq : T₀ l = (trendDesignMatrix n (k_D.deg + 1) *ᵥ βhat_ext) l := by
      dsimp only [T₀]
      rw [stadInitialTrend_def]
    rw [Polynomial.eval_sub]
    have h1 : T_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) = T l := by
      dsimp only [T_poly]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [T, Matrix.mulVec, dotProduct, trendDesignMatrix_apply, map_mul, map_pow,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add,
        Nat.cast_one]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have h2 : That0_poly.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) = T₀ l := by
      dsimp only [That0_poly]
      rw [hT0_eq, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Matrix.mulVec, dotProduct, trendDesignMatrix_apply, map_mul, map_pow,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add,
        Nat.cast_one]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h1, h2]
  have hP_diff_sum : ∑ i : Fin (n - D),
      (P_poly.eval (((i.1 + D + 1 : ℕ) : ℝ) / (n : ℝ)) -
        P_poly.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤
      C_trend1 * model.σ₀ ^ 2 * Real.log n := by
    have hcongr : ∑ i : Fin (n - D),
        (P_poly.eval (((i.1 + D + 1 : ℕ) : ℝ) / (n : ℝ)) -
          P_poly.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 =
        ∑ i : Fin (n - D), (diffVec n D T₀ i - T_D i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 := hP_eval ⟨i.1 + D, by omega⟩
      have hi0 := hP_eval ⟨i.1, by omega⟩
      have hTD_eq : T_D i = diffVec n D T i := by
        dsimp only [T_D, T]
        rw [hβ_D_eq, diffVec_trendDesignMatrix]
      rw [show (i.1 + D + 1 : ℕ) = (⟨i.1 + D, by omega⟩ : Fin n).1 + 1 from rfl,
        show (i.1 + 1 : ℕ) = (⟨i.1, by omega⟩ : Fin n).1 + 1 from rfl, hi1, hi0, hTD_eq]
      simp only [diffVec_apply]; ring
    rw [hcongr]
    exact hT₀_diff_err
  have hR_init_sup : ∀ l : Fin n,
      |T l - T₀ l - β 0| ≤ C₁₉_init * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ := fun l ↦ by
    have hz : (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos_r).mpr (by exact_mod_cast l.2)⟩
    have hbd := diffPoly_sup_sub_const_le hP_deg hD_pos h2D (by omega : 4 * (d_init + 1) ≤ n)
      hcD hcD_n (mul_nonneg (mul_nonneg hC_trend1_nn (sq_nonneg _)) hlog_pos.le) hP_diff_sum _ hz
    rw [hP_eval l, hP_zero] at hbd
    have hrt_eq : Real.sqrt (C_trend1 * model.σ₀ ^ 2 * Real.log n / (n : ℝ)) =
        Real.sqrt C_trend1 * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ := by
      rw [show C_trend1 * model.σ₀ ^ 2 * Real.log n / (n : ℝ) =
        C_trend1 * ((Real.log n / (n : ℝ)) * model.σ₀ ^ 2) by ring,
        Real.sqrt_mul hC_trend1_nn, Real.sqrt_mul (div_nonneg hlog_pos.le hn_pos_r.le),
        Real.sqrt_sq hσ₀.le]
      ring
    rw [hrt_eq] at hbd
    exact hbd.trans_eq (by dsimp [C₁₉_init]; ring)
  -- Step 1(b) execution
  let S₀ := stadInitialSeason P_per D B_grid Q_grid hB hQ U_diff (y ω) lamColl δ
  have hS₀_err : ∑ i : Fin n, (S₀ i - S i) ^ 2 ≤ C_s1 * model.σ₀ ^ 2 * Real.log n := by
    have h1b := hE₂_body ω hω2 (β 0) (fun l ↦ T l - T₀ l - β 0) hR_init_sup
      (AnomalyPartition.empty n) (Or.inl rfl)
    have hfun_eq : (fun j : Fin n ↦ A.signal μ j + S j + β 0 + (T j - T₀ j - β 0) +
        model.ε ω j) = y ω - T₀ := by
      ext j; simp only [Pi.sub_apply, hy_coord ω j]; ring
    rw [hfun_eq] at h1b
    dsimp only [S₀]
    rw [stadInitialSeason_def]
    exact h1b
  -- Step 2 execution
  let step2 := stadStep2 P_per D B_grid Q_grid hB hQ U_diff U_full (y ω) lamColl δ
  let T_hat := step2.1
  let A_0 := step2.2.1
  have hW₁_sum : ∑ i : Fin n, (S i - S₀ i) ^ 2 ≤ C_s1 * model.σ₀ ^ 2 * Real.log n := by
    have hcongr : ∑ i : Fin n, (S i - S₀ i) ^ 2 = ∑ i : Fin n, (S₀ i - S i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    exact hcongr.trans_le hS₀_err
  obtain ⟨hA₀_good, hstep2_err⟩ := hE₃_body ω hω3 (S - S₀) hW₁_sum sigmaHat hσ_lo_hat hσ_hi_hat β
  have hstep2_eq : step2 = selectTrendAndAnomalies B_grid Q_grid hB hQ U_full
      (fun d ↦ trendDesignMatrix n d)
      (fun l ↦ A.signal μ l + T l + (S l - S₀ l) + model.ε ω l) lamColl δ sigmaHat n := by
    have hyS : (y ω - S₀) = fun l ↦ A.signal μ l + T l + (S l - S₀ l) + model.ε ω l := by
      ext l; simp only [Pi.sub_apply, hy_coord ω l]; ring
    dsimp only [step2]
    rw [stadStep2_def, hyS]
  have hA₀_mem : A_0 ∈ goodAnomalySet A (fun j ↦ kappaBound C₁ model.σ₀ (μ j) δ n d_max) := by
    dsimp only [A_0]; rw [hstep2_eq]; exact hA₀_good
  have hThat_err : ∑ i : Fin n, (T_hat i - T i) ^ 2 ≤ C_trend2 * model.σ₀ ^ 2 * Real.log n := by
    have hbd : ∑ i : Fin n, (T_hat i - T i) ^ 2 ≤
        finalTrendConst A.K Q d_max C₁₃_A (trendErrorConstSettingA C_s1 B₀_A Q) C₅ C_s1
          model.σ₀ * model.σ₀ ^ 2 * Real.log n := by
      dsimp only [T_hat]; rw [hstep2_eq]; exact hstep2_err
    have hC2_le : finalTrendConst A.K Q d_max C₁₃_A (trendErrorConstSettingA C_s1 B₀_A Q) C₅
        C_s1 model.σ₀ ≤ C_trend2 := by
      have h1 := finalTrendConst_mono_K hK Q d_max hC₁₃_A_pos.le hC₁₄_A_nn hC₅_pos.le
        hC_s1_pos.le hσ₀
      have h2 := finalTrendConst_mono_C14 K_bound Q d_max (C₅ := C₅) (σ₀ := model.σ₀)
        hC₁₃_A_pos.le hC₁₄_A_nn hC₁₄_A_le hC_s1_pos.le
      have h3 := finalTrendConst_antitone_sigma0 K_bound Q d_max (C₁₃ := C₁₃_A) (C₁₄ := C₁₄_A_sup)
        (C₆ := C_s1) hC₅_pos.le hσ_min hσ_lo
      exact h1.trans (h2.trans h3)
    have hSL : 0 ≤ model.σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hlog_pos.le
    exact hbd.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C_trend2]
      exact mul_le_mul_of_nonneg_right hC2_le hSL)
  -- Polynomial bridge Step 2 -> Step 3 & Step 4
  obtain ⟨B_hat, _, d_hat, hd_hat, j_hat, hThat_eq⟩ := selectTrendAndAnomalies_fst_mem B_grid Q_grid
    hB hQ U_full (fun d ↦ trendDesignMatrix n d) (y ω - S₀) lamColl δ sigmaHat n
  have hd_hat_le : d_hat ≤ d_max := Finset.le_sup (f := id) hd_hat
  obtain ⟨γ_That, hγ_That⟩ := trendDesignMatrix_mulVec_exists_poly_le (n := n) hd_hat_le
    (l2TrendParam (trendDesignMatrix n d_hat) (U_full B_hat d_hat j_hat) (y ω - S₀))
  obtain ⟨γ_T, hγ_T⟩ := trendDesignMatrix_mulVec_exists_poly_le (n := n) hQ_le β
  let γ_R : Fin (d_max + 1) → ℝ := fun j ↦ γ_T j - γ_That j
  have hR_fin_poly : ∀ l : Fin n,
      T l - T_hat l = ∑ j : Fin (d_max + 1), γ_R j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
    intro l
    have h1 := hγ_T l
    have h2 : T_hat l =
        ∑ j : Fin (d_max + 1), γ_That j * ((l.1 + 1 : ℝ) / (n : ℝ)) ^ (j.1 : ℕ) := by
      dsimp only [T_hat, step2]
      rw [stadStep2_def, hThat_eq, l2TrendEstimate_def]
      exact hγ_That l
    dsimp only [T, γ_R] at h1 h2 ⊢
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let P_fin : Polynomial ℝ :=
    ∑ j : Fin (d_max + 1), Polynomial.C (γ_R j) * Polynomial.X ^ j.1
  have hP_fin_deg : P_fin.natDegree ≤ d_max := poly_natDegree_sum_fin_le le_rfl γ_R
  have hP_fin_eval : ∀ l : Fin n, P_fin.eval (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) = T l - T_hat l :=
    fun l ↦ by
      dsimp only [P_fin]
      rw [hR_fin_poly l, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
  have hR_fin_sum : ∑ l : Fin n, (T l - T_hat l) ^ 2 ≤ C_trend2 * model.σ₀ ^ 2 * Real.log n := by
    have heq : ∑ l : Fin n, (T l - T_hat l) ^ 2 = ∑ l : Fin n, (T_hat l - T l) ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    exact heq.trans_le hThat_err
  have hR_fin_sup : ∀ l : Fin n,
      |T l - T_hat l| ≤ C₁₉_fin * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ := fun l ↦ by
    have hz : (((l.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos_r).mpr (by exact_mod_cast l.2)⟩
    have hm_ge : 2 * (d_max + 1) ≤ n := by
      have : d_max ≤ d_init := le_max_right 1 d_max
      omega
    have hsum_P : ∑ i : Fin n, (P_fin.eval (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 ≤
        C_trend2 * model.σ₀ ^ 2 * Real.log n := by
      simp_rw [hP_fin_eval]; exact hR_fin_sum
    have hbd := poly_sup_Icc_le_of_sum_sq_le hP_fin_deg (ρ := 1) zero_lt_one hm_ge le_rfl
      (by linarith) (mul_nonneg (mul_nonneg hC_trend2_pos.le (sq_nonneg _)) hlog_pos.le)
      hsum_P _ hz
    rw [hP_fin_eval l] at hbd
    have hrt_eq : Real.sqrt (C_trend2 * model.σ₀ ^ 2 * Real.log n / (n : ℝ)) =
        Real.sqrt C_trend2 * Real.sqrt (Real.log n / (n : ℝ)) * model.σ₀ := by
      rw [show C_trend2 * model.σ₀ ^ 2 * Real.log n / (n : ℝ) =
        C_trend2 * ((Real.log n / (n : ℝ)) * model.σ₀ ^ 2) by ring,
        Real.sqrt_mul hC_trend2_pos.le, Real.sqrt_mul (div_nonneg hlog_pos.le hn_pos_r.le),
        Real.sqrt_sq hσ₀.le]
      ring
    rw [hrt_eq] at hbd
    exact hbd.trans_eq (by dsimp [C₁₉_fin]; ring)
  -- Step 3 execution
  let S_hat := centeredSeasonVector P_per (y ω - T_hat) A_0
  have hS_hat_err : ∑ i : Fin n, (S_hat i - S i) ^ 2 ≤ C_s3 * model.σ₀ ^ 2 * Real.log n := by
    have h3 := hE₄_body ω hω4 0 (fun l ↦ T l - T_hat l) hR_fin_sup A_0 (Or.inr hA₀_mem)
    have hfun_eq : (fun j : Fin n ↦ A.signal μ j + S j + 0 + (T j - T_hat j) + model.ε ω j) =
        y ω - T_hat := by
      ext j; simp only [Pi.sub_apply, hy_coord ω j]; ring
    rw [hfun_eq] at h3
    exact h3
  have hW_fin_sum : ∑ i : Fin n, (S i - S_hat i) ^ 2 ≤ C_s3 * model.σ₀ ^ 2 * Real.log n := by
    have heq : ∑ i : Fin n, (S i - S_hat i) ^ 2 = ∑ i : Fin n, (S_hat i - S i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    exact heq.trans_le hS_hat_err
  -- Step 4 execution
  obtain ⟨hfinal_good, hfinal_err⟩ := hE₅_body ω hω5 (fun l ↦ T l - T_hat l)
    (fun l ↦ S l - S_hat l) ⟨γ_R, hR_fin_poly⟩ hR_fin_sum hW_fin_sum sigmaHat hσ_lo_hat hσ_hi_hat
  have hY_fin_eq : (fun l ↦ A.signal μ l + (T l - T_hat l) + (S l - S_hat l) + model.ε ω l) =
      y ω - T_hat - S_hat := by
    ext l; simp only [Pi.sub_apply, hy_coord ω l]; ring
  rw [hY_fin_eq] at hfinal_good hfinal_err
  have hSL : 0 ≤ model.σ₀ ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hlog_pos.le
  have hA_bound : ∑ i : Fin n, (estimatedAnomalyVector (y ω - T_hat - S_hat)
      (capaMinimizer (y ω - T_hat - S_hat) lamColl δ sigmaHat n).1
      (capaMinimizer (y ω - T_hat - S_hat) lamColl δ sigmaHat n).2 ∅ i - A.signal μ i) ^ 2 ≤
      C_anom * model.σ₀ ^ 2 * Real.log n := by
    have hcoeff : 48 * (A.K : ℝ) * C₁₃_A + 12 * C_trend2 + 12 * C_s3 ≤ C_anom := by
      have hKr : (A.K : ℝ) ≤ (K_bound : ℝ) := Nat.cast_le.mpr hK
      have hmul : 48 * (A.K : ℝ) * C₁₃_A ≤ 48 * (K_bound : ℝ) * C₁₃_A := by
        have hC₁₃_nn : 0 ≤ C₁₃_A := hC₁₃_A_pos.le
        gcongr
      change 48 * (A.K : ℝ) * C₁₃_A + 12 * C_trend2 + 12 * C_s3 ≤
        48 * (K_bound : ℝ) * C₁₃_A + 12 * C_trend2 + 12 * C_s3 + 1
      linarith only [hmul]
    exact hfinal_err.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C_anom]
      exact mul_le_mul_of_nonneg_right hcoeff hSL)
  have hest_eq := stadTheoreticalEstimate_def P_per D B_grid Q_grid hB hQ U_diff U_full
    (y ω) lamColl δ
  have hest1 : est.1 = T_hat := by dsimp only [est]; rw [hest_eq]
  have hest21 : est.2.1 = S_hat := by dsimp only [est]; rw [hest_eq]
  have hest221 : est.2.2.1 = capaMinimizer (y ω - T_hat - S_hat) lamColl δ sigmaHat n := by
    dsimp only [est]; rw [hest_eq]
  have hest222 : est.2.2.2 = estimatedAnomalyVector (y ω - T_hat - S_hat)
      (capaMinimizer (y ω - T_hat - S_hat) lamColl δ sigmaHat n).1
      (capaMinimizer (y ω - T_hat - S_hat) lamColl δ sigmaHat n).2 ∅ := by
    dsimp only [est]; rw [hest_eq]
  rw [hest221, hest222, hest1, hest21]
  refine ⟨hfinal_good, max_le ?_ (max_le ?_ ?_)⟩
  · exact hA_bound.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C₃]
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hSL)
  · exact hThat_err.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C₃]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hSL)
  · exact hS_hat_err.trans (by
      rw [mul_assoc _ (model.σ₀ ^ 2), mul_assoc C₃]
      exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hSL)

/-- **Theorem 1**: complete end-to-end asymptotic consistency of STAD
(`stadTheoreticalEstimate`) under `SegmentLengthAssump`, `AnomalyLengthCombinedAssump`,
`GridBandQAssump` (with explicit differenced-grid inheritance), `TrendSeasonalBoundAssump`,
proportional lag ratio `(max 2 (Q + 1)) * D ≤ n` with `c_D * n ≤ D`, minimum segment length
`3 * 4 ^ (d_max + 1)`, uniform lower noise bound `σ_min ≤ σ₀`, and `J n → ∞`:
1. `P_n(Â_n ∈ goodAnomalySet A_n κ) → 1`;
2. `∃ C₃ > 0`, `P_n(max {‖Â_n - A_n‖₂², ‖T̂_n - T_n‖₂², ‖Ŝ_n - S_n‖₂²} ≤ C₃ σ₀² log n) → 1`.
-/
theorem theorem_main {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (model : ∀ n, STADNoiseModel (P n) n)
    (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
    (J : ℕ → ℕ) [∀ n, NeZero (J n)] (hJ : Filter.Tendsto J Filter.atTop Filter.atTop)
    (l_rng_diff : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng_diff : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (l_rng_full : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
    (mk_rng_full : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
    (K_bound P_per Q : ℕ) [NeZero P_per] (D : ℕ → ℕ)
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (θ : ℕ → Fin P_per → ℝ) (β : ℕ → Fin (Q + 1) → ℝ)
    (y : ∀ n, Ω n → Fin n → ℝ)
    (hy : ∀ n ω, y n ω = (A n).signal (μ n) + trendDesignMatrix n Q *ᵥ β n +
      seasonVector n P_per (θ n) + (model n).ε ω)
    {C₁ C₂ lamColl δ deltaTilde γ σ_min c_D : ℝ}
    (hlam : 0 < lamColl) (hσ_min : 0 < σ_min)
    (hσ_lo_seq : ∀ᶠ n : ℕ in Filter.atTop, σ_min ≤ (model n).σ₀)
    (hcD : 0 < c_D) (hcD_n : ∀ᶠ n : ℕ in Filter.atTop, c_D * (n : ℝ) ≤ (D n : ℝ))
    (hC₁ : (lamColl * varianceUpperConst C₂ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁)
    (hl_diff : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng_diff n ω B (Q - 1) j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk_diff : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (Q - 1 + 1),
      HasLaw (fun ω ↦ mk_rng_diff n ω B hBp (Q - 1) j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep_diff : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng_diff n ω B (Q - 1) j) ⟂ᵢ[P n] (fun ω ↦ mk_rng_diff n ω B hBp (Q - 1) j))
    (hmk_indep_diff : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng_diff n ω B hBp (Q - 1) j k) (P n))
    (hj_indep_diff : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng_diff n ω B (Q - 1) j, mk_rng_diff n ω B hBp (Q - 1) j)) (P n))
    (hl_full : ∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng_full n ω B Q j)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n))
    (hmk_full : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (Q + 1),
      HasLaw (fun ω ↦ mk_rng_full n ω B hBp Q j k)
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n))
    (hl_indep_full : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      (fun ω ↦ l_rng_full n ω B Q j) ⟂ᵢ[P n] (fun ω ↦ mk_rng_full n ω B hBp Q j))
    (hmk_indep_full : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
      iIndepFun (fun k ω ↦ mk_rng_full n ω B hBp Q j k) (P n))
    (hj_indep_full : ∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
      iIndepFun (fun j ω ↦ (l_rng_full n ω B Q j, mk_rng_full n ω B hBp Q j)) (P n))
    (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound)
    (hS_zero : ∀ᶠ n in Filter.atTop, IsZeroMeanSeason (seasonVector n P_per (θ n)))
    (hseg : ∀ᶠ n in Filter.atTop,
      SegmentLengthAssump (A n) (μ n) (model n).σ₀ δ deltaTilde P_per (D n))
    (hcomb : ∀ᶠ n in Filter.atTop, AnomalyLengthCombinedAssump (A n) Q γ)
    (hgrid : ∀ᶠ n in Filter.atTop, GridBandQAssump (A n) Q B_grid Q_grid γ)
    (hGridDiff : ∀ᶠ n in Filter.atTop,
      ∀ hseg_n : SegmentLengthAssump (A n) (μ n) (model n).σ₀ δ deltaTilde P_per (D n),
        GridBandQAssump
          (diffAnomalyPartition (D n) (A n) hseg_n.stop_sub_start_le_lag hseg_n.lag_le_gap)
          (Q - 1) B_grid (Q_grid.image (fun q : ℕ ↦ q - 1)) γ)
    (hTS : ∀ᶠ n in Filter.atTop,
      TrendSeasonalBoundAssump (trendDesignMatrix n Q *ᵥ β n) (seasonVector n P_per (θ n))
        (model n).σ₀ C₂)
    (hDn : ∀ᶠ n in Filter.atTop, (max 2 (Q + 1)) * D n ≤ n)
    (hmin_len : ∀ᶠ n in Filter.atTop,
      ∀ j : Fin (A n).K, 3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j) :
    Filter.Tendsto (fun n ↦ (P n).real {ω |
      let U_diff : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion (n - D n) B d (l_rng_diff n ω B d j) (mk_rng_diff n ω B hBp d j)
        else ∅
      let U_full : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion n B d (l_rng_full n ω B d j) (mk_rng_full n ω B hBp d j)
        else ∅
      let est := stadTheoreticalEstimate P_per (D n) B_grid Q_grid hB hQ U_diff U_full
        (y n ω) lamColl δ
      est.2.2.1.1 ∈ goodAnomalySet (A n)
        (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n (Q_grid.sup id))})
      Filter.atTop (𝓝 1) ∧
    ∃ C₃ : ℝ, 0 < C₃ ∧ Filter.Tendsto (fun n ↦ (P n).real {ω |
      let U_diff : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion (n - D n) B d (l_rng_diff n ω B d j) (mk_rng_diff n ω B hBp d j)
        else ∅
      let U_full : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) :=
        fun B d j ↦ if hBp : 0 < B then
          samplingUnion n B d (l_rng_full n ω B d j) (mk_rng_full n ω B hBp d j)
        else ∅
      let est := stadTheoreticalEstimate P_per (D n) B_grid Q_grid hB hQ U_diff U_full
        (y n ω) lamColl δ
      let T := trendDesignMatrix n Q *ᵥ β n
      let S := seasonVector n P_per (θ n)
      max (∑ i : Fin n, (est.2.2.2 i - (A n).signal (μ n) i) ^ 2)
        (max (∑ i : Fin n, (est.1 i - T i) ^ 2) (∑ i : Fin n, (est.2.1 i - S i) ^ 2)) ≤
          C₃ * (model n).σ₀ ^ 2 * Real.log n})
      Filter.atTop (𝓝 1) := by
  obtain ⟨_, hseg0⟩ := hseg.exists
  obtain ⟨_, hcomb0⟩ := hcomb.exists
  have hδ : 0 < δ := hseg0.hδ
  have hdeltaTilde : 0 < deltaTilde := hseg0.hdeltaTilde
  have hγ₀ : 0 < γ := hcomb0.hγ₀
  have hγ₁ : γ < 1 := hcomb0.hγ₁
  let d_max := Q_grid.sup id
  let D_grid := Q_grid.image (fun q : ℕ ↦ q - 1)
  let d_max_D := D_grid.sup id
  let d₀ := Q - 1
  let C₄ := varianceLowerConst
  let C₅ := varianceUpperConst C₂
  let C₁₃_D : ℝ := 72 * ((d_max_D : ℝ) + 2)
  let C₁₄_B_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingB 0 B d₀ else 0
  let C_s1 := stadSeason1Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C₁₃_A : ℝ := 18 * ((d_max : ℝ) + 2)
  let C₁₄_A_sup : ℝ :=
    B_grid.sup' hB fun B ↦ if 0 < B then trendErrorConstSettingA C_s1 B Q else 0
  let C_trend2 := stadTrend2Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C_s3 := stadSeason3Const K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  let C_tr_B : ℝ := B_grid.sup' hB fun B ↦
    if 0 < B then 2 * (B : ℝ) ^ (d₀ + 1) * (4 * traceConstSettingB B d₀) else 0
  let C_tr_A : ℝ := B_grid.sup' hB fun B ↦
    if 0 < B then 2 * (B : ℝ) ^ (Q + 1) * traceConstSettingA B Q else 0
  let C₃ := stadFinalErrorConst K_bound P_per Q B_grid hB Q_grid C₂ σ_min c_D
  have hC₃_pos : 0 < C₃ := stadFinalErrorConst_pos K_bound P_per Q B_grid hB Q_grid hσ_min hcD
  have hP_pos : (0 : ℝ) < (P_per : ℝ) := Nat.cast_pos.mpr (NeZero.pos P_per)
  have hlog_delta1 : ∀ᶠ n : ℕ in Filter.atTop,
      diffCostsLogDeltaThresh (2 * K_bound) d₀ C₁₃_D C₁₄_B_sup C₄ C₅ 0 lamColl σ_min ≤
        (Real.log n) ^ δ :=
    (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog_delta2 : ∀ᶠ n : ℕ in Filter.atTop,
      diffCostsLogDeltaThresh K_bound Q C₁₃_A C₁₄_A_sup C₄ C₅ C_s1 lamColl σ_min ≤
        (Real.log n) ^ δ :=
    (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog_delta3 : ∀ᶠ n : ℕ in Filter.atTop,
      diffCostsLogDeltaThresh K_bound 0 C₁₃_A C_trend2 C₄ C₅ C_s3 lamColl σ_min ≤
        (Real.log n) ^ δ :=
    (((tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog_tilde_ev : ∀ᶠ n : ℕ in Filter.atTop, 48 * max C₁ 0 ≤ (Real.log n) ^ deltaTilde :=
    (((tendsto_rpow_atTop hdeltaTilde).comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlog_ge1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hnat_B : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (Nat.ceil (((B_grid.sup id * 2 * (max (Q - 1 + 1) (Q + 1)) : ℕ) : ℝ) /
        (1 - γ)) + 4 * B_grid.sup id * (max (Q - 1 + 1) (Q + 1))) + 6 ≤ n :=
    Filter.eventually_ge_atTop _
  have hnat_kappa : ∀ᶠ n : ℕ in Filter.atTop,
      55 * (K_bound : ℝ) * (1 + ((4 ^ (d_max + 1) : ℕ) : ℝ)) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hnat_P : ∀ᶠ n : ℕ in Filter.atTop, 48 * (2 * (K_bound : ℝ) + 2) * (P_per : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hnat_lo : ∀ᶠ n : ℕ in Filter.atTop, (6 * (K_bound : ℝ) + 3) ^ 2 * (P_per : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ E_ok : Set (Ω n), NullMeasurableSet E_ok (P n) ∧
        1 - (varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) +
          3 * (n : ℝ)⁻¹ + (C_tr_B + C_tr_A) / Real.log n +
          2 * (1 / 2 : ℝ) ^ (J n) + 2 * ((4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ))) ≤
          (P n).real E_ok ∧
        ∀ ω ∈ E_ok,
          let U_diff : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
            fun B d j ↦ if hBp : 0 < B then
              samplingUnion (n - D n) B d (l_rng_diff n ω B d j) (mk_rng_diff n ω B hBp d j)
            else ∅
          let U_full : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) :=
            fun B d j ↦ if hBp : 0 < B then
              samplingUnion n B d (l_rng_full n ω B d j) (mk_rng_full n ω B hBp d j)
            else ∅
          let est := stadTheoreticalEstimate P_per (D n) B_grid Q_grid hB hQ U_diff U_full
            (y n ω) lamColl δ
          est.2.2.1.1 ∈ goodAnomalySet (A n)
            (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n d_max) ∧
          max (∑ i : Fin n, (est.2.2.2 i - (A n).signal (μ n) i) ^ 2)
            (max (∑ i : Fin n, (est.1 i - (trendDesignMatrix n Q *ᵥ β n) i) ^ 2)
              (∑ i : Fin n, (est.2.1 i - seasonVector n P_per (θ n) i) ^ 2)) ≤
            C₃ * (model n).σ₀ ^ 2 * Real.log n := by
    filter_upwards [hσ_lo_seq, hcD_n, hK, hS_zero, hseg, hcomb, hgrid, hGridDiff, hTS, hDn,
      hmin_len, Filter.eventually_ge_atTop (max 3 (40 * K_bound + 41)),
      Filter.eventually_ge_atTop (24 * (max 1 d_max + 1)), hnat_B, hlog_tilde_ev, hnat_kappa,
      hnat_P, hnat_lo, hlog_ge1, eventually_mul_log_le (40000 * ((K_bound + 1 : ℕ) : ℝ) *
        (P_per : ℝ)), hlog_delta1, hlog_delta2, hlog_delta3] with n hσ_lo hcDn hnK hnS hnseg
      hncomb hngrid hnGridDiff hnTS hnDn hnmin hn_var hn_init hn_B hltilde hn_kap hnP hlo
      hlog1 hhi hld1 hld2 hld3
    have hnP' : 48 * (2 * (K_bound : ℝ) + 2) ≤ (n : ℝ) / (P_per : ℝ) := (le_div_iff₀ hP_pos).mpr hnP
    have hlo' : (6 * (K_bound : ℝ) + 3) ^ 2 ≤ ((n : ℝ) / (P_per : ℝ)) * Real.log n := by
      have h1 : (6 * (K_bound : ℝ) + 3) ^ 2 ≤ (n : ℝ) / (P_per : ℝ) := (le_div_iff₀ hP_pos).mpr hlo
      have h2 : (n : ℝ) / (P_per : ℝ) ≤ ((n : ℝ) / (P_per : ℝ)) * Real.log n :=
        le_mul_of_one_le_right (by positivity) hlog1
      exact h1.trans h2
    exact (theorem_main_finite (model n) B_grid Q_grid hB hQ (l_rng_diff n) (mk_rng_diff n)
      (l_rng_full n) (mk_rng_full n) K_bound P_per Q (D n) (A n) (μ n) (θ n) (β n) (y n)
      (hy n) hlam hσ_min hσ_lo hcD hcDn hC₁ (hl_diff n) (hmk_diff n) (hl_indep_diff n)
      (hmk_indep_diff n) (hj_indep_diff n) (hl_full n) (hmk_full n) (hl_indep_full n)
      (hmk_indep_full n) (hj_indep_full n) hnK hnS hnseg hncomb hngrid (hnGridDiff hnseg)
      hnTS hnDn hnmin hn_var hn_init hn_B hltilde hn_kap hnP' hlo' hhi hld1 hld2 hld3).2
  have h_tendsto_tail : Filter.Tendsto (fun n : ℕ ↦
      1 - (varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) +
        3 * (n : ℝ)⁻¹ + (C_tr_B + C_tr_A) / Real.log n +
        2 * (1 / 2 : ℝ) ^ (J n) + 2 * ((4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ))))
      Filter.atTop (𝓝 1) := by
    have h_exp_arg : Filter.Tendsto (fun n : ℕ ↦ -((n - 1 : ℝ) / 200)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (((tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ)))).comp Filter.tendsto_id).atTop_div_const
            (by norm_num : (0 : ℝ) < 200))
    have h1 : Filter.Tendsto (fun n : ℕ ↦ varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := varianceFailFactor C₂)).mul
        (Real.tendsto_exp_atBot.comp h_exp_arg)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h3 : Filter.Tendsto (fun n : ℕ ↦ (C_tr_B + C_tr_A) / Real.log n)
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h4 : Filter.Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (J n)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp hJ)
    have h5 : Filter.Tendsto (fun n : ℕ ↦
        2 * ((4 * (P_per : ℝ) * (4 : ℝ) ^ K_bound) / (n : ℝ))) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((((h1.add h2).add h3).add h4).add h5)
  refine ⟨?_, C₃, hC₃_pos, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tendsto_tail tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [h_ev] with n ⟨E_ok, _, hprob, hbody⟩
    exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).1) (measure_ne_top _ _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_tendsto_tail tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    filter_upwards [h_ev] with n ⟨E_ok, _, hprob, hbody⟩
    exact hprob.trans (measureReal_mono (fun ω hω ↦ (hbody ω hω).2) (measure_ne_top _ _))

end MainTheorem

end Papers.arxiv_2508_21128
