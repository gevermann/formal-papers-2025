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
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Formalized Counterexamples for Source Clarifications

This module provides compiling real-carrier witnesses accompanying the technical clarifications
recorded under `## Formalization Notes` in `Papers/arxiv_2508_21128/README.md` for
`arXiv:2508.21128v1`. Every witness is
formulated directly on the canonical carriers of the paper (`AnomalyPartition`, `capaCost`,
`capaMinimizer`, `trendDesignMatrix`, `diffDesignMatrix`, `mTerm`, `cdf (gaussianReal 0 1)`,
and `centeredSeasonVector`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_21128.singleAnomalyPartition`,
  `Papers.arxiv_2508_21128.capaCostLinearSigma`: canonical single-segment anomaly partition
  and linear-scale CAPA cost functional.
- `Papers.arxiv_2508_21128.counterexample_unrepaired_capa_log_penalty`: shows why the
  collective-anomaly penalty exponent uses `(Real.log n) ^ (1 + δ)` (`δ > 0`) rather than linear
  `Real.log n` (`δ = 0`).
- `Papers.arxiv_2508_21128.counterexample_unrepaired_capa_linear_sigmaHat`: shows why the
  CAPA penalty requires quadratic scale `sigmaHat ^ 2` rather than linear `sigmaHat`.
- `Papers.arxiv_2508_21128.counterexample_unsquared_mu_negative` and
  `Papers.arxiv_2508_21128.counterexample_unsquared_mu_small_positive`: show why the minimum
  detectable segment length uses squared jump magnitude `μ k ^ 2` in the denominator (both for
  negative jumps and for positive jumps `0 < μ k < 1`).
- `Papers.arxiv_2508_21128.counterexample_omitted_ambient_length`: shows why total anomaly
  length bounds include the ambient sample-size factor (`n` or `m`).
- `Papers.arxiv_2508_21128.counterexample_lemma1_anomalyLengthTrend_large_D` and
  `Papers.arxiv_2508_21128.counterexample_lemma1_gridBandQ_not_inherited`: illustrate the
  lag-ratio hypothesis `(max 2 (Q + 1)) * D ≤ n` and explicit differenced-grid condition for the
  differenced sequence in Lemma 1.
- `Papers.arxiv_2508_21128.counterexample_diff_to_full_trend_bridge_small_D`: illustrates the
  proportional-lag condition and `√(log n / n) * σ₀` supremum rate in Step 1 of Theorem 1.
- `Papers.arxiv_2508_21128.counterexample_lemma7_sign_s_eq_two`,
  `Papers.arxiv_2508_21128.counterexample_lemma7_i_ne_s`, and
  `Papers.arxiv_2508_21128.counterexample_eq27_exponent_mismatch`: illustrate the `i = s`
  diagonal index, absolute value, and `(D / n) ^ (2 ^ s)` exponent in Lemma 7 and equation (27).
- `Papers.arxiv_2508_21128.counterexample_lemma22_negative_x`: illustrates the nonnegativity
  requirement `0 ≤ x` in the linear lower bound for the standard normal CDF in Lemma 22.

Asymptotic counterexamples for quadratic variance scaling `σ₀ ^ 2` in Proposition 4 and Theorem 1
live in `Papers/arxiv_2508_21128/ErrataSeasonality.lean`.
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. CAPA Penalty Exponent and Scale Homogeneity -/

section CapaPenalty

/-- Single-segment collective anomaly partition `(a, b]` on `Fin m`. -/
def singleAnomalyPartition (m a b : ℕ) (hab : a < b) (hbm : b ≤ m) :
    AnomalyPartition m where
  K := 1
  start _ := a
  stop _ := b
  lt_of _ := hab
  ordered _ hk := by omega
  stop_le _ := hbm

/-- Segment count `K = 1` of `singleAnomalyPartition`. -/
@[simp, grind =]
lemma singleAnomalyPartition_K (m a b : ℕ) (hab : a < b) (hbm : b ≤ m) :
    (singleAnomalyPartition m a b hab hbm).K = 1 := by rfl

/-- Left endpoint of the single segment in `singleAnomalyPartition`. -/
@[simp, grind =]
lemma singleAnomalyPartition_start (m a b : ℕ) (hab : a < b) (hbm : b ≤ m)
    (k : Fin (singleAnomalyPartition m a b hab hbm).K) :
    (singleAnomalyPartition m a b hab hbm).start k = a := by rfl

/-- Right endpoint of the single segment in `singleAnomalyPartition`. -/
@[simp, grind =]
lemma singleAnomalyPartition_stop (m a b : ℕ) (hab : a < b) (hbm : b ≤ m)
    (k : Fin (singleAnomalyPartition m a b hab hbm).K) :
    (singleAnomalyPartition m a b hab hbm).stop k = b := by rfl

private lemma singleAnomalyPartition_signal {m a b : ℕ} (hab : a < b) (hbm : b ≤ m)
    (μ₀ : ℝ) (i : Fin m) :
    (singleAnomalyPartition m a b hab hbm).signal (fun _ ↦ μ₀) i =
      if a ≤ i.1 ∧ i.1 < b then μ₀ else 0 := by
  rw [AnomalyPartition.signal_def]
  change ∑ _k : Fin 1, (if a ≤ i.1 ∧ i.1 < b then μ₀ else 0) = _
  simp

private lemma two_point_five_lt_exp_one : (2.5 : ℝ) < Real.exp 1 := by
  have hb := Real.exp_bound (x := 1) (n := 4) (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_le.mp hb).1]

/-- Alternative CAPA cost expression with a linear `sigmaHat` factor in the penalty. -/
noncomputable def capaCostLinearSigma {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin m, (z i - A.signal μ i) ^ 2 +
    (A.K : ℝ) * lamColl * sigmaHat * (Real.log n) ^ (1 + δ)

/-- Definitional expansion of `capaCostLinearSigma`. -/
lemma capaCostLinearSigma_def {m : ℕ} (z : Fin m → ℝ) (A : AnomalyPartition m)
    (μ : Fin A.K → ℝ) (lamColl δ sigmaHat : ℝ) (n : ℕ) :
    capaCostLinearSigma z A μ lamColl δ sigmaHat n =
      ∑ i : Fin m, (z i - A.signal μ i) ^ 2 +
        (A.K : ℝ) * lamColl * sigmaHat * (Real.log n) ^ (1 + δ) := by rfl

/-- With a linear `Real.log n` penalty (`δ = 0` in `capaCost`), even on the empty partition
`A = AnomalyPartition.empty n` with `T = 0`, `W = 0`, `σ₀ = 1`, `sigmaHat = 1`, and
`lamColl = 4`, for every `n ≥ 3` there exists a vector `e : Fin n → ℝ` satisfying the uniform
projection bound `∀ a b, noiseProjQuad (trendDesignMatrix n 0) (segSet n a b) e ≤ 5 * Real.log n`
for which splitting `(0, 1]` makes the extra-changepoint difference strictly negative and
strictly lowers the `δ = 0` CAPA cost below that of `AnomalyPartition.empty n`. -/
theorem counterexample_unrepaired_capa_log_penalty {n : ℕ} (hn : 3 ≤ n) :
    let X := trendDesignMatrix n 0
    let A := AnomalyPartition.empty n
    let A_split := singleAnomalyPartition n 0 1 (by omega) (by omega)
    let e : Fin n → ℝ := fun i ↦ if i.1 = 0 then Real.sqrt (5 * Real.log n) else 0
    let μ_split : Fin A_split.K → ℝ := fun _ ↦ Real.sqrt (5 * Real.log n)
    let μ_empty : Fin A.K → ℝ := fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0
    (∀ a b : ℕ, noiseProjQuad X (segSet n a b) e ≤ 5 * Real.log n) ∧
      ((∑ l : segSet n 0 1, (e l.1 - localPolyFit X (segSet n 0 1) e l) ^ 2) +
          (∑ l : segSet n 1 n, (e l.1 - localPolyFit X (segSet n 1 n) e l) ^ 2) +
          (1 / 2 : ℝ) * 4 * (1 : ℝ) ^ 2 * Real.log n -
          (∑ l : segSet n 0 n, (e l.1 - localPolyFit X (segSet n 0 n) e l) ^ 2) < 0) ∧
      capaCost e A_split μ_split 4 0 1 n < capaCost e A μ_empty 4 0 1 n := by
  intro X A A_split e μ_split μ_empty
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have h5log_nn : 0 ≤ 5 * Real.log n := by positivity
  have he_sq : ∑ i : Fin n, e i ^ 2 = 5 * Real.log n := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · dsimp only [e]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Real.sq_sqrt h5log_nn]
    · intro i _ hi0
      have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [e, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    refine (noiseProjQuad_le_sum_sq X (segSet n a b) e).trans ?_
    rw [Finset.sum_coe_sort (segSet n a b) (fun l ↦ e l ^ 2)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (e l)).trans he_sq.le
  · have hfit01 : ∑ l : segSet n 0 1, (e l.1 - localPolyFit X (segSet n 0 1) e l) ^ 2 = 0 := by
      have hconst : WithLp.toLp 2 (fun l : segSet n 0 1 ↦ e l.1) ∈ colSpan X (segSet n 0 1) := by
        have heq : (fun l : segSet n 0 1 ↦ e l.1) =
            fun _ : segSet n 0 1 ↦ Real.sqrt (5 * Real.log n) := by
          ext ⟨l, hl⟩
          rw [mem_segSet] at hl
          have hl0 : l.1 = 0 := by omega
          simp [e, hl0]
        rw [heq]
        exact const_mem_colSpan_trend n 0 (segSet n 0 1) _
      rw [localPolyFit_of_mem X (segSet n 0 1) hconst]
      simp
    have hfit1n : ∑ l : segSet n 1 n, (e l.1 - localPolyFit X (segSet n 1 n) e l) ^ 2 = 0 := by
      have hzero : (fun l : segSet n 1 n ↦ e l.1) = fun _ : segSet n 1 n ↦ (0 : ℝ) := by
        ext ⟨l, hl⟩
        rw [mem_segSet] at hl
        have hne : l.1 ≠ 0 := by omega
        simp [e, hne]
      have hconst : WithLp.toLp 2 (fun l : segSet n 1 n ↦ e l.1) ∈ colSpan X (segSet n 1 n) := by
        rw [hzero]
        exact const_mem_colSpan_trend n 0 (segSet n 1 n) 0
      rw [localPolyFit_of_mem X (segSet n 1 n) hconst]
      simp
    have hfit0n : (5 * (1 - 1 / (n : ℝ))) * Real.log n ≤
        ∑ l : segSet n 0 n, (e l.1 - localPolyFit X (segSet n 0 n) e l) ^ 2 := by
      let S := segSet n 0 n
      obtain ⟨β₀, hβ₀⟩ := exists_beta_localPolyFit X S e
      have hconv : ∑ l : S, (e l.1 - localPolyFit X S e l) ^ 2 =
          ∑ i : Fin n, (e i - β₀ 0) ^ 2 := by
        have hpt : ∀ l : S, localPolyFit X S e l = β₀ 0 := fun l ↦ by
          rw [hβ₀ l]
          simp [X, Matrix.mulVec, dotProduct]
        simp_rw [hpt]
        rw [Finset.sum_coe_sort S (fun i ↦ (e i - β₀ 0) ^ 2)]
        dsimp only [S]
        rw [segSet_eq_univ]
      have hopt := intervalCost_sub_const_ge_opt e (a := 0) (b := n) (by omega) le_rfl (β₀ 0)
      have hsum_e : (∑ j : Fin n, if 0 ≤ j.1 ∧ j.1 < n then e j else 0) =
          Real.sqrt (5 * Real.log n) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only [e]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.zero_le 0, by omega⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j _ hj0
          have hne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [e, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_e, Nat.sub_zero, intervalCost_def, intervalCost_def] at hopt
      have hrhs : (∑ i : Fin n, if 0 ≤ i.1 ∧ i.1 < n then (e i - β₀ 0) ^ 2 else 0) =
          ∑ i : Fin n, (e i - β₀ 0) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      have hlhs : (∑ i : Fin n, if 0 ≤ i.1 ∧ i.1 < n then
            (e i - Real.sqrt (5 * Real.log n) / (n : ℝ)) ^ 2 else 0) =
          (5 * (1 - 1 / (n : ℝ))) * Real.log n := by
        have hall : (∑ i : Fin n, if 0 ≤ i.1 ∧ i.1 < n then
              (e i - Real.sqrt (5 * Real.log n) / (n : ℝ)) ^ 2 else 0) =
            ∑ i : Fin n, (e i ^ 2 - 2 * (Real.sqrt (5 * Real.log n) / (n : ℝ)) * e i +
              (Real.sqrt (5 * Real.log n) / (n : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.2]; ring
        have hsum_e2 : ∑ i : Fin n, e i = Real.sqrt (5 * Real.log n) := by
          rw [← hsum_e]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
        rw [hall, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          he_sq, hsum_e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hsq : Real.sqrt (5 * Real.log n) ^ 2 = 5 * Real.log n := Real.sq_sqrt h5log_nn
        have hmul : 2 * (Real.sqrt (5 * Real.log n) / (n : ℝ)) * Real.sqrt (5 * Real.log n) =
            2 * (5 * Real.log n) / (n : ℝ) := by
          calc
            2 * (Real.sqrt (5 * Real.log n) / (n : ℝ)) * Real.sqrt (5 * Real.log n)
                = 2 * (Real.sqrt (5 * Real.log n) ^ 2) / (n : ℝ) := by ring
            _ = 2 * (5 * Real.log n) / (n : ℝ) := by rw [hsq]
        rw [div_pow, hsq, hmul]
        field_simp [hn0]
        ring
      rw [hlhs, hrhs] at hopt
      exact hopt.trans_eq hconv.symm
    rw [hfit01, hfit1n]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : (10 / 3 : ℝ) ≤ 5 * (1 - 1 / (n : ℝ)) := by
      have hdiv : 1 / (n : ℝ) ≤ 1 / 3 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hn3
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac hlog_pos.le
    linarith
  · rw [capaCost_def, capaCost_def]
    have hres_split : ∑ i : Fin n, (e i - A_split.signal μ_split i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [singleAnomalyPartition_signal]
      by_cases hi0 : i.1 = 0
      · simp [e, hi0]
      · have hnot : ¬ (0 ≤ i.1 ∧ i.1 < 1) := by omega
        dsimp only [e]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self, zero_pow two_ne_zero]
    have hres_empty : ∑ i : Fin n, (e i - A.signal μ_empty i) ^ 2 = 5 * Real.log n := by
      simp [A, he_sq]
    have hK_split : (A_split.K : ℝ) = 1 := by simp [A_split]
    have hK_empty : (A.K : ℝ) = 0 := by simp [A]
    rw [hres_split, hres_empty, hK_split, hK_empty, add_zero, Real.rpow_one]
    linarith

/-- Replacing `sigmaHat ^ 2` by linear `sigmaHat` in the CAPA penalty (`capaCostLinearSigma`)
breaks scale homogeneity for every sample size `n ≥ 3`: choosing `σ₀ = √(Real.log n) + 1`,
`sigmaHat = σ₀`, `lamColl = 4`, and `δ = 1 / 2` on `A = AnomalyPartition.empty n` with `T = 0`,
`W = 0`, and degree grid `{0}`, there exists `e : Fin n → ℝ` satisfying
`∀ a b, noiseProjQuad (trendDesignMatrix n 0) (segSet n a b) e ≤ 5 * σ₀ ^ 2 * Real.log n` for
which `A_split ∉ goodAnomalySet A μ_empty` yet
`capaCostLinearSigma e A_split μ_split 4 (1 / 2) sigmaHat n <
capaCostLinearSigma e A μ_empty 4 (1 / 2) sigmaHat n`. -/
theorem counterexample_unrepaired_capa_linear_sigmaHat {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      let sigmaHat : ℝ := σ₀
      let A := AnomalyPartition.empty n
      let A_split := singleAnomalyPartition n 0 1 (by omega) (by omega)
      let e : Fin n → ℝ := fun i ↦ if i.1 = 0 then Real.sqrt (5 * σ₀ ^ 2 * Real.log n) else 0
      let μ_split : Fin A_split.K → ℝ := fun _ ↦ Real.sqrt (5 * σ₀ ^ 2 * Real.log n)
      let μ_empty : Fin A.K → ℝ := fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0
      A_split ∉ goodAnomalySet A μ_empty ∧
        (∀ a b : ℕ,
          noiseProjQuad (trendDesignMatrix n 0) (segSet n a b) e ≤ 5 * σ₀ ^ 2 * Real.log n) ∧
        capaCostLinearSigma e A_split μ_split 4 (1 / 2) sigmaHat n <
          capaCostLinearSigma e A μ_empty 4 (1 / 2) sigmaHat n := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let σ₀ : ℝ := Real.sqrt (Real.log (n : ℝ)) + 1
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; positivity
  refine ⟨σ₀, hσ₀_pos, ?_⟩
  intro sigmaHat A A_split e μ_split μ_empty
  have h5_nn : 0 ≤ 5 * σ₀ ^ 2 * Real.log (n : ℝ) := by positivity
  have he_sq : ∑ i : Fin n, e i ^ 2 = 5 * σ₀ ^ 2 * Real.log n := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · dsimp only [e]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Real.sq_sqrt h5_nn]
    · intro i _ hi0
      have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      dsimp only [e]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    rw [mem_goodAnomalySet_iff] at hmem
    obtain ⟨hK, _⟩ := hmem
    simp [A, A_split] at hK
  · intro a b
    refine (noiseProjQuad_le_sum_sq (trendDesignMatrix n 0) (segSet n a b) e).trans ?_
    rw [Finset.sum_coe_sort (segSet n a b) (fun l ↦ e l ^ 2)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg (e l)).trans he_sq.le
  · rw [capaCostLinearSigma_def, capaCostLinearSigma_def]
    have hres_split : ∑ i : Fin n, (e i - A_split.signal μ_split i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsig : A_split.signal μ_split i =
          if 0 ≤ i.1 ∧ i.1 < 1 then Real.sqrt (5 * σ₀ ^ 2 * Real.log n) else 0 :=
        singleAnomalyPartition_signal (m := n) (a := 0) (b := 1) (by omega) (by omega)
          (Real.sqrt (5 * σ₀ ^ 2 * Real.log n)) i
      rw [hsig]
      by_cases hi0 : i.1 = 0
      · dsimp only [e]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ i.1 ∧ i.1 < 1) h,
          sub_self, zero_pow two_ne_zero]
      · have hnot : ¬ (0 ≤ i.1 ∧ i.1 < 1) := by omega
        dsimp only [e]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self, zero_pow two_ne_zero]
    have hres_empty : ∑ i : Fin n, (e i - A.signal μ_empty i) ^ 2 =
        5 * σ₀ ^ 2 * Real.log n := by
      simp [A, he_sq]
    have hK_split : (A_split.K : ℝ) = 1 := by simp [A_split]
    have hK_empty : (A.K : ℝ) = 0 := by simp [A]
    rw [hres_split, hres_empty, hK_split, hK_empty]
    have hrpow : (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) =
        Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hcmp : 4 * Real.sqrt (Real.log (n : ℝ)) < 5 * σ₀ := by dsimp [σ₀]; linarith
    have hpos_fac : 0 < σ₀ * Real.log (n : ℝ) := mul_pos hσ₀_pos hlog_pos
    have hmul := mul_lt_mul_of_pos_left hcmp hpos_fac
    dsimp only [sigmaHat]
    linarith

end CapaPenalty

/-! ### 2. Squared Jump Magnitude in Minimum Segment-Length Assumptions -/

section UnsquaredMu

private lemma singleAnomaly_sup_and_gaps {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    let A := singleAnomalyPartition m a b hab hbm
    (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) = b - a ∧
    A.gapStop 0 - A.gapStart 0 = a ∧
    A.gapStop 1 - A.gapStart 1 = m - b ∧
    A.totalLength = b - a := by
  intro A
  have hAK : A.K = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm (Finset.sup_le fun j _ ↦ by simp [A])
    exact le_trans (by simp [A]) (Finset.le_sup (f := fun j : Fin A.K ↦ A.stop j - A.start j)
      (Finset.mem_univ ⟨0, by omega⟩))
  · rw [A.gapStart_zero, A.gapStop_lt (by omega : 0 < A.K)]; simp [A]
  · rw [show (1 : ℕ) = A.K from hAK.symm, A.gapStop_K, hAK, A.gapStart_succ (by omega : 0 < A.K)]
    simp [A]
  · rw [AnomalyPartition.totalLength_def]
    have hsum : ∑ k : Fin A.K, (A.stop k - A.start k) = ∑ _k : Fin A.K, (b - a) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [A]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hAK]; simp

/-- With an unsquared jump `μ k` in the minimum segment-length denominator, a negative jump
`μ 0 = -1` on a single-point anomaly `(4, 5]` (`n ≥ 10`) satisfies all separation and lag
inequalities of `SegmentLengthAssump` (`P = 1, D = 2`) together with the unsquared inequality
`(σ₀ ^ 2 / μ 0) * (Real.log n) ^ (1 + δ + deltaTilde) ≤ A.stop 0 - A.start 0`, yet on noiseless
observations `Y = A.signal μ` (`T = 0, S = 0, ε = 0`, `sigmaHat = 1, lamColl = 4, δ = 1 / 2`),
`capaMinimizer` returns `K = 0` and therefore lies outside `goodAnomalySet A κA` for every `κ`. -/
theorem counterexample_unsquared_mu_negative {n : ℕ} (hn : 10 ≤ n) (κ : Fin 1 → ℝ) :
    let A := singleAnomalyPartition n 4 5 (by omega) (by omega)
    let μ : Fin A.K → ℝ := fun _ ↦ -1
    let κA : Fin A.K → ℝ := fun k ↦ κ (k.cast (singleAnomalyPartition_K n 4 5 _ _))
    let σ₀ : ℝ := 1
    let δ : ℝ := 1 / 2
    let deltaTilde : ℝ := 1 / 2
    let D : ℕ := 2
    (∀ k : Fin A.K,
      (σ₀ ^ 2 / μ k) * (Real.log n) ^ (1 + δ + deltaTilde) ≤ (A.stop k - A.start k : ℝ)) ∧
    (∀ k : ℕ, k ≤ A.K →
      3 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) + 1 ≤
        A.gapStop k - A.gapStart k) ∧
    2 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) ≤ D ∧
    (∀ k : ℕ, k ≤ A.K →
      D ≤ (A.gapStop k - A.gapStart k) -
        (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) - 1) ∧
    (capaMinimizer (A.signal μ) 4 δ 1 n).1.K = 0 ∧
    (capaMinimizer (A.signal μ) 4 δ 1 n).1 ∉ goodAnomalySet A κA := by
  intro A μ κA σ₀ δ deltaTilde D
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hlog_gt1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Real.exp_one_lt_d9
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hAK : A.K = 1 := rfl
  obtain ⟨hsup, hgap0, hgap1, _⟩ := singleAnomaly_sup_and_gaps (m := n) (a := 4) (b := 5)
    (by omega) (by omega)
  have hK0 : (capaMinimizer (A.signal μ) 4 δ 1 n).1.K = 0 := by
    let μ_empty : Fin (AnomalyPartition.empty n).K → ℝ :=
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0
    have hmin_le := capaMinimizer_le (A.signal μ) 4 δ 1 n (AnomalyPartition.empty n) μ_empty
    have hempty_cost : capaCost (A.signal μ) (AnomalyPartition.empty n) μ_empty 4 δ 1 n = 1 := by
      rw [capaCost_def]
      simp only [AnomalyPartition.signal_empty, Pi.zero_apply, sub_zero, AnomalyPartition.empty_K,
        CharP.cast_eq_zero, zero_mul, add_zero]
      rw [Finset.sum_eq_single ⟨4, by omega⟩]
      · rw [singleAnomalyPartition_signal]; simp
      · intro i _ hi4
        rw [singleAnomalyPartition_signal]
        have hnot : ¬ (4 ≤ i.1 ∧ i.1 < 5) := by
          have : i.1 ≠ 4 := fun h ↦ hi4 (Fin.ext h)
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_pow two_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_contra hK_ne
    have hK_ge1 : 1 ≤ ((capaMinimizer (A.signal μ) 4 δ 1 n).1.K : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hK_ne
    have hrpow_gt1 : 1 < (Real.log n) ^ (1 + δ) :=
      Real.one_lt_rpow hlog_gt1 (by dsimp [δ]; norm_num)
    rw [capaCost_def, hempty_cost] at hmin_le
    have hsum_nn : 0 ≤ ∑ i : Fin n, (A.signal μ i -
        (capaMinimizer (A.signal μ) 4 δ 1 n).1.signal
          (capaMinimizer (A.signal μ) 4 δ 1 n).2 i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  refine ⟨?_, ?_, by rw [hsup], ?_, hK0, fun hgood ↦ ?_⟩
  · intro k
    have hrp : 0 < (Real.log n) ^ (1 + δ + deltaTilde) := Real.rpow_pos_of_pos hlog_pos _
    have hdiv : σ₀ ^ 2 / μ k = -1 := by dsimp [σ₀, μ]; norm_num
    have hpos : (0 : ℝ) ≤ (A.stop k - A.start k : ℝ) := by
      simp only [A, singleAnomalyPartition_stop, singleAnomalyPartition_start]; norm_num
    rw [hdiv]; linarith
  · intro k hk; rw [hsup]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [hgap0]
    · obtain rfl : k = 1 := by omega
      rw [hgap1]; omega
  · intro k hk; rw [hsup]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [hgap0]
    · obtain rfl : k = 1 := by omega
      rw [hgap1]; omega
  · rw [mem_goodAnomalySet_iff] at hgood
    obtain ⟨hK_eq, _⟩ := hgood; omega

/-- Even for positive jumps `μ 0 > 0` (such as `μ 0 = (Real.log n)⁻¹`), an unsquared denominator
`μ k` understates the required anomaly length when `0 < μ 0 < 1`: for any degree `Q` and
`0 < γ < 1`, for all sufficiently large `n` with `L = ⌈(Real.log n) ^ 3⌉` on
`(3 * L + 1, 4 * L + 1]`, all separation, lag (`D = 2 * L`), and combined anomaly-length
(`AnomalyLengthCombinedAssump A Q γ`) inequalities hold together with the unsquared inequality
`(1 ^ 2 / μ 0) * (Real.log n) ^ 2 ≤ e₁ - b₁` (`σ₀ = 1, δ = 1 / 2, deltaTilde = 1 / 2`), yet on
noiseless `Y = A.signal μ` (`sigmaHat = 1, lamColl = 4`), `capaMinimizer` returns `K = 0`
(`∉ goodAnomalySet A κA`). -/
theorem counterexample_unsquared_mu_small_positive (Q : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (κ : ℕ → Fin 1 → ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (b₁ e₁ : ℕ) (hab : b₁ < e₁) (hbm : e₁ ≤ n),
        let A := singleAnomalyPartition n b₁ e₁ hab hbm
        let μ : Fin A.K → ℝ := fun _ ↦ (Real.log n)⁻¹
        let D : ℕ := 2 * (e₁ - b₁)
        (∀ k : Fin A.K, 0 < μ k) ∧
        (∀ k : Fin A.K,
          ((1 : ℝ) ^ 2 / μ k) * (Real.log n) ^ ((1 : ℝ) + 1 / 2 + 1 / 2) ≤
            (A.stop k - A.start k : ℝ)) ∧
        (∀ k : ℕ, k ≤ A.K →
          3 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) + 1 ≤
            A.gapStop k - A.gapStart k) ∧
        2 * (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) ≤ D ∧
        (∀ k : ℕ, k ≤ A.K →
          D ≤ (A.gapStop k - A.gapStart k) -
            (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) - 1) ∧
        AnomalyLengthCombinedAssump A Q γ ∧
        (capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1.K = 0 ∧
        (capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1 ∉
          goodAnomalySet A
            (fun k ↦ κ n (k.cast (singleAnomalyPartition_K n b₁ e₁ hab hbm))) := by
  let M : ℝ := max (4 * ((Q : ℝ) + 1)) 8
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let c : ℝ := min (1 / 10 : ℝ) (γ / (2 * M))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hγ0 (by positivity))
  have hc_le10 : c ≤ 1 / 10 := min_le_left _ _
  have hc_leM : c ≤ γ / (2 * M) := min_le_right _ _
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      8 < Real.log (n : ℝ) ∧
      128 / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      4 / c ≤ (n : ℝ) := by
    filter_upwards [
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 8,
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (128 / c),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / c)] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlog_gt8, hpow_ge, hn_ge⟩ := hN n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hc_pos) hn_ge
  let L : ℕ := Nat.ceil ((Real.log (n : ℝ)) ^ 3)
  let b₁ : ℕ := 3 * L + 1
  let e₁ : ℕ := 4 * L + 1
  have hL_ge : (Real.log (n : ℝ)) ^ 3 ≤ (L : ℝ) := Nat.le_ceil _
  have hL_lt : (L : ℝ) < (Real.log (n : ℝ)) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL_gt512 : 512 < L := by
    have h83 : (512 : ℝ) < (Real.log (n : ℝ)) ^ 3 := by
      calc
        (512 : ℝ) = (8 : ℝ) ^ 3 := by norm_num
        _ < (Real.log (n : ℝ)) ^ 3 := pow_lt_pow_left₀ hlog_gt8 (by norm_num) (by decide)
    exact Nat.cast_lt.mp (show ((512 : ℕ) : ℝ) < (L : ℝ) by push_cast; linarith)
  have hL_pos : 0 < L := by omega
  have hlog_cub_le : (Real.log (n : ℝ)) ^ 3 ≤ (c / 2) * (n : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    have hcub : (Real.log (n : ℝ)) ^ 3 ≤ 64 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by
      calc
        (Real.log (n : ℝ)) ^ 3 ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = 64 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := by ring
    have hpow3 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hpow3] at hcub
    have hprod : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (128 / c) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hn_pos.le (3 / 4 : ℝ))).trans_eq hprod
    have h64 : 64 * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (c / 2) * (n : ℝ) := by
      have hc2 : (0 : ℝ) < c / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hmul hc2.le
      have heq : (c / 2) * ((128 / c) * (n : ℝ) ^ (3 / 4 : ℝ)) = 64 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        field_simp [hc_pos.ne']
        ring
      linarith
    linarith
  have h1_le : (1 : ℝ) ≤ (c / 4) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_ge (show (0 : ℝ) ≤ c / 4 by positivity)
    have heq : (c / 4) * (4 / c) = 1 := by field_simp [hc_pos.ne']
    linarith
  have hL_lt_cn : (L : ℝ) < c * (n : ℝ) := by nlinarith
  have h9L_lt_n : 9 * L < n := by
    have h1 : (9 * L : ℝ) < (n : ℝ) := by nlinarith
    exact Nat.cast_lt.mp (show ((9 * L : ℕ) : ℝ) < (n : ℝ) by push_cast; linarith)
  have hab : b₁ < e₁ := by dsimp [b₁, e₁]; omega
  have hbm : e₁ ≤ n := by dsimp [e₁]; omega
  refine ⟨b₁, e₁, hab, hbm, ?_⟩
  let A := singleAnomalyPartition n b₁ e₁ hab hbm
  let μ : Fin A.K → ℝ := fun _ ↦ (Real.log (n : ℝ))⁻¹
  let D : ℕ := 2 * (e₁ - b₁)
  have hAK : A.K = 1 := rfl
  obtain ⟨hsup, hgap0, hgap1, htot⟩ := singleAnomaly_sup_and_gaps hab hbm
  have heb : e₁ - b₁ = L := by dsimp [b₁, e₁]; omega
  rw [heb] at hsup htot
  have hK0 : (capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1.K = 0 := by
    let μ_empty : Fin (AnomalyPartition.empty n).K → ℝ :=
      fun k ↦ (k.cast (AnomalyPartition.empty_K n)).elim0
    have hmin_le := capaMinimizer_le (A.signal μ) 4 (1 / 2) 1 n (AnomalyPartition.empty n) μ_empty
    have hempty_cost : capaCost (A.signal μ) (AnomalyPartition.empty n) μ_empty 4 (1 / 2) 1 n ≤
        (L : ℝ) * ((Real.log (n : ℝ))⁻¹) ^ 2 := by
      rw [capaCost_def]
      simp only [AnomalyPartition.signal_empty, Pi.zero_apply, sub_zero, AnomalyPartition.empty_K,
        CharP.cast_eq_zero, zero_mul, add_zero]
      have hpt : ∀ i : Fin n, (A.signal μ i) ^ 2 =
          if b₁ ≤ i.1 ∧ i.1 < e₁ then ((Real.log (n : ℝ))⁻¹) ^ 2 else 0 := fun i ↦ by
        rw [singleAnomalyPartition_signal]; split_ifs <;> simp
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hmap : (Finset.univ.filter fun i : Fin n ↦ b₁ ≤ i.1 ∧ i.1 < e₁).image Fin.val ⊆
          Finset.Ico b₁ e₁ := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
      have h1 : (Finset.univ.filter fun i : Fin n ↦ b₁ ≤ i.1 ∧ i.1 < e₁).card ≤
          (Finset.Ico b₁ e₁).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact Finset.card_le_card hmap
      rw [Nat.card_Ico, heb] at h1
      exact Nat.cast_le.mpr h1
    by_contra hK_ne
    have hK_ge1 : 1 ≤ ((capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1.K : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hK_ne
    have henergy_lt : (L : ℝ) * ((Real.log (n : ℝ))⁻¹) ^ 2 <
        4 * (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) := by
      have h1 : (L : ℝ) * ((Real.log (n : ℝ))⁻¹) ^ 2 < Real.log (n : ℝ) + 1 := by
        rw [inv_pow]
        have hmul := mul_lt_mul_of_pos_right hL_lt (inv_pos.mpr (sq_pos_of_pos hlog_pos))
        have h1_le' : ((Real.log (n : ℝ)) ^ 2)⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ ?_
          have h82 : (64 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by
            calc
              (64 : ℝ) = (8 : ℝ) ^ 2 := by norm_num
              _ < (Real.log (n : ℝ)) ^ 2 :=
                pow_lt_pow_left₀ hlog_gt8 (by norm_num) (by decide)
          linarith
        have hsimp : ((Real.log (n : ℝ)) ^ 3 + 1) * ((Real.log (n : ℝ)) ^ 2)⁻¹ =
            Real.log (n : ℝ) + ((Real.log (n : ℝ)) ^ 2)⁻¹ := by field_simp [hlog_pos.ne']
        linarith
      have hsqrt_gt1 : 1 < Real.sqrt (Real.log (n : ℝ)) :=
        (Real.lt_sqrt zero_le_one).mpr (by linarith)
      have hrp : (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) =
          Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hprod : Real.log (n : ℝ) < Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
        simpa using mul_lt_mul_of_pos_left hsqrt_gt1 hlog_pos
      calc
        (L : ℝ) * ((Real.log (n : ℝ))⁻¹) ^ 2 < Real.log (n : ℝ) + 1 := h1
        _ < 4 * Real.log (n : ℝ) := by linarith [hlog_gt8]
        _ < 4 * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
          mul_lt_mul_of_pos_left hprod (by norm_num)
        _ = 4 * (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) := by rw [hrp]
    rw [capaCost_def] at hmin_le
    have hsum_nn : 0 ≤ ∑ i : Fin n, (A.signal μ i -
        (capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1.signal
          (capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).2 i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hrp_pos : 0 < (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hlog_pos _
    have hpen_ge : 4 * (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) ≤
        ((capaMinimizer (A.signal μ) 4 (1 / 2) 1 n).1.K : ℝ) * 4 * 1 ^ 2 *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) + 1 / 2) := by
      have hm := mul_le_mul_of_nonneg_right hK_ge1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hrp_pos.le)
      linarith
    linarith [hmin_le.trans hempty_cost]
  refine ⟨fun _ ↦ inv_pos.mpr hlog_pos, ?_, ?_, by rw [hsup, heb.symm], ?_, ?_, hK0,
    fun hgood ↦ ?_⟩
  · intro k
    rw [show (1 : ℝ) + 1 / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
    have hlhs : ((1 : ℝ) ^ 2 / μ k) * (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 3 := by
      dsimp [μ]; field_simp [hlog_pos.ne']
    have hrhs : (A.stop k - A.start k : ℝ) = (L : ℝ) := by
      simp only [A, singleAnomalyPartition_stop, singleAnomalyPartition_start]
      dsimp [b₁, e₁]; push_cast; ring
    rw [hlhs, hrhs]; exact hL_ge
  · intro k hk; rw [hsup]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [hgap0]
    · obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
      rw [hgap1]; dsimp [e₁]; omega
  · intro k hk; rw [hsup]
    rcases Nat.eq_zero_or_pos k with rfl | _
    · rw [hgap0]; change 2 * (e₁ - b₁) ≤ (3 * L + 1) - L - 1; rw [heb]; omega
    · obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
      rw [hgap1]; change 2 * (e₁ - b₁) ≤ (n - (4 * L + 1)) - L - 1; rw [heb]; omega
  · refine ⟨hγ0, hγ1, ?_⟩
    rw [htot]
    have hcn : c * (n : ℝ) ≤ γ * (n : ℝ) / M := by
      have h1 := mul_le_mul_of_nonneg_right hc_leM hn_pos.le
      have h2 : γ / (2 * M) * (n : ℝ) ≤ γ * (n : ℝ) / M := by
        have hpos : 0 < γ * (n : ℝ) / M := div_pos (mul_pos hγ0 hn_pos) hM_pos
        have heq : γ / (2 * M) * (n : ℝ) = (γ * (n : ℝ) / M) / 2 := by ring
        linarith
      exact h1.trans h2
    exact hL_lt_cn.trans_le hcn
  · rw [mem_goodAnomalySet_iff] at hgood
    obtain ⟨hK_eq, _⟩ := hgood
    rw [hK0] at hK_eq; exact absurd hK_eq.symm Nat.one_ne_zero

end UnsquaredMu

/-! ### 3. Ambient Sample-Size Factor in Total Anomaly-Length Bounds -/

section OmittedAmbientLength

/-- Every nonempty anomaly partition `A : AnomalyPartition n` (`1 ≤ A.K`) has `A.totalLength ≥ 1`,
so for every `Q : ℕ` and every `γ < 1` the unscaled inequalities omitting the ambient factor `n`
(`A.totalLength < γ / max (4 * (Q + 1)) 8`, `< γ / (2 * (Q + 1))`, and `< 1 / 8`) are
simultaneously false. -/
theorem counterexample_omitted_ambient_length (n Q : ℕ) {γ : ℝ} (hγ : γ < 1)
    (A : AnomalyPartition n) (hK : 1 ≤ A.K) :
    (1 : ℝ) ≤ (A.totalLength : ℝ) ∧
    ¬ ((A.totalLength : ℝ) < γ / (max (4 * (Q + 1)) 8 : ℝ)) ∧
    ¬ ((A.totalLength : ℝ) < γ / ((2 * (Q + 1) : ℕ) : ℝ)) ∧
    ¬ ((A.totalLength : ℝ) < (1 / 8 : ℝ)) := by
  have hlen1 : 1 ≤ A.totalLength := by
    rw [AnomalyPartition.totalLength_def]
    have h0 : 0 < A.K := by omega
    refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (A.stop k - A.start k))
      (Finset.mem_univ ⟨0, h0⟩))
    have := A.lt_of ⟨0, h0⟩; omega
  have hlenR : (1 : ℝ) ≤ (A.totalLength : ℝ) := by exact_mod_cast hlen1
  have hmax_ge : (8 : ℝ) ≤ (max (4 * (Q + 1)) 8 : ℝ) := by
    exact_mod_cast le_max_right (4 * (Q + 1)) 8
  have h2Q_ge : (2 : ℝ) ≤ ((2 * (Q + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 * (Q + 1) by omega)
  refine ⟨hlenR, fun hlt ↦ ?_, fun hlt ↦ ?_, by linarith⟩
  · have : γ / (max (4 * (Q + 1)) 8 : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · have : γ / ((2 * (Q + 1) : ℕ) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith

end OmittedAmbientLength

/-! ### 4. Lag-Ratio and Grid Inheritance for the Differenced Sequence -/

section DifferencedSequenceConditions

private lemma log_1000_rpow_six_fifths_le :
    (Real.log (1000 : ℝ)) ^ ((1 : ℝ) + 1 / 10 + 1 / 10) ≤ 64 := by
  have hlog_pos : 0 < Real.log (1000 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (1000 : ℝ) < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (2.5 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) two_point_five_lt_exp_one.le 8
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢; linarith
  calc
    (Real.log (1000 : ℝ)) ^ ((1 : ℝ) + 1 / 10 + 1 / 10)
        ≤ (8 : ℝ) ^ ((1 : ℝ) + 1 / 10 + 1 / 10) :=
      Real.rpow_le_rpow hlog_pos.le hlog_lt.le (by norm_num)
    _ ≤ (8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 64 := by norm_num

/-- Without the lag-ratio condition `(max 2 (Q + 1)) * D ≤ n`, `SegmentLengthAssump` and
`AnomalyLengthCombinedAssump` do not imply `AnomalyLengthTrendAssump` on the differenced series
of length `n - D`: at `n = 1000, P = 10, D = 370, Q = 2` with a single anomaly `(460, 540]` of
magnitude `μ 0 = 100`, `SegmentLengthAssump` and `AnomalyLengthCombinedAssump` (`γ = 99 / 100`)
both hold, yet `¬ AnomalyLengthTrendAssump A_D (Q - 1) γ'` for every `γ' < 1` because
`A_D.totalLength = 160 > (1000 - 370) / 4 = 157.5`. -/
theorem counterexample_lemma1_anomalyLengthTrend_large_D :
    let n : ℕ := 1000
    let P : ℕ := 10
    let D : ℕ := 370
    let Q : ℕ := 2
    let A := singleAnomalyPartition n 460 540 (by omega) (by omega)
    let μ : Fin A.K → ℝ := fun _ ↦ 100
    let σ₀ : ℝ := 1
    let δ : ℝ := 1 / 10
    let deltaTilde : ℝ := 1 / 10
    let γ : ℝ := 99 / 100
    ∃ hSeg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D,
      AnomalyLengthCombinedAssump A Q γ ∧
      ∀ γ' : ℝ, ¬ AnomalyLengthTrendAssump
        (diffAnomalyPartition D A hSeg.stop_sub_start_le_lag hSeg.lag_le_gap) (Q - 1) γ' := by
  intro n P D Q A μ σ₀ δ deltaTilde γ
  obtain ⟨hsup, hgap0, hgap1, htotA⟩ :=
    singleAnomaly_sup_and_gaps (m := n) (a := 460) (b := 540) (by omega) (by omega)
  have hSeg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D := by
    refine ⟨by norm_num [δ], by norm_num [deltaTilde], fun _ ↦ by norm_num [μ],
      by omega, ⟨37, rfl⟩, fun k ↦ ?_, fun k hk ↦ ?_, by rw [hsup]; dsimp [D]; omega,
      fun k hk ↦ ?_⟩
    · have hrp := log_1000_rpow_six_fifths_le
      have hdiv : σ₀ ^ 2 / μ k ^ 2 = (1 / 10000 : ℝ) := by norm_num [σ₀, μ]
      have hlen : (A.stop k - A.start k : ℝ) = 80 := by
        simp only [A, singleAnomalyPartition_stop, singleAnomalyPartition_start]; norm_num
      rw [hdiv, hlen]
      have hmul := mul_le_mul_of_nonneg_left hrp (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      dsimp [n, δ, deltaTilde] at hmul ⊢; linarith
    · rw [hsup]; rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; omega
      · obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
        rw [hgap1]; dsimp [n]; omega
    · rw [hsup]; rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; dsimp [D]; omega
      · obtain rfl : k = 1 := by change k ≤ 1 at hk; omega
        rw [hgap1]; dsimp [D, n]; omega
  refine ⟨hSeg, ⟨by norm_num [γ], by norm_num [γ], ?_⟩, fun γ' hTrend ↦ ?_⟩
  · rw [htotA, show (max (4 * (Q + 1)) 8 : ℝ) = 12 by norm_num [Q]]; norm_num [γ, n]
  · have htotD := hTrend.htotal
    have hγ1 := hTrend.hγ₁
    rw [diffAnomalyPartition_totalLength, htotA] at htotD
    norm_num [n, D, Q] at htotD; linarith

/-- Even when `(max 2 (Q + 1)) * D ≤ n` holds, `GridBandQAssump A Q B_grid Q_grid γ` on `A` does
not automatically imply `GridBandQAssump A_D (Q - 1) B_grid (Q_grid.image (· - 1)) γ` on the
differenced partition `A_D` (whose segment count doubles to `2 * A.K` on ambient length `n - D`):
at `n = 1000, P = 10, D = 100, Q = 1` with `A = (450, 460]`, `γ = 4 / 5`, `B_grid = {3}`, and
`Q_grid = {1}`, `SegmentLengthAssump`, `AnomalyLengthCombinedAssump`, `(max 2 (Q + 1)) * D ≤ n`,
and `GridBandQAssump` on `A` all hold, while `GridBandQAssump` fails on `A_D` for `B_grid = {3}`. -/
theorem counterexample_lemma1_gridBandQ_not_inherited :
    let n : ℕ := 1000
    let P : ℕ := 10
    let D : ℕ := 100
    let Q : ℕ := 1
    let A := singleAnomalyPartition n 450 460 (by omega) (by omega)
    let μ : Fin A.K → ℝ := fun _ ↦ 100
    let σ₀ : ℝ := 1
    let δ : ℝ := 1 / 10
    let deltaTilde : ℝ := 1 / 10
    let γ : ℝ := 4 / 5
    let B_grid : Finset ℕ := {3}
    let Q_grid : Finset ℕ := {1}
    ∃ hSeg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D,
      AnomalyLengthCombinedAssump A Q γ ∧
      (max 2 (Q + 1)) * D ≤ n ∧
      GridBandQAssump A Q B_grid Q_grid γ ∧
      ¬ GridBandQAssump
        (diffAnomalyPartition D A hSeg.stop_sub_start_le_lag hSeg.lag_le_gap)
        (Q - 1) B_grid (Q_grid.image (· - 1)) γ := by
  intro n P D Q A μ σ₀ δ deltaTilde γ B_grid Q_grid
  have hAK : A.K = 1 := rfl
  obtain ⟨hsup, hgap0, hgap1, htotA⟩ :=
    singleAnomaly_sup_and_gaps (m := n) (a := 450) (b := 460) (by omega) (by omega)
  have hSeg : SegmentLengthAssump A μ σ₀ δ deltaTilde P D := by
    refine ⟨by norm_num [δ], by norm_num [deltaTilde], fun _ ↦ by norm_num [μ],
      by omega, ⟨10, rfl⟩, fun k ↦ ?_, fun k hk ↦ ?_, by rw [hsup]; dsimp [D]; omega,
      fun k hk ↦ ?_⟩
    · have hrp := log_1000_rpow_six_fifths_le
      have hdiv : σ₀ ^ 2 / μ k ^ 2 = (1 / 10000 : ℝ) := by norm_num [σ₀, μ]
      have hlen : (A.stop k - A.start k : ℝ) = 10 := by
        simp only [A, singleAnomalyPartition_stop, singleAnomalyPartition_start]; norm_num
      rw [hdiv, hlen]
      have hmul := mul_le_mul_of_nonneg_left hrp (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      dsimp [n, δ, deltaTilde] at hmul ⊢; linarith
    · rw [hsup]; rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; omega
      · obtain rfl : k = 1 := by omega
        rw [hgap1]; dsimp [n]; omega
    · rw [hsup]; rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; dsimp [D]; omega
      · obtain rfl : k = 1 := by omega
        rw [hgap1]; dsimp [D, n]; omega
  refine ⟨hSeg, ⟨by norm_num [γ], by norm_num [γ], ?_⟩, by dsimp [Q, D, n]; omega, ?_, ?_⟩
  · rw [htotA, show (max (4 * (Q + 1)) 8 : ℝ) = 8 by norm_num [Q]]; norm_num [γ, n]
  · refine ⟨by simp [Q, Q_grid], 3, by simp [B_grid], by omega, ?_, ?_⟩
    · rw [htotA]; norm_num [Q, γ, n]
    · rw [htotA, hAK]; norm_num [Q, γ, n]
  · intro hGridD
    obtain ⟨B, hBmem, _, _, hcond⟩ := hGridD.hB_exists
    obtain rfl : B = 3 := Finset.mem_singleton.mp hBmem
    rw [diffAnomalyPartition_K, diffAnomalyPartition_totalLength, htotA, hAK] at hcond
    norm_num [Q, γ, n, D] at hcond

end DifferencedSequenceConditions

/-! ### 5. Lag-Scaling Bridge and Supremum Remainder Rate for Differenced Trend Recovery -/

section DiffToFullTrendBridge

/-- If the lag ratio `D / n` is allowed to vanish (e.g. `D = 1` for linear trend `Q = 1`), then
an `L²` bound `∑ i, (diffDesignMatrix n 1 1 *ᵥ β_D) i ^ 2 = σ₀ ^ 2 * Real.log n` on the
differenced trend does not control the full-series supremum error `‖X (0, β_D)‖_∞` at the
`SeasonalitySetting` rate `C₁₉ * √(Real.log n / n) * σ₀`: for every `C₁₉ > 0` and `σ₀ > 0`, for
all sufficiently large `n`, the last entry of `trendDesignMatrix n 1 *ᵥ Fin.cons 0 β_D` exceeds
`C₁₉ * √(Real.log n / n) * σ₀`, and simultaneously `C_tilde * σ₀ ^ 2 * Real.log n` exceeds
`C₁₉ * √(Real.log n / n) * σ₀`. -/
theorem counterexample_diff_to_full_trend_bridge_small_D {C₁₉ C_tilde σ₀ : ℝ}
    (_hC₁₉ : 0 < C₁₉) (hCt : 0 < C_tilde) (hσ₀ : 0 < σ₀) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ _hn : 2 ≤ n,
      let β_D : Fin 1 → ℝ := fun _ ↦ (n : ℝ) * Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) * σ₀
      ∑ i : Fin (n - 1), (diffDesignMatrix n 1 1 *ᵥ β_D) i ^ 2 = σ₀ ^ 2 * Real.log n ∧
      C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀ <
        |(trendDesignMatrix n 1 *ᵥ Fin.cons (0 : ℝ) β_D) ⟨n - 1, by omega⟩| ∧
      C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀ < C_tilde * σ₀ ^ 2 * Real.log n := by
  let N : ℕ := max 3 (max (Nat.ceil (C₁₉ + 1) + 1)
    (Nat.ceil ((C₁₉ / (C_tilde * σ₀)) ^ 2) + 3))
  refine ⟨N, fun n hnN ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnN
  refine ⟨by omega, ?_⟩
  intro β_D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hentry : ∀ i : Fin (n - 1),
        (diffDesignMatrix n 1 1 *ᵥ β_D) i =
          Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) * σ₀ := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, diffDesignMatrix_apply,
        Fin.val_zero, zero_add, pow_one, Nat.cast_one, β_D]
      field_simp [hn_pos.ne']
      ring
    simp_rw [hentry, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn1_pos.le),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1_pos.ne']
  · have hlast : (trendDesignMatrix n 1 *ᵥ Fin.cons (0 : ℝ) β_D) ⟨n - 1, by omega⟩ =
        (n : ℝ) * Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) * σ₀ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [trendDesignMatrix_apply, Fin.val_zero, pow_zero, Fin.cons_zero, mul_zero,
        zero_add, Fin.val_one, pow_one, Fin.cons_one]
      have htop : (((n - 1 : ℕ) : ℝ) + 1) / (n : ℝ) = 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n), div_self hn_pos.ne']
      rw [htop, one_mul]
    rw [hlast, abs_of_pos (by positivity)]
    have hsqrt_ge : Real.sqrt (Real.log n / (n : ℝ)) ≤
        Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_pos.le hn1_pos ?_)
      exact_mod_cast (Nat.sub_le n 1)
    have hn_gt_C : C₁₉ < (n : ℝ) := by
      have h1 : Nat.ceil (C₁₉ + 1) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN)
      have h2 : C₁₉ + 1 ≤ (Nat.ceil (C₁₉ + 1) : ℝ) := Nat.le_ceil _
      have h1R : (Nat.ceil (C₁₉ + 1) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hpos_sq : 0 < Real.sqrt (Real.log n / (n : ℝ)) * σ₀ := by positivity
    calc
      C₁₉ * Real.sqrt (Real.log n / (n : ℝ)) * σ₀
          < (n : ℝ) * (Real.sqrt (Real.log n / (n : ℝ)) * σ₀) := by nlinarith
      _ ≤ (n : ℝ) * (Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) * σ₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_ge hσ₀.le) hn_pos.le
      _ = (n : ℝ) * Real.sqrt (Real.log n / ((n - 1 : ℕ) : ℝ)) * σ₀ := by ring
  · have hn_gt_ratio : (C₁₉ / (C_tilde * σ₀)) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((C₁₉ / (C_tilde * σ₀)) ^ 2) + 3 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN)
      have h2 := Nat.le_ceil ((C₁₉ / (C_tilde * σ₀)) ^ 2)
      have h1R : (Nat.ceil ((C₁₉ / (C_tilde * σ₀)) ^ 2) : ℝ) + 3 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hsqrt_n : C₁₉ / (C_tilde * σ₀) < Real.sqrt (n : ℝ) :=
      lt_of_le_of_lt (Real.le_sqrt_of_sq_le le_rfl) (Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt_ratio)
    have hmul1 : C₁₉ < Real.sqrt (n : ℝ) * (C_tilde * σ₀) :=
      (div_lt_iff₀ (by positivity)).mp hsqrt_n
    have hsqrt_log_gt1 : 1 < Real.sqrt (Real.log (n : ℝ)) :=
      (Real.lt_sqrt zero_le_one).mpr (by simpa using hlog_gt1)
    have hdiv_sqrt : Real.sqrt (Real.log n / (n : ℝ)) =
        Real.sqrt (Real.log n) / Real.sqrt (n : ℝ) := Real.sqrt_div hlog_pos.le (n : ℝ)
    rw [hdiv_sqrt]
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [show C₁₉ * (Real.sqrt (Real.log n) / Real.sqrt (n : ℝ)) * σ₀ =
      (C₁₉ * Real.sqrt (Real.log n) * σ₀) / Real.sqrt (n : ℝ) by ring,
      div_lt_iff₀ hsn_pos]
    have hstep1 : C₁₉ * Real.sqrt (Real.log n) * σ₀ <
        (Real.sqrt (n : ℝ) * (C_tilde * σ₀)) * Real.sqrt (Real.log n) * σ₀ := by
      have hpos : 0 < Real.sqrt (Real.log n) * σ₀ := by positivity
      nlinarith
    have hstep2 : (Real.sqrt (n : ℝ) * (C_tilde * σ₀)) * Real.sqrt (Real.log n) * σ₀ <
        (Real.sqrt (n : ℝ) * (C_tilde * σ₀)) * (Real.sqrt (Real.log n) *
          Real.sqrt (Real.log n)) * σ₀ := by
      have hpos : 0 < Real.sqrt (n : ℝ) * C_tilde * σ₀ ^ 2 * Real.sqrt (Real.log n) := by positivity
      nlinarith
    rw [Real.mul_self_sqrt hlog_pos.le] at hstep2
    linarith

end DiffToFullTrendBridge

/-! ### 6. Minor Term Sign, Off-Diagonal Index, and Differenced Determinant Exponent -/

section MinorTermsAndEq27

/-- At 0-based `s = 1`, `i = 1`, `n = 10`, `B = 1`, `L = 2`, and `w` with `w 0 = 2, w 1 = 6`
(satisfying `w 0 < w 1` with separation `w 1 - w 0 = 4 ≥ B * L = 2` and `w 1 + L ≤ n`), the
diagonal minor term `mTerm (fSettingA 10) 1 1 (mkTree 1 w)` equals `-(2 / 5) < 0`, showing why
the minor-term lower bound applies to `|mTerm ...|` rather than the signed value. -/
theorem counterexample_lemma7_sign_s_eq_two :
    let n : ℕ := 10
    let B : ℕ := 1
    let L : ℕ := 2
    let w : ℕ → ℕ := fun k ↦ if k = 0 then 2 else 6
    (∀ k : Fin 1, (B : ℝ) * (L : ℝ) ≤ (w (k.1 + 1) : ℝ) - (w k.1 : ℝ)) ∧
    mTerm (fSettingA n) 1 1 (mkTree 1 w) = -(2 / 5 : ℝ) ∧
    mTerm (fSettingA n) 1 1 (mkTree 1 w) < (((B : ℝ) * (L : ℝ)) / (n : ℝ)) ^ (2 ^ 1) := by
  intro n B L w
  have hm : mTerm (fSettingA n) 1 1 (mkTree 1 w) = -(2 / 5 : ℝ) := by
    rw [mkTree_succ, mkTree_zero, mkTree_zero, mTerm_succ, mTerm_zero, mTerm_zero,
      mTerm_zero, mTerm_zero]
    simp only [fSettingA_def, n, w, ↓reduceIte]
    norm_num
  refine ⟨?_, hm, ?_⟩
  · intro k
    have hk0 : k.1 = 0 := by omega
    rw [hk0]
    norm_num [B, L, w]
  · rw [hm]
    norm_num [n, B, L]

/-- At 0-based `s = 0` and off-diagonal `i = 1 > s`, with `n = 10`, `B = 1`, `L = 3`, and `w 0 = 1`
(`1 ≤ w 0` and `w 0 + L ≤ n`), even after taking absolute values we have
`|mTerm (fSettingA 10) 0 1 (mkTree 0 w)| = 1 / 10 < 3 / 10 = (B * L / n) ^ (2 ^ 0)`, showing why
the minor-term lower bound is specialized to the diagonal index `i = s`. -/
theorem counterexample_lemma7_i_ne_s :
    let n : ℕ := 10
    let B : ℕ := 1
    let L : ℕ := 3
    let w : ℕ → ℕ := fun _ ↦ 1
    1 ≤ w 0 ∧ w 0 + L ≤ n ∧
    |mTerm (fSettingA n) 0 1 (mkTree 0 w)| = (1 / 10 : ℝ) ∧
    |mTerm (fSettingA n) 0 1 (mkTree 0 w)| < (((B : ℝ) * (L : ℝ)) / (n : ℝ)) ^ (2 ^ 0) := by
  intro n B L w
  have hm : |mTerm (fSettingA n) 0 1 (mkTree 0 w)| = (1 / 10 : ℝ) := by
    rw [mkTree_zero, mTerm_zero, fSettingA_def]
    norm_num [n, w]
  refine ⟨by decide, by decide, hm, ?_⟩
  rw [hm]
  norm_num [n, B, L]

/-- At 0-based `s = 1` (where `2 ^ 1 = 2` whereas `2 ^ (1 + 1) = 4`), the squared differenced
minor-term expression contains the factor `((D / n) ^ 2) ^ 2 = (D / n) ^ 4`: for any constants
`C_ss : ℝ` and `C_tilde3 > 0`, with `B = 4` and `L = n / 8`, whenever `D = 1` and `n` is
sufficiently large, the expression is strictly smaller than `C_tilde3 * (D / n) ^ 2`. -/
theorem counterexample_eq27_exponent_mismatch {C_tilde3 : ℝ} (hC3 : 0 < C_tilde3) (C_ss : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let D : ℕ := 1
      let B : ℕ := 4
      let L : ℕ := n / 8
      0 < L ∧ 2 < L ∧
      (((L - 2 : ℝ) ^ (2 ^ 1)) / ((L : ℝ) ^ (2 ^ 1))) *
        ((((D : ℝ) / (n : ℝ)) * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ (2 ^ 1) -
          C_ss * ((D : ℝ) / (n : ℝ)) ^ (2 ^ 1) * ((L : ℝ) / (n : ℝ))) ^ 2 <
        C_tilde3 * ((D : ℝ) / (n : ℝ)) ^ (2 ^ 1) := by
  let M : ℝ := (1 + |C_ss|) ^ 2
  let N : ℕ := max 32 (Nat.ceil (Real.sqrt (M / C_tilde3)) + 1)
  refine ⟨N, fun n hnN ↦ ?_⟩
  intro D B L
  have hn32 : 32 ≤ n := le_trans (le_max_left _ _) hnN
  have hL4 : 4 ≤ L := by dsimp [L]; omega
  refine ⟨by omega, by omega, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_le_n : (L : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_le_self n 8
  have hBL_le_n : (B : ℝ) * (L : ℝ) ≤ (n : ℝ) := by
    have : B * L ≤ n := by dsimp [B, L]; omega
    exact_mod_cast this
  have hratio_le1 : (((L - 2 : ℝ) ^ 2) / ((L : ℝ) ^ 2)) ≤ 1 := by
    have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    rw [div_le_one (by positivity)]
    nlinarith
  let δ : ℝ := (D : ℝ) / (n : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ, D]; positivity
  have hc_le1 : (B : ℝ) * (L : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hBL_le_n
  have hl_le1 : (L : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hL_le_n
  have habs_inner :
      |(δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2 - C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ))| ≤
        (1 + |C_ss|) * δ ^ 2 := by
    have htri := abs_sub ((δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2)
      (C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ)))
    have h1 : |(δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2| ≤ δ ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      have : ((B : ℝ) * (L : ℝ) / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hc_le1
      nlinarith [sq_nonneg δ]
    have h2 : |C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ))| ≤ |C_ss| * δ ^ 2 := by
      have hl_nn : 0 ≤ (L : ℝ) / (n : ℝ) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg hl_nn]
      exact (mul_le_mul_of_nonneg_left hl_le1 (by positivity)).trans_eq (mul_one _)
    linarith
  have habs_sq :
      ((δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2 - C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ))) ^ 2 ≤
        M * δ ^ 4 := by
    rw [← sq_abs]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs_inner 2
    simpa [M, mul_pow, ← pow_mul] using hpow
  have hprod_le :
      (((L - 2 : ℝ) ^ 2) / ((L : ℝ) ^ 2)) *
        ((δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2 - C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ))) ^ 2 ≤
      M * δ ^ 4 := by
    calc
      (((L - 2 : ℝ) ^ 2) / ((L : ℝ) ^ 2)) *
          ((δ * ((B : ℝ) * (L : ℝ) / (n : ℝ))) ^ 2 - C_ss * δ ^ 2 * ((L : ℝ) / (n : ℝ))) ^ 2
          ≤ 1 * (M * δ ^ 4) := mul_le_mul hratio_le1 habs_sq (sq_nonneg _) zero_le_one
      _ = M * δ ^ 4 := one_mul _
  have hδ2_lt : M * δ ^ 2 < C_tilde3 := by
    have hn_gt : Real.sqrt (M / C_tilde3) < (n : ℝ) := by
      have h1 : Nat.ceil (Real.sqrt (M / C_tilde3)) + 1 ≤ n :=
        le_trans (le_max_right _ _) hnN
      have h2 := Nat.le_ceil (Real.sqrt (M / C_tilde3))
      have h1R : (Nat.ceil (Real.sqrt (M / C_tilde3)) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast h1
      linarith
    have hsq_lt : M / C_tilde3 < (n : ℝ) ^ 2 := by
      have hM0 : 0 ≤ M / C_tilde3 := by dsimp [M]; positivity
      calc
        M / C_tilde3 = (Real.sqrt (M / C_tilde3)) ^ 2 := (Real.sq_sqrt hM0).symm
        _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hn_gt (Real.sqrt_nonneg _) (by decide)
    rw [div_lt_iff₀ hC3] at hsq_lt
    dsimp [δ, D]
    rw [Nat.cast_one, div_pow, one_pow, mul_one_div, div_lt_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  have hlt_final : M * δ ^ 4 < C_tilde3 * δ ^ 2 := by
    rw [show M * δ ^ 4 = (M * δ ^ 2) * δ ^ 2 by ring]
    exact mul_lt_mul_of_pos_right hδ2_lt (sq_pos_of_pos hδ_pos)
  dsimp only [δ] at hprod_le hlt_final
  simpa only [pow_one] using lt_of_le_of_lt hprod_le hlt_final

end MinorTermsAndEq27

/-! ### 7. Nonnegativity Hypothesis `0 ≤ x` in the Standard Normal CDF Lower Bound -/

section BoundPhiNegative

private lemma exp_neg_sub_cubic_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2)
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (-(Real.exp (-s) - (1 - s))) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + s) s := by
      have hp := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2)
      exact hp.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hg₁_anti : Antitone g₁ := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hg₁_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hg₁_deriv s).deriv]
    linarith [Real.add_one_le_exp (-s)]
  let g₂ : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hg₂_deriv : ∀ s : ℝ, HasDerivAt g₂ (-g₁ s) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (-1 + s - s ^ 2 / 2) s := by
      have hp := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
      exact hp.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp [g₁]; ring)
  have hg₂_mono : MonotoneOn g₂ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg₂_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₂_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hg₂_deriv s).deriv]
    have hg1_le : g₁ s ≤ g₁ 0 := hg₁_anti (le_of_lt hs)
    have hg1_0 : g₁ 0 = 0 := by simp [g₁]
    linarith
  have h0 : g₂ 0 ≤ g₂ u := hg₂_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hg2_0 : g₂ 0 = 0 := by simp [g₂]
  linarith [show g₂ u = Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) from rfl]

/-- Without the lower bound `0 ≤ x` on the argument, the point `x = -1` satisfies `x ≤ 1` yet
strictly reverses the linear lower bound
`1 / 2 + 5 / (6 * Real.sqrt (2 * Real.pi)) * x ≤ cdf (gaussianReal 0 1) x`. -/
theorem counterexample_lemma22_negative_x :
    (-1 : ℝ) ≤ 1 ∧
      cdf (gaussianReal 0 1) (-1) <
        1 / 2 + 5 / (6 * Real.sqrt (2 * Real.pi)) * (-1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hc0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).continuousAt
  have hint_cdf : cdf (gaussianReal 0 1) 1 - 1 / 2 = ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t := by
    rw [← hc0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
      (hcont_pdf.intervalIntegrable 0 1)).symm
  let p : ℝ → ℝ :=
    fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2 + (5 / 48 : ℝ) * t ^ 4)
  have hcont_p : Continuous p := by dsimp [p]; fun_prop
  have hp_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hinv_nn
    have hcub := exp_neg_sub_cubic_nonneg (u := t ^ 2 / 2) (by positivity)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hrem : (5 / 48 : ℝ) * t ^ 4 ≤ (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 := by
      have hid : (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 - (5 / 48 : ℝ) * t ^ 4 =
          t ^ 4 * (1 - t ^ 2) / 48 := by ring
      have hpos : 0 ≤ t ^ 4 * (1 - t ^ 2) / 48 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
      linarith
    linarith
  have hmono : (∫ t in (0 : ℝ)..1, p t) ≤ ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_p.intervalIntegrable 0 1)
      (hcont_pdf.intervalIntegrable 0 1) hp_le
  let P_antideriv : ℝ → ℝ :=
    fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (t - t ^ 3 / 6 + (1 / 48 : ℝ) * t ^ 5)
  have hderivP : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P_antideriv (p t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + (1 / 48 : ℝ) * s ^ 5)
        (1 - t ^ 2 / 2 + (5 / 48 : ℝ) * t ^ 4) t := by
      have hp := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 48 : ℝ)))
      exact hp.congr_deriv (by ring)
    exact h1.const_mul _
  have hp_val : (∫ t in (0 : ℝ)..1, p t) = P_antideriv 1 - P_antideriv 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderivP (hcont_p.intervalIntegrable 0 1)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hinv_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr hsqrt_pos
  have hdiff_gt : 5 / (6 * Real.sqrt (2 * Real.pi)) < P_antideriv 1 - P_antideriv 0 := by
    dsimp only [P_antideriv]
    rw [show 5 / (6 * Real.sqrt (2 * Real.pi)) = (Real.sqrt (2 * Real.pi))⁻¹ * (5 / 6) by ring]
    have : (5 / 6 : ℝ) < (1 - 1 ^ 3 / 6 + (1 / 48 : ℝ) * 1 ^ 5) -
        (0 - 0 ^ 3 / 6 + (1 / 48 : ℝ) * 0 ^ 5) := by norm_num
    nlinarith
  linarith

end BoundPhiNegative

end Papers.arxiv_2508_21128
