module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.BBGN
public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.EuclideanCube
public import Papers.arxiv_2510_20288.EuclideanGrid
public import Papers.arxiv_2510_20288.EuclideanLowerBound
public import Papers.arxiv_2510_20288.RandomSubtree
public import Papers.arxiv_2510_20288.SpecialHST

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_20288.BBGNState

/-!
# Euclidean Smoothed Competitive Ratio Main Theorem (`arXiv:2510.20288`, Section 5)

Completes Section 5 of `arXiv:2510.20288` (*Smoothed Analysis of Online Metric Matching with a
Single Sample: Beyond Metric Distortion*):

* Constructs the two Euclidean algorithms `algEucRS` and `algEucBBGN` on `[0, 1]^d` by lifting
  `rsAlg` and `bbgnAlg` along the dyadic hierarchical grid (`EuclideanGrid.lean`), and proves
  **Lemma `lem:euc-alg`** (`euc_alg_rs`, `euc_alg_bbgn`, `euc_alg_cost`, `main.tex` lines
  758–778).
* Combines **Lemma `lem:stochastic-to-semi`**, **Lemma `lem:euc-alg`**, and **Lemma
  `lem:lb-smooth`** to prove **Theorem `thm:cp-euc`** (`main_theorem_euc`, `main.tex` lines
  728–748), invariant under any unknown correspondence `τ : Equiv.Perm (Fin n)` between samples
  and distributions, together with concrete non-degenerate joint non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2510_20288.algEucRS`, `algEucBBGN`: Euclidean `RS` and `BBGN` algorithms.
* `Papers.arxiv_2510_20288.sampleAlgEucRS`, `sampleAlgEucBBGN`: single-sample Euclidean
  algorithms for adversarial servers.

## Main results

* `Papers.arxiv_2510_20288.euc_alg_cost`: **Lemma `lem:euc-alg`**.
* `Papers.arxiv_2510_20288.main_theorem_euc`: **Theorem `thm:cp-euc`** (Main Theorem).
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Euclidean `RS` and `BBGN` Algorithms and Lemma `lem:euc-alg` (`main.tex` lines 758–778) -/

section EuclideanAlgs

/-- Euclidean Random-Subtree (`RS`) online matching algorithm `\calA_{\RS}` on `[0, 1]^d`
obtained by lifting `rsAlg` along the dyadic hierarchical grid of height `rsSpecialHeight d n`. -/
noncomputable def algEucRS (d n : ℕ) : OnlineMatchingAlg (EuclideanSpace ℝ (Fin d)) n :=
  liftOnlineAlg (dyadicLeaf d (rsSpecialHeight d n))
    (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (α := 2) (hα := by norm_num) n)

/-- Euclidean `BBGN` online matching algorithm `\calA_{\BBGN}` on `[0, 1]^d` obtained by lifting
`bbgnAlg` along the dyadic hierarchical grid of height `bbgnSpecialHeight d n`. -/
noncomputable def algEucBBGN (d n : ℕ) : OnlineMatchingAlg (EuclideanSpace ℝ (Fin d)) n :=
  liftOnlineAlg (dyadicLeaf d (bbgnSpecialHeight d n))
    (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (α := 2) (hα := by norm_num) n)

theorem serverPermInvariant_algEucRS (d n : ℕ) : ServerPermInvariant (algEucRS d n) :=
  serverPermInvariant_liftOnlineAlg _ _ fun S' R' τ ↦ rsAlg_run_comp_perm n S' R' τ

theorem serverPermInvariant_algEucBBGN (d n : ℕ) : ServerPermInvariant (algEucBBGN d n) :=
  serverPermInvariant_liftOnlineAlg _ _ fun S' R' τ ↦ bbgnAlg_run_comp_perm S' R' τ

private lemma sqrt_mul_self_eq_rpow_three_halves {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt d * (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num,
    Real.rpow_add hd_pos, Real.rpow_one]

private lemma one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  calc
    (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn)

/-- **Lemma `lem:euc-alg`** (`RS`, `d = 1`): `cost(algEucRS 1 n; D, D) ≤ 56 * √n`. -/
theorem euc_alg_rs_d1 {n : ℕ} (hn : 1 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube 1) = 1) :
    expAlgCostBoth (algEucRS 1 n) (Measure.pi D) ≤ 56 * Real.sqrt n := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf 1 (rsSpecialHeight 1 n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (rsAlg (Δ := 2 ^ 1) (h := rsSpecialHeight 1 n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_rs_special_hst_d1 (n := n) (fun i ↦ (D i).map (dyadicLeaf 1 _))
  have hdisc : (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight 1 n : ℤ)) ≤ 2 * Real.sqrt n := by
    rw [rsSpecialHeight_of_ne_two (by norm_num), ← bbgnSpecialHeight_eq]
    have hb := n_mul_two_zpow_neg_bbgnSpecialHeight_le (d := 1) (n := n) (by norm_num) hn
    simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero] at hb
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    linarith
  have hsq1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  rw [hsq1, one_mul] at hbase
  linarith

/-- **Lemma `lem:euc-alg`** (`RS`, `d = 2`):
`cost(algEucRS 2 n; D, D) ≤ 7504 * n^(1 - 1 / (2 log_2(25/12)))`. -/
theorem euc_alg_rs_d2 {n : ℕ} (hn : 1 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube 2) = 1) :
    expAlgCostBoth (algEucRS 2 n) (Measure.pi D) ≤
      7504 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf 2 (rsSpecialHeight 2 n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (rsAlg (Δ := 2 ^ 2) (h := rsSpecialHeight 2 n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_rs_special_hst_d2 hn (fun i ↦ (D i).map (dyadicLeaf 2 _))
  have hdisc := n_mul_two_zpow_neg_rsSpecialHeight_d2_le hn
  have hsum : expAlgCostBoth (rsAlg (Δ := 2 ^ 2) (h := rsSpecialHeight 2 n) (hα := by norm_num) n)
        (Measure.pi fun i ↦ (D i).map (dyadicLeaf 2 (rsSpecialHeight 2 n))) / 4 +
        (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight 2 n : ℤ)) ≤
      3752 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
    linarith
  have hsq2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by simp
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  calc
    expAlgCostBoth (liftOnlineAlg (dyadicLeaf 2 (rsSpecialHeight 2 n))
        (rsAlg (Δ := 2 ^ 2) (h := rsSpecialHeight 2 n) (hα := by norm_num) n)) (Measure.pi D)
      ≤ Real.sqrt ((2 : ℕ) : ℝ) *
          (3752 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) :=
        hbase.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
    _ ≤ 2 * (3752 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) :=
        mul_le_mul_of_nonneg_right hsq2 (by positivity)
    _ = 7504 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by ring

/-- **Lemma `lem:euc-alg`** (`RS`, `d ≥ 3`):
`cost(algEucRS d n; D, D) ≤ 818 * d^(3/2) * n^(1 - 1/d)`. -/
theorem euc_alg_rs_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (algEucRS d n) (Measure.pi D) ≤
      818 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf d (rsSpecialHeight d n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_rs_special_hst_ge3 hd hn (fun i ↦ (D i).map (dyadicLeaf d _))
  have hdisc : (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight d n : ℤ)) ≤
      2 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [rsSpecialHeight_of_ne_two (by omega), ← bbgnSpecialHeight_eq]
    have hb := n_mul_two_zpow_neg_bbgnSpecialHeight_le (d := d) (n := n) (by omega) hn
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hnn : 0 ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
    nlinarith
  have hsum : expAlgCostBoth (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (hα := by norm_num) n)
        (Measure.pi fun i ↦ (D i).map (dyadicLeaf d (rsSpecialHeight d n))) / 4 +
        (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight d n : ℤ)) ≤
      818 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    linarith
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  calc
    expAlgCostBoth (liftOnlineAlg (dyadicLeaf d (rsSpecialHeight d n))
        (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (hα := by norm_num) n)) (Measure.pi D)
      ≤ Real.sqrt d * (818 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :=
        hbase.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
    _ = 818 * (Real.sqrt d * (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
    _ = 818 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [sqrt_mul_self_eq_rpow_three_halves (by omega)]

/-- **Lemma `lem:euc-alg`** (`RS`, unified across all `d ≥ 1`, `n ≥ 1`):
explicit constant `7504`. -/
theorem euc_alg_rs {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (algEucRS d n) (Measure.pi D) ≤
      7504 *
        (if d = 1 then Real.sqrt n
         else if d = 2 then (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  by_cases hd1 : d = 1
  · subst hd1; simp only [↓reduceIte]
    have h := euc_alg_rs_d1 hn D hsupp
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    linarith
  · by_cases hd2 : d = 2
    · subst hd2; simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact euc_alg_rs_d2 hn D hsupp
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      have h := euc_alg_rs_ge3 hd3 hn D hsupp
      have hnn : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
      linarith

/-- **Lemma `lem:euc-alg`** (`BBGN`, `d = 1`):
`cost(algEucBBGN 1 n; D, D) ≤ 26 * √n * log_2 n`. -/
theorem euc_alg_bbgn_d1 {n : ℕ} (hn : 2 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube 1) = 1) :
    expAlgCostBoth (algEucBBGN 1 n) (Measure.pi D) ≤
      26 * Real.sqrt n * Real.logb 2 n := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf 1 (bbgnSpecialHeight 1 n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (bbgnAlg (Δ := 2 ^ 1) (h := bbgnSpecialHeight 1 n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_bbgn_special_hst_d1 hn (fun i ↦ (D i).map (dyadicLeaf 1 _))
  have hdisc : (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight 1 n : ℤ)) ≤
      2 * Real.sqrt n * Real.logb 2 n := by
    have hb := n_mul_two_zpow_neg_bbgnSpecialHeight_le (d := 1) (n := n) (by norm_num) (by omega)
    simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero] at hb
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog := one_le_logb_two hn
    have hmul : (1 : ℝ) ≤ Real.sqrt n * Real.logb 2 n := one_le_mul_of_one_le_of_one_le h1 hlog
    linarith
  have hsq1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  rw [hsq1, one_mul] at hbase
  linarith

/-- **Lemma `lem:euc-alg`** (`BBGN`, `d = 2`):
`cost(algEucBBGN 2 n; D, D) ≤ 13 * √n * (log_2 n)^2`. -/
theorem euc_alg_bbgn_d2 {n : ℕ} (hn : 2 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube 2) = 1) :
    expAlgCostBoth (algEucBBGN 2 n) (Measure.pi D) ≤
      13 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf 2 (bbgnSpecialHeight 2 n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (bbgnAlg (Δ := 2 ^ 2) (h := bbgnSpecialHeight 2 n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_bbgn_special_hst_d2 hn (fun i ↦ (D i).map (dyadicLeaf 2 _))
  have hdisc : (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight 2 n : ℤ)) ≤
      2 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
    have hb := n_mul_two_zpow_neg_bbgnSpecialHeight_le (d := 2) (n := n) (by norm_num) (by omega)
    have hsq : (n : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]; congr 1; norm_num
    rw [hsq] at hb
    have hlog := one_le_logb_two hn
    have hlog2 : (1 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    nlinarith
  have hsum :
      expAlgCostBoth (bbgnAlg (Δ := 2 ^ 2) (h := bbgnSpecialHeight 2 n) (hα := by norm_num) n)
        (Measure.pi fun i ↦ (D i).map (dyadicLeaf 2 (bbgnSpecialHeight 2 n))) / 4 +
        (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight 2 n : ℤ)) ≤
      (25 / 4 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
    linarith
  have hsq2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by simp
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  calc
    expAlgCostBoth (liftOnlineAlg (dyadicLeaf 2 (bbgnSpecialHeight 2 n))
        (bbgnAlg (Δ := 2 ^ 2) (h := bbgnSpecialHeight 2 n) (hα := by norm_num) n)) (Measure.pi D)
      ≤ Real.sqrt ((2 : ℕ) : ℝ) * ((25 / 4 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2) :=
        hbase.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
    _ ≤ 2 * ((25 / 4 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2) :=
        mul_le_mul_of_nonneg_right hsq2 (by positivity)
    _ ≤ 13 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt n * (Real.logb 2 n) ^ 2 := by positivity
        nlinarith

/-- **Lemma `lem:euc-alg`** (`BBGN`, `d ≥ 3`):
`cost(algEucBBGN d n; D, D) ≤ 147 * d^(3/2) * n^(1 - 1/d)`. -/
theorem euc_alg_bbgn_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (algEucBBGN d n) (Measure.pi D) ≤
      147 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have : ∀ i, IsProbabilityMeasure ((D i).map (dyadicLeaf d (bbgnSpecialHeight d n))) := fun i ↦
    isProbabilityMeasure_map_dyadicLeaf (D i)
  have hbase := expAlgCostBoth_liftOnlineAlg_le
    (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (α := 2) (hα := by norm_num) n) D hsupp
  have hst := cost_bbgn_special_hst_ge3 hd hn (fun i ↦ (D i).map (dyadicLeaf d _))
  have hdisc : (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℤ)) ≤
      2 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hb := n_mul_two_zpow_neg_bbgnSpecialHeight_le (d := d) (n := n) (by omega) hn
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hnn : 0 ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
    nlinarith
  have hsum : expAlgCostBoth
        (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (hα := by norm_num) n)
        (Measure.pi fun i ↦ (D i).map (dyadicLeaf d (bbgnSpecialHeight d n))) / 4 +
        (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℤ)) ≤
      147 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    linarith
  change expAlgCostBoth (liftOnlineAlg _ _) (Measure.pi D) ≤ _
  calc
    expAlgCostBoth (liftOnlineAlg (dyadicLeaf d (bbgnSpecialHeight d n))
        (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (hα := by norm_num) n)) (Measure.pi D)
      ≤ Real.sqrt d * (147 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :=
        hbase.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))
    _ = 147 * (Real.sqrt d * (d : ℝ)) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
    _ = 147 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [sqrt_mul_self_eq_rpow_three_halves (by omega)]

/-- **Lemma `lem:euc-alg`** (`BBGN`, unified across all `d ≥ 1`, `n ≥ 2`):
explicit constant `147`. -/
theorem euc_alg_bbgn {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (algEucBBGN d n) (Measure.pi D) ≤
      147 *
        (if d = 1 then Real.sqrt n * Real.logb 2 n
         else if d = 2 then Real.sqrt n * (Real.logb 2 n) ^ 2
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  have hlog := one_le_logb_two hn
  by_cases hd1 : d = 1
  · subst hd1; simp only [↓reduceIte]
    have h := euc_alg_bbgn_d1 hn D hsupp
    have hnn : 0 ≤ Real.sqrt n * Real.logb 2 n := by positivity
    linarith
  · by_cases hd2 : d = 2
    · subst hd2; simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      have h := euc_alg_bbgn_d2 hn D hsupp
      have hnn : 0 ≤ Real.sqrt n * (Real.logb 2 n) ^ 2 := by positivity
      linarith
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      simpa only [mul_assoc] using euc_alg_bbgn_ge3 hd3 (by omega) D hsupp

/-- **Lemma `lem:euc-alg`** (`main.tex` lines 758–778):
combined expected-cost upper bounds for `algEucRS` and `algEucBBGN` on `[0, 1]^d`. -/
theorem euc_alg_cost {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    expAlgCostBoth (algEucRS d n) (Measure.pi D) ≤
      7504 *
        (if d = 1 then Real.sqrt n
         else if d = 2 then (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) ∧
    expAlgCostBoth (algEucBBGN d n) (Measure.pi D) ≤
      147 *
        (if d = 1 then Real.sqrt n * Real.logb 2 n
         else if d = 2 then Real.sqrt n * (Real.logb 2 n) ^ 2
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) :=
  ⟨euc_alg_rs hd (by omega) D hsupp, euc_alg_bbgn hd hn D hsupp⟩

end EuclideanAlgs

/-! ### Main Theorem (`thm:cp-euc`, `main.tex` lines 728–748) -/

section MainTheorem

/-- Single-sample Euclidean `RS` online matching algorithm for adversarial servers `S`,
requiring no knowledge of the correspondence between samples and distributions. -/
noncomputable def sampleAlgEucRS (d n : ℕ) :
    SampleOnlineMatchingAlg (EuclideanSpace ℝ (Fin d)) n :=
  sampleReduceAlg (algEucRS d n)

/-- Single-sample Euclidean `BBGN` online matching algorithm for adversarial servers `S`,
requiring no knowledge of the correspondence between samples and distributions. -/
noncomputable def sampleAlgEucBBGN (d n : ℕ) :
    SampleOnlineMatchingAlg (EuclideanSpace ℝ (Fin d)) n :=
  sampleReduceAlg (algEucBBGN d n)

/-- Under any `σ`-smooth product distribution (`d ≥ 1`, `n ≥ 1`), the expected offline optimal
matching cost is strictly positive for every server tuple `S`. -/
theorem expOptCost_pos_of_smooth {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d)) :
    0 < expOptCost S (Measure.pi D) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlb := opt_lb_smooth_near_neigh hd hn S D hsm
  have hpos : 0 < (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    positivity
  linarith

private lemma sampleAlgEucRS_add_bound {d n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1)
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS d n) S (Measure.pi D) τ ≤
      expOptCost S (Measure.pi D) + expAlgCostBoth (algEucRS d n) (Measure.pi D) :=
  stochastic_to_semi (algEucRS d n) (serverPermInvariant_algEucRS d n) S (Measure.pi D)
    (integrable_optCost_of_unitCube S D hsupp)
    (fun sample ↦ integrable_algCost_liftOnlineAlg _ sample D hsupp)
    (integrable_expAlgCost_liftOnlineAlg _ D hsupp)
    (fun sample ↦ integrable_algCost_sampleReduceAlg_liftOnlineAlg _ S sample D hsupp)
    (fun τ' ↦ integrable_expAlgCost_sampleReduceAlg_liftOnlineAlg _ S D hsupp τ') τ

private lemma sampleAlgEucBBGN_add_bound {d n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1)
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucBBGN d n) S (Measure.pi D) τ ≤
      expOptCost S (Measure.pi D) + expAlgCostBoth (algEucBBGN d n) (Measure.pi D) :=
  stochastic_to_semi (algEucBBGN d n) (serverPermInvariant_algEucBBGN d n) S (Measure.pi D)
    (integrable_optCost_of_unitCube S D hsupp)
    (fun sample ↦ integrable_algCost_liftOnlineAlg _ sample D hsupp)
    (integrable_expAlgCost_liftOnlineAlg _ D hsupp)
    (fun sample ↦ integrable_algCost_sampleReduceAlg_liftOnlineAlg _ S sample D hsupp)
    (fun τ' ↦ integrable_expAlgCost_sampleReduceAlg_liftOnlineAlg _ S D hsupp τ') τ

private lemma one_le_rpow_neg_inv {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) ≤ σ ^ (-((1 : ℝ) / (d : ℝ))) := by
  rw [Real.rpow_neg hσ_pos.le]
  refine one_le_inv₀ (Real.rpow_pos_of_pos hσ_pos _) |>.2 ?_
  exact Real.rpow_le_one hσ_pos.le hσ_le (by positivity)

private lemma half_sub_inv_two_logb_pos :
    (0 : ℝ) < (1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)) := by
  have hlog : (1 : ℝ) < Real.logb 2 ((25 : ℝ) / 12) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ < Real.logb 2 ((25 : ℝ) / 12) :=
        Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have h1 : 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)) < (1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- **Theorem `thm:cp-euc`** (`RS`, `d = 1`): competitive ratio `≤ 16129 * σ⁻¹`. -/
theorem main_theorem_euc_rs_d1 {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS 1 n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      16129 * σ⁻¹ := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hsupp : ∀ i, D i (unitCube 1) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by norm_num) hn S D hsm
  have hadd := sampleAlgEucRS_add_bound S D hsupp τ
  have hub := euc_alg_rs_d1 hn D hsupp
  have hlb := opt_lb_smooth_d1 hn S D hsm
  have h1_le : (1 : ℝ) ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).2 hσ_le
  rw [div_le_iff₀ hopt_pos]
  have hmul : 16128 * σ⁻¹ * expOptCost S (Measure.pi D) ≥ 56 * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 16128 * σ⁻¹)
    have hrhs : 16128 * σ⁻¹ * ((1 / 288 : ℝ) * σ * Real.sqrt n) = 56 * Real.sqrt n := by
      field_simp [hσ_pos.ne']
      ring
    linarith
  nlinarith

/-- **Theorem `thm:cp-euc`** (`RS`, `d = 2`):
competitive ratio `≤ 60033 * σ^(-1/2) * n^(1/2 - 1 / (2 log_2(25/12)))`. -/
theorem main_theorem_euc_rs_d2 {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 2))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS 2 n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      60033 * σ ^ (-((1 : ℝ) / 2)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsupp : ∀ i, D i (unitCube 2) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by norm_num) hn S D hsm
  have hadd := sampleAlgEucRS_add_bound S D hsupp τ
  have hub := euc_alg_rs_d2 hn D hsupp
  have hlb := opt_lb_smooth_near_neigh (d := 2) (by norm_num) hn S D hsm
  have hσ_ge1 : (1 : ℝ) ≤ σ ^ (-((1 : ℝ) / 2)) := by
    simpa using one_le_rpow_neg_inv hσ_pos hσ_le (d := 2) (by norm_num)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
    Real.one_le_rpow (by exact_mod_cast hn) half_sub_inv_two_logb_pos.le
  have hprod_ge1 : (1 : ℝ) ≤ σ ^ (-((1 : ℝ) / 2)) *
      (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
    one_le_mul_of_one_le_of_one_le hσ_ge1 hn_ge1
  have hmul : 60032 * σ ^ (-((1 : ℝ) / 2)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) *
        expOptCost S (Measure.pi D) ≥
      7504 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
    have h := mul_le_mul_of_nonneg_left hlb (by positivity :
      0 ≤ 60032 * σ ^ (-((1 : ℝ) / 2)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))))
    have hσ_cancel : σ ^ (-((1 : ℝ) / 2)) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hσ_pos, Nat.cast_ofNat, neg_add_cancel, Real.rpow_zero]
    have hn_combine :
        (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) *
          (n : ℝ) ^ (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) =
        (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; norm_num; ring
    have hrhs : 60032 * σ ^ (-((1 : ℝ) / 2)) *
          (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) *
          ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) *
            (n : ℝ) ^ (1 - (1 : ℝ) / ((2 : ℕ) : ℝ))) =
        7504 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
      calc
        _ = 7504 * (σ ^ (-((1 : ℝ) / 2)) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) *
              ((n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) *
                (n : ℝ) ^ (1 - (1 : ℝ) / ((2 : ℕ) : ℝ))) := by ring
        _ = 7504 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
            rw [hσ_cancel, hn_combine, mul_one]
    linarith
  rw [div_le_iff₀ hopt_pos]
  nlinarith

/-- **Theorem `thm:cp-euc`** (`RS`, `d ≥ 3`):
competitive ratio `≤ 6545 * d^(3/2) * σ^(-1/d)`. -/
theorem main_theorem_euc_rs_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      6545 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hsupp : ∀ i, D i (unitCube d) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by omega) hn S D hsm
  have hadd := sampleAlgEucRS_add_bound S D hsupp τ
  have hub := euc_alg_rs_ge3 hd hn D hsupp
  have hlb := opt_lb_smooth_near_neigh (by omega) hn S D hsm
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
  have hσ_ge1 := one_le_rpow_neg_inv hσ_pos hσ_le (d := d) (by omega)
  have hprod_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hσ_ge1
  have hmul : 6544 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) *
        expOptCost S (Measure.pi D) ≥
      818 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlb
      (by positivity : 0 ≤ 6544 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))))
    have hσ_cancel : σ ^ (-((1 : ℝ) / (d : ℝ))) * σ ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hσ_pos, neg_add_cancel, Real.rpow_zero]
    have hrhs : 6544 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) *
          ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) =
        818 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      calc
        _ = 818 * (d : ℝ) ^ ((3 : ℝ) / 2) *
              (σ ^ (-((1 : ℝ) / (d : ℝ))) * σ ^ ((1 : ℝ) / (d : ℝ))) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
        _ = 818 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            rw [hσ_cancel, mul_one]
    linarith
  rw [div_le_iff₀ hopt_pos]
  nlinarith

/-- **Theorem `thm:cp-euc`** (`RS`, unified across all `d ≥ 1`, `n ≥ 1`):
explicit constant `60033`. -/
theorem main_theorem_euc_rs {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      60033 *
        (if d = 1 then σ⁻¹
         else if d = 2 then σ ^ (-((1 : ℝ) / 2)) *
           (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ)))) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  by_cases hd1 : d = 1
  · subst hd1; simp only [↓reduceIte]
    have h := main_theorem_euc_rs_d1 hn S D hsm τ
    have hnn : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ_pos.le
    linarith
  · by_cases hd2 : d = 2
    · subst hd2; simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      simpa only [mul_assoc] using main_theorem_euc_rs_d2 hn S D hsm τ
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      have h := main_theorem_euc_rs_ge3 hd3 hn S D hsm τ
      have hnn : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) := by positivity
      linarith

/-- **Theorem `thm:cp-euc`** (`BBGN`, `d = 1`):
competitive ratio `≤ 7489 * σ⁻¹ * log_2 n`. -/
theorem main_theorem_euc_bbgn_d1 {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucBBGN 1 n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      7489 * σ⁻¹ * Real.logb 2 n := by
  have hσ_pos : 0 < σ := (hsm ⟨0, by omega⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, by omega⟩).le_one
  have hsupp : ∀ i, D i (unitCube 1) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by norm_num) (by omega) S D hsm
  have hadd := sampleAlgEucBBGN_add_bound S D hsupp τ
  have hub := euc_alg_bbgn_d1 hn D hsupp
  have hlb := opt_lb_smooth_d1 (by omega) S D hsm
  have h1_le : (1 : ℝ) ≤ σ⁻¹ := (one_le_inv₀ hσ_pos).2 hσ_le
  have hlog := one_le_logb_two hn
  have hprod_ge1 : (1 : ℝ) ≤ σ⁻¹ * Real.logb 2 n := one_le_mul_of_one_le_of_one_le h1_le hlog
  have hmul : 7488 * σ⁻¹ * Real.logb 2 n * expOptCost S (Measure.pi D) ≥
      26 * Real.sqrt n * Real.logb 2 n := by
    have h := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 7488 * σ⁻¹ * Real.logb 2 n)
    have hrhs : 7488 * σ⁻¹ * Real.logb 2 n * ((1 / 288 : ℝ) * σ * Real.sqrt n) =
        26 * Real.sqrt n * Real.logb 2 n := by
      field_simp [hσ_pos.ne']
      ring
    linarith
  rw [div_le_iff₀ hopt_pos]
  nlinarith

/-- **Theorem `thm:cp-euc`** (`BBGN`, `d = 2`):
competitive ratio `≤ 105 * σ^(-1/2) * (log_2 n)^2`. -/
theorem main_theorem_euc_bbgn_d2 {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 2))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 2)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 2))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucBBGN 2 n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      105 * σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2 := by
  have hσ_pos : 0 < σ := (hsm ⟨0, by omega⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, by omega⟩).le_one
  have hsupp : ∀ i, D i (unitCube 2) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by norm_num) (by omega) S D hsm
  have hadd := sampleAlgEucBBGN_add_bound S D hsupp τ
  have hub := euc_alg_bbgn_d2 hn D hsupp
  have hlb := opt_lb_smooth_near_neigh (d := 2) (by norm_num) (by omega) S D hsm
  have hsq : (n : ℝ) ^ (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  rw [hsq] at hlb
  have hσ_ge1 : (1 : ℝ) ≤ σ ^ (-((1 : ℝ) / 2)) := by
    simpa using one_le_rpow_neg_inv hσ_pos hσ_le (d := 2) (by norm_num)
  have hlog := one_le_logb_two hn
  have hlog2 : (1 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
  have hprod_ge1 : (1 : ℝ) ≤ σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hσ_ge1 hlog2
  have hmul : 104 * σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2 * expOptCost S (Measure.pi D) ≥
      13 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlb
      (by positivity : 0 ≤ 104 * σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2)
    have hσ_cancel : σ ^ (-((1 : ℝ) / 2)) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hσ_pos, Nat.cast_ofNat, neg_add_cancel, Real.rpow_zero]
    have hrhs : 104 * σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2 *
          ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) * Real.sqrt n) =
        13 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
      calc
        _ = 13 * (σ ^ (-((1 : ℝ) / 2)) * σ ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) *
              Real.sqrt n * (Real.logb 2 n) ^ 2 := by ring
        _ = 13 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by rw [hσ_cancel, mul_one]
    linarith
  rw [div_le_iff₀ hopt_pos]
  nlinarith

/-- **Theorem `thm:cp-euc`** (`BBGN`, `d ≥ 3`):
competitive ratio `≤ 1177 * d^(3/2) * σ^(-1/d)`. -/
theorem main_theorem_euc_bbgn_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucBBGN d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      1177 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hsupp : ∀ i, D i (unitCube d) = 1 := fun i ↦ isSmooth_measure_unitCube (hsm i)
  have hopt_pos := expOptCost_pos_of_smooth (by omega) hn S D hsm
  have hadd := sampleAlgEucBBGN_add_bound S D hsupp τ
  have hub := euc_alg_bbgn_ge3 hd hn D hsupp
  have hlb := opt_lb_smooth_near_neigh (by omega) hn S D hsm
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d)) (by norm_num)
  have hσ_ge1 := one_le_rpow_neg_inv hσ_pos hσ_le (d := d) (by omega)
  have hprod_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hσ_ge1
  have hmul : 1176 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) *
        expOptCost S (Measure.pi D) ≥
      147 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlb
      (by positivity : 0 ≤ 1176 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))))
    have hσ_cancel : σ ^ (-((1 : ℝ) / (d : ℝ))) * σ ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hσ_pos, neg_add_cancel, Real.rpow_zero]
    have hrhs : 1176 * (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) *
          ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) =
        147 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      calc
        _ = 147 * (d : ℝ) ^ ((3 : ℝ) / 2) *
              (σ ^ (-((1 : ℝ) / (d : ℝ))) * σ ^ ((1 : ℝ) / (d : ℝ))) *
              (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
        _ = 147 * (d : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            rw [hσ_cancel, mul_one]
    linarith
  rw [div_le_iff₀ hopt_pos]
  nlinarith

/-- **Theorem `thm:cp-euc`** (`BBGN`, unified across all `d ≥ 1`, `n ≥ 2`):
explicit constant `7489`. -/
theorem main_theorem_euc_bbgn {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucBBGN d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      7489 *
        (if d = 1 then σ⁻¹ * Real.logb 2 n
         else if d = 2 then σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2
         else (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ)))) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, by omega⟩).pos
  have hlog := one_le_logb_two hn
  by_cases hd1 : d = 1
  · subst hd1; simp only [↓reduceIte]
    simpa only [mul_assoc] using main_theorem_euc_bbgn_d1 hn S D hsm τ
  · by_cases hd2 : d = 2
    · subst hd2; simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      have h := main_theorem_euc_bbgn_d2 hn S D hsm τ
      have hnn : 0 ≤ σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2 := by positivity
      linarith
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      have h := main_theorem_euc_bbgn_ge3 hd3 (by omega) S D hsm τ
      have hnn : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ))) := by positivity
      linarith

/-- **Theorem `thm:cp-euc`** (Main Theorem, `main.tex` lines 728–748):
for `[0, 1]^d` with the Euclidean distance, arbitrary adversarial servers `S`, any `σ`-smooth
product distribution `D = ∏_i D_i`, and any unknown sample-to-distribution correspondence
`τ : Equiv.Perm (Fin n)`, the single-sample algorithms `sampleAlgEucRS` and `sampleAlgEucBBGN`
achieve competitive ratios
`O(σ⁻¹)` (`d = 1`), `O(σ^(-1/2) n^(1/2 - 1/(2 log_2(25/12))))` (`d = 2`),
`O(d^(3/2) σ^(-1/d))` (`d ≥ 3`) for `RS`, and
`O(σ⁻¹ log n)` (`d = 1`), `O(σ^(-1/2) log^2 n)` (`d = 2`),
`O(d^(3/2) σ^(-1/d))` (`d ≥ 3`) for `BBGN`. -/
theorem main_theorem_euc {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d))
    (τ : Equiv.Perm (Fin n)) :
    expSampleAlgCost (sampleAlgEucRS d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      60033 *
        (if d = 1 then σ⁻¹
         else if d = 2 then σ ^ (-((1 : ℝ) / 2)) *
           (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ)))) ∧
    expSampleAlgCost (sampleAlgEucBBGN d n) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      7489 *
        (if d = 1 then σ⁻¹ * Real.logb 2 n
         else if d = 2 then σ ^ (-((1 : ℝ) / 2)) * (Real.logb 2 n) ^ 2
         else (d : ℝ) ^ ((3 : ℝ) / 2) * σ ^ (-((1 : ℝ) / (d : ℝ)))) :=
  ⟨main_theorem_euc_rs hd (by omega) S D hsm τ, main_theorem_euc_bbgn hd hn S D hsm τ⟩

end MainTheorem

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma isSmooth_self_uniformCube (d : ℕ) :
    IsSmooth 1 (uniformCubeMeasure d) (uniformCubeMeasure d) :=
  IsSmooth.of_forall (by norm_num) le_rfl fun _ _ ↦ by simp

/-- Joint non-vacuity witness for `main_theorem_euc` across all `d ≥ 1` (e.g., `d ∈ {1, 2, 3}`),
`n = 2`, two distinct servers in `[0, 1]^d`, uniform distributions (`σ = 1`), and non-trivial
sample correspondence `Equiv.swap 0 1`. -/
example (d : ℕ) (hd : 1 ≤ d) :
    let S : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ if i.1 = 0 then 0 else WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let D : Fin 2 → Measure (EuclideanSpace ℝ (Fin d)) := fun _ ↦ uniformCubeMeasure d
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    expSampleAlgCost (sampleAlgEucRS d 2) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      60033 *
        (if d = 1 then (1 : ℝ)⁻¹
         else if d = 2 then (1 : ℝ) ^ (-((1 : ℝ) / 2)) *
           ((2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))) ∧
    expSampleAlgCost (sampleAlgEucBBGN d 2) S (Measure.pi D) τ / expOptCost S (Measure.pi D) ≤
      7489 *
        (if d = 1 then (1 : ℝ)⁻¹ * Real.logb 2 (2 : ℕ)
         else if d = 2 then (1 : ℝ) ^ (-((1 : ℝ) / 2)) * (Real.logb 2 (2 : ℕ)) ^ 2
         else (d : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))) :=
  main_theorem_euc hd (by norm_num)
    (fun i ↦ if i.1 = 0 then 0 else WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
    (fun _ ↦ uniformCubeMeasure d)
    (fun _ ↦ isSmooth_self_uniformCube d)
    (Equiv.swap 0 1)

/-- Joint non-vacuity witness for `cost_random_subtree` and `cost_bbgn` on a non-degenerate
complete binary `2`-HST of height `2` (`4` leaves, `n = 4` servers/requests, symmetric two-leaf
stochastic product measure). -/
example :
    let μ : Measure (HSTLeaf 2 2 2 (by norm_num)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨fun _ ↦ 0⟩ + (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨fun _ ↦ 1⟩
    let D : Fin 4 → Measure (HSTLeaf 2 2 2 (by norm_num)) := fun _ ↦ μ
    expAlgCostBoth (rsAlg (Δ := 2) (h := 2) (α := 2) (hα := by norm_num) 4) (Measure.pi D) ≤
      6 * (harmonic 2 : ℝ) * Real.sqrt (4 : ℕ) *
        ∑ j ∈ Finset.range 2,
          (Real.sqrt ((2 ^ (2 - j) : ℕ) : ℝ) / (2 : ℝ) ^ (2 - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), ((harmonic 2 : ℝ) / 2) ^ ℓ) ∧
    expAlgCostBoth (bbgnAlg (Δ := 2) (h := 2) (α := 2) (hα := by norm_num) 4) (Measure.pi D) ≤
      12 * Real.sqrt 2 * Real.sqrt (4 : ℕ) *
        ∑ j ∈ Finset.Icc 1 2,
          (Real.sqrt ((2 ^ (2 - j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (2 - j)) *
            Real.logb 2 ((4 : ℝ) / ((2 ^ (2 - j) : ℕ) : ℝ)) := by
  intro μ D
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.add_halves]⟩
  exact ⟨cost_random_subtree (Δ := 2) (h := 2) (α := 2) (by norm_num) D,
    cost_bbgn (Δ := 2) (h := 2) (α := 2) (by norm_num) (by norm_num) D⟩

end NonVacuity

end Papers.arxiv_2510_20288
