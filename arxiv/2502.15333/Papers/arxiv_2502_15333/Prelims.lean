module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Bhattacharya, Pinki Pradhan, "Improved
   Sublinear-time Moment Estimation using Weighted Sampling", arXiv:2502.15333,
   https://arxiv.org/abs/2502.15333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2502_15333.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Median Amplification, and Proportional-Sampling Sum Estimation

Formalizes Section 2 (`Preliminaries`) of `arXiv:2502.15333`, along with the median-of-means
amplification lemma and a self-contained proof of the `O(√n / ε · log (1 / δ))`
proportional-sampling sum estimator of Beretta and Tětek (SODA 2022, `[BT2022]`) used as Step 2
of Algorithm 1 (`main.tex:226`).

## Main definitions

* `Papers.arxiv_2502_15333.lpNormC`: discrete `ℓ_p` quasi-norm `(∑ i, ‖x i‖ ^ p) ^ (1 / p)` on
  `ℂ^n` (`main.tex:209`).
* `Papers.arxiv_2502_15333.medianAmplify`: runs `v` independent copies of an estimator and
  returns `Cslib.median` (`main.tex:227-235, 276`).
* `Papers.arxiv_2502_15333.sumEstimator`: proportional-sampling sum estimator based on the
  pairwise-uncorrelated collision statistic `∑_{i < j} 1[a_i = a_j] / w(a_i)`.

## Main results

* `Papers.arxiv_2502_15333.fact_norms`: Fact 1 (`fact:norms`, `main.tex:209`).
* `Papers.arxiv_2502_15333.chernoff_lower_tail`: Lemma 2.1 (`lem:chernoff`, `main.tex:211`).
* `Papers.arxiv_2502_15333.medianAmplify_fail_le`: median-of-means amplification to error `δ'`.
* `Papers.arxiv_2502_15333.chebyshev_iid_mean_fail_le`: Chebyshev bound for i.i.d. sample means.
* `Papers.arxiv_2502_15333.sumEstimator_fail_le`, `sumEstimator_isQueryBounded`: unconditional
  proof of the `[BT2022]` `O((√n / ε₁) · log (1 / δ'))` sum estimation subroutine.
-/

public section

namespace Papers.arxiv_2502_15333

open Cslib Finset
open scoped ENNReal

/-! ### Fact 1: Discrete `ℓ_p` Norm Comparison (`main.tex:209`) -/

/-- Discrete `ℓ_p` quasi-norm `(∑ i, ‖x i‖ ^ p) ^ (1 / p)` on `Fin n → ℂ`. -/
noncomputable def lpNormC {n : ℕ} (x : Fin n → ℂ) (p : ℝ) : ℝ :=
  (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)

/-- Formula for `lpNormC`. -/
theorem lpNormC_eq {n : ℕ} (x : Fin n → ℂ) (p : ℝ) :
    lpNormC x p = (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by rfl

/-- Monotonicity of finite-sum `ℓ_p` quasi-norms: for nonnegative `a : Fin n → ℝ` and `0 < r ≤ p`,
`(∑ i, a i ^ p) ^ (1 / p) ≤ (∑ i, a i ^ r) ^ (1 / r)`. -/
theorem rpow_sum_rpow_le_of_le {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) :
    (∑ i : Fin n, (a i) ^ p) ^ (1 / p) ≤ (∑ i : Fin n, (a i) ^ r) ^ (1 / r) := by
  have hp : 0 < p := lt_of_lt_of_le hr hrp
  set S : ℝ := ∑ i : Fin n, (a i) ^ r
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) r
  rcases hS0.eq_or_lt with hSz | hSpos
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      have hterm : (a i) ^ r = 0 := by
        have hle : (a i) ^ r ≤ S :=
          Finset.single_le_sum (f := fun j => (a j) ^ r)
            (fun j _ => Real.rpow_nonneg (ha j) r) (Finset.mem_univ i)
        linarith [Real.rpow_nonneg (ha i) r]
      by_contra hne
      have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hpos r]
    have hSp : ∑ i : Fin n, (a i) ^ p = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ha0 i, Real.zero_rpow hp.ne']
    rw [hSp, ← hSz, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
  · set M : ℝ := S ^ (1 / r)
    have hMpos : 0 < M := Real.rpow_pos_of_pos hSpos (1 / r)
    have hMr : M ^ r = S := by
      rw [← Real.rpow_mul hSpos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
    have hdiv_le_one : ∀ i : Fin n, a i / M ≤ 1 := by
      intro i
      rw [div_le_one hMpos]
      have hri : (a i) ^ r ≤ M ^ r := by
        rw [hMr]
        exact Finset.single_le_sum (f := fun j => (a j) ^ r)
          (fun j _ => Real.rpow_nonneg (ha j) r) (Finset.mem_univ i)
      exact (Real.rpow_le_rpow_iff (ha i) hMpos.le hr).mp hri
    have hsum_le : ∑ i : Fin n, (a i / M) ^ p ≤ 1 := by
      calc ∑ i : Fin n, (a i / M) ^ p
          ≤ ∑ i : Fin n, (a i / M) ^ r := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Real.rpow_le_rpow_of_exponent_ge'
              (div_nonneg (ha i) hMpos.le) (hdiv_le_one i) hr.le hrp
        _ = (∑ i : Fin n, (a i) ^ r) / M ^ r := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => Real.div_rpow (ha i) hMpos.le r
        _ = 1 := by rw [hMr, div_self hSpos.ne']
    have hMp : ∑ i : Fin n, (a i) ^ p ≤ M ^ p := by
      have hmul : (∑ i : Fin n, (a i) ^ p) / M ^ p ≤ 1 := by
        calc (∑ i : Fin n, (a i) ^ p) / M ^ p
            = ∑ i : Fin n, (a i / M) ^ p := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => (Real.div_rpow (ha i) hMpos.le p).symm
          _ ≤ 1 := hsum_le
      exact (div_le_one (Real.rpow_pos_of_pos hMpos p)).mp hmul
    calc (∑ i : Fin n, (a i) ^ p) ^ (1 / p)
        ≤ (M ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) p) hMp
            (by positivity)
      _ = M := by rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Reverse Hölder comparison for finite-sum `ℓ_p` quasi-norms: for nonnegative `a : Fin n → ℝ`
and `0 < r < p`, `(∑ i, a i ^ r) ^ (1 / r) ≤ n ^ (1 / r - 1 / p) * (∑ i, a i ^ p) ^ (1 / p)`. -/
theorem rpow_sum_rpow_le_card_mul {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    {r p : ℝ} (hr : 0 < r) (hrp : r < p) :
    (∑ i : Fin n, (a i) ^ r) ^ (1 / r) ≤
      (n : ℝ) ^ (1 / r - 1 / p) * (∑ i : Fin n, (a i) ^ p) ^ (1 / p) := by
  have hp : 0 < p := lt_trans hr hrp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by positivity)]
    positivity
  · have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq : 1 ≤ p / r := (one_le_div hr).mpr hrp.le
    have hw_sum : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
      simp [hnR.ne']
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin n))
      (fun _ => (1 / (n : ℝ))) (fun i => (a i) ^ r)
      (fun _ _ => by positivity) hw_sum (fun i _ => Real.rpow_nonneg (ha i) r) hq
    have hlhs : ∑ i : Fin n, 1 / (n : ℝ) * (a i) ^ r = (∑ i : Fin n, (a i) ^ r) / (n : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    have hrhs : ∑ i : Fin n, 1 / (n : ℝ) * ((a i) ^ r) ^ (p / r) =
        (∑ i : Fin n, (a i) ^ p) / (n : ℝ) := by
      rw [← Finset.mul_sum, one_div_mul_eq_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (ha i), mul_div_cancel₀ _ hr.ne']
    rw [hlhs, hrhs] at hjensen
    have hSr0 : 0 ≤ ∑ i : Fin n, (a i) ^ r :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) r
    have hSp0 : 0 ≤ ∑ i : Fin n, (a i) ^ p :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) p
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hSr0 hnR.le) (p / r))
      hjensen (by positivity : 0 ≤ 1 / p)
    have hleft : (((∑ i : Fin n, (a i) ^ r) / (n : ℝ)) ^ (p / r)) ^ (1 / p) =
        (∑ i : Fin n, (a i) ^ r) ^ (1 / r) / (n : ℝ) ^ (1 / r) := by
      rw [← Real.rpow_mul (div_nonneg hSr0 hnR.le)]
      have hexp : (p / r) * (1 / p) = 1 / r := by field_simp [hp.ne', hr.ne']
      rw [hexp, Real.div_rpow hSr0 hnR.le (1 / r)]
    have hright : ((∑ i : Fin n, (a i) ^ p) / (n : ℝ)) ^ (1 / p) =
        (∑ i : Fin n, (a i) ^ p) ^ (1 / p) / (n : ℝ) ^ (1 / p) :=
      Real.div_rpow hSp0 hnR.le (1 / p)
    rw [hleft, hright] at hpow
    have hnr_pos : 0 < (n : ℝ) ^ (1 / r) := Real.rpow_pos_of_pos hnR (1 / r)
    rw [div_le_iff₀ hnr_pos] at hpow
    calc (∑ i : Fin n, (a i) ^ r) ^ (1 / r)
        ≤ (∑ i : Fin n, (a i) ^ p) ^ (1 / p) / (n : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / r) := hpow
      _ = (n : ℝ) ^ (1 / r - 1 / p) * (∑ i : Fin n, (a i) ^ p) ^ (1 / p) := by
          rw [Real.rpow_sub hnR]
          ring

/-- **Fact 1 (`fact:norms`, `main.tex:209`)**: for any vector `x ∈ ℂ^n` and any `0 < r < p`,
`‖x‖_p ≤ ‖x‖_r ≤ n^(1/r - 1/p) * ‖x‖_p`. -/
theorem fact_norms {n : ℕ} (x : Fin n → ℂ) {r p : ℝ} (hr : 0 < r) (hrp : r < p) :
    lpNormC x p ≤ lpNormC x r ∧ lpNormC x r ≤ (n : ℝ) ^ (1 / r - 1 / p) * lpNormC x p := by
  exact ⟨rpow_sum_rpow_le_of_le (fun i => norm_nonneg (x i)) hr hrp.le,
    rpow_sum_rpow_le_card_mul (fun i => norm_nonneg (x i)) hr hrp⟩

/-- Specialization of Fact 1 (`r = 1 < t`): `W ≤ n^(1 - 1/t) * S_t^(1/t)`. -/
theorem totalWeight_le_rpow_mul_moment_rpow {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (ht : 1 < t) :
    totalWeight w ≤ (n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t) := by
  have h := rpow_sum_rpow_le_card_mul hw zero_lt_one ht
  simpa [totalWeight_eq_sum, moment_eq_sum, Real.rpow_one] using h

/-- Specialization of Fact 1 (`r = t < 2t - 1` for `t > 1`): `S_{2t - 1} ≤ S_t^(2 - 1/t)`. -/
theorem moment_two_t_sub_one_le {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (ht : 1 < t) :
    moment w (2 * t - 1) ≤ (moment w t) ^ (2 - 1 / t) := by
  have ht0 : 0 < t := by linarith
  have h2t : 0 < 2 * t - 1 := by linarith
  have h1 := rpow_sum_rpow_le_of_le hw ht0 (by linarith : t ≤ 2 * t - 1)
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) (2 * t - 1)) _)
    h1 h2t.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) (2 * t - 1)),
    one_div_mul_cancel h2t.ne', Real.rpow_one,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) t)] at hpow
  have hexp : (1 / t) * (2 * t - 1) = 2 - 1 / t := by field_simp [ht0.ne']
  rw [hexp] at hpow
  simpa [moment_eq_sum] using hpow

/-- Ratio bound for `t > 1` (`main.tex:266-271`): `W * S_{2t - 1} / S_t^2 ≤ n^(1 - 1/t)`. -/
theorem moment_ratio_le_t_gt_one {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t) :
    totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 ≤ (n : ℝ) ^ (1 - 1 / t) := by
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have h1 := moment_two_t_sub_one_le hw ht
  have h2 := totalWeight_le_rpow_mul_moment_rpow hw ht
  have hprod : totalWeight w * moment w (2 * t - 1) ≤
      ((n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t)) * (moment w t) ^ (2 - 1 / t) :=
    mul_le_mul h2 h1 (moment_nonneg hw _) (by positivity)
  have hmerge : (moment w t) ^ (1 / t) * (moment w t) ^ (2 - 1 / t) = (moment w t) ^ 2 := by
    rw [← Real.rpow_add hS]
    have hexp : 1 / t + (2 - 1 / t) = (2 : ℝ) := by ring
    rw [hexp, Real.rpow_two]
  calc totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2
      ≤ ((n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t)) * (moment w t) ^ (2 - 1 / t) /
          (moment w t) ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg _)
    _ = (n : ℝ) ^ (1 - 1 / t) * ((moment w t) ^ (1 / t) * (moment w t) ^ (2 - 1 / t)) /
          (moment w t) ^ 2 := by ring
    _ = (n : ℝ) ^ (1 - 1 / t) := by rw [hmerge]; field_simp [hS.ne']

/-- Ratio bound for `1/2 < t < 1` (`main.tex:427`): `W * S_{2t - 1} / S_t^2 ≤ n^(1/t - 1)`. -/
theorem moment_ratio_le_half_to_one {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht1 : 1 / 2 < t) (ht2 : t < 1) :
    totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2 ≤ (n : ℝ) ^ (1 / t - 1) := by
  have ht0 : 0 < t := by linarith
  have h2t : 0 < 2 * t - 1 := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have hn0 : 0 < n := card_pos_of_totalWeight_pos hW
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hW_le : totalWeight w ≤ (moment w t) ^ (1 / t) := by
    have h := rpow_sum_rpow_le_of_le hw ht0 ht2.le
    simpa [totalWeight_eq_sum, moment_eq_sum, Real.rpow_one] using h
  have h2t_le : moment w (2 * t - 1) ≤ (n : ℝ) ^ (1 / t - 1) * (moment w t) ^ (2 - 1 / t) := by
    have h := rpow_sum_rpow_le_card_mul hw h2t (by linarith : 2 * t - 1 < t)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) (2 * t - 1)) _)
      h h2t.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) (2 * t - 1)),
      one_div_mul_cancel h2t.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hnR.le _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) t) _),
      ← Real.rpow_mul hnR.le,
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i) t)] at hpow
    have hexp1 : (1 / (2 * t - 1) - 1 / t) * (2 * t - 1) = 1 / t - 1 := by
      field_simp [h2t.ne', ht0.ne']
      ring
    have hexp2 : (1 / t) * (2 * t - 1) = 2 - 1 / t := by
      field_simp [ht0.ne']
    rw [hexp1, hexp2] at hpow
    simpa [moment_eq_sum] using hpow
  have hprod : totalWeight w * moment w (2 * t - 1) ≤
      (moment w t) ^ (1 / t) * ((n : ℝ) ^ (1 / t - 1) * (moment w t) ^ (2 - 1 / t)) :=
    mul_le_mul hW_le h2t_le (moment_nonneg hw _) (Real.rpow_nonneg hS.le _)
  have hmerge : (moment w t) ^ (1 / t) * (moment w t) ^ (2 - 1 / t) = (moment w t) ^ 2 := by
    rw [← Real.rpow_add hS]
    have hexp : 1 / t + (2 - 1 / t) = (2 : ℝ) := by ring
    rw [hexp, Real.rpow_two]
  calc totalWeight w * moment w (2 * t - 1) / (moment w t) ^ 2
      ≤ (moment w t) ^ (1 / t) * ((n : ℝ) ^ (1 / t - 1) * (moment w t) ^ (2 - 1 / t)) /
          (moment w t) ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg _)
    _ = (n : ℝ) ^ (1 / t - 1) * ((moment w t) ^ (1 / t) * (moment w t) ^ (2 - 1 / t)) /
          (moment w t) ^ 2 := by ring
    _ = (n : ℝ) ^ (1 / t - 1) := by rw [hmerge]; field_simp [hS.ne']

/-- Upper bound `ρ ≤ n^(1 - 1/t)` on the moment-density parameter for `t > 1`. -/
theorem momentDensity_le_rpow {n : ℕ} {w : Fin n → ℝ} {t : ℝ}
    (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) (ht : 1 < t) :
    momentDensity w t ≤ (n : ℝ) ^ (1 - 1 / t) := by
  obtain ⟨a₀, ha₀, -, hρ⟩ := momentDensity_eq_max_mul hw hW ht
  have ht0 : 0 < t := by linarith
  have hS : 0 < moment w t := moment_pos hw hW ht0
  have h1 : (w a₀) ^ t ≤ moment w t := by
    rw [moment_eq_sum]
    exact Finset.single_le_sum (f := fun a => (w a) ^ t) (fun a _ => Real.rpow_nonneg (hw a) t)
      (Finset.mem_univ a₀)
  have h2 : (w a₀) ^ (t - 1) ≤ (moment w t) ^ (1 - 1 / t) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hw a₀) t) h1
      (by
        have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht.le
        linarith : (0 : ℝ) ≤ 1 - 1 / t)
    rw [← Real.rpow_mul (hw a₀)] at hpow
    have hexp : t * (1 - 1 / t) = t - 1 := by field_simp [ht0.ne']
    rwa [hexp] at hpow
  have h3 := totalWeight_le_rpow_mul_moment_rpow hw ht
  have hmerge : (moment w t) ^ (1 - 1 / t) * (moment w t) ^ (1 / t) = moment w t := by
    rw [← Real.rpow_add hS]
    have : (1 - 1 / t) + 1 / t = 1 := by ring
    rw [this, Real.rpow_one]
  rw [hρ, mul_div_assoc']
  calc (w a₀) ^ (t - 1) * totalWeight w / moment w t
      ≤ (moment w t) ^ (1 - 1 / t) * ((n : ℝ) ^ (1 - 1 / t) * (moment w t) ^ (1 / t)) /
          moment w t := by
        refine div_le_div_of_nonneg_right ?_ hS.le
        exact mul_le_mul h2 h3 hW.le (Real.rpow_nonneg hS.le _)
    _ = (n : ℝ) ^ (1 - 1 / t) * ((moment w t) ^ (1 - 1 / t) * (moment w t) ^ (1 / t)) /
          moment w t := by ring
    _ = (n : ℝ) ^ (1 - 1 / t) := by rw [hmerge]; field_simp [hS.ne']

/-! ### Lemma 2.1: Multiplicative Chernoff Lower Tail (`main.tex:211`) -/

/-- **Lemma 2.1 (`lem:chernoff`, `main.tex:211`)**: for i.i.d. Bernoulli random variables
`Z_1, …, Z_v` with `Z = ∑ i, Z_i` and `γ ≥ 0`,
`Pr[Z ≤ (1 - γ) E[Z]] ≤ exp (-(1/2) * γ^2 * E[Z])`. -/
theorem chernoff_lower_tail (q : PMF Bool) (v : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ : ℝ := (v : ℝ) * (q true).toReal
    ((Probability.PMF.iid q v).toOuterMeasure
      {z : Fin v → Bool | ∑ i : Fin v, (if z i then (1 : ℝ) else 0) ≤ (1 - γ) * μ}).toReal ≤
      Real.exp (-(1 / 2 : ℝ) * γ ^ 2 * μ) := by
  intro μ
  rw [Probability.PMF.iid_eq_pi]
  have hscore : ∀ (i : Fin v) (b : Bool), b ∈ q.support →
      (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp
  have hmean : μ = ∑ _i : Fin v, ∑ b : Bool, (q b).toReal * (if b then (1 : ℝ) else 0) := by
    simp [μ]
  have hch := Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin v => q)
    (fun _ b => if b then (1 : ℝ) else 0) hscore hmean.le hγ
  have hexp : -(γ ^ 2 * μ / 2) = -(1 / 2 : ℝ) * γ ^ 2 * μ := by ring
  simpa only [hexp] using hch

/-! ### Median-of-Means Amplification (`main.tex:227-235, 276`) -/

/-- Run `v` independent copies of `trial` and return their lower median `Cslib.median`. -/
noncomputable def medianAmplify {n : ℕ} (v : ℕ)
    (trial : ProbOracleComp (PropSampleSpec n) ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  Cslib.median <$> OracleComp.replicateFin v trial

/-- Query budget of `medianAmplify`: `v` copies of a `q`-query trial use `v * q` queries. -/
theorem medianAmplify_isQueryBounded {n v q : ℕ}
    {trial : ProbOracleComp (PropSampleSpec n) ℝ}
    (htrial : ProbOracleComp.IsQueryBounded trial q) :
    ProbOracleComp.IsQueryBounded (medianAmplify v trial) (v * q) := by
  rw [medianAmplify]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_replicateFin htrial v)

/-- Median-of-means amplification bound (`main.tex:276`): if each independent trial fails
`|y - μ| ≤ t` with probability at most `1 / 3`, then for `v ≥ 48 * log (1 / δ')` (`0 < δ'`),
the median of `v` trials fails with probability at most `δ'`. -/
theorem medianAmplify_fail_le {n v : ℕ} {μ t δ' : ℝ}
    (trial : ProbOracleComp (PropSampleSpec n) ℝ)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w)
    (hδ' : 0 < δ') (hv : 48 * Real.log (1 / δ') ≤ (v : ℝ))
    (hfail : ((evalProp trial w hw hW).toOuterMeasure {y : ℝ | ¬(|y - μ| ≤ t)}).toReal ≤ 1 / 3) :
    ((evalProp (medianAmplify v trial) w hw hW).toOuterMeasure {y : ℝ | ¬(|y - μ| ≤ t)}).toReal ≤
      δ' := by
  classical
  set p : PMF ℝ := evalProp trial w hw hW
  let good : ℝ → Bool := fun y => decide (|y - μ| ≤ t)
  set q : PMF Bool := p.map good
  have hq_true : (2 / 3 : ℝ) ≤ (q true).toReal := by
    have h1 : q true = p.toOuterMeasure {y : ℝ | |y - μ| ≤ t} := by
      have hsing : (q.toOuterMeasure ({true} : Set Bool)) = q true := by
        rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        rw [tsum_eq_single true]
        · simp
        · intro b hb
          have hnot : b ∉ ({true} : Set Bool) := by simpa using hb
          simp [Set.indicator_of_notMem hnot]
      rw [← hsing, toOuterMeasure_map]
      congr 1
      ext y
      simp [good]
    have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl p {y : ℝ | |y - μ| ≤ t}
    have hcompl : ({y : ℝ | |y - μ| ≤ t} : Set ℝ)ᶜ = {y : ℝ | ¬(|y - μ| ≤ t)} := rfl
    rw [h1]
    rw [hcompl] at hsum
    linarith
  have heval : evalProp (medianAmplify v trial) w hw hW =
      (Probability.PMF.iid p v).map Cslib.median := by
    rw [medianAmplify, evalProp_map, evalProp_replicateFin]
  rw [heval, toOuterMeasure_map_toReal]
  have hsub : (Cslib.median ⁻¹' {y : ℝ | ¬(|y - μ| ≤ t)}) ⊆
      (fun (Y : Fin v → ℝ) (i : Fin v) => good (Y i)) ⁻¹'
        {z : Fin v → Bool |
          ∑ i : Fin v, (if z i then (1 : ℝ) else 0) ≤ (1 - 1 / 4) * ((2 / 3 : ℝ) * (v : ℝ))} := by
    intro Y hY
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hY ⊢
    have hnot : ¬(v < 2 * #{j : Fin v | |Y j - μ| ≤ t}) := by
      intro hlt
      exact hY (Cslib.abs_median_sub_le (by simpa using hlt))
    have hcard : 2 * #{j : Fin v | |Y j - μ| ≤ t} ≤ v := Nat.le_of_not_lt hnot
    have hsum_eq : ∑ i : Fin v, (if good (Y i) then (1 : ℝ) else 0) =
        (#{j : Fin v | |Y j - μ| ≤ t} : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
    rw [hsum_eq]
    have hcardR : (2 : ℝ) * (#{j : Fin v | |Y j - μ| ≤ t} : ℝ) ≤ (v : ℝ) := by exact_mod_cast hcard
    linarith
  calc ((Probability.PMF.iid p v).toOuterMeasure
        (Cslib.median ⁻¹' {y : ℝ | ¬(|y - μ| ≤ t)})).toReal
      ≤ ((Probability.PMF.iid p v).toOuterMeasure
          ((fun (Y : Fin v → ℝ) (i : Fin v) => good (Y i)) ⁻¹'
            {z : Fin v → Bool |
              ∑ i : Fin v, (if z i then (1 : ℝ) else 0) ≤
                (1 - 1 / 4) * ((2 / 3 : ℝ) * (v : ℝ))})).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ = ((Probability.PMF.iid q v).toOuterMeasure
          {z : Fin v → Bool |
            ∑ i : Fin v, (if z i then (1 : ℝ) else 0) ≤
              (1 - 1 / 4) * ((2 / 3 : ℝ) * (v : ℝ))}).toReal := by
        rw [← toOuterMeasure_map_toReal, ← Probability.PMF.iid_map]
    _ ≤ Real.exp (-((1 / 4 : ℝ) ^ 2 * ((2 / 3 : ℝ) * (v : ℝ)) / 2)) := by
        rw [Probability.PMF.iid_eq_pi]
        have hscore : ∀ (i : Fin v) (b : Bool), b ∈ q.support →
            (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
          intro _ b _; cases b <;> simp
        have hmean : (2 / 3 : ℝ) * (v : ℝ) ≤
            ∑ _i : Fin v, ∑ b : Bool, (q b).toReal * (if b then (1 : ℝ) else 0) := by
          simp only [Fintype.sum_bool, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith
        exact Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin v => q)
          (fun _ b => if b then (1 : ℝ) else 0) hscore hmean (by norm_num)
    _ ≤ δ' := by
        have h1 : Real.exp (-((1 / 4 : ℝ) ^ 2 * ((2 / 3 : ℝ) * (v : ℝ)) / 2)) ≤
            Real.exp (-Real.log (1 / δ')) := by
          apply Real.exp_le_exp.mpr
          linarith
        have h2 : Real.exp (-Real.log (1 / δ')) = δ' := by
          rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ'), one_div, inv_inv]
        exact h1.trans_eq h2

/-! ### I.I.D. Coordinate Marginal Lemma & Chebyshev's Inequality -/

/-- Any injective selection of `m` coordinates from `PMF.iid p k` has marginal law `PMF.iid p m`. -/
theorem iid_map_comp_embedding {α : Type*} [Finite α] (p : PMF α) {m k : ℕ}
    (e : Fin m ↪ Fin k) :
    (Probability.PMF.iid p k).map (fun (x : Fin k → α) (r : Fin m) => x (e r)) =
      Probability.PMF.iid p m := by
  classical
  cases nonempty_fintype α
  ext y
  rw [PMF.map_apply, Probability.PMF.iid_apply]
  let S : Finset (Fin k) := Finset.univ.image e
  have hcard : ∀ x : Fin k → α,
      Probability.PMF.iid p k x =
        (∏ r : Fin m, p (x (e r))) * ∏ j ∈ Sᶜ, p (x j) := by
    intro x
    rw [Probability.PMF.iid_apply, ← Finset.prod_mul_prod_compl S (fun j => p (x j))]
    congr 1
    rw [Finset.prod_image (fun a _ b _ hab => e.injective hab)]
  let equiv : (Fin k → α) ≃ ((Fin m → α) × (↥(Sᶜ : Finset (Fin k)) → α)) :=
    { toFun := fun x => (fun r => x (e r), fun j => x j.1)
      invFun := fun fg j =>
        if h : j ∈ S then fg.1 (Classical.choose (Finset.mem_image.mp h))
        else fg.2 ⟨j, Finset.mem_compl.mpr h⟩
      left_inv := fun x => by
        funext j
        by_cases h : j ∈ S
        · simp only [h, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          rw [hspec]
        · simp [h]
      right_inv := fun ⟨f, g⟩ => by
        ext r
        · have hmem : e r ∈ S := Finset.mem_image_of_mem e (Finset.mem_univ r)
          simp only [hmem, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [e.injective hspec]
        · have hnot : r.1 ∉ S := Finset.mem_compl.mp r.2
          simp [hnot] }
  rw [← equiv.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · refine (Finset.sum_congr (g := fun g : ↥(Sᶜ : Finset (Fin k)) → α =>
        Probability.PMF.iid p k (equiv.symm (y, g))) rfl fun g _ => ?_).trans ?_
    · have heq : y = fun r => equiv.symm (y, g) (e r) := by
        funext r
        exact (congr_fun (congr_arg Prod.fst (equiv.apply_symm_apply (y, g))) r).symm
      split_ifs
      rfl
    · calc ∑ g : ↥(Sᶜ : Finset (Fin k)) → α, Probability.PMF.iid p k (equiv.symm (y, g))
          = ∑ g : ↥(Sᶜ : Finset (Fin k)) → α,
              (∏ r : Fin m, p (y r)) * ∏ j : ↥(Sᶜ : Finset (Fin k)), p (g j) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hcard (equiv.symm (y, g))]
            congr 1
            · refine Finset.prod_congr rfl fun r _ => ?_
              exact congr_arg p (congr_fun (congr_arg Prod.fst (equiv.apply_symm_apply (y, g))) r)
            · rw [← Finset.prod_attach Sᶜ]
              refine Finset.prod_congr rfl fun j _ => ?_
              exact congr_arg p (congr_fun (congr_arg Prod.snd (equiv.apply_symm_apply (y, g))) j)
        _ = (∏ r : Fin m, p (y r)) *
              ∑ g : ↥(Sᶜ : Finset (Fin k)) → α, ∏ j : ↥(Sᶜ : Finset (Fin k)), p (g j) := by
            rw [← Finset.mul_sum]
        _ = ∏ r : Fin m, p (y r) := by
            have hsum1 : ∑ g : ↥(Sᶜ : Finset (Fin k)) → α,
                ∏ j : ↥(Sᶜ : Finset (Fin k)), p (g j) = 1 := by
              rw [← Fintype.prod_sum]
              refine Finset.prod_eq_one fun _ _ => ?_
              have hp1 := p.tsum_coe
              rw [tsum_fintype] at hp1
              exact hp1
            rw [hsum1, mul_one]
  · intro f _ hfy
    refine Finset.sum_eq_zero fun g _ => ?_
    have hne : y ≠ fun r => equiv.symm (f, g) (e r) := by
      intro heq
      have h1 : f = fun r => equiv.symm (f, g) (e r) := by
        funext r
        exact (congr_fun (congr_arg Prod.fst (equiv.apply_symm_apply (f, g))) r).symm
      exact hfy (h1.trans heq.symm)
    split_ifs with h
    · exact absurd h hne
    · rfl
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Single-coordinate expectation under `PMF.iid p k`. -/
theorem sum_iid_coord {α : Type*} [Fintype α] (p : PMF α) {k : ℕ} (i : Fin k) (f : α → ℝ) :
    ∑ x : Fin k → α, (Probability.PMF.iid p k x).toReal * f (x i) =
      ∑ a : α, (p a).toReal * f a := by
  let e : Fin 1 ↪ Fin k := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  have hmap := Probability.PMF.sum_map_mul (Probability.PMF.iid p k)
    (fun (x : Fin k → α) (r : Fin 1) => x (e r)) (fun y => f (y 0))
  rw [iid_map_comp_embedding p e] at hmap
  have h1 : ∑ y : Fin 1 → α, (Probability.PMF.iid p 1 y).toReal * f (y 0) =
      ∑ a : α, (p a).toReal * f a := by
    let eq1 : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
    rw [← eq1.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [eq1, Probability.PMF.iid_apply]
  have he0 : e 0 = i := rfl
  simpa only [he0] using hmap.symm.trans h1

/-- Two-coordinate expectation for distinct indices under `PMF.iid p k`. -/
theorem sum_iid_pair_ne {α : Type*} [Fintype α] (p : PMF α) {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (g : α → α → ℝ) :
    ∑ x : Fin k → α, (Probability.PMF.iid p k x).toReal * g (x i) (x j) =
      ∑ a : α, ∑ b : α, (p a).toReal * (p b).toReal * g a b := by
  let e : Fin 2 ↪ Fin k :=
    ⟨fun r => if r = 0 then i else j, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hmap := Probability.PMF.sum_map_mul (Probability.PMF.iid p k)
    (fun (x : Fin k → α) (r : Fin 2) => x (e r)) (fun y => g (y 0) (y 1))
  rw [iid_map_comp_embedding p e] at hmap
  have h2 : ∑ y : Fin 2 → α, (Probability.PMF.iid p 2 y).toReal * g (y 0) (y 1) =
      ∑ a : α, ∑ b : α, (p a).toReal * (p b).toReal * g a b := by
    let eq2 : (Fin 2 → α) ≃ α × α := finTwoArrowEquiv α
    rw [← eq2.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [eq2, Probability.PMF.iid_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  simpa only [he0, he1] using hmap.symm.trans h2

/-- Three-coordinate expectation for pairwise distinct indices under `PMF.iid p k`. -/
theorem sum_iid_triple_distinct {α : Type*} [Fintype α] (p : PMF α) {k : ℕ} {i j r : Fin k}
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (g : α → α → α → ℝ) :
    ∑ x : Fin k → α, (Probability.PMF.iid p k x).toReal * g (x i) (x j) (x r) =
      ∑ a : α, ∑ b : α, ∑ c : α, (p a).toReal * (p b).toReal * (p c).toReal * g a b c := by
  let e : Fin 3 ↪ Fin k :=
    ⟨fun s => match s with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => r, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hmap := Probability.PMF.sum_map_mul (Probability.PMF.iid p k)
    (fun (x : Fin k → α) (s : Fin 3) => x (e s)) (fun y => g (y 0) (y 1) (y 2))
  rw [iid_map_comp_embedding p e] at hmap
  have h3 : ∑ y : Fin 3 → α, (Probability.PMF.iid p 3 y).toReal * g (y 0) (y 1) (y 2) =
      ∑ a : α, ∑ b : α, ∑ c : α, (p a).toReal * (p b).toReal * (p c).toReal * g a b c := by
    let eq3 : (Fin 3 → α) ≃ α × α × α :=
      { toFun := fun y => (y 0, y 1, y 2)
        invFun := fun t s => match s with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2
        left_inv := fun y => by funext s; fin_cases s <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← eq3.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp [eq3, Probability.PMF.iid_apply, Fin.prod_univ_three, ENNReal.toReal_mul]
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  have he2 : e 2 = r := rfl
  simpa only [he0, he1, he2] using hmap.symm.trans h3

/-- Four-coordinate expectation for pairwise distinct indices under `PMF.iid p k`. -/
theorem sum_iid_quad_distinct {α : Type*} [Fintype α] (p : PMF α) {k : ℕ} {i j r s : Fin k}
    (hij : i ≠ j) (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) (hrs : r ≠ s)
    (g : α → α → α → α → ℝ) :
    ∑ x : Fin k → α, (Probability.PMF.iid p k x).toReal * g (x i) (x j) (x r) (x s) =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
        (p a).toReal * (p b).toReal * (p c).toReal * (p d).toReal * g a b c d := by
  let e : Fin 4 ↪ Fin k :=
    ⟨fun u => match u with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => r | ⟨3, _⟩ => s, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hmap := Probability.PMF.sum_map_mul (Probability.PMF.iid p k)
    (fun (x : Fin k → α) (u : Fin 4) => x (e u)) (fun y => g (y 0) (y 1) (y 2) (y 3))
  rw [iid_map_comp_embedding p e] at hmap
  have h4 : ∑ y : Fin 4 → α, (Probability.PMF.iid p 4 y).toReal * g (y 0) (y 1) (y 2) (y 3) =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
        (p a).toReal * (p b).toReal * (p c).toReal * (p d).toReal * g a b c d := by
    let eq4 : (Fin 4 → α) ≃ α × α × α × α :=
      { toFun := fun y => (y 0, y 1, y 2, y 3)
        invFun := fun t u => match u with
          | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
        left_inv := fun y => by funext u; fin_cases u <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eq4.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp [eq4, Probability.PMF.iid_apply, Fin.prod_univ_four, ENNReal.toReal_mul]
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  have he2 : e 2 = r := rfl
  have he3 : e 3 = s := rfl
  simpa only [he0, he1, he2, he3] using hmap.symm.trans h4

/-- Second-moment Markov inequality on a finite `PMF`:
`Pr[τ < |g x|] ≤ E[g(x)^2] / τ^2` for `τ > 0`. -/
theorem pmf_markov_sq_lt_le {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    (p.toOuterMeasure {x : α | τ < |g x|}).toReal ≤
      (∑ x : α, (p x).toReal * (g x) ^ 2) / τ ^ 2 := by
  classical
  rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, le_div_iff₀ (sq_pos_of_pos hτ),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  by_cases hx : x ∈ {y : α | τ < |g y|}
  · simp only [hx, ↓reduceIte, mul_one]
    have hgt : τ < |g x| := hx
    have hsq : τ ^ 2 ≤ (g x) ^ 2 := by
      have : τ ^ 2 ≤ |g x| ^ 2 := sq_le_sq' (by linarith) hgt.le
      rwa [sq_abs] at this
    exact mul_le_mul_of_nonneg_left hsq hp0
  · simp only [hx, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg hp0 (sq_nonneg _)

/-- Variance identity for the empirical average of `l` i.i.d. draws from a finite `PMF`. -/
theorem iid_mean_variance {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) {l : ℕ} (hl : 0 < l) :
    let m : ℝ := ∑ a : α, (p a).toReal * f a
    let s2 : ℝ := ∑ a : α, (p a).toReal * (f a) ^ 2
    ∑ x : Fin l → α,
      (Probability.PMF.iid p l x).toReal * (((∑ i : Fin l, f (x i)) / (l : ℝ)) - m) ^ 2 =
      (s2 - m ^ 2) / (l : ℝ) := by
  intro m s2
  have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hsum_p : ∑ a : α, (p a).toReal = 1 := by
    have h1 := Probability.PMF.sum_affine p 1 0 (fun _ => (0 : ℝ))
    simpa using h1
  have hcentered_zero : ∑ a : α, (p a).toReal * (f a - m) = 0 := by
    calc ∑ a : α, (p a).toReal * (f a - m)
        = (∑ a : α, (p a).toReal * f a) - m * ∑ a : α, (p a).toReal := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm m]
      _ = 0 := by rw [hsum_p, mul_one, sub_self]
  have hcentered_sq : ∑ a : α, (p a).toReal * (f a - m) ^ 2 = s2 - m ^ 2 := by
    have hexp : ∀ a, (p a).toReal * (f a - m) ^ 2 =
        (p a).toReal * (f a) ^ 2 - 2 * m * ((p a).toReal * f a) + m ^ 2 * (p a).toReal := by
      intro a; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p]
    dsimp only [m, s2]
    ring
  have hdiff : ∀ x : Fin l → α,
      (((∑ i : Fin l, f (x i)) / (l : ℝ)) - m) ^ 2 =
        (∑ i : Fin l, ∑ j : Fin l, (f (x i) - m) * (f (x j) - m)) / (l : ℝ) ^ 2 := by
    intro x
    have h1 : (∑ i : Fin l, f (x i)) / (l : ℝ) - m =
        (∑ i : Fin l, (f (x i) - m)) / (l : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hlR.ne']
    rw [h1, div_pow, sq, Finset.sum_mul_sum]
  simp_rw [hdiff, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ i : Fin l, ∑ x : Fin l → α, ∑ j : Fin l,
      (Probability.PMF.iid p l x).toReal * ((f (x i) - m) * (f (x j) - m)) =
      (l : ℝ) * (s2 - m ^ 2) := by
    calc ∑ i : Fin l, ∑ x : Fin l → α, ∑ j : Fin l,
          (Probability.PMF.iid p l x).toReal * ((f (x i) - m) * (f (x j) - m))
        = ∑ i : Fin l, ∑ j : Fin l, ∑ x : Fin l → α,
            (Probability.PMF.iid p l x).toReal * ((f (x i) - m) * (f (x j) - m)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin l, (s2 - m ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp_rw [← sq]
            rw [sum_iid_coord p i (fun a => (f a - m) ^ 2), hcentered_sq]
          · intro j _ hji
            rw [sum_iid_pair_ne p hji.symm (fun a b => (f a - m) * (f b - m))]
            have hfact : ∑ a : α, ∑ b : α,
                (p a).toReal * (p b).toReal * ((f a - m) * (f b - m)) =
                (∑ a : α, (p a).toReal * (f a - m)) *
                  (∑ b : α, (p b).toReal * (f b - m)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hfact, hcentered_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (l : ℝ) * (s2 - m ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner]
  have : (l : ℝ) * (s2 - m ^ 2) / (l : ℝ) ^ 2 = (s2 - m ^ 2) / (l : ℝ) := by
    field_simp [hlR.ne']
  exact this

/-- Chebyshev tail bound for the empirical average of `l` i.i.d. draws from a finite `PMF`. -/
theorem chebyshev_iid_mean_fail_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {l : ℕ} (hl : 0 < l) {τ : ℝ} (hτ : 0 < τ) :
    let m : ℝ := ∑ a : α, (p a).toReal * f a
    let s2 : ℝ := ∑ a : α, (p a).toReal * (f a) ^ 2
    ((Probability.PMF.iid p l).toOuterMeasure
      {x : Fin l → α | τ < |(∑ i : Fin l, f (x i)) / (l : ℝ) - m|}).toReal ≤
      (s2 - m ^ 2) / ((l : ℝ) * τ ^ 2) := by
  intro m s2
  have h := pmf_markov_sq_lt_le (Probability.PMF.iid p l)
    (fun x => (∑ i : Fin l, f (x i)) / (l : ℝ) - m) hτ
  rw [iid_mean_variance p f hl, div_div] at h
  exact h

/-! ### Self-Contained Beretta–Tětek (`[BT2022]`) Proportional-Sampling Sum Estimator -/

/-- Pairwise collision score `1[a = b ∧ w > 0] / w` for two proportional samples `(a, w_a)` and
`(b, w_b)`. -/
noncomputable def pairInvWeight {n : ℕ} (p q : Fin n × ℝ) : ℝ :=
  if p.1 = q.1 ∧ 0 < p.2 then p.2⁻¹ else 0

/-- Single-batch reciprocal-sum collision estimator: averages `pairInvWeight (x i) (x j)` over
all unordered pairs `i < j` of `k` proportional samples, then inverts. -/
noncomputable def sumEstimatorBatch {n : ℕ} (k : ℕ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  (fun (x : Fin k → Fin n × ℝ) =>
    ((∑ i : Fin k, ∑ j : Fin k, if i < j then pairInvWeight (x i) (x j) else 0) /
      ((k.choose 2 : ℕ) : ℝ))⁻¹) <$>
    OracleComp.replicateFin k (ProbOracleComp.query (spec := PropSampleSpec n) ())

/-- Query budget of a single sum-estimation batch: `k` proportional samples. -/
theorem sumEstimatorBatch_isQueryBounded {n k : ℕ} :
    ProbOracleComp.IsQueryBounded (sumEstimatorBatch (n := n) k) k := by
  rw [sumEstimatorBatch]
  have h := isQueryBounded_replicateFin
    (ProbOracleComp.IsQueryBounded.query (spec := PropSampleSpec n) ()) k
  rw [mul_one] at h
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr h

private lemma card_lt_pairs (k : ℕ) :
    ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) = ((k.choose 2 : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0 : ∑ j : Fin (k + 1), (if (0 : Fin (k + 1)) < j then (1 : ℝ) else 0) = (k : ℝ) := by
      rw [Fin.sum_univ_succ]
      simp [Fin.pos_iff_ne_zero]
    have hrest : ∑ i : Fin k, ∑ j : Fin (k + 1), (if i.succ < j then (1 : ℝ) else 0) =
        ∑ i : Fin k, ∑ j : Fin k, (if i < j then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      have hnot : ¬(i.succ < (0 : Fin (k + 1))) := Fin.not_lt_zero i.succ
      simp [hnot]
    rw [h0, hrest, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]

/-- Variance bound for the Beretta–Tětek pairwise collision statistic `Z` on `k ≥ 2` i.i.d.
proportional samples: `E[(Z - 1/W)^2] ≤ n / (C(k, 2) * W^2)`. -/
theorem invSum_collision_variance_le {n k : ℕ} (hk : 2 ≤ k)
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w) :
    let μ := propSamplePMF w hw hW
    let g : Fin n → Fin n → ℝ := fun a b => if a = b ∧ 0 < w a then (w a)⁻¹ else 0
    let Z : (Fin k → Fin n) → ℝ := fun x =>
      (∑ i : Fin k, ∑ j : Fin k, if i < j then g (x i) (x j) else 0) / ((k.choose 2 : ℕ) : ℝ)
    ∑ x : Fin k → Fin n, (Probability.PMF.iid μ k x).toReal * (Z x - (totalWeight w)⁻¹) ^ 2 ≤
      (n : ℝ) / (((k.choose 2 : ℕ) : ℝ) * (totalWeight w) ^ 2) := by
  intro μ g Z
  have hch_pos : 0 < k.choose 2 := Nat.choose_pos hk
  have hchR : (0 : ℝ) < ((k.choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hch_pos
  have hpair_mean : ∀ {i j : Fin k}, i ≠ j →
      ∑ x : Fin k → Fin n, (Probability.PMF.iid μ k x).toReal * g (x i) (x j) =
        (totalWeight w)⁻¹ := by
    intro i j hij
    rw [sum_iid_pair_ne μ hij g]
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, (μ a).toReal * (μ b).toReal * g a b = w a / (totalWeight w) ^ 2 := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp only [g, true_and, μ, propSamplePMF_apply_toReal]
        rcases (hw a).eq_or_lt with h0 | hpos
        · simp [← h0]
        · simp only [hpos, ↓reduceIte]
          field_simp [hW.ne', hpos.ne']
      · intro b _ hba
        simp [g, hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hinner, ← Finset.sum_div, ← totalWeight_eq_sum]
    field_simp [hW.ne']
  have hpair_sq : ∀ {i j : Fin k}, i ≠ j →
      ∑ x : Fin k → Fin n, (Probability.PMF.iid μ k x).toReal * (g (x i) (x j)) ^ 2 ≤
        (n : ℝ) / (totalWeight w) ^ 2 := by
    intro i j hij
    rw [sum_iid_pair_ne μ hij (fun a b => (g a b) ^ 2)]
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, (μ a).toReal * (μ b).toReal * (g a b) ^ 2 ≤ 1 / (totalWeight w) ^ 2 := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp only [g, true_and, μ, propSamplePMF_apply_toReal]
        rcases (hw a).eq_or_lt with h0 | hpos
        · rw [← h0]
          simp only [zero_div, mul_zero, lt_self_iff_false, ↓reduceIte, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_div, inv_nonneg]
          exact sq_nonneg _
        · simp only [hpos, ↓reduceIte]
          have heq : w a / totalWeight w * (w a / totalWeight w) * (w a)⁻¹ ^ 2 =
              1 / (totalWeight w) ^ 2 := by
            field_simp [hW.ne', hpos.ne']
          exact heq.le
      · intro b _ hba
        simp [g, hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    calc ∑ a : Fin n, ∑ b : Fin n, (μ a).toReal * (μ b).toReal * (g a b) ^ 2
        ≤ ∑ _a : Fin n, (1 / (totalWeight w) ^ 2) := Finset.sum_le_sum fun a _ => hinner a
      _ = (n : ℝ) / (totalWeight w) ^ 2 := by simp [div_eq_mul_inv]
  have htriple : ∀ {u v r : Fin k}, u ≠ v → u ≠ r → v ≠ r →
      ∑ x : Fin k → Fin n, (Probability.PMF.iid μ k x).toReal * (g (x u) (x v) * g (x u) (x r)) =
        (totalWeight w)⁻¹ ^ 2 := by
    intro u v r huv hur hvr
    rw [sum_iid_triple_distinct μ huv hur hvr (fun a b c => g a b * g a c)]
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, ∑ c : Fin n,
          (μ a).toReal * (μ b).toReal * (μ c).toReal * (g a b * g a c) =
          w a / (totalWeight w) ^ 3 := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp only [g, true_and, μ, propSamplePMF_apply_toReal]
          rcases (hw a).eq_or_lt with h0 | hpos
          · simp [← h0]
          · simp only [hpos, ↓reduceIte]
            field_simp [hW.ne', hpos.ne']
        · intro c _ hca; simp [g, hca.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro b _ hba
        exact Finset.sum_eq_zero fun c _ => by simp [g, hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hinner, ← Finset.sum_div, ← totalWeight_eq_sum]
    field_simp [hW.ne']
  have hquad : ∀ {i j i' j' : Fin k},
      i ≠ j → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' → i' ≠ j' →
      ∑ x : Fin k → Fin n,
        (Probability.PMF.iid μ k x).toReal * (g (x i) (x j) * g (x i') (x j')) =
        (totalWeight w)⁻¹ ^ 2 := by
    intro i j i' j' hij hii' hij' hji' hjj' hi'j'
    rw [sum_iid_quad_distinct μ hij hii' hij' hji' hjj' hi'j' (fun a b c d => g a b * g c d)]
    have hfact : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (μ a).toReal * (μ b).toReal * (μ c).toReal * (μ d).toReal * (g a b * g c d) =
        (∑ a : Fin n, ∑ b : Fin n, (μ a).toReal * (μ b).toReal * g a b) *
          (∑ c : Fin n, ∑ d : Fin n, (μ c).toReal * (μ d).toReal * g c d) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hfact, ← sum_iid_pair_ne μ hij g, hpair_mean hij, sq]
  have hgsymm : ∀ a b, g a b = g b a := by
    intro a b
    by_cases h : a = b
    · subst h; rfl
    · simp [g, h, Ne.symm h]
  have hcov : ∀ {i j i' j' : Fin k}, i < j → i' < j' →
      ∑ x : Fin k → Fin n,
        (Probability.PMF.iid μ k x).toReal *
          ((g (x i) (x j) - (totalWeight w)⁻¹) * (g (x i') (x j') - (totalWeight w)⁻¹)) ≤
        if i = i' ∧ j = j' then (n : ℝ) / (totalWeight w) ^ 2 else 0 := by
    intro i j i' j' hij hi'j'
    have hsum1 : ∑ x : Fin k → Fin n, (Probability.PMF.iid μ k x).toReal = 1 := by
      have h1 := Probability.PMF.sum_affine (Probability.PMF.iid μ k) 1 0 (fun _ => (0 : ℝ))
      simpa using h1
    have hexpand : ∑ x : Fin k → Fin n,
        (Probability.PMF.iid μ k x).toReal *
          ((g (x i) (x j) - (totalWeight w)⁻¹) * (g (x i') (x j') - (totalWeight w)⁻¹)) =
        (∑ x : Fin k → Fin n,
          (Probability.PMF.iid μ k x).toReal * (g (x i) (x j) * g (x i') (x j'))) -
        (totalWeight w)⁻¹ ^ 2 := by
      have hterm : ∀ x : Fin k → Fin n,
          (Probability.PMF.iid μ k x).toReal *
            ((g (x i) (x j) - (totalWeight w)⁻¹) * (g (x i') (x j') - (totalWeight w)⁻¹)) =
          (Probability.PMF.iid μ k x).toReal * (g (x i) (x j) * g (x i') (x j')) -
          (totalWeight w)⁻¹ * ((Probability.PMF.iid μ k x).toReal * g (x i) (x j)) -
          (totalWeight w)⁻¹ * ((Probability.PMF.iid μ k x).toReal * g (x i') (x j')) +
          (totalWeight w)⁻¹ ^ 2 * (Probability.PMF.iid μ k x).toReal := by
        intro x; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hpair_mean hij.ne, hpair_mean hi'j'.ne, hsum1]
      ring
    rw [hexpand]
    by_cases hsame : i = i' ∧ j = j'
    · rcases hsame with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      simp_rw [← sq]
      have hle := hpair_sq hij.ne
      have hsq0 : 0 ≤ (totalWeight w)⁻¹ ^ 2 := sq_nonneg _
      linarith
    · simp only [hsame, ↓reduceIte]
      have hprod_eq : ∑ x : Fin k → Fin n,
          (Probability.PMF.iid μ k x).toReal * (g (x i) (x j) * g (x i') (x j')) =
          (totalWeight w)⁻¹ ^ 2 := by
        by_cases hii' : i = i'
        · subst hii'
          have hjj' : j ≠ j' := fun h => hsame ⟨rfl, h⟩
          exact htriple hij.ne hi'j'.ne hjj'
        · by_cases hij' : i = j'
          · subst hij'
            have hji' : j ≠ i' := ne_of_gt (lt_trans hi'j' hij)
            have hrew : ∀ x : Fin k → Fin n,
                g (x i) (x j) * g (x i') (x i) = g (x i) (x j) * g (x i) (x i') :=
              fun x => by rw [hgsymm (x i') (x i)]
            simp_rw [hrew]
            exact htriple hij.ne hi'j'.ne.symm hji'
          · by_cases hji' : j = i'
            · subst hji'
              have hjj' : j ≠ j' := hi'j'.ne
              have hij'2 : i ≠ j' := ne_of_lt (lt_trans hij hi'j')
              have hrew : ∀ x : Fin k → Fin n,
                  g (x i) (x j) * g (x j) (x j') = g (x j) (x i) * g (x j) (x j') :=
                fun x => by rw [hgsymm (x i) (x j)]
              simp_rw [hrew]
              exact htriple hij.ne.symm hjj' hij'2
            · by_cases hjj' : j = j'
              · subst hjj'
                have hrew : ∀ x : Fin k → Fin n,
                    g (x i) (x j) * g (x i') (x j) = g (x j) (x i) * g (x j) (x i') :=
                  fun x => by rw [hgsymm (x i) (x j), hgsymm (x i') (x j)]
                simp_rw [hrew]
                exact htriple hij.ne.symm hi'j'.ne.symm hii'
              · exact hquad hij.ne hii' hij' hji' hjj' hi'j'.ne
      rw [hprod_eq, sub_self]
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  have hScard : (S.card : ℝ) = ((k.choose 2 : ℕ) : ℝ) := by
    have h1 : (S.card : ℝ) = ∑ p : Fin k × Fin k, (if p.1 < p.2 then (1 : ℝ) else 0) := by
      simp [S, Finset.sum_boole]
    rw [h1, Fintype.sum_prod_type]
    exact card_lt_pairs k
  have hZ_diff : ∀ x : Fin k → Fin n,
      (Z x - (totalWeight w)⁻¹) ^ 2 =
        (∑ p ∈ S, ∑ q ∈ S,
          (g (x p.1) (x p.2) - (totalWeight w)⁻¹) * (g (x q.1) (x q.2) - (totalWeight w)⁻¹)) /
          ((k.choose 2 : ℕ) : ℝ) ^ 2 := by
    intro x
    have hsumS : ∑ i : Fin k, ∑ j : Fin k, (if i < j then g (x i) (x j) else 0) =
        ∑ p ∈ S, g (x p.1) (x p.2) := by
      simp only [S, Finset.sum_filter, Fintype.sum_prod_type]
    have h1 : Z x - (totalWeight w)⁻¹ =
        (∑ p ∈ S, (g (x p.1) (x p.2) - (totalWeight w)⁻¹)) / ((k.choose 2 : ℕ) : ℝ) := by
      dsimp only [Z]
      rw [hsumS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard,
        sub_div, mul_div_cancel_left₀ _ hchR.ne']
    rw [h1, div_pow, sq, Finset.sum_mul_sum]
  simp_rw [hZ_diff, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hnum : ∑ p ∈ S, ∑ x : Fin k → Fin n, ∑ q ∈ S,
      (Probability.PMF.iid μ k x).toReal *
        ((g (x p.1) (x p.2) - (totalWeight w)⁻¹) * (g (x q.1) (x q.2) - (totalWeight w)⁻¹)) ≤
      ((k.choose 2 : ℕ) : ℝ) * ((n : ℝ) / (totalWeight w) ^ 2) := by
    calc ∑ p ∈ S, ∑ x : Fin k → Fin n, ∑ q ∈ S,
          (Probability.PMF.iid μ k x).toReal *
            ((g (x p.1) (x p.2) - (totalWeight w)⁻¹) * (g (x q.1) (x q.2) - (totalWeight w)⁻¹))
        = ∑ p ∈ S, ∑ q ∈ S, ∑ x : Fin k → Fin n,
            (Probability.PMF.iid μ k x).toReal *
              ((g (x p.1) (x p.2) - (totalWeight w)⁻¹) *
                (g (x q.1) (x q.2) - (totalWeight w)⁻¹)) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ p ∈ S, ∑ q ∈ S,
            (if p.1 = q.1 ∧ p.2 = q.2 then (n : ℝ) / (totalWeight w) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
          exact hcov (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
      _ = ∑ p ∈ S, ((n : ℝ) / (totalWeight w) ^ 2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hqp
            have hnot : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1.symm h2.symm)
            simp only [hnot, ↓reduceIte]
          · intro hp'; exact absurd hp hp'
      _ = ((k.choose 2 : ℕ) : ℝ) * ((n : ℝ) / (totalWeight w) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hScard]
  calc (∑ p ∈ S, ∑ x : Fin k → Fin n, ∑ q ∈ S,
        (Probability.PMF.iid μ k x).toReal *
          ((g (x p.1) (x p.2) - (totalWeight w)⁻¹) * (g (x q.1) (x q.2) - (totalWeight w)⁻¹))) /
        ((k.choose 2 : ℕ) : ℝ) ^ 2
      ≤ (((k.choose 2 : ℕ) : ℝ) * ((n : ℝ) / (totalWeight w) ^ 2)) /
          ((k.choose 2 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (n : ℝ) / (((k.choose 2 : ℕ) : ℝ) * (totalWeight w) ^ 2) := by
        field_simp [hchR.ne', hW.ne']

/-- Reciprocal error transfer: if `|z - W⁻¹| ≤ (ε₁ / 2) * W⁻¹` with `0 < ε₁ < 1` and `0 < W`,
then `(1 - ε₁) * W ≤ z⁻¹ ≤ (1 + ε₁) * W`. -/
lemma inv_mem_approxEvent_of_abs_sub_le {W ε₁ z : ℝ} (hW : 0 < W)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) (hz : |z - W⁻¹| ≤ (ε₁ / 2) * W⁻¹) :
    |z⁻¹ - W| ≤ ε₁ * W := by
  rw [abs_le] at hz
  have hlo : (1 - ε₁ / 2) / W ≤ z := by
    have : (1 - ε₁ / 2) * W⁻¹ = W⁻¹ - (ε₁ / 2) * W⁻¹ := by ring
    rw [div_eq_mul_inv, this]
    linarith
  have hhi : z ≤ (1 + ε₁ / 2) / W := by
    have : (1 + ε₁ / 2) * W⁻¹ = W⁻¹ + (ε₁ / 2) * W⁻¹ := by ring
    rw [div_eq_mul_inv, this]
    linarith
  have hzpos : 0 < z := lt_of_lt_of_le (div_pos (by linarith) hW) hlo
  have h1 : (1 - ε₁) * W ≤ z⁻¹ := by
    rw [le_inv_comm₀ (by nlinarith) hzpos]
    calc z ≤ (1 + ε₁ / 2) / W := hhi
      _ ≤ ((1 - ε₁) * W)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hW (by nlinarith)]
        have hfac : (1 + ε₁ / 2) * (1 - ε₁) ≤ 1 := by nlinarith [sq_nonneg ε₁]
        nlinarith [mul_le_mul_of_nonneg_right hfac hW.le]
  have h2 : z⁻¹ ≤ (1 + ε₁) * W := by
    rw [inv_le_comm₀ hzpos (by nlinarith)]
    calc ((1 + ε₁) * W)⁻¹ ≤ (1 - ε₁ / 2) / W := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by nlinarith) hW]
          have hfac : 1 ≤ (1 - ε₁ / 2) * (1 + ε₁) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hfac hW.le]
      _ ≤ z := hlo
  rw [abs_le]
  constructor <;> linarith

/-- Single-batch correctness of `sumEstimatorBatch`: for `k ≥ 2` with
`24 * n ≤ k * (k - 1) * ε₁^2`, the batch fails `|W̃ - W| ≤ ε₁ * W` with prob. at most `1/3`. -/
theorem sumEstimatorBatch_fail_le {n k : ℕ} {ε₁ : ℝ}
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) (hk2 : 2 ≤ k)
    (hk : 24 * (n : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * ε₁ ^ 2) :
    ((evalProp (sumEstimatorBatch k) w hw hW).toOuterMeasure
      {y : ℝ | ¬(|y - totalWeight w| ≤ ε₁ * totalWeight w)}).toReal ≤ 1 / 3 := by
  set μ := propSamplePMF w hw hW
  let g : Fin n → Fin n → ℝ := fun a b => if a = b ∧ 0 < w a then (w a)⁻¹ else 0
  let Z : (Fin k → Fin n) → ℝ := fun x =>
    (∑ i : Fin k, ∑ j : Fin k, if i < j then g (x i) (x j) else 0) / ((k.choose 2 : ℕ) : ℝ)
  have heval : evalProp (sumEstimatorBatch k) w hw hW =
      (Probability.PMF.iid μ k).map (fun x => (Z x)⁻¹) := by
    rw [sumEstimatorBatch, evalProp_map, evalProp_replicateFin, evalProp_query,
      Probability.PMF.iid_map, PMF.map_comp]
    rfl
  rw [heval, toOuterMeasure_map_toReal]
  have hsub : ((fun x : Fin k → Fin n => (Z x)⁻¹) ⁻¹'
        {y : ℝ | ¬(|y - totalWeight w| ≤ ε₁ * totalWeight w)}) ⊆
      {x : Fin k → Fin n | (ε₁ / 2) * (totalWeight w)⁻¹ < |Z x - (totalWeight w)⁻¹|} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    by_contra hle
    push Not at hle
    exact hx (inv_mem_approxEvent_of_abs_sub_le hW hε0 hε1 hle)
  have hτ : 0 < (ε₁ / 2) * (totalWeight w)⁻¹ := by positivity
  have hmarkov := pmf_markov_sq_lt_le (Probability.PMF.iid μ k)
    (fun x => Z x - (totalWeight w)⁻¹) hτ
  have hvar := invSum_collision_variance_le hk2 w hw hW
  have hch_eq : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h2 : (2 : ℕ) ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_ofNat]
  have hch_pos : (0 : ℝ) < ((k.choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2)
  calc ((Probability.PMF.iid μ k).toOuterMeasure
        ((fun x : Fin k → Fin n => (Z x)⁻¹) ⁻¹'
          {y : ℝ | ¬(|y - totalWeight w| ≤ ε₁ * totalWeight w)})).toReal
      ≤ ((Probability.PMF.iid μ k).toOuterMeasure
          {x : Fin k → Fin n |
            (ε₁ / 2) * (totalWeight w)⁻¹ < |Z x - (totalWeight w)⁻¹|}).toReal :=
        toOuterMeasure_toReal_mono _ hsub
    _ ≤ (∑ x : Fin k → Fin n,
          (Probability.PMF.iid μ k x).toReal * (Z x - (totalWeight w)⁻¹) ^ 2) /
          ((ε₁ / 2) * (totalWeight w)⁻¹) ^ 2 := hmarkov
    _ ≤ ((n : ℝ) / (((k.choose 2 : ℕ) : ℝ) * (totalWeight w) ^ 2)) /
          ((ε₁ / 2) * (totalWeight w)⁻¹) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 8 * (n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) * ε₁ ^ 2) := by
        rw [hch_eq]
        have hk1 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith
        field_simp [hW.ne', hε0.ne', hk1.ne']
        norm_num
    _ ≤ 1 / 3 := by
        have hden : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) * ε₁ ^ 2 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
          positivity
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
        linarith

/-- Batch sample count `⌈5 * √n / ε₁⌉ + 1` for `sumEstimator`. -/
noncomputable def sumBatchSize (n : ℕ) (ε₁ : ℝ) : ℕ :=
  Nat.ceil (5 * Real.sqrt (n : ℝ) / ε₁) + 1

/-- Median repetition count `⌈48 * log (1 / δ')⌉` for amplification to failure probability `δ'`. -/
noncomputable def medianRepCount (δ' : ℝ) : ℕ :=
  Nat.ceil (48 * Real.log (1 / δ'))

/-- Lower bound on `medianRepCount`: `48 * log (1 / δ') ≤ medianRepCount δ'`. -/
theorem le_medianRepCount (δ' : ℝ) : 48 * Real.log (1 / δ') ≤ (medianRepCount δ' : ℝ) :=
  Nat.le_ceil _

/-- Upper bound on `medianRepCount` for non-negative `48 * log (1 / δ')`. -/
theorem medianRepCount_lt {δ' : ℝ} (h0 : 0 ≤ 48 * Real.log (1 / δ')) :
    (medianRepCount δ' : ℝ) < 48 * Real.log (1 / δ') + 1 :=
  Nat.ceil_lt_add_one h0

/-- Self-contained Beretta–Tětek (`[BT2022]`) proportional-sampling sum estimator achieving
an `(ε₁, δ')`-estimate of `W = ∑ a, w a` using `O((√n / ε₁) * log (1 / δ'))` samples. -/
noncomputable def sumEstimator (n : ℕ) (ε₁ δ' : ℝ) :
    ProbOracleComp (PropSampleSpec n) ℝ :=
  medianAmplify (medianRepCount δ') (sumEstimatorBatch (sumBatchSize n ε₁))

/-- Query budget of `sumEstimator`. -/
theorem sumEstimator_isQueryBounded (n : ℕ) (ε₁ δ' : ℝ) :
    ProbOracleComp.IsQueryBounded (sumEstimator n ε₁ δ')
      (medianRepCount δ' * sumBatchSize n ε₁) :=
  medianAmplify_isQueryBounded sumEstimatorBatch_isQueryBounded

/-- Correctness of `sumEstimator`: for `n ≥ 1`, `ε₁ ∈ (0, 1)`, `δ' > 0`, `sumEstimator n ε₁ δ'`
fails `(1 - ε₁) * W ≤ W̃ ≤ (1 + ε₁) * W` with probability at most `δ'`. -/
theorem sumEstimator_fail_le {n : ℕ} {ε₁ δ' : ℝ}
    (w : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hW : 0 < totalWeight w)
    (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) (hδ' : 0 < δ') :
    ((evalProp (sumEstimator n ε₁ δ') w hw hW).toOuterMeasure
      (approxEvent (totalWeight w) ε₁)ᶜ).toReal ≤ δ' := by
  have hn : 1 ≤ n := card_pos_of_totalWeight_pos hW
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have h5 : (5 : ℝ) ≤ 5 * Real.sqrt (n : ℝ) / ε₁ := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hceil : 5 * Real.sqrt (n : ℝ) / ε₁ ≤ (Nat.ceil (5 * Real.sqrt (n : ℝ) / ε₁) : ℝ) :=
    Nat.le_ceil _
  have hk2 : 2 ≤ sumBatchSize n ε₁ := by
    dsimp only [sumBatchSize]
    have h1 : (1 : ℝ) ≤ (Nat.ceil (5 * Real.sqrt (n : ℝ) / ε₁) : ℝ) := by linarith
    have h1N : 1 ≤ Nat.ceil (5 * Real.sqrt (n : ℝ) / ε₁) := by exact_mod_cast h1
    omega
  have hk_bound : 24 * (n : ℝ) ≤
      (sumBatchSize n ε₁ : ℝ) * ((sumBatchSize n ε₁ : ℝ) - 1) * ε₁ ^ 2 := by
    have hk_sub : 5 * Real.sqrt (n : ℝ) / ε₁ ≤ (sumBatchSize n ε₁ : ℝ) - 1 := by
      simp only [sumBatchSize, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact hceil
    have hk_ge : 5 * Real.sqrt (n : ℝ) / ε₁ ≤ (sumBatchSize n ε₁ : ℝ) := by linarith
    have hprod : (5 * Real.sqrt (n : ℝ) / ε₁) ^ 2 ≤
        (sumBatchSize n ε₁ : ℝ) * ((sumBatchSize n ε₁ : ℝ) - 1) := by
      rw [sq]
      exact mul_le_mul hk_ge hk_sub (by positivity) (by linarith)
    have hsq : (5 * Real.sqrt (n : ℝ) / ε₁) ^ 2 * ε₁ ^ 2 = 25 * (n : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ))]
      field_simp [hε0.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg ε₁)
    linarith
  have hv : 48 * Real.log (1 / δ') ≤ (medianRepCount δ' : ℝ) := Nat.le_ceil _
  have hev : (approxEvent (totalWeight w) ε₁)ᶜ =
      {y : ℝ | ¬(|y - totalWeight w| ≤ ε₁ * totalWeight w)} := by
    ext y
    simp [mem_approxEvent_iff_abs_sub_le]
  rw [hev]
  exact medianAmplify_fail_le (sumEstimatorBatch (sumBatchSize n ε₁)) w hw hW hδ' hv
    (sumEstimatorBatch_fail_le w hw hW hε0 hε1 hk2 hk_bound)

/-- Explicit upper bound on the query count of `sumEstimator` for `n ≥ 1`, `ε₁ ∈ (0, 1)`,
`δ' ∈ (0, 1/2]`: at most `350 * (√n / ε₁) * log (1 / δ')`. -/
theorem sumEstimator_query_le {n : ℕ} {ε₁ δ' : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε₁) (hε1 : ε₁ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1 / 2) :
    ((medianRepCount δ' * sumBatchSize n ε₁ : ℕ) : ℝ) ≤
      350 * (Real.sqrt (n : ℝ) / ε₁) * Real.log (1 / δ') := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / δ') := by
    have h2 : (2 : ℝ) ≤ 1 / δ' := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hlog_ge : Real.log 2 ≤ Real.log (1 / δ') := Real.log_le_log (by norm_num) h2
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    linarith
  have hratio1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) / ε₁ := by
    rw [le_div_iff₀ hε0]
    linarith
  have hv_le : (medianRepCount δ' : ℝ) ≤ 50 * Real.log (1 / δ') := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 48 * Real.log (1 / δ'))
    dsimp only [medianRepCount]
    linarith
  have hk_le : (sumBatchSize n ε₁ : ℝ) ≤ 7 * (Real.sqrt (n : ℝ) / ε₁) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt (n : ℝ) / ε₁)
    simp only [sumBatchSize, Nat.cast_add, Nat.cast_one]
    have : 5 * Real.sqrt (n : ℝ) / ε₁ = 5 * (Real.sqrt (n : ℝ) / ε₁) := by ring
    linarith
  rw [Nat.cast_mul]
  calc (medianRepCount δ' : ℝ) * (sumBatchSize n ε₁ : ℝ)
      ≤ (50 * Real.log (1 / δ')) * (7 * (Real.sqrt (n : ℝ) / ε₁)) :=
        mul_le_mul hv_le hk_le (Nat.cast_nonneg _) (by linarith)
    _ = 350 * (Real.sqrt (n : ℝ) / ε₁) * Real.log (1 / δ') := by ring

end Papers.arxiv_2502_15333
