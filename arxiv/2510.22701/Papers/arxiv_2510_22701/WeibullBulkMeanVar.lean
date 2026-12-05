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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_22701.ExpConcentration
import Papers.arxiv_2510_22701.ExpTailBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.WeibullCritVariance
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullTailVariance
import Papers.arxiv_2510_22701.WeibullTypicalMoments
import Papers.arxiv_2510_22701.WeibullVariance

/-!
# Weibull Bulk Mean and Variance Ratios

Cutoff asymptotics, harmonic power-sum estimates, and the mean and variance ratio limits
$\mathbb{E} W_{n,2} / \mathbb{E} C_{n,n}^{\mathrm{Wei}} \to 1$ and
$\mathrm{Var}(W_{n,2}) / \mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to 1$ from Theorem 5.3 for both
$d > 2$ (with
$\log^4 n \le \kappa_n \ll n^{(d - 2)/(2(d - 1))}$) and the critical dimension $d = 2$
(with $\log^4 n \le \kappa_n$ and $\log \kappa_n / \log n \to 0$), proved under standard Lean
axioms (`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.sum_Icc_rpow_neg_two_div_le`,
  `Papers.arxiv_2510_22701.tendsto_sum_Icc_rpow_neg_four_div_zero`: integral-test upper bounds
  on $\sum_{k=1}^n k^{-2/d}$ and $\sum_{k=1}^n k^{-4/d} = o(n^{2(1-2/d)})$ for $d > 2$.
* `Papers.arxiv_2510_22701.kappa_asymptotics`,
  `Papers.arxiv_2510_22701.kappa_asymptotics_two`,
  `Papers.arxiv_2510_22701.eventually_cutoff_bounds`: growth and ordering bounds on
  $\lambda_n$ and $m_n = n - \kappa_n$ for $d > 2$ and $d = 2$.
* `Papers.arxiv_2510_22701.tendsto_integral_bulkCost_div_weibull`,
  `Papers.arxiv_2510_22701.tendsto_integral_bulkCost_div_weibull_two`: mean ratio
  $\mathbb{E} W_{n,2} / \mathbb{E} C_{n,n}^{\mathrm{Wei}} \to 1$ for $d > 2$ and
  $d = 2$.
* `Papers.arxiv_2510_22701.tendsto_variance_bulkCost_div_variance_weibull`,
  `Papers.arxiv_2510_22701.tendsto_variance_bulkCost_div_variance_weibull_two`: variance ratio
  $\mathrm{Var}(W_{n,2}) / \mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to 1$ for $d > 2$
  and $d = 2$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 5: Theorem 5.3, equation `\label{mnv}`, and
cutoff/harmonic-sum estimates used for `\label{clt}` (both $d > 2$ and $d = 2$).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Harmonic Power-Sum Estimates -/

private lemma rpow_sub_one_le_mvt {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤
      -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ q) _
    (by exact_mod_cast Nat.lt_succ_self j : (j : ℝ) < ((j + 1 : ℕ) : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q
      (Or.inl (lt_of_lt_of_le hj_pos hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hj_pos hx.1).ne'))
  rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hslope
  calc ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hj_pos hc.1) hc.2.le (sub_nonpos.mpr hq1)
    _ = (1 / q) * (q * c ^ (q - 1)) := by field_simp
    _ = -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by rw [hslope]; ring

private lemma sum_Icc_succ_le_sub {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℝ)
    (hterm : ∀ j : ℕ, a ≤ j → j < b → f (j + 1) ≤ g j - g (j + 1)) :
    ∑ j ∈ Finset.Icc (a + 1) b, f j ≤ g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [ih fun j hj1 hj2 ↦ hterm j hj1 (by omega), hterm b hab (Nat.lt_succ_self b)]

/-- Integral-test upper bound $\sum_{k=1}^n k^{-2/d} \le \frac{1}{1 - 2/d} n^{1 - 2/d}$ for
$d > 2$. -/
theorem sum_Icc_rpow_neg_two_div_le {d : ℝ} (hd : 2 < d) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(2 : ℝ) / d) ≤
      1 / (1 - 2 / d) * (n : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 - 2 / d
  have hq_pos : 0 < q := by dsimp [q]; linarith [(div_lt_one hd0).mpr hd]
  have hq_lt1 : q < 1 := by dsimp [q]; linarith [div_pos two_pos hd0]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · exact (sum_Icc_succ_le_sub (Nat.zero_le n)
      (fun j ↦ (j : ℝ) ^ (-(2 : ℝ) / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j _ _ ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp only [Nat.cast_one, Nat.cast_zero, Real.one_rpow, Real.zero_rpow hq_pos.ne',
            mul_zero, sub_neg_eq_add, zero_add, mul_one]
          exact (one_le_div hq_pos).mpr hq_lt1.le
        · rw [show -(2 : ℝ) / d = q - 1 by dsimp [q]; ring]
          exact rpow_sub_one_le_mvt hq_pos.ne' hq_lt1.le hj_pos).trans_eq
      (by dsimp [q]; rw [Nat.cast_zero, Real.zero_rpow hq_pos.ne']; ring)

/-- For $d > 2$, $(\sum_{k=1}^n k^{-4/d}) / n^{2(1 - 2/d)} \to 0$ as $n \to \infty$. -/
theorem tendsto_sum_Icc_rpow_neg_four_div_zero {d : ℝ} (hd : 2 < d) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d)) / (n : ℝ) ^ (2 * (1 - 2 / d)))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have h12d : 0 < 1 - 2 / d := by linarith [(div_lt_one hd0).mpr hd]
  rcases lt_trichotomy d 4 with hd4 | rfl | hd4
  · let q : ℝ := 1 - 4 / d
    have hq_neg : q < 0 := by dsimp [q]; linarith [(one_lt_div hd0).mpr hd4]
    let B : ℝ := 1 + 1 / (4 / d - 1)
    have hB_pos : 0 < B := by
      have : 0 < 4 / d - 1 := by dsimp [q] at hq_neg; linarith
      positivity
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) ≤ B := fun n hn1 ↦ by
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      have htail := sum_Icc_succ_le_sub hn1
        (fun j ↦ (j : ℝ) ^ (-(4 : ℝ) / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j hj _ ↦ by
          rw [show -(4 : ℝ) / d = q - 1 by dsimp [q]; ring]
          exact rpow_sub_one_le_mvt hq_neg.ne (by linarith) hj
      have hneg_q : -(1 / q) = 1 / (4 / d - 1) := by
        dsimp [q]; rw [one_div, one_div, ← inv_neg, neg_sub]
      have hg_end : 0 ≤ -(1 / q) * (n : ℝ) ^ q :=
        mul_nonneg (hneg_q ▸ div_nonneg zero_le_one (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have h1_eq : -(1 / q) * ((1 : ℕ) : ℝ) ^ q = 1 / (4 / d - 1) := by
        rw [Nat.cast_one, Real.one_rpow, mul_one, hneg_q]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by positivity :
        0 < 2 * (1 - 2 / d))).comp tendsto_natCast_atTop_atTop).const_mul B)
      (Filter.Eventually.of_forall fun n ↦ div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    refine (div_le_div_of_nonneg_right (hbound n hn1) (Real.rpow_nonneg hnr.le _)).trans_eq ?_
    rw [div_eq_mul_inv, Real.rpow_neg hnr.le]
  · have hbound : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / 4) ≤ 1 + Real.log (n : ℝ) := fun n hn1 ↦ by
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      have htail := sum_Icc_succ_le_sub hn1
        (fun j ↦ (j : ℝ) ^ (-(4 : ℝ) / 4)) (fun j ↦ -Real.log (j : ℝ)) fun j hj _ ↦ by
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
          rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
          have hinv : ((j + 1 : ℕ) : ℝ) ^ (-(4 : ℝ) / 4) =
              1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
            rw [show -(4 : ℝ) / 4 = -1 by norm_num, Real.rpow_neg_one]
            push_cast; field_simp; ring
          linarith
      simp only [Nat.cast_one, Real.log_one, neg_zero, sub_neg_eq_add, zero_add] at htail
      linarith
    have hlog_div : Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Real.rpow_one, Function.comp_def] using
          ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).tendsto_div_nhds_zero).comp
            tendsto_natCast_atTop_atTop
      simpa only [add_div, add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
      (Filter.Eventually.of_forall fun n ↦ div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hpow : (n : ℝ) ^ (2 * (1 - 2 / (4 : ℝ))) = (n : ℝ) := by
      rw [show 2 * (1 - 2 / (4 : ℝ)) = 1 by norm_num, Real.rpow_one]
    rw [hpow]
    exact div_le_div_of_nonneg_right (hbound n hn1) (Nat.cast_nonneg n)
  · let q : ℝ := 1 - 4 / d
    have hq_pos : 0 < q := by dsimp [q]; linarith [(div_lt_one hd0).mpr hd4]
    have hq_lt1 : q < 1 := by dsimp [q]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hd0]
    have hbound : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(4 : ℝ) / d) ≤ (1 / q) * (n : ℝ) ^ q := fun n _ ↦ by
      exact (sum_Icc_succ_le_sub (Nat.zero_le n)
        (fun j ↦ (j : ℝ) ^ (-(4 : ℝ) / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j _ _ ↦ by
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · simp only [Nat.cast_one, Nat.cast_zero, Real.one_rpow, Real.zero_rpow hq_pos.ne',
              mul_zero, sub_neg_eq_add, zero_add, mul_one]
            exact (one_le_div hq_pos).mpr hq_lt1.le
          · rw [show -(4 : ℝ) / d = q - 1 by dsimp [q]; ring]
            exact rpow_sub_one_le_mvt hq_pos.ne' hq_lt1.le hj_pos).trans_eq
        (by rw [Nat.cast_zero, Real.zero_rpow hq_pos.ne']; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / q))
      (Filter.Eventually.of_forall fun n ↦ div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    refine (div_le_div_of_nonneg_right (hbound n hn1) (Real.rpow_nonneg hnr.le _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hnr,
      show q - 2 * (1 - 2 / d) = -1 by dsimp [q]; ring, Real.rpow_neg_one, one_div]

/-! ### Cutoff Asymptotics and Mean/Variance Ratios -/

/-- Basic asymptotic consequences of $\log^4 n \le \kappa_n \ll n^{(d-2)/(2(d-1))}$ for $d > 2$. -/
theorem kappa_asymptotics {d : ℝ} (hd : 2 < d) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ) ^ (1 - 1 / d)) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  let q : ℝ := (d - 2) / (2 * (d - 1))
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  have hq_lt_half : q < 1 / 2 := by
    dsimp [q]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hq_lt1 : q < 1 := hq_lt_half.trans (by norm_num)
  have h1d_gt_half : 1 / 2 < 1 - 1 / d := by
    have : 1 / d < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hd
    linarith
  have hq_lt_1d : q < 1 - 1 / d := hq_lt_half.trans h1d_gt_half
  have hlog4_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 4) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun _ ↦ Real.rpow_natCast _ 4
  have hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hκ_log hlog4_top
  have hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (q - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - q)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          dsimp [Function.comp_def]; congr 1; ring
    have hmul := hκ_lil.mul hr
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_mul_comm, ← Real.rpow_sub hnr, sub_sub_cancel_left, Real.rpow_neg_one, inv_mul_eq_div]
  have hκ_mean : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ) ^ (1 - 1 / d)) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (q - (1 - 1 / d))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - 1 / d) - q)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          dsimp [Function.comp_def]; congr 1; ring
    have hmul := hκ_lil.mul hr
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_mul_comm, ← Real.rpow_sub hnr, sub_sub_cancel_left, Real.rpow_neg hnr.le,
      inv_mul_eq_div]
  exact ⟨hκ_top, hκ_div, hκ_mean⟩

/-- Basic asymptotic consequences of $\log^4 n \le \kappa_n$ and $\log \kappa_n / \log n \to 0$
for the critical case $d = 2$. -/
theorem kappa_asymptotics_two {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_log_div : Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ) ^ (1 - 1 / (2 : ℝ))) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog4_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 4) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4)).comp hlog_top).congr
      fun _ ↦ Real.rpow_natCast _ 4
  have hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hκ_log hlog4_top
  have hκ_lt : ∀ᶠ n : ℕ in atTop, (κ n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1, hκ_log,
      hκ_log_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      n hn2 hlog1 hlog4 hdiv
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hκ_pos : (0 : ℝ) < (κ n : ℝ) :=
      lt_of_lt_of_le zero_lt_one ((one_le_pow₀ hlog1).trans hlog4)
    have hlog_lt : Real.log (κ n : ℝ) < Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
      rw [Real.log_rpow hnr]
      exact (div_lt_iff₀ hlog_pos).mp hdiv
    simpa only [Real.exp_log hκ_pos, Real.exp_log (Real.rpow_pos_of_pos hnr _)] using
      Real.exp_lt_exp.mpr hlog_lt
  have hκ_mean : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ) ^ (1 - 1 / (2 : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    filter_upwards [eventually_ge_atTop 1, hκ_lt] with n hn1 hlt
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    refine (div_le_div_of_nonneg_right hlt.le (Real.rpow_nonneg hnr.le _)).trans_eq ?_
    dsimp [Function.comp_def]
    rw [← Real.rpow_sub hnr]
    congr 1; norm_num
  have hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1, hκ_lt] with n hn1 hlt
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    refine (div_le_div_of_nonneg_right hlt.le hnr.le).trans_eq ?_
    dsimp [Function.comp_def]
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hnr]
    congr 1; norm_num
  exact ⟨hκ_top, hκ_div, hκ_mean⟩

private lemma lambdaCutoff_div_tendsto_zero {α : ℝ} (hα : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (lambdaCutoff α n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 + α - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [Function.comp_def]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hr.add tendsto_one_div_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [lambdaCutoff_def]
  exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hnR.le).trans_eq
    (by rw [add_div, Real.rpow_sub hnR, Real.rpow_one])

/-- Eventual ordering bounds $1 \le \lambda_n \le n - \kappa_n \le n$ and $\lambda_n / n < 1/4$
when $\alpha < 1/2$ and $\kappa_n / n \to 0$. -/
theorem eventually_cutoff_bounds {α : ℝ} (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ lambdaCutoff α n ∧ lambdaCutoff α n ≤ bulkCutoff n (κ n) ∧
        bulkCutoff n (κ n) ≤ n ∧ (lambdaCutoff α n : ℝ) / (n : ℝ) < 1 / 4 := by
  filter_upwards [eventually_ge_atTop 4,
    (lambdaCutoff_div_tendsto_zero hα).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn4 hlam_q hκ_q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_lt : (lambdaCutoff α n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hlam_q
  have hκ_lt : (κ n : ℝ) < 1 / 4 * (n : ℝ) := (div_lt_iff₀ hnR).mp hκ_q
  have hsum_le : lambdaCutoff α n + κ n ≤ n := by
    exact_mod_cast (by push_cast; linarith : ((lambdaCutoff α n + κ n : ℕ) : ℝ) ≤ (n : ℝ))
  refine ⟨by omega, ?_, by rw [bulkCutoff_def]; omega, by simp [bulkCutoff_def], hlam_q⟩
  rw [lambdaCutoff_def]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnR _)).ne'

private lemma integral_weibullMatchedCost_le_rpow {n k : ℕ} {d : ℝ} (hd : 1 < d) :
    ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n ≤
      (expMean n k) ^ (1 / d) := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < 1 / d := div_pos one_pos hd0
  have hp1 : 1 / d ≤ 1 := div_le_one_of_le₀ hd.le hd0.le
  have hZ_int : Integrable (expMatchedCost (n := n) k) (expResampleMeasure n) :=
    (integrable_expMatchedCost_rpow one_pos k).congr
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)
  have hZr_int : Integrable ((fun x : ℝ ↦ x ^ (1 / d)) ∘ expMatchedCost (n := n) k)
      (expResampleMeasure n) :=
    integrable_expMatchedCost_rpow hp0 k
  have hjen := (Real.concaveOn_rpow hp0.le hp1).le_map_integral
    (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
    (ae_nonneg_expMatchedCost k) hZ_int hZr_int
  rw [integral_expMatchedCost] at hjen
  simpa only [Function.comp_def, ← weibullMatchedCost_def] using hjen

private lemma tendsto_integral_bulkCost_div_weibull_of_kappa {d α : ℝ} (hd1 : 1 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_mean : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ) ^ (1 - 1 / d)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, bulkCost (n := n) d α (κ n) ω ∂expResampleMeasure n) /
          ∫ ω, totalMatchingCost ω
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      atTop (𝓝 1) := by
  let _ := hα0
  have hd0 : 0 < d := by linarith
  have hL_pos : 0 < Real.pi / (d * Real.sin (Real.pi / d)) := by
    have hsin : 0 < Real.sin (Real.pi / d) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos hd0) ((div_lt_iff₀ hd0).mpr (by nlinarith [Real.pi_pos]))
    positivity
  have htot : Tendsto (fun n : ℕ ↦
      (∫ ω, ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω ∂expResampleMeasure n) /
        (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) :=
    tendsto_integral_sum_weibullMatchedCost hd1
  have hcheap : Tendsto (fun n : ℕ ↦
      (∫ ω, cheapCost (n := n) d α ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using (lambdaCutoff_div_tendsto_zero hα).const_mul ((2 : ℝ) ^ (1 / d)))
      (Filter.Eventually.of_forall fun n ↦ div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      ?_
    · refine integral_nonneg_of_ae ?_
      have hall := ae_all_iff.mpr fun k ↦ ae_nonneg_expMatchedCost (n := n) k
      filter_upwards [hall] with ω hω
      rw [cheapCost_def]
      exact Finset.sum_nonneg fun k _ ↦ by
        rw [weibullMatchedCost_def]; exact Real.rpow_nonneg (hω k) _
    · filter_upwards [eventually_cutoff_bounds hα hκ_div] with
        n ⟨hn2, _, _, _, hlam_q⟩
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlam_lt : (lambdaCutoff α n : ℝ) < (n : ℝ) / 4 := by
        linarith [(div_lt_iff₀ hnr).mp hlam_q]
      rw [funext (cheapCost_def (n := n) d α), integral_finsetSum _ fun k _ ↦
        (memLp_weibullMatchedCost hd0 n k 2 (by simp)).integrable one_le_two]
      have hterm : ∀ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
          ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n ≤
            (2 : ℝ) ^ (1 / d) * (n : ℝ) ^ (-(1 / d)) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hkn : k < n := by
          have : (k : ℝ) < (n : ℝ) / 4 := lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hlam_lt
          exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ))
        have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          have : (k : ℝ) < (n : ℝ) / 4 := lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hlam_lt
          rw [Nat.cast_sub hkn.le]; linarith
        have hup : expMean n k ≤ 2 / (n : ℝ) := by
          have h1 := (expMean_upper_bound hk.1 hkn).trans (sub_le_self _ (by positivity))
          exact h1.trans ((one_div_le_one_div_of_le (by positivity) hnk_ge).trans_eq (by ring))
        calc ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n
            ≤ (expMean n k) ^ (1 / d) := integral_weibullMatchedCost_le_rpow hd1
          _ ≤ (2 / (n : ℝ)) ^ (1 / d) :=
              Real.rpow_le_rpow (expMean_nonneg n k) hup (div_pos one_pos hd0).le
          _ = (2 : ℝ) ^ (1 / d) * (n : ℝ) ^ (-(1 / d)) := by
              rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (by positivity),
                Real.inv_rpow hnr.le, ← Real.rpow_neg hnr.le]
      have hsum : ∑ k ∈ Finset.Icc 1 (lambdaCutoff α n - 1),
            ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n ≤
          (lambdaCutoff α n : ℝ) * ((2 : ℝ) ^ (1 / d) * (n : ℝ) ^ (-(1 / d))) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      refine (div_le_div_of_nonneg_right hsum (Real.rpow_nonneg hnr.le _)).trans_eq ?_
      rw [mul_div_assoc, mul_div_assoc, ← Real.rpow_sub hnr,
        show -(1 / d) - (1 - 1 / d) = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
      ring_nf
  have hexp : Tendsto (fun n : ℕ ↦
      (∫ ω, expensiveCost (n := n) d (κ n) ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hκ_mean.const_mul ((Real.pi ^ 2 / 6) ^ (1 / d)))
      (Filter.Eventually.of_forall fun n ↦ div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      ?_
    · refine integral_nonneg_of_ae ?_
      have hall := ae_all_iff.mpr fun k ↦ ae_nonneg_expMatchedCost (n := n) k
      filter_upwards [hall] with ω hω
      rw [expensiveCost_def]
      exact Finset.sum_nonneg fun k _ ↦ by
        rw [weibullMatchedCost_def]; exact Real.rpow_nonneg (hω k) _
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [funext (expensiveCost_def (n := n) d (κ n)), integral_finsetSum _ fun k _ ↦
        (memLp_weibullMatchedCost hd0 n k 2 (by simp)).integrable one_le_two]
      have hterm : ∀ k ∈ Finset.Icc (bulkCutoff n (κ n) + 1) n,
          ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n ≤
            (Real.pi ^ 2 / 6) ^ (1 / d) := fun k _ ↦
        (integral_weibullMatchedCost_le_rpow hd1).trans
          (Real.rpow_le_rpow (expMean_nonneg n k) (expMean_le_pi_sq_div_six n k)
            (div_pos one_pos hd0).le)
      have hcard : ((Finset.Icc (bulkCutoff n (κ n) + 1) n).card : ℝ) ≤ (κ n : ℝ) := by
        rw [Nat.card_Icc, bulkCutoff_def]
        exact_mod_cast (by omega : n + 1 - (n - κ n + 1) ≤ κ n)
      have hsum : ∑ k ∈ Finset.Icc (bulkCutoff n (κ n) + 1) n,
            ∫ ω, weibullMatchedCost (n := n) d k ω ∂expResampleMeasure n ≤
          (κ n : ℝ) * (Real.pi ^ 2 / 6) ^ (1 / d) :=
        (Finset.sum_le_sum hterm).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity))
      exact (div_le_div_of_nonneg_right hsum (Real.rpow_nonneg hnr.le _)).trans_eq (by ring_nf)
  have hbulk : Tendsto (fun n : ℕ ↦
      (∫ ω, bulkCost (n := n) d α (κ n) ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) := by
    have hdiff := (htot.sub hcheap).sub hexp
    rw [sub_zero, sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_cutoff_bounds hα hκ_div] with n ⟨_, hlam1, hlam_b, hbn, _⟩
    have h1 := (memLp_cheapCost hd0 α n 2 (by simp)).integrable one_le_two
    have h2 := (memLp_bulkCost_p hd0 α n (κ n) 2 (by simp)).integrable one_le_two
    have h3 := (memLp_expensiveCost hd0 n (κ n) 2 (by simp)).integrable one_le_two
    have hsplit : (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω) =
        fun ω ↦ cheapCost d α ω + bulkCost d α (κ n) ω + expensiveCost d (κ n) ω :=
      funext (sum_weibullMatchedCost_eq_cheap_add_bulk_add_expensive d α hlam1
        (le_trans (Nat.sub_le _ _) hlam_b) hbn)
    rw [hsplit, integral_add (f := fun ω ↦ cheapCost d α ω + bulkCost d α (κ n) ω)
      (g := expensiveCost d (κ n)) (h1.add h2) h3,
      integral_add (f := cheapCost d α) (g := bulkCost d α (κ n)) h1 h2]
    ring
  have hwei : Tendsto (fun n : ℕ ↦
      (∫ ω, totalMatchingCost ω
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
        (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) :=
    tendsto_integral_totalMatchingCost_weibull hd1
  have hratio := hbulk.div hwei hL_pos.ne'
  rw [div_self hL_pos.ne'] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnr : (n : ℝ) ^ (1 - 1 / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).ne'
  exact div_div_div_cancel_right₀ hnr _ _

/-- Mean ratio in **Theorem 5.3**: for $d > 2$, $0 < \alpha < 1/2$,
and $(\log n)^4 \le \kappa_n \ll n^{(d-2)/(2(d-1))}$,
$\mathbb{E} W_{n,2} / \mathbb{E} C_{n,n}^{\mathrm{Wei}} \to 1$. -/
theorem tendsto_integral_bulkCost_div_weibull {d α : ℝ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, bulkCost (n := n) d α (κ n) ω ∂expResampleMeasure n) /
          ∫ ω, totalMatchingCost ω
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      atTop (𝓝 1) := by
  obtain ⟨_, hκ_div, hκ_mean⟩ := kappa_asymptotics hd hκ_log hκ_lil
  exact tendsto_integral_bulkCost_div_weibull_of_kappa (by linarith) hα0 hα hκ_div hκ_mean

/-- Mean ratio in **Theorem 5.3** (`\label{Tclt1}`, critical regime $d = 2$):
for $0 < \alpha < 1/2$, $(\log n)^4 \le \kappa_n$ eventually, and $\log \kappa_n / \log n \to 0$,
$\mathbb{E} W_{n,2} / \mathbb{E} C_{n,n}^{\mathrm{Wei}} \to 1$. -/
theorem tendsto_integral_bulkCost_div_weibull_two {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {κ : ℕ → ℕ} (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_log_div : Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, bulkCost (n := n) 2 α (κ n) ω ∂expResampleMeasure n) /
          ∫ ω, totalMatchingCost ω
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n)
      atTop (𝓝 1) := by
  obtain ⟨_, hκ_div, hκ_mean⟩ := kappa_asymptotics_two hκ_log hκ_log_div
  exact tendsto_integral_bulkCost_div_weibull_of_kappa one_lt_two hα0 hα hκ_div hκ_mean

/-- Variance ratio in **Theorem 5.3**: for $d > 2$,
$0 < \alpha < 1/2$, and $(\log n)^4 \le \kappa_n \ll n^{(d-2)/(2(d-1))}$,
$\mathrm{Var}(W_{n,2}) / \mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to 1$. -/
theorem tendsto_variance_bulkCost_div_variance_weibull {d α : ℝ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_lil : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) ^ ((d - 2) / (2 * (d - 1))))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        Var[bulkCost (n := n) d α (κ n); expResampleMeasure n] /
          Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n])
      atTop (𝓝 1) := by
  obtain ⟨hκ_top, hκ_div, _⟩ := kappa_asymptotics hd hκ_log hκ_lil
  have hnum := tendsto_variance_bulkCost_div hd hα0 hα hκ_top hκ_log hκ_div
  have hden := tendsto_variance_totalMatchingCost_weibull_div hd
  have hgam := gammaConst_pos hd
  have hratio := hnum.div hden hgam.ne'
  rw [div_self hgam.ne'] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnr : (n : ℝ) ^ (1 - 2 / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).ne'
  exact div_div_div_cancel_right₀ hnr _ _

/-- Variance ratio in **Theorem 5.3** (`\label{Tclt1}`, critical regime $d = 2$):
for $0 < \alpha < 1/2$, $(\log n)^4 \le \kappa_n$ eventually, and $\log \kappa_n / \log n \to 0$,
$\mathrm{Var}(W_{n,2}) / \mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to 1$. -/
theorem tendsto_variance_bulkCost_div_variance_weibull_two {α : ℝ} (hα0 : 0 < α)
    (hα : α < 1 / 2) {κ : ℕ → ℕ}
    (hκ_log : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 4 ≤ (κ n : ℝ))
    (hκ_log_div : Tendsto (fun n : ℕ ↦ Real.log (κ n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        Var[bulkCost (n := n) 2 α (κ n); expResampleMeasure n] /
          Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n])
      atTop (𝓝 1) := by
  obtain ⟨hκ_top, hκ_div, _⟩ := kappa_asymptotics_two hκ_log hκ_log_div
  have hnum := tendsto_variance_bulkCost_div_two hα0 hα hκ_top hκ_log hκ_div hκ_log_div
  have hden := tendsto_variance_totalMatchingCost_weibull_div_two
  have hnine : (1 / 9 : ℝ) ≠ 0 := by norm_num
  have hratio := hnum.div hden hnine
  rw [div_self hnine] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hlog : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact div_div_div_cancel_right₀ hlog _ _

end Papers.arxiv_2510_22701
