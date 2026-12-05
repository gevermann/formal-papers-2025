module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tserendorj Batbold, "On the $\ell_p$ and
   $\ell_{p,q}$ norms of Cauchy-Toeplitz matrices", arXiv:2501.17566 (v1),
   https://arxiv.org/abs/2501.17566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17566.CriticalRoots
public import Papers.arxiv_2501_17566.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mixed-Norm Asymptotics, Critical Dimension Thresholds, and Size-Dependent $\ell_p$ Bounds

This module formalizes the mixed-norm monotonicity and asymptotic limit of $n^{-1} \|T_n\|_{p,1}$,
the critical dimension thresholds $N_{1,p}$ and $N_{2,p}$ for $1 < p < \mu$, and the size-dependent
two-sided $\ell_p$ bounds on the Cauchy–Toeplitz matrix $T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$ in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_17566.inv_mul_matrixMixedNorm_one_lt_succ`,
  `Papers.arxiv_2501_17566.inv_mul_matrixMixedNorm_one_lt_of_lt`,
  `Papers.arxiv_2501_17566.inv_mul_matrixMixedNorm_one_le_succ`,
  `Papers.arxiv_2501_17566.tendsto_inv_mul_matrixMixedNorm_one`, and
  `Papers.arxiv_2501_17566.tendsto_scaledLpNorm_cauchyToeplitz`: strict monotonicity of
  $n^{-1} \|T_n\|_{p,1}$ for $p \ge 1$ and the common asymptotic limit
  $2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$ of both $n^{-1} \|T_n\|_{p,1}$ and $n^{-1/p} \|T_n\|_p$ for
  $p > 1$.
* `Papers.arxiv_2501_17566.scaledLpNorm_cauchyToeplitz_lt_zeta_bound`,
  `Papers.arxiv_2501_17566.two_le_and_scaledLpNorm_lt_zeta_bound`, and
  `Papers.arxiv_2501_17566.bozkurt_lower_bound_fails_near_one`: the sharp two-sided size-free
  range $[2, 2^{1/p} ((2^p - 1) \zeta(p))^{1/p})$ for $n^{-1/p} \|T_n\|_p$ and the failure of
  Bozkurt's lower bound near $p = 1^+$.
* `Papers.arxiv_2501_17566.scaledLpNorm_seven_lt_bozkurtUpperRhs`,
  `Papers.arxiv_2501_17566.thresholdN1`, `Papers.arxiv_2501_17566.seven_le_thresholdN1`,
  `Papers.arxiv_2501_17566.thresholdN2`, and
  `Papers.arxiv_2501_17566.thresholdN1_le_thresholdN2`: the unique integer crossing thresholds
  $N_{1,p} \ge 7$ and $N_{2,p} \ge N_{1,p}$ for $1 < p < \mu$.
* `Papers.arxiv_2501_17566.cauchyToeplitzLowerCorr`,
  `Papers.arxiv_2501_17566.cauchyToeplitzUpperCorr`,
  `Papers.arxiv_2501_17566.scaledLpNorm_cauchyToeplitz_gt_and_lt`, and
  `Papers.arxiv_2501_17566.cauchyToeplitz_upper_bound_lt_zeta_bound`: the size-dependent two-sided
  bounds on $n^{-1/p} \|T_n\|_p$ for $n \ge 2$, $p > 1$, and strict improvement over the asymptotic
  upper bound.

## Source correspondence

From `main.tex` (`arXiv:2501.17566v1`):
* Display `\label{bozkurteq1}` and subsequent $p \to 1^+$ remark —
  `scaledLpNorm_cauchyToeplitz_lt_zeta_bound`, `two_le_and_scaledLpNorm_lt_zeta_bound`, and
  `bozkurt_lower_bound_fails_near_one`.
* Lemma 4 —
  `inv_mul_matrixMixedNorm_one_lt_succ`, `inv_mul_matrixMixedNorm_one_lt_of_lt`,
  `inv_mul_matrixMixedNorm_one_le_succ`, and `tendsto_inv_mul_matrixMixedNorm_one`.
* Remark 1 and $N_{1,p} \ge 7$ in `\label{mainthm2}` —
  `tendsto_scaledLpNorm_cauchyToeplitz`, `two_le_and_scaledLpNorm_lt_zeta_bound`,
  `scaledLpNorm_seven_lt_bozkurtUpperRhs`, `existsUnique_thresholdN1`, `thresholdN1`,
  `seven_le_thresholdN1`, and `thresholdN1_spec`.
* Remark 2 — `existsUnique_thresholdN2`, `thresholdN2`,
  `thresholdN1_le_thresholdN2`, and `thresholdN2_spec`.
* Theorem 2 — `cauchyToeplitzLowerCorr`,
  `cauchyToeplitzUpperCorr`, `cauchyToeplitz_lower_radicand_pos`,
  `cauchyToeplitz_upper_radicand_pos`, and `scaledLpNorm_cauchyToeplitz_gt_and_lt`.
* Remark 3 — `cauchyToeplitz_upper_bound_lt_zeta_bound`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17566

/-! ### 1. Monotonicity and asymptotic limit of $n^{-1} \|T_n\|_{p,1}$ -/

private lemma cauchyToeplitz_entry_ne_zero (n : ℕ) (i j : Fin n) :
    cauchyToeplitz n i j ≠ 0 := by
  rw [cauchyToeplitz_apply]
  refine div_ne_zero two_ne_zero ?_
  simpa using one_add_two_mul_sub_ne_zero (i : ℤ) (j : ℤ)

private lemma colLpNorm_rpow_eq_sum {n : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j ^ p =
      ∑ i : Fin n, |cauchyToeplitz n i j| ^ p := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, |cauchyToeplitz n i j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [matrixColLpNorm_ofReal_eq_sum hp, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp.ne',
    Real.rpow_one]

private lemma colLpNorm_lt_castSucc {n : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j <
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) j.castSucc := by
  rw [matrixColLpNorm_ofReal_eq_sum hp, matrixColLpNorm_ofReal_eq_sum hp]
  have hsum_nn : 0 ≤ ∑ i : Fin n, |cauchyToeplitz n i j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  refine Real.rpow_lt_rpow hsum_nn ?_ (one_div_pos.mpr hp)
  rw [Fin.sum_univ_castSucc]
  simp_rw [cauchyToeplitz_castSucc_castSucc]
  have hlast_pos : 0 < |cauchyToeplitz (n + 1) (Fin.last n) j.castSucc| ^ p :=
    Real.rpow_pos_of_pos (abs_pos.mpr (cauchyToeplitz_entry_ne_zero _ _ _)) p
  linarith

private lemma colLpNorm_lt_succ {n : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j <
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) j.succ := by
  rw [matrixColLpNorm_ofReal_eq_sum hp, matrixColLpNorm_ofReal_eq_sum hp]
  have hsum_nn : 0 ≤ ∑ i : Fin n, |cauchyToeplitz n i j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  refine Real.rpow_lt_rpow hsum_nn ?_ (one_div_pos.mpr hp)
  rw [Fin.sum_univ_succ]
  simp_rw [cauchyToeplitz_succ_succ]
  have hzero_pos : 0 < |cauchyToeplitz (n + 1) 0 j.succ| ^ p :=
    Real.rpow_pos_of_pos (abs_pos.mpr (cauchyToeplitz_entry_ne_zero _ _ _)) p
  linarith

private lemma colLpNorm_rpow_step {n j : ℕ} (hj : j + 1 < n) {p : ℝ} (hp : 0 < p) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ⟨j + 1, hj⟩ ^ p -
        matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ⟨j, by omega⟩ ^ p =
      (2 / (2 * (j : ℝ) + 1)) ^ p - (2 / (2 * ((n - 1 - j : ℕ) : ℝ) + 1)) ^ p := by
  rcases n with _ | m
  · omega
  · rw [colLpNorm_rpow_eq_sum hp, colLpNorm_rpow_eq_sum hp]
    simp_rw [cauchyToeplitz_apply]
    rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ |2 / (1 + 2 * ((i : ℝ) - ((j + 1 : ℕ) : ℝ)))| ^ p) (m + 1),
      Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ |2 / (1 + 2 * ((i : ℝ) - (j : ℝ)))| ^ p) (m + 1),
      Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid : (∑ k ∈ Finset.range m,
          |2 / (1 + 2 * (((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)))| ^ p) =
        ∑ k ∈ Finset.range m, |2 / (1 + 2 * ((k : ℝ) - (j : ℝ)))| ^ p := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring_nf
    have hhead : |2 / (1 + 2 * (((0 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)))| =
        2 / (2 * (j : ℝ) + 1) := by
      have hden : (1 : ℝ) + 2 * (((0 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) = -(2 * (j : ℝ) + 1) := by
        push_cast
        ring
      rw [hden, div_neg, abs_neg, abs_of_pos (by positivity)]
    have htail : |2 / (1 + 2 * ((m : ℝ) - (j : ℝ)))| =
        2 / (2 * ((m + 1 - 1 - j : ℕ) : ℝ) + 1) := by
      have hsub : ((m + 1 - 1 - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
        have hjm : j ≤ m := by omega
        simp [Nat.cast_sub hjm]
      have hjm_real : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j ≤ m)
      have hpos : 0 < 2 / (1 + 2 * ((m : ℝ) - (j : ℝ))) := div_pos two_pos (by linarith)
      rw [abs_of_pos hpos, hsub]
      ring_nf
    rw [hmid, hhead, htail]
    ring

private lemma colLpNorm_le_mid {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (j : Fin n) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j ≤
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)
        ⟨n / 2, Nat.div_lt_self hn one_lt_two⟩ := by
  let c : Fin n → ℝ := matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)
  have hle_of_rpow : ∀ a b : Fin n, c a ^ p ≤ c b ^ p → c a ≤ c b := by
    intro a b hab
    have ha : 0 ≤ c a := matrixColLpNorm_nonneg _ _ a
    have hb : 0 ≤ c b := matrixColLpNorm_nonneg _ _ b
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hab (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.rpow_one] at hr
  have hleft : ∀ d : ℕ, d ≤ n / 2 →
      c ⟨n / 2 - d, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.div_lt_self hn one_lt_two)⟩ ≤
        c ⟨n / 2, Nat.div_lt_self hn one_lt_two⟩ := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans ?_ (ih (by omega))
      set m := n / 2 - (d + 1)
      have hm_lt : m + 1 < n := by
        have : m + 1 ≤ n / 2 := by omega
        exact lt_of_le_of_lt this (Nat.div_lt_self hn one_lt_two)
      have hm_succ : m + 1 = n / 2 - d := by omega
      have hstep := colLpNorm_rpow_step (n := n) (j := m) hm_lt hp
      have hfin_eq : (⟨m + 1, hm_lt⟩ : Fin n) =
          ⟨n / 2 - d, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.div_lt_self hn one_lt_two)⟩ :=
        Fin.ext hm_succ
      rw [hfin_eq] at hstep
      apply hle_of_rpow
      have hle_nat : m ≤ n - 1 - m := by omega
      have hle_real : (m : ℝ) ≤ ((n - 1 - m : ℕ) : ℝ) := by exact_mod_cast hle_nat
      have hfrac : 2 / (2 * ((n - 1 - m : ℕ) : ℝ) + 1) ≤ 2 / (2 * (m : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
      have hrpow : (2 / (2 * ((n - 1 - m : ℕ) : ℝ) + 1)) ^ p ≤ (2 / (2 * (m : ℝ) + 1)) ^ p :=
        Real.rpow_le_rpow (by positivity) hfrac hp.le
      change c ⟨m, _⟩ ^ p ≤ c ⟨n / 2 - d, _⟩ ^ p
      linarith
  have hright : ∀ d : ℕ, (hd : n / 2 + d < n) →
      c ⟨n / 2 + d, hd⟩ ≤ c ⟨n / 2, Nat.div_lt_self hn one_lt_two⟩ := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans ?_ (ih (by omega))
      have hstep := colLpNorm_rpow_step (n := n) (j := n / 2 + d) hd hp
      apply hle_of_rpow
      have hle_nat : n - 1 - (n / 2 + d) ≤ n / 2 + d := by omega
      have hle_real : ((n - 1 - (n / 2 + d) : ℕ) : ℝ) ≤ ((n / 2 + d : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      have hfrac : 2 / (2 * ((n / 2 + d : ℕ) : ℝ) + 1) ≤
          2 / (2 * ((n - 1 - (n / 2 + d) : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
      have hrpow : (2 / (2 * ((n / 2 + d : ℕ) : ℝ) + 1)) ^ p ≤
          (2 / (2 * ((n - 1 - (n / 2 + d) : ℕ) : ℝ) + 1)) ^ p :=
        Real.rpow_le_rpow (by positivity) hfrac hp.le
      change c ⟨n / 2 + d + 1, _⟩ ^ p ≤ c ⟨n / 2 + d, _⟩ ^ p
      linarith
  rcases le_or_gt (j : ℕ) (n / 2) with hj | hj
  · have hj_eq : j = ⟨n / 2 - (n / 2 - j.val),
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.div_lt_self hn one_lt_two)⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj_eq]
    exact hleft (n / 2 - j.val) (Nat.sub_le _ _)
  · obtain ⟨d, hd_eq⟩ : ∃ d, j.val = n / 2 + d := ⟨j.val - n / 2, by omega⟩
    have hj_eq : j = ⟨n / 2 + d, hd_eq ▸ j.isLt⟩ := Fin.ext hd_eq
    rw [hj_eq]
    exact hright d (hd_eq ▸ j.isLt)

/-- Strict one-step monotonicity of the normalized mixed norm $n^{-1} \|T_n\|_{p,1}$ for $n \ge 1$
and $p \ge 1$. -/
theorem inv_mul_matrixMixedNorm_one_lt_succ {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) <
      ((n + 1 : ℕ) : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (n + 1)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let j₀ : Fin n := ⟨n / 2, Nat.div_lt_self hn one_lt_two⟩
  rw [matrixMixedNorm_one_right_eq_sum, matrixMixedNorm_one_right_eq_sum]
  set S_n := ∑ j : Fin n, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j
  set S_succ := ∑ j : Fin (n + 1), matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) j
  have hsplit : S_succ =
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) j₀.castSucc +
        ∑ j : Fin n,
          matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) (j₀.castSucc.succAbove j) :=
    Fin.sum_univ_succAbove _ j₀.castSucc
  have hterm_le : ∀ j : Fin n,
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j ≤
        matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1))
          (j₀.castSucc.succAbove j) := by
    intro j
    by_cases hj : j.castSucc < j₀.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
      exact (colLpNorm_lt_castSucc hp0 j).le
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hj)]
      exact (colLpNorm_lt_succ hp0 j).le
  have hsum_le : S_n ≤ ∑ j : Fin n,
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) (j₀.castSucc.succAbove j) :=
    Finset.sum_le_sum fun j _ ↦ hterm_le j
  have hmax : S_n ≤ (n : ℝ) * matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₀ := by
    calc
      S_n ≤ ∑ _j : Fin n, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₀ :=
        Finset.sum_le_sum fun j _ ↦ colLpNorm_le_mid hn hp0 j
      _ = (n : ℝ) * matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₀ := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hmid_lt : matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₀ <
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz (n + 1)) j₀.castSucc :=
    colLpNorm_lt_castSucc hp0 j₀
  have hcross : ((n + 1 : ℕ) : ℝ) * S_n < (n : ℝ) * S_succ := by
    push_cast
    rw [hsplit]
    nlinarith
  rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hn_pos hn1_pos]
  linarith

/-- Strict monotonicity of $n^{-1} \|T_n\|_{p,1}$ for $1 \le n < m$ and $p \ge 1$. -/
theorem inv_mul_matrixMixedNorm_one_lt_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) <
      (m : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz m) := by
  induction m, hnm using Nat.le_induction with
  | base => exact inv_mul_matrixMixedNorm_one_lt_succ hn hp
  | succ k _ ih => exact ih.trans (inv_mul_matrixMixedNorm_one_lt_succ (by omega) hp)

/-- Non-strict one-step monotonicity $n^{-1} \|T_n\|_{p,1} \le (n + 1)^{-1} \|T_{n+1}\|_{p,1}$ for
$n \ge 1$ and $p \ge 1$. -/
theorem inv_mul_matrixMixedNorm_one_le_succ {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (n + 1)) :=
  (inv_mul_matrixMixedNorm_one_lt_succ hn hp).le

private lemma inv_mul_matrixMixedNorm_one_le_scaledLpNorm {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) :
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) ≤
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hlhs : (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) =
      powerMean 1 (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) := by
    rw [← scaledMixedNorm_one_right, ← ENNReal.ofReal_one,
      scaledMixedNorm_eq_powerMean hn _ zero_lt_one]
  have hrhs : (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      powerMean p (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) := by
    rw [← matrixMixedNorm_self_eq_matrixLpNorm hp_ne, ← scaledMixedNorm_ofReal_right _ hp0,
      scaledMixedNorm_eq_powerMean hn _ hp0]
  rw [hlhs, hrhs]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact le_rfl
  · exact powerMean_le_powerMean_of_lt
      (fun j ↦ matrixColLpNorm_cauchyToeplitz_pos hp_enn j) hlt

private lemma two_rpow_sub_one_mul_zeta_pos {p : ℝ} (hp : 1 < p) :
    0 < ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re := by
  have hlow := sum_Icc_odd_rpow_lt_zeta_sub 1 hp
  have hsum1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    push_cast
    norm_num
  have hrem_pos : 0 < 1 / (2 * (p - 1) * (2 * ((1 : ℕ) : ℝ) + 1) ^ (p - 1)) := by
    have : 0 < p - 1 := by linarith
    positivity
  have hodd_pos : 0 < (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  have hid : ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re =
      (2 : ℝ) ^ p * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
    field_simp [h2p_pos.ne']
  rw [hid]
  exact mul_pos h2p_pos hodd_pos

/-- Strict upper bound $n^{-1/p} \|T_n\|_p < 2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$ for all $n \ge 1$
and $p > 1$. -/
theorem scaledLpNorm_cauchyToeplitz_lt_zeta_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
      (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
    refine Finset.sum_nonneg fun k hk ↦ div_nonneg ?_ ?_
    · have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact Real.rpow_nonneg (by linarith) p
  have hlhs : (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      ((2 : ℝ) ^ p * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p)) ^ (1 / p) := by
    have hscale : (n : ℝ) ^ (-(1 / p)) = (1 / (n : ℝ)) ^ (1 / p) := by
      rw [one_div (n : ℝ), Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    rw [matrixLpNorm_cauchyToeplitz_eq n hp0, hscale,
      ← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hsum_nn)]
    congr 1
    ring
  have hzeta_pos := two_rpow_sub_one_mul_zeta_pos hp
  rw [hlhs, ← Real.mul_rpow zero_le_two hzeta_pos.le]
  refine Real.rpow_lt_rpow (mul_nonneg (by positivity) (mul_nonneg (by positivity) hsum_nn)) ?_
    (one_div_pos.mpr hp0)
  have hterm_le : (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) ≤
      2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden_pos : 0 < (2 * (k : ℝ) - 1) ^ p := Real.rpow_pos_of_pos (by linarith) p
    have hcoef : (1 / (n : ℝ)) * (2 * (n : ℝ) - 2 * (k : ℝ) + 1) ≤ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
      linarith
    calc
      (1 / (n : ℝ)) * ((2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) =
          ((1 / (n : ℝ)) * (2 * (n : ℝ) - 2 * (k : ℝ) + 1)) *
            ((1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) := by ring
      _ ≤ 2 * ((1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hodd_lt : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p <
      (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by
    have h := sum_Icc_odd_rpow_lt_zeta_sub n hp
    have hrem_pos : 0 < 1 / (2 * (p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1)) := by
      have : 0 < p - 1 := by linarith
      positivity
    linarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  calc
    (2 : ℝ) ^ p * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p)
      ≤ (2 : ℝ) ^ p * (2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) :=
        mul_le_mul_of_nonneg_left hterm_le h2p_pos.le
    _ < (2 : ℝ) ^ p * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hodd_lt two_pos) h2p_pos
    _ = 2 * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) := by
        field_simp [h2p_pos.ne']

private lemma interior_colLpNorm_ge {n M : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin n)
    (hj1 : M ≤ j.val) (hj2 : j.val + M ≤ n) :
    2 * (2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) ^ (1 / p) ≤
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j := by
  let S_odd := ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p
  have hS_nn : 0 ≤ S_odd := Finset.sum_nonneg fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) p)
  have hlhs_eq : 2 * (2 * S_odd) ^ (1 / p) = ((2 : ℝ) ^ p * (2 * S_odd)) ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) (mul_nonneg zero_le_two hS_nn),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [hlhs_eq, matrixColLpNorm_ofReal_eq_sum hp]
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (mul_nonneg zero_le_two hS_nn)) ?_
    (one_div_pos.mpr hp).le
  simp_rw [cauchyToeplitz_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ |2 / (1 + 2 * ((i : ℝ) - (j : ℝ)))| ^ p) n]
  let f : ℕ → ℝ := fun i ↦ |2 / (1 + 2 * ((i : ℝ) - (j : ℝ)))| ^ p
  let A : Finset ℕ := (Finset.Icc 1 M).image (fun k ↦ j.val - k)
  let B : Finset ℕ := (Finset.Icc 1 M).image (fun k ↦ j.val + k - 1)
  have hA_sub : A ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    have hkM := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hB_sub : B ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    have hkM := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rcases Finset.mem_image.mp hiA with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hiB with ⟨k₂, hk₂, heq⟩
    have hk1 := Finset.mem_Icc.mp hk₁
    have hk2 := Finset.mem_Icc.mp hk₂
    omega
  have hsumA : ∑ i ∈ A, f i = (2 : ℝ) ^ p * S_odd := by
    have hinj : Set.InjOn (fun k : ℕ ↦ j.val - k) (Finset.Icc 1 M) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp at heq
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      omega
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkj : k ≤ j.val := le_trans (Finset.mem_Icc.mp hk).2 hj1
    have hsub : ((j.val - k : ℕ) : ℝ) - (j : ℝ) = -(k : ℝ) := by
      rw [Nat.cast_sub hkj]
      ring
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have habs : |2 / (1 + 2 * (((j.val - k : ℕ) : ℝ) - (j : ℝ)))| = 2 / (2 * (k : ℝ) - 1) := by
      rw [hsub, show (1 : ℝ) + 2 * -(k : ℝ) = -(2 * (k : ℝ) - 1) by ring, div_neg, abs_neg,
        abs_of_pos (div_pos two_pos (by linarith))]
    dsimp only [f]
    rw [habs, Real.div_rpow zero_le_two (by linarith), div_eq_mul_one_div]
  have hsumB : ∑ i ∈ B, f i = (2 : ℝ) ^ p * S_odd := by
    have hinj : Set.InjOn (fun k : ℕ ↦ j.val + k - 1) (Finset.Icc 1 M) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp at heq
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      omega
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : ((j.val + k - 1 : ℕ) : ℝ) - (j : ℝ) = (k : ℝ) - 1 := by
      have hle : 1 ≤ j.val + k := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have habs : |2 / (1 + 2 * (((j.val + k - 1 : ℕ) : ℝ) - (j : ℝ)))| =
        2 / (2 * (k : ℝ) - 1) := by
      rw [hsub, show (1 : ℝ) + 2 * ((k : ℝ) - 1) = 2 * (k : ℝ) - 1 by ring,
        abs_of_pos (div_pos two_pos (by linarith))]
    dsimp only [f]
    rw [habs, Real.div_rpow zero_le_two (by linarith), div_eq_mul_one_div]
  have hunion_sub : A ∪ B ⊆ Finset.range n := Finset.union_subset hA_sub hB_sub
  have hle_sum : ∑ i ∈ A ∪ B, f i ≤ ∑ i ∈ Finset.range n, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun i _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) p
  rw [Finset.sum_union hdisj, hsumA, hsumB] at hle_sum
  linarith

private lemma interior_inv_mul_matrixMixedNorm_one_ge {n M : ℕ} (hnM : 2 * M < n) {p : ℝ}
    (hp : 0 < p) :
    (((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) *
        (2 * (2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) ^ (1 / p)) ≤
      (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let L_M := 2 * (2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) ^ (1 / p)
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ M ≤ j.val ∧ j.val < n - M)
  have hS_card : S.card = n - 2 * M := by
    have hbij : S.card = (Finset.Ico M (n - M)).card := by
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro k hk
        have hk_mem := Finset.mem_Ico.mp hk
        have hkn : k < n := by omega
        refine ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mem⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  rw [matrixMixedNorm_one_right_eq_sum]
  have hsum_ge : ((n - 2 * M : ℕ) : ℝ) * L_M ≤
      ∑ j : Fin n, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j := by
    calc
      ((n - 2 * M : ℕ) : ℝ) * L_M = ∑ _j ∈ S, L_M := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hj2⟩
        exact interior_colLpNorm_ge hp j hj1 (by omega)
      _ ≤ ∑ j : Fin n, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦
          matrixColLpNorm_nonneg _ _ j
  calc
    (((n - 2 * M : ℕ) : ℝ) / (n : ℝ)) * L_M = (n : ℝ)⁻¹ * (((n - 2 * M : ℕ) : ℝ) * L_M) := by
      ring
    _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
      mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)

/-- For $p > 1$, the normalized mixed norm $n^{-1} \|T_n\|_{p,1}$ converges to
$2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$ as $n \to \infty$. -/
theorem tendsto_inv_mul_matrixMixedNorm_one {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n))
      Filter.atTop
      (nhds ((2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p))) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set L := (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p)
  let L_seq : ℕ → ℝ := fun M ↦
    2 * (2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) ^ (1 / p)
  have hL_tend : Tendsto L_seq atTop (nhds L) := by
    have hsum := (tendsto_sum_Icc_odd_rpow_neg hp).const_mul 2
    have hrpow : Tendsto L_seq atTop
        (nhds (2 * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) ^ (1 / p))) :=
      (hsum.rpow tendsto_const_nhds (Or.inr (one_div_pos.mpr hp0))).const_mul 2
    have hlim_eq :
        2 * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) ^ (1 / p) = L := by
      have hzeta_pos := two_rpow_sub_one_mul_zeta_pos hp
      have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
      have hprod : (2 : ℝ) ^ p * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) =
          2 * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) := by
        field_simp [h2p_pos.ne']
      have hodd_nn : 0 ≤ 2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
        have : 0 < 2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
          nlinarith [hprod, hzeta_pos, h2p_pos]
        exact this.le
      calc
        2 * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) ^ (1 / p)
          = ((2 : ℝ) ^ p) ^ (1 / p) *
              (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) ^ (1 / p) := by
            rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ = ((2 : ℝ) ^ p * (2 * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re))) ^
              (1 / p) := (Real.mul_rpow (by positivity) hodd_nn).symm
        _ = L := by
            rw [hprod, Real.mul_rpow zero_le_two hzeta_pos.le]
    rwa [hlim_eq] at hrpow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hL_tend (ε / 2) (half_pos hε)
  let M := max M₀ 1
  have hM_dist : L - ε / 2 < L_seq M := by
    have hd := hM₀ M (le_max_left M₀ 1)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hratio_tend : Tendsto (fun n : ℕ ↦ (1 - (2 * (M : ℝ)) / (n : ℝ)) * L_seq M)
      atTop (nhds (L_seq M)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (2 * (M : ℝ)) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const (L_seq M)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hratio_tend (ε / 2) (half_pos hε)
  refine ⟨max N₀ (2 * M + 1), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_2M : 2 * M < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlow_n : (1 - (2 * (M : ℝ)) / (n : ℝ)) * L_seq M ≤
      (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) := by
    have hcast : ((n - 2 * M : ℕ) : ℝ) / (n : ℝ) = 1 - (2 * (M : ℝ)) / (n : ℝ) := by
      rw [Nat.cast_sub hn_2M.le, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hn_pos.ne']
    rw [← hcast]
    exact interior_inv_mul_matrixMixedNorm_one_ge hn_2M hp0
  have hup_n : (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) < L :=
    (inv_mul_matrixMixedNorm_one_le_scaledLpNorm hn1 hp.le).trans_lt
      (scaledLpNorm_cauchyToeplitz_lt_zeta_bound hn1 hp)
  have hd_ratio := hN₀ n hn_N₀
  rw [Real.dist_eq] at hd_ratio
  have hlow_eps : L - ε < (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) := by
    linarith [(abs_lt.mp hd_ratio).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For $p > 1$, the normalized $\ell_p$ norm $m^{-1/p} \|T_m\|_p$ converges to
$2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$ as $m \to \infty$. -/
theorem tendsto_scaledLpNorm_cauchyToeplitz {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz m))
      Filter.atTop
      (nhds ((2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_inv_mul_matrixMixedNorm_one hp) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact inv_mul_matrixMixedNorm_one_le_scaledLpNorm hm hp.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (scaledLpNorm_cauchyToeplitz_lt_zeta_bound hm hp).le

/-- Two-sided size-free range $2 \le n^{-1/p} \|T_n\|_p < 2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$ for
$n \ge 1$ and $p > 1$. -/
theorem two_le_and_scaledLpNorm_lt_zeta_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    2 ≤ (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ∧
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
        (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) :=
  ⟨(two_le_scaledLpNorm_cauchyToeplitz_and_le hn le_rfl hp.le).1,
    scaledLpNorm_cauchyToeplitz_lt_zeta_bound hn hp⟩

/-- For every $n \ge 1$, Bozkurt's lower-bound inequality
$((2^p - 1) \zeta(p))^{1/p} \le n^{-1/p} \|T_n\|_p$ fails on a nonempty right neighborhood
$(1, 1 + \varepsilon)$ of $p = 1$. -/
theorem bozkurt_lower_bound_fails_near_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε > 0, ∀ p : ℝ, 1 < p → p < 1 + ε →
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
        (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) := by
  have hev : ∀ᶠ p : ℝ in nhdsWithin 1 (Set.Ioi 1),
      (2 * (n : ℝ)) ^ (2 : ℕ) < ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re :=
    Filter.tendsto_atTop.mp tendsto_two_rpow_sub_one_mul_zeta_nhdsWithin_one
      ((2 * (n : ℝ)) ^ (2 : ℕ) + 1) |>.mono fun p hp ↦ by linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun p hp1 hp_lt ↦ ?_⟩
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp2 : p < 2 := by linarith [min_le_right δ 1]
  have hp_δ : dist p 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left δ 1]
  have hzeta_gt : (2 * (n : ℝ)) ^ (2 : ℕ) < ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re :=
    hδ hp_δ hp1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_le : ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p ≤
      ((n : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ p := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 : ℝ) ^ p :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Real.rpow_le_rpow (abs_nonneg _) (abs_cauchyToeplitz_le_two n i j) hp0.le
      _ = ((n : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ p := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  have hnorm_rpow_le :
      ((n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) ^ p ≤
        (2 * (n : ℝ)) ^ (2 : ℕ) := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    rw [Real.mul_rpow (by positivity) (matrixLpNorm_nonneg _ _),
      ← Real.rpow_mul (le_trans zero_le_one hn_ge1), neg_mul, one_div_mul_cancel hp0.ne',
      Real.rpow_neg_one, matrixLpNorm_ofReal_eq_sum hp0, ← Real.rpow_mul hsum_nn,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p ≤
        (n : ℝ) * (2 : ℝ) ^ p := by
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |cauchyToeplitz n i j| ^ p
          ≤ (n : ℝ)⁻¹ * (((n : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (n : ℝ) * (2 : ℝ) ^ p := by
            have hn_ne : (n : ℝ) ≠ 0 := by linarith
            field_simp [hn_ne]
    have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) hn_ge1 hp1.le
    have h2 : (n : ℝ) * (2 : ℝ) ^ p ≤ (2 * (n : ℝ)) ^ p := by
      rw [Real.mul_rpow zero_le_two (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left hn_rpow (by positivity)
    have h3 : (2 * (n : ℝ)) ^ p ≤ (2 * (n : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (2 * (n : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_cast; exact hp2.le)
    linarith
  have hlhs_nn : 0 ≤ (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) :=
    mul_nonneg (by positivity) (matrixLpNorm_nonneg _ _)
  have hlt_rpow :
      ((n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) ^ p <
        ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re :=
    lt_of_le_of_lt hnorm_rpow_le hzeta_gt
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hlhs_nn p) hlt_rpow (one_div_pos.mpr hp0)
  rwa [← Real.rpow_mul hlhs_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr

/-! ### 2. Critical dimension thresholds $N_{1,p}$ and $N_{2,p}$ -/

private lemma div_const_rpow_le_div_self {c a p : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    c / a ^ p ≤ c / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hap : a ≤ a ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) ha hp
  exact div_le_div_of_nonneg_left hc ha_pos hap

/-- For all $p \ge 1$, the $7 \times 7$ Cauchy–Toeplitz matrix satisfies
$7^{-1/p} \|T_7\|_p < 4 (1/2 + 1/(2^p - 1))^{1/p}$. -/
theorem scaledLpNorm_seven_lt_bozkurtUpperRhs {p : ℝ} (hp : 1 ≤ p) :
    ((7 : ℕ) : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 7) <
      bozkurtUpperRhs p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set S7 : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 7,
    (2 * ((7 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p
  have hS7_eq : S7 = 13 + 11 / (3 : ℝ) ^ p + 9 / (5 : ℝ) ^ p + 7 / (7 : ℝ) ^ p +
      5 / (9 : ℝ) ^ p + 3 / (11 : ℝ) ^ p + 1 / (13 : ℝ) ^ p := by
    have hIcc : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    dsimp only [S7]
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    push_cast
    norm_num
    ring
  have hS7_nn : 0 ≤ S7 := by
    rw [hS7_eq]
    positivity
  have hS7_le : S7 ≤ 131093 / 6435 := by
    have h3 := div_const_rpow_le_div_self (c := 11) (a := 3) (by norm_num) (by norm_num) hp
    have h5 := div_const_rpow_le_div_self (c := 9) (a := 5) (by norm_num) (by norm_num) hp
    have h7 := div_const_rpow_le_div_self (c := 7) (a := 7) (by norm_num) (by norm_num) hp
    have h9 := div_const_rpow_le_div_self (c := 5) (a := 9) (by norm_num) (by norm_num) hp
    have h11 := div_const_rpow_le_div_self (c := 3) (a := 11) (by norm_num) (by norm_num) hp
    have h13 := div_const_rpow_le_div_self (c := 1) (a := 13) (by norm_num) (by norm_num) hp
    rw [hS7_eq]
    linarith
  set x : ℝ := (2 : ℝ) ^ p - 1
  have hx_ge1 : 1 ≤ x := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) one_le_two hp
    dsimp only [x]
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hA_gt : 131093 / 6435 < 7 * (2 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) := by
    have h2p : (2 : ℝ) ^ p = x + 1 := by dsimp only [x]; ring
    have hid : 7 * (2 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) =
        (7 * x ^ (2 : ℕ) + 21 * x + 14) / (2 * x) := by
      change 7 * (2 : ℝ) ^ p * (1 / 2 + 1 / x) = _
      rw [h2p]
      field_simp [hx_pos.ne']
      ring
    rw [hid, lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (14 * x - 127051 / 6435)]
  have hlhs : ((7 : ℕ) : ℝ) ^ (-(1 / p)) *
      matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 7) =
      ((2 : ℝ) ^ p * ((1 / 7 : ℝ) * S7)) ^ (1 / p) := by
    have hscale : ((7 : ℕ) : ℝ) ^ (-(1 / p)) = (1 / 7 : ℝ) ^ (1 / p) := by
      push_cast
      rw [one_div (7 : ℝ), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [matrixLpNorm_cauchyToeplitz_eq 7 hp0, hscale,
      ← Real.mul_rpow (by norm_num) (mul_nonneg (by positivity) hS7_nn)]
    congr 1
    dsimp only [S7]
    ring
  have hrhs : bozkurtUpperRhs p =
      ((2 : ℝ) ^ p * ((1 / 7 : ℝ) * (7 * (2 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))))) ^
        (1 / p) := by
    have h4 : (4 : ℝ) = ((2 : ℝ) ^ p * (2 : ℝ) ^ p) ^ (1 / p) := by
      have h4_eq : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]
        norm_num
      rw [h4_eq, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hinner_pos : 0 < 1 / 2 + 1 / ((2 : ℝ) ^ p - 1) := by
      change 0 < 1 / 2 + 1 / x
      positivity
    rw [bozkurtUpperRhs_def, h4, ← Real.mul_rpow (by positivity) hinner_pos.le]
    congr 1
    ring
  rw [hlhs, hrhs]
  refine Real.rpow_lt_rpow (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hS7_nn)) ?_
    (one_div_pos.mpr hp0)
  have hlt : (1 / 7 : ℝ) * S7 <
      (1 / 7 : ℝ) * (7 * (2 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))) :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt hS7_le hA_gt) (by norm_num)
  exact mul_lt_mul_of_pos_left hlt (by positivity)

private lemma bozkurtUpperRhs_lt_zeta_bound_of_lt_criticalMu {p : ℝ} (hp1 : 1 < p)
    (hpm : p < criticalMu) :
    bozkurtUpperRhs p <
      (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hmu := one_sub_two_rpow_inv_mul_zeta_gt_of_lt_criticalMu hp1 hpm
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  have hx_pos : 0 < (2 : ℝ) ^ p - 1 := by
    have : (2 : ℝ) < (2 : ℝ) ^ p := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
    linarith
  have hinner_pos : 0 < (1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ p - 1) := by positivity
  have hlhs_eq : bozkurtUpperRhs p =
      ((4 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))) ^ (1 / p) := by
    rw [bozkurtUpperRhs_def, Real.mul_rpow (by positivity) hinner_pos.le,
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hzeta_pos := two_rpow_sub_one_mul_zeta_pos hp1
  rw [hlhs_eq, ← Real.mul_rpow zero_le_two hzeta_pos.le]
  refine Real.rpow_lt_rpow (mul_nonneg (by positivity) hinner_pos.le) ?_ (one_div_pos.mpr hp0)
  have hlhs_base : (4 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) =
      (2 * (2 : ℝ) ^ p) * ((2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))) := by
    have h4p : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]
      norm_num
    have h2pm1 : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      rw [Real.rpow_sub_one two_ne_zero p]
      ring
    calc
      (4 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))
        = (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (p - 1)) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) := by
            rw [h4p, h2pm1]
      _ = (2 * (2 : ℝ) ^ p) * ((2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))) := by ring
  have hrhs_base : (2 * (2 : ℝ) ^ p) * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) =
      2 * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) := by
    field_simp [h2p_pos.ne']
  rw [hlhs_base, ← hrhs_base]
  exact mul_lt_mul_of_pos_left hmu (by positivity)

private lemma existsUnique_crossing {f : ℕ → ℝ} {B : ℝ}
    (hmono : ∀ ⦃n m : ℕ⦄, 1 ≤ n → n < m → f n < f m)
    (h1 : f 1 < B) (hge : ∃ M : ℕ, 1 ≤ M ∧ B ≤ f M) :
    ∃! N : ℕ, 1 ≤ N ∧ f N < B ∧ B ≤ f (N + 1) := by
  classical
  let M₀ : ℕ := Nat.find hge
  have hM₀_spec : 1 ≤ M₀ ∧ B ≤ f M₀ := Nat.find_spec hge
  have hM₀_gt1 : 1 < M₀ := by
    rcases eq_or_lt_of_le hM₀_spec.1 with h_eq | h_lt
    · exfalso
      rw [← h_eq] at hM₀_spec
      linarith [hM₀_spec.2]
    · exact h_lt
  refine ⟨M₀ - 1, ⟨by omega, ?_, ?_⟩, fun y ⟨hy1, hy_lt, hy_ge⟩ ↦ ?_⟩
  · have hmin := Nat.find_min hge (m := M₀ - 1) (by omega)
    have h1_le : 1 ≤ M₀ - 1 := by omega
    by_contra hnot_lt
    exact hmin ⟨h1_le, not_lt.mp hnot_lt⟩
  · have hsucc : M₀ - 1 + 1 = M₀ := by omega
    rw [hsucc]
    exact hM₀_spec.2
  · have hN1 : 1 ≤ M₀ - 1 := by omega
    have hN_lt : f (M₀ - 1) < B := by
      have hmin := Nat.find_min hge (m := M₀ - 1) (by omega)
      by_contra hnot_lt
      exact hmin ⟨hN1, not_lt.mp hnot_lt⟩
    have hN_ge : B ≤ f M₀ := hM₀_spec.2
    rcases lt_trichotomy y (M₀ - 1) with hlt | rfl | hgt
    · exfalso
      have hle : f (y + 1) ≤ f (M₀ - 1) := by
        rcases eq_or_lt_of_le (by omega : y + 1 ≤ M₀ - 1) with heq | hlt'
        · rw [heq]
        · exact (hmono (by omega) hlt').le
      linarith
    · rfl
    · exfalso
      have hle : f M₀ ≤ f y := by
        rcases eq_or_lt_of_le (by omega : M₀ ≤ y) with heq | hlt'
        · rw [heq]
        · exact (hmono hM₀_spec.1 hlt').le
      linarith

/-- For $1 < p < \mu$, there exists a unique positive integer $N$ such that
$N^{-1/p} \|T_N\|_p < 4 (1/2 + 1/(2^p - 1))^{1/p} \le (N + 1)^{-1/p} \|T_{N+1}\|_p$. -/
theorem existsUnique_thresholdN1 {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    ∃! N : ℕ, 1 ≤ N ∧
      (N : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz N) <
        bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((N + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
          matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (N + 1)) := by
  let f : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)
  have hf1 : f 1 < bozkurtUpperRhs p :=
    (scaledLpNorm_cauchyToeplitz_lt_of_lt le_rfl (by omega : 1 < 7) hp1.le).trans
      (scaledLpNorm_seven_lt_bozkurtUpperRhs hp1.le)
  have hlim_gt := bozkurtUpperRhs_lt_zeta_bound_of_lt_criticalMu hp1 hpm
  have hev := (tendsto_scaledLpNorm_cauchyToeplitz hp1).eventually (lt_mem_nhds hlim_gt)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  exact existsUnique_crossing
    (fun _ _ hn hnm ↦ scaledLpNorm_cauchyToeplitz_lt_of_lt hn hnm hp1.le)
    hf1 ⟨max M₀ 1, le_max_right _ _, (hM₀ _ (le_max_left _ _)).le⟩

/-- The unique critical dimension threshold $N_{1,p}$ for $1 < p < \mu$ where
$n^{-1/p} \|T_n\|_p$ crosses $4 (1/2 + 1/(2^p - 1))^{1/p}$ (and $0$ outside $(1, \mu)$). -/
noncomputable def thresholdN1 (p : ℝ) : ℕ :=
  if h : 1 < p ∧ p < criticalMu then (existsUnique_thresholdN1 h.1 h.2).choose else 0

theorem thresholdN1_def (p : ℝ) :
    thresholdN1 p =
      if h : 1 < p ∧ p < criticalMu then (existsUnique_thresholdN1 h.1 h.2).choose else 0 := by
  rfl

private lemma thresholdN1_full_spec {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    1 ≤ thresholdN1 p ∧
      (thresholdN1 p : ℝ) ^ (-(1 / p)) *
          matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p)) <
        bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((thresholdN1 p + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
          matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p + 1)) := by
  have hcond : 1 < p ∧ p < criticalMu := ⟨hp1, hpm⟩
  have hdef : thresholdN1 p = (existsUnique_thresholdN1 hp1 hpm).choose := by
    rw [thresholdN1_def]
    split_ifs
    rfl
  rw [hdef]
  exact (existsUnique_thresholdN1 hp1 hpm).choose_spec.1

/-- For $1 < p < \mu$, the normalized $\ell_p$ norm at $N_{1,p}$ is strictly below
`bozkurtUpperRhs p`. -/
theorem thresholdN1_lt_bozkurtUpperRhs {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    (thresholdN1 p : ℝ) ^ (-(1 / p)) *
        matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p)) <
      bozkurtUpperRhs p :=
  (thresholdN1_full_spec hp1 hpm).2.1

/-- For $1 < p < \mu$, the normalized $\ell_p$ norm at $N_{1,p} + 1$ is at least
`bozkurtUpperRhs p`. -/
theorem bozkurtUpperRhs_le_thresholdN1_succ {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    bozkurtUpperRhs p ≤
      ((thresholdN1 p + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
        matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p + 1)) :=
  (thresholdN1_full_spec hp1 hpm).2.2

/-- Two-sided bracketing inequality for $N_{1,p}$ when $1 < p < \mu$. -/
theorem thresholdN1_spec {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    (thresholdN1 p : ℝ) ^ (-(1 / p)) *
        matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p)) ≤
      bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((thresholdN1 p + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
          matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p + 1)) :=
  ⟨(thresholdN1_lt_bozkurtUpperRhs hp1 hpm).le, bozkurtUpperRhs_le_thresholdN1_succ hp1 hpm⟩

/-- For every $1 < p < \mu$, the crossing threshold $N_{1,p}$ satisfies $7 \le N_{1,p}$. -/
theorem seven_le_thresholdN1 {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    7 ≤ thresholdN1 p := by
  by_contra hlt
  have hsucc_le : thresholdN1 p + 1 ≤ 7 := by omega
  have hge := bozkurtUpperRhs_le_thresholdN1_succ hp1 hpm
  have hle7 : ((thresholdN1 p + 1 : ℕ) : ℝ) ^ (-(1 / p)) *
        matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz (thresholdN1 p + 1)) ≤
      ((7 : ℕ) : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 7) :=
    (two_le_scaledLpNorm_cauchyToeplitz_and_le (by omega) hsucc_le hp1.le).2
  linarith [scaledLpNorm_seven_lt_bozkurtUpperRhs hp1.le]

/-- For $1 < p < \mu$, there exists a unique positive integer $N$ such that
$N^{-1} \|T_N\|_{p,1} < 4 (1/2 + 1/(2^p - 1))^{1/p} \le (N + 1)^{-1} \|T_{N+1}\|_{p,1}$. -/
theorem existsUnique_thresholdN2 {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    ∃! N : ℕ, 1 ≤ N ∧
      (N : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz N) <
        bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (N + 1)) := by
  let g : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n)
  have hg1 : g 1 < bozkurtUpperRhs p :=
    (inv_mul_matrixMixedNorm_one_le_scaledLpNorm le_rfl hp1.le).trans_lt
      ((scaledLpNorm_cauchyToeplitz_lt_of_lt le_rfl (by omega : 1 < 7) hp1.le).trans
        (scaledLpNorm_seven_lt_bozkurtUpperRhs hp1.le))
  have hlim_gt := bozkurtUpperRhs_lt_zeta_bound_of_lt_criticalMu hp1 hpm
  have hev := (tendsto_inv_mul_matrixMixedNorm_one hp1).eventually (lt_mem_nhds hlim_gt)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  exact existsUnique_crossing
    (fun _ _ hn hnm ↦ inv_mul_matrixMixedNorm_one_lt_of_lt hn hnm hp1.le)
    hg1 ⟨max M₀ 1, le_max_right _ _, (hM₀ _ (le_max_left _ _)).le⟩

/-- The unique critical dimension threshold $N_{2,p}$ for $1 < p < \mu$ where
$n^{-1} \|T_n\|_{p,1}$ crosses $4 (1/2 + 1/(2^p - 1))^{1/p}$ (and $0$ outside $(1, \mu)$). -/
noncomputable def thresholdN2 (p : ℝ) : ℕ :=
  if h : 1 < p ∧ p < criticalMu then (existsUnique_thresholdN2 h.1 h.2).choose else 0

theorem thresholdN2_def (p : ℝ) :
    thresholdN2 p =
      if h : 1 < p ∧ p < criticalMu then (existsUnique_thresholdN2 h.1 h.2).choose else 0 := by
  rfl

private lemma thresholdN2_full_spec {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    1 ≤ thresholdN2 p ∧
      (thresholdN2 p : ℝ)⁻¹ *
          matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p)) <
        bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((thresholdN2 p + 1 : ℕ) : ℝ)⁻¹ *
          matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p + 1)) := by
  have hcond : 1 < p ∧ p < criticalMu := ⟨hp1, hpm⟩
  have hdef : thresholdN2 p = (existsUnique_thresholdN2 hp1 hpm).choose := by
    rw [thresholdN2_def]
    split_ifs
    rfl
  rw [hdef]
  exact (existsUnique_thresholdN2 hp1 hpm).choose_spec.1

/-- For $1 < p < \mu$, the normalized mixed norm $n^{-1} \|T_n\|_{p,1}$ at $N_{2,p}$ is strictly
below `bozkurtUpperRhs p`. -/
theorem thresholdN2_lt_bozkurtUpperRhs {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    (thresholdN2 p : ℝ)⁻¹ *
        matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p)) <
      bozkurtUpperRhs p :=
  (thresholdN2_full_spec hp1 hpm).2.1

/-- For $1 < p < \mu$, the normalized mixed norm $n^{-1} \|T_n\|_{p,1}$ at $N_{2,p} + 1$ is at
least `bozkurtUpperRhs p`. -/
theorem bozkurtUpperRhs_le_thresholdN2_succ {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    bozkurtUpperRhs p ≤
      ((thresholdN2 p + 1 : ℕ) : ℝ)⁻¹ *
        matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p + 1)) :=
  (thresholdN2_full_spec hp1 hpm).2.2

/-- Two-sided bracketing inequality for $N_{2,p}$ when $1 < p < \mu$. -/
theorem thresholdN2_spec {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    (thresholdN2 p : ℝ)⁻¹ *
        matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p)) ≤
      bozkurtUpperRhs p ∧
      bozkurtUpperRhs p ≤
        ((thresholdN2 p + 1 : ℕ) : ℝ)⁻¹ *
          matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p + 1)) :=
  ⟨(thresholdN2_lt_bozkurtUpperRhs hp1 hpm).le, bozkurtUpperRhs_le_thresholdN2_succ hp1 hpm⟩

/-- For every $1 < p < \mu$, the thresholds satisfy $N_{1,p} \le N_{2,p}$. -/
theorem thresholdN1_le_thresholdN2 {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) :
    thresholdN1 p ≤ thresholdN2 p := by
  by_contra hlt
  have hsucc_le : thresholdN2 p + 1 ≤ thresholdN1 p := by omega
  have h1 := bozkurtUpperRhs_le_thresholdN2_succ hp1 hpm
  have h2 := inv_mul_matrixMixedNorm_one_le_scaledLpNorm (n := thresholdN2 p + 1) (by omega) hp1.le
  have h3 := (two_le_scaledLpNorm_cauchyToeplitz_and_le (by omega) hsucc_le hp1.le).2
  have h4 := thresholdN1_lt_bozkurtUpperRhs hp1 hpm
  linarith

/-! ### 3. Size-dependent $\ell_p$ bounds and improvement over the asymptotic bound -/

/-- Lower remainder correction term
$C'(n, p) = \frac{n^2 + 2}{(p - 1) n^{p + 1}} + \frac{2^{p + 1}}{n (2n - 1)^p}$ for the
size-dependent $\ell_p$ lower bound on $T_n$. -/
noncomputable def cauchyToeplitzLowerCorr (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 + 2) / ((p - 1) * (n : ℝ) ^ (p + 1)) +
    (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p)

theorem cauchyToeplitzLowerCorr_def (n : ℕ) (p : ℝ) :
    cauchyToeplitzLowerCorr n p =
      ((n : ℝ) ^ 2 + 2) / ((p - 1) * (n : ℝ) ^ (p + 1)) +
        (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p) := by
  rfl

/-- Upper remainder correction term
$C''(n, p) = \frac{2^{p - 1}}{(p - 1) (2n + 1)^{p - 1}}$ for the size-dependent $\ell_p$ upper
bound on $T_n$. -/
noncomputable def cauchyToeplitzUpperCorr (n : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) / ((p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1))

theorem cauchyToeplitzUpperCorr_def (n : ℕ) (p : ℝ) :
    cauchyToeplitzUpperCorr n p =
      (2 : ℝ) ^ (p - 1) / ((p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1)) := by
  rfl

private lemma weighted_odd_sum_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    (((n : ℝ) ^ 2 + 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) -
        2 * (n : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) - 1) ^ p) ≤
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    norm_num
  | succ m hm ih =>
    let d : ℕ → ℝ := fun k ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p
    set S_m := ∑ k ∈ Finset.Icc 1 m, d k
    set W_m := ∑ k ∈ Finset.Icc 1 m, (2 * (m : ℝ) - 2 * (k : ℝ) + 1) * d k
    have hS_succ : (∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) =
        S_m + d (m + 1) := Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) d
    have hW_eq : (∑ k ∈ Finset.Icc 1 m,
          (2 * (m : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) = W_m := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [d]
      ring
    have hW_succ : (∑ k ∈ Finset.Icc 1 (m + 1),
          (2 * ((m + 1 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) =
        W_m + 2 * S_m + d (m + 1) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
      have hlast : (2 * ((m + 1 : ℕ) : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) + 1) /
          (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ p = d (m + 1) := by
        dsimp only [d]
        ring
      have hbody : (∑ k ∈ Finset.Icc 1 m,
            (2 * ((m + 1 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) =
          W_m + 2 * S_m := by
        dsimp only [W_m, S_m, d]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hlast, hbody]
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hd_anti : d (m + 1) ≤ d m := by
      dsimp only [d]
      have hbase : 2 * (m : ℝ) - 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) p)
        (Real.rpow_le_rpow (by linarith) hbase hp.le)
    have hSm_ge : (m : ℝ) * d m ≤ S_m := by
      calc
        (m : ℝ) * d m = ∑ _k ∈ Finset.Icc 1 m, d m := by
          rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
        _ ≤ S_m := Finset.sum_le_sum fun k hk ↦ by
          dsimp only [d]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) p)
            (Real.rpow_le_rpow (by linarith) (by linarith) hp.le)
    rw [hW_eq] at ih
    change (((m : ℝ) ^ 2 + 2) * S_m) - 2 * (m : ℝ) * d m ≤ (m : ℝ) * W_m at ih
    rw [hS_succ, hW_succ]
    change ((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (S_m + d (m + 1))) -
        2 * ((m + 1 : ℕ) : ℝ) * d (m + 1) ≤
      ((m + 1 : ℕ) : ℝ) * (W_m + 2 * S_m + d (m + 1))
    push_cast
    have hpoly : (m : ℝ) * (((m : ℝ) + 1) * (W_m + 2 * S_m + d (m + 1)) -
          ((((m : ℝ) + 1) ^ 2 + 2) * (S_m + d (m + 1)) - 2 * ((m : ℝ) + 1) * d (m + 1))) =
        ((m : ℝ) + 1) * ((m : ℝ) * W_m - (((m : ℝ) ^ 2 + 2) * S_m - 2 * (m : ℝ) * d m)) +
          ((m : ℝ) ^ 2 + (m : ℝ) + 2) * (S_m - (m : ℝ) * d m) +
          (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (d m - d (m + 1)) := by ring
    have hrhs_nn : 0 ≤ ((m : ℝ) + 1) *
          ((m : ℝ) * W_m - (((m : ℝ) ^ 2 + 2) * S_m - 2 * (m : ℝ) * d m)) +
        ((m : ℝ) ^ 2 + (m : ℝ) + 2) * (S_m - (m : ℝ) * d m) +
        (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (d m - d (m + 1)) :=
      add_nonneg
        (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by positivity) (by linarith)))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hprod_nn : 0 ≤ (m : ℝ) * (((m : ℝ) + 1) * (W_m + 2 * S_m + d (m + 1)) -
        ((((m : ℝ) + 1) ^ 2 + 2) * (S_m + d (m + 1)) - 2 * ((m : ℝ) + 1) * d (m + 1))) := by
      linarith
    linarith [nonneg_of_mul_nonneg_right hprod_nn hm_pos]

private lemma weighted_odd_sum_lt {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) <
      (2 * (n : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum ?_ ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
  · intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hden : 0 ≤ (2 * (k : ℝ) - 1) ^ p := Real.rpow_nonneg (by linarith) p
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one hden)
  · have hden : 0 < (2 * ((2 : ℕ) : ℝ) - 1) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    rw [div_eq_mul_one_div]
    refine mul_lt_mul_of_pos_right ?_ (div_pos zero_lt_one hden)
    push_cast
    linarith

private lemma two_rpow_mul_odd_zeta_sub (n : ℕ) {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p <
      ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - cauchyToeplitzUpperCorr n p := by
  have hlt := mul_lt_mul_of_pos_left (sum_Icc_odd_rpow_lt_zeta_sub n hp)
    (by positivity : 0 < (2 : ℝ) ^ p)
  have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hden_ne : (2 * (n : ℝ) + 1) ^ (p - 1) ≠ 0 := by positivity
  have hrhs : (2 : ℝ) ^ p * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
        1 / (2 * (p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1))) =
      ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - cauchyToeplitzUpperCorr n p := by
    rw [cauchyToeplitzUpperCorr_def, Real.rpow_sub_one two_ne_zero p]
    field_simp [h2p_ne, hp1_ne, hden_ne]
  rwa [hrhs] at hlt

/-- For $n \ge 2$ and $p > 1$, the radicand $(2^p - 1) \zeta(p) - C''(n, p)$ of the size-dependent
upper bound is strictly positive. -/
theorem cauchyToeplitz_upper_radicand_pos {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    0 < ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - cauchyToeplitzUpperCorr n p := by
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p :=
    Finset.sum_pos (fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_pos zero_lt_one (Real.rpow_pos_of_pos (by linarith) p))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  exact lt_trans (mul_pos (by positivity) hsum_pos) (two_rpow_mul_odd_zeta_sub n hp)

/-- For $n \ge 2$ and $p > 1$, the radicand
$(1 + 2/n^2) (2^p - 1) \zeta(p) - C'(n, p)$ of the size-dependent lower bound is strictly
positive. -/
theorem cauchyToeplitz_lower_radicand_pos {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    0 < (1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re -
      cauchyToeplitzLowerCorr n p := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hsum_ge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p := by
    have hsingle := Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p)
      (fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        exact div_nonneg zero_le_one (Real.rpow_nonneg (by linarith) p))
      (Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩)
    have h1 : (1 : ℝ) / (2 * ((1 : ℕ) : ℝ) - 1) ^ p = 1 := by push_cast; norm_num
    rwa [h1] at hsingle
  have hzeta_m := two_rpow_mul_odd_zeta_sub (n - 1) hp
  have h2n_sub : 2 * ((n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hcorr_m : cauchyToeplitzUpperCorr (n - 1) p =
      (2 : ℝ) ^ (p - 1) / ((p - 1) * (2 * (n : ℝ) - 1) ^ (p - 1)) := by
    rw [cauchyToeplitzUpperCorr_def, h2n_sub]
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  have hzeta_lb : (2 : ℝ) ^ p + (2 : ℝ) ^ (p - 1) / ((p - 1) * (2 * (n : ℝ) - 1) ^ (p - 1)) <
      ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re := by
    rw [hcorr_m] at hzeta_m
    nlinarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have htail_lt : 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) <
      (2 : ℝ) ^ (p - 1) / ((p - 1) * (2 * (n : ℝ) - 1) ^ (p - 1)) := by
    have hrpow_lt : (2 * (n : ℝ) - 1) ^ (p - 1) < (2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1) := by
      rw [← Real.mul_rpow zero_le_two hn_pos.le]
      exact Real.rpow_lt_rpow h2n1_pos.le (by linarith) hp1_pos
    have heq : 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) =
        (2 : ℝ) ^ (p - 1) / ((p - 1) * ((2 : ℝ) ^ (p - 1) * (n : ℝ) ^ (p - 1))) := by
      have hne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
      field_simp [hne, hp1_pos.ne']
    rw [heq]
    exact div_lt_div_of_pos_left (by positivity)
      (mul_pos hp1_pos (Real.rpow_pos_of_pos h2n1_pos _))
      (mul_lt_mul_of_pos_left hrpow_lt hp1_pos)
  have hcore_gt : (2 : ℝ) ^ p <
      ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := by
    linarith
  have hfact : (1 + 2 / (n : ℝ) ^ 2) *
        (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - 1 / ((p - 1) * (n : ℝ) ^ (p - 1))) =
      (1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re -
        ((n : ℝ) ^ 2 + 2) / ((p - 1) * (n : ℝ) ^ (p + 1)) := by
    have hnp1 : (n : ℝ) ^ (p + 1) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      congr 1
      push_cast
      ring
    rw [hnp1]
    have hn2_ne : (n : ℝ) ^ (2 : ℕ) ≠ 0 := by positivity
    have hnp_ne : (n : ℝ) ^ (p - 1) ≠ 0 := by positivity
    field_simp [hn2_ne, hp1_pos.ne', hnp_ne]
  have hsecond_lt : (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p) < (2 : ℝ) ^ p := by
    have h2np : (3 : ℝ) ≤ (2 * (n : ℝ) - 1) ^ p := by
      have hbase : (3 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
      calc
        (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
        _ ≤ (3 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
        _ ≤ (2 * (n : ℝ) - 1) ^ p := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
    have hden_gt : 2 < (n : ℝ) * (2 * (n : ℝ) - 1) ^ p := by nlinarith
    have hnum : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by
      rw [Real.rpow_add zero_lt_two p 1, Real.rpow_one, mul_comm]
    rw [hnum, div_lt_iff₀ (by linarith)]
    nlinarith
  have h1_lt_coef : 1 < 1 + 2 / (n : ℝ) ^ 2 := by
    have : 0 < 2 / (n : ℝ) ^ 2 := by positivity
    linarith
  rw [cauchyToeplitzLowerCorr_def]
  nlinarith [hfact]

/-- Size-dependent two-sided bounds on the normalized $\ell_p$ norm $n^{-1/p} \|T_n\|_p$ for
$n \ge 2$ and $p > 1$. -/
theorem scaledLpNorm_cauchyToeplitz_gt_and_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    ((1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re -
        cauchyToeplitzLowerCorr n p) ^ (1 / p) <
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ∧
      (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) <
        (2 - 1 / (n : ℝ)) ^ (1 / p) *
          (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - cauchyToeplitzUpperCorr n p) ^
            (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  set W_n := ∑ k ∈ Finset.Icc 1 n,
    (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p
  have hW_nn : 0 ≤ W_n := Finset.sum_nonneg fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p)
  have hnorm_eq : (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      (((2 : ℝ) ^ p / (n : ℝ)) * W_n) ^ (1 / p) := by
    have hscale : (n : ℝ) ^ (-(1 / p)) = (1 / (n : ℝ)) ^ (1 / p) := by
      rw [one_div (n : ℝ), Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
    rw [matrixLpNorm_cauchyToeplitz_eq n hp0, hscale,
      ← Real.mul_rpow (by positivity) (mul_nonneg (by positivity) hW_nn)]
    congr 1
    ring
  rw [hnorm_eq]
  refine ⟨?_, ?_⟩
  · have hlow_pos := cauchyToeplitz_lower_radicand_pos hn hp
    refine Real.rpow_lt_rpow hlow_pos.le ?_ (one_div_pos.mpr hp0)
    set S_n := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p
    have hw_ge := weighted_odd_sum_ge hn1 hp0
    have hw_div : (1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p * S_n) -
        (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p) ≤
        ((2 : ℝ) ^ p / (n : ℝ)) * W_n := by
      have hmul := mul_le_mul_of_nonneg_left hw_ge
        (by positivity : 0 ≤ (2 : ℝ) ^ p / (n : ℝ) ^ 2)
      have hlhs_alg : ((2 : ℝ) ^ p / (n : ℝ) ^ 2) *
            ((((n : ℝ) ^ 2 + 2) * S_n) - 2 * (n : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) - 1) ^ p)) =
          (1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p * S_n) -
            (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p) := by
        have hnum : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by
          rw [Real.rpow_add zero_lt_two p 1, Real.rpow_one, mul_comm]
        have hden_ne : (2 * (n : ℝ) - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos h2n1_pos p).ne'
        rw [hnum]
        field_simp [hn_pos.ne', hden_ne]
      have hrhs_alg : ((2 : ℝ) ^ p / (n : ℝ) ^ 2) * ((n : ℝ) * W_n) =
          ((2 : ℝ) ^ p / (n : ℝ)) * W_n := by
        field_simp [hn_pos.ne']
      rwa [hlhs_alg, hrhs_alg] at hmul
    have hhh := mul_lt_mul_of_pos_left (sum_Icc_odd_rpow_gt_zeta_sub hn1 hp)
      (by positivity : 0 < (2 : ℝ) ^ p)
    have hhh_alg : (2 : ℝ) ^ p * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
          1 / ((2 : ℝ) ^ p * (p - 1) * (n : ℝ) ^ (p - 1))) =
        ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := by
      have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
      have hnp_ne : (n : ℝ) ^ (p - 1) ≠ 0 := by positivity
      field_simp [h2p_ne, hp1_pos.ne', hnp_ne]
    rw [hhh_alg] at hhh
    have hcoef_pos : 0 < 1 + 2 / (n : ℝ) ^ 2 := by positivity
    have hstep1 := mul_lt_mul_of_pos_left hhh hcoef_pos
    have hfact : (1 + 2 / (n : ℝ) ^ 2) *
          (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - 1 / ((p - 1) * (n : ℝ) ^ (p - 1))) -
          (2 : ℝ) ^ (p + 1) / ((n : ℝ) * (2 * (n : ℝ) - 1) ^ p) =
        (1 + 2 / (n : ℝ) ^ 2) * ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re -
          cauchyToeplitzLowerCorr n p := by
      have hnp1 : (n : ℝ) ^ (p + 1) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
        congr 1
        push_cast
        ring
      rw [cauchyToeplitzLowerCorr_def, hnp1]
      have hn2_ne : (n : ℝ) ^ (2 : ℕ) ≠ 0 := by positivity
      have hnp_ne : (n : ℝ) ^ (p - 1) ≠ 0 := by positivity
      have hden2_ne : (2 * (n : ℝ) - 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos h2n1_pos p).ne'
      field_simp [hn2_ne, hp1_pos.ne', hnp_ne, hden2_ne]
      ring
    linarith
  · have hup_pos := cauchyToeplitz_upper_radicand_pos hn hp
    have hcoef_pos : 0 < 2 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hn_ge2
      linarith
    rw [← Real.mul_rpow hcoef_pos.le hup_pos.le]
    refine Real.rpow_lt_rpow (mul_nonneg (by positivity) hW_nn) ?_ (one_div_pos.mpr hp0)
    set S_n := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p
    have hw_lt : ((2 : ℝ) ^ p / (n : ℝ)) * W_n < (2 - 1 / (n : ℝ)) * ((2 : ℝ) ^ p * S_n) := by
      have hmul := mul_lt_mul_of_pos_left (weighted_odd_sum_lt hn p)
        (by positivity : 0 < (2 : ℝ) ^ p / (n : ℝ))
      have hrhs_alg : ((2 : ℝ) ^ p / (n : ℝ)) * ((2 * (n : ℝ) - 1) * S_n) =
          (2 - 1 / (n : ℝ)) * ((2 : ℝ) ^ p * S_n) := by
        field_simp [hn_pos.ne']
      rwa [hrhs_alg] at hmul
    exact hw_lt.trans (mul_lt_mul_of_pos_left (two_rpow_mul_odd_zeta_sub n hp) hcoef_pos)

/-- For $n \ge 2$ and $p > 1$, the size-dependent upper bound strictly improves the asymptotic upper
bound $2^{1/p} ((2^p - 1) \zeta(p))^{1/p}$. -/
theorem cauchyToeplitz_upper_bound_lt_zeta_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    (2 - 1 / (n : ℝ)) ^ (1 / p) *
        (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re - cauchyToeplitzUpperCorr n p) ^ (1 / p) <
      (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoef_pos : 0 < 2 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hn_ge2
    linarith
  have hcoef_lt : 2 - 1 / (n : ℝ) < 2 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hup_pos := cauchyToeplitz_upper_radicand_pos hn hp
  have hcorr_pos : 0 < cauchyToeplitzUpperCorr n p := by
    rw [cauchyToeplitzUpperCorr_def]
    have : 0 < p - 1 := by linarith
    positivity
  have hzeta_pos := two_rpow_sub_one_mul_zeta_pos hp
  rw [← Real.mul_rpow hcoef_pos.le hup_pos.le, ← Real.mul_rpow zero_le_two hzeta_pos.le]
  refine Real.rpow_lt_rpow (mul_nonneg hcoef_pos.le hup_pos.le) ?_ (one_div_pos.mpr hp0)
  exact mul_lt_mul'' hcoef_lt (by linarith) hcoef_pos.le hup_pos.le

end Papers.arxiv_2501_17566
