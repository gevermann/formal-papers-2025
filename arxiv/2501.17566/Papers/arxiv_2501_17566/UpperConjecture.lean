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
public import Papers.arxiv_2501_17566.LowerConjecture
public import Papers.arxiv_2501_17566.LpBounds

import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Exponent $\eta_{p,n}$ and Complete Classification of Bozkurt's Upper Conjecture

This module formalizes under standard Lean axioms the complete classification of when the
normalized mixed norm $n^{-1/q} \|T_n\|_{p,q}$ of the canonical Cauchy–Toeplitz matrix
$T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$ satisfies Bozkurt's proposed upper bound
$4 (1 / 2 + 1 / (2^p - 1))^{1/p}$ in the regime $1 \le q \le p \le \infty$, together with the
negative resolution of Bozkurt's conjecture and concrete intended-domain witnesses across all
regimes.

## Main declarations

* `Papers.arxiv_2501_17566.inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le`: power-mean
  sandwich $n^{-1} \|T_n\|_{p,1} \le n^{-1/q} \|T_n\|_{p,q} \le n^{-1/p} \|T_n\|_p$ for $n \ge 1$
  and $1 \le q \le p < \infty$.
* `Papers.arxiv_2501_17566.scaledMixedNorm_one_one_eq`,
  `Papers.arxiv_2501_17566.inv_mul_matrixMixedNorm_one_one_seven_lt_six`,
  `Papers.arxiv_2501_17566.six_lt_inv_mul_matrixMixedNorm_one_one_eight`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_one_one_lt_six_of_le_seven`,
  `Papers.arxiv_2501_17566.six_lt_scaledMixedNorm_one_one_of_eight_le`, and
  `Papers.arxiv_2501_17566.tendsto_scaledMixedNorm_one_one_atTop`: closed-form odd-harmonic
  representation, exact $n = 7$ / $n = 8$ crossing bounds around $6$, and divergence to $+\infty$
  of $n^{-1} \|T_n\|_{1,1}$ as $n \to \infty$.
* `Papers.arxiv_2501_17566.existsUnique_criticalEta`,
  `Papers.arxiv_2501_17566.criticalEta`, `Papers.arxiv_2501_17566.one_lt_criticalEta`,
  `Papers.arxiv_2501_17566.criticalEta_le_self`, `Papers.arxiv_2501_17566.criticalEta_spec`,
  and `Papers.arxiv_2501_17566.criticalEta_unique`: the unique critical exponent
  $q = \eta_{p,n} \in (1, p]$ solving $n^{-1/q} \|T_n\|_{p,q} = 4 (1/2 + 1/(2^p - 1))^{1/p}$ when
  $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$.
* `Papers.arxiv_2501_17566.scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff`,
  `Papers.arxiv_2501_17566.bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_lt_bozkurtUpperRhsExt_iff`, and
  `Papers.arxiv_2501_17566.bozkurtUpperRhsExt_le_scaledMixedNorm_iff`: complete necessary and
  sufficient conditions for Bozkurt's upper inequality and its opposite over both finite exponents
  $1 \le q \le p < \infty$ and extended exponents $1 \le q \le p \le \infty$.
* `Papers.arxiv_2501_17566.not_bozkurtConjectureUpper`,
  `Papers.arxiv_2501_17566.not_bozkurtConjecture`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_three_halves_seven_lt`,
  `Papers.arxiv_2501_17566.bozkurtUpperRhs_le_scaledMixedNorm_three_halves_large`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_two_large_lt`,
  `Papers.arxiv_2501_17566.exists_thresholdN1_lt_eight_le_thresholdN2`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_two_mid_criticalDelta_lt`, and
  `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_two_mid_criticalDelta`: refutation
  of Bozkurt's upper and combined conjectures together with concrete higher-dimensional witnesses
  across every regime of the classification.

## Source correspondence

From `main.tex` (`arXiv:2501.17566v1`):
* Conjecture 1, upper inequality — refuted by `not_bozkurtConjectureUpper` and
  `not_bozkurtConjecture`.
* Theorem 4 — finite-exponent characterizations
  `scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff` and
  `bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff`, extended-exponent characterizations
  `scaledMixedNorm_lt_bozkurtUpperRhsExt_iff` and `bozkurtUpperRhsExt_le_scaledMixedNorm_iff`,
  and critical root `existsUnique_criticalEta`, `criticalEta`, `one_lt_criticalEta`,
  `criticalEta_le_self`, `criticalEta_spec`, and `criticalEta_unique`.
* Display `\label{mainthm2eq1}` and $p = 1$ analysis in the proof of Theorem 4 —
  `inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le`, `scaledMixedNorm_one_one_eq`,
  `inv_mul_matrixMixedNorm_one_one_seven_lt_six`,
  `six_lt_inv_mul_matrixMixedNorm_one_one_eight`,
  `scaledMixedNorm_one_one_lt_six_of_le_seven`, `six_lt_scaledMixedNorm_one_one_of_eight_le`, and
  `tendsto_scaledMixedNorm_one_one_atTop`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17566

/-! ### 1. Power-mean sandwich and $p = 1$ computations -/

/-- Power-mean sandwich for the normalized mixed norm of $T_n$: for $n \ge 1$ and finite exponents
$1 \le q \le p$, $n^{-1} \|T_n\|_{p,1} \le n^{-1/q} \|T_n\|_{p,q} \le n^{-1/p} \|T_n\|_p$. -/
theorem inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) ≤
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) ∧
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) ≤
        (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) := by
  have hp1 : 1 ≤ p := hq.trans hqp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hlhs : (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) =
      powerMean 1 (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) := by
    rw [← scaledMixedNorm_one_right, ← ENNReal.ofReal_one,
      scaledMixedNorm_eq_powerMean hn _ zero_lt_one]
  have hmid : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) =
      powerMean q (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) :=
    scaledMixedNorm_eq_powerMean hn _ hq0 _
  have hrhs : (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      powerMean p (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n)) := by
    rw [← matrixMixedNorm_self_eq_matrixLpNorm hp_ne, ← scaledMixedNorm_ofReal_right _ hp0,
      scaledMixedNorm_eq_powerMean hn _ hp0]
  rw [hlhs, hmid, hrhs]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx : ∀ j : Fin n, 0 < matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
    matrixColLpNorm_cauchyToeplitz_pos hp_enn
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hq with rfl | hlt
    · exact le_rfl
    · exact powerMean_le_powerMean_of_lt hx hlt
  · rcases eq_or_lt_of_le hqp with rfl | hlt
    · exact le_rfl
    · exact powerMean_le_powerMean_of_lt hx hlt

/-- For every $n \ge 1$, the normalized $(1, 1)$-norm $n^{-1} \|T_n\|_{1,1}$ equals
$4 \sum_{k=1}^n \frac{1}{2k - 1} - 2$. -/
theorem scaledMixedNorm_one_one_eq {n : ℕ} (hn : 1 ≤ n) :
    scaledMixedNorm 1 1 (cauchyToeplitz n) =
      4 * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1)) - 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [scaledMixedNorm_one_right, matrixMixedNorm_self_eq_matrixLpNorm one_ne_zero,
    ← ENNReal.ofReal_one, matrixLpNorm_cauchyToeplitz_eq n zero_lt_one]
  simp only [one_div_one, Real.rpow_one]
  have hsum : (∑ k ∈ Finset.Icc 1 n, (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) =
      2 * (n : ℝ) * (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1)) - (n : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) =
          2 * (n : ℝ) * ((1 : ℝ) / (2 * (k : ℝ) - 1)) - 1 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hden : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hden]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul, mul_one]
  rw [hsum]
  field_simp [hn_pos.ne']
  ring

/-- At $n = 7$, the normalized $(1, 1)$-norm $7^{-1} \|T_7\|_{1,1}$ is strictly less than $6$. -/
theorem inv_mul_matrixMixedNorm_one_one_seven_lt_six :
    (7 : ℝ)⁻¹ * matrixMixedNorm 1 1 (cauchyToeplitz 7) < 6 := by
  have h7 := scaledMixedNorm_one_one_eq (n := 7) (by omega)
  rw [scaledMixedNorm_one_right] at h7
  push_cast at h7
  rw [h7]
  have hIcc : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  push_cast
  norm_num

/-- At $n = 8$, the normalized $(1, 1)$-norm $8^{-1} \|T_8\|_{1,1}$ strictly exceeds $6$. -/
theorem six_lt_inv_mul_matrixMixedNorm_one_one_eight :
    6 < (8 : ℝ)⁻¹ * matrixMixedNorm 1 1 (cauchyToeplitz 8) := by
  have h8 := scaledMixedNorm_one_one_eq (n := 8) (by omega)
  rw [scaledMixedNorm_one_right] at h8
  push_cast at h8
  rw [h8]
  have hIcc : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  push_cast
  norm_num

/-- For $1 \le n \le 7$, the normalized mixed norm $n^{-1} \|T_n\|_{1,1}$ is strictly less than
$6$. -/
theorem scaledMixedNorm_one_one_lt_six_of_le_seven {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    scaledMixedNorm 1 1 (cauchyToeplitz n) < 6 := by
  rw [scaledMixedNorm_one_right]
  rcases eq_or_lt_of_le hn7 with rfl | hlt
  · simpa using inv_mul_matrixMixedNorm_one_one_seven_lt_six
  · have hmono := inv_mul_matrixMixedNorm_one_lt_of_lt hn1 hlt (p := 1) le_rfl
    rw [ENNReal.ofReal_one] at hmono
    push_cast at hmono
    exact hmono.trans inv_mul_matrixMixedNorm_one_one_seven_lt_six

/-- For $n \ge 8$, the normalized mixed norm $n^{-1} \|T_n\|_{1,1}$ strictly exceeds $6$. -/
theorem six_lt_scaledMixedNorm_one_one_of_eight_le {n : ℕ} (hn8 : 8 ≤ n) :
    6 < scaledMixedNorm 1 1 (cauchyToeplitz n) := by
  rw [scaledMixedNorm_one_right]
  rcases eq_or_lt_of_le hn8 with rfl | hlt
  · simpa using six_lt_inv_mul_matrixMixedNorm_one_one_eight
  · have hmono := inv_mul_matrixMixedNorm_one_lt_of_lt (n := 8) (by omega) hlt (p := 1) le_rfl
    rw [ENNReal.ofReal_one] at hmono
    push_cast at hmono
    exact six_lt_inv_mul_matrixMixedNorm_one_one_eight.trans hmono

private lemma sum_Icc_odd_inv_two_pow_ge (m : ℕ) :
    (m : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (2 * (k : ℝ) - 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let N : ℕ := 2 ^ m
    have hpow : 2 ^ (m + 1) = 2 * N := by dsimp [N]; ring
    have h1_le : 1 ≤ N := Nat.one_le_two_pow
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_Icc.mp hk1
      have h2 := Finset.mem_Icc.mp hk2
      omega
    have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) = Finset.Icc 1 (2 * N) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hpow, ← hunion, Finset.sum_union hdisj]
    have htail : (1 / 4 : ℝ) ≤
        ∑ k ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (2 * (k : ℝ) - 1) := by
      have hterm : ∀ k ∈ Finset.Icc (N + 1) (2 * N),
          (1 : ℝ) / (4 * (N : ℝ)) ≤ (1 : ℝ) / (2 * (k : ℝ) - 1) := by
        intro k hk
        have hk_mem := Finset.mem_Icc.mp hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hk2 : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk_mem.2
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h1_le
      calc
        (1 / 4 : ℝ) = (N : ℝ) * ((1 : ℝ) / (4 * (N : ℝ))) := by
          field_simp [hN_pos.ne']
        _ = ∑ _k ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (4 * (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * N + 1 - (N + 1) = N by omega, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (2 * (k : ℝ) - 1) :=
          Finset.sum_le_sum hterm
    change ((m + 1 : ℕ) : ℝ) / 4 ≤
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (2 * (k : ℝ) - 1)) +
        ∑ k ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / (2 * (k : ℝ) - 1)
    push_cast
    linarith

/-- As $n \to \infty$, the normalized $(1, 1)$-norm $n^{-1} \|T_n\|_{1,1}$ diverges to
$+\infty$. -/
theorem tendsto_scaledMixedNorm_one_one_atTop :
    Filter.Tendsto (fun n : ℕ ↦ scaledMixedNorm 1 1 (cauchyToeplitz n))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨m, hm⟩ := exists_nat_ge (B + 2)
  refine Filter.eventually_atTop.mpr ⟨2 ^ m, fun n hn ↦ ?_⟩
  have h1_pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hn1 : 1 ≤ n := h1_pow.trans hn
  have hsub : Finset.Icc (1 : ℕ) (2 ^ m) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hn
  have hmono : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (2 * (k : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_nonneg zero_le_one (by linarith)
  have hpow_lb := sum_Icc_odd_inv_two_pow_ge m
  rw [scaledMixedNorm_one_one_eq hn1]
  linarith

/-! ### 2. Critical exponent $\eta_{p,n}$ (`criticalEta`) -/

private lemma scaledMixedNorm_one_lt_bozkurtUpperRhs_of_le_thresholdN2 {p : ℝ} (hp1 : 1 < p)
    (hpm : p < criticalMu) {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ thresholdN2 p) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal 1) (cauchyToeplitz n) <
      bozkurtUpperRhs p := by
  rw [ENNReal.ofReal_one, scaledMixedNorm_one_right]
  have hlt := thresholdN2_lt_bozkurtUpperRhs hp1 hpm
  rcases eq_or_lt_of_le hn2 with rfl | hlt_n
  · exact hlt
  · exact (inv_mul_matrixMixedNorm_one_lt_of_lt hn hlt_n hp1.le).trans hlt

private lemma bozkurtUpperRhs_le_scaledMixedNorm_self_of_thresholdN1_lt {p : ℝ} (hp1 : 1 < p)
    (hpm : p < criticalMu) {n : ℕ} (hn1 : thresholdN1 p < n) :
    bozkurtUpperRhs p ≤
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [scaledMixedNorm_ofReal_right _ hp0, matrixMixedNorm_self_eq_matrixLpNorm hp_ne]
  exact (bozkurtUpperRhs_le_thresholdN1_succ hp1 hpm).trans
    (two_le_scaledLpNorm_cauchyToeplitz_and_le (by omega) (by omega) hp1.le).2

/-- For $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$, there exists a unique positive real
$q = \eta_{p,n}$ solving $n^{-1/q} \|T_n\|_{p,q} = 4 (1 / 2 + 1 / (2^p - 1))^{1/p}$. -/
theorem existsUnique_criticalEta {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) :
    ∃! q : ℝ, 0 < q ∧
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) =
        bozkurtUpperRhs p := by
  have h7 : 7 ≤ thresholdN1 p := seven_le_thresholdN1 hp1 hpm
  have hn_ge2 : 2 ≤ n := by omega
  have hn_ge1 : 1 ≤ n := by omega
  have hf1 := scaledMixedNorm_one_lt_bozkurtUpperRhs_of_le_thresholdN2 hp1 hpm hn_ge1 hn2
  have hfp := bozkurtUpperRhs_le_scaledMixedNorm_self_of_thresholdN1_lt hp1 hpm hn1
  have hcont : ContinuousOn
      (fun q : ℝ ↦ scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n))
      (Set.Icc 1 p) :=
    (continuousOn_scaledMixedNorm_cauchyToeplitz_right hn_ge1 hp1.le).mono
      fun _ hq ↦ lt_of_lt_of_le zero_lt_one hq.1
  obtain ⟨q₀, hq₀_Icc, hq₀_eq⟩ := intermediate_value_Icc hp1.le hcont ⟨hf1.le, hfp⟩
  dsimp only at hq₀_eq
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le zero_lt_one hq₀_Icc.1
  refine ⟨q₀, ⟨hq₀_pos, hq₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y q₀ with hlt | rfl | hgt
  · linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le hy_pos hlt]
  · rfl
  · linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le hq₀_pos hgt]

/-- The critical exponent $\eta_{p,n} \in (1, p]$ for $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$
solving $n^{-1/q} \|T_n\|_{p,q} = 4 (1 / 2 + 1 / (2^p - 1))^{1/p}$, totalized to $0$ outside that
regime. -/
noncomputable def criticalEta (p : ℝ) (n : ℕ) : ℝ :=
  if h : 1 < p ∧ p < criticalMu ∧ thresholdN1 p < n ∧ n ≤ thresholdN2 p then
    (existsUnique_criticalEta h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- Definitional unfolding of `criticalEta`. -/
theorem criticalEta_def (p : ℝ) (n : ℕ) :
    criticalEta p n =
      if h : 1 < p ∧ p < criticalMu ∧ thresholdN1 p < n ∧ n ≤ thresholdN2 p then
        (existsUnique_criticalEta h.1 h.2.1 h.2.2.1 h.2.2.2).choose
      else 0 := by
  rfl

/-- For $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$, the critical exponent $\eta_{p,n}$ is strictly
positive. -/
theorem criticalEta_pos {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) :
    0 < criticalEta p n := by
  rw [criticalEta_def]
  split_ifs with h
  · exact (existsUnique_criticalEta h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1.1
  · exact absurd ⟨hp1, hpm, hn1, hn2⟩ h

/-- Defining equation for $\eta_{p,n}$: for $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$,
$n^{-1/\eta_{p,n}} \|T_n\|_{p,\eta_{p,n}} = 4 (1 / 2 + 1 / (2^p - 1))^{1/p}$. -/
theorem criticalEta_spec {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal (criticalEta p n)) (cauchyToeplitz n) =
      bozkurtUpperRhs p := by
  rw [criticalEta_def]
  split_ifs with h
  · exact (existsUnique_criticalEta h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1.2
  · exact absurd ⟨hp1, hpm, hn1, hn2⟩ h

/-- Uniqueness of $\eta_{p,n}$ among all positive real numbers $q > 0$ when $1 < p < \mu$ and
$N_{1,p} < n \le N_{2,p}$. -/
theorem criticalEta_unique {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) {q : ℝ} (hq : 0 < q)
    (heq : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) =
      bozkurtUpperRhs p) :
    q = criticalEta p n := by
  rw [criticalEta_def]
  split_ifs with h
  · exact (existsUnique_criticalEta h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2 q ⟨hq, heq⟩
  · exact absurd ⟨hp1, hpm, hn1, hn2⟩ h

/-- For $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$, the critical exponent $\eta_{p,n}$ strictly
exceeds $1$. -/
theorem one_lt_criticalEta {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) :
    1 < criticalEta p n := by
  have h7 : 7 ≤ thresholdN1 p := seven_le_thresholdN1 hp1 hpm
  have hn_ge2 : 2 ≤ n := by omega
  have hf1 := scaledMixedNorm_one_lt_bozkurtUpperRhs_of_le_thresholdN2 hp1 hpm (by omega) hn2
  have heq := criticalEta_spec hp1 hpm hn1 hn2
  by_contra hle
  have hle' : criticalEta p n ≤ 1 := not_lt.mp hle
  rcases eq_or_lt_of_le hle' with h_eq | h_lt
  · rw [h_eq] at heq
    exact hf1.ne heq
  · have hmono := scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le
      (criticalEta_pos hp1 hpm hn1 hn2) h_lt
    linarith

/-- For $1 < p < \mu$ and $N_{1,p} < n \le N_{2,p}$, the critical exponent $\eta_{p,n}$ is at most
$p$. -/
theorem criticalEta_le_self {p : ℝ} (hp1 : 1 < p) (hpm : p < criticalMu) {n : ℕ}
    (hn1 : thresholdN1 p < n) (hn2 : n ≤ thresholdN2 p) :
    criticalEta p n ≤ p := by
  have h7 : 7 ≤ thresholdN1 p := seven_le_thresholdN1 hp1 hpm
  have hn_ge2 : 2 ≤ n := by omega
  have hfp := bozkurtUpperRhs_le_scaledMixedNorm_self_of_thresholdN1_lt hp1 hpm hn1
  have heq := criticalEta_spec hp1 hpm hn1 hn2
  by_contra hgt
  have hlt : p < criticalEta p n := not_le.mp hgt
  have hmono := scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le
    (zero_lt_one.trans hp1) hlt
  linarith

/-! ### 3. Complete classification of Bozkurt's upper conjecture -/

private lemma zeta_bound_le_bozkurtUpperRhs_of_criticalMu_le {p : ℝ} (hmu : criticalMu ≤ p) :
    (2 : ℝ) ^ (1 / p) * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) ^ (1 / p) ≤
      bozkurtUpperRhs p := by
  have hp1 : 1 < p := one_lt_criticalMu.trans_le hmu
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hle := (one_sub_two_rpow_inv_mul_zeta_le_iff hp1).mpr hmu
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  have hx_pos : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp0)
  have hinner_pos : 0 < (1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ p - 1) := by positivity
  have hzeta_nn : 0 ≤ ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re := by
    have hlow := sum_Icc_odd_rpow_lt_zeta_sub 1 hp1
    have hsum1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) = 1 := by
      rw [Finset.Icc_self, Finset.sum_singleton]
      push_cast
      norm_num
    have hrem_pos : 0 < 1 / (2 * (p - 1) * (2 * ((1 : ℕ) : ℝ) + 1) ^ (p - 1)) := by
      have : 0 < p - 1 := by linarith
      positivity
    have hodd_pos : 0 < (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by linarith
    have hid : ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re =
        (2 : ℝ) ^ p * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
      field_simp [h2p_pos.ne']
    rw [hid]
    exact (mul_pos h2p_pos hodd_pos).le
  have hrhs_eq : bozkurtUpperRhs p =
      ((4 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))) ^ (1 / p) := by
    rw [bozkurtUpperRhs_def, Real.mul_rpow (by positivity) hinner_pos.le,
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [← Real.mul_rpow zero_le_two hzeta_nn, hrhs_eq]
  refine Real.rpow_le_rpow (mul_nonneg zero_le_two hzeta_nn) ?_ (one_div_pos.mpr hp0).le
  have hlhs_base : 2 * (((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re) =
      (2 * (2 : ℝ) ^ p) * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
    field_simp [h2p_pos.ne']
  have hrhs_base : (4 : ℝ) ^ p * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) =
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
  rw [hlhs_base, hrhs_base]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma bozkurtUpperRhs_le_scaledMixedNorm_of_thresholdN2_lt {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp1 : 1 < p) (hpm : p < criticalMu) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hn2 : thresholdN2 p < n) :
    bozkurtUpperRhs p ≤
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) := by
  have h1 := bozkurtUpperRhs_le_thresholdN2_succ hp1 hpm
  have h2 : ((thresholdN2 p + 1 : ℕ) : ℝ)⁻¹ *
        matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p + 1)) ≤
      (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n) := by
    rcases eq_or_lt_of_le (by omega : thresholdN2 p + 1 ≤ n) with heq | hlt
    · rw [heq]
    · exact (inv_mul_matrixMixedNorm_one_lt_of_lt (by omega) hlt hp1.le).le
  exact (h1.trans h2).trans (inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le hn hq hqp).1

/-- Complete characterization of Bozkurt's strict upper inequality
$n^{-1/q} \|T_n\|_{p,q} < 4 (1 / 2 + 1 / (2^p - 1))^{1/p}$ for all $n \ge 1$ and finite exponents
$1 \le q \le p < \infty$. -/
theorem scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
        bozkurtUpperRhs p ↔
      ((p = 1 ∧ n ≤ 7) ∨ criticalMu ≤ p ∨
        (1 < p ∧ p < criticalMu ∧ n ≤ thresholdN1 p) ∨
        (1 < p ∧ p < criticalMu ∧ thresholdN1 p < n ∧ n ≤ thresholdN2 p ∧
          q < criticalEta p n)) := by
  have hp_ge1 : 1 ≤ p := hq.trans hqp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases eq_or_lt_of_le hp_ge1 with rfl | hp1
  · have hq1 : q = 1 := le_antisymm hqp hq
    subst hq1
    rw [ENNReal.ofReal_one, bozkurtUpperRhs_one]
    rcases le_or_gt n 7 with hn7 | hn8
    · exact ⟨fun _ ↦ Or.inl ⟨rfl, hn7⟩,
        fun _ ↦ scaledMixedNorm_one_one_lt_six_of_le_seven hn hn7⟩
    · refine ⟨fun hlt ↦ absurd hlt (six_lt_scaledMixedNorm_one_one_of_eight_le hn8).not_gt, ?_⟩
      rintro (⟨_, hn7⟩ | hmu | ⟨h11, _, _⟩ | ⟨h11, _, _, _, _⟩)
      · omega
      · linarith [one_lt_criticalMu]
      · exact (lt_irrefl 1 h11).elim
      · exact (lt_irrefl 1 h11).elim
  · rcases le_or_gt criticalMu p with hmu | hpm
    · have hlt : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
          bozkurtUpperRhs p :=
        ((inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le hn hq hqp).2.trans_lt
          (scaledLpNorm_cauchyToeplitz_lt_zeta_bound hn hp1)).trans_le
          (zeta_bound_le_bozkurtUpperRhs_of_criticalMu_le hmu)
      exact ⟨fun _ ↦ Or.inr (Or.inl hmu), fun _ ↦ hlt⟩
    · rcases le_or_gt n (thresholdN1 p) with hn1 | hn1
      · have hlt : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
            bozkurtUpperRhs p :=
          ((inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le hn hq hqp).2.trans
            (two_le_scaledLpNorm_cauchyToeplitz_and_le hn hn1 hp1.le).2).trans_lt
            (thresholdN1_lt_bozkurtUpperRhs hp1 hpm)
        exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨hp1, hpm, hn1⟩)), fun _ ↦ hlt⟩
      · rcases le_or_gt n (thresholdN2 p) with hn2 | hn2
        · have h7 : 7 ≤ thresholdN1 p := seven_le_thresholdN1 hp1 hpm
          have hn_ge2 : 2 ≤ n := by omega
          rw [← criticalEta_spec hp1 hpm hn1 hn2]
          have hmono_iff :
              scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
                scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal (criticalEta p n))
                  (cauchyToeplitz n) ↔
              q < criticalEta p n := by
            refine ⟨fun hlt ↦ ?_,
              fun hlt ↦ scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le hq0 hlt⟩
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
            · exact lt_irrefl _ hlt
            · linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right hn_ge2 hp1.le
                (criticalEta_pos hp1 hpm hn1 hn2) hgt]
          rw [hmono_iff]
          refine ⟨fun hq_lt ↦ Or.inr (Or.inr (Or.inr ⟨hp1, hpm, hn1, hn2, hq_lt⟩)), ?_⟩
          rintro (⟨rfl, _⟩ | hmu | ⟨_, _, hn1'⟩ | ⟨_, _, _, _, hq_lt⟩)
          · exact absurd hp1 (lt_irrefl 1)
          · linarith
          · omega
          · exact hq_lt
        · have hge := bozkurtUpperRhs_le_scaledMixedNorm_of_thresholdN2_lt hn hp1 hpm hq hqp hn2
          refine ⟨fun hlt ↦ absurd hlt hge.not_gt, ?_⟩
          rintro (⟨rfl, _⟩ | hmu | ⟨_, _, hn1'⟩ | ⟨_, _, _, hn2', _⟩)
          · exact absurd hp1 (lt_irrefl 1)
          · linarith
          · omega
          · omega

/-- Complete characterization of the opposite inequality
$4 (1 / 2 + 1 / (2^p - 1))^{1/p} \le n^{-1/q} \|T_n\|_{p,q}$ for all $n \ge 1$ and finite exponents
$1 \le q \le p < \infty$. -/
theorem bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    bozkurtUpperRhs p ≤
        scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) ↔
      ((p = 1 ∧ 8 ≤ n) ∨
        (1 < p ∧ p < criticalMu ∧ thresholdN1 p < n ∧ n ≤ thresholdN2 p ∧ criticalEta p n ≤ q) ∨
        (1 < p ∧ p < criticalMu ∧ thresholdN2 p < n)) := by
  have hp_ge1 : 1 ≤ p := hq.trans hqp
  rw [← not_lt, scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff hn hq hqp]
  constructor
  · intro hnot
    rcases eq_or_lt_of_le hp_ge1 with rfl | hp1
    · exact Or.inl ⟨rfl, by
        by_contra hlt8
        exact hnot (Or.inl ⟨rfl, by omega⟩)⟩
    · rcases le_or_gt criticalMu p with hmu | hpm
      · exact absurd (Or.inr (Or.inl hmu)) hnot
      · rcases le_or_gt n (thresholdN1 p) with hn1 | hn1
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨hp1, hpm, hn1⟩))) hnot
        · rcases le_or_gt n (thresholdN2 p) with hn2 | hn2
          · refine Or.inr (Or.inl ⟨hp1, hpm, hn1, hn2, not_lt.mp fun hq_lt ↦ ?_⟩)
            exact hnot (Or.inr (Or.inr (Or.inr ⟨hp1, hpm, hn1, hn2, hq_lt⟩)))
          · exact Or.inr (Or.inr ⟨hp1, hpm, hn2⟩)
  · rintro (⟨rfl, hn8⟩ | ⟨hp1, hpm, hn1, hn2, hq_ge⟩ | ⟨hp1, hpm, hn2⟩)
    · rintro (⟨_, hn7⟩ | hmu | ⟨h11, _, _⟩ | ⟨h11, _, _, _, _⟩)
      · omega
      · linarith [one_lt_criticalMu]
      · exact lt_irrefl 1 h11
      · exact lt_irrefl 1 h11
    · rintro (⟨rfl, _⟩ | hmu | ⟨_, _, hn1'⟩ | ⟨_, _, _, _, hq_lt⟩) <;> first | omega | linarith
    · rintro (⟨rfl, _⟩ | hmu | ⟨_, _, hn1'⟩ | ⟨_, _, _, hn2', _⟩)
      · exact lt_irrefl 1 hp1
      · linarith
      · linarith [Nat.lt_of_le_of_lt (thresholdN1_le_thresholdN2 hp1 hpm) hn2, hn1']
      · omega

/-- Extended-exponent characterization of Bozkurt's strict upper inequality
$n^{-1/q} \|T_n\|_{p,q} < \mathrm{bozkurtUpperRhsExt}(p)$ for all $n \ge 1$ and
$1 \le q \le p \le \infty$. -/
theorem scaledMixedNorm_lt_bozkurtUpperRhsExt_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    scaledMixedNorm p q (cauchyToeplitz n) < bozkurtUpperRhsExt p ↔
      ((p = 1 ∧ n ≤ 7) ∨ ENNReal.ofReal criticalMu ≤ p ∨
        (1 < p ∧ p < ENNReal.ofReal criticalMu ∧ n ≤ thresholdN1 p.toReal) ∨
        (1 < p ∧ p < ENNReal.ofReal criticalMu ∧ thresholdN1 p.toReal < n ∧
          n ≤ thresholdN2 p.toReal ∧ q < ENNReal.ofReal (criticalEta p.toReal n))) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [scaledMixedNorm_top_left_cauchyToeplitz hn hq, bozkurtUpperRhsExt_top]
    exact ⟨fun _ ↦ Or.inr (Or.inl le_top), fun _ ↦ by norm_num⟩
  · have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
    have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    have hq_ofReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
    have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
    have hp_nn : 0 ≤ p.toReal := by linarith
    have hiff := scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff (n := n) hn hq_real hqp_real
    rw [← bozkurtUpperRhsExt_ofReal hp_nn, hp_ofReal, hq_ofReal] at hiff
    rw [hiff]
    have hp_eq1 : p.toReal = 1 ↔ p = 1 := ENNReal.toReal_eq_one_iff p
    have hmu_le : criticalMu ≤ p.toReal ↔ ENNReal.ofReal criticalMu ≤ p :=
      (ENNReal.ofReal_le_iff_le_toReal hp_top).symm
    have hp_gt1 : 1 < p.toReal ↔ 1 < p := by
      rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
    have hp_lt_mu : p.toReal < criticalMu ↔ p < ENNReal.ofReal criticalMu :=
      (ENNReal.lt_ofReal_iff_toReal_lt hp_top).symm
    constructor
    · rintro (⟨hp1, hn7⟩ | hmu | ⟨hp1, hpm, hn1⟩ | ⟨hp1, hpm, hn1, hn2, hq_lt⟩)
      · exact Or.inl ⟨hp_eq1.mp hp1, hn7⟩
      · exact Or.inr (Or.inl (hmu_le.mp hmu))
      · exact Or.inr (Or.inr (Or.inl ⟨hp_gt1.mp hp1, hp_lt_mu.mp hpm, hn1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hp_gt1.mp hp1, hp_lt_mu.mp hpm, hn1, hn2,
          (ENNReal.lt_ofReal_iff_toReal_lt hq_top).mpr hq_lt⟩))
    · rintro (⟨hp1, hn7⟩ | hmu | ⟨hp1, hpm, hn1⟩ | ⟨hp1, hpm, hn1, hn2, hq_lt⟩)
      · exact Or.inl ⟨hp_eq1.mpr hp1, hn7⟩
      · exact Or.inr (Or.inl (hmu_le.mpr hmu))
      · exact Or.inr (Or.inr (Or.inl ⟨hp_gt1.mpr hp1, hp_lt_mu.mpr hpm, hn1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hp_gt1.mpr hp1, hp_lt_mu.mpr hpm, hn1, hn2,
          (ENNReal.lt_ofReal_iff_toReal_lt hq_top).mp hq_lt⟩))

/-- Extended-exponent characterization of the opposite inequality
$\mathrm{bozkurtUpperRhsExt}(p) \le n^{-1/q} \|T_n\|_{p,q}$ for all $n \ge 1$ and
$1 \le q \le p \le \infty$. -/
theorem bozkurtUpperRhsExt_le_scaledMixedNorm_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) :
    bozkurtUpperRhsExt p ≤ scaledMixedNorm p q (cauchyToeplitz n) ↔
      ((p = 1 ∧ 8 ≤ n) ∨
        (1 < p ∧ p < ENNReal.ofReal criticalMu ∧ thresholdN1 p.toReal < n ∧
          n ≤ thresholdN2 p.toReal ∧ ENNReal.ofReal (criticalEta p.toReal n) ≤ q) ∨
        (1 < p ∧ p < ENNReal.ofReal criticalMu ∧ thresholdN2 p.toReal < n)) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [scaledMixedNorm_top_left_cauchyToeplitz hn hq, bozkurtUpperRhsExt_top]
    refine ⟨fun h ↦ by norm_num at h, ?_⟩
    rintro (⟨ht, _⟩ | ⟨_, hlt, _, _, _⟩ | ⟨_, hlt, _⟩)
    · exact (ENNReal.top_ne_one ht).elim
    · exact absurd hlt not_top_lt
    · exact absurd hlt not_top_lt
  · have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
    have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
    have hq_ofReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
    have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
    have hp_nn : 0 ≤ p.toReal := by linarith
    have hiff := bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff (n := n) hn hq_real hqp_real
    rw [← bozkurtUpperRhsExt_ofReal hp_nn, hp_ofReal, hq_ofReal] at hiff
    rw [hiff]
    have hp_eq1 : p.toReal = 1 ↔ p = 1 := ENNReal.toReal_eq_one_iff p
    have hp_gt1 : 1 < p.toReal ↔ 1 < p := by
      rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
    have hp_lt_mu : p.toReal < criticalMu ↔ p < ENNReal.ofReal criticalMu :=
      (ENNReal.lt_ofReal_iff_toReal_lt hp_top).symm
    constructor
    · rintro (⟨hp1, hn8⟩ | ⟨hp1, hpm, hn1, hn2, hq_ge⟩ | ⟨hp1, hpm, hn2⟩)
      · exact Or.inl ⟨hp_eq1.mp hp1, hn8⟩
      · exact Or.inr (Or.inl ⟨hp_gt1.mp hp1, hp_lt_mu.mp hpm, hn1, hn2,
          (ENNReal.ofReal_le_iff_le_toReal hq_top).mpr hq_ge⟩)
      · exact Or.inr (Or.inr ⟨hp_gt1.mp hp1, hp_lt_mu.mp hpm, hn2⟩)
    · rintro (⟨hp1, hn8⟩ | ⟨hp1, hpm, hn1, hn2, hq_ge⟩ | ⟨hp1, hpm, hn2⟩)
      · exact Or.inl ⟨hp_eq1.mpr hp1, hn8⟩
      · exact Or.inr (Or.inl ⟨hp_gt1.mpr hp1, hp_lt_mu.mpr hpm, hn1, hn2,
          (ENNReal.ofReal_le_iff_le_toReal hq_top).mp hq_ge⟩)
      · exact Or.inr (Or.inr ⟨hp_gt1.mpr hp1, hp_lt_mu.mpr hpm, hn2⟩)

/-! ### 4. Resolution of Bozkurt's conjecture and concrete intended-domain witnesses -/

/-- Disproof of the upper-bound half of Bozkurt's conjecture (`bozkurtConjectureUpper`), witnessed
on higher-dimensional Cauchy–Toeplitz matrices such as $(n, p, q) = (8, 1, 1)$. -/
theorem not_bozkurtConjectureUpper : ¬ bozkurtConjectureUpper := by
  intro h
  have hlt := bozkurtConjectureUpper_iff.mp h 8 (by omega) 1 1 le_rfl le_rfl
  have hge : bozkurtUpperRhsExt 1 ≤ scaledMixedNorm 1 1 (cauchyToeplitz 8) :=
    (bozkurtUpperRhsExt_le_scaledMixedNorm_iff (by omega : 1 ≤ 8) le_rfl le_rfl).mpr
      (Or.inl ⟨rfl, le_rfl⟩)
  exact hlt.not_ge hge

/-- Disproof of Bozkurt's combined conjecture (`bozkurtConjecture`). -/
theorem not_bozkurtConjecture : ¬ bozkurtConjecture := fun h ↦
  not_bozkurtConjectureUpper (bozkurtConjecture_iff.mp h).1

/-- Concrete subcritical-dimension witness at $p = 3 / 2 \in (1, \mu)$, $q = 5 / 4$, and $n = 7$:
$7^{-4/5} \|T_7\|_{3/2, 5/4} < 4 (1 / 2 + 1 / (2^{3/2} - 1))^{2/3}$. -/
theorem scaledMixedNorm_three_halves_seven_lt :
    scaledMixedNorm (ENNReal.ofReal (3 / 2)) (ENNReal.ofReal (5 / 4)) (cauchyToeplitz 7) <
      bozkurtUpperRhs (3 / 2) := by
  rw [scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff (by omega : 1 ≤ 7)
    (by norm_num : (1 : ℝ) ≤ 5 / 4) (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)]
  exact Or.inr (Or.inr (Or.inl ⟨by norm_num, three_halves_lt_criticalMu,
    seven_le_thresholdN1 (by norm_num) three_halves_lt_criticalMu⟩))

/-- Concrete supercritical-dimension witness at $p = 3 / 2 \in (1, \mu)$, $q = 5 / 4$, and
$n = N_{2, 3/2} + 1 \ge 8$, where Bozkurt's upper inequality fails:
$4 (1 / 2 + 1 / (2^{3/2} - 1))^{2/3} \le n^{-4/5} \|T_n\|_{3/2, 5/4}$. -/
theorem bozkurtUpperRhs_le_scaledMixedNorm_three_halves_large :
    bozkurtUpperRhs (3 / 2) ≤
      scaledMixedNorm (ENNReal.ofReal (3 / 2)) (ENNReal.ofReal (5 / 4))
        (cauchyToeplitz (thresholdN2 (3 / 2) + 1)) := by
  rw [bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff (by omega : 1 ≤ thresholdN2 (3 / 2) + 1)
    (by norm_num : (1 : ℝ) ≤ 5 / 4) (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)]
  exact Or.inr (Or.inr ⟨by norm_num, three_halves_lt_criticalMu, Nat.lt_succ_self _⟩)

/-- Concrete supercritical-exponent witness at $p = 2 > \mu$, $q = 3 / 2$, and $n = 10$:
$10^{-2/3} \|T_{10}\|_{2, 3/2} < 4 (1 / 2 + 1 / (2^2 - 1))^{1/2}$. -/
theorem scaledMixedNorm_two_large_lt :
    scaledMixedNorm 2 (ENNReal.ofReal (3 / 2)) (cauchyToeplitz 10) < bozkurtUpperRhs 2 := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff (by omega : 1 ≤ 10)
    (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)]
  exact Or.inr (Or.inl criticalMu_lt_two.le)

private lemma continuous_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun p : ℝ ↦ ∑ i ∈ s, f i p) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ continuous_const) fun i s hi ih hf ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (hf i (Finset.mem_insert_self i s)).add
    (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma continuousOn_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Ici 1)) :
    ContinuousOn (fun p : ℝ ↦ ∑ i ∈ s, f i p) (Set.Ici 1) := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ continuousOn_const) fun i s hi ih hf ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (hf i (Finset.mem_insert_self i s)).add
    (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma continuousOn_inv_mul_matrixMixedNorm_one_Ici (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn
      (fun p : ℝ ↦ (n : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz n))
      (Set.Ici 1) := by
  have hne : ∀ i j : Fin n, cauchyToeplitz n i j ≠ 0 := fun i j ↦ by
    rw [cauchyToeplitz_apply]
    exact div_ne_zero two_ne_zero (by simpa using one_add_two_mul_sub_ne_zero (i : ℤ) (j : ℤ))
  have hsum_cont : ∀ j : Fin n,
      Continuous (fun p : ℝ ↦ ∑ i : Fin n, |cauchyToeplitz n i j| ^ p) := fun j ↦
    continuous_finset_sum_local Finset.univ fun i _ ↦
      Real.continuous_const_rpow (abs_ne_zero.mpr (hne i j))
  have hcol_cont : ∀ j : Fin n,
      ContinuousOn (fun p : ℝ ↦ (∑ i : Fin n, |cauchyToeplitz n i j| ^ p) ^ (1 / p))
        (Set.Ici 1) := fun j p hp ↦ by
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
    have hpos : 0 < ∑ i : Fin n, |cauchyToeplitz n i j| ^ p :=
      Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hne i j)) p)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ((hsum_cont j).continuousAt.rpow
      (continuousAt_const.div continuousAt_id hp0.ne') (Or.inl hpos.ne')).continuousWithinAt
  have hall : ContinuousOn
      (fun p : ℝ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, (∑ i : Fin n, |cauchyToeplitz n i j| ^ p) ^ (1 / p))
      (Set.Ici 1) :=
    continuousOn_const.mul (continuousOn_finset_sum_local Finset.univ fun j _ ↦ hcol_cont j)
  refine hall.congr fun p hp ↦ ?_
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [matrixMixedNorm_one_right_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ matrixColLpNorm_ofReal_eq_sum hp0 _ j

private lemma continuousOn_scaledLpNorm_Ici (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn
      (fun p : ℝ ↦ (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n))
      (Set.Ici 1) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn_ge1
  let W : ℝ → ℝ := fun p ↦ (2 : ℝ) ^ p * ∑ k ∈ Finset.Icc 1 n,
    (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p
  have hW_cont : Continuous W := by
    refine (Real.continuous_const_rpow two_ne_zero).mul
      (continuous_finset_sum_local (Finset.Icc 1 n) fun k hk ↦ ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hbase_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
    exact continuous_const.div (Real.continuous_const_rpow hbase_pos.ne')
      fun p ↦ (Real.rpow_pos_of_pos hbase_pos p).ne'
  have hW_pos : ∀ p : ℝ, 0 < W p := fun p ↦ by
    refine mul_pos (Real.rpow_pos_of_pos two_pos p) ?_
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have h1_pos : 0 < (2 * (n : ℝ) - 2 * ((1 : ℕ) : ℝ) + 1) /
        (2 * ((1 : ℕ) : ℝ) - 1) ^ p := by
      push_cast
      exact div_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) p)
    have h1_le := Finset.single_le_sum
      (f := fun k : ℕ ↦ (2 * (n : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p)
      (fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        exact div_nonneg (by linarith) (Real.rpow_nonneg (by linarith) p)) h1_mem
    linarith
  have hall : ContinuousOn (fun p : ℝ ↦ (n : ℝ) ^ (-(1 / p)) * W p ^ (1 / p)) (Set.Ici 1) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
    have hexp : ContinuousAt (fun t : ℝ ↦ 1 / t) p :=
      continuousAt_const.div continuousAt_id hp0.ne'
    exact ((continuousAt_const.rpow hexp.neg (Or.inl hn_pos.ne')).mul
      (hW_cont.continuousAt.rpow hexp (Or.inl (hW_pos p).ne'))).continuousWithinAt
  refine hall.congr fun p hp ↦ ?_
  rw [matrixLpNorm_cauchyToeplitz_eq n (lt_of_lt_of_le zero_lt_one hp)]

private lemma continuousOn_bozkurtUpperRhs_Ici :
    ContinuousOn bozkurtUpperRhs (Set.Ici 1) := by
  intro p hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp0
  have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 := sub_ne_zero.mpr h2p_gt.ne'
  have hbase_pos : 0 < (1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ p - 1) := by
    have : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt
    positivity
  have hbase_cont : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ t - 1)) p :=
    continuousAt_const.add
      (continuousAt_const.div
        ((Real.continuous_const_rpow two_ne_zero).continuousAt.sub continuousAt_const) hden_ne)
  have hexp_cont : ContinuousAt (fun t : ℝ ↦ 1 / t) p :=
    continuousAt_const.div continuousAt_id hp0.ne'
  have hcont : ContinuousAt
      (fun t : ℝ ↦ 4 * ((1 : ℝ) / 2 + 1 / ((2 : ℝ) ^ t - 1)) ^ (1 / t)) p :=
    continuousAt_const.mul (hbase_cont.rpow hexp_cont (Or.inl hbase_pos.ne'))
  exact (hcont.congr (Filter.Eventually.of_forall fun t ↦ (bozkurtUpperRhs_def t).symm)
    ).continuousWithinAt

/-- Non-vacuity of the critical transition regime $N_{1,p} < n \le N_{2,p}$ and strict interiority
of $\eta_{p,n}$: there exists $p \in (1, \mu)$ such that $N_{1,p} = 7$, $8 \le N_{2,p}$, and
$1 < \eta_{p,8} < p$, witnessing both strict interior branches $1 < q < \eta_{p,8}$ and
$\eta_{p,8} < q < p$ on $T_8$. -/
theorem exists_thresholdN1_lt_eight_le_thresholdN2 :
    ∃ p : ℝ, 1 < p ∧ p < criticalMu ∧
      thresholdN1 p = 7 ∧ 8 ≤ thresholdN2 p ∧
      1 < criticalEta p 8 ∧ criticalEta p 8 < p := by
  let f : ℝ → ℝ := fun p ↦
    ((8 : ℕ) : ℝ)⁻¹ * matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz 8)
  let g : ℝ → ℝ := fun p ↦
    ((8 : ℕ) : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 8)
  let H : ℝ → ℝ := fun p ↦ (f p + g p) / 2 - bozkurtUpperRhs p
  have hsub : Set.Icc 1 criticalMu ⊆ Set.Ici 1 := fun _ hx ↦ hx.1
  have hH_cont : ContinuousOn H (Set.Icc 1 criticalMu) :=
    (((((continuousOn_inv_mul_matrixMixedNorm_one_Ici 8 (by omega)).add
      (continuousOn_scaledLpNorm_Ici 8 (by omega))).div_const 2).sub
      continuousOn_bozkurtUpperRhs_Ici).mono hsub)
  have hf1_gt : 6 < f 1 := by
    dsimp only [f]
    rw [ENNReal.ofReal_one]
    push_cast
    exact six_lt_inv_mul_matrixMixedNorm_one_one_eight
  have hg1_eq : g 1 = f 1 := by
    dsimp only [f, g]
    rw [ENNReal.ofReal_one, one_div_one, Real.rpow_neg_one,
      matrixMixedNorm_self_eq_matrixLpNorm one_ne_zero]
  have hH1_pos : 0 < H 1 := by
    dsimp only [H]
    rw [hg1_eq, bozkurtUpperRhs_one]
    linarith
  have hmu_gt1 : 1 < criticalMu := one_lt_criticalMu
  have hf_le_g_mu : f criticalMu ≤ g criticalMu := by
    have h := inv_mul_matrixMixedNorm_one_le_scaledMixedNorm_and_le (n := 8) (by omega)
      (p := criticalMu) (q := 1) le_rfl hmu_gt1.le
    exact h.1.trans h.2
  have hg_mu_lt : g criticalMu < bozkurtUpperRhs criticalMu :=
    (scaledLpNorm_cauchyToeplitz_lt_zeta_bound (n := 8) (by omega) hmu_gt1).trans_le
      (zeta_bound_le_bozkurtUpperRhs_of_criticalMu_le le_rfl)
  have hH_mu_neg : H criticalMu < 0 := by
    dsimp only [H]
    linarith
  obtain ⟨p, hp_Icc, hp_zero⟩ := intermediate_value_Icc' hmu_gt1.le hH_cont
    ⟨hH_mu_neg.le, hH1_pos.le⟩
  have hp1 : 1 < p := lt_of_le_of_ne hp_Icc.1 fun h ↦ by
    rw [← h] at hp_zero
    exact hH1_pos.ne' hp_zero
  have hpm : p < criticalMu := lt_of_le_of_ne hp_Icc.2 fun h ↦ by
    rw [h] at hp_zero
    exact hH_mu_neg.ne hp_zero
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hfg_lt : f p < g p := by
    have hf_eq : f p =
        scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal 1) (cauchyToeplitz 8) := by
      rw [ENNReal.ofReal_one, scaledMixedNorm_one_right]
    have hg_eq : g p =
        scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz 8) := by
      rw [scaledMixedNorm_ofReal_right _ hp0, matrixMixedNorm_self_eq_matrixLpNorm hp_ne]
    rw [hf_eq, hg_eq]
    exact scaledMixedNorm_cauchyToeplitz_strictMono_right (by omega : 2 ≤ 8) hp1.le zero_lt_one hp1
  have hf_lt_B : f p < bozkurtUpperRhs p := by
    dsimp only [H] at hp_zero
    linarith
  have hB_lt_g : bozkurtUpperRhs p < g p := by
    dsimp only [H] at hp_zero
    linarith
  have hN1_eq : thresholdN1 p = 7 := by
    have h7_lt := scaledLpNorm_seven_lt_bozkurtUpperRhs hp1.le
    have huniq := (existsUnique_thresholdN1 hp1 hpm).choose_spec.2 7
      ⟨by omega, h7_lt, hB_lt_g.le⟩
    rw [thresholdN1_def]
    split_ifs with h
    · exact huniq.symm
    · exact absurd ⟨hp1, hpm⟩ h
  have h8_le_N2 : 8 ≤ thresholdN2 p := by
    by_contra hlt
    have hsucc_le : thresholdN2 p + 1 ≤ 8 := by omega
    have h1 := bozkurtUpperRhs_le_thresholdN2_succ hp1 hpm
    have h2 : ((thresholdN2 p + 1 : ℕ) : ℝ)⁻¹ *
          matrixMixedNorm (ENNReal.ofReal p) 1 (cauchyToeplitz (thresholdN2 p + 1)) ≤ f p := by
      rcases eq_or_lt_of_le hsucc_le with heq | hlt'
      · dsimp only [f]; rw [heq]
      · exact (inv_mul_matrixMixedNorm_one_lt_of_lt (by omega) hlt' hp1.le).le
    linarith
  have hn1_8 : thresholdN1 p < 8 := by omega
  have heta_gt1 : 1 < criticalEta p 8 := one_lt_criticalEta hp1 hpm hn1_8 h8_le_N2
  have heta_lt_p : criticalEta p 8 < p := by
    refine lt_of_le_of_ne (criticalEta_le_self hp1 hpm hn1_8 h8_le_N2) fun heq ↦ ?_
    have hspec := criticalEta_spec hp1 hpm hn1_8 h8_le_N2
    rw [heq, scaledMixedNorm_ofReal_right _ hp0,
      matrixMixedNorm_self_eq_matrixLpNorm hp_ne] at hspec
    exact hB_lt_g.ne hspec.symm
  exact ⟨p, hp1, hpm, hN1_eq, h8_le_N2, heta_gt1, heta_lt_p⟩

/-- Concrete witness for the lower conjecture at $p_0 = (1 + \delta) / 2 \in (1, \delta)$ on $T_2$
with $q = (p_0 + \delta_{p_0}) / 2 \in (p_0, \delta_{p_0})$, where Bozkurt's lower bound fails
strictly. -/
theorem scaledMixedNorm_two_mid_criticalDelta_lt :
    scaledMixedNorm (ENNReal.ofReal ((1 + criticalDelta) / 2))
      (ENNReal.ofReal (((1 + criticalDelta) / 2 +
        criticalDeltaSub ((1 + criticalDelta) / 2)) / 2))
      (cauchyToeplitz 2) <
      bozkurtLowerRhs ((1 + criticalDelta) / 2) := by
  set p₀ : ℝ := (1 + criticalDelta) / 2
  have hp1 : 1 < p₀ := by dsimp only [p₀]; linarith [one_lt_criticalDelta]
  have hpd : p₀ < criticalDelta := by dsimp only [p₀]; linarith [one_lt_criticalDelta]
  have hsub : p₀ < criticalDeltaSub p₀ := lt_criticalDeltaSub hp1 hpd
  rw [scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff (by omega : 1 ≤ 2) hp1.le
    (by linarith : p₀ < (p₀ + criticalDeltaSub p₀) / 2)]
  exact Or.inr ⟨rfl, Or.inr ⟨hp1, hpd, by linarith⟩⟩

/-- Concrete witness for the lower conjecture at $p_0 = (1 + \delta) / 2 \in (1, \delta)$ on $T_2$
with $q = \delta_{p_0} + 1 > \delta_{p_0}$, where Bozkurt's lower bound holds. -/
theorem bozkurtLowerRhs_le_scaledMixedNorm_two_mid_criticalDelta :
    bozkurtLowerRhs ((1 + criticalDelta) / 2) ≤
      scaledMixedNorm (ENNReal.ofReal ((1 + criticalDelta) / 2))
        (ENNReal.ofReal (criticalDeltaSub ((1 + criticalDelta) / 2) + 1))
        (cauchyToeplitz 2) := by
  set p₀ : ℝ := (1 + criticalDelta) / 2
  have hp1 : 1 < p₀ := by dsimp only [p₀]; linarith [one_lt_criticalDelta]
  have hpd : p₀ < criticalDelta := by dsimp only [p₀]; linarith [one_lt_criticalDelta]
  have hsub : p₀ < criticalDeltaSub p₀ := lt_criticalDeltaSub hp1 hpd
  rw [bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff (by omega : 1 ≤ 2) hp1.le
    (by linarith : p₀ < criticalDeltaSub p₀ + 1)]
  exact Or.inr ⟨rfl, Or.inr ⟨hp1, hpd, by linarith⟩⟩

end Papers.arxiv_2501_17566
