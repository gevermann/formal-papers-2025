module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.RpcdPolynomials

import Mathlib.Data.Nat.Choose.Sum

/-!
# RPCD Upper Bounds for Small and Moderate $\sigma$ (Cases I–II & Appendix D)

Formalizes the polynomial truncation bounds (`eq:t1ub`, `eq:t2ub`, `eq:t2intersection`), the
binomial coefficient antitonicity lemma (`lem:binom`, `eq:binomlb`), Case I ($\sigma \in (0, 3/5]$)
and Case II ($\sigma \in [3/5, 4/5]$) of the RPCD permutation-invariant upper bound
(`caseI_T1_bound`, `caseI_T2_bound`, `caseII_T1_bound`, `caseII_T2_bound`), and the refined
4th-order Taylor bounds from Appendix D (`T1_fourth_order_bound`, `T2_fourth_order_bound`,
`T2_fourth_order_comparison`), all under standard Lean axioms.

## Source correspondence

Formalizes Appendix B.2 (`secb.tex:671-1038`, `eq:t1ub`, `eq:t2intersection`, `eq:t2ub`,
`lem:binom`, `eq:binomlb`, `eq:p1diff`, `eq:p2diff`) and Appendix D (`secd.tex:38-56`) of
`arXiv:2505.23152`.

## Notes on source formulas

- Lemma `lem:binom` (`secb.tex:823`) states $1 \le r < n$, while `secb.tex:853` applies it for
  $r = 2k$ up to $2n - 2$; the paper's proof holds unchanged for $1 \le r < 2n$
  (`choose_two_mul_div_pow_antitone`).
- `secb.tex:915` prints $2p_1 + q_1 \ge 0$ where $2p_2 + q_2 \ge 0$ is intended, and `secb.tex:923`
  states monotonicity of $P_2(m, \sigma)/(m(m-1))$ for $m \ge 2$ whereas `eq:p2diff` applies for
  $m \ge 7$ (at $m = 6$, $t_{2,6} = 56$ uses the $k = n$ branch); Case I (`secb.tex:992`) only uses
  $m \ge 7$.
- `secd.tex:41` prints $-(2 + 1/n)\sigma$ in the 4th-order upper bound for $T_1/(n(n-1))$, whereas
  the exact $k = 1$ coefficient $t_{1,1}/(n(n-1))$ is $-(2 + 2/n)$, which matches `eq:leerpcd` and
  implies the printed display for $\sigma > 0$ (`T1_fourth_order_bound`,
  `T1_fourth_order_bound_secd`).
-/

open scoped BigOperators

namespace Papers.arxiv_2505_23152

public section

/-! ### Private Coefficient-Branch and Bernstein Helpers -/

private lemma t1Coeff_zero (n : ℕ) : t1Coeff n 0 = (n : ℤ) ^ 2 - (n : ℤ) := by
  rw [t1Coeff_def]; simp

private lemma t1Coeff_le_odd {n k : ℕ} (hk0 : k ≠ 0) (hkn : k ≤ n) (hodd : k % 2 = 1) :
    t1Coeff n k = ((n : ℤ) - 1) * (k : ℤ) - 2 * (n : ℤ) ^ 2 - (n : ℤ) + 3 := by
  rw [t1Coeff_def, ite_eq_right hk0, ite_eq_left hkn, ite_eq_left hodd]

private lemma t1Coeff_le_even {n k : ℕ} (hk0 : k ≠ 0) (hkn : k ≤ n) (heven : k % 2 = 0) :
    t1Coeff n k = -((n : ℤ) + 1) * (k : ℤ) + 2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) + 2 := by
  rw [t1Coeff_def, ite_eq_right hk0, ite_eq_left hkn, ite_eq_right (by omega)]

private lemma t1Coeff_gt_odd {n k : ℕ} (hkn : n < k) (hk2n : k ≤ 2 * n) (hodd : k % 2 = 1) :
    t1Coeff n k = ((n : ℤ) + 1) * (k : ℤ) - 2 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 1 := by
  rw [t1Coeff_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk2n,
    ite_eq_left hodd]

private lemma t1Coeff_gt_even {n k : ℕ} (hkn : n < k) (hk2n : k ≤ 2 * n) (heven : k % 2 = 0) :
    t1Coeff n k = -((n : ℤ) - 1) * (k : ℤ) + 2 * (n : ℤ) ^ 2 - 2 := by
  rw [t1Coeff_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk2n,
    ite_eq_right (by omega)]

private lemma t2Coeff_zero (n : ℕ) : t2Coeff n 0 = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
  rw [t2Coeff_def]; simp

private lemma t2Coeff_lt_odd {n k : ℕ} (hk0 : k ≠ 0) (hkn : k < n) (hodd : k % 2 = 1) :
    t2Coeff n k = -2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) - 4 := by
  rw [t2Coeff_def, ite_eq_right hk0, ite_eq_left hkn, ite_eq_left hodd]

private lemma t2Coeff_lt_even {n k : ℕ} (hk0 : k ≠ 0) (hkn : k < n) (heven : k % 2 = 0) :
    t2Coeff n k = 2 * (k : ℤ) + 2 * (n : ℤ) ^ 2 - 6 * (n : ℤ) - 2 := by
  rw [t2Coeff_def, ite_eq_right hk0, ite_eq_left hkn, ite_eq_right (by omega)]

private lemma t2Coeff_eq_odd {n : ℕ} (hn0 : n ≠ 0) (hodd : n % 2 = 1) :
    t2Coeff n n = -2 * (n : ℤ) ^ 2 + 8 * (n : ℤ) - 6 := by
  rw [t2Coeff_def, ite_eq_right hn0, ite_eq_right (lt_irrefl n), ite_eq_left rfl, ite_eq_left hodd]

private lemma t2Coeff_eq_even {n : ℕ} (hn0 : n ≠ 0) (heven : n % 2 = 0) :
    t2Coeff n n = 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) - 4 := by
  rw [t2Coeff_def, ite_eq_right hn0, ite_eq_right (lt_irrefl n), ite_eq_left rfl,
    ite_eq_right (by omega)]

private lemma t2Coeff_gt_odd {n k : ℕ} (hkn : n < k) (hk2n : k ≤ 2 * n) (hodd : k % 2 = 1) :
    t2Coeff n k = -2 * (k : ℤ) - 2 * (n : ℤ) ^ 2 + 6 * (n : ℤ) + 2 := by
  rw [t2Coeff_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hk2n, ite_eq_left hodd]

private lemma t2Coeff_gt_even {n k : ℕ} (hkn : n < k) (hk2n : k ≤ 2 * n) (heven : k % 2 = 0) :
    t2Coeff n k = 2 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 4 := by
  rw [t2Coeff_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hk2n, ite_eq_right (by omega)]

private lemma evalIntPoly_deg6 (c0 c1 c2 c3 c4 c5 c6 : ℤ) (x : ℝ) :
    evalIntPoly [c0, c1, c2, c3, c4, c5, c6] x =
      (c0 : ℝ) + x * ((c1 : ℝ) + x * ((c2 : ℝ) + x * ((c3 : ℝ) +
        x * ((c4 : ℝ) + x * ((c5 : ℝ) + x * ((c6 : ℝ) + x * 0)))))) := by
  simp only [evalIntPoly_cons, evalIntPoly_nil]

private lemma deg6_nonneg_of_bernstein {p r q : ℤ} (hq : 0 < q) (hpr : p < r)
    (c0 c1 c2 c3 c4 c5 c6 : ℤ)
    (hcert : (toHomBernstein p r q [c0, c1, c2, c3, c4, c5, c6]).all
      (fun b => decide (0 ≤ b)) = true)
    {x : ℝ} (hx : x ∈ Set.Icc ((p : ℝ) / q) ((r : ℝ) / q)) :
    0 ≤ (c0 : ℝ) + (c1 : ℝ) * x + (c2 : ℝ) * x ^ 2 + (c3 : ℝ) * x ^ 3 +
      (c4 : ℝ) * x ^ 4 + (c5 : ℝ) * x ^ 5 + (c6 : ℝ) * x ^ 6 := by
  have h := evalIntPoly_nonneg_of_bernstein hq hpr [c0, c1, c2, c3, c4, c5, c6] (by simp) hcert hx
  rw [evalIntPoly_deg6] at h; linarith

/-! ### Section 1: Alternating Truncation Upper Bounds for $T_1$ and $T_2$ -/

/-- Sign and consecutive-pair upper bound for $T_1$ coefficients (`secb.tex:673-720`):
for $2 \le n$ and $2 \le i \le n$, $t_{1, 2i} \ge 0$, $t_{1, 2i-1} \le 0$, and
$t_{1, 2i-1} + t_{1, 2i} \le 0$. -/
theorem t1Coeff_sign_and_pair {n i : ℕ} (hn : 2 ≤ n) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    0 ≤ t1Coeff n (2 * i) ∧ t1Coeff n (2 * i - 1) ≤ 0 ∧
      t1Coeff n (2 * i - 1) + t1Coeff n (2 * i) ≤ 0 := by
  have hcast : ((2 * i - 1 : ℕ) : ℤ) = 2 * (i : ℤ) - 1 := by omega
  have hiZ : (2 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi2
  have hinZ : (i : ℤ) ≤ (n : ℤ) := by exact_mod_cast hin
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  by_cases h1 : 2 * i ≤ n
  · have h1Z : 2 * (i : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
    rw [t1Coeff_le_even (by omega) h1 (by omega),
      t1Coeff_le_odd (by omega) (by omega) (by omega), hcast]
    push_cast; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · by_cases h2 : 2 * i = n + 1
    · have h2Z : 2 * (i : ℤ) = (n : ℤ) + 1 := by exact_mod_cast h2
      rw [t1Coeff_gt_even (by omega) (by omega) (by omega),
        t1Coeff_le_odd (by omega) (by omega) (by omega), hcast]
      push_cast; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [t1Coeff_gt_even (by omega) (by omega) (by omega),
        t1Coeff_gt_odd (by omega) (by omega) (by omega), hcast]
      push_cast; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma sum_range_odd_le_of_pairs {c : ℕ → ℤ} {a n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (han : a ≤ n)
    (hpair : ∀ j : ℕ, a < j → j ≤ n → (c (2 * j) : ℝ) * σ + (c (2 * j - 1) : ℝ) ≤ 0) :
    ∑ k ∈ Finset.range (2 * n + 1), (c k : ℝ) * σ ^ k ≤
      ∑ k ∈ Finset.range (2 * a + 1), (c k : ℝ) * σ ^ k := by
  have hstep : ∀ m : ℕ, a ≤ m → m ≤ n →
      ∑ k ∈ Finset.range (2 * m + 1), (c k : ℝ) * σ ^ k ≤
        ∑ k ∈ Finset.range (2 * a + 1), (c k : ℝ) * σ ^ k := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m ham ih =>
      intro hm1
      have hp := hpair (m + 1) (by omega) hm1
      have hcomb : (c (2 * m + 1) : ℝ) * σ ^ (2 * m + 1) +
          (c (2 * m + 2) : ℝ) * σ ^ (2 * m + 2) ≤ 0 := by
        rw [show 2 * m + 1 = 2 * (m + 1) - 1 by omega,
          show 2 * m + 2 = (2 * (m + 1) - 1) + 1 by omega, pow_succ]
        have heq : (c (2 * (m + 1) - 1) : ℝ) * σ ^ (2 * (m + 1) - 1) +
            (c (2 * (m + 1) - 1 + 1) : ℝ) * (σ ^ (2 * (m + 1) - 1) * σ) =
            σ ^ (2 * (m + 1) - 1) *
              ((c (2 * (m + 1)) : ℝ) * σ + (c (2 * (m + 1) - 1) : ℝ)) := by
          rw [show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]; ring
        rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hσ0 _) hp
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      exact (add_le_of_nonpos_right hcomb).trans (ih (by omega))
  exact hstep n han le_rfl

/-- Alternating truncation upper bound `eq:t1ub` (`secb.tex:721-732`): for $2 \le n$,
$1 \le i \le n$, and $\sigma \in (0, 1]$,
$T_1(n, \sigma) \le \sum_{k=0}^{2i} t_{1, k} \sigma^k$. -/
theorem T1Val_le_partial_sum {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    T1Val n σ ≤ ∑ k ∈ Finset.range (2 * i + 1), (t1Coeff n k : ℝ) * σ ^ k := by
  rw [T1Val_eq_sum hn]
  refine sum_range_odd_le_of_pairs hσ.1.le hin fun j hj1 hjn => ?_
  have hp := t1Coeff_sign_and_pair hn (by omega) hjn
  have h1 : (0 : ℝ) ≤ (t1Coeff n (2 * j) : ℝ) := by exact_mod_cast hp.1
  have h2 : (t1Coeff n (2 * j - 1) : ℝ) + (t1Coeff n (2 * j) : ℝ) ≤ 0 := by exact_mod_cast hp.2.2
  nlinarith [hσ.2]

/-- Sign alternation for $T_2$ coefficients (`secb.tex:735-750`): for $3 \le n$ and
$1 \le i \le n$, $t_{2, 2i-1} \le 0$ and $t_{2, 2i} \ge 0$. -/
theorem t2Coeff_sign {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    t2Coeff n (2 * i - 1) ≤ 0 ∧ 0 ≤ t2Coeff n (2 * i) := by
  have hiZ : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
  have hnZ : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  constructor
  · by_cases hlt : 2 * i - 1 < n
    · rw [t2Coeff_lt_odd (by omega) hlt (by omega)]; nlinarith
    · by_cases heq : 2 * i - 1 = n
      · rw [heq, t2Coeff_eq_odd (by omega) (by omega)]; nlinarith
      · have hgtZ : (n : ℤ) + 1 ≤ ((2 * i - 1 : ℕ) : ℤ) := by omega
        rw [t2Coeff_gt_odd (by omega) (by omega) (by omega)]; nlinarith
  · by_cases hlt : 2 * i < n
    · rw [t2Coeff_lt_even (by omega) hlt (by omega)]; push_cast; nlinarith
    · by_cases heq : 2 * i = n
      · rw [heq, t2Coeff_eq_even (by omega) (by omega)]; nlinarith
      · rw [t2Coeff_gt_even (by omega) (by omega) (by omega)]; nlinarith

/-- Consecutive-pair ratio bound `eq:t2intersection` (`secb.tex:766-814`): for $5 \le n$,
$1 \le i \le n$, and $0 \le \sigma \le \min\bigl(\frac{n-1}{n+1}, \frac{n-3}{n-2}\bigr)$,
$t_{2, 2i}\sigma + t_{2, 2i-1} \le 0$. -/
theorem t2Coeff_ratio_bound {n i : ℕ} (hn : 5 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ min (((n : ℝ) - 1) / ((n : ℝ) + 1)) (((n : ℝ) - 3) / ((n : ℝ) - 2))) :
    (t2Coeff n (2 * i) : ℝ) * σ + (t2Coeff n (2 * i - 1) : ℝ) ≤ 0 := by
  have hσ1 : σ ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := hσ.trans (min_le_left _ _)
  have hσ2 : σ ≤ ((n : ℝ) - 3) / ((n : ℝ) - 2) := hσ.trans (min_le_right _ _)
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hσ_le1 : σ ≤ 1 := hσ1.trans ((div_le_one hnp1).mpr (by linarith))
  have hte : (0 : ℝ) ≤ (t2Coeff n (2 * i) : ℝ) := by
    exact_mod_cast (t2Coeff_sign (by omega) hi1 hin).2
  by_cases h1 : 2 * i ≤ n
  · have hupper : (t2Coeff n (2 * i) : ℝ) ≤ 2 * ((n : ℝ) - 2) * ((n : ℝ) + 1) := by
      by_cases hlt : 2 * i < n
      · have hiR : 2 * (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show 2 * i + 1 ≤ n by omega)
        rw [t2Coeff_lt_even (by omega) hlt (by omega)]; push_cast; nlinarith
      · rw [show 2 * i = n by omega, t2Coeff_eq_even (by omega) (by omega)]; push_cast; linarith
    have ho : (t2Coeff n (2 * i - 1) : ℝ) = -2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
      rw [t2Coeff_lt_odd (by omega) (by omega) (by omega)]; push_cast; ring
    have hm1 := (mul_le_mul_of_nonneg_right hupper hσ0).trans
      (mul_le_mul_of_nonneg_left hσ1 (by nlinarith))
    have hsimp : (2 * ((n : ℝ) - 2) * ((n : ℝ) + 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) =
        2 * ((n : ℝ) - 2) * ((n : ℝ) - 1) := by field_simp [hnp1.ne']
    linarith
  · by_cases h2 : 2 * i - 1 = n
    · have he : (t2Coeff n (2 * i) : ℝ) = 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [t2Coeff_gt_even (by omega) (by omega) (by omega)]; push_cast; ring
      have ho : (t2Coeff n (2 * i - 1) : ℝ) = -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) := by
        rw [h2, t2Coeff_eq_odd (by omega) (by omega)]; push_cast; ring
      have hm2 : (t2Coeff n (2 * i) : ℝ) * σ ≤
          (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (((n : ℝ) - 3) / ((n : ℝ) - 2)) := by
        rw [he]; exact mul_le_mul_of_nonneg_left hσ2 (by nlinarith)
      have hsimp : (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (((n : ℝ) - 3) / ((n : ℝ) - 2)) =
          2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) := by field_simp [hnm2.ne']
      linarith
    · have hi3 : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 3 ≤ i by omega)
      have hcast : ((2 * i - 1 : ℕ) : ℤ) = 2 * (i : ℤ) - 1 := by omega
      have hsum : (t2Coeff n (2 * i) : ℝ) + (t2Coeff n (2 * i - 1) : ℝ) ≤ 0 := by
        rw [t2Coeff_gt_even (by omega) (by omega) (by omega),
          t2Coeff_gt_odd (by omega) (by omega) (by omega), hcast]
        push_cast; linarith
      nlinarith

/-- For $n \ge 5$, $\frac{3}{5} \le \min\bigl(\frac{n-1}{n+1}, \frac{n-3}{n-2}\bigr)$
(`secb.tex:815`). -/
theorem three_fifths_le_t2Ratio {n : ℕ} (hn : 5 ≤ n) :
    (3 / 5 : ℝ) ≤ min (((n : ℝ) - 1) / ((n : ℝ) + 1)) (((n : ℝ) - 3) / ((n : ℝ) - 2)) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_min ((le_div_iff₀ (by linarith)).mpr (by linarith))
    ((le_div_iff₀ (by linarith)).mpr (by linarith))

/-- For $n \ge 11$, $\frac{4}{5} \le \min\bigl(\frac{n-1}{n+1}, \frac{n-3}{n-2}\bigr)$
(`secb.tex:1018`). -/
theorem four_fifths_le_t2Ratio {n : ℕ} (hn : 11 ≤ n) :
    (4 / 5 : ℝ) ≤ min (((n : ℝ) - 1) / ((n : ℝ) + 1)) (((n : ℝ) - 3) / ((n : ℝ) - 2)) := by
  have hnR : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_min ((le_div_iff₀ (by linarith)).mpr (by linarith))
    ((le_div_iff₀ (by linarith)).mpr (by linarith))

/-- Alternating truncation upper bound `eq:t2ub` (`secb.tex:766-818`): for $5 \le n$,
$1 \le i \le n$, and $0 \le \sigma \le \min\bigl(\frac{n-1}{n+1}, \frac{n-3}{n-2}\bigr)$,
$T_2(n, \sigma) \le \sum_{k=0}^{2i-2} t_{2, k} \sigma^k$. -/
theorem T2Val_le_partial_sum {n i : ℕ} (hn : 5 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ min (((n : ℝ) - 1) / ((n : ℝ) + 1)) (((n : ℝ) - 3) / ((n : ℝ) - 2))) :
    T2Val n σ ≤ ∑ k ∈ Finset.range (2 * i - 1), (t2Coeff n k : ℝ) * σ ^ k := by
  rw [T2Val_eq_sum (by omega), show 2 * i - 1 = 2 * (i - 1) + 1 by omega]
  exact sum_range_odd_le_of_pairs hσ0 (by omega) fun j hj1 hjn =>
    t2Coeff_ratio_bound hn (by omega) hjn hσ0 hσ

/-! ### Section 2: `lem:binom` and Binomial Lower Bound (`eq:binomlb`) -/

/-- `lem:binom` (`secb.tex:821-840`): for $1 \le r < 2n$,
$\binom{2n}{r+1}/n^{r+1} \le \binom{2n}{r}/n^r$. -/
theorem choose_two_mul_div_pow_antitone {n r : ℕ} (hr1 : 1 ≤ r) (hr : r < 2 * n) :
    (Nat.choose (2 * n) (r + 1) : ℝ) / (n : ℝ) ^ (r + 1) ≤
      (Nat.choose (2 * n) r : ℝ) / (n : ℝ) ^ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hrec : (Nat.choose (2 * n) (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (Nat.choose (2 * n) r : ℝ) * (2 * (n : ℝ) - (r : ℝ)) := by
    have hR : ((Nat.choose (2 * n) (r + 1) * (r + 1) : ℕ) : ℝ) =
        ((Nat.choose (2 * n) r * (2 * n - r) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2 * n) r
    push_cast [Nat.cast_sub hr.le] at hR; linarith
  have hch : (0 : ℝ) ≤ (Nat.choose (2 * n) r : ℝ) := Nat.cast_nonneg _
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hcmp : (Nat.choose (2 * n) (r + 1) : ℝ) * ((r : ℝ) + 1) ≤
      (Nat.choose (2 * n) r : ℝ) * (n : ℝ) * ((r : ℝ) + 1) := by
    have hcoef : 2 * (n : ℝ) - (r : ℝ) ≤ (n : ℝ) * ((r : ℝ) + 1) := by nlinarith
    rw [hrec]; nlinarith
  have hstep := le_of_mul_le_mul_right hcmp hr1_pos
  rw [pow_succ, ← div_div, div_le_iff₀ hn_pos]
  calc (Nat.choose (2 * n) (r + 1) : ℝ) / (n : ℝ) ^ r
      ≤ ((Nat.choose (2 * n) r : ℝ) * (n : ℝ)) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right hstep (pow_nonneg hn_pos.le _)
    _ = (Nat.choose (2 * n) r : ℝ) / (n : ℝ) ^ r * (n : ℝ) := by ring

/-- Binomial truncation lower bound `eq:binomlb` (`secb.tex:842-860`): for $1 \le i \le n$ and
$\sigma \in [0, 1]$,
$\sum_{r=0}^{2i-1} \binom{2n}{r} (-\sigma / n)^r \le (1 - \sigma / n)^{2n}$. -/
theorem binom_partial_sum_le_pow {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ Finset.range (2 * i), (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r ≤
      (1 - σ / (n : ℝ)) ^ (2 * n) := by
  have hbinom : (1 - σ / (n : ℝ)) ^ (2 * n) =
      ∑ r ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r := by
    rw [show 1 - σ / (n : ℝ) = (-(σ / (n : ℝ))) + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  rw [hbinom, Finset.sum_range_succ]
  have hlast : 0 ≤ (Nat.choose (2 * n) (2 * n) : ℝ) * (-(σ / (n : ℝ))) ^ (2 * n) := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) n
  have hstep : ∀ m : ℕ, i ≤ m → m ≤ n →
      ∑ r ∈ Finset.range (2 * i), (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r ≤
        ∑ r ∈ Finset.range (2 * m), (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r := by
    intro m him
    induction m, him using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m him ih =>
      intro hm1
      have hant := choose_two_mul_div_pow_antitone (show 1 ≤ 2 * m by omega)
        (show 2 * m < 2 * n by omega)
      have hpair : 0 ≤ (Nat.choose (2 * n) (2 * m) : ℝ) * (-(σ / (n : ℝ))) ^ (2 * m) +
          (Nat.choose (2 * n) (2 * m + 1) : ℝ) * (-(σ / (n : ℝ))) ^ (2 * m + 1) := by
        have heven : (-(σ / (n : ℝ))) ^ (2 * m) = σ ^ (2 * m) / (n : ℝ) ^ (2 * m) := by
          rw [neg_pow, Even.neg_one_pow (even_two_mul m), one_mul, div_pow]
        have hodd : (-(σ / (n : ℝ))) ^ (2 * m + 1) =
            -(σ ^ (2 * m) * (σ / (n : ℝ) ^ (2 * m + 1))) := by rw [pow_succ, heven]; ring
        rw [heven, hodd,
          show (Nat.choose (2 * n) (2 * m) : ℝ) * (σ ^ (2 * m) / (n : ℝ) ^ (2 * m)) +
            (Nat.choose (2 * n) (2 * m + 1) : ℝ) * -(σ ^ (2 * m) * (σ / (n : ℝ) ^ (2 * m + 1))) =
            σ ^ (2 * m) * ((Nat.choose (2 * n) (2 * m) : ℝ) / (n : ℝ) ^ (2 * m) -
              (Nat.choose (2 * n) (2 * m + 1) : ℝ) / (n : ℝ) ^ (2 * m + 1) * σ) by ring]
        have hnn : 0 ≤ (Nat.choose (2 * n) (2 * m + 1) : ℝ) / (n : ℝ) ^ (2 * m + 1) := by
          positivity
        exact mul_nonneg (pow_nonneg hσ.1 _) (by nlinarith [hσ.2])
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        add_assoc]
      exact (ih (by omega)).trans (le_add_of_nonneg_right hpair)
  exact (hstep n hin le_rfl).trans (le_add_of_nonneg_right hlast)

/-! ### Section 3: Degree-6 Truncations $P_1, P_2$ and Case I ($\sigma \in (0, 3/5]$) -/

/-- Degree-6 truncation $P_1(n, \sigma) = \sum_{k=0}^6 t_{1, k}\sigma^k$ (`secb.tex:862`). -/
def P1Poly (n : ℕ) (σ : ℝ) : ℝ := ∑ k ∈ Finset.range 7, (t1Coeff n k : ℝ) * σ ^ k

/-- Degree-6 truncation $P_2(n, \sigma) = \sum_{k=0}^6 t_{2, k}\sigma^k$ (`secb.tex:908`). -/
def P2Poly (n : ℕ) (σ : ℝ) : ℝ := ∑ k ∈ Finset.range 7, (t2Coeff n k : ℝ) * σ ^ k

private lemma P1Poly_eq_closed {n : ℕ} (hn : 6 ≤ n) (σ : ℝ) :
    P1Poly n σ =
      ((n : ℝ) ^ 2 - (n : ℝ)) + (-2 * (n : ℝ) ^ 2 + 2) * σ + (2 * (n : ℝ) ^ 2) * σ ^ 2 +
      (-2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) * σ ^ 3 +
      (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 2) * σ ^ 4 +
      (-2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) - 2) * σ ^ 5 +
      (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 4) * σ ^ 6 := by
  simp only [P1Poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [t1Coeff_zero, t1Coeff_le_odd (by decide) (by omega) rfl,
    t1Coeff_le_even (by decide) (by omega) rfl, t1Coeff_le_odd (by decide) (by omega) rfl,
    t1Coeff_le_even (by decide) (by omega) rfl, t1Coeff_le_odd (by decide) (by omega) rfl,
    t1Coeff_le_even (by decide) (by omega) rfl]
  push_cast; ring

private lemma P2Poly_eq_closed {n : ℕ} (hn : 7 ≤ n) (σ : ℝ) :
    P2Poly n σ =
      ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) + (-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) * σ +
      (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 2) * σ ^ 2 +
      (-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) * σ ^ 3 +
      (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 6) * σ ^ 4 +
      (-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 4) * σ ^ 5 +
      (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 10) * σ ^ 6 := by
  simp only [P2Poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [t2Coeff_zero, t2Coeff_lt_odd (by decide) (by omega) rfl,
    t2Coeff_lt_even (by decide) (by omega) rfl, t2Coeff_lt_odd (by decide) (by omega) rfl,
    t2Coeff_lt_even (by decide) (by omega) rfl, t2Coeff_lt_odd (by decide) (by omega) rfl,
    t2Coeff_lt_even (by decide) (by omega) rfl]
  push_cast; ring

private lemma p1_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ σ ^ 6 - σ ^ 5 - σ ^ 2 + σ := by
  rw [show σ ^ 6 - σ ^ 5 - σ ^ 2 + σ = σ * (σ - 1) ^ 2 * (σ + 1) * (σ ^ 2 + 1) by ring]
  positivity

private lemma p2_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    0 ≤ 2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1 := by
  have hmul : (1 + σ) * (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 +
      2 * σ ^ 2 - 2 * σ + 1) = 1 - σ + 2 * σ ^ 7 := by ring
  nlinarith [pow_nonneg hσ 7]

/-- Exact difference identity `eq:p1diff` (`secb.tex:865`) for $m \ge 6$. -/
theorem P1Poly_div_diff {m : ℕ} (hm : 6 ≤ m) (σ : ℝ) :
    P1Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) -
      P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) =
    2 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) *
      ((m : ℝ) * (σ ^ 6 - σ ^ 5 - σ ^ 2 + σ) +
        (5 * σ ^ 6 + σ ^ 5 + 2 * σ ^ 4 - σ ^ 2 - σ)) := by
  rw [P1Poly_eq_closed (show 6 ≤ m + 1 by omega), P1Poly_eq_closed hm]
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (m : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h4 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  push_cast; field_simp [h1, h2, h3, h4]; ring

/-- Exact difference identity `eq:p2diff` (`secb.tex:911`) for $m \ge 7$. -/
theorem P2Poly_div_diff {m : ℕ} (hm : 7 ≤ m) (σ : ℝ) :
    P2Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) -
      P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) =
    2 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) *
      ((m : ℝ) * (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1) +
        (-8 * σ ^ 6 + 2 * σ ^ 5 - 4 * σ ^ 4 + 2 * σ ^ 3 + 2 * σ - 1)) := by
  rw [P2Poly_eq_closed (show 7 ≤ m + 1 by omega), P2Poly_eq_closed hm]
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (m : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) + 1 ≠ 0 := by linarith
  have h4 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  push_cast; field_simp [h1, h2, h3, h4]; ring

private lemma P1Poly_div_mono_of_num {m : ℕ} (hm : 6 ≤ m) {σ : ℝ}
    (hnum : 0 ≤ (m : ℝ) * (σ ^ 6 - σ ^ 5 - σ ^ 2 + σ) +
      (5 * σ ^ 6 + σ ^ 5 + 2 * σ ^ 4 - σ ^ 2 - σ)) :
    P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P1Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnn : 0 ≤ P1Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) -
      P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [P1Poly_div_diff hm]; exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith)) hnum
  linarith

private lemma P2Poly_div_mono_of_num {m : ℕ} (hm : 7 ≤ m) {σ : ℝ}
    (hnum : 0 ≤ (m : ℝ) * (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 +
        2 * σ ^ 2 - 2 * σ + 1) +
      (-8 * σ ^ 6 + 2 * σ ^ 5 - 4 * σ ^ 4 + 2 * σ ^ 3 + 2 * σ - 1)) :
    P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P2Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnn : 0 ≤ P2Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) -
      P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [P2Poly_div_diff hm]; exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith)) hnum
  linarith

/-- Monotonicity of $P_1(m, \sigma)/(m(m-1))$ for $m \ge 6$ and $\sigma \in [0, 3/5]$
(`secb.tex:869-874`). -/
theorem P1Poly_div_mono {m : ℕ} (hm : 6 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P1Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hcert := deg6_nonneg_of_bernstein (p := 0) (r := 3) (q := 5) (by omega) (by omega)
    0 5 (-7) 0 2 (-5) 11 (by decide) (by simpa using hσ)
  norm_num at hcert
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact P1Poly_div_mono_of_num hm (by nlinarith [p1_nonneg hσ.1])

/-- Monotonicity of $P_2(m, \sigma)/(m(m-1))$ for $m \ge 7$ and $\sigma \in [0, 3/5]$
(`secb.tex:915-923`). -/
theorem P2Poly_div_mono {m : ℕ} (hm : 7 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P2Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hcert := deg6_nonneg_of_bernstein (p := 0) (r := 3) (q := 5) (by omega) (by omega)
    1 (-2) 4 (-2) 0 (-2) (-4) (by decide) (by simpa using hσ)
  norm_num at hcert
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact P2Poly_div_mono_of_num hm (by nlinarith [p2_nonneg hσ.1 (by linarith [hσ.2])])

private lemma choose_two_mul_cast_step {n r : ℕ} (hr : r < 2 * n) :
    (Nat.choose (2 * n) (r + 1) : ℝ) =
      (Nat.choose (2 * n) r : ℝ) * (2 * (n : ℝ) - (r : ℝ)) / ((r : ℝ) + 1) := by
  have hR : ((Nat.choose (2 * n) (r + 1) * (r + 1) : ℕ) : ℝ) =
      ((Nat.choose (2 * n) r * (2 * n - r) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (2 * n) r
  push_cast [Nat.cast_sub hr.le] at hR
  exact (eq_div_iff (by positivity)).mpr hR

private lemma binom_sum6_eq {n : ℕ} (hn : 3 ≤ n) (σ : ℝ) :
    ∑ r ∈ Finset.range 6, (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r =
      1 - 2 * σ + (2 * (n : ℝ) - 1) / (n : ℝ) * σ ^ 2 -
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) / (3 * (n : ℝ) ^ 2) * σ ^ 3 +
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) / (12 * (n : ℝ) ^ 3) * σ ^ 4 -
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) * (2 * (n : ℝ) - 4) /
        (60 * (n : ℝ) ^ 4) * σ ^ 5 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (Nat.choose (2 * n) 0 : ℝ) = 1 := by simp
  have hc1 : (Nat.choose (2 * n) 1 : ℝ) = 2 * (n : ℝ) := by
    rw [choose_two_mul_cast_step (show 0 < 2 * n by omega), hc0]; norm_num
  have hc2 : (Nat.choose (2 * n) 2 : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    rw [choose_two_mul_cast_step (show 1 < 2 * n by omega), hc1]; push_cast; ring
  have hc3 : (Nat.choose (2 * n) 3 : ℝ) =
      (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) / 3 := by
    rw [choose_two_mul_cast_step (show 2 < 2 * n by omega), hc2]; push_cast; ring
  have hc4 : (Nat.choose (2 * n) 4 : ℝ) =
      (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) / 12 := by
    rw [choose_two_mul_cast_step (show 3 < 2 * n by omega), hc3]; push_cast; ring
  have hc5 : (Nat.choose (2 * n) 5 : ℝ) =
      (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) * (2 * (n : ℝ) - 3) *
        (2 * (n : ℝ) - 4) / 60 := by
    rw [choose_two_mul_cast_step (show 4 < 2 * n by omega), hc4]; push_cast; ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5]; field_simp [hn0]; ring

private lemma cubic_antitone_of_deriv_nonpos {a b c d x y : ℝ}
    (ha : a ≤ 0) (hxy : x ≤ y)
    (hderiv : 3 * a * ((x + y) / 2) ^ 2 + 2 * b * ((x + y) / 2) + c ≤ 0) :
    a * y ^ 3 + b * y ^ 2 + c * y + d ≤ a * x ^ 3 + b * x ^ 2 + c * x + d := by
  have hdiff :
      (a * x ^ 3 + b * x ^ 2 + c * x + d) - (a * y ^ 3 + b * y ^ 2 + c * y + d) =
      -(y - x) * (3 * a * ((x + y) / 2) ^ 2 + 2 * b * ((x + y) / 2) + c +
        a * ((y - x) / 2) ^ 2) := by ring
  have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h2 : a * ((y - x) / 2) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _)
  nlinarith

/-- Nonnegativity of $D_1(n, \sigma)$ for $n \ge 7$ and $\sigma \in (0, 3/5]$ (`secb.tex:876-906`),
following the paper's $d_{1, k}$ decomposition and $r_1(n, \sigma)$ monotonicity proof. -/
theorem D1_nonneg {n : ℕ} (hn : 7 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    P1Poly n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      ∑ r ∈ Finset.range 6, (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r := by
  have hx7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) with hx_def
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  let u : ℝ := x - 7
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let d11 : ℝ := 2 / x
  let d12 : ℝ := (-3 * x + 1) / (x * (x - 1))
  let d13 : ℝ := (2 * x ^ 2 + 6 * x - 2) / (3 * x ^ 2)
  let d14 : ℝ := (-8 * x ^ 4 - 4 * x ^ 3 + 35 * x ^ 2 - 14 * x + 3) / (6 * x ^ 3 * (x - 1))
  let d15 : ℝ := (26 * x ^ 4 - 10 * x ^ 3 - 35 * x ^ 2 + 25 * x - 6) / (15 * x ^ 4)
  let d16 : ℝ := 2 * (-x ^ 2 + 2 * x + 2) / (x * (x - 1))
  have hD1 :
      (∑ r ∈ Finset.range 6, (Nat.choose (2 * n) r : ℝ) * (-(σ / x)) ^ r) -
        P1Poly n σ / (x * (x - 1)) =
      σ ^ 3 * (d16 * σ ^ 3 + d15 * σ ^ 2 + d14 * σ + d13) + σ * (d12 * σ + d11) := by
    rw [hx_def, binom_sum6_eq (by omega), P1Poly_eq_closed (by omega), ← hx_def]
    dsimp only [d11, d12, d13, d14, d15, d16]; field_simp [hx0, hx1]; ring
  have hlow : 0 ≤ d12 * σ + d11 := by
    have heq : d12 * σ + d11 = ((-3 * x + 1) * σ + 2 * (x - 1)) / (x * (x - 1)) := by
      dsimp only [d11, d12]; field_simp [hx0, hx1]
    rw [heq]; exact div_nonneg (by nlinarith [hσ.1, hσ.2]) (by nlinarith)
  have h3d16 : 3 * d16 ≤ -4 := by
    dsimp only [d16]; rw [mul_div_assoc', div_le_iff₀ (by nlinarith)]; nlinarith
  have h2d15 : 2 * d15 ≤ 4 := by
    dsimp only [d15]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hd14 : d14 ≤ -1 := by
    dsimp only [d14]; rw [div_le_iff₀ (by nlinarith [pow_pos (by linarith : 0 < x) 3])]
    have hpos : 0 ≤ -(6 * x ^ 3 * (x - 1)) -
        (-8 * x ^ 4 - 4 * x ^ 3 + 35 * x ^ 2 - 14 * x + 3) := by
      rw [show -(6 * x ^ 3 * (x - 1)) - (-8 * x ^ 4 - 4 * x ^ 3 + 35 * x ^ 2 - 14 * x + 3) =
          6612 + 3738 * u + 763 * u ^ 2 + 66 * u ^ 3 + 2 * u ^ 4 by dsimp [u]; ring]
      positivity
    linarith
  let s : ℝ := (σ + 3 / 5) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [hσ.1]
  have hderiv : 3 * d16 * s ^ 2 + 2 * d15 * s + d14 ≤ 0 := by
    nlinarith [sq_nonneg (2 * s - 1), sq_nonneg s]
  have hr1_anti := cubic_antitone_of_deriv_nonpos (d := d13) (by linarith) hσ.2 hderiv
  have hr1_end : 0 ≤ d16 * (3 / 5) ^ 3 + d15 * (3 / 5) ^ 2 + d14 * (3 / 5) + d13 := by
    have heq : d16 * (3 / 5) ^ 3 + d15 * (3 / 5) ^ 2 + d14 * (3 / 5) + d13 =
        (2726244 + 1616688 * u + 374533 * u ^ 2 + 41983 * u ^ 3 + 2240 * u ^ 4 + 44 * u ^ 5) /
          (750 * x ^ 4 * (x - 1)) := by
      dsimp only [d13, d14, d15, d16, u]; field_simp [hx0, hx1]; ring
    rw [heq]; exact div_nonneg (by positivity) (by nlinarith [pow_pos (by linarith : 0 < x) 4])
  have hnn := add_nonneg (mul_nonneg (pow_nonneg hσ.1.le 3) (hr1_end.trans hr1_anti))
    (mul_nonneg hσ.1.le hlow)
  linarith

/-- Nonnegativity of $D_2(n, \sigma)$ for $n \ge 7$ and $\sigma \in (0, 3/5]$ (`secb.tex:925-972`),
following the paper's quadratic-minimum and $r_2(n, \sigma)$ monotonicity argument. -/
theorem D2_nonneg {n : ℕ} (hn : 7 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    P2Poly n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      ∑ r ∈ Finset.range 6, (Nat.choose (2 * n) r : ℝ) * (-(σ / (n : ℝ))) ^ r := by
  have hx7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) with hx_def
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have h3x1 : 3 * x - 1 ≠ 0 := by linarith
  let u : ℝ := x - 7
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let d20 : ℝ := 2 / x
  let d21 : ℝ := -4 / x
  let d22 : ℝ := (3 * x - 1) / (x * (x - 1))
  let d23 : ℝ := (2 * x ^ 2 - 6 * x - 2) / (3 * x ^ 2)
  let d24 : ℝ := (-8 * x ^ 4 + 20 * x ^ 3 - 13 * x ^ 2 - 14 * x + 3) / (6 * x ^ 3 * (x - 1))
  let d25 : ℝ := (26 * x ^ 4 - 40 * x ^ 3 - 35 * x ^ 2 + 25 * x - 6) / (15 * x ^ 4)
  let d26 : ℝ := 2 * (-x ^ 2 + 3 * x - 5) / (x * (x - 1))
  have hD2 :
      (∑ r ∈ Finset.range 6, (Nat.choose (2 * n) r : ℝ) * (-(σ / x)) ^ r) -
        P2Poly n σ / (x * (x - 1)) =
      σ ^ 3 * (d26 * σ ^ 3 + d25 * σ ^ 2 + d24 * σ + d23) + (d22 * σ ^ 2 + d21 * σ + d20) := by
    rw [hx_def, binom_sum6_eq (by omega), P2Poly_eq_closed hn, ← hx_def]
    dsimp only [d20, d21, d22, d23, d24, d25, d26]; field_simp [hx0, hx1]; ring
  have hquad : 2 * (x + 1) / (x * (3 * x - 1)) ≤ d22 * σ ^ 2 + d21 * σ + d20 := by
    have hsq : d22 * σ ^ 2 + d21 * σ + d20 - 2 * (x + 1) / (x * (3 * x - 1)) =
        (3 * x - 1) / (x * (x - 1)) * (σ - 2 * (x - 1) / (3 * x - 1)) ^ 2 := by
      dsimp only [d20, d21, d22]; field_simp [hx0, hx1, h3x1]; ring
    have hpos : 0 ≤ (3 * x - 1) / (x * (x - 1)) := div_nonneg (by linarith) (by nlinarith)
    linarith [mul_nonneg hpos (sq_nonneg (σ - 2 * (x - 1) / (3 * x - 1)))]
  have h3d26 : 3 * d26 ≤ -13 / 3 := by
    dsimp only [d26]; rw [mul_div_assoc', div_le_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg (10 * x - 41)]
  have h2d25 : 2 * d25 ≤ 52 / 15 := by
    dsimp only [d25]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg (by linarith : 0 ≤ x) 3, sq_nonneg x]
  have hd24 : d24 ≤ -3 / 4 := by
    dsimp only [d24]; rw [div_le_iff₀ (by nlinarith [pow_pos (by linarith : 0 < x) 3])]
    have hpos : 0 ≤ -(3 / 4 : ℝ) * (6 * x ^ 3 * (x - 1)) -
        (-8 * x ^ 4 + 20 * x ^ 3 - 13 * x ^ 2 - 14 * x + 3) := by
      rw [show -(3 / 4 : ℝ) * (6 * x ^ 3 * (x - 1)) -
            (-8 * x ^ 4 + 20 * x ^ 3 - 13 * x ^ 2 - 14 * x + 3) =
          (7638 + 5439 * u + 1433 * u ^ 2 + 165 * u ^ 3 + 7 * u ^ 4) / 2 by dsimp [u]; ring]
      positivity
    linarith
  let s : ℝ := (σ + 3 / 5) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [hσ.1]
  have hderiv : 3 * d26 * s ^ 2 + 2 * d25 * s + d24 ≤ 0 := by
    nlinarith [sq_nonneg (5 * s - 2), sq_nonneg s]
  let r2end : ℝ := d26 * (3 / 5) ^ 3 + d25 * (3 / 5) ^ 2 + d24 * (3 / 5) + d23
  have hr2_anti : r2end ≤ d26 * σ ^ 3 + d25 * σ ^ 2 + d24 * σ + d23 :=
    cubic_antitone_of_deriv_nonpos (d := d23) (by linarith) hσ.2 hderiv
  have hr2_eq : r2end =
      (44 * x ^ 5 - 716 * x ^ 4 - 1505 * x ^ 3 + 530 * x ^ 2 - 333 * x + 108) /
        (750 * x ^ 4 * (x - 1)) := by
    dsimp only [r2end, d23, d24, d25, d26]; field_simp [hx0, hx1]; ring
  have hcomb : 0 ≤ 2 * (x + 1) / (x * (3 * x - 1)) + (3 / 5) ^ 3 * r2end := by
    have hden : 0 < 31250 * x ^ 4 * (3 * x - 1) * (x - 1) := by
      have : 0 < x ^ 4 := by positivity
      have : 0 < (3 * x - 1) * (x - 1) := by nlinarith
      nlinarith
    have ht1 : 2 * (x + 1) / (x * (3 * x - 1)) * (31250 * x ^ 4 * (3 * x - 1) * (x - 1)) =
        62500 * x ^ 3 * (x + 1) * (x - 1) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hx0 h3x1)]; ring
    have ht2 : (3 / 5 : ℝ) ^ 3 * r2end * (31250 * x ^ 4 * (3 * x - 1) * (x - 1)) =
        9 * (44 * x ^ 5 - 716 * x ^ 4 - 1505 * x ^ 3 + 530 * x ^ 2 - 333 * x + 108) *
          (3 * x - 1) := by
      rw [hr2_eq]
      have : 750 * x ^ 4 * (x - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0)) hx1
      field_simp [this]; ring
    have heq : (2 * (x + 1) / (x * (3 * x - 1)) + (3 / 5) ^ 3 * r2end) *
        (31250 * x ^ 4 * (3 * x - 1) * (x - 1)) =
        764026320 + 581088548 * u + 178700320 * u ^ 2 + 28115967 * u ^ 3 + 2336009 * u ^ 4 +
          92668 * u ^ 5 + 1188 * u ^ 6 := by
      rw [add_mul, ht1, ht2]; dsimp only [u]; ring
    exact nonneg_of_mul_nonneg_left (heq ▸ by positivity) hden
  have hσ3_nn : 0 ≤ σ ^ 3 := pow_nonneg hσ.1.le 3
  have hσ3_le : σ ^ 3 ≤ (3 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hσ.1.le hσ.2 3
  have hterm : 0 ≤ σ ^ 3 * (d26 * σ ^ 3 + d25 * σ ^ 2 + d24 * σ + d23) +
      (d22 * σ ^ 2 + d21 * σ + d20) := by
    by_cases hr : 0 ≤ r2end
    · have h1 := mul_nonneg hσ3_nn (hr.trans hr2_anti)
      have h2 : 0 ≤ 2 * (x + 1) / (x * (3 * x - 1)) := div_nonneg (by linarith) (by nlinarith)
      linarith
    · push Not at hr
      have h1 := mul_le_mul_of_nonpos_right hσ3_le hr.le
      have h2 := mul_le_mul_of_nonneg_left hr2_anti hσ3_nn
      linarith
  linarith

private lemma P1Poly_div_le_of_le {k n : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    P1Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P1Poly n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    rw [show (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) - 1)) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) by
      push_cast; ring]
    exact ih.trans (P1Poly_div_mono (hk.trans hkm) hσ)

private lemma P2Poly_div_le_of_le {k n : ℕ} (hk : 7 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) (3 / 5)) :
    P2Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P2Poly n σ / ((n : ℝ) * ((n : ℝ) - 1)) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    rw [show (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) - 1)) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) by
      push_cast; ring]
    exact ih.trans (P2Poly_div_mono (hk.trans hkm) hσ)

/-- Case I bound for $T_1$ (`secb.tex:987-996`): for all $2 \le k \le n$ and
$\sigma \in (0, 3/5]$, $T_1(k, \sigma)/(k(k-1)) \le (1 - \sigma/n)^{2n}$. -/
theorem caseI_T1_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - σ / (n : ℝ)) ^ (2 * n) := by
  by_cases hk6 : k ≤ 6
  · have hσk : σ ≤ (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hσ.2]
    exact (T1_small_le_rcd hk le_rfl hk6 hσ).trans
      (one_sub_div_pow_two_mul_le_of_le (by omega) hkn hσk)
  · have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 7 ≤ k by omega)
    have h1 : T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P1Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_right
        (T1Val_le_partial_sum hk (i := 3) (by omega) (by omega) ⟨hσ.1, by linarith [hσ.2]⟩)
        (by nlinarith)
    exact h1.trans ((P1Poly_div_le_of_le (by omega) hkn ⟨hσ.1.le, hσ.2⟩).trans
      ((D1_nonneg (by omega) hσ).trans
        (binom_partial_sum_le_pow (n := n) (i := 3) (by omega) (by omega)
          ⟨hσ.1.le, by linarith [hσ.2]⟩)))

/-- Case I bound for $T_2$ (`secb.tex:987-996`): for all $2 \le k \le n$ and
$\sigma \in (0, 3/5]$, $T_2(k, \sigma)/(k(k-1)) \le (1 - \sigma/n)^{2n}$. -/
theorem caseI_T2_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - σ / (n : ℝ)) ^ (2 * n) := by
  by_cases hk6 : k ≤ 6
  · have hσk : σ ≤ (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hσ.2]
    exact (T2_small_le_rcd hk le_rfl hk6 hσ).trans
      (one_sub_div_pow_two_mul_le_of_le (by omega) hkn hσk)
  · have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 7 ≤ k by omega)
    have h1 : T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P2Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_right
        (T2Val_le_partial_sum (by omega) (i := 4) (by omega) (by omega) hσ.1.le
          (hσ.2.trans (three_fifths_le_t2Ratio (by omega))))
        (by nlinarith)
    exact h1.trans ((P2Poly_div_le_of_le (by omega) hkn ⟨hσ.1.le, hσ.2⟩).trans
      ((D2_nonneg (by omega) hσ).trans
        (binom_partial_sum_le_pow (n := n) (i := 3) (by omega) (by omega)
          ⟨hσ.1.le, by linarith [hσ.2]⟩)))

/-! ### Section 4: Case II ($\sigma \in [3/5, 4/5]$, `secb.tex:998-1038`) -/

/-- Limit polynomial $\lim_{m \to \infty} P_i(m, \sigma)/(m(m-1)) =
2\sigma^6 - 2\sigma^5 + 2\sigma^4 - 2\sigma^3 + 2\sigma^2 - 2\sigma + 1$ (`secb.tex:1014`). -/
def limPoly (σ : ℝ) : ℝ :=
  2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1

/-- Monotonicity of $P_1(m, \sigma)/(m(m-1))$ for $m \ge 6$ on $[3/5, 4/5]$ (`secb.tex:1010`). -/
theorem P1Poly_div_mono_mid {m : ℕ} (hm : 6 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P1Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hcert := deg6_nonneg_of_bernstein (p := 3) (r := 4) (q := 5) (by omega) (by omega)
    0 1 (-3) 0 2 (-1) 7 (by decide) (by simpa using hσ)
  norm_num at hcert
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact P1Poly_div_mono_of_num hm (by nlinarith [p1_nonneg (by linarith [hσ.1])])

/-- Upper bound $P_1(m, \sigma)/(m(m-1)) \le \mathrm{limPoly}(\sigma)$ for $m \ge 6$ and
$\sigma \in [3/5, 4/5]$ (`secb.tex:1012-1015`). -/
theorem P1Poly_div_le_lim {m : ℕ} (hm : 6 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    P1Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ limPoly σ := by
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [div_le_iff₀ (by nlinarith), P1Poly_eq_closed hm, limPoly]
  have hcert := deg6_nonneg_of_bernstein (p := 3) (r := 4) (q := 5) (by omega) (by omega)
    0 5 (-6) 0 1 (-5) 8 (by decide) (by simpa using hσ)
  norm_num at hcert
  have hdiff : (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1) *
        ((m : ℝ) * ((m : ℝ) - 1)) -
      (((m : ℝ) ^ 2 - (m : ℝ)) + (-2 * (m : ℝ) ^ 2 + 2) * σ + (2 * (m : ℝ) ^ 2) * σ ^ 2 +
        (-2 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) * σ ^ 3 +
        (2 * (m : ℝ) ^ 2 - 2 * (m : ℝ) - 2) * σ ^ 4 +
        (-2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) - 2) * σ ^ 5 +
        (2 * (m : ℝ) ^ 2 - 4 * (m : ℝ) - 4) * σ ^ 6) =
      2 * ((m : ℝ) * (σ ^ 6 - σ ^ 5 - σ ^ 2 + σ) + (2 * σ ^ 6 + σ ^ 5 + σ ^ 4 - σ)) := by ring
  nlinarith [p1_nonneg (by linarith [hσ.1])]

/-- Monotonicity of $P_2(m, \sigma)/(m(m-1))$ for $m \ge 11$ on $[3/5, 4/5]$ (`secb.tex:1020`). -/
theorem P2Poly_div_mono_mid {m : ℕ} (hm : 11 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      P2Poly (m + 1) σ / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
  have hcert := deg6_nonneg_of_bernstein (p := 3) (r := 4) (q := 5) (by omega) (by omega)
    10 (-20) 22 (-20) 18 (-20) 14 (by decide) (by simpa using hσ)
  norm_num at hcert
  have hmR : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact P2Poly_div_mono_of_num (m := m) (by omega)
    (by nlinarith [p2_nonneg (by linarith [hσ.1]) (by linarith [hσ.2])])

/-- Upper bound $P_2(m, \sigma)/(m(m-1)) \le \mathrm{limPoly}(\sigma)$ for $m \ge 7$ and
$\sigma \in [3/5, 4/5]$ (`secb.tex:1022-1025`). -/
theorem P2Poly_div_le_lim {m : ℕ} (hm : 7 ≤ m) {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    P2Poly m σ / ((m : ℝ) * ((m : ℝ) - 1)) ≤ limPoly σ := by
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [div_le_iff₀ (by nlinarith), P2Poly_eq_closed hm, limPoly]
  have hcert := deg6_nonneg_of_bernstein (p := 3) (r := 4) (q := 5) (by omega) (by omega)
    6 (-12) 13 (-12) 11 (-12) 9 (by decide) (by simpa using hσ)
  norm_num at hcert
  have hdiff : (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1) *
        ((m : ℝ) * ((m : ℝ) - 1)) -
      (((m : ℝ) ^ 2 - 3 * (m : ℝ) + 2) + (-2 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 4) * σ +
        (2 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 2) * σ ^ 2 +
        (-2 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 4) * σ ^ 3 +
        (2 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 6) * σ ^ 4 +
        (-2 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 4) * σ ^ 5 +
        (2 * (m : ℝ) ^ 2 - 6 * (m : ℝ) + 10) * σ ^ 6) =
      2 * ((m : ℝ) * (2 * σ ^ 6 - 2 * σ ^ 5 + 2 * σ ^ 4 - 2 * σ ^ 3 + 2 * σ ^ 2 - 2 * σ + 1) +
        (-5 * σ ^ 6 + 2 * σ ^ 5 - 3 * σ ^ 4 + 2 * σ ^ 3 - σ ^ 2 + 2 * σ - 1)) := by ring
  nlinarith [p2_nonneg (by linarith [hσ.1]) (by linarith [hσ.2])]

/-- On $[3/5, 4/5]$, $\mathrm{limPoly}(\sigma) \le 7/20$ (`secb.tex:1026`). -/
theorem limPoly_le_seven_twentieths {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    limPoly σ ≤ 7 / 20 := by
  have hcert := deg6_nonneg_of_bernstein (p := 3) (r := 4) (q := 5) (by omega) (by omega)
    (-13) 40 (-40) 40 (-40) 40 (-40) (by decide) (by simpa using hσ)
  norm_num at hcert; unfold limPoly; linarith

/-- Numerical comparison $7/20 \le (1 - 1/11)^{11}$ (`secb.tex:1026`). -/
theorem seven_twentieths_le_eleven_pow : (7 / 20 : ℝ) ≤ (1 - 1 / (11 : ℝ)) ^ 11 := by
  norm_num

/-- Case II bound for $T_1$ (`secb.tex:1028-1037`): for all $2 \le k \le n$ and
$\sigma \in [3/5, 4/5]$, $T_1(k, \sigma)/(k(k-1)) \le (1 - 1/n)^n$. -/
theorem caseII_T1_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  by_cases hk10 : k ≤ 10
  · exact (T1_mid_le_quarter hk hk10 hσ).trans
      ((show (1 / 4 : ℝ) = (1 - 1 / (2 : ℝ)) ^ 2 by norm_num).le.trans
        (one_sub_inv_pow_le_of_le (m := 2) (n := n) (by omega) (by omega)))
  · have hkR : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 11 ≤ k by omega)
    have h1 : T1Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P1Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_right
        (T1Val_le_partial_sum hk (i := 3) (by omega) (by omega)
          ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) (by nlinarith)
    exact h1.trans ((P1Poly_div_le_lim (m := k) (by omega) hσ).trans
      (((limPoly_le_seven_twentieths hσ).trans seven_twentieths_le_eleven_pow).trans
        (one_sub_inv_pow_le_of_le (m := 11) (n := n) (by omega) (by omega))))

/-- Case II bound for $T_2$ (`secb.tex:1028-1037`): for all $2 \le k \le n$ and
$\sigma \in [3/5, 4/5]$, $T_2(k, \sigma)/(k(k-1)) \le (1 - 1/n)^n$. -/
theorem caseII_T2_bound {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)) :
    T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  by_cases hk10 : k ≤ 10
  · exact (T2_mid_large_le_quarter hk hk10 ⟨hσ.1, by linarith [hσ.2]⟩).trans
      ((show (1 / 4 : ℝ) = (1 - 1 / (2 : ℝ)) ^ 2 by norm_num).le.trans
        (one_sub_inv_pow_le_of_le (m := 2) (n := n) (by omega) (by omega)))
  · have hk11 : 11 ≤ k := by omega
    have hkR : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk11
    have h1 : T2Val k σ / ((k : ℝ) * ((k : ℝ) - 1)) ≤ P2Poly k σ / ((k : ℝ) * ((k : ℝ) - 1)) :=
      div_le_div_of_nonneg_right
        (T2Val_le_partial_sum (by omega) (i := 4) (by omega) (by omega)
          (by linarith [hσ.1]) (hσ.2.trans (four_fifths_le_t2Ratio hk11))) (by nlinarith)
    exact h1.trans ((P2Poly_div_le_lim (m := k) (by omega) hσ).trans
      (((limPoly_le_seven_twentieths hσ).trans seven_twentieths_le_eleven_pow).trans
        (one_sub_inv_pow_le_of_le (m := 11) (n := n) (by omega) (by omega))))

/-! ### Section 5: Appendix D Refined 4th-Order Taylor Bounds (`secd.tex:38-56`) -/

/-- Exact 4th-order Taylor upper bound for $T_1(n, \sigma)/(n(n-1))$ (`secd.tex:41`, matching
`eq:leerpcd` with the exact $k = 1$ coefficient $-(2 + 2/n)$): for $4 \le n$ and
$\sigma \in (0, 1]$,
$T_1(n, \sigma)/(n(n-1)) \le 1 - (2 + 2/n)\sigma + \frac{2n}{n-1}\sigma^2 - 2\sigma^3 +
\frac{2(n^2 - n - 1)}{n(n-1)}\sigma^4$. -/
theorem T1_fourth_order_bound {n : ℕ} (hn : 4 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    T1Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      1 - (2 + 2 / (n : ℝ)) * σ + (2 * (n : ℝ) / ((n : ℝ) - 1)) * σ ^ 2 - 2 * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have htrunc := T1Val_le_partial_sum (n := n) (i := 2) (by omega) (by omega) (by omega) hσ
  have hsum : (∑ k ∈ Finset.range 5, (t1Coeff n k : ℝ) * σ ^ k) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 - (2 + 2 / (n : ℝ)) * σ + (2 * (n : ℝ) / ((n : ℝ) - 1)) * σ ^ 2 - 2 * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [t1Coeff_zero, t1Coeff_le_odd (by decide) (by omega) rfl,
      t1Coeff_le_even (by decide) (by omega) rfl, t1Coeff_le_odd (by decide) (by omega) rfl,
      t1Coeff_le_even (by decide) (by omega) rfl]
    push_cast; field_simp [hn0, hn1]; ring
  rw [← hsum]; exact div_le_div_of_nonneg_right htrunc (by nlinarith)

/-- The displayed 4th-order bound in `secd.tex:41` with linear term $-(2 + 1/n)\sigma$,
following immediately from the sharp bound `T1_fourth_order_bound` since $\sigma > 0$. -/
theorem T1_fourth_order_bound_secd {n : ℕ} (hn : 4 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    T1Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      1 - (2 + 1 / (n : ℝ)) * σ + (2 * (n : ℝ) / ((n : ℝ) - 1)) * σ ^ 2 - 2 * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
  have hsharp := T1_fourth_order_bound hn hσ
  have hdiff : (1 - (2 + 1 / (n : ℝ)) * σ) - (1 - (2 + 2 / (n : ℝ)) * σ) = (1 / (n : ℝ)) * σ := by
    ring
  have hpos : 0 ≤ (1 / (n : ℝ)) * σ := mul_nonneg (by positivity) hσ.1.le
  linarith

/-- Exact 4th-order Taylor upper bound for $T_2(n, \sigma)/(n(n-1))$ (`secd.tex:42`): for $5 \le n$
and $\sigma \in (0, 3/5]$,
$T_2(n, \sigma)/(n(n-1)) \le 1 - \frac{2}{n} - 2(1 - \frac{2}{n})\sigma +
\frac{2(n^2 - 3n + 1)}{n(n-1)}\sigma^2 - 2(1 - \frac{2}{n})\sigma^3 +
\frac{2(n^2 - 3n + 3)}{n(n-1)}\sigma^4$. -/
theorem T2_fourth_order_bound {n : ℕ} (hn : 5 ≤ n) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T2Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      1 - 2 / (n : ℝ) - 2 * (1 - 2 / (n : ℝ)) * σ +
        (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 2 -
        2 * (1 - 2 / (n : ℝ)) * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have htrunc := T2Val_le_partial_sum hn (i := 3) (by omega) (by omega) hσ.1.le
    (hσ.2.trans (three_fifths_le_t2Ratio hn))
  have hsum : (∑ k ∈ Finset.range 5, (t2Coeff n k : ℝ) * σ ^ k) / ((n : ℝ) * ((n : ℝ) - 1)) =
      1 - 2 / (n : ℝ) - 2 * (1 - 2 / (n : ℝ)) * σ +
        (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 2 -
        2 * (1 - 2 / (n : ℝ)) * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [t2Coeff_zero, t2Coeff_lt_odd (by decide) (by omega) rfl,
      t2Coeff_lt_even (by decide) (by omega) rfl, t2Coeff_lt_odd (by decide) (by omega) rfl,
      t2Coeff_lt_even (by decide) (by omega) rfl]
    push_cast; field_simp [hn0, hn1]; ring
  rw [← hsum]; exact div_le_div_of_nonneg_right htrunc (by nlinarith)

private lemma two_sub_six_mul_add_five_sq_pos (σ : ℝ) : 0 < 2 - 6 * σ + 5 * σ ^ 2 := by
  nlinarith [sq_nonneg (5 * σ - 3)]

/-- Refined fourth-order comparison bound for $T_2(n, \sigma)/(n(n-1))$ (`secd.tex:47-50`): using
$2 - 6\sigma + 5\sigma^2 > 0$, the fourth-order bound on $T_2/(n(n-1))$ matches the leading terms
$1 - (2 + 2/n)\sigma + (2 + 1/n)\sigma^2$ of `eq:leerpcd`. -/
theorem T2_fourth_order_comparison {n : ℕ} (hn : 5 ≤ n)
    {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) (3 / 5)) :
    T2Val n σ / ((n : ℝ) * ((n : ℝ) - 1)) ≤
      1 - (2 + 2 / (n : ℝ)) * σ + (2 + 1 / (n : ℝ)) * σ ^ 2 -
        2 * (1 - 2 / (n : ℝ)) * σ ^ 3 +
        (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 4 := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hbase := T2_fourth_order_bound hn hσ
  have hquad := two_sub_six_mul_add_five_sq_pos σ
  have hdiff :
      (1 - (2 + 2 / (n : ℝ)) * σ + (2 + 1 / (n : ℝ)) * σ ^ 2) -
        (1 - 2 / (n : ℝ) - 2 * (1 - 2 / (n : ℝ)) * σ +
          (2 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - 1))) * σ ^ 2) =
      (2 - 6 * σ + 5 * σ ^ 2) / (n : ℝ) + 2 * σ ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hn0, hn1]; ring
  have hnn1 : 0 ≤ (2 - 6 * σ + 5 * σ ^ 2) / (n : ℝ) := div_nonneg hquad.le (by linarith)
  have hnn2 : 0 ≤ 2 * σ ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by positivity) (by nlinarith)
  linarith

end

end Papers.arxiv_2505_23152
