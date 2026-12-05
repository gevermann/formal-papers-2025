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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Exponent $\delta_p$ and Complete Classification of Bozkurt's Lower Conjecture

This module formalizes under standard Lean axioms the complete classification of when the
normalized mixed norm $n^{-1/q} \|T_n\|_{p,q}$ of the canonical Cauchy–Toeplitz matrix
$T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$ satisfies Bozkurt's proposed lower bound
$4 (1 / (2^p - 1))^{1/p}$ in the regime $1 \le p < q \le \infty$.

## Main declarations

* `Papers.arxiv_2501_17566.matrixColLpNorm_cauchyToeplitz_zero_lt_one` and
  `Papers.arxiv_2501_17566.matrixColLpNorm_cauchyToeplitz_nonconst`: non-constancy of the column
  $\ell_p$ norms of $T_n$ for all $n \ge 2$ and $p > 0$, yielding strict monotonicity in $q$ of
  $n^{-1/q} \|T_n\|_{p,q}$ via
  `Papers.arxiv_2501_17566.scaledMixedNorm_cauchyToeplitz_strictMono_right`.
* `Papers.arxiv_2501_17566.matrixColLpNorm_cauchyToeplitz_two_zero`,
  `Papers.arxiv_2501_17566.matrixColLpNorm_cauchyToeplitz_two_one`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_cauchyToeplitz_two_eq`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_cauchyToeplitz_two_top`, and
  `Papers.arxiv_2501_17566.bozkurtLowerRhs_lt_scaledLpNorm_cauchyToeplitz_three`: closed-form
  evaluations for $T_2$ and the strict lower bound $4 (2^p - 1)^{-1/p} < 3^{-1/p} \|T_3\|_p$ for
  all $p \ge 1$.
* `Papers.arxiv_2501_17566.existsUnique_criticalDeltaSub` and
  `Papers.arxiv_2501_17566.criticalDeltaSub`: the unique root $q = \delta_p > p$ solving
  $2^{-p} ((1 + 3^{-p})^{q/p} + 2^{q/p})^p = 2^{pq} (2^p - 1)^{-q}$ for $1 < p < \delta$, where
  $2^{-1/\delta_p} \|T_2\|_{p,\delta_p} = 4 (2^p - 1)^{-1/p}$.
* `Papers.arxiv_2501_17566.scaledMixedNorm_cauchyToeplitz_two_one_top`,
  `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_two_one_top`, and
  `Papers.arxiv_2501_17566.not_scaledMixedNorm_two_one_top_lt_bozkurtLowerRhs`: exact evaluation
  at the endpoint $(n, p, q) = (2, 1, \infty)$.
* `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff`,
  `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_iff`,
  `Papers.arxiv_2501_17566.scaledMixedNorm_lt_bozkurtLowerRhs_iff`, and
  `Papers.arxiv_2501_17566.not_bozkurtConjectureLower`: complete necessary and sufficient
  conditions for Bozkurt's lower inequality over both finite exponents $1 \le p < q < \infty$ and
  extended exponents $1 \le p < q \le \infty$, together with the refutation of
  `bozkurtConjectureLower`.

## Source correspondence

From `main.tex` (`arXiv:2501.17566v1`):
* Conjecture 1, lower inequality — refuted by `not_bozkurtConjectureLower`.
* Theorem 3 — finite-exponent characterizations
  `bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff` and
  `scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff`, and extended-exponent characterizations
  `bozkurtLowerRhs_le_scaledMixedNorm_iff` and `scaledMixedNorm_lt_bozkurtLowerRhs_iff`.
* Display `\label{delta}` — `existsUnique_criticalDeltaSub`, `criticalDeltaSub`,
  `criticalDeltaSub_spec`, `scaledMixedNorm_two_criticalDeltaSub`, `criticalDeltaSub_unique`, and
  `lt_criticalDeltaSub`.

## Formalization Notes

In `arXiv:2501.17566v1`, Theorem 3 states for $1 \le p < q \le \infty$ that
the strict opposite inequality $n^{-1/q} \|T_n\|_{p,q} < 4 (1 / (2^p - 1))^{1/p}$ holds whenever
$n = 2$ and $p = 1$. In the proof's $p = 1$ calculation, the strict power-mean bound
$2^{1 - 1/q} ((4/3)^q + 2^q)^{1/q} < 4$ holds for all finite $q \in (1, \infty)$, whereas at the
endpoint $(n, p, q) = (2, 1, \infty)$ the left-hand side equals its limit
$2^{-1/\infty} \|T_2\|_{1,\infty} = \max(8/3, 4) = 4 = 4 (1 / (2^1 - 1))^1$, so `\label{mainthmeq1}`
holds with equality rather than failing strictly (`scaledMixedNorm_cauchyToeplitz_two_one_top`,
`bozkurtLowerRhs_le_scaledMixedNorm_two_one_top`, and
`not_scaledMixedNorm_two_one_top_lt_bozkurtLowerRhs`). Both the literal finite-exponent dichotomy
(`1 ≤ p < q < ∞`) and the sharp extended-exponent dichotomy (`1 ≤ p < q ≤ ∞`, adjoining
`(p = 1 ∧ q = ⊤)` to the `≥` locus) are proved here.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17566

/-! ### 1. Column-norm non-constancy, $q$-monotonicity, and small-$n$ evaluations -/

/-- For every $n \ge 2$ and finite $p > 0$, the first column of $T_n$ has strictly smaller
$\ell_p$ norm than the second column. -/
theorem matrixColLpNorm_cauchyToeplitz_zero_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ⟨0, by omega⟩ <
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) ⟨1, by omega⟩ := by
  rcases n with _ | _ | k
  · omega
  · omega
  · set m := k + 1
    rw [matrixColLpNorm_ofReal_eq_sum hp, matrixColLpNorm_ofReal_eq_sum hp]
    have hj0 : (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc :=
      Fin.ext rfl
    have hj1 : (⟨1, by omega⟩ : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).succ :=
      Fin.ext rfl
    have hsum0 : (∑ i : Fin (m + 1), |cauchyToeplitz (m + 1) i ⟨0, by omega⟩| ^ p) =
        (∑ i : Fin m, |cauchyToeplitz m i ⟨0, by omega⟩| ^ p) +
          (2 / (1 + 2 * (m : ℝ))) ^ p := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hj0, cauchyToeplitz_castSucc_castSucc]
      · have hden : 0 < (1 : ℝ) + 2 * (m : ℝ) := by positivity
        rw [cauchyToeplitz_apply, Fin.val_last]
        change |2 / (1 + 2 * ((m : ℝ) - ((0 : ℕ) : ℝ)))| ^ p = _
        rw [Nat.cast_zero, sub_zero, abs_div, abs_of_pos two_pos, abs_of_pos hden]
    have hsum1 : (∑ i : Fin (m + 1), |cauchyToeplitz (m + 1) i ⟨1, by omega⟩| ^ p) =
        (∑ i : Fin m, |cauchyToeplitz m i ⟨0, by omega⟩| ^ p) + (2 : ℝ) ^ p := by
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hj1, cauchyToeplitz_succ_succ]
      · rw [cauchyToeplitz_apply]
        change |2 / (1 + 2 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))| ^ p = _
        norm_num
    have hbase_nn : 0 ≤ ∑ i : Fin (m + 1), |cauchyToeplitz (m + 1) i ⟨0, by omega⟩| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    refine Real.rpow_lt_rpow hbase_nn ?_ (one_div_pos.mpr hp)
    rw [hsum0, hsum1]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hlt_base : 2 / (1 + 2 * (m : ℝ)) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hrpow : (2 / (1 + 2 * (m : ℝ))) ^ p < (2 : ℝ) ^ p :=
      Real.rpow_lt_rpow (by positivity) hlt_base hp
    linarith

/-- For every $n \ge 2$ and finite $p > 0$, the column $\ell_p$ norms of $T_n$ are not all
equal. -/
theorem matrixColLpNorm_cauchyToeplitz_nonconst {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ j₁ j₂ : Fin n,
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₁ ≠
        matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j₂ :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (matrixColLpNorm_cauchyToeplitz_zero_lt_one hn hp).ne⟩

/-- For $n \ge 2$, $p \ge 1$, and $0 < q_1 < q_2$, the normalized mixed norm
$n^{-1/q} \|T_n\|_{p,q}$ is strictly increasing in $q$. -/
theorem scaledMixedNorm_cauchyToeplitz_strictMono_right {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q₁) (cauchyToeplitz n) <
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q₂) (cauchyToeplitz n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hx : ∀ j : Fin n, 0 < matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
    matrixColLpNorm_cauchyToeplitz_pos hp'
  have hne := matrixColLpNorm_cauchyToeplitz_nonconst hn (lt_of_lt_of_le zero_lt_one hp)
  rw [scaledMixedNorm_eq_powerMean (by omega) _ hq₁,
    scaledMixedNorm_eq_powerMean (by omega) _ (hq₁.trans hq₁₂)]
  exact powerMean_lt_powerMean_of_lt hx hne hq₁₂

/-- For $n \ge 2$, $p \ge 1$, and finite $q > 0$, the normalized mixed norm
$n^{-1/q} \|T_n\|_{p,q}$ is strictly less than $\|T_n\|_{p,\infty}$. -/
theorem scaledMixedNorm_cauchyToeplitz_lt_top_right {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {q : ℝ} (hq : 0 < q) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
      scaledMixedNorm (ENNReal.ofReal p) ⊤ (cauchyToeplitz n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hx : ∀ j : Fin n, 0 < matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
    matrixColLpNorm_cauchyToeplitz_pos hp'
  have hne := matrixColLpNorm_cauchyToeplitz_nonconst hn (lt_of_lt_of_le zero_lt_one hp)
  rw [scaledMixedNorm_eq_powerMean (by omega) _ hq, scaledMixedNorm_top_right,
    matrixMixedNorm_top_right_eq_sup']
  exact powerMean_lt_sup' hx hne q

/-- For $n \ge 1$ and $p \ge 1$, the map $q \mapsto n^{-1/q} \|T_n\|_{p,q}$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_scaledMixedNorm_cauchyToeplitz_right {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) :
    ContinuousOn
      (fun q : ℝ ↦ scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n))
      (Set.Ioi 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx : ∀ j : Fin n, 0 < matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
    matrixColLpNorm_cauchyToeplitz_pos (ENNReal.one_le_ofReal.mpr hp)
  exact (continuous_powerMean hx).continuousOn.congr fun _ hq ↦
    scaledMixedNorm_eq_powerMean hn _ hq _

/-- For $n \ge 1$ and $p \ge 1$, as $q \to +\infty$ the normalized mixed norm
$n^{-1/q} \|T_n\|_{p,q}$ converges to $\|T_n\|_{p,\infty}$. -/
theorem tendsto_scaledMixedNorm_cauchyToeplitz_atTop_right {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) :
    Filter.Tendsto
      (fun q : ℝ ↦ scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n))
      Filter.atTop
      (nhds (scaledMixedNorm (ENNReal.ofReal p) ⊤ (cauchyToeplitz n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx : ∀ j : Fin n, 0 < matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) j :=
    matrixColLpNorm_cauchyToeplitz_pos (ENNReal.one_le_ofReal.mpr hp)
  rw [scaledMixedNorm_top_right, matrixMixedNorm_top_right_eq_sup']
  refine (tendsto_powerMean_atTop hx).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
  exact (scaledMixedNorm_eq_powerMean hn _ hq _).symm

/-- For $1 \le p \le \infty$ and $1 \le q \le \infty$, the $1 \times 1$ matrix $T_1$ has normalized
mixed norm $2$. -/
theorem scaledMixedNorm_cauchyToeplitz_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    scaledMixedNorm p q (cauchyToeplitz 1) = 2 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hcol : matrixColLpNorm p (cauchyToeplitz 1) = Function.const (Fin 1) (2 : ℝ) := by
    ext j
    have hentry : (fun i : Fin 1 ↦ cauchyToeplitz 1 i j) = Function.const (Fin 1) (2 : ℝ) := by
      ext i
      rw [Subsingleton.elim i j, cauchyToeplitz_diag]
      rfl
    rw [matrixColLpNorm_def, hentry, PiLp.norm_toLp_const']
    simp
  rw [scaledMixedNorm_def, matrixMixedNorm_eq_toLp_col, hcol, PiLp.norm_toLp_const']
  simp

/-- Closed-form $\ell_p$ norm of the first column of $T_2$ for finite $p > 0$. -/
theorem matrixColLpNorm_cauchyToeplitz_two_zero {p : ℝ} (hp : 0 < p) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz 2) 0 =
      2 * (1 + 1 / (3 : ℝ) ^ p) ^ (1 / p) := by
  rw [matrixColLpNorm_ofReal_eq_sum hp, Fin.sum_univ_two]
  have h00 : |cauchyToeplitz 2 0 0| = 2 := by
    simp only [cauchyToeplitz_apply, Fin.val_zero]
    norm_num
  have h10 : |cauchyToeplitz 2 1 0| = 2 / 3 := by
    simp only [cauchyToeplitz_apply, Fin.val_zero, Fin.val_one]
    norm_num
  rw [h00, h10, Real.div_rpow zero_le_two (by norm_num : (0 : ℝ) ≤ 3)]
  have hfactor : (2 : ℝ) ^ p + (2 : ℝ) ^ p / (3 : ℝ) ^ p =
      (2 : ℝ) ^ p * (1 + 1 / (3 : ℝ) ^ p) := by ring
  rw [hfactor, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Closed-form $\ell_p$ norm of the second column of $T_2$ for finite $p > 0$. -/
theorem matrixColLpNorm_cauchyToeplitz_two_one {p : ℝ} (hp : 0 < p) :
    matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz 2) 1 = 2 * (2 : ℝ) ^ (1 / p) := by
  rw [matrixColLpNorm_ofReal_eq_sum hp, Fin.sum_univ_two]
  have h01 : |cauchyToeplitz 2 0 1| = 2 := by
    simp only [cauchyToeplitz_apply, Fin.val_zero, Fin.val_one]
    norm_num
  have h11 : |cauchyToeplitz 2 1 1| = 2 := by
    simp only [cauchyToeplitz_apply, Fin.val_one]
    norm_num
  rw [h01, h11, show (2 : ℝ) ^ p + (2 : ℝ) ^ p = (2 : ℝ) ^ p * 2 by ring,
    Real.mul_rpow (by positivity) zero_le_two, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Closed-form formula for the normalized mixed norm $2^{-1/q} \|T_2\|_{p,q}$ for finite
$p, q > 0$. -/
theorem scaledMixedNorm_cauchyToeplitz_two_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 2) =
      (2 : ℝ) ^ (1 - 1 / q) *
        ((1 + 1 / (3 : ℝ) ^ p) ^ (q / p) + (2 : ℝ) ^ (q / p)) ^ (1 / q) := by
  rw [scaledMixedNorm_eq_powerMean (by omega : 1 ≤ 2) _ hq, powerMean_of_ne_zero hq.ne',
    Fintype.card_fin, Fin.sum_univ_two,
    matrixColLpNorm_cauchyToeplitz_two_zero hp,
    matrixColLpNorm_cauchyToeplitz_two_one hp]
  have hc0 : (2 * (1 + 1 / (3 : ℝ) ^ p) ^ (1 / p)) ^ q =
      (2 : ℝ) ^ q * (1 + 1 / (3 : ℝ) ^ p) ^ (q / p) := by
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_eq_div]
  have hc1 : (2 * (2 : ℝ) ^ (1 / p)) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ (q / p) := by
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul zero_le_two,
      one_div_mul_eq_div]
  have h2q : (1 / ((2 : ℕ) : ℝ)) * (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) := by
    push_cast
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    ring
  rw [hc0, hc1, ← mul_add, ← mul_assoc, h2q,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul zero_le_two]
  congr 2
  field_simp [hq.ne']

/-- Closed-form formula for $\|T_2\|_{p,\infty}$ for finite $p > 0$. -/
theorem scaledMixedNorm_cauchyToeplitz_two_top {p : ℝ} (hp : 0 < p) :
    scaledMixedNorm (ENNReal.ofReal p) ⊤ (cauchyToeplitz 2) = (2 : ℝ) ^ (1 + 1 / p) := by
  rw [scaledMixedNorm_top_right, matrixMixedNorm_top_right_eq_sup']
  have hlt := matrixColLpNorm_cauchyToeplitz_zero_lt_one (le_rfl : 2 ≤ 2) hp
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz 2)) =
      matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz 2) 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (Finset.le_sup' (matrixColLpNorm (ENNReal.ofReal p) (cauchyToeplitz 2)) (Finset.mem_univ 1))
    rcases j with ⟨_ | _ | j, hj⟩
    · exact hlt.le
    · exact le_rfl
    · omega
  rw [hsup, matrixColLpNorm_cauchyToeplitz_two_one hp,
    Real.rpow_add zero_lt_two 1 (1 / p), Real.rpow_one]

private lemma bozkurtLowerRhs_eq_two_mul {p : ℝ} (hp : 0 < p) :
    bozkurtLowerRhs p = 2 * ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) ^ (1 / p) := by
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p
  rw [bozkurtLowerRhs_def, show (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) =
    (2 : ℝ) ^ p * (1 / ((2 : ℝ) ^ p - 1)) by ring,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]
  ring

/-- For every $p > 0$, Bozkurt's lower-bound expression $4 (1 / (2^p - 1))^{1/p}$ strictly exceeds
$2$. -/
theorem two_lt_bozkurtLowerRhs {p : ℝ} (hp : 0 < p) : 2 < bozkurtLowerRhs p := by
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p
  have hgt1 : 1 < (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := (one_lt_div hden).mpr (by linarith)
  have hrpow : 1 < ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) ^ (1 / p) :=
    Real.one_lt_rpow hgt1 (one_div_pos.mpr hp)
  rw [bozkurtLowerRhs_eq_two_mul hp]
  linarith

private lemma hasDerivAt_const_rpow_local {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ x * Real.log a) x :=
  (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt

private lemma hasDerivAt_inv_const_rpow_local {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / a ^ t) (-(Real.log a / a ^ x)) x := by
  have hpos : a ^ x ≠ 0 := (Real.rpow_pos_of_pos ha x).ne'
  convert (hasDerivAt_const_rpow_local ha x).inv hpos using 1
  · ext t; simp [one_div]
  · field_simp [hpos]

private noncomputable def threeGap (p : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ p - 5 + 3 * (2 / 3 : ℝ) ^ p + (2 / 5 : ℝ) ^ p -
    3 * (1 / (3 : ℝ) ^ p) - 1 / (5 : ℝ) ^ p

private noncomputable def threeGapDerivLB (p : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ p * Real.log 2 + 3 * (2 / 3 : ℝ) ^ p * Real.log (2 / 3) +
    (2 / 5 : ℝ) ^ p * Real.log (2 / 5)

private lemma threeGapDerivLB_pos_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    0 < threeGapDerivLB p := by
  let h₁' : ℝ → ℝ := fun t ↦
    2 * (2 : ℝ) ^ t * (Real.log 2) ^ (2 : ℕ) +
      3 * (2 / 3 : ℝ) ^ t * (Real.log (2 / 3)) ^ (2 : ℕ) +
      (2 / 5 : ℝ) ^ t * (Real.log (2 / 5)) ^ (2 : ℕ)
  have hd : ∀ t : ℝ, HasDerivAt threeGapDerivLB (h₁' t) t := fun t ↦ by
    have d1 := ((hasDerivAt_const_rpow_local zero_lt_two t).const_mul 2).mul_const (Real.log 2)
    have d2 := ((hasDerivAt_const_rpow_local (by norm_num : (0 : ℝ) < 2 / 3) t).const_mul 3
      ).mul_const (Real.log (2 / 3))
    have d3 := (hasDerivAt_const_rpow_local (by norm_num : (0 : ℝ) < 2 / 5) t).mul_const
      (Real.log (2 / 5))
    convert (d1.add d2).add d3 using 1
    · ext s; rfl
    · dsimp only [h₁']; ring
  have h₁'_pos : ∀ t : ℝ, 0 < h₁' t := fun t ↦ by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht1 : 0 < 2 * (2 : ℝ) ^ t * (Real.log 2) ^ (2 : ℕ) := by positivity
    have ht2 : 0 ≤ 3 * (2 / 3 : ℝ) ^ t * (Real.log (2 / 3)) ^ (2 : ℕ) := by positivity
    have ht3 : 0 ≤ (2 / 5 : ℝ) ^ t * (Real.log (2 / 5)) ^ (2 : ℕ) := by positivity
    dsimp only [h₁']
    linarith
  have h₁_one_pos : 0 < threeGapDerivLB 1 := by
    have h5 : 5 * threeGapDerivLB 1 =
        Real.log ((2 : ℝ) ^ (32 : ℕ)) - Real.log ((3 : ℝ) ^ (10 : ℕ) * (5 : ℝ) ^ (2 : ℕ)) := by
      dsimp only [threeGapDerivLB]
      rw [Real.rpow_one, Real.rpow_one, Real.rpow_one,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hlog_lt : Real.log ((3 : ℝ) ^ (10 : ℕ) * (5 : ℝ) ^ (2 : ℕ)) <
        Real.log ((2 : ℝ) ^ (32 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact h₁_one_pos
  · have hcont : ContinuousOn threeGapDerivLB (Set.Icc 1 p) := fun t _ ↦
      (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope threeGapDerivLB h₁' hlt hcont
      (fun t _ ↦ hd t)
    have hc_pos : 0 < h₁' c := h₁'_pos c
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    nlinarith

private lemma threeGap_pos_of_one_le {p : ℝ} (hp : 1 ≤ p) : 0 < threeGap p := by
  let h' : ℝ → ℝ := fun t ↦
    threeGapDerivLB t + 3 * (Real.log 3 / (3 : ℝ) ^ t) + Real.log 5 / (5 : ℝ) ^ t
  have hd : ∀ t : ℝ, HasDerivAt threeGap (h' t) t := fun t ↦ by
    have d1 := ((hasDerivAt_const_rpow_local zero_lt_two t).const_mul 2).sub_const 5
    have d2 := (hasDerivAt_const_rpow_local (by norm_num : (0 : ℝ) < 2 / 3) t).const_mul 3
    have d3 := hasDerivAt_const_rpow_local (by norm_num : (0 : ℝ) < 2 / 5) t
    have d4 := (hasDerivAt_inv_const_rpow_local (by norm_num : (0 : ℝ) < 3) t).const_mul 3
    have d5 := hasDerivAt_inv_const_rpow_local (by norm_num : (0 : ℝ) < 5) t
    convert (((d1.add d2).add d3).sub d4).sub d5 using 1
    · ext s; rfl
    · dsimp only [h', threeGapDerivLB]; ring
  have hh1 : threeGap 1 = 1 / 5 := by
    dsimp only [threeGap]
    norm_num
  rcases eq_or_lt_of_le hp with rfl | hlt
  · linarith
  · have hcont : ContinuousOn threeGap (Set.Icc 1 p) := fun t _ ↦
      (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope threeGap h' hlt hcont (fun t _ ↦ hd t)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hc_lb : 0 < threeGapDerivLB c := threeGapDerivLB_pos_of_one_le hc.1.le
    have hc_pos : 0 < h' c := by
      dsimp only [h']
      have ht3 : 0 < 3 * (Real.log 3 / (3 : ℝ) ^ c) := by positivity
      have ht5 : 0 < Real.log 5 / (5 : ℝ) ^ c := by positivity
      linarith
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    nlinarith

/-- For every $p \ge 1$, the normalized $\ell_p$ norm $3^{-1/p} \|T_3\|_p$ strictly exceeds
Bozkurt's lower-bound expression $4 (1 / (2^p - 1))^{1/p}$. -/
theorem bozkurtLowerRhs_lt_scaledLpNorm_cauchyToeplitz_three {p : ℝ} (hp : 1 ≤ p) :
    bozkurtLowerRhs p <
      ((3 : ℕ) : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 3) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hsum3 : (∑ k ∈ Finset.Icc (1 : ℕ) 3,
      (2 * ((3 : ℕ) : ℝ) - 2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) ^ p) =
      5 + 3 * (1 / (3 : ℝ) ^ p) + 1 / (5 : ℝ) ^ p := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    push_cast
    norm_num
    ring
  have hrhs_eq : ((3 : ℕ) : ℝ) ^ (-(1 / p)) *
      matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz 3) =
      2 * ((1 / 3 : ℝ) * (5 + 3 * (1 / (3 : ℝ) ^ p) + 1 / (5 : ℝ) ^ p)) ^ (1 / p) := by
    have hscale : ((3 : ℕ) : ℝ) ^ (-(1 / p)) = (1 / 3 : ℝ) ^ (1 / p) := by
      push_cast
      rw [one_div (3 : ℝ), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [matrixLpNorm_cauchyToeplitz_eq 3 hp0, hsum3, hscale,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one,
      mul_left_comm, ← Real.mul_rpow (by norm_num) (by positivity)]
  rw [bozkurtLowerRhs_eq_two_mul hp0, hrhs_eq]
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp0)
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) ?_ (one_div_pos.mpr hp0))
    two_pos
  rw [div_lt_iff₀ hden]
  have hgap := threeGap_pos_of_one_le hp
  have h23 : (1 / (3 : ℝ) ^ p) * (2 : ℝ) ^ p = (2 / 3 : ℝ) ^ p := by
    rw [one_div, inv_mul_eq_div, ← Real.div_rpow zero_le_two (by norm_num)]
  have h25 : (1 / (5 : ℝ) ^ p) * (2 : ℝ) ^ p = (2 / 5 : ℝ) ^ p := by
    rw [one_div, inv_mul_eq_div, ← Real.div_rpow zero_le_two (by norm_num)]
  have hid : (1 / 3 : ℝ) * (5 + 3 * (1 / (3 : ℝ) ^ p) + 1 / (5 : ℝ) ^ p) *
      ((2 : ℝ) ^ p - 1) - (2 : ℝ) ^ p = (1 / 3 : ℝ) * threeGap p := by
    dsimp only [threeGap]
    calc
      (1 / 3 : ℝ) * (5 + 3 * (1 / (3 : ℝ) ^ p) + 1 / (5 : ℝ) ^ p) * ((2 : ℝ) ^ p - 1) -
          (2 : ℝ) ^ p
        = (1 / 3 : ℝ) * (2 * (2 : ℝ) ^ p - 5 + 3 * ((1 / (3 : ℝ) ^ p) * (2 : ℝ) ^ p) +
            (1 / (5 : ℝ) ^ p) * (2 : ℝ) ^ p - 3 * (1 / (3 : ℝ) ^ p) - 1 / (5 : ℝ) ^ p) := by ring
      _ = (1 / 3 : ℝ) * (2 * (2 : ℝ) ^ p - 5 + 3 * (2 / 3 : ℝ) ^ p + (2 / 5 : ℝ) ^ p -
            3 * (1 / (3 : ℝ) ^ p) - 1 / (5 : ℝ) ^ p) := by rw [h23, h25]
  linarith

/-! ### 2. Critical exponent $\delta_p$ (`criticalDeltaSub`) -/

private lemma scaledMixedNorm_two_self_eq_two_mul {p : ℝ} (hp : 0 < p) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz 2) =
      2 * ((1 / 2 : ℝ) * (3 + 1 / (3 : ℝ) ^ p)) ^ (1 / p) := by
  rw [scaledMixedNorm_cauchyToeplitz_two_eq hp hp, div_self hp.ne',
    Real.rpow_one, Real.rpow_one]
  have h2 : (2 : ℝ) ^ (1 - 1 / p) = 2 * (1 / 2 : ℝ) ^ (1 / p) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_eq_mul_inv,
      ← Real.inv_rpow zero_le_two, ← one_div (2 : ℝ)]
  rw [h2, mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 3
  ring

/-- For $p \ge 1$, the diagonal $n = 2$ normalized norm $2^{-1/p} \|T_2\|_p$ is at least
$4 (1 / (2^p - 1))^{1/p}$ if and only if $p \ge \delta$. -/
theorem bozkurtLowerRhs_le_scaledMixedNorm_two_self_iff {p : ℝ} (hp : 1 ≤ p) :
    bozkurtLowerRhs p ≤
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz 2) ↔
      criticalDelta ≤ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp0)
  rw [scaledMixedNorm_two_self_eq_two_mul hp0, bozkurtLowerRhs_eq_two_mul hp0,
    mul_le_mul_iff_right₀ two_pos,
    Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hp0),
    div_le_iff₀ hden, ← three_sub_two_rpow_nonpos_iff hp]
  have h23 : (1 / (3 : ℝ) ^ p) * (2 : ℝ) ^ p = (2 / 3 : ℝ) ^ p := by
    rw [one_div, inv_mul_eq_div, ← Real.div_rpow zero_le_two (by norm_num)]
  have hid : (2 : ℝ) ^ p - (1 / 2 : ℝ) * (3 + 1 / (3 : ℝ) ^ p) * ((2 : ℝ) ^ p - 1) =
      (1 / 2 : ℝ) * (3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p) := by
    calc
      (2 : ℝ) ^ p - (1 / 2 : ℝ) * (3 + 1 / (3 : ℝ) ^ p) * ((2 : ℝ) ^ p - 1)
        = (1 / 2 : ℝ) * (3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p -
            (1 / (3 : ℝ) ^ p) * (2 : ℝ) ^ p) := by ring
      _ = (1 / 2 : ℝ) * (3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p) := by rw [h23]
  constructor <;> intro h <;> linarith

/-- For $1 \le p < \delta$, the diagonal $n = 2$ normalized norm $2^{-1/p} \|T_2\|_p$ is strictly
smaller than $4 (1 / (2^p - 1))^{1/p}$. -/
theorem scaledMixedNorm_two_self_lt_bozkurtLowerRhs {p : ℝ} (hp1 : 1 ≤ p)
    (hpd : p < criticalDelta) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz 2) <
      bozkurtLowerRhs p :=
  not_le.mp ((bozkurtLowerRhs_le_scaledMixedNorm_two_self_iff hp1).not.mpr hpd.not_ge)

/-- For every finite $p > 1$, $\|T_2\|_{p,\infty} = 2^{1 + 1/p}$ strictly exceeds
$4 (1 / (2^p - 1))^{1/p}$. -/
theorem bozkurtLowerRhs_lt_scaledMixedNorm_two_top {p : ℝ} (hp1 : 1 < p) :
    bozkurtLowerRhs p < scaledMixedNorm (ENNReal.ofReal p) ⊤ (cauchyToeplitz 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  have hden : 0 < (2 : ℝ) ^ p - 1 := by linarith
  rw [bozkurtLowerRhs_eq_two_mul hp0, scaledMixedNorm_cauchyToeplitz_two_top hp0,
    Real.rpow_add zero_lt_two 1 (1 / p), Real.rpow_one]
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) ?_ (one_div_pos.mpr hp0))
    two_pos
  rw [div_lt_iff₀ hden]
  linarith

private lemma scaledMixedNorm_two_eq_bozkurtLowerRhs_iff {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 2) = bozkurtLowerRhs p ↔
      (2 : ℝ) ^ (-p) * (((1 + 1 / (3 : ℝ) ^ p) ^ (q / p) + (2 : ℝ) ^ (q / p)) ^ p) =
        (2 : ℝ) ^ (p * q) * (1 / ((2 : ℝ) ^ p - 1)) ^ q := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpq : 0 < p * q := mul_pos hp0 hq
  have hden : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hp0)
  set S : ℝ := (1 + 1 / (3 : ℝ) ^ p) ^ (q / p) + (2 : ℝ) ^ (q / p)
  have hS : 0 < S := by positivity
  set B : ℝ := 1 / ((2 : ℝ) ^ p - 1)
  have hB : 0 < B := one_div_pos.mpr hden
  rw [scaledMixedNorm_cauchyToeplitz_two_eq hp0 hq, bozkurtLowerRhs_def]
  change (2 : ℝ) ^ (1 - 1 / q) * S ^ (1 / q) = 4 * B ^ (1 / p) ↔
    (2 : ℝ) ^ (-p) * S ^ p = (2 : ℝ) ^ (p * q) * B ^ q
  have hlhs_pow : ((2 : ℝ) ^ (1 - 1 / q) * S ^ (1 / q)) ^ (p * q) =
      (2 : ℝ) ^ (p * q) * ((2 : ℝ) ^ (-p) * S ^ p) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hS.le,
      show (1 - 1 / q) * (p * q) = p * q + -p by field_simp [hq.ne']; ring,
      show 1 / q * (p * q) = p by field_simp [hq.ne'],
      Real.rpow_add zero_lt_two, mul_assoc]
  have hrhs_pow : (4 * B ^ (1 / p)) ^ (p * q) =
      (2 : ℝ) ^ (p * q) * ((2 : ℝ) ^ (p * q) * B ^ q) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [Real.mul_rpow (by norm_num) (by positivity), h4,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hB.le,
      show (2 : ℝ) * (p * q) = p * q + p * q by ring,
      show 1 / p * (p * q) = q by field_simp [hp0.ne'],
      Real.rpow_add zero_lt_two, mul_assoc]
  have hpow_iff : (2 : ℝ) ^ (1 - 1 / q) * S ^ (1 / q) = 4 * B ^ (1 / p) ↔
      ((2 : ℝ) ^ (1 - 1 / q) * S ^ (1 / q)) ^ (p * q) = (4 * B ^ (1 / p)) ^ (p * q) := by
    constructor
    · intro h
      rw [h]
    · intro h
      have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / (p * q))) h
      have hl_nn : 0 ≤ (2 : ℝ) ^ (1 - 1 / q) * S ^ (1 / q) := by positivity
      have hr_nn : 0 ≤ 4 * B ^ (1 / p) := by positivity
      rwa [← Real.rpow_mul hl_nn, ← Real.rpow_mul hr_nn, mul_one_div_cancel hpq.ne',
        Real.rpow_one, Real.rpow_one] at h1
  rw [hpow_iff, hlhs_pow, hrhs_pow,
    mul_right_inj' (Real.rpow_pos_of_pos zero_lt_two (p * q)).ne']

/-- For $1 < p < \delta$, there exists a unique positive real $q = \delta_p$ solving
$2^{-p} ((1 + 3^{-p})^{q/p} + 2^{q/p})^p = 2^{pq} (1 / (2^p - 1))^q$. -/
theorem existsUnique_criticalDeltaSub {p : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) :
    ∃! q : ℝ, 0 < q ∧
      (2 : ℝ) ^ (-p) * (((1 + 1 / (3 : ℝ) ^ p) ^ (q / p) + (2 : ℝ) ^ (q / p)) ^ p) =
        (2 : ℝ) ^ (p * q) * (1 / ((2 : ℝ) ^ p - 1)) ^ q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hlt_p := scaledMixedNorm_two_self_lt_bozkurtLowerRhs hp1.le hpd
  have hlt_top := bozkurtLowerRhs_lt_scaledMixedNorm_two_top hp1
  have htend := tendsto_scaledMixedNorm_cauchyToeplitz_atTop_right (by omega : 1 ≤ 2) hp1.le
  have hev := (htend.eventually (lt_mem_nhds hlt_top)).and (Filter.eventually_ge_atTop (p + 1))
  obtain ⟨Q, hQ_gt, hQ_ge⟩ := hev.exists
  have hpQ : p ≤ Q := by linarith
  have hcont : ContinuousOn
      (fun q : ℝ ↦ scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 2))
      (Set.Icc p Q) :=
    (continuousOn_scaledMixedNorm_cauchyToeplitz_right (by omega : 1 ≤ 2) hp1.le).mono
      fun q hq ↦ lt_of_lt_of_le hp0 hq.1
  have hmem : bozkurtLowerRhs p ∈ Set.Icc
      (scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz 2))
      (scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal Q) (cauchyToeplitz 2)) :=
    ⟨hlt_p.le, hQ_gt.le⟩
  obtain ⟨q₀, hq₀_Icc, hq₀_eq⟩ := intermediate_value_Icc hpQ hcont hmem
  dsimp only at hq₀_eq
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hp0 hq₀_Icc.1
  refine ⟨q₀, ⟨hq₀_pos, (scaledMixedNorm_two_eq_bozkurtLowerRhs_iff hp1.le hq₀_pos).mp hq₀_eq⟩,
    fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  have hy_norm : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal y) (cauchyToeplitz 2) =
      bozkurtLowerRhs p :=
    (scaledMixedNorm_two_eq_bozkurtLowerRhs_iff hp1.le hy_pos).mpr hy_eq
  rcases lt_trichotomy y q₀ with hlt | rfl | hgt
  · linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp1.le hy_pos hlt]
  · rfl
  · linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp1.le hq₀_pos hgt]

/-- The critical exponent $\delta_p > p$ for $1 < p < \delta$ where
$2^{-1/\delta_p} \|T_2\|_{p,\delta_p} = 4 (1 / (2^p - 1))^{1/p}$, totalized to $0$ outside
$(1, \delta)$. -/
noncomputable def criticalDeltaSub (p : ℝ) : ℝ :=
  if h : 1 < p ∧ p < criticalDelta then (existsUnique_criticalDeltaSub h.1 h.2).choose else 0

/-- Definitional unfolding of `criticalDeltaSub`. -/
theorem criticalDeltaSub_def (p : ℝ) :
    criticalDeltaSub p =
      if h : 1 < p ∧ p < criticalDelta then (existsUnique_criticalDeltaSub h.1 h.2).choose
      else 0 := by
  rfl

/-- For $1 < p < \delta$, the critical exponent $\delta_p$ is strictly positive. -/
theorem criticalDeltaSub_pos {p : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) :
    0 < criticalDeltaSub p := by
  rw [criticalDeltaSub_def]
  split_ifs with h
  · exact (existsUnique_criticalDeltaSub h.1 h.2).choose_spec.1.1
  · exact absurd ⟨hp1, hpd⟩ h

/-- Defining equation for $\delta_p$: for $1 < p < \delta$, $q = \delta_p$ satisfies
$2^{-p} ((1 + 3^{-p})^{q/p} + 2^{q/p})^p = 2^{pq} (1 / (2^p - 1))^q$. -/
theorem criticalDeltaSub_spec {p : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) :
    (2 : ℝ) ^ (-p) * (((1 + 1 / (3 : ℝ) ^ p) ^ (criticalDeltaSub p / p) +
        (2 : ℝ) ^ (criticalDeltaSub p / p)) ^ p) =
      (2 : ℝ) ^ (p * criticalDeltaSub p) * (1 / ((2 : ℝ) ^ p - 1)) ^ criticalDeltaSub p := by
  rw [criticalDeltaSub_def]
  split_ifs with h
  · exact (existsUnique_criticalDeltaSub h.1 h.2).choose_spec.1.2
  · exact absurd ⟨hp1, hpd⟩ h

/-- At $q = \delta_p$ ($1 < p < \delta$), the normalized mixed norm $2^{-1/q} \|T_2\|_{p,q}$ equals
Bozkurt's lower-bound expression $4 (1 / (2^p - 1))^{1/p}$. -/
theorem scaledMixedNorm_two_criticalDeltaSub {p : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal (criticalDeltaSub p)) (cauchyToeplitz 2) =
      bozkurtLowerRhs p :=
  (scaledMixedNorm_two_eq_bozkurtLowerRhs_iff hp1.le (criticalDeltaSub_pos hp1 hpd)).mpr
    (criticalDeltaSub_spec hp1 hpd)

/-- Uniqueness of $\delta_p$ among all positive real solutions $q > 0$ of the defining equation for
$1 < p < \delta$. -/
theorem criticalDeltaSub_unique {p q : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) (hq : 0 < q)
    (heq : (2 : ℝ) ^ (-p) * (((1 + 1 / (3 : ℝ) ^ p) ^ (q / p) + (2 : ℝ) ^ (q / p)) ^ p) =
      (2 : ℝ) ^ (p * q) * (1 / ((2 : ℝ) ^ p - 1)) ^ q) :
    q = criticalDeltaSub p := by
  rw [criticalDeltaSub_def]
  split_ifs with h
  · exact (existsUnique_criticalDeltaSub h.1 h.2).choose_spec.2 q ⟨hq, heq⟩
  · exact absurd ⟨hp1, hpd⟩ h

/-- For $1 < p < \delta$, the critical exponent $\delta_p$ strictly exceeds $p$. -/
theorem lt_criticalDeltaSub {p : ℝ} (hp1 : 1 < p) (hpd : p < criticalDelta) :
    p < criticalDeltaSub p := by
  by_contra hle
  have hle' : criticalDeltaSub p ≤ p := not_lt.mp hle
  have hlt_p := scaledMixedNorm_two_self_lt_bozkurtLowerRhs hp1.le hpd
  have heq := scaledMixedNorm_two_criticalDeltaSub hp1 hpd
  rcases eq_or_lt_of_le hle' with h_eq | h_lt
  · rw [h_eq] at heq
    exact hlt_p.ne heq
  · have hmono := scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp1.le
      (criticalDeltaSub_pos hp1 hpd) h_lt
    linarith

/-! ### 3. Boundary evaluation at $(n, p, q) = (2, 1, \infty)$ -/

/-- At $(n, p, q) = (2, 1, \infty)$, the normalized mixed norm $2^{-1/\infty} \|T_2\|_{1,\infty}$
equals $4$. -/
theorem scaledMixedNorm_cauchyToeplitz_two_one_top :
    scaledMixedNorm 1 ⊤ (cauchyToeplitz 2) = 4 := by
  rw [← ENNReal.ofReal_one, scaledMixedNorm_cauchyToeplitz_two_top zero_lt_one]
  norm_num

/-- At $(n, p, q) = (2, 1, \infty)$, Bozkurt's lower bound holds (with equality $4 = 4$). -/
theorem bozkurtLowerRhs_le_scaledMixedNorm_two_one_top :
    bozkurtLowerRhs (1 : ℝ≥0∞).toReal ≤ scaledMixedNorm 1 ⊤ (cauchyToeplitz 2) := by
  rw [ENNReal.toReal_one, bozkurtLowerRhs_one, scaledMixedNorm_cauchyToeplitz_two_one_top]

/-- At $(n, p, q) = (2, 1, \infty)$, the strict opposite inequality
$2^{-1/\infty} \|T_2\|_{1,\infty} < 4 (1 / (2^1 - 1))^1$ does not hold. -/
theorem not_scaledMixedNorm_two_one_top_lt_bozkurtLowerRhs :
    ¬ (scaledMixedNorm 1 ⊤ (cauchyToeplitz 2) < bozkurtLowerRhs (1 : ℝ≥0∞).toReal) :=
  not_lt.mpr bozkurtLowerRhs_le_scaledMixedNorm_two_one_top

/-! ### 4. Complete classification of Bozkurt's lower inequality -/

private lemma bozkurtLowerRhs_lt_scaledMixedNorm_of_three_le {n : ℕ} (hn3 : 3 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) {q : ℝ} (hpq : p < q) :
    bozkurtLowerRhs p <
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h3 := bozkurtLowerRhs_lt_scaledLpNorm_cauchyToeplitz_three hp
  have h3n := (two_le_scaledLpNorm_cauchyToeplitz_and_le (by omega : 1 ≤ 3) hn3 hp).2
  have hself : (n : ℝ) ^ (-(1 / p)) * matrixLpNorm (ENNReal.ofReal p) (cauchyToeplitz n) =
      scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal p) (cauchyToeplitz n) := by
    rw [scaledMixedNorm_ofReal_right _ hp0, matrixMixedNorm_self_eq_matrixLpNorm hp_ne]
  have hmono := scaledMixedNorm_cauchyToeplitz_strictMono_right (by omega : 2 ≤ n) hp hp0 hpq
  linarith

/-- Complete characterization of $4 (1 / (2^p - 1))^{1/p} \le n^{-1/q} \|T_n\|_{p,q}$ for all
$n \ge 1$ and finite exponents $1 \le p < q < \infty$. -/
theorem bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) :
    bozkurtLowerRhs p ≤
        scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) ↔
      (3 ≤ n ∨ (n = 2 ∧ (criticalDelta ≤ p ∨
        (1 < p ∧ p < criticalDelta ∧ criticalDeltaSub p ≤ q)))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := hp0.trans hpq
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have h1 : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 1) = 2 :=
      scaledMixedNorm_cauchyToeplitz_one (ENNReal.one_le_ofReal.mpr hp)
        (ENNReal.one_le_ofReal.mpr (hp.trans hpq.le))
    have hlt : scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 1) <
        bozkurtLowerRhs p := h1.symm ▸ two_lt_bozkurtLowerRhs hp0
    exact ⟨fun hle ↦ absurd hle hlt.not_ge, fun h ↦ by omega⟩
  · have hnot3 : ¬ (3 ≤ (2 : ℕ)) := by omega
    simp only [hnot3, false_or, true_and]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · have hlt_top := scaledMixedNorm_cauchyToeplitz_lt_top_right le_rfl le_rfl hq0
      rw [ENNReal.ofReal_one, scaledMixedNorm_cauchyToeplitz_two_one_top,
        ← bozkurtLowerRhs_one] at hlt_top
      rw [ENNReal.ofReal_one]
      refine ⟨fun hle ↦ absurd hle hlt_top.not_ge, fun h ↦ ?_⟩
      rcases h with hdel | ⟨h11, _, _⟩ <;> linarith [one_lt_criticalDelta]
    · rcases le_or_gt criticalDelta p with hdel | hpd
      · have hself := (bozkurtLowerRhs_le_scaledMixedNorm_two_self_iff hp).mpr hdel
        have hmono := scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp hp0 hpq
        exact ⟨fun _ ↦ Or.inl hdel, fun _ ↦ hself.trans hmono.le⟩
      · rw [← scaledMixedNorm_two_criticalDeltaSub hp1 hpd]
        have hmono_iff :
            scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal (criticalDeltaSub p))
                (cauchyToeplitz 2) ≤
              scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz 2) ↔
            criticalDeltaSub p ≤ q := by
          refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
          · by_contra hgt
            linarith [scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp hq0
              (not_le.mp hgt)]
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact (scaledMixedNorm_cauchyToeplitz_strictMono_right le_rfl hp
                (criticalDeltaSub_pos hp1 hpd) hlt).le
        rw [hmono_iff]
        exact ⟨fun hq_ge ↦ Or.inr ⟨hp1, hpd, hq_ge⟩,
          fun h ↦ h.elim (fun hge ↦ absurd hge hpd.not_ge) fun ⟨_, _, hq_ge⟩ ↦ hq_ge⟩
  · have hn3' : 3 ≤ n := by omega
    exact ⟨fun _ ↦ Or.inl hn3',
      fun _ ↦ (bozkurtLowerRhs_lt_scaledMixedNorm_of_three_le hn3' hp hpq).le⟩

/-- Complete characterization of the strict opposite inequality
$n^{-1/q} \|T_n\|_{p,q} < 4 (1 / (2^p - 1))^{1/p}$ for all $n \ge 1$ and finite exponents
$1 \le p < q < \infty$. -/
theorem scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) :
    scaledMixedNorm (ENNReal.ofReal p) (ENNReal.ofReal q) (cauchyToeplitz n) <
        bozkurtLowerRhs p ↔
      (n = 1 ∨ (n = 2 ∧ (p = 1 ∨ (1 < p ∧ p < criticalDelta ∧ q < criticalDeltaSub p)))) := by
  rw [← not_le, bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff hn hp hpq]
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · omega
  · refine ⟨fun hnot ↦ Or.inr ⟨rfl, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hp with rfl | hp1
      · exact Or.inl rfl
      · rcases le_or_gt criticalDelta p with hdel | hpd
        · exact absurd (Or.inr ⟨rfl, Or.inl hdel⟩) hnot
        · exact Or.inr ⟨hp1, hpd, not_le.mp fun hq_ge ↦
            hnot (Or.inr ⟨rfl, Or.inr ⟨hp1, hpd, hq_ge⟩⟩)⟩
    · rintro (h1 | ⟨_, rfl | ⟨hp1, hpd, hq_lt⟩⟩)
      · omega
      · rintro (h3 | ⟨_, hdel | ⟨h11, _, _⟩⟩) <;> first | omega | linarith [one_lt_criticalDelta]
      · rintro (h3 | ⟨_, hdel | ⟨_, _, hq_ge⟩⟩) <;> first | omega | linarith
  · exact ⟨fun hnot ↦ absurd (Or.inl (by omega : 3 ≤ n)) hnot, fun h ↦ by omega⟩

/-- Sharp extended-exponent characterization of
$4 (1 / (2^p - 1))^{1/p} \le n^{-1/q} \|T_n\|_{p,q}$ for all $n \ge 1$ and
$1 \le p < q \le \infty$, accounting for the equality $2^{-1/\infty} \|T_2\|_{1,\infty} = 4$ at
$(n, p, q) = (2, 1, \infty)$. -/
theorem bozkurtLowerRhs_le_scaledMixedNorm_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) :
    bozkurtLowerRhs p.toReal ≤ scaledMixedNorm p q (cauchyToeplitz n) ↔
      (3 ≤ n ∨ (n = 2 ∧ (criticalDelta ≤ p.toReal ∨
        (1 < p.toReal ∧ p.toReal < criticalDelta ∧
          ENNReal.ofReal (criticalDeltaSub p.toReal) ≤ q) ∨
        (p = 1 ∧ q = ⊤)))) := by
  have hp_top : p ≠ ⊤ := ne_top_of_lt hpq
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · rcases lt_trichotomy n 2 with hn1 | rfl | hn3
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      have h1 : scaledMixedNorm p ⊤ (cauchyToeplitz 1) = 2 :=
        scaledMixedNorm_cauchyToeplitz_one hp le_top
      have hlt : scaledMixedNorm p ⊤ (cauchyToeplitz 1) < bozkurtLowerRhs p.toReal :=
        h1.symm ▸ two_lt_bozkurtLowerRhs (lt_of_lt_of_le zero_lt_one hp_real)
      exact ⟨fun hle ↦ absurd hle hlt.not_ge, fun h ↦ by omega⟩
    · have hle_all : bozkurtLowerRhs p.toReal ≤ scaledMixedNorm p ⊤ (cauchyToeplitz 2) := by
        rcases eq_or_lt_of_le hp_real with hp1_eq | hp1_lt
        · have hp1 : p = 1 := by rw [← hp_ofReal, ← hp1_eq, ENNReal.ofReal_one]
          subst hp1
          exact bozkurtLowerRhs_le_scaledMixedNorm_two_one_top
        · have hlt := bozkurtLowerRhs_lt_scaledMixedNorm_two_top hp1_lt
          rw [hp_ofReal] at hlt
          exact hlt.le
      refine ⟨fun _ ↦ Or.inr ⟨rfl, ?_⟩, fun _ ↦ hle_all⟩
      rcases eq_or_lt_of_le hp_real with hp1_eq | hp1_lt
      · exact Or.inr (Or.inr ⟨by rw [← hp_ofReal, ← hp1_eq, ENNReal.ofReal_one], rfl⟩)
      · exact (le_or_gt criticalDelta p.toReal).elim Or.inl
          fun hpd ↦ Or.inr (Or.inl ⟨hp1_lt, hpd, le_top⟩)
    · have hn3' : 3 ≤ n := by omega
      have hfin := bozkurtLowerRhs_lt_scaledMixedNorm_of_three_le hn3' hp_real
        (lt_add_one p.toReal)
      have htop := scaledMixedNorm_cauchyToeplitz_lt_top_right (by omega : 2 ≤ n) hp_real
        (by linarith : 0 < p.toReal + 1)
      rw [hp_ofReal] at hfin htop
      exact ⟨fun _ ↦ Or.inl hn3', fun _ ↦ (hfin.trans htop).le⟩
  · have hq_ofReal : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
    have hpq_real : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).mpr hpq
    have hiff := bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff (n := n) hn hp_real hpq_real
    rw [hp_ofReal, hq_ofReal] at hiff
    rw [hiff]
    constructor
    · rintro (hn3 | ⟨rfl, hdel | ⟨hp1, hpd, hq_ge⟩⟩)
      · exact Or.inl hn3
      · exact Or.inr ⟨rfl, Or.inl hdel⟩
      · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨hp1, hpd,
          hq_ofReal ▸ ENNReal.ofReal_le_ofReal hq_ge⟩)⟩
    · rintro (hn3 | ⟨rfl, hdel | ⟨hp1, hpd, hq_ge⟩ | ⟨_, hqt⟩⟩)
      · exact Or.inl hn3
      · exact Or.inr ⟨rfl, Or.inl hdel⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨hp1, hpd,
          (ENNReal.ofReal_le_iff_le_toReal hq_top).mp hq_ge⟩⟩
      · exact absurd hqt hq_top

/-- Sharp extended-exponent characterization of the strict opposite inequality
$n^{-1/q} \|T_n\|_{p,q} < 4 (1 / (2^p - 1))^{1/p}$ for all $n \ge 1$ and
$1 \le p < q \le \infty$. -/
theorem scaledMixedNorm_lt_bozkurtLowerRhs_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) :
    scaledMixedNorm p q (cauchyToeplitz n) < bozkurtLowerRhs p.toReal ↔
      (n = 1 ∨ (n = 2 ∧ ((p = 1 ∧ q ≠ ⊤) ∨
        (1 < p.toReal ∧ p.toReal < criticalDelta ∧
          q < ENNReal.ofReal (criticalDeltaSub p.toReal))))) := by
  have hp_top : p ≠ ⊤ := ne_top_of_lt hpq
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  rw [← not_le, bozkurtLowerRhs_le_scaledMixedNorm_iff hn hp hpq]
  rcases lt_trichotomy n 2 with hn1 | rfl | hn3
  · omega
  · refine ⟨fun hnot ↦ Or.inr ⟨rfl, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le hp_real with hp1_eq | hp1_lt
      · have hp1 : p = 1 := by rw [← hp_ofReal, ← hp1_eq, ENNReal.ofReal_one]
        exact Or.inl ⟨hp1, fun hqt ↦ hnot (Or.inr ⟨rfl, Or.inr (Or.inr ⟨hp1, hqt⟩)⟩)⟩
      · rcases le_or_gt criticalDelta p.toReal with hdel | hpd
        · exact absurd (Or.inr ⟨rfl, Or.inl hdel⟩) hnot
        · exact Or.inr ⟨hp1_lt, hpd, not_le.mp fun hq_ge ↦
            hnot (Or.inr ⟨rfl, Or.inr (Or.inl ⟨hp1_lt, hpd, hq_ge⟩)⟩)⟩
    · rintro (h1 | ⟨_, ⟨rfl, hqt⟩ | ⟨hp1_lt, hpd, hq_lt⟩⟩)
      · omega
      · rintro (h3 | ⟨_, hdel | ⟨h11, _, _⟩ | ⟨_, hqt'⟩⟩)
        · omega
        · rw [ENNReal.toReal_one] at hdel; linarith [one_lt_criticalDelta]
        · rw [ENNReal.toReal_one] at h11; exact lt_irrefl 1 h11
        · exact hqt hqt'
      · rintro (h3 | ⟨_, hdel | ⟨_, _, hq_ge⟩ | ⟨rfl, _⟩⟩)
        · omega
        · linarith
        · exact not_le_of_gt hq_lt hq_ge
        · rw [ENNReal.toReal_one] at hp1_lt; exact lt_irrefl 1 hp1_lt
  · exact ⟨fun hnot ↦ absurd (Or.inl (by omega : 3 ≤ n)) hnot, fun h ↦ by omega⟩

/-- Disproof of the lower-bound half of Bozkurt's conjecture (`bozkurtConjectureLower`), witnessed
for example at $(n, p, q) = (2, 1, 2)$. -/
theorem not_bozkurtConjectureLower : ¬ bozkurtConjectureLower := by
  intro h
  have hle := bozkurtConjectureLower_iff.mp h 2 (by omega) 1 2 le_rfl ENNReal.one_lt_two
  have hlt : scaledMixedNorm 1 2 (cauchyToeplitz 2) < bozkurtLowerRhs (1 : ℝ≥0∞).toReal :=
    (scaledMixedNorm_lt_bozkurtLowerRhs_iff (by omega : 1 ≤ 2) le_rfl ENNReal.one_lt_two).mpr
      (Or.inr ⟨rfl, Or.inl ⟨rfl, ENNReal.ofNat_ne_top⟩⟩)
  exact hlt.not_ge hle

end Papers.arxiv_2501_17566
