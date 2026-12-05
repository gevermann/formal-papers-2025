module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "An Unexpected
   Connection Between the Discrete Zeta Function and the Erdos-Straus Conjecture Under Mballa's
   Conjecture", arXiv:2505.08716, https://arxiv.org/abs/2505.08716. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.RealZeta.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Papers.arxiv_2505_08716.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Decomposition and Convergence of the Discrete Zeta Series $\zeta_M(s)$

This module formalizes Sections 3, 4, and 5 of Philemon Urbain Mballa, *"An Unexpected Connection
Between the Discrete Zeta Function and the Erdős–Straus Conjecture Under Mballa's Conjecture"*
(`arXiv:2505.08716v1`).

Under `MballaConjecture`, for each integer $s > 1$ and each natural number $n \ge 2$, the power
$n^s \ge 4$ admits positive integer denominators $(x_n(s), y_n(s), z_n(s))$ satisfying
$$\frac{4}{n^s} = \frac{1}{x_n(s)} + \frac{1}{y_n(s)} + \frac{1}{z_n(s)}.$$
Summing over $n \ge 2$ defines the discrete zeta-type series $\zeta_M(s)$. We formalize both
convergence proofs given in Section 4 — Method 1 (direct termwise identity with $4 / n^s$) and
Method 2 (the Proposition on linearity of convergent series together with comparison bounds
$\frac{1}{x_n(s)} < \frac{4}{n^s}$ and $\left|\frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right| <
\frac{8}{n^s}$) — and establish the functional identity $\zeta_M(s) = 4(\zeta(s) - 1)$ along with
its specialization to odd integers $s = 2k + 1$ ($k \ge 1$). We also prove that every bound,
convergence claim, and series evaluation holds universally for arbitrary sequences of Mballa
parameters, independent of witness choice.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.08716».summable_four_div_add_two_pow`,
  `Papers.«arxiv-2505.08716».tsum_four_div_add_two_pow`: summability of $\sum_{n=2}^{\infty} 4/n^s$
  for integer $s > 1$ and evaluation to $4(\zeta(s) - 1)$.
- `Papers.«arxiv-2505.08716».zetaX`, `Papers.«arxiv-2505.08716».zetaT`,
  `Papers.«arxiv-2505.08716».zetaQ`, `Papers.«arxiv-2505.08716».zetaY`,
  `Papers.«arxiv-2505.08716».zetaZ`, `Papers.«arxiv-2505.08716».zetaM`: canonical Mballa
  decomposition sequences for $4 / n^s$ and the discrete series $\zeta_M(s)$ under
  `MballaConjecture`.
- `Papers.«arxiv-2505.08716».summable_mballa_series_direct`,
  `Papers.«arxiv-2505.08716».summable_zetaM_terms_direct`: Method 1 convergence via direct termwise
  equivalence with $4 / n^s$.
- `Papers.«arxiv-2505.08716».series_linearity`: Proposition (Linearity of Series) for sequentially
  convergent series over any topological field.
- `Papers.«arxiv-2505.08716».one_div_x_lt_four_div_pow`,
  `Papers.«arxiv-2505.08716».summable_one_div_mballa_x`,
  `Papers.«arxiv-2505.08716».summable_one_div_zetaX`: inequality $\frac{1}{x_n(s)} < \frac{4}{n^s}$
  and comparison-test convergence of $\sum_{n=2}^{\infty} \frac{1}{x_n(s)}$.
- `Papers.«arxiv-2505.08716».abs_one_div_y_add_one_div_z_conjugate`,
  `Papers.«arxiv-2505.08716».abs_one_div_y_add_one_div_z_eq`,
  `Papers.«arxiv-2505.08716».abs_four_mul_sub_pow_div_le`,
  `Papers.«arxiv-2505.08716».abs_one_div_y_add_one_div_z_lt_eight_div_pow`,
  `Papers.«arxiv-2505.08716».summable_abs_one_div_y_add_one_div_z`,
  `Papers.«arxiv-2505.08716».summable_one_div_y_add_one_div_z`: conjugate-reciprocal identity,
  triangle-inequality bound $< 8 / n^s$, and absolute convergence of
  $\sum_{n=2}^{\infty} (\frac{1}{y_n(s)} + \frac{1}{z_n(s)})$.
- `Papers.«arxiv-2505.08716».summable_zetaM_terms_by_linearity`,
  `Papers.«arxiv-2505.08716».tendsto_partialSum_zetaM_by_linearity`,
  `Papers.«arxiv-2505.08716».mballa_tsum_eq_four_mul_riemannZetaReal_sub_one`,
  `Papers.«arxiv-2505.08716».zetaM_eq_four_mul_riemannZetaReal_sub_one`,
  `Papers.«arxiv-2505.08716».ofReal_zetaM_eq_four_mul_riemannZeta_sub_one`,
  `Papers.«arxiv-2505.08716».tendsto_partialSum_zetaM`,
  `Papers.«arxiv-2505.08716».four_mul_riemannZetaReal_odd_sub_one_eq_zetaM`: Method 2 conclusion,
  main identity $\zeta_M(s) = 4(\zeta(s) - 1)$, partial-sum convergence, and odd-integer identity
  $4(\zeta(2k + 1) - 1) = \zeta_M(2k + 1)$ for $k \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2505.08716v1`):
  - Lines 88–110 (Section 3): `zetaX`, `zetaT`, `zetaQ`, `zetaY`, `zetaZ`, `zetaM`,
    `isMballaSolution_zetaX`, `zeta_unit_fraction_eq`.
  - Lines 115–125 (Section 4.1, Method 1): `mballa_pow_term_eq`, `summable_mballa_series_direct`,
    `summable_zetaM_terms_direct`.
  - Lines 128–131 (Section 4.2, Proposition — Linearity of Series): `series_linearity`.
  - Lines 135–143 (`eq:1` and $\sum 1/x_n(s)$): `lt_floor_add_one_real`,
    `one_div_x_lt_four_div_pow`, `summable_one_div_mballa_x`, `summable_one_div_zetaX`.
  - Lines 145–174 ($\sum (1/y_n(s) + 1/z_n(s))$): `abs_one_div_y_add_one_div_z_conjugate`,
    `abs_one_div_y_add_one_div_z_eq`, `abs_four_mul_sub_pow_div_le`,
    `abs_one_div_y_add_one_div_z_lt_eight_div_pow`, `summable_abs_one_div_y_add_one_div_z`,
    `summable_one_div_y_add_one_div_z`, `summable_one_div_zetaY_add_one_div_zetaZ`.
  - Lines 176–195 (`eq:2` and odd zeta values): `summable_zetaM_terms_by_linearity`,
    `tendsto_partialSum_zetaM_by_linearity`, `mballa_tsum_eq_four_mul_riemannZetaReal_sub_one`,
    `zetaM_eq_four_mul_riemannZetaReal_sub_one`, `ofReal_zetaM_eq_four_mul_riemannZeta_sub_one`,
    `four_mul_riemannZetaReal_odd_sub_one_eq_zetaM`.
  - Lines 199–210 (Section 5, term-by-term partial-sum convergence): `tendsto_partialSum_zetaM`.

## Formalization notes

In Section 3 (`main.tex:94`), the lower bound on $x_n(s)$ is written $x_n(s) > \lfloor n^s / 4
\rfloor + 1$ instead of $x_n(s) \ge \lfloor n^s / 4 \rfloor + 1$ (`main.tex:137`); see
`not_exists_strict_mballa_two_sq` in `Defs.lean` and `Papers/arxiv-2505.08716/README.md`
(`## Formalization Notes`). Here `zetaX` uses the repaired non-strict lower bound
$(n^s) / 4 + 1 \le x_n(s)$ from `IsMballaSolution`.
-/

public section

open Filter

namespace Papers.arxiv_2505_08716

/-! ### 1. Shifted Riemann Zeta $p$-Series $\sum_{n=2}^{\infty} \frac{4}{n^s}$ -/

/-- For $n \ge 2$ and $s > 1$, the integer power $n^s$ satisfies $2 \le n^s$. -/
theorem two_le_pow {n s : ℕ} (hn : 2 ≤ n) (hs : 1 < s) : 2 ≤ n ^ s := by
  have h1 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have h2 : n ^ 2 ≤ n ^ s := Nat.pow_le_pow_right (by omega) hs
  omega

/-- For integer $s > 1$, the shifted $p$-series $\sum_{m=0}^{\infty} \frac{1}{(m + 2)^s}$
converges in $\mathbb{R}$. -/
theorem summable_one_div_add_two_pow {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_pow.mpr hs
  exact (summable_nat_add_iff 2).mpr hp

/-- For integer $s > 1$, the scaled shifted Riemann series $\sum_{m=0}^{\infty} \frac{4}{(m + 2)^s}$
converges in $\mathbb{R}$. -/
theorem summable_four_div_add_two_pow {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦ (4 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
  have h4 : (fun m : ℕ ↦ (4 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) =
      fun m : ℕ ↦ 4 * ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
    ext m
    ring
  rw [h4]
  exact (summable_one_div_add_two_pow hs).mul_left 4

/-- For integer $s > 1$, the scaled shifted Riemann series $\sum_{m=0}^{\infty} \frac{8}{(m + 2)^s}$
converges in $\mathbb{R}$. -/
theorem summable_eight_div_add_two_pow {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦ (8 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
  have h8 : (fun m : ℕ ↦ (8 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) =
      fun m : ℕ ↦ 8 * ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
    ext m
    ring
  rw [h8]
  exact (summable_one_div_add_two_pow hs).mul_left 8

/-- Evaluation $\sum_{n=2}^{\infty} \frac{1}{n^s} = \zeta(s) - 1$ for integer $s > 1$. -/
theorem tsum_one_div_add_two_pow {s : ℕ} (hs : 1 < s) :
    (∑' m : ℕ, (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) = RiemannZeta.riemannZetaReal s - 1 := by
  have hs_real : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hf : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_pow.mpr hs
  have hsplit : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ s) +
      (∑' m : ℕ, (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s :=
    hf.sum_add_tsum_nat_add 2
  have hzeta : RiemannZeta.riemannZetaReal s = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s := by
    rw [RiemannZeta.riemannZetaReal_eq_tsum hs_real]
    refine tsum_congr fun n ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, one_div]
  have hs0 : s ≠ 0 := by omega
  have hrange : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ s) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [zero_pow hs0]
  linarith

/-- Evaluation $\sum_{n=2}^{\infty} \frac{4}{n^s} = 4(\zeta(s) - 1)$ for integer $s > 1$. -/
theorem tsum_four_div_add_two_pow {s : ℕ} (hs : 1 < s) :
    (∑' m : ℕ, (4 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) = 4 * (RiemannZeta.riemannZetaReal s - 1) := by
  have hrew : (fun m : ℕ ↦ (4 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) =
      fun m : ℕ ↦ 4 * ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ s) := by
    ext m
    ring
  rw [hrew, (summable_one_div_add_two_pow hs).tsum_mul_left 4, tsum_one_div_add_two_pow hs]

/-! ### 2. Construction of $x_n(s), y_n(s), z_n(s)$ and $\zeta_M(s)$ (Section 3) -/

/-- First Mballa denominator $x_n(s) \in \mathbb{N}^*$ associated to $n^s$ ($n \ge 2$, $s > 1$)
under `MballaConjecture`. -/
noncomputable def zetaX (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  ((mballaConjecture_iff.mp hM) (n ^ s) (two_le_pow hn hs)).choose

/-- Scaling parameter $t_n(s) \in \mathbb{N}^*$ associated to $n^s$ ($n \ge 2$, $s > 1$) under
`MballaConjecture`. -/
noncomputable def zetaT (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  ((mballaConjecture_iff.mp hM) (n ^ s) (two_le_pow hn hs)).choose_spec.choose

/-- Square-root parameter $q_n(s) \in \mathbb{N}$ associated to $n^s$ ($n \ge 2$, $s > 1$) under
`MballaConjecture`. -/
noncomputable def zetaQ (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  ((mballaConjecture_iff.mp hM) (n ^ s) (two_le_pow hn hs)).choose_spec.choose_spec.choose

/-- Specification of the chosen parameters `(zetaX, zetaT, zetaQ)` for $n^s$. -/
theorem isMballaSolution_zetaX (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) {n : ℕ}
    (hn : 2 ≤ n) :
    IsMballaSolution (n ^ s) (zetaX hM s hs n hn) (zetaT hM s hs n hn) (zetaQ hM s hs n hn) :=
  ((mballaConjecture_iff.mp hM) (n ^ s) (two_le_pow hn hs)).choose_spec.choose_spec.choose_spec

/-- Second denominator $y_n(s) = t_n(s)(4 x_n(s) - n^s) - q_n(s)$ for $n^s$ under
`MballaConjecture`. -/
noncomputable def zetaY (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  mballaY (n ^ s) (zetaX hM s hs n hn) (zetaT hM s hs n hn) (zetaQ hM s hs n hn)

theorem zetaY_def (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) :
    zetaY hM s hs n hn =
      mballaY (n ^ s) (zetaX hM s hs n hn) (zetaT hM s hs n hn) (zetaQ hM s hs n hn) := by
  rfl

/-- Third denominator $z_n(s) = t_n(s)(4 x_n(s) - n^s) + q_n(s)$ for $n^s$ under
`MballaConjecture`. -/
noncomputable def zetaZ (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  mballaZ (n ^ s) (zetaX hM s hs n hn) (zetaT hM s hs n hn) (zetaQ hM s hs n hn)

theorem zetaZ_def (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) (n : ℕ) (hn : 2 ≤ n) :
    zetaZ hM s hs n hn =
      mballaZ (n ^ s) (zetaX hM s hs n hn) (zetaT hM s hs n hn) (zetaQ hM s hs n hn) := by
  rfl

/-- Positivity $1 \le x_n(s), y_n(s), z_n(s)$ and lower bound
$x_n(s) \ge \lfloor n^s / 4 \rfloor + 1$. -/
theorem zeta_denominators_pos (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) :
    (n ^ s) / 4 + 1 ≤ zetaX hM s hs n hn ∧
      1 ≤ zetaX hM s hs n hn ∧ 1 ≤ zetaY hM s hs n hn ∧ 1 ≤ zetaZ hM s hs n hn := by
  have hsol := isMballaSolution_zetaX hM hs hn
  have hns1 : 1 ≤ n ^ s := by have := two_le_pow hn hs; omega
  exact ⟨hsol.div_four_add_one_le, hsol.one_le_x, hsol.one_le_mballaY hns1,
    hsol.one_le_mballaZ hns1⟩

/-- Pointwise unit-fraction decomposition
$\frac{4}{n^s} = \frac{1}{x_n(s)} + \frac{1}{y_n(s)} + \frac{1}{z_n(s)}$ in $\mathbb{R}$. -/
theorem zeta_unit_fraction_eq (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) / (n : ℝ) ^ s =
      1 / zetaX hM s hs n hn + 1 / zetaY hM s hs n hn + 1 / zetaZ hM s hs n hn := by
  have hsol := isMballaSolution_zetaX hM hs hn
  have heq := hsol.four_div_eq_unit_fractions (K := ℝ) (two_le_pow hn hs)
  rw [zetaY_def, zetaZ_def]
  simpa [Nat.cast_pow] using heq

/-- The discrete Mballa zeta series
$$\zeta_M(s) :=
  \sum_{n=2}^{\infty} \left(\frac{1}{x_n(s)} + \frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right)$$
defined for integers $s > 1$ under `MballaConjecture`. -/
noncomputable def zetaM (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) : ℝ :=
  ∑' m : ℕ,
    ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
      (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
      (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))

theorem zetaM_def (hM : MballaConjecture) (s : ℕ) (hs : 1 < s) :
    zetaM hM s hs =
      ∑' m : ℕ,
        ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)) := by
  rfl

/-! ### 3. Method 1: Convergence by Direct Pointwise Equivalence (Section 4.1) -/

/-- General pointwise equality with $\frac{4}{n^s}$ for any Mballa parameters $(x, t, q)$ of
$n^s$. -/
theorem mballa_pow_term_eq {n s x t q : ℕ} (hn : 2 ≤ n) (hs : 1 < s)
    (h : IsMballaSolution (n ^ s) x t q) :
    (1 : ℝ) / x + 1 / mballaY (n ^ s) x t q + 1 / mballaZ (n ^ s) x t q =
      4 / (n : ℝ) ^ s := by
  have heq := h.four_div_eq_unit_fractions (K := ℝ) (two_le_pow hn hs)
  simpa [Nat.cast_pow] using heq.symm

/-- Method 1 (Direct Equivalence): for any sequences $x, t, q : \mathbb{N} \to \mathbb{N}$
providing Mballa decompositions of $n^s$ for all $n \ge 2$ ($s > 1$), the series
$\sum_{n=2}^{\infty} \left(\frac{1}{x_n} + \frac{1}{y_n} + \frac{1}{z_n}\right)$ converges by
termwise equality with $\sum_{n=2}^{\infty} \frac{4}{n^s}$. -/
theorem summable_mballa_series_direct {s : ℕ} (hs : 1 < s) {x t q : ℕ → ℕ}
    (hsol : ∀ n : ℕ, 2 ≤ n → IsMballaSolution (n ^ s) (x n) (t n) (q n)) :
    Summable (fun m : ℕ ↦
      (1 : ℝ) / x (m + 2) +
        1 / mballaY ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2)) +
        1 / mballaZ ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2))) := by
  refine (summable_four_div_add_two_pow hs).congr fun m ↦ ?_
  exact (mballa_pow_term_eq (Nat.le_add_left 2 m) hs (hsol (m + 2) (Nat.le_add_left 2 m))).symm

/-- Method 1 specialization: the defining series of `zetaM hM s hs` is summable. -/
theorem summable_zetaM_terms_direct (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦
      (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)) := by
  refine (summable_four_div_add_two_pow hs).congr fun m ↦ ?_
  exact zeta_unit_fraction_eq hM hs (Nat.le_add_left 2 m)

/-! ### 4. Method 2: Linearity of Series and Comparison Bounds (Section 4.2) -/

/-- **Proposition (Linearity of Series)**: for two sequences $u, v : \mathbb{N} \to K$ with
values in a topological field $K$ and any scalar $\lambda \in K$, if the partial sums of
$\sum u_n$ and $\sum v_n$ converge sequentially to $l_u$ and $l_v$, then the partial sums of
$\sum (u_n + \lambda v_n)$ converge sequentially to $l_u + \lambda l_v$ (covering conditionally
convergent as well as absolutely convergent series). -/
theorem series_linearity {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {u v : ℕ → K} {lu lv : K} (c : K)
    (hu : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, u n) atTop (nhds lu))
    (hv : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, v n) atTop (nhds lv)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (u n + c * v n)) atTop (nhds (lu + c * lv)) := by
  have hsum : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (u n + c * v n)) =
      fun N : ℕ ↦ (∑ n ∈ Finset.range N, u n) + c * (∑ n ∈ Finset.range N, v n) := by
    ext N
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  exact hu.add (hv.const_mul c)

/-- For every real number $a \in \mathbb{R}$, $\lfloor a \rfloor + 1 > a$. -/
theorem lt_floor_add_one_real (a : ℝ) : a < (⌊a⌋ : ℝ) + 1 :=
  Int.lt_floor_add_one a

/-- Comparison inequality (`eq:1` in `main.tex:139-141`): if $(x, t, q)$ is an Mballa solution for
$n^s$ with $n \ge 2$, then $x > \frac{n^s}{4}$ and $0 < \frac{1}{x} < \frac{4}{n^s}$. -/
theorem one_div_x_lt_four_div_pow {n s x t q : ℕ} (hn : 2 ≤ n)
    (h : IsMballaSolution (n ^ s) x t q) :
    (n : ℝ) ^ s / 4 < x ∧ 0 < (1 : ℝ) / x ∧ (1 : ℝ) / x < 4 / (n : ℝ) ^ s := by
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := by
    have : 0 < n := by omega
    positivity
  have hx1 : 1 ≤ x := h.one_le_x
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlt_nat : n ^ s < 4 * x := h.lt_four_mul
  have hlt_real : (n : ℝ) ^ s < 4 * (x : ℝ) := by exact_mod_cast hlt_nat
  have hdiv : (n : ℝ) ^ s / 4 < x := by linarith
  refine ⟨hdiv, by positivity, ?_⟩
  rw [div_lt_div_iff₀ hx_pos hns_pos]
  linarith

/-- Convergence of $\sum_{n=2}^{\infty} \frac{1}{x_n(s)}$ by comparison with $\frac{4}{n^s}$ for
any sequence of Mballa parameters $(x_n, t_n, q_n)$ ($s > 1$). -/
theorem summable_one_div_mballa_x {s : ℕ} (hs : 1 < s) {x t q : ℕ → ℕ}
    (hsol : ∀ n : ℕ, 2 ≤ n → IsMballaSolution (n ^ s) (x n) (t n) (q n)) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / x (m + 2)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_four_div_add_two_pow hs)
  exact (one_div_x_lt_four_div_pow (Nat.le_add_left 2 m)
    (hsol (m + 2) (Nat.le_add_left 2 m))).2.2.le

/-- Specialization of $\sum_{n=2}^{\infty} \frac{1}{x_n(s)}$ summability to `zetaX`. -/
theorem summable_one_div_zetaX (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_four_div_add_two_pow hs)
  exact (one_div_x_lt_four_div_pow (Nat.le_add_left 2 m)
    (isMballaSolution_zetaX hM hs (Nat.le_add_left 2 m))).2.2.le

/-- Conjugate-reciprocal identity (`main.tex:152-154`): for an Mballa solution $(x, t, q)$ of
$n^s$,
$$\left|\frac{1}{y} + \frac{1}{z}\right| =
  \left|\frac{2t(4x - n^s)}{t^2(4x - n^s)^2 - q^2}\right|.$$ -/
theorem abs_one_div_y_add_one_div_z_conjugate {n s x t q : ℕ} (hn : 2 ≤ n) (hs : 1 < s)
    (h : IsMballaSolution (n ^ s) x t q) :
    |(1 : ℝ) / mballaY (n ^ s) x t q + 1 / mballaZ (n ^ s) x t q| =
      |(2 * (t : ℝ) * (4 * (x : ℝ) - (n : ℝ) ^ s)) /
        ((t : ℝ) ^ 2 * (4 * (x : ℝ) - (n : ℝ) ^ s) ^ 2 - (q : ℝ) ^ 2)| := by
  have hns1 : 1 ≤ n ^ s := by have := two_le_pow hn hs; omega
  have hy1 : 1 ≤ mballaY (n ^ s) x t q := h.one_le_mballaY hns1
  have hz1 : 1 ≤ mballaZ (n ^ s) x t q := h.one_le_mballaZ hns1
  have hy_real : (mballaY (n ^ s) x t q : ℝ) = (t : ℝ) * (4 * (x : ℝ) - (n : ℝ) ^ s) - q := by
    have hint := h.cast_mballaY_int hns1
    have hcast : ((mballaY (n ^ s) x t q : ℤ) : ℝ) =
        (((t : ℤ) * (4 * (x : ℤ) - ↑(n ^ s)) - q : ℤ) : ℝ) := congrArg Int.cast hint
    simpa [Nat.cast_pow] using hcast
  have hz_real : (mballaZ (n ^ s) x t q : ℝ) = (t : ℝ) * (4 * (x : ℝ) - (n : ℝ) ^ s) + q := by
    have hint := h.cast_mballaZ_int
    have hcast : ((mballaZ (n ^ s) x t q : ℤ) : ℝ) =
        (((t : ℤ) * (4 * (x : ℤ) - ↑(n ^ s)) + q : ℤ) : ℝ) := congrArg Int.cast hint
    simpa [Nat.cast_pow] using hcast
  have hy_ne : (mballaY (n ^ s) x t q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ne : (mballaZ (n ^ s) x t q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenom_eq : (t : ℝ) ^ 2 * (4 * (x : ℝ) - (n : ℝ) ^ s) ^ 2 - (q : ℝ) ^ 2 =
      (mballaY (n ^ s) x t q : ℝ) * mballaZ (n ^ s) x t q := by
    rw [hy_real, hz_real]
    ring
  congr 1
  rw [hdenom_eq, div_add_div _ _ hy_ne hz_ne]
  congr 1
  rw [hy_real, hz_real]
  ring

/-- Simplified conjugate-reciprocal identity (`main.tex:156-162`): using
$t^2(4x - n^s)^2 - q^2 = 2 t n^s x$,
$$\left|\frac{1}{y} + \frac{1}{z}\right| = \frac{|4x - n^s|}{n^s x}.$$ -/
theorem abs_one_div_y_add_one_div_z_eq {n s x t q : ℕ} (hn : 2 ≤ n) (hs : 1 < s)
    (h : IsMballaSolution (n ^ s) x t q) :
    |(1 : ℝ) / mballaY (n ^ s) x t q + 1 / mballaZ (n ^ s) x t q| =
      |4 * (x : ℝ) - (n : ℝ) ^ s| / ((n : ℝ) ^ s * x) := by
  rw [abs_one_div_y_add_one_div_z_conjugate hn hs h]
  have hsq_real : (t : ℝ) ^ 2 * (4 * (x : ℝ) - (n : ℝ) ^ s) ^ 2 - (q : ℝ) ^ 2 =
      2 * (t : ℝ) * (n : ℝ) ^ s * x := by
    have hcast : (((t : ℤ) ^ 2 * (4 * (x : ℤ) - ↑(n ^ s)) ^ 2 -
        2 * ↑(n ^ s) * x * t : ℤ) : ℝ) = (((q : ℤ) ^ 2 : ℤ) : ℝ) := congrArg Int.cast h.sq_eq
    push_cast at hcast
    linarith
  have ht_pos : (0 : ℝ) < t := by have := h.one_le_t; positivity
  have hx_pos : (0 : ℝ) < x := by have := h.one_le_x; positivity
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := by
    have : 0 < n := by omega
    positivity
  rw [hsq_real]
  have hcancel : (2 * (t : ℝ) * (4 * (x : ℝ) - (n : ℝ) ^ s)) /
      (2 * (t : ℝ) * (n : ℝ) ^ s * x) =
      (4 * (x : ℝ) - (n : ℝ) ^ s) / ((n : ℝ) ^ s * x) := by
    field_simp
  rw [hcancel, abs_div, abs_of_pos (mul_pos hns_pos hx_pos)]

/-- Triangle-inequality step (`main.tex:165-167`): for $n \ge 2$, $s \in \mathbb{N}$, and
$x \ge 1$,
$$\frac{|4x - n^s|}{n^s x} \le \frac{4}{n^s} + \frac{1}{x}.$$ -/
theorem abs_four_mul_sub_pow_div_le {n s x : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x) :
    |4 * (x : ℝ) - (n : ℝ) ^ s| / ((n : ℝ) ^ s * x) ≤ 4 / (n : ℝ) ^ s + 1 / x := by
  have hx_pos : (0 : ℝ) < x := by positivity
  have hns_pos : (0 : ℝ) < (n : ℝ) ^ s := by
    have : 0 < n := by omega
    positivity
  have htri : |4 * (x : ℝ) - (n : ℝ) ^ s| ≤ 4 * (x : ℝ) + (n : ℝ) ^ s := by
    calc |4 * (x : ℝ) - (n : ℝ) ^ s|
        = |4 * (x : ℝ) + -(n : ℝ) ^ s| := by ring_nf
      _ ≤ |4 * (x : ℝ)| + |-(n : ℝ) ^ s| := abs_add_le _ _
      _ = 4 * (x : ℝ) + (n : ℝ) ^ s := by
          rw [abs_neg, abs_of_pos (by positivity), abs_of_pos hns_pos]
  calc |4 * (x : ℝ) - (n : ℝ) ^ s| / ((n : ℝ) ^ s * x)
      ≤ (4 * (x : ℝ) + (n : ℝ) ^ s) / ((n : ℝ) ^ s * x) := by
          exact div_le_div_of_nonneg_right htri (mul_pos hns_pos hx_pos).le
    _ = 4 / (n : ℝ) ^ s + 1 / x := by field_simp

/-- Upper bound $\left|\frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right| < \frac{8}{n^s}$
(`main.tex:169-171`). -/
theorem abs_one_div_y_add_one_div_z_lt_eight_div_pow {n s x t q : ℕ} (hn : 2 ≤ n) (hs : 1 < s)
    (h : IsMballaSolution (n ^ s) x t q) :
    |(1 : ℝ) / mballaY (n ^ s) x t q + 1 / mballaZ (n ^ s) x t q| < 8 / (n : ℝ) ^ s := by
  rw [abs_one_div_y_add_one_div_z_eq hn hs h]
  have hlt := (one_div_x_lt_four_div_pow hn h).2.2
  calc |4 * (x : ℝ) - (n : ℝ) ^ s| / ((n : ℝ) ^ s * x)
      ≤ 4 / (n : ℝ) ^ s + 1 / x := abs_four_mul_sub_pow_div_le hn h.one_le_x
    _ < 4 / (n : ℝ) ^ s + 4 / (n : ℝ) ^ s := by linarith
    _ = 8 / (n : ℝ) ^ s := by ring

/-- Absolute convergence of $\sum_{n=2}^{\infty} \left(\frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right)$
by comparison with $\frac{8}{n^s}$ (`main.tex:173`). -/
theorem summable_abs_one_div_y_add_one_div_z {s : ℕ} (hs : 1 < s) {x t q : ℕ → ℕ}
    (hsol : ∀ n : ℕ, 2 ≤ n → IsMballaSolution (n ^ s) (x n) (t n) (q n)) :
    Summable (fun m : ℕ ↦
      |(1 : ℝ) / mballaY ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2)) +
        1 / mballaZ ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2))|) := by
  refine Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) (fun m ↦ ?_)
    (summable_eight_div_add_two_pow hs)
  exact (abs_one_div_y_add_one_div_z_lt_eight_div_pow (Nat.le_add_left 2 m) hs
    (hsol (m + 2) (Nat.le_add_left 2 m))).le

/-- Convergence of $\sum_{n=2}^{\infty} \left(\frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right)$ for any
sequence of Mballa solutions ($s > 1$). -/
theorem summable_one_div_y_add_one_div_z {s : ℕ} (hs : 1 < s) {x t q : ℕ → ℕ}
    (hsol : ∀ n : ℕ, 2 ≤ n → IsMballaSolution (n ^ s) (x n) (t n) (q n)) :
    Summable (fun m : ℕ ↦
      (1 : ℝ) / mballaY ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2)) +
        1 / mballaZ ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2))) :=
  Summable.of_abs (summable_abs_one_div_y_add_one_div_z hs hsol)

/-- Specialization of $\sum_{n=2}^{\infty} (\frac{1}{y_n(s)} + \frac{1}{z_n(s)})$ summability to
`zetaY` and `zetaZ`. -/
theorem summable_one_div_zetaY_add_one_div_zetaZ (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦
      (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)) := by
  have habs : Summable (fun m : ℕ ↦
      |(1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)|) := by
    refine Summable.of_nonneg_of_le (fun m ↦ abs_nonneg _) (fun m ↦ ?_)
      (summable_eight_div_add_two_pow hs)
    rw [zetaY_def, zetaZ_def]
    exact (abs_one_div_y_add_one_div_z_lt_eight_div_pow (Nat.le_add_left 2 m) hs
      (isMballaSolution_zetaX hM hs (Nat.le_add_left 2 m))).le
  exact Summable.of_abs habs

/-! ### 5. Conclusion, Main Identity $\zeta_M(s) = 4(\zeta(s) - 1)$, and Odd Values -/

/-- Method 2 conclusion (`main.tex:178-182`): combining `summable_one_div_zetaX` and
`summable_one_div_zetaY_add_one_div_zetaZ` yields unconditional summability of $\zeta_M(s)$ and
splits its sum into the two subseries. -/
theorem summable_zetaM_terms_by_linearity (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Summable (fun m : ℕ ↦
      (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)) ∧
      zetaM hM s hs =
        (∑' m : ℕ, (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m)) +
          (∑' m : ℕ, ((1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
            (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))) := by
  have hx := summable_one_div_zetaX hM hs
  have hyz := summable_one_div_zetaY_add_one_div_zetaZ hM hs
  have hfun : (fun m : ℕ ↦
      (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)) =
      (fun m : ℕ ↦
        (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
          ((1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
            (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))) := by
    ext m
    ring
  refine ⟨hfun ▸ hx.add hyz, ?_⟩
  rw [zetaM_def, hfun, hx.tsum_add hyz]

/-- Sequential Method 2 conclusion (`main.tex:178-182`): applying `series_linearity` with
$\lambda = 1$ to the convergent partial sums of $\sum_{n=2}^{\infty} \frac{1}{x_n(s)}$ and
$\sum_{n=2}^{\infty} \left(\frac{1}{y_n(s)} + \frac{1}{z_n(s)}\right)$ yields sequential
convergence of the partial sums of $\zeta_M(s)$ to the sum of the two subseries. -/
theorem tendsto_partialSum_zetaM_by_linearity (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)))
      atTop
      (nhds
        ((∑' m : ℕ, (1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m)) +
          (∑' m : ℕ, ((1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
            (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))))) := by
  have hlin := series_linearity (1 : ℝ)
    (summable_one_div_zetaX hM hs).tendsto_sum_tsum_nat
    (summable_one_div_zetaY_add_one_div_zetaZ hM hs).tendsto_sum_tsum_nat
  have hsum : (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
        (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))) =
      fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
          1 * ((1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
            (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m))) := by
    ext N
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum]
  simpa only [one_mul] using hlin

/-- Witness-independent series identity: for any sequences $x, t, q : \mathbb{N} \to \mathbb{N}$
satisfying `IsMballaSolution (n ^ s) (x n) (t n) (q n)` for all $n \ge 2$ and fixed $s > 1$,
$$\sum_{n=2}^{\infty} \left(\frac{1}{x_n} + \frac{1}{y_n} + \frac{1}{z_n}\right) =
  4(\zeta(s) - 1).$$ -/
theorem mballa_tsum_eq_four_mul_riemannZetaReal_sub_one {s : ℕ} (hs : 1 < s) {x t q : ℕ → ℕ}
    (hsol : ∀ n : ℕ, 2 ≤ n → IsMballaSolution (n ^ s) (x n) (t n) (q n)) :
    (∑' m : ℕ,
      ((1 : ℝ) / x (m + 2) +
        1 / mballaY ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2)) +
        1 / mballaZ ((m + 2) ^ s) (x (m + 2)) (t (m + 2)) (q (m + 2)))) =
      4 * (RiemannZeta.riemannZetaReal s - 1) := by
  rw [← tsum_four_div_add_two_pow hs]
  refine tsum_congr fun m ↦ ?_
  exact mballa_pow_term_eq (Nat.le_add_left 2 m) hs (hsol (m + 2) (Nat.le_add_left 2 m))

/-- Main functional identity (`eq:2` in `main.tex:108, 186`): under `MballaConjecture`, for every
integer $s > 1$,
$$\zeta_M(s) = 4(\zeta(s) - 1).$$ -/
theorem zetaM_eq_four_mul_riemannZetaReal_sub_one (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    zetaM hM s hs = 4 * (RiemannZeta.riemannZetaReal s - 1) := by
  rw [zetaM_def, ← tsum_four_div_add_two_pow hs]
  refine tsum_congr fun m ↦ ?_
  exact (zeta_unit_fraction_eq hM hs (Nat.le_add_left 2 m)).symm

/-- Complex-valued Riemann zeta version of the main identity (`main.tex:108, 186`): for every
integer $s > 1$, casting $\zeta_M(s)$ to $\mathbb{C}$ gives $4(\zeta(s) - 1)$. -/
theorem ofReal_zetaM_eq_four_mul_riemannZeta_sub_one (hM : MballaConjecture) {s : ℕ}
    (hs : 1 < s) :
    (zetaM hM s hs : ℂ) = 4 * (riemannZeta (s : ℂ) - 1) := by
  have hs_real : (1 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [zetaM_eq_four_mul_riemannZetaReal_sub_one hM hs]
  push_cast
  rw [RiemannZeta.ofReal_riemannZetaReal hs_real]
  push_cast
  ring

/-- Convergence of the finite partial sums $\sum_{m=0}^{N-1} \left(\frac{1}{x_{m+2}(s)} +
\frac{1}{y_{m+2}(s)} + \frac{1}{z_{m+2}(s)}\right)$ to $4(\zeta(s) - 1)$ as $N \to \infty$
(`main.tex:205-210`). -/
theorem tendsto_partialSum_zetaM (hM : MballaConjecture) {s : ℕ} (hs : 1 < s) :
    Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        ((1 : ℝ) / zetaX hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaY hM s hs (m + 2) (Nat.le_add_left 2 m) +
          (1 : ℝ) / zetaZ hM s hs (m + 2) (Nat.le_add_left 2 m)))
      atTop (nhds (4 * (RiemannZeta.riemannZetaReal s - 1))) := by
  rw [← zetaM_eq_four_mul_riemannZetaReal_sub_one hM hs, zetaM_def]
  exact (summable_zetaM_terms_by_linearity hM hs).1.tendsto_sum_tsum_nat

/-- Odd-integer specialization (`main.tex:194`): under `MballaConjecture`, for every positive
integer $k \ge 1$,
$$4(\zeta(2k + 1) - 1) = \zeta_M(2k + 1).$$ -/
theorem four_mul_riemannZetaReal_odd_sub_one_eq_zetaM (hM : MballaConjecture) {k : ℕ}
    (hk : 1 ≤ k) :
    4 * (RiemannZeta.riemannZetaReal ((2 * k + 1 : ℕ) : ℝ) - 1) =
      zetaM hM (2 * k + 1) (by omega) :=
  (zetaM_eq_four_mul_riemannZetaReal_sub_one hM (by omega : 1 < 2 * k + 1)).symm

end Papers.arxiv_2505_08716
