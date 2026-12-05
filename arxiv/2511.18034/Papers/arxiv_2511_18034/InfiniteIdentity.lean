module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_18034.FiniteIdentity
public import Papers.arxiv_2511_18034.QBinomialBounds

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Infinite $q$-Markov--Apéry and $q$-Koecher--Leshchiner Identities

Infinite-series Section 1 identities of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`) over any complete normed field
`𝕜` on the open unit disk `‖q‖ < 1`:

1. **Infinite $q$-Markov--Apéry family**: taking $N \to \infty$ in
   `Papers.arxiv_2511_18034.finite_qMarkovApery` for every $r \in \mathbb{N}$ via the uniform
   unit-disk bounds of `QBinomialBounds`, together with its $r = 0$ specialization.
2. **Infinite $q$-Koecher--Leshchiner generating function**: taking $N \to \infty$ in
   `Papers.arxiv_2511_18034.finite_qKoecherLeshchiner` for all $x \in \mathbb{k}$ avoiding the
   poles $[k]_q^2 = x^2 q^k$ ($k \ge 1$).
3. **Non-vacuity witnesses**: explicit verified evaluations at $q = 1/2$, $x = 1/4$, and $r = 1$
   over $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2511_18034.qMarkovAperyLHS`, `Papers.arxiv_2511_18034.qMarkovAperyRHS`: terms of
  the LHS and RHS of the infinite $q$-Markov--Apéry family.
- `Papers.arxiv_2511_18034.summable_qMarkovAperyLHS`,
  `Papers.arxiv_2511_18034.summable_qMarkovAperyRHS`,
  `Papers.arxiv_2511_18034.hasSum_qMarkovApery`,
  `Papers.arxiv_2511_18034.tsum_qMarkovApery`: summability, `HasSum`, and equality of the
  infinite $q$-Markov--Apéry family (`\eqref{qMarkovAperyr}`).
- `Papers.arxiv_2511_18034.tsum_qMarkovApery_zero`: the $r = 0$ specialization.
- `Papers.arxiv_2511_18034.qKoecherLeshchinerLHS`,
  `Papers.arxiv_2511_18034.qKoecherLeshchinerRHS`: terms of the LHS and RHS of the infinite
  $q$-Koecher--Leshchiner generating function.
- `Papers.arxiv_2511_18034.summable_qKoecherLeshchinerLHS`,
  `Papers.arxiv_2511_18034.summable_qKoecherLeshchinerRHS`,
  `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchiner`,
  `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner`: summability, `HasSum`, and equality of the
  infinite $q$-Koecher--Leshchiner generating function.
- `Papers.arxiv_2511_18034.infinite_qMarkovApery_half_one_witness`,
  `Papers.arxiv_2511_18034.infinite_qKoecherLeshchiner_half_quarter_witness`: concrete
  non-vacuity checks at $q = 1/2$, $r = 1$, and $x = 1/4$.

## Source correspondence

- `qKLgf.tex`:
  - lines 106–110: `Papers.arxiv_2511_18034.summable_qKoecherLeshchinerLHS`,
    `Papers.arxiv_2511_18034.summable_qKoecherLeshchinerRHS`,
    `Papers.arxiv_2511_18034.hasSum_qKoecherLeshchiner`,
    `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner`;
  - lines 112–119 (`\eqref{qMarkovAperyr}`):
    `Papers.arxiv_2511_18034.summable_qMarkovAperyLHS`,
    `Papers.arxiv_2511_18034.summable_qMarkovAperyRHS`,
    `Papers.arxiv_2511_18034.hasSum_qMarkovApery`,
    `Papers.arxiv_2511_18034.tsum_qMarkovApery`;
  - lines 122–125 ($r = 0$ specialization): `Papers.arxiv_2511_18034.tsum_qMarkovApery_zero`;
  - line 144 ($N \to \infty$ limit):
    `Papers.arxiv_2511_18034.tendsto_qMarkovApery_remainder_zero`,
    `Papers.arxiv_2511_18034.hasSum_qMarkovApery`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Filter Finset QAnalogue
open scoped Topology

section InfiniteQMarkovApery

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Summand of the left-hand side of `\eqref{qMarkovAperyr}` indexed by `k : ℕ`, returning `0` at
`k = 0` so the series over `k ≥ 1` matches `∑' k : ℕ`. -/
noncomputable def qMarkovAperyLHS (q : 𝕜) (r k : ℕ) : 𝕜 :=
  if k = 0 then 0 else (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3)

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qMarkovAperyLHS`. -/
theorem qMarkovAperyLHS_def (q : 𝕜) (r k : ℕ) :
    qMarkovAperyLHS q r k =
      if k = 0 then 0 else (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3) :=
  rfl

@[simp, grind =]
theorem qMarkovAperyLHS_zero (q : 𝕜) (r : ℕ) : qMarkovAperyLHS q r 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem qMarkovAperyLHS_succ (q : 𝕜) (r k : ℕ) :
    qMarkovAperyLHS q r (k + 1) =
      (q ^ ((r + 1) * (k + 1)) + q ^ ((r + 2) * (k + 1))) / qInt q (k + 1) ^ (2 * r + 3) :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- Summand of the right-hand side of `\eqref{qMarkovAperyr}` indexed by `k : ℕ`, returning `0` at
`k = 0`. -/
noncomputable def qMarkovAperyRHS (q : 𝕜) (r k : ℕ) : 𝕜 :=
  if k = 0 then 0
  else
    ((-1 : 𝕜) ^ (k - 1 + r) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
      ((1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
        (1 + q ^ k) ^ 2 *
          ∑ j ∈ Icc 1 r,
            (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qMarkovAperyRHS`. -/
theorem qMarkovAperyRHS_def (q : 𝕜) (r k : ℕ) :
    qMarkovAperyRHS q r k =
      if k = 0 then 0
      else
        ((-1 : 𝕜) ^ (k - 1 + r) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
          ((1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
            (1 + q ^ k) ^ 2 *
              ∑ j ∈ Icc 1 r,
                (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) *
                  qHarmonicTwo q (k - 1) (r - j)) :=
  rfl

@[simp, grind =]
theorem qMarkovAperyRHS_zero (q : 𝕜) (r : ℕ) : qMarkovAperyRHS q r 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem qMarkovAperyRHS_succ (q : 𝕜) (r k : ℕ) :
    qMarkovAperyRHS q r (k + 1) =
      ((-1 : 𝕜) ^ (k + r) * q ^ (k + 2).choose 2) /
          (qInt q (k + 1) ^ 3 * qBinom q (2 * (k + 1)) (k + 1)) *
        ((1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qHarmonicTwo q k r +
          (1 + q ^ (k + 1)) ^ 2 *
            ∑ j ∈ Icc 1 r,
              (-1 : 𝕜) ^ j * q ^ ((k + 1) * j) / qInt q (k + 1) ^ (2 * j) *
                qHarmonicTwo q k (r - j)) := by
  simp [qMarkovAperyRHS_def]

/-- On the open unit disk `‖q‖ < 1`, every positive $q$-integer `[j]_q` (`j ≥ 1`) is nonzero. -/
theorem qInt_ne_zero_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {j : ℕ} (hj : 1 ≤ j) :
    qInt q j ≠ 0 := by
  have h1 : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  exact norm_pos_iff.mp (h1.trans_le (norm_qInt_ge_of_norm_lt_one hq hj))

private lemma sum_Icc_one_eq_sum_range_succ {G : Type*} [AddCommMonoid G] (f : ℕ → G) (N : ℕ)
    (hf0 : f 0 = 0) :
    ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range (N + 1), f k := by
  rw [show Icc 1 N = Ico 1 (N + 1) by ext k; simp only [mem_Icc, mem_Ico]; omega,
    ← zero_add (∑ k ∈ Ico 1 (N + 1), f k), ← hf0, ← Finset.sum_range_one f,
    Finset.sum_range_add_sum_Ico f (Nat.succ_pos N)]

/-- Geometric upper bound on `‖qMarkovAperyLHS q r k‖` for `‖q‖ < 1`. -/
theorem norm_qMarkovAperyLHS_le {q : 𝕜} (hq : ‖q‖ < 1) (r k : ℕ) :
    ‖qMarkovAperyLHS q r k‖ ≤
      2 * ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * r + 3) * (‖q‖ ^ (r + 1)) ^ k := by
  cases k with
  | zero =>
    rw [qMarkovAperyLHS_zero, norm_zero]
    positivity
  | succ k =>
    rw [qMarkovAperyLHS_succ, norm_div, norm_pow]
    have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
    have hlb : ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * r + 3) ≤ ‖qInt q (k + 1)‖ ^ (2 * r + 3) :=
      pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k)) _
    have hpow_le : ‖q‖ ^ ((r + 2) * (k + 1)) ≤ ‖q‖ ^ ((r + 1) * (k + 1)) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have hnum : ‖q ^ ((r + 1) * (k + 1)) + q ^ ((r + 2) * (k + 1))‖ ≤
        2 * (‖q‖ ^ (r + 1)) ^ (k + 1) := by
      calc
        ‖q ^ ((r + 1) * (k + 1)) + q ^ ((r + 2) * (k + 1))‖
            ≤ ‖q ^ ((r + 1) * (k + 1))‖ + ‖q ^ ((r + 2) * (k + 1))‖ := norm_add_le _ _
        _ = ‖q‖ ^ ((r + 1) * (k + 1)) + ‖q‖ ^ ((r + 2) * (k + 1)) := by
            rw [norm_pow, norm_pow]
        _ ≤ ‖q‖ ^ ((r + 1) * (k + 1)) + ‖q‖ ^ ((r + 1) * (k + 1)) := by gcongr
        _ = 2 * (‖q‖ ^ (r + 1)) ^ (k + 1) := by rw [← pow_mul]; ring
    calc
      ‖q ^ ((r + 1) * (k + 1)) + q ^ ((r + 2) * (k + 1))‖ / ‖qInt q (k + 1)‖ ^ (2 * r + 3)
          ≤ (2 * (‖q‖ ^ (r + 1)) ^ (k + 1)) / ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * r + 3) :=
            div_le_div₀ (by positivity) hnum (pow_pos h1q _) hlb
      _ = 2 * ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * r + 3) * (‖q‖ ^ (r + 1)) ^ (k + 1) := by
            rw [div_pow, div_pow, div_div_eq_mul_div, div_eq_mul_inv]; ring

/-- Absolute summability of `Papers.arxiv_2511_18034.qMarkovAperyLHS` on the open unit disk
`‖q‖ < 1`. -/
theorem summable_norm_qMarkovAperyLHS {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    Summable fun k : ℕ ↦ ‖qMarkovAperyLHS q r k‖ := by
  have hqr : ‖q‖ ^ (r + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
  have hmaj : Summable fun k : ℕ ↦
      2 * ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * r + 3) * (‖q‖ ^ (r + 1)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hqr).mul_left _
  exact hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_qMarkovAperyLHS_le hq r)

/-- Summability of `Papers.arxiv_2511_18034.qMarkovAperyLHS` over any complete normed field `𝕜`
for `‖q‖ < 1`. -/
theorem summable_qMarkovAperyLHS [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    Summable (qMarkovAperyLHS q r) :=
  (summable_norm_qMarkovAperyLHS hq r).of_norm

private lemma norm_natCast_le_coe (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc ‖(n : 𝕜) + 1‖ ≤ ‖(n : 𝕜)‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [norm_one]; gcongr

private lemma norm_one_add_three_mul_add_le {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖1 + 3 * q ^ k + q ^ (2 * k)‖ ≤ 5 := by
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hq2k : ‖q‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h3 : ‖(3 : 𝕜)‖ ≤ 3 := by simpa using norm_natCast_le_coe (𝕜 := 𝕜) 3
  calc ‖1 + 3 * q ^ k + q ^ (2 * k)‖
      ≤ ‖1 + 3 * q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
    _ ≤ (‖(1 : 𝕜)‖ + ‖3 * q ^ k‖) + ‖q ^ (2 * k)‖ := by gcongr; exact norm_add_le _ _
    _ = 1 + ‖(3 : 𝕜)‖ * ‖q‖ ^ k + ‖q‖ ^ (2 * k) := by rw [norm_one, norm_mul, norm_pow, norm_pow]
    _ ≤ 1 + 3 * 1 + 1 := by gcongr
    _ = 5 := by norm_num

private lemma norm_one_add_pow_sq_le {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(1 + q ^ k) ^ 2‖ ≤ 4 := by
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1qk : ‖1 + q ^ k‖ ≤ 2 := by
    calc ‖1 + q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖q ^ k‖ := norm_add_le _ _
      _ = 1 + ‖q‖ ^ k := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 := by gcongr
      _ = 2 := by norm_num
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1qk 2).trans_eq (by norm_num)

private lemma norm_qMarkovApery_inner_le {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ‖(1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
        (1 + q ^ k) ^ 2 *
          ∑ j ∈ Icc 1 r,
            (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j)‖ ≤
      (5 + 4 * ∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) *
        Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖)) := by
  let E : ℝ := Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))
  have hE_pos : 0 < E := Real.exp_pos _
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  have hqk_le1 : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hpref1 : ‖1 + 3 * q ^ k + q ^ (2 * k)‖ ≤ 5 := norm_one_add_three_mul_add_le hq k
  have hpref2 : ‖(1 + q ^ k) ^ 2‖ ≤ 4 := norm_one_add_pow_sq_le hq k
  have hterm1 : ‖(1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r‖ ≤ 5 * E := by
    rw [norm_mul]
    exact mul_le_mul hpref1 (norm_qHarmonicTwo_le_exp_of_norm_lt_one hq (k - 1) r)
      (norm_nonneg _) (by positivity)
  have hsum_j : ‖∑ j ∈ Icc 1 r,
      (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j)‖ ≤
      (∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) * E := by
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow]
    have hqkj : ‖q‖ ^ (k * j) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hden : ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * j) ≤ ‖qInt q k‖ ^ (2 * j) :=
      pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk) _
    have hfrac : ‖q‖ ^ (k * j) / ‖qInt q k‖ ^ (2 * j) ≤
        ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j) := by
      calc ‖q‖ ^ (k * j) / ‖qInt q k‖ ^ (2 * j)
          ≤ 1 / ((1 - ‖q‖) / (1 + ‖q‖)) ^ (2 * j) :=
            div_le_div₀ (by positivity) hqkj (pow_pos h1q _) hden
        _ = ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j) := by
            rw [div_pow, one_div, inv_div, ← div_pow]
    exact mul_le_mul hfrac (norm_qHarmonicTwo_le_exp_of_norm_lt_one hq (k - 1) (r - j))
      (norm_nonneg _) (by positivity)
  have hterm2 : ‖(1 + q ^ k) ^ 2 * ∑ j ∈ Icc 1 r,
      (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) * qHarmonicTwo q (k - 1) (r - j)‖ ≤
      4 * ((∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) * E) := by
    rw [norm_mul]
    exact mul_le_mul hpref2 hsum_j (norm_nonneg _) (by positivity)
  calc
    ‖(1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r + _‖
        ≤ ‖(1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r‖ +
          ‖(1 + q ^ k) ^ 2 * _‖ := norm_add_le _ _
    _ ≤ 5 * E + 4 * ((∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) * E) :=
        add_le_add hterm1 hterm2
    _ = (5 + 4 * ∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) * E := by ring

/-- Upper bound on the $q$-binomial prefactor in `qMarkovAperyRHS` on `‖q‖ < 1`. -/
theorem norm_qMarkovApery_prefix_le {q : 𝕜} (hq : ‖q‖ < 1) {c : ℝ} (hc : 0 < c)
    (hbin : ∀ n k : ℕ, k ≤ n → c ≤ ‖qBinom q n k‖) (k : ℕ) :
    ‖q‖ ^ (k + 2).choose 2 / (‖qInt q (k + 1)‖ ^ 3 * ‖qBinom q (2 * (k + 1)) (k + 1)‖) ≤
      (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1) := by
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  have hch : k + 1 ≤ (k + 2).choose 2 := by
    rw [Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
    have : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hq_pow : ‖q‖ ^ (k + 2).choose 2 ≤ ‖q‖ ^ (k + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hch
  have hden_lb : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c ≤
      ‖qInt q (k + 1)‖ ^ 3 * ‖qBinom q (2 * (k + 1)) (k + 1)‖ :=
    mul_le_mul (pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k)) 3)
      (hbin (2 * (k + 1)) (k + 1) (by omega)) hc.le (by positivity)
  calc ‖q‖ ^ (k + 2).choose 2 / (‖qInt q (k + 1)‖ ^ 3 * ‖qBinom q (2 * (k + 1)) (k + 1)‖)
      ≤ ‖q‖ ^ (k + 1) / (((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c) :=
        div_le_div₀ (by positivity) hq_pow (mul_pos (pow_pos h1q 3) hc) hden_lb
    _ = (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1) := by
        rw [div_pow]; field_simp

private lemma norm_qMarkovAperyRHS_le {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, ‖qMarkovAperyRHS q r k‖ ≤ C * ‖q‖ ^ k := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  let M : ℝ := (5 + 4 * ∑ j ∈ Icc 1 r, ((1 + ‖q‖) / (1 - ‖q‖)) ^ (2 * j)) *
    Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))
  let C : ℝ := (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * M
  have hC_nn : 0 ≤ C := by dsimp only [C, M]; positivity
  refine ⟨C, hC_nn, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [qMarkovAperyRHS_zero, norm_zero, pow_zero, mul_one]
    exact hC_nn
  | succ k =>
    rw [qMarkovAperyRHS_succ, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, norm_mul, norm_pow]
    have hpref := norm_qMarkovApery_prefix_le hq hc hbin k
    have hinn := norm_qMarkovApery_inner_le hq r (Nat.succ_pos k)
    calc _ ≤ ((((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1)) * M :=
          mul_le_mul hpref hinn (norm_nonneg _) (by positivity)
      _ = C * ‖q‖ ^ (k + 1) := by dsimp only [C]; ring

/-- Absolute summability of `Papers.arxiv_2511_18034.qMarkovAperyRHS` on the open unit disk
`‖q‖ < 1`. -/
theorem summable_norm_qMarkovAperyRHS {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    Summable fun k : ℕ ↦ ‖qMarkovAperyRHS q r k‖ := by
  obtain ⟨C, _, hle⟩ := norm_qMarkovAperyRHS_le hq r
  exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hle

/-- Summability of `Papers.arxiv_2511_18034.qMarkovAperyRHS` over any complete normed field `𝕜`
for `‖q‖ < 1`. -/
theorem summable_qMarkovAperyRHS [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    Summable (qMarkovAperyRHS q r) :=
  (summable_norm_qMarkovAperyRHS hq r).of_norm

/-- Finite remainder sum in Section 2 of Tauraso's preprint (`\eqref{qMarkovAperyr}`). -/
noncomputable def qMarkovAperyRemainder (q : 𝕜) (r N : ℕ) : 𝕜 :=
  ∑ k ∈ Icc 1 N,
    ((-1 : 𝕜) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2)) /
        (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
      qHarmonicTwo q (k - 1) r

private lemma tendsto_mul_q_pow_div_two_zero {q : 𝕜} (hq : ‖q‖ < 1) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1)) atTop (𝓝 0) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun N ↦ ?_
    simp [norm_zero, zero_pow (Nat.succ_ne_zero (N / 2))]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hsqrt_pos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hq_pos
    have hsqrt_lt : Real.sqrt ‖q‖ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hq)
    have hgeo : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.sqrt ‖q‖ ^ N) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hsqrt_pos.le hsqrt_lt
    have hmaj : ∀ N : ℕ, (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) ≤
        B * ((N : ℝ) * Real.sqrt ‖q‖ ^ N) := fun N ↦ by
      have hpow : ‖q‖ ^ (N / 2 + 1) ≤ Real.sqrt ‖q‖ ^ N := by
        calc ‖q‖ ^ (N / 2 + 1) = (Real.sqrt ‖q‖ ^ 2) ^ (N / 2 + 1) := by
              rw [Real.sq_sqrt hq_pos.le]
          _ = Real.sqrt ‖q‖ ^ (2 * (N / 2 + 1)) := by rw [← pow_mul]
          _ ≤ Real.sqrt ‖q‖ ^ N := pow_le_pow_of_le_one hsqrt_pos.le hsqrt_lt.le (by omega)
      calc (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) = B * ((N : ℝ) * ‖q‖ ^ (N / 2 + 1)) := by ring
        _ ≤ B * ((N : ℝ) * Real.sqrt ‖q‖ ^ N) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) hB
    refine squeeze_zero (fun N ↦ by positivity) hmaj ?_
    simpa only [mul_zero] using hgeo.const_mul B

/-- The Section 2 finite remainder `Papers.arxiv_2511_18034.qMarkovAperyRemainder` tends to `0`
as `N → ∞` for every `q` in the open unit disk `‖q‖ < 1`. -/
theorem tendsto_qMarkovApery_remainder_zero {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ ↦ qMarkovAperyRemainder q r N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let E : ℝ := Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))
  let B : ℝ := ((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2) * E
  have hB_nn : 0 ≤ B := by dsimp only [B, E]; positivity
  have hbound : ∀ N : ℕ, ‖qMarkovAperyRemainder q r N‖ ≤ (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) := by
    intro N
    rw [qMarkovAperyRemainder]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Icc 1 N,
        ‖((-1 : 𝕜) ^ (k - 1 + r) * q ^ (N * k + k - k.choose 2)) /
            (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
          qHarmonicTwo q (k - 1) r‖ ≤ B * ‖q‖ ^ (N / 2 + 1) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkN : k ≤ N := (mem_Icc.mp hk).2
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_mul, norm_mul, norm_pow]
      have hq_exp : ‖q‖ ^ (N * k + k - k.choose 2) ≤ ‖q‖ ^ (N / 2 + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (div_two_add_one_le_remainder_exp hk1 hkN)
      have hden : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c * c ≤
          ‖qInt q k‖ ^ 3 * ‖qBinom q N k‖ * ‖qBinom q (N + k) k‖ :=
        mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk1) 3)
            (hbin N k hkN) hc.le (by positivity))
          (hbin (N + k) k (by omega)) hc.le (by positivity)
      have hfrac : ‖q‖ ^ (N * k + k - k.choose 2) /
            (‖qInt q k‖ ^ 3 * ‖qBinom q N k‖ * ‖qBinom q (N + k) k‖) ≤
          (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) := by
        calc _ ≤ ‖q‖ ^ (N / 2 + 1) / (((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c * c) :=
              div_le_div₀ (by positivity) hq_exp (mul_pos (mul_pos (pow_pos h1q 3) hc) hc) hden
          _ = (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) := by
              rw [div_pow]; field_simp
      calc _ ≤ (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) * E :=
            mul_le_mul hfrac (norm_qHarmonicTwo_le_exp_of_norm_lt_one hq (k - 1) r)
              (norm_nonneg _) (by positivity)
        _ = B * ‖q‖ ^ (N / 2 + 1) := by dsimp only [B]; ring
    calc ∑ k ∈ Icc 1 N, _ ≤ ∑ _k ∈ Icc 1 N, B * ‖q‖ ^ (N / 2 + 1) := sum_le_sum hterm
      _ = (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_mul_q_pow_div_two_zero hq B hB_nn)

/-- Infinite $q$-Markov--Apéry family `\eqref{qMarkovAperyr}` in `HasSum` form:
$\sum_{k=1}^\infty \frac{q^{(r+1)k} + q^{(r+2)k}}{[k]_q^{2r+3}} = \dots$ over any complete normed
field `𝕜` for `‖q‖ < 1` and all `r : ℕ`. -/
theorem hasSum_qMarkovApery [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    HasSum (qMarkovAperyLHS q r) (∑' k : ℕ, qMarkovAperyRHS q r k) := by
  have hsL := summable_qMarkovAperyLHS hq r
  have hsR := summable_qMarkovAperyRHS hq r
  have hlimL : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qMarkovAperyLHS q r k)
      atTop (𝓝 (∑' k : ℕ, qMarkovAperyLHS q r k)) :=
    hsL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlimR : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qMarkovAperyRHS q r k -
      qMarkovAperyRemainder q r N) atTop (𝓝 (∑' k : ℕ, qMarkovAperyRHS q r k - 0)) :=
    (hsR.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      (tendsto_qMarkovApery_remainder_zero hq r)
  rw [sub_zero] at hlimR
  have heq : (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qMarkovAperyLHS q r k) =
      fun N : ℕ ↦ ∑ k ∈ range (N + 1), qMarkovAperyRHS q r k - qMarkovAperyRemainder q r N := by
    ext N
    rw [← sum_Icc_one_eq_sum_range_succ _ N (qMarkovAperyLHS_zero q r),
      ← sum_Icc_one_eq_sum_range_succ _ N (qMarkovAperyRHS_zero q r)]
    have hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0 := fun j hj ↦
      qInt_ne_zero_of_norm_lt_one hq (mem_Icc.mp hj).1
    have hL : ∑ k ∈ Icc 1 N, qMarkovAperyLHS q r k =
        ∑ k ∈ Icc 1 N, (q ^ ((r + 1) * k) + q ^ ((r + 2) * k)) / qInt q k ^ (2 * r + 3) :=
      sum_congr rfl fun k hk ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
    have hR : ∑ k ∈ Icc 1 N, qMarkovAperyRHS q r k =
        ∑ k ∈ Icc 1 N,
          ((-1 : 𝕜) ^ (k - 1 + r) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
            ((1 + 3 * q ^ k + q ^ (2 * k)) * qHarmonicTwo q (k - 1) r +
              (1 + q ^ k) ^ 2 *
                ∑ j ∈ Icc 1 r,
                  (-1 : 𝕜) ^ j * q ^ (k * j) / qInt q k ^ (2 * j) *
                    qHarmonicTwo q (k - 1) (r - j)) :=
      sum_congr rfl fun k hk ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
    rw [hL, hR, qMarkovAperyRemainder]
    exact finite_qMarkovApery q r N hqInt
  rw [heq] at hlimL
  have htsum := tendsto_nhds_unique hlimL hlimR
  rw [← htsum]
  exact hsL.hasSum

/-- Infinite $q$-Markov--Apéry family `\eqref{qMarkovAperyr}` over any complete normed field `𝕜` for
`‖q‖ < 1` and all `r : ℕ`. -/
theorem tsum_qMarkovApery [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (r : ℕ) :
    ∑' k : ℕ, qMarkovAperyLHS q r k = ∑' k : ℕ, qMarkovAperyRHS q r k :=
  (hasSum_qMarkovApery hq r).tsum_eq

/-- The $r = 0$ specialization (`qKLgf.tex` lines 123–125):
$\sum_{k=1}^\infty \frac{q^k + q^{2k}}{[k]_q^3} =
\sum_{k=1}^\infty \frac{(-1)^{k-1} q^{\binom{k+1}{2}} (1 + 3 q^k + q^{2k})}{
[k]_q^3 \binom{2k}{k}_q}$. -/
theorem tsum_qMarkovApery_zero [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, if k = 0 then (0 : 𝕜) else (q ^ k + q ^ (2 * k)) / qInt q k ^ 3) =
      ∑' k : ℕ, if k = 0 then (0 : 𝕜)
        else ((-1 : 𝕜) ^ (k - 1) * q ^ (k + 1).choose 2 * (1 + 3 * q ^ k + q ^ (2 * k))) /
          (qInt q k ^ 3 * qBinom q (2 * k) k) := by
  have h0 := tsum_qMarkovApery hq 0
  have hL : (fun k : ℕ ↦ if k = 0 then (0 : 𝕜) else (q ^ k + q ^ (2 * k)) / qInt q k ^ 3) =
      qMarkovAperyLHS q 0 := by
    ext k; cases k <;> simp [qMarkovAperyLHS_def]
  have hR : (fun k : ℕ ↦ if k = 0 then (0 : 𝕜)
      else ((-1 : 𝕜) ^ (k - 1) * q ^ (k + 1).choose 2 * (1 + 3 * q ^ k + q ^ (2 * k))) /
        (qInt q k ^ 3 * qBinom q (2 * k) k)) = qMarkovAperyRHS q 0 := by
    ext k
    cases k with
    | zero => simp [qMarkovAperyRHS_def]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, qMarkovAperyRHS_succ, add_zero,
        qHarmonicTwo_zero_right, mul_one, Icc_eq_empty (by decide : ¬ 1 ≤ 0), sum_empty,
        mul_zero, add_zero]
      ring
  rwa [hL, hR]

end InfiniteQMarkovApery

section InfiniteQKoecherLeshchiner

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Summand of the left-hand side of Tauraso's $q$-Koecher--Leshchiner generating function
(`qKLgf.tex` lines 107–110), returning `0` at `k = 0`. -/
noncomputable def qKoecherLeshchinerLHS (q x : 𝕜) (k : ℕ) : 𝕜 :=
  if k = 0 then 0 else (q ^ k + q ^ (2 * k)) / (qInt q k * (qInt q k ^ 2 - x ^ 2 * q ^ k))

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qKoecherLeshchinerLHS`. -/
theorem qKoecherLeshchinerLHS_def (q x : 𝕜) (k : ℕ) :
    qKoecherLeshchinerLHS q x k =
      if k = 0 then 0 else (q ^ k + q ^ (2 * k)) / (qInt q k * (qInt q k ^ 2 - x ^ 2 * q ^ k)) :=
  rfl

@[simp, grind =]
theorem qKoecherLeshchinerLHS_zero (q x : 𝕜) : qKoecherLeshchinerLHS q x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem qKoecherLeshchinerLHS_succ (q x : 𝕜) (k : ℕ) :
    qKoecherLeshchinerLHS q x (k + 1) =
      (q ^ (k + 1) + q ^ (2 * (k + 1))) /
        (qInt q (k + 1) * (qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1))) :=
  ite_eq_right (Nat.succ_ne_zero k)

/-- Summand of the right-hand side of Tauraso's $q$-Koecher--Leshchiner generating function
(`qKLgf.tex` lines 107–110), returning `0` at `k = 0`. -/
noncomputable def qKoecherLeshchinerRHS (q x : 𝕜) (k : ℕ) : 𝕜 :=
  if k = 0 then 0
  else
    ((-1 : 𝕜) ^ (k - 1) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
      (((1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 - x ^ 2 * q ^ (2 * k)) /
        (qInt q k ^ 2 - x ^ 2 * q ^ k)) *
      ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2)

/-- Unfolding lemma for `Papers.arxiv_2511_18034.qKoecherLeshchinerRHS`. -/
theorem qKoecherLeshchinerRHS_def (q x : 𝕜) (k : ℕ) :
    qKoecherLeshchinerRHS q x k =
      if k = 0 then 0
      else
        ((-1 : 𝕜) ^ (k - 1) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
          (((1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 - x ^ 2 * q ^ (2 * k)) /
            (qInt q k ^ 2 - x ^ 2 * q ^ k)) *
          ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2) :=
  rfl

@[simp, grind =]
theorem qKoecherLeshchinerRHS_zero (q x : 𝕜) : qKoecherLeshchinerRHS q x 0 = 0 := ite_eq_left rfl

@[simp, grind =]
theorem qKoecherLeshchinerRHS_succ (q x : 𝕜) (k : ℕ) :
    qKoecherLeshchinerRHS q x (k + 1) =
      ((-1 : 𝕜) ^ k * q ^ (k + 2).choose 2) /
          (qInt q (k + 1) ^ 3 * qBinom q (2 * (k + 1)) (k + 1)) *
        (((1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2 -
            x ^ 2 * q ^ (2 * (k + 1))) /
          (qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1))) *
        ∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ m / qInt q m ^ 2) := by
  simp [qKoecherLeshchinerRHS_def]

private lemma exists_tail_lb_qInt_sq_sub {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → δ ≤ ‖qInt q k ^ 2 - x ^ 2 * q ^ k‖ := by
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let δ₀ : ℝ := ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 / 2
  have hδ₀ : 0 < δ₀ := by positivity
  by_cases hxq : ‖x‖ ^ 2 = 0 ∨ ‖q‖ = 0
  · refine ⟨δ₀, hδ₀, fun k hk ↦ ?_⟩
    have hqk0 : ‖x ^ 2 * q ^ k‖ = 0 := by
      rw [norm_mul, norm_pow, norm_pow]
      rcases hxq with hx0 | hq0
      · rw [hx0, zero_mul]
      · rw [hq0, zero_pow (by omega), mul_zero]
    have hrev := norm_sub_norm_le (qInt q k ^ 2) (x ^ 2 * q ^ k)
    rw [hqk0, sub_zero, norm_pow] at hrev
    have hlb : 2 * δ₀ ≤ ‖qInt q k‖ ^ 2 := by
      dsimp only [δ₀]; linarith [pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk) 2]
    linarith
  · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm (not_or.mp hxq).2)
    have hten : Tendsto (fun k : ℕ ↦ ‖x‖ ^ 2 * ‖q‖ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (‖x‖ ^ 2)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hten.eventually (gt_mem_nhds hδ₀))
    let S : Finset ℝ := (Icc 1 K).image fun k ↦ ‖qInt q k ^ 2 - x ^ 2 * q ^ k‖
    by_cases hS : S.Nonempty
    · refine ⟨min δ₀ (S.min' hS), lt_min hδ₀ ?_, fun k hk ↦ ?_⟩
      · obtain ⟨k₀, hk₀_mem, hk₀⟩ := mem_image.mp (S.min'_mem hS)
        rw [← hk₀]
        exact norm_pos_iff.mpr (hx k₀ (mem_Icc.mp hk₀_mem).1)
      · by_cases hkK : k ≤ K
        · exact (min_le_right _ _).trans
            (S.min'_le _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hk, hkK⟩)))
        · have hkK' : K ≤ k := by omega
          have hrev := norm_sub_norm_le (qInt q k ^ 2) (x ^ 2 * q ^ k)
          rw [norm_pow, norm_mul, norm_pow, norm_pow] at hrev
          have hlb : 2 * δ₀ ≤ ‖qInt q k‖ ^ 2 := by
            dsimp only [δ₀]
            linarith [pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk) 2]
          exact (min_le_left _ _).trans (by linarith [hK k hkK'])
    · refine ⟨δ₀, hδ₀, fun k hk ↦ ?_⟩
      have hK0 : K = 0 := by
        by_contra hKne
        exact hS ⟨_, mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
      have hrev := norm_sub_norm_le (qInt q k ^ 2) (x ^ 2 * q ^ k)
      rw [norm_pow, norm_mul, norm_pow, norm_pow] at hrev
      have hlb : 2 * δ₀ ≤ ‖qInt q k‖ ^ 2 := by
        dsimp only [δ₀]; linarith [pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk) 2]
      linarith [hK k (by omega)]

private lemma norm_qKoecherLeshchinerLHS_le {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, ‖qKoecherLeshchinerLHS q x k‖ ≤ C * ‖q‖ ^ k := by
  obtain ⟨δ, hδ, hlb_x⟩ := exists_tail_lb_qInt_sq_sub hq x hx
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let C : ℝ := 2 / (((1 - ‖q‖) / (1 + ‖q‖)) * δ)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [qKoecherLeshchinerLHS_zero, norm_zero, pow_zero, mul_one]
    exact hC_nn
  | succ k =>
    rw [qKoecherLeshchinerLHS_succ, norm_div, norm_mul]
    have hpow_le : ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ (k + 1) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hnum : ‖q ^ (k + 1) + q ^ (2 * (k + 1))‖ ≤ 2 * ‖q‖ ^ (k + 1) := by
      calc ‖q ^ (k + 1) + q ^ (2 * (k + 1))‖
          ≤ ‖q ^ (k + 1)‖ + ‖q ^ (2 * (k + 1))‖ := norm_add_le _ _
        _ = ‖q‖ ^ (k + 1) + ‖q‖ ^ (2 * (k + 1)) := by rw [norm_pow, norm_pow]
        _ ≤ ‖q‖ ^ (k + 1) + ‖q‖ ^ (k + 1) := by gcongr
        _ = 2 * ‖q‖ ^ (k + 1) := by ring
    have hden : ((1 - ‖q‖) / (1 + ‖q‖)) * δ ≤
        ‖qInt q (k + 1)‖ * ‖qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1)‖ :=
      mul_le_mul (norm_qInt_ge_of_norm_lt_one hq (Nat.succ_pos k))
        (hlb_x (k + 1) (Nat.succ_pos k)) hδ.le (norm_nonneg _)
    calc _ ≤ (2 * ‖q‖ ^ (k + 1)) / (((1 - ‖q‖) / (1 + ‖q‖)) * δ) :=
          div_le_div₀ (by positivity) hnum (mul_pos h1q hδ) hden
      _ = C * ‖q‖ ^ (k + 1) := by dsimp only [C]; ring

/-- Absolute summability of `Papers.arxiv_2511_18034.qKoecherLeshchinerLHS` for `‖q‖ < 1` and
non-pole `x`. -/
theorem summable_norm_qKoecherLeshchinerLHS {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    Summable fun k : ℕ ↦ ‖qKoecherLeshchinerLHS q x k‖ := by
  obtain ⟨C, _, hle⟩ := norm_qKoecherLeshchinerLHS_le hq hx
  exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hle

/-- Summability of `Papers.arxiv_2511_18034.qKoecherLeshchinerLHS` over any complete normed field
`𝕜` for `‖q‖ < 1` and non-pole `x`. -/
theorem summable_qKoecherLeshchinerLHS [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    Summable (qKoecherLeshchinerLHS q x) :=
  (summable_norm_qKoecherLeshchinerLHS hq hx).of_norm

private lemma norm_qKoecherLeshchinerRHS_le {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, ‖qKoecherLeshchinerRHS q x k‖ ≤ C * ‖q‖ ^ k := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  obtain ⟨δ, hδ, hlb_x⟩ := exists_tail_lb_qInt_sq_sub hq x hx
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let M : ℝ := (5 / (1 - ‖q‖) ^ 2 + ‖x‖ ^ 2) / δ *
    Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖)))
  let C : ℝ := (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * M
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [qKoecherLeshchinerRHS_zero, norm_zero, pow_zero, mul_one]
    exact hC_nn
  | succ k =>
    rw [qKoecherLeshchinerRHS_succ, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_pow, norm_mul, norm_pow, norm_div]
    have hpref : ‖q‖ ^ (k + 2).choose 2 /
        (‖qInt q (k + 1)‖ ^ 3 * ‖qBinom q (2 * (k + 1)) (k + 1)‖) ≤
        (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1) :=
      norm_qMarkovApery_prefix_le hq hc hbin k
    have h13 : ‖1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))‖ ≤ 5 :=
      norm_one_add_three_mul_add_le hq (k + 1)
    have hqInt_ub : ‖qInt q (k + 1)‖ ^ 2 ≤ (1 / (1 - ‖q‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_qInt_le_of_norm_lt_one hq (k + 1)) 2
    have hnum_mid : ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2 -
          x ^ 2 * q ^ (2 * (k + 1))‖ ≤
        5 / (1 - ‖q‖) ^ 2 + ‖x‖ ^ 2 := by
      have hq2k : ‖q‖ ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖_‖ ≤ ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2‖ +
              ‖x ^ 2 * q ^ (2 * (k + 1))‖ := norm_sub_le _ _
        _ = ‖1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))‖ * ‖qInt q (k + 1)‖ ^ 2 +
              ‖x‖ ^ 2 * ‖q‖ ^ (2 * (k + 1)) := by
            rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_pow]
        _ ≤ 5 * (1 / (1 - ‖q‖)) ^ 2 + ‖x‖ ^ 2 * 1 := by gcongr
        _ = 5 / (1 - ‖q‖) ^ 2 + ‖x‖ ^ 2 := by rw [div_pow, one_pow]; ring
    have hmid : ‖(1 + 3 * q ^ (k + 1) + q ^ (2 * (k + 1))) * qInt q (k + 1) ^ 2 -
          x ^ 2 * q ^ (2 * (k + 1))‖ /
          ‖qInt q (k + 1) ^ 2 - x ^ 2 * q ^ (k + 1)‖ ≤
        (5 / (1 - ‖q‖) ^ 2 + ‖x‖ ^ 2) / δ :=
      div_le_div₀ (by positivity) hnum_mid hδ (hlb_x (k + 1) (Nat.succ_pos k))
    have hprod := norm_prod_one_sub_sq_mul_qInt_sq_le_exp hq x k
    calc _ ≤ ((((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / c) * ‖q‖ ^ (k + 1)) *
            ((5 / (1 - ‖q‖) ^ 2 + ‖x‖ ^ 2) / δ) *
            Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))) :=
          mul_le_mul (mul_le_mul hpref hmid (by positivity) (by positivity)) hprod
            (norm_nonneg _) (by positivity)
      _ = C * ‖q‖ ^ (k + 1) := by dsimp only [C, M]; ring

/-- Absolute summability of `Papers.arxiv_2511_18034.qKoecherLeshchinerRHS` for `‖q‖ < 1` and
non-pole `x`. -/
theorem summable_norm_qKoecherLeshchinerRHS {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    Summable fun k : ℕ ↦ ‖qKoecherLeshchinerRHS q x k‖ := by
  obtain ⟨C, _, hle⟩ := norm_qKoecherLeshchinerRHS_le hq hx
  exact ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hle

/-- Summability of `Papers.arxiv_2511_18034.qKoecherLeshchinerRHS` over any complete normed field
`𝕜` for `‖q‖ < 1` and non-pole `x`. -/
theorem summable_qKoecherLeshchinerRHS [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    Summable (qKoecherLeshchinerRHS q x) :=
  (summable_norm_qKoecherLeshchinerRHS hq hx).of_norm

/-- Finite remainder sum of Tauraso's $q$-Koecher--Leshchiner generating function. -/
noncomputable def qKoecherLeshchinerRemainder (q x : 𝕜) (N : ℕ) : 𝕜 :=
  ∑ k ∈ Icc 1 N,
    ((-1 : 𝕜) ^ (k - 1) * q ^ (N * k + k - k.choose 2)) /
        (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
      ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2)

/-- The finite remainder `Papers.arxiv_2511_18034.qKoecherLeshchinerRemainder` tends to `0` as
`N → ∞` for every `q` with `‖q‖ < 1` and every `x : 𝕜`. -/
theorem tendsto_qKoecherLeshchiner_remainder_zero {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) :
    Tendsto (fun N : ℕ ↦ qKoecherLeshchinerRemainder q x N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hbin⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  let E : ℝ := Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖)))
  let B : ℝ := ((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2) * E
  have hB_nn : 0 ≤ B := by dsimp only [B, E]; positivity
  have hbound : ∀ N : ℕ, ‖qKoecherLeshchinerRemainder q x N‖ ≤
      (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) := by
    intro N
    rw [qKoecherLeshchinerRemainder]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Icc 1 N,
        ‖((-1 : 𝕜) ^ (k - 1) * q ^ (N * k + k - k.choose 2)) /
            (qInt q k ^ 3 * qBinom q N k * qBinom q (N + k) k) *
          ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2)‖ ≤
          B * ‖q‖ ^ (N / 2 + 1) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkN : k ≤ N := (mem_Icc.mp hk).2
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_mul, norm_mul, norm_pow]
      have hq_exp : ‖q‖ ^ (N * k + k - k.choose 2) ≤ ‖q‖ ^ (N / 2 + 1) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (div_two_add_one_le_remainder_exp hk1 hkN)
      have hden : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c * c ≤
          ‖qInt q k‖ ^ 3 * ‖qBinom q N k‖ * ‖qBinom q (N + k) k‖ :=
        mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk1) 3)
            (hbin N k hkN) hc.le (by positivity))
          (hbin (N + k) k (by omega)) hc.le (by positivity)
      have hfrac : ‖q‖ ^ (N * k + k - k.choose 2) /
            (‖qInt q k‖ ^ 3 * ‖qBinom q N k‖ * ‖qBinom q (N + k) k‖) ≤
          (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) := by
        calc _ ≤ ‖q‖ ^ (N / 2 + 1) / (((1 - ‖q‖) / (1 + ‖q‖)) ^ 3 * c * c) :=
              div_le_div₀ (by positivity) hq_exp (mul_pos (mul_pos (pow_pos h1q 3) hc) hc) hden
          _ = (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) := by
              rw [div_pow]; field_simp
      calc _ ≤ (((1 + ‖q‖) / (1 - ‖q‖)) ^ 3 / (c ^ 2)) * ‖q‖ ^ (N / 2 + 1) * E :=
            mul_le_mul hfrac (norm_prod_one_sub_sq_mul_qInt_sq_le_exp hq x (k - 1))
              (norm_nonneg _) (by positivity)
        _ = B * ‖q‖ ^ (N / 2 + 1) := by dsimp only [B]; ring
    calc ∑ k ∈ Icc 1 N, _ ≤ ∑ _k ∈ Icc 1 N, B * ‖q‖ ^ (N / 2 + 1) := sum_le_sum hterm
      _ = (N : ℝ) * B * ‖q‖ ^ (N / 2 + 1) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_mul_q_pow_div_two_zero hq B hB_nn)

/-- Infinite $q$-Koecher--Leshchiner generating function identity (`qKLgf.tex` lines 106–110) in
`HasSum` form over any complete normed field `𝕜` for `‖q‖ < 1` and all `x : 𝕜` avoiding the poles
`qInt q k ^ 2 - x ^ 2 * q ^ k = 0` (`k ≥ 1`). -/
theorem hasSum_qKoecherLeshchiner [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    HasSum (qKoecherLeshchinerLHS q x) (∑' k : ℕ, qKoecherLeshchinerRHS q x k) := by
  have hsL := summable_qKoecherLeshchinerLHS hq hx
  have hsR := summable_qKoecherLeshchinerRHS hq hx
  have hlimL : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qKoecherLeshchinerLHS q x k)
      atTop (𝓝 (∑' k : ℕ, qKoecherLeshchinerLHS q x k)) :=
    hsL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlimR : Tendsto (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qKoecherLeshchinerRHS q x k -
      qKoecherLeshchinerRemainder q x N) atTop (𝓝 (∑' k : ℕ, qKoecherLeshchinerRHS q x k - 0)) :=
    (hsR.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      (tendsto_qKoecherLeshchiner_remainder_zero hq x)
  rw [sub_zero] at hlimR
  have heq : (fun N : ℕ ↦ ∑ k ∈ range (N + 1), qKoecherLeshchinerLHS q x k) =
      fun N : ℕ ↦ ∑ k ∈ range (N + 1), qKoecherLeshchinerRHS q x k -
        qKoecherLeshchinerRemainder q x N := by
    ext N
    rw [← sum_Icc_one_eq_sum_range_succ _ N (qKoecherLeshchinerLHS_zero q x),
      ← sum_Icc_one_eq_sum_range_succ _ N (qKoecherLeshchinerRHS_zero q x)]
    have hqInt : ∀ j ∈ Icc 1 (2 * N), qInt q j ≠ 0 := fun j hj ↦
      qInt_ne_zero_of_norm_lt_one hq (mem_Icc.mp hj).1
    have hfin := finite_qKoecherLeshchiner q x N hqInt fun k hk ↦ hx k (mem_Icc.mp hk).1
    have hL : ∑ k ∈ Icc 1 N, qKoecherLeshchinerLHS q x k =
        ∑ k ∈ Icc 1 N, (q ^ k + q ^ (2 * k)) / (qInt q k * (qInt q k ^ 2 - x ^ 2 * q ^ k)) :=
      sum_congr rfl fun k hk ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
    have hR : ∑ k ∈ Icc 1 N, qKoecherLeshchinerRHS q x k =
        ∑ k ∈ Icc 1 N,
          ((-1 : 𝕜) ^ (k - 1) * q ^ (k + 1).choose 2) / (qInt q k ^ 3 * qBinom q (2 * k) k) *
            (((1 + 3 * q ^ k + q ^ (2 * k)) * qInt q k ^ 2 - x ^ 2 * q ^ (2 * k)) /
              (qInt q k ^ 2 - x ^ 2 * q ^ k)) *
            ∏ m ∈ Icc 1 (k - 1), (1 - x ^ 2 * q ^ m / qInt q m ^ 2) :=
      sum_congr rfl fun k hk ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
    rw [hL, hR, qKoecherLeshchinerRemainder]
    exact hfin
  rw [heq] at hlimL
  have htsum := tendsto_nhds_unique hlimL hlimR
  rw [← htsum]
  exact hsL.hasSum

/-- Infinite $q$-Koecher--Leshchiner generating function identity (`qKLgf.tex` lines 106–110) over
any complete normed field `𝕜` for `‖q‖ < 1` and all non-pole `x : 𝕜`. -/
theorem tsum_qKoecherLeshchiner [CompleteSpace 𝕜] {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, 1 ≤ k → qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0) :
    ∑' k : ℕ, qKoecherLeshchinerLHS q x k = ∑' k : ℕ, qKoecherLeshchinerRHS q x k :=
  (hasSum_qKoecherLeshchiner hq hx).tsum_eq

/-- Automatic non-pole condition: `‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)` implies
`qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0` for all `k ≥ 1`. -/
theorem qInt_sq_sub_mul_pow_ne_zero_of_norm_lt {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < (1 - ‖q‖) / (1 + ‖q‖)) {k : ℕ} (hk : 1 ≤ k) :
    qInt q k ^ 2 - x ^ 2 * q ^ k ≠ 0 := by
  have h1q : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  have hlt : ‖x ^ 2 * q ^ k‖ < ‖qInt q k ^ 2‖ := by
    calc ‖x ^ 2 * q ^ k‖ = ‖x‖ ^ 2 * ‖q‖ ^ k := by rw [norm_mul, norm_pow, norm_pow]
      _ ≤ ‖x‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (sq_nonneg _)
      _ = ‖x‖ ^ 2 := mul_one _
      _ < ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg x) two_ne_zero
      _ ≤ ‖qInt q k‖ ^ 2 := pow_le_pow_left₀ h1q.le (norm_qInt_ge_of_norm_lt_one hq hk) 2
      _ = ‖qInt q k ^ 2‖ := (norm_pow _ 2).symm
  exact sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hlt]

end InfiniteQKoecherLeshchiner

section Witnesses

/-- Non-vacuity benchmark for `Papers.arxiv_2511_18034.tsum_qMarkovApery` at $q = 1 / 2$ and
$r = 1$ over `ℝ`: the identity holds unconditionally on `‖q‖ < 1`, and its sum strictly exceeds
$1 / 3$ (the $k = 1$ term alone is $3 / 8$). -/
theorem infinite_qMarkovApery_half_one_witness :
    ∑' k : ℕ, qMarkovAperyLHS (1 / 2 : ℝ) 1 k = ∑' k : ℕ, qMarkovAperyRHS (1 / 2 : ℝ) 1 k ∧
      1 / 3 < ∑' k : ℕ, qMarkovAperyLHS (1 / 2 : ℝ) 1 k := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs := summable_qMarkovAperyLHS hq 1
  have hnonneg : ∀ k : ℕ, 0 ≤ qMarkovAperyLHS (1 / 2 : ℝ) 1 k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [qMarkovAperyLHS_succ]
      have hqint : 0 < qInt (1 / 2 : ℝ) (k + 1) := QCalculus.qInt_pos (by norm_num) (Nat.succ_pos k)
      positivity
  have h12 : ∑ k ∈ range 3, qMarkovAperyLHS (1 / 2 : ℝ) 1 k ≤
      ∑' k : ℕ, qMarkovAperyLHS (1 / 2 : ℝ) 1 k :=
    hs.sum_le_tsum (range 3) fun k _ ↦ hnonneg k
  have hval : 1 / 3 < ∑ k ∈ range 3, qMarkovAperyLHS (1 / 2 : ℝ) 1 k := by
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    simp only [qMarkovAperyLHS_zero, qMarkovAperyLHS_succ]
    norm_num [qInt_succ]
  exact ⟨tsum_qMarkovApery hq 1, hval.trans_le h12⟩

/-- Non-vacuity benchmark for `Papers.arxiv_2511_18034.tsum_qKoecherLeshchiner` and
`Papers.arxiv_2511_18034.qInt_sq_sub_mul_pow_ne_zero_of_norm_lt` at $q = 1 / 2$ and
$x = 1 / 4$ over `ℝ`: both sides agree and strictly exceed $1 / 2$. -/
theorem infinite_qKoecherLeshchiner_half_quarter_witness :
    ∑' k : ℕ, qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) k =
        ∑' k : ℕ, qKoecherLeshchinerRHS (1 / 2 : ℝ) (1 / 4 : ℝ) k ∧
      1 / 2 < ∑' k : ℕ, qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) k := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hx_lt : ‖(1 / 4 : ℝ)‖ < (1 - ‖(1 / 2 : ℝ)‖) / (1 + ‖(1 / 2 : ℝ)‖) := by norm_num
  have hx : ∀ k : ℕ, 1 ≤ k → qInt (1 / 2 : ℝ) k ^ 2 - (1 / 4 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k ≠ 0 :=
    fun k hk ↦ qInt_sq_sub_mul_pow_ne_zero_of_norm_lt hq hx_lt hk
  have hs := summable_qKoecherLeshchinerLHS hq hx
  have hnonneg : ∀ k : ℕ, 0 ≤ qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k =>
      rw [qKoecherLeshchinerLHS_succ]
      have hqint_ge1 : (1 : ℝ) ≤ qInt (1 / 2 : ℝ) (k + 1) := one_le_qInt_succ (by norm_num) k
      have hqpow_le1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hden : 0 < qInt (1 / 2 : ℝ) (k + 1) ^ 2 - (1 / 4 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        nlinarith
      positivity
  have h1 : qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) 1 ≤
      ∑' k : ℕ, qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) k :=
    hs.le_tsum 1 fun k _ ↦ hnonneg k
  have hval : 1 / 2 < qKoecherLeshchinerLHS (1 / 2 : ℝ) (1 / 4 : ℝ) 1 := by
    rw [qKoecherLeshchinerLHS_succ]
    norm_num [qInt_succ]
  exact ⟨tsum_qKoecherLeshchiner hq hx, hval.trans_le h1⟩

end Witnesses

end Papers.arxiv_2511_18034
