module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "Just another method for
   generating series of even powers of number Pi", arXiv:2503.11422 (v1),
   https://arxiv.org/abs/2503.11422v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11422.NestedSeriesCoeffs

/-! # Series Representations for Even Powers of Pi

This module formalizes the main theorems, explicit low-order series, and comparison-test
convergence bounds of Section 3 (and the Abstract) of Alois Schiessl,
*Just another method for generating series of even powers of number Pi* (`arXiv:2503.11422v1`):

1. General identity for all $n \in \mathbb{N}$:
   $$\frac{1}{(2n)!}\left(\frac{\pi}{2}\right)^{2n}
     = \sum_{\ell_n = n}^{\infty} \sum_{\ell_{n-1} = n-1}^{\ell_n - 1} \cdots
       \sum_{\ell_1 = 1}^{\ell_2 - 1} \prod_{j=1}^{n} \frac{1}{(2\ell_j - 1)^2}.$$
2. Explicit unfolded nested series for $n = 1, 2, 3, 4, 5$
   (for $\pi^2, \pi^4, \pi^6, \pi^8, \pi^{10}$).
3. Full iterated odd-reciprocal-square product series
   $$\sum_{\ell_n = 1}^{\infty} \cdots \sum_{\ell_1 = 1}^{\infty}
     \prod_{j=1}^{n} \frac{1}{(2\ell_j - 1)^2} = \left(\frac{\pi^2}{8}\right)^n$$
   and the strict comparison inequality
   $$\mathrm{infNestedOddRecipSq}(n) < \left(\frac{\pi^2}{8}\right)^n \qquad (n \ge 2).$$

## Main declarations

- `Papers.arxiv_2503_11422.one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq`:
  general series identity for $\frac{1}{(2n)!}(\frac{\pi}{2})^{2n}$.
- `Papers.arxiv_2503_11422.pi_sq_div_eight_eq_tsum`: $n = 1$ identity ($\pi^2 / 8$).
- `Papers.arxiv_2503_11422.pi_pow_four_series`: $n = 2$ double series ($\pi^4 / (4! \cdot 2^4)$).
- `Papers.arxiv_2503_11422.pi_pow_six_series`: $n = 3$ triple series ($\pi^6 / (6! \cdot 2^6)$).
- `Papers.arxiv_2503_11422.pi_pow_eight_series`: $n = 4$ quadruple series.
- `Papers.arxiv_2503_11422.pi_pow_ten_series`: $n = 5$ quintuple series.
- `Papers.arxiv_2503_11422.fullOddRecipSqIterated`: full $n$-fold iterated series over
  $(\ell_1, \dots, \ell_n) \in \{1, 2, \dots\}^n$.
- `Papers.arxiv_2503_11422.fullOddRecipSqIterated_eq_pow`: evaluation as $(\pi^2 / 8)^n$.
- `Papers.arxiv_2503_11422.infNestedOddRecipSq_lt_pow_pi_sq_div_eight`: strict comparison test
  bound for all $n \ge 2$.

## Source correspondence

- `main.tex` lines 35–55 (Abstract; German lines 805–832).
- `main.tex` lines 401–432, 478–502, 565–631 (Section 3 series
  identities; German lines 1201–1233, 1281–1306, 1359–1430).
- `main.tex` lines 632–749 (Section 3 convergence and comparison
  test; German lines 1431–1551).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11422

section MainSeries

/-- Main theorem (Section 3 of the paper): for every $n \in \mathbb{N}$,
$$\frac{1}{(2n)!}\left(\frac{\pi}{2}\right)^{2n} = \mathrm{infNestedOddRecipSq}(n).$$ -/
theorem one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq (n : ℕ) :
    1 / ((2 * n).factorial : ℝ) * (Real.pi / 2) ^ (2 * n) = infNestedOddRecipSq n := by
  have h := pi_pow_two_mul_div_factorial_eq_two_pow_mul_infNestedOddRecipSq n
  have h2 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  calc
    1 / ((2 * n).factorial : ℝ) * (Real.pi / 2) ^ (2 * n)
      = (Real.pi ^ (2 * n) / ((2 * n).factorial : ℝ)) / (2 : ℝ) ^ (2 * n) := by
          rw [div_pow]
          ring
    _ = ((2 : ℝ) ^ (2 * n) * infNestedOddRecipSq n) / (2 : ℝ) ^ (2 * n) := by rw [h]
    _ = infNestedOddRecipSq n := mul_div_cancel_left₀ _ h2

/-- Positivity of `infNestedOddRecipSq n` for every $n \in \mathbb{N}$. -/
theorem infNestedOddRecipSq_pos (n : ℕ) : 0 < infNestedOddRecipSq n := by
  rw [← one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : (0 : ℝ) < ((2 * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
  positivity

/-- Explicit series for $n = 1$ (Abstract and Section 3 of the paper):
$$\frac{1}{2!}\left(\frac{\pi}{2}\right)^2
  = \sum_{\ell_1 = 1}^{\infty} \frac{1}{(2\ell_1 - 1)^2}.$$ -/
theorem one_div_two_factorial_mul_pi_div_two_sq :
    1 / ((2 : ℕ).factorial : ℝ) * (Real.pi / 2) ^ 2 =
      ∑' l₁ : ℕ, 1 / (2 * ((l₁ + 1 : ℕ) : ℝ) - 1) ^ 2 := by
  rw [one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq 1, infNestedOddRecipSq_succ]
  refine tsum_congr fun l₁ => ?_
  rw [nestedSum_zero, one_mul, oddRecipSq_def]

/-- Basel-type odd-square series $\pi^2 / 8 = \sum_{\ell_1 = 1}^{\infty} (2\ell_1 - 1)^{-2}$
(Section 3 of the paper). -/
theorem pi_sq_div_eight_eq_tsum :
    Real.pi ^ 2 / 8 = ∑' l₁ : ℕ, 1 / (2 * ((l₁ + 1 : ℕ) : ℝ) - 1) ^ 2 := by
  have h := one_div_two_factorial_mul_pi_div_two_sq
  have h2 : (2 : ℕ).factorial = 2 := by decide
  rw [h2] at h
  linarith [show (1 : ℝ) / ((2 : ℕ) : ℝ) * (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 8 by norm_num; ring]

/-- Explicit double series for $n = 2$ (Abstract and Section 3 of the paper):
$$\frac{1}{4!}\left(\frac{\pi}{2}\right)^4
  = \sum_{\ell_2 = 2}^{\infty} \sum_{\ell_1 = 1}^{\ell_2 - 1}
    \frac{1}{(2\ell_1 - 1)^2 (2\ell_2 - 1)^2}.$$ -/
theorem pi_pow_four_series :
    1 / ((4 : ℕ).factorial : ℝ) * (Real.pi / 2) ^ 4 =
      ∑' l₂ : ℕ, ∑ l₁ ∈ Finset.Icc 1 (l₂ + 1),
        1 / ((2 * (l₁ : ℝ) - 1) ^ 2 * (2 * ((l₂ + 2 : ℕ) : ℝ) - 1) ^ 2) := by
  rw [one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq 2, infNestedOddRecipSq_succ]
  refine tsum_congr fun l₂ => ?_
  rw [nestedSum_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [oddRecipSq_def, oddRecipSq_def, one_div_mul_one_div]

/-- Explicit triple series for $n = 3$ (Abstract and Section 3 of the paper):
$$\frac{1}{6!}\left(\frac{\pi}{2}\right)^6
  = \sum_{\ell_3 = 3}^{\infty} \sum_{\ell_2 = 2}^{\ell_3 - 1} \sum_{\ell_1 = 1}^{\ell_2 - 1}
    \frac{1}{(2\ell_1 - 1)^2 (2\ell_2 - 1)^2 (2\ell_3 - 1)^2}.$$ -/
theorem pi_pow_six_series :
    1 / ((6 : ℕ).factorial : ℝ) * (Real.pi / 2) ^ 6 =
      ∑' l₃ : ℕ, ∑ l₂ ∈ Finset.Icc 2 (l₃ + 2), ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1),
        1 / ((2 * (l₁ : ℝ) - 1) ^ 2 * (2 * (l₂ : ℝ) - 1) ^ 2 *
          (2 * ((l₃ + 3 : ℕ) : ℝ) - 1) ^ 2) := by
  rw [one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq 3, infNestedOddRecipSq_succ]
  refine tsum_congr fun l₃ => ?_
  rw [nestedSum_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  rw [oddRecipSq_def, oddRecipSq_def, oddRecipSq_def, one_div_mul_one_div, one_div_mul_one_div]

/-- Explicit quadruple series for $n = 4$ (Section 3 of the paper):
$$\frac{1}{8!}\left(\frac{\pi}{2}\right)^8
  = \sum_{\ell_4 = 4}^{\infty} \sum_{\ell_3 = 3}^{\ell_4 - 1} \sum_{\ell_2 = 2}^{\ell_3 - 1}
    \sum_{\ell_1 = 1}^{\ell_2 - 1}
    \frac{1}{(2\ell_1 - 1)^2 (2\ell_2 - 1)^2 (2\ell_3 - 1)^2 (2\ell_4 - 1)^2}.$$ -/
theorem pi_pow_eight_series :
    1 / ((8 : ℕ).factorial : ℝ) * (Real.pi / 2) ^ 8 =
      ∑' l₄ : ℕ, ∑ l₃ ∈ Finset.Icc 3 (l₄ + 3), ∑ l₂ ∈ Finset.Icc 2 (l₃ - 1),
        ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1),
          1 / ((2 * (l₁ : ℝ) - 1) ^ 2 * (2 * (l₂ : ℝ) - 1) ^ 2 *
            (2 * (l₃ : ℝ) - 1) ^ 2 * (2 * ((l₄ + 4 : ℕ) : ℝ) - 1) ^ 2) := by
  rw [one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq 4, infNestedOddRecipSq_succ]
  refine tsum_congr fun l₄ => ?_
  rw [nestedSum_three, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₃ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  simp only [oddRecipSq_def, one_div_mul_one_div]

/-- Explicit quintuple series for $n = 5$ (Section 3 of the paper):
$$\frac{1}{10!}\left(\frac{\pi}{2}\right)^{10}
  = \sum_{\ell_5 = 5}^{\infty} \sum_{\ell_4 = 4}^{\ell_5 - 1} \sum_{\ell_3 = 3}^{\ell_4 - 1}
    \sum_{\ell_2 = 2}^{\ell_3 - 1} \sum_{\ell_1 = 1}^{\ell_2 - 1}
    \frac{1}{(2\ell_1 - 1)^2 (2\ell_2 - 1)^2 (2\ell_3 - 1)^2 (2\ell_4 - 1)^2 (2\ell_5 - 1)^2}.$$ -/
theorem pi_pow_ten_series :
    1 / ((10 : ℕ).factorial : ℝ) * (Real.pi / 2) ^ 10 =
      ∑' l₅ : ℕ, ∑ l₄ ∈ Finset.Icc 4 (l₅ + 4), ∑ l₃ ∈ Finset.Icc 3 (l₄ - 1),
        ∑ l₂ ∈ Finset.Icc 2 (l₃ - 1), ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1),
          1 / ((2 * (l₁ : ℝ) - 1) ^ 2 * (2 * (l₂ : ℝ) - 1) ^ 2 *
            (2 * (l₃ : ℝ) - 1) ^ 2 * (2 * (l₄ : ℝ) - 1) ^ 2 *
            (2 * ((l₅ + 5 : ℕ) : ℝ) - 1) ^ 2) := by
  rw [one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq 5, infNestedOddRecipSq_succ]
  refine tsum_congr fun l₅ => ?_
  rw [nestedSum_four, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₄ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₃ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  simp only [oddRecipSq_def, one_div_mul_one_div]

end MainSeries

section ComparisonTest

/-- The full $n$-fold iterated series
$$\sum_{\ell_n = 1}^{\infty} \cdots \sum_{\ell_1 = 1}^{\infty}
  \prod_{j=1}^{n} \frac{1}{(2\ell_j - 1)^2}$$
used as the majorant series in Section 3 of the paper. -/
noncomputable def fullOddRecipSqIterated : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑' l : ℕ, fullOddRecipSqIterated n * oddRecipSq (l + 1)

@[simp]
theorem fullOddRecipSqIterated_zero : fullOddRecipSqIterated 0 = 1 := by
  simp [fullOddRecipSqIterated]

theorem fullOddRecipSqIterated_succ (n : ℕ) :
    fullOddRecipSqIterated (n + 1) =
      ∑' l : ℕ, fullOddRecipSqIterated n * oddRecipSq (l + 1) := by
  simp [fullOddRecipSqIterated]

/-- Evaluation of the full $n$-fold iterated series as $(\pi^2 / 8)^n$
(Section 3 of the paper). -/
theorem fullOddRecipSqIterated_eq_pow (n : ℕ) :
    fullOddRecipSqIterated n = (Real.pi ^ 2 / 8) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [fullOddRecipSqIterated_succ, tsum_mul_left, ih]
      have h1 : (∑' l : ℕ, oddRecipSq (l + 1)) = Real.pi ^ 2 / 8 := by
        rw [pi_sq_div_eight_eq_tsum]
        refine tsum_congr fun l => ?_
        rw [oddRecipSq_def]
      rw [h1, ← pow_succ]

/-- Explicit 2-fold majorant series $(\pi^2 / 8)^2$ (Section 3 of the paper). -/
theorem fullOddRecipSqIterated_two :
    ∑' l₂ : ℕ, ∑' l₁ : ℕ,
      1 / ((2 * ((l₁ + 1 : ℕ) : ℝ) - 1) ^ 2 * (2 * ((l₂ + 1 : ℕ) : ℝ) - 1) ^ 2) =
      (Real.pi ^ 2 / 8) ^ 2 := by
  rw [← fullOddRecipSqIterated_eq_pow 2, fullOddRecipSqIterated_succ,
    fullOddRecipSqIterated_succ, fullOddRecipSqIterated_zero]
  refine tsum_congr fun l₂ => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun l₁ => ?_
  rw [one_mul, oddRecipSq_def, oddRecipSq_def, one_div_mul_one_div]

/-- Explicit 3-fold majorant series $(\pi^2 / 8)^3$ (Section 3 of the paper). -/
theorem fullOddRecipSqIterated_three :
    ∑' l₃ : ℕ, ∑' l₂ : ℕ, ∑' l₁ : ℕ,
      1 / ((2 * ((l₁ + 1 : ℕ) : ℝ) - 1) ^ 2 * (2 * ((l₂ + 1 : ℕ) : ℝ) - 1) ^ 2 *
        (2 * ((l₃ + 1 : ℕ) : ℝ) - 1) ^ 2) =
      (Real.pi ^ 2 / 8) ^ 3 := by
  rw [← fullOddRecipSqIterated_eq_pow 3, fullOddRecipSqIterated_succ,
    fullOddRecipSqIterated_succ, fullOddRecipSqIterated_succ, fullOddRecipSqIterated_zero]
  refine tsum_congr fun l₃ => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun l₂ => ?_
  have hinner :
      (∑' l₁ : ℕ, 1 / ((2 * ((l₁ + 1 : ℕ) : ℝ) - 1) ^ 2 * (2 * ((l₂ + 1 : ℕ) : ℝ) - 1) ^ 2 *
        (2 * ((l₃ + 1 : ℕ) : ℝ) - 1) ^ 2)) =
      (∑' l₁ : ℕ, (1 * oddRecipSq (l₁ + 1)) * oddRecipSq (l₂ + 1)) * oddRecipSq (l₃ + 1) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun l₁ => ?_
    rw [one_mul, oddRecipSq_def, oddRecipSq_def, oddRecipSq_def,
      one_div_mul_one_div, one_div_mul_one_div]
  rw [hinner]
  congr 1
  rw [← tsum_mul_right]

private lemma nestedSum_oddRecipSq_le_tsum_pow (M n : ℕ) :
    nestedSum M n oddRecipSq ≤ (Real.pi ^ 2 / 8) ^ n := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
      rw [nestedSum_succ, pow_succ]
      have hterm : ∀ l ∈ Finset.Icc (n + 1) M,
          nestedSum (l - 1) n oddRecipSq * oddRecipSq l ≤
            (Real.pi ^ 2 / 8) ^ n * oddRecipSq l := by
        intro l _
        exact mul_le_mul_of_nonneg_right (ih (l - 1)) (oddRecipSq_nonneg l)
      have hsub : Finset.Icc (n + 1) M ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_left (by omega)
      calc
        ∑ l ∈ Finset.Icc (n + 1) M, nestedSum (l - 1) n oddRecipSq * oddRecipSq l
          ≤ ∑ l ∈ Finset.Icc (n + 1) M, (Real.pi ^ 2 / 8) ^ n * oddRecipSq l :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ l ∈ Finset.Icc 1 M, (Real.pi ^ 2 / 8) ^ n * oddRecipSq l :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
                mul_nonneg (by positivity) (oddRecipSq_nonneg l)
        _ = (Real.pi ^ 2 / 8) ^ n * ∑ l ∈ Finset.Icc 1 M, oddRecipSq l := by
              rw [← Finset.mul_sum]
        _ ≤ (Real.pi ^ 2 / 8) ^ n * (Real.pi ^ 2 / 8) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
                ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
              rw [← hico, Finset.sum_Ico_eq_sum_range, pi_sq_div_eight_eq_tsum]
              have h1 :
                  ∑ k ∈ Finset.range (M + 1 - 1), oddRecipSq (1 + k) =
                    ∑ k ∈ Finset.range M, 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
                rw [Nat.add_sub_cancel]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [oddRecipSq_def]
                ring_nf
              rw [h1]
              exact Summable.sum_le_tsum (Finset.range M)
                (fun k _ => by positivity)
                (by simpa [oddRecipSq_def] using summable_oddRecipSq_shift)

/-- Non-strict majorant bound `infNestedOddRecipSq n ≤ (π^2 / 8)^n` for all $n \in \mathbb{N}$. -/
theorem infNestedOddRecipSq_le_pow_pi_sq_div_eight (n : ℕ) :
    infNestedOddRecipSq n ≤ (Real.pi ^ 2 / 8) ^ n :=
  le_of_tendsto' (tendsto_nestedSum_oddRecipSq n) (fun M => nestedSum_oddRecipSq_le_tsum_pow M n)

/-- Strict comparison bound (Section 3 of the paper): for all $n \ge 2$,
$$\mathrm{infNestedOddRecipSq}(n) < \left(\frac{\pi^2}{8}\right)^n.$$ -/
theorem infNestedOddRecipSq_lt_pow_pi_sq_div_eight {n : ℕ} (hn : 2 ≤ n) :
    infNestedOddRecipSq n < (Real.pi ^ 2 / 8) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, infNestedOddRecipSq_succ]
  have h_sum1 : Summable (fun m : ℕ => nestedSum (m + (k + 1)) (k + 1) oddRecipSq *
      oddRecipSq (m + (k + 1) + 1)) :=
    summable_nestedSum_oddRecipSq_mul (k + 1)
  have h_sum2 : Summable (fun m : ℕ => (Real.pi ^ 2 / 8) ^ (k + 1) *
      oddRecipSq (m + (k + 1) + 1)) := by
    have hcomp : Summable (fun m : ℕ => oddRecipSq ((m + (k + 1)) + 1)) :=
      summable_oddRecipSq_shift.comp_injective
        (fun _ _ (h : _ + (k + 1) = _ + (k + 1)) => Nat.add_right_cancel h)
    obtain ⟨a, ha⟩ := hcomp
    exact ⟨(Real.pi ^ 2 / 8) ^ (k + 1) * a, ha.mul_left _⟩
  have h_le : ∀ m : ℕ,
      nestedSum (m + (k + 1)) (k + 1) oddRecipSq * oddRecipSq (m + (k + 1) + 1) ≤
        (Real.pi ^ 2 / 8) ^ (k + 1) * oddRecipSq (m + (k + 1) + 1) := by
    intro m
    exact mul_le_mul_of_nonneg_right (nestedSum_oddRecipSq_le_tsum_pow (m + (k + 1)) (k + 1))
      (oddRecipSq_nonneg _)
  have h_lt0 :
      nestedSum (0 + (k + 1)) (k + 1) oddRecipSq * oddRecipSq (0 + (k + 1) + 1) <
        (Real.pi ^ 2 / 8) ^ (k + 1) * oddRecipSq (0 + (k + 1) + 1) := by
    have hpos_odd : 0 < oddRecipSq (0 + (k + 1) + 1) := by
      rw [oddRecipSq_def]
      have : (1 : ℝ) < (2 * ((0 + (k + 1) + 1 : ℕ) : ℝ) - 1) := by
        have hk : (2 : ℝ) ≤ ((0 + (k + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ 0 + (k + 1) + 1)
        linarith
      positivity
    refine mul_lt_mul_of_pos_right ?_ hpos_odd
    simp only [Nat.zero_add]
    have h1 : nestedSum (k + 1) (k + 1) oddRecipSq ≤
        (∑ l ∈ Finset.Icc 1 (k + 1), oddRecipSq l) ^ (k + 1) := by
      clear hpos_odd h_le h_sum1 h_sum2 hn
      induction k with
      | zero => simp [nestedSum_one]
      | succ k ih =>
          rw [nestedSum_succ, pow_succ]
          calc
            ∑ l ∈ Finset.Icc (k + 2) (k + 2), nestedSum (l - 1) (k + 1) oddRecipSq * oddRecipSq l
              = nestedSum (k + 1) (k + 1) oddRecipSq * oddRecipSq (k + 2) := by
                  simp [Finset.Icc_self]
            _ ≤ (∑ j ∈ Finset.Icc 1 (k + 1), oddRecipSq j) ^ (k + 1) * oddRecipSq (k + 2) :=
                  mul_le_mul_of_nonneg_right ih (oddRecipSq_nonneg _)
            _ ≤ (∑ j ∈ Finset.Icc 1 (k + 2), oddRecipSq j) ^ (k + 1) *
                  ∑ l ∈ Finset.Icc 1 (k + 2), oddRecipSq l := by
                  have hsub_sum :
                      ∑ j ∈ Finset.Icc 1 (k + 1), oddRecipSq j ≤
                        ∑ j ∈ Finset.Icc 1 (k + 2), oddRecipSq j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
                      fun _ _ _ => oddRecipSq_nonneg _
                  have hmem_sum :
                      oddRecipSq (k + 2) ≤ ∑ l ∈ Finset.Icc 1 (k + 2), oddRecipSq l :=
                    Finset.single_le_sum (f := oddRecipSq) (fun _ _ => oddRecipSq_nonneg _)
                      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
                  exact mul_le_mul
                    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _) hsub_sum _)
                    hmem_sum (oddRecipSq_nonneg _)
                    (pow_nonneg (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _) _)
    have h2 : ∑ l ∈ Finset.Icc 1 (k + 1), oddRecipSq l < Real.pi ^ 2 / 8 := by
      have hico : Finset.Ico 1 (k + 2) = Finset.Icc 1 (k + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [← hico, Finset.sum_Ico_eq_sum_range, pi_sq_div_eight_eq_tsum]
      have hk2 : k + 2 - 1 = k + 1 := by omega
      rw [hk2]
      have hshift :
          ∑ m ∈ Finset.range (k + 1), oddRecipSq (1 + m) =
            ∑ m ∈ Finset.range (k + 1), 1 / (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [oddRecipSq_def]
        ring_nf
      rw [hshift]
      have hsum_s : Summable (fun m : ℕ => (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1) ^ 2) := by
        simpa [oddRecipSq_def] using summable_oddRecipSq_shift
      have hsplit := hsum_s.sum_add_tsum_nat_add (k + 1)
      have htail_pos : 0 < ∑' m : ℕ, (1 : ℝ) / (2 * ((m + (k + 1) + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        have hcomp_tail :
            Summable (fun m : ℕ => (1 : ℝ) / (2 * ((m + (k + 1) + 1 : ℕ) : ℝ) - 1) ^ 2) := by
          have h := hsum_s.comp_injective
            (fun _ _ (h : _ + (k + 1) = _ + (k + 1)) => Nat.add_right_cancel h)
          simpa [Function.comp_def, add_right_comm] using h
        have h0_pos :
            0 < (1 : ℝ) / (2 * ((0 + (k + 1) + 1 : ℕ) : ℝ) - 1) ^ 2 := by
          have : (1 : ℝ) < (2 * ((0 + (k + 1) + 1 : ℕ) : ℝ) - 1) := by
            have hk : (2 : ℝ) ≤ ((0 + (k + 1) + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ 0 + (k + 1) + 1)
            linarith
          positivity
        exact h0_pos.trans_le (hcomp_tail.le_tsum 0 (fun _ _ => by positivity))
      linarith
    exact h1.trans_lt (pow_lt_pow_left₀ h2
      (Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _) (Nat.succ_ne_zero k))
  have h_strict := h_sum1.tsum_lt_tsum h_le h_lt0 h_sum2
  refine h_strict.trans_le ?_
  rw [tsum_mul_left, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_tail_le :
      ∑' m : ℕ, oddRecipSq (m + (k + 1) + 1) ≤ ∑' m : ℕ, oddRecipSq (m + 1) := by
    have hsplit := summable_oddRecipSq_shift.sum_add_tsum_nat_add (k + 1)
    have hpos : 0 ≤ ∑ i ∈ Finset.range (k + 1), oddRecipSq (i + 1) :=
      Finset.sum_nonneg fun _ _ => oddRecipSq_nonneg _
    have htsum :
        (∑' m : ℕ, oddRecipSq (m + (k + 1) + 1)) = ∑' m : ℕ, oddRecipSq ((m + (k + 1)) + 1) :=
      tsum_congr fun m => by ring_nf
    linarith
  refine h_tail_le.trans_eq ?_
  rw [pi_sq_div_eight_eq_tsum]
  refine tsum_congr fun m => ?_
  rw [oddRecipSq_def]

end ComparisonTest

end Papers.arxiv_2503_11422
