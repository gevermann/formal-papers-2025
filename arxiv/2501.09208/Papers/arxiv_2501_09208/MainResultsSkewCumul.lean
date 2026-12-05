module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.SkewGeneratingFunctions
public import Papers.arxiv_2501_09208.CoeffStraight
public import Papers.arxiv_2501_09208.CoeffSkewCumul

/-!
# Cumulative Skew-Shape Enumeration Theorems (Section 1 & Section 10: Theorem 7 and Remark (1.10))

This file formalizes Theorem 7 (Equations `(1.8)` and `(1.9)`) and Remark `(1.10)` of Christian
Krattenthaler's *Refined enumeration of two-rowed set-valued standard tableaux via two-coloured
Motzkin paths* (`arXiv:2501.09208v2`, lines 2263–2337 and 5383–5397), combining Lemma 8
(`TableauxMotzkin`), Proposition 10 specialized at `x = y = α = 1` (`SkewGeneratingFunctions`),
Lemma 12 (`CoeffStraight`), and Lemmas 29–36 (`CoeffSkewCumul`).

All cumulative sums over the second-row length `e : ℕ` are finitely supported on `e ≤ n`
(`isEmpty_skewSetValuedStandardTableau_of_lt`, `sum_card_skewTableaux_range_eq`), and all
internal `k`-sums are finitely supported on `k ≤ n` (`zchoose_sub_sub_eq_zero_of_lt`,
`sum_Icc_eq_of_gt_zero`).

## Main declarations

* `Papers.arxiv_2501_09208.isEmpty_skewSetValuedStandardTableau_of_lt`,
  `Papers.arxiv_2501_09208.sum_card_skewTableaux_range_eq`: vanishing of skew tableaux for
  `e > n` and upper-bound invariance of the cumulative sum over `e`.
* `Papers.arxiv_2501_09208.theorem7_skew_tableaux_total_lt`: repaired Theorem 7 (`(1.8)`) for
  `t < f`.
* `Papers.arxiv_2501_09208.theorem7_lt_printed_counterexample_chi`,
  `Papers.arxiv_2501_09208.theorem7_lt_printed_counterexample_lemma30`: genuine-carrier
  counterexamples to printed `(1.8)` at `(n, f, t) = (1, 2, 1)` and `(4, 2, 1)`.
* `Papers.arxiv_2501_09208.theorem7_skew_tableaux_total_ge`: exact Theorem 7 (`(1.9)`) for
  `f ≤ t`.
* `Papers.arxiv_2501_09208.remark_skew_tableaux_total_eq`: exact Remark `(1.10)` for `t = f`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 1, Theorem 7 (`\TG`, Eq. `(1.8)`, lines 2263–2302) and Section 10 (lines 5383–5390):
  `theorem7_skew_tableaux_total_lt`, `theorem7_lt_printed_counterexample_chi`,
  `theorem7_lt_printed_counterexample_lemma30`.
* Section 1, Theorem 7 (`\TG`, Eq. `(1.9)`, lines 2303–2319) and Section 10 (lines 5391–5397):
  `theorem7_skew_tableaux_total_ge`.
* Section 1, Remark (`(1.10)`, lines 2321–2337): `remark_skew_tableaux_total_eq`.

## Formalization notes

* Section 1, Theorem 7 (`arXiv:2501.09208v2`, Eq. `(1.8)`, lines 2269–2302): two discrepancies
  appear in the `t < f` formula:
  1. Line 2270 writes `\chi(t = 0)\binom{n - 1}{f - 1}` instead of `\binom{n - 1}{f - t - 1}`
     from `[z^n] (z / (1 - z))^{f - t}` (Lemma 12 with `f - t`). At `n = 1, f = 2, t = 1`, the
     actual tableau count is `1` while printed `(1.8)` evaluates to `0`
     (`theorem7_lt_printed_counterexample_chi`).
  2. Propagating Lemma 30's lower index `n - k - t - 1` (instead of `n - k - 2t - 1`) leaves
     spurious terms `-\binom{2n-3}{n-f-1} + \binom{2n-3}{n-f-t-1}` and
     `+\binom{2n+k-f+t-3}{n-k-t-1} - \binom{2n+k-f+t-3}{n-k-2t-1}`. At `n = 4, f = 2, t = 1`,
     the actual tableau count is `15`, printed `(1.8)` gives `13`, and even with only the
     `\chi(t = 0)` leading term repaired it gives `14`
     (`theorem7_lt_printed_counterexample_lemma30`).
  With Lemma 12(`f - t`) and repaired Lemma 30, all `k ≥ f` and `n - k - 2t - 1` sums cancel,
  yielding the clean closed form `theorem7_skew_tableaux_total_lt` for all `1 ≤ n, 1 ≤ f, t < f`.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Finite support over the second-row length `e` -/

/-- No skew set-valued standard tableau of shape `(e + t, e) / (f, 0)` with `n` entries exists
when `n < e`, because the `e` second-row cells are all skew cells and must each be nonempty. -/
theorem isEmpty_skewSetValuedStandardTableau_of_lt {f e t n : ℕ} (h : n < e) :
    IsEmpty (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :=
  ⟨fun T ↦ Nat.not_le_of_gt h (secondRow_le_entries T)⟩

/-- Summing skew set-valued standard tableaux over `e ∈ Finset.range (N + 1)` for any `N ≥ n`
agrees with the sum over `e ∈ Finset.range (n + 1)`. -/
theorem sum_card_skewTableaux_range_eq {f t n N : ℕ} (hN : n ≤ N) :
    ∑ e ∈ Finset.range (N + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) =
      ∑ e ∈ Finset.range (n + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun e he hnot ↦ ?_
  simp only [Finset.mem_range] at he hnot
  have := isEmpty_skewSetValuedStandardTableau_of_lt (f := f) (t := t) (by omega : n < e)
  exact Fintype.card_eq_zero

/-! ### Helper for splitting off the initial index of an `Icc` sum -/

private theorem sum_Icc_eq_first_add_succ {L n : ℕ} (g : ℕ → ℤ) (h0 : n < L → g L = 0) :
    ∑ k ∈ Finset.Icc L n, g k = g L + ∑ k ∈ Finset.Icc (L + 1) n, g k := by
  by_cases hLn : L ≤ n
  · have hEq : Finset.Icc L n = insert L (Finset.Icc (L + 1) n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hEq, Finset.sum_insert (by simp)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, h0 (by omega), add_zero]

/-! ### Theorem 7 (`t < f`): Repaired Eq. (1.8) and printed counterexamples -/

private theorem theorem7_lt_int_alg {n f t : ℕ} (hf : 1 ≤ f) (htf : t < f) :
    zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) +
      (∑ k ∈ Finset.Icc (f + 1) n,
        (-1 : ℤ) ^ (k - f + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          (zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 1) -
            zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 2))) +
      (∑ k ∈ Finset.Icc (f - t + 1) n,
        (-1 : ℤ) ^ (k - (f - t) + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1) -
            zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1))) +
      ((∑ k ∈ Finset.Icc (f - t) n,
        (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2)) -
        (∑ k ∈ Finset.Icc f n,
          (-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
            zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 2))) +
      ((∑ k ∈ Finset.Icc f n,
        (-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 1)) -
        (∑ k ∈ Finset.Icc (f - t) n,
          (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
            zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1))) +
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3)) +
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2)) =
    zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) +
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f + t - 1) -
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) +
      ∑ k ∈ Finset.Icc (f - t) n,
        (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2) -
            zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1)) := by
  let gf : ℕ → ℤ := fun k ↦
    (-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
      (zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 1) -
        zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 2))
  let h1 : ℕ → ℤ := fun k ↦
    (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
      (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2) -
        zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1))
  let h2 : ℕ → ℤ := fun k ↦
    (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
      (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2) -
        zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1))
  have hgf_sum :
      (∑ k ∈ Finset.Icc f n,
        (-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 1)) -
      (∑ k ∈ Finset.Icc f n,
        (-1 : ℤ) ^ (k - f) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          zchoose (2 * (n : ℤ) + k - f - 3) ((n : ℤ) - k - t - 2)) =
      ∑ k ∈ Finset.Icc f n, gf k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [gf]; ring
  have hgf_cancel :
      (∑ k ∈ Finset.Icc (f + 1) n,
        (-1 : ℤ) ^ (k - f + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - 1) *
          (zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 1) -
            zchoose (2 * (n : ℤ) - 3 + k - f) ((n : ℤ) - k - t - 2))) +
      ∑ k ∈ Finset.Icc (f + 1) n, gf k = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [gf]
    rw [show 2 * (n : ℤ) - 3 + k - f = 2 * (n : ℤ) + k - f - 3 by omega, pow_succ]; ring
  have hgf_split : ∑ k ∈ Finset.Icc f n, gf k = gf f + ∑ k ∈ Finset.Icc (f + 1) n, gf k :=
    sum_Icc_eq_first_add_succ gf fun hnf ↦ by
      dsimp only [gf]
      rw [zchoose_of_neg (b := (n : ℤ) - f - t - 1) (by omega),
        zchoose_of_neg (b := (n : ℤ) - f - t - 2) (by omega), sub_self, mul_zero]
  have hgf_at_f : gf f = zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 1) -
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) := by
    dsimp only [gf]
    have hff : zchoose ((f : ℤ) - 1) ((f : ℤ) - 1) = 1 := by
      rw [show (f : ℤ) - 1 = ((f - 1 : ℕ) : ℤ) by omega, zchoose_natCast_natCast, Nat.choose_self]
      rfl
    rw [Nat.sub_self, pow_zero, one_mul, hff, one_mul,
      show 2 * (n : ℤ) + f - f - 3 = 2 * (n : ℤ) - 3 by omega]
  have hh1_sum :
      (∑ k ∈ Finset.Icc (f - t) n,
        (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2)) -
      (∑ k ∈ Finset.Icc (f - t) n,
        (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1)) =
      ∑ k ∈ Finset.Icc (f - t) n, h1 k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [h1]; ring
  have hh1_split :
      ∑ k ∈ Finset.Icc (f - t) n, h1 k = h1 (f - t) + ∑ k ∈ Finset.Icc (f - t + 1) n, h1 k :=
    sum_Icc_eq_first_add_succ h1 fun hnlt ↦ by
      dsimp only [h1]
      rw [zchoose_of_neg (b := (n : ℤ) - ((f - t : ℕ) : ℤ) - 2) (by omega),
        zchoose_of_neg (b := (n : ℤ) - ((f - t : ℕ) : ℤ) - 2 * t - 1) (by omega),
        sub_self, mul_zero]
  have hh2_split :
      ∑ k ∈ Finset.Icc (f - t) n, h2 k = h2 (f - t) + ∑ k ∈ Finset.Icc (f - t + 1) n, h2 k :=
    sum_Icc_eq_first_add_succ h2 fun hnlt ↦ by
      dsimp only [h2]
      rw [zchoose_of_neg (b := (n : ℤ) - ((f - t : ℕ) : ℤ) - 2) (by omega),
        zchoose_of_neg (b := (n : ℤ) - ((f - t : ℕ) : ℤ) - 1) (by omega),
        sub_self, mul_zero]
  have htail_eq :
      (∑ k ∈ Finset.Icc (f - t + 1) n,
        (-1 : ℤ) ^ (k - (f - t) + 1) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
          (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1) -
            zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2 * t - 1))) +
      ∑ k ∈ Finset.Icc (f - t + 1) n, h1 k =
      ∑ k ∈ Finset.Icc (f - t + 1) n, h2 k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [h1, h2]; rw [pow_succ]; ring
  have hft_one : zchoose (((f - t : ℕ) : ℤ) - 1) ((f : ℤ) - t - 1) = 1 := by
    rw [show ((f - t : ℕ) : ℤ) - 1 = ((f - t - 1 : ℕ) : ℤ) by omega,
      show (f : ℤ) - t - 1 = ((f - t - 1 : ℕ) : ℤ) by omega,
      zchoose_natCast_natCast, Nat.choose_self]
    rfl
  have hh1_at : h1 (f - t) = zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2) -
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 1) := by
    dsimp only [h1]
    rw [Nat.sub_self, pow_zero, one_mul, hft_one, one_mul,
      show 2 * (n : ℤ) + ((f - t : ℕ) : ℤ) - f + t - 3 = 2 * (n : ℤ) - 3 by omega,
      show (n : ℤ) - ((f - t : ℕ) : ℤ) - 2 = (n : ℤ) - f + t - 2 by omega,
      show (n : ℤ) - ((f - t : ℕ) : ℤ) - 2 * t - 1 = (n : ℤ) - f - t - 1 by omega]
  have hh2_at : h2 (f - t) = zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2) -
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 1) := by
    dsimp only [h2]
    rw [Nat.sub_self, pow_zero, one_mul, hft_one, one_mul,
      show 2 * (n : ℤ) + ((f - t : ℕ) : ℤ) - f + t - 3 = 2 * (n : ℤ) - 3 by omega,
      show (n : ℤ) - ((f - t : ℕ) : ℤ) - 2 = (n : ℤ) - f + t - 2 by omega,
      show (n : ℤ) - ((f - t : ℕ) : ℤ) - 1 = (n : ℤ) - f + t - 1 by omega]
  have hp1 : zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f + t - 1) =
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2) +
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 1) := by
    simpa [show 2 * (n : ℤ) - 3 + 1 = 2 * (n : ℤ) - 2 by omega,
      show (n : ℤ) - f + t - 2 + 1 = (n : ℤ) - f + t - 1 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 3) ((n : ℤ) - f + t - 2)
  have hp2 : zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) =
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3) +
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) := by
    simpa [show 2 * (n : ℤ) - 3 + 1 = 2 * (n : ℤ) - 2 by omega,
      show (n : ℤ) - f - t - 3 + 1 = (n : ℤ) - f - t - 2 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3)
  change _ = zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) +
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f + t - 1) -
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) +
      ∑ k ∈ Finset.Icc (f - t) n, h2 k
  linarith [hgf_sum, hgf_cancel, hgf_split, hgf_at_f, hh1_sum, hh1_split, hh2_split,
    htail_eq, hh1_at, hh2_at, hp1, hp2]

/-- **Theorem 7, case `t < f` (repaired Eq. `(1.8)`)**: total number of skew set-valued standard
tableaux of shape `(e + t, e) / (f, 0)` (summed over all `e : ℕ`, finitely supported on `e ≤ n`)
with `n` entries. -/
theorem theorem7_skew_tableaux_total_lt {n f t : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) (htf : t < f) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : ℤ) =
      zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) +
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f + t - 1) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) +
        ∑ k ∈ Finset.Icc (f - t) n,
          (-1 : ℤ) ^ (k - (f - t)) * zchoose ((k : ℤ) - 1) ((f : ℤ) - t - 1) *
            (zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 2) -
              zchoose (2 * (n : ℤ) + k - f + t - 3) ((n : ℤ) - k - 1)) := by
  apply Int.cast_injective (α := ℚ)
  have hlhs :
      ((∑ e ∈ Finset.range (n + 1),
          Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : ℤ) :
          ℚ) = ((admissibleMotzkinGF f t (1 : ℚ) 1 1 : ℚ⸨X⸩)).coeff (n : ℤ) := by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_coeff_one_eq_sum_skewTableaux]
    push_cast; rfl
  rw [hlhs, admissibleMotzkinGF_pos_lt_spec_one (K := ℚ) hf htf]
  set U : ℚ⸨X⸩ := single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)
  set U0 : ℚ⸨X⸩ := single 1 1 / (1 - single 1 1)
  set Q : ℚ⸨X⸩ := single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2
  have hsplit :
      (U0 ^ (f - t) + U ^ (t + 1) * ((U ^ f - U0 ^ f) / (1 + U) ^ 2) +
        U * ((U ^ (f - t) - U0 ^ (f - t)) / (1 + U)) * ((1 - Q ^ t) / (1 - Q)) +
        U0 ^ (f - t) * ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) /
          (1 - single 1 1)) ^ t) / (1 + U)) * (U ^ 2 / (1 - Q)) -
        U0 ^ (f - t) * ((U ^ t - U0 ^ t) / (1 + U)) * (U ^ (t + 1) / (1 - Q)) +
        U ^ (f + t + 2) / (1 + U) ^ 2 +
        (1 - Q ^ t) / (1 - Q) * (U ^ (f - t + 2) / (1 + U))).coeff (n : ℤ) =
      (U0 ^ (f - t)).coeff (n : ℤ) +
        ((U ^ (t + 1) * (U ^ f - U0 ^ f)) / (1 + U) ^ 2).coeff (n : ℤ) +
        ((U * (U ^ (f - t) - U0 ^ (f - t)) / (1 + U)) * ((1 - Q ^ t) / (1 - Q))).coeff (n : ℤ) +
        (U0 ^ (f - t) * ((1 - (single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) /
          (1 - single 1 1)) ^ t) / (1 + U)) * (U ^ 2 / (1 - Q))).coeff (n : ℤ) +
        (-(U0 ^ (f - t) * ((U ^ t - U0 ^ t) / (1 + U)) * (U ^ (t + 1) / (1 - Q)))).coeff (n : ℤ) +
        (U ^ (f + t + 2) / (1 + U) ^ 2).coeff (n : ℤ) +
        ((1 - Q ^ t) / (1 - Q) * (U ^ (f - t + 2) / (1 + U))).coeff (n : ℤ) := by
    rw [sub_eq_add_neg]
    simp only [HahnSeries.coeff_add, mul_div_assoc]
  rw [hsplit]
  have ht1 : (U0 ^ (f - t)).coeff (n : ℤ) = (zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) : ℚ) := by
    have h1 := coeff_U0_pow (K := ℚ) hn (f - t) 1
    simp only [HahnSeries.C_one, one_mul, one_pow, mul_one] at h1
    rw [show U0 = single 1 1 / (1 - single 1 1) from rfl, h1,
      show ((f - t : ℕ) : ℤ) - 1 = (f : ℤ) - t - 1 by omega]
  rw [ht1, coeff_skew_cumul_lt_term2 (K := ℚ) n f t,
    coeff_skew_cumul_lt_term3 (K := ℚ) n f t,
    coeff_skew_cumul_lt_term4 (K := ℚ) n htf,
    coeff_skew_cumul_lt_term5 (K := ℚ) n htf,
    coeff_skew_cumul_term6 (K := ℚ) n f t,
    coeff_skew_cumul_lt_term7 (K := ℚ) n (le_of_lt htf)]
  have halg := congrArg (Int.cast (R := ℚ)) (theorem7_lt_int_alg (n := n) hf htf)
  push_cast at halg ⊢
  exact halg

/-- Genuine-carrier counterexample to printed Theorem 7 `(1.8)` at `n = 1, f = 2, t = 1`
(standing assumptions `1 ≤ n`, `1 ≤ f`, `t < f`): the true count of skew tableaux of shape
`(e + 1, e) / (2, 0)` with `1` entry is `1`, while printed `(1.8)` with `\chi(t = 0)` gives `0`. -/
theorem theorem7_lt_printed_counterexample_chi :
    (∑ e ∈ Finset.range (1 + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape e 1) 1) : ℤ) =
      1 ∧
    ((if (1 : ℕ) = 0 then zchoose ((1 : ℤ) - 1) ((2 : ℤ) - 1) else 0) +
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 + 1 - 1) -
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1) -
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 - 1 - 2) +
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1 - 1) +
      ∑ k ∈ Finset.Icc ((2 : ℕ) - 1) 1,
        (-1 : ℤ) ^ (k - (2 - 1)) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
          (-zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1) +
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2) +
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1 - 1) -
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2 * 1 - 1))) = 0 ∧
    (∑ e ∈ Finset.range (1 + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape e 1) 1) : ℤ) ≠
    ((if (1 : ℕ) = 0 then zchoose ((1 : ℤ) - 1) ((2 : ℤ) - 1) else 0) +
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 + 1 - 1) -
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1) -
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 - 1 - 2) +
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1 - 1) +
      ∑ k ∈ Finset.Icc ((2 : ℕ) - 1) 1,
        (-1 : ℤ) ^ (k - (2 - 1)) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
          (-zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1) +
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2) +
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1 - 1) -
            zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2 * 1 - 1))) := by
  have hIcc1 : Finset.Icc ((2 : ℕ) - 1) 1 = {1} := by decide
  have hactual :
      (∑ e ∈ Finset.range (1 + 1),
          Fintype.card (SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape e 1) 1) : ℤ) =
        1 := by
    rw [theorem7_skew_tableaux_total_lt (n := 1) (f := 2) (t := 1) (by omega) (by omega) (by omega),
      hIcc1]
    norm_num [zchoose_def]
  have hprinted :
      ((if (1 : ℕ) = 0 then zchoose ((1 : ℤ) - 1) ((2 : ℤ) - 1) else 0) +
        zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 + 1 - 1) -
        zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1) -
        zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - 2 - 1 - 2) +
        zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - 2 - 1 - 1) +
        ∑ k ∈ Finset.Icc ((2 : ℕ) - 1) 1,
          (-1 : ℤ) ^ (k - (2 - 1)) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
            (-zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1) +
              zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2) +
              zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 1 - 1) -
              zchoose (2 * (1 : ℤ) + k - 2 + 1 - 3) ((1 : ℤ) - k - 2 * 1 - 1))) = 0 := by
    rw [hIcc1]
    norm_num [zchoose_def]
  exact ⟨hactual, hprinted, by omega⟩

/-- Genuine-carrier counterexample to printed Theorem 7 `(1.8)` at `n = 4, f = 2, t = 1`
(standing assumptions `1 ≤ n`, `1 ≤ f`, `t < f`): the true count of skew tableaux of shape
`(e + 1, e) / (2, 0)` with `4` entries is `15`, printed `(1.8)` evaluates to `13`, and even with
the leading `\chi(t = 0)\binom{n - 1}{f - 1}` replaced by `\binom{n - 1}{f - t - 1}` the
propagated Lemma 30 discrepancy still gives `14 ≠ 15`. -/
theorem theorem7_lt_printed_counterexample_lemma30 :
    (∑ e ∈ Finset.range (4 + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape e 1) 4) : ℤ) =
      15 ∧
    ((if (1 : ℕ) = 0 then zchoose ((4 : ℤ) - 1) ((2 : ℤ) - 1) else 0) +
      zchoose (2 * (4 : ℤ) - 2) ((4 : ℤ) - 2 + 1 - 1) -
      zchoose (2 * (4 : ℤ) - 3) ((4 : ℤ) - 2 - 1) -
      zchoose (2 * (4 : ℤ) - 2) ((4 : ℤ) - 2 - 1 - 2) +
      zchoose (2 * (4 : ℤ) - 3) ((4 : ℤ) - 2 - 1 - 1) +
      ∑ k ∈ Finset.Icc ((2 : ℕ) - 1) 4,
        (-1 : ℤ) ^ (k - (2 - 1)) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
          (-zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1) +
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 2) +
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1 - 1) -
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 2 * 1 - 1))) = 13 ∧
    (zchoose ((4 : ℤ) - 1) ((2 : ℤ) - 1 - 1) +
      zchoose (2 * (4 : ℤ) - 2) ((4 : ℤ) - 2 + 1 - 1) -
      zchoose (2 * (4 : ℤ) - 3) ((4 : ℤ) - 2 - 1) -
      zchoose (2 * (4 : ℤ) - 2) ((4 : ℤ) - 2 - 1 - 2) +
      zchoose (2 * (4 : ℤ) - 3) ((4 : ℤ) - 2 - 1 - 1) +
      ∑ k ∈ Finset.Icc ((2 : ℕ) - 1) 4,
        (-1 : ℤ) ^ (k - (2 - 1)) * zchoose ((k : ℤ) - 1) ((2 : ℤ) - 1 - 1) *
          (-zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1) +
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 2) +
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 1 - 1) -
            zchoose (2 * (4 : ℤ) + k - 2 + 1 - 3) ((4 : ℤ) - k - 2 * 1 - 1))) = 14 := by
  have hIcc4 : Finset.Icc ((2 : ℕ) - 1) 4 = {1, 2, 3, 4} := by decide
  have hactual :
      (∑ e ∈ Finset.range (4 + 1),
          Fintype.card (SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape e 1) 4) : ℤ) =
        15 := by
    rw [theorem7_skew_tableaux_total_lt (n := 4) (f := 2) (t := 1) (by omega) (by omega) (by omega),
      hIcc4]
    norm_num [zchoose_def]
    decide
  refine ⟨hactual, ?_, ?_⟩
  · rw [hIcc4]; norm_num [zchoose_def]; decide
  · rw [hIcc4]; norm_num [zchoose_def]; decide

/-! ### Theorem 7 (`f ≤ t`): Exact Eq. (1.9) and Remark (1.10) -/

/-- **Theorem 7, case `f ≤ t` (Eq. `(1.9)`)**: total number of skew set-valued standard tableaux
of shape `(e + t, e) / (f, 0)` (summed over all `e : ℕ`, finitely supported on `e ≤ n`) with `n`
entries. -/
theorem theorem7_skew_tableaux_total_ge {n f t : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) (hft : f ≤ t) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : ℤ) =
      zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) +
        2 * zchoose (2 * (n : ℤ) - 3) ((n : ℤ) + f - t - 2) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) +
        ∑ k ∈ Finset.Icc (t - f + 1) n,
          (-1 : ℤ) ^ (k - (t - f) - 1) * zchoose ((k : ℤ) - 1) ((t : ℤ) - f - 1) *
            (zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 1) -
              zchoose (2 * (n : ℤ) + k + f - t - 3) ((n : ℤ) - k - 2)) := by
  apply Int.cast_injective (α := ℚ)
  have hlhs :
      ((∑ e ∈ Finset.range (n + 1),
          Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : ℤ) :
          ℚ) = ((admissibleMotzkinGF f t (1 : ℚ) 1 1 : ℚ⸨X⸩)).coeff (n : ℤ) := by
    rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_coeff_one_eq_sum_skewTableaux]
    push_cast; rfl
  rw [hlhs, admissibleMotzkinGF_pos_ge_spec_one (K := ℚ) hf hft]
  set U : ℚ⸨X⸩ := single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)
  set U0 : ℚ⸨X⸩ := single 1 1 / (1 - single 1 1)
  set Q : ℚ⸨X⸩ := single 1 1 ^ 2 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) ^ 2
  have h2mul :
      (2 / (1 + U) * ((U ^ (t - f + 2) - U ^ (f + t + 2)) / (1 - Q))).coeff (n : ℤ) =
        2 * (1 / (1 + U) * ((U ^ (t - f + 2) - U ^ (f + t + 2)) / (1 - Q))).coeff (n : ℤ) := by
    have hEq : (2 : ℚ⸨X⸩) / (1 + U) * ((U ^ (t - f + 2) - U ^ (f + t + 2)) / (1 - Q)) =
        HahnSeries.C (2 : ℚ) *
          (1 / (1 + U) * ((U ^ (t - f + 2) - U ^ (f + t + 2)) / (1 - Q))) := by
      have hC2 : (2 : ℚ⸨X⸩) = HahnSeries.C (2 : ℚ) := by simp
      rw [hC2]; ring
    rw [hEq, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have ht1 : (U0 ^ (t - f)).coeff (n : ℤ) = (zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) : ℚ) := by
    have h1 := coeff_U0_pow (K := ℚ) hn (t - f) 1
    simp only [HahnSeries.C_one, one_mul, one_pow, mul_one] at h1
    rw [show U0 = single 1 1 / (1 - single 1 1) from rfl, h1,
      show ((t - f : ℕ) : ℤ) - 1 = (t : ℤ) - f - 1 by omega]
  simp only [HahnSeries.coeff_add]
  rw [ht1, h2mul, coeff_skew_cumul_ge_term2 (K := ℚ) n hft,
    coeff_skew_cumul_term6 (K := ℚ) n f t, coeff_skew_cumul_ge_term4 (K := ℚ) n f t]
  have hp : zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - f - t - 2) =
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3) +
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 2) := by
    simpa [show 2 * (n : ℤ) - 3 + 1 = 2 * (n : ℤ) - 2 by omega,
      show (n : ℤ) - f - t - 3 + 1 = (n : ℤ) - f - t - 2 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 3) ((n : ℤ) - f - t - 3)
  have hpq := congrArg (Int.cast (R := ℚ)) hp
  push_cast at hpq ⊢
  linarith

/-- **Remark `(1.10)` (`t = f`)**: total number of skew set-valued standard tableaux of shape
`(e + t, e) / (t, 0)` (summed over all `e : ℕ`, finitely supported on `e ≤ n`) with `n` entries. -/
theorem remark_skew_tableaux_total_eq {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card (SkewSetValuedStandardTableau (firstRowShape t) (twoRowShape e t) n) : ℤ) =
      2 * zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - 2) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - 2 * t - 2) := by
  rw [theorem7_skew_tableaux_total_ge hn ht (le_refl t)]
  have hneg : (t : ℤ) - t - 1 < 0 := by omega
  simp only [zchoose_of_neg hneg, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [show (n : ℤ) + t - t - 2 = (n : ℤ) - 2 by omega,
    show (n : ℤ) - t - t - 2 = (n : ℤ) - 2 * t - 2 by omega]

end Papers.arxiv_2501_09208
