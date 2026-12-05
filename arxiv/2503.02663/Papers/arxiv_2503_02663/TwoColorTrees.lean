module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.OrderedTrees

/-!
# Two-Colored Rooted Non-Isomorphic Binary Trees (`B_{n, k}`, Classes, and Table 2)

This module formalizes the combinatorial first half of Section `\label{TCRNIBT}` of David Serena
and William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating
Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard Lean axioms
(see `Papers.«arxiv-2503.02663».TwoColorSeries` for the bivariate generating-function theory in
the second half of Section `\label{TCRNIBT}`):

1. The two-parameter sequence `B_{n, k}` (`twoColorNonIsoCount`), base cases (`B_{0,0} = B_{1,0}
   = B_{1,1} = 1`, `B_{0,k} = 0` for `k > 0`, `B_{1,k} = 0` for `k > 1`, `B_{n,0} = B_n`, and
   `B_{n,k} = 0` for `k > n`), and parity recurrences for `B_{2n, k}`, `B_{2n+1, 2k}`, and
   `B_{2n+1, 2k+1}` in both integer and rational forms.
2. Combinatorial bridge to flip-isomorphism equivalence classes `Quotient (flipSetoid Bool)` via
   `twoColorNonIsoClasses`, proving `#(twoColorNonIsoClasses n k) = twoColorNonIsoCount n k` and
   color-flip symmetry `B_{n, n - k} = B_{n, k}` (`k ≤ n`).
3. Complete verification of Table 2 (`\label{tbla2color}`) for `0 ≤ n ≤ 10` and `0 ≤ k ≤ 10`,
   together with tightened summation-bound recurrences over `Finset.Icc`.

## Main declarations

* Two-colored tree counts and recurrences:
  `Papers.«arxiv-2503.02663».twoColorNonIsoCount`,
  `Papers.«arxiv-2503.02663».two_mul_twoColorNonIsoCount_even`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_even`,
  `Papers.«arxiv-2503.02663».two_mul_twoColorNonIsoCount_odd_even`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_odd_even`,
  `Papers.«arxiv-2503.02663».two_mul_twoColorNonIsoCount_odd_odd`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_odd_odd`.
* Combinatorial classes, symmetry, Table 2, and tightened bounds:
  `Papers.«arxiv-2503.02663».twoColorNonIsoClasses`,
  `Papers.«arxiv-2503.02663».card_twoColorNonIsoClasses`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoCount_eq_zero_of_gt`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoCount_symm`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoCount_self`,
  `Papers.«arxiv-2503.02663».twoColorNonIsoCount_table2`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_even_Icc`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_odd_even_Icc`,
  `Papers.«arxiv-2503.02663».rat_twoColorNonIsoCount_odd_odd_Icc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`), Section
`\label{TCRNIBT}` (lines 677–824).

## Formalization notes

None (see `TwoColorSeries.lean` and `README.md#formalization-notes` for the bivariate
generating-function displays in
lines 857–915).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Parity Lemmas for Double Convolutions -/

section ParityHelpers

private lemma even_doubleSum_even_outer (f : ℕ → ℕ → ℕ) (n c : ℕ) :
    Even (∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range c,
      f l m * f (2 * n - 1 - l) (c - 1 - m)) := by
  have hsplit :
      ∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range c,
        f l m * f (2 * n - 1 - l) (c - 1 - m) =
      2 * ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range c,
        f l m * f (2 * n - 1 - l) (c - 1 - m) := by
    rw [Nat.two_mul n, Finset.sum_range_add]
    have hsec :
        ∑ x ∈ Finset.range n, ∑ m ∈ Finset.range c,
          f (n + x) m * f (n + n - 1 - (n + x)) (c - 1 - m) =
        ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range c,
          f l m * f (n + n - 1 - l) (c - 1 - m) := by
      rw [← Finset.sum_range_reflect
        (fun l ↦ ∑ m ∈ Finset.range c, f l m * f (n + n - 1 - l) (c - 1 - m)) n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have he1 : n + n - 1 - (n + x) = n - 1 - x := by omega
      have he2 : n + n - 1 - (n - 1 - x) = n + x := by omega
      rw [he1, he2, ← Finset.sum_range_reflect
        (fun m ↦ f (n - 1 - x) m * f (n + x) (c - 1 - m)) c]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < c := Finset.mem_range.mp hm
      have hm1 : c - 1 - (c - 1 - m) = m := by omega
      rw [hm1, mul_comm]
    rw [hsec]
    simp only [Nat.two_mul]
  rw [hsplit]
  exact even_two_mul _

private lemma even_doubleSum_odd_outer_even_inner (f : ℕ → ℕ → ℕ) (n k : ℕ) :
    Even (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k),
      f l m * f (2 * n - l) (2 * k - 1 - m)) := by
  rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hsec :
      ∑ x ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k),
        f (n + 1 + x) m * f (2 * n - (n + 1 + x)) (2 * k - 1 - m) =
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k),
        f l m * f (2 * n - l) (2 * k - 1 - m) := by
    rw [← Finset.sum_range_reflect
      (fun l ↦ ∑ m ∈ Finset.range (2 * k), f l m * f (2 * n - l) (2 * k - 1 - m)) n]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x < n := Finset.mem_range.mp hx
    have he1 : 2 * n - (n + 1 + x) = n - 1 - x := by omega
    have he2 : 2 * n - (n - 1 - x) = n + 1 + x := by omega
    rw [he1, he2, ← Finset.sum_range_reflect
      (fun m ↦ f (n - 1 - x) m * f (n + 1 + x) (2 * k - 1 - m)) (2 * k)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 2 * k := Finset.mem_range.mp hm
    have hm1 : 2 * k - 1 - (2 * k - 1 - m) = m := by omega
    rw [hm1, mul_comm]
  have hmid : Even (∑ m ∈ Finset.range (2 * k), f n m * f (2 * n - n) (2 * k - 1 - m)) := by
    rw [show 2 * n - n = n by omega]
    simpa using even_doubleSum_even_outer (fun m _ ↦ f n m) k 1
  rcases hmid with ⟨r, hr⟩
  refine ⟨(∑ l ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k),
    f l m * f (2 * n - l) (2 * k - 1 - m)) + r, ?_⟩
  omega

private lemma even_doubleSum_odd_outer_odd_inner_add_diag (f : ℕ → ℕ → ℕ) (n k : ℕ) :
    Even ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
      f l m * f (2 * n - l) (2 * k - m)) + f n k) := by
  rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hsec :
      ∑ x ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k + 1),
        f (n + 1 + x) m * f (2 * n - (n + 1 + x)) (2 * k - m) =
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k + 1),
        f l m * f (2 * n - l) (2 * k - m) := by
    rw [← Finset.sum_range_reflect
      (fun l ↦ ∑ m ∈ Finset.range (2 * k + 1), f l m * f (2 * n - l) (2 * k - m)) n]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x < n := Finset.mem_range.mp hx
    have he1 : 2 * n - (n + 1 + x) = n - 1 - x := by omega
    have he2 : 2 * n - (n - 1 - x) = n + 1 + x := by omega
    rw [he1, he2, ← Finset.sum_range_reflect
      (fun m ↦ f (n - 1 - x) m * f (n + 1 + x) (2 * k - m)) (2 * k + 1)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 2 * k + 1 := Finset.mem_range.mp hm
    have hm1 : 2 * k - (2 * k + 1 - 1 - m) = m := by omega
    have hm2 : 2 * k + 1 - 1 - m = 2 * k - m := by omega
    rw [hm1, hm2, mul_comm]
  have hmid :
      Even ((∑ m ∈ Finset.range (2 * k + 1), f n m * f (2 * n - n) (2 * k - m)) + f n k) := by
    rw [show 2 * n - n = n by omega, show 2 * k + 1 = k + 1 + k by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
    have hmsec :
        ∑ y ∈ Finset.range k, f n (k + 1 + y) * f n (2 * k - (k + 1 + y)) =
          ∑ m ∈ Finset.range k, f n m * f n (2 * k - m) := by
      rw [← Finset.sum_range_reflect (fun m ↦ f n m * f n (2 * k - m)) k]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' : y < k := Finset.mem_range.mp hy
      have hy1 : 2 * k - (k + 1 + y) = k - 1 - y := by omega
      have hy2 : 2 * k - (k - 1 - y) = k + 1 + y := by omega
      rw [hy1, hy2, mul_comm]
    have hdiag : f n k * f n (2 * k - k) + f n k = f n k * (f n k + 1) := by
      rw [show 2 * k - k = k by omega]
      ring
    have hev_diag : Even (f n k * (f n k + 1)) := Nat.even_mul_succ_self (f n k)
    rcases hev_diag with ⟨d, hd⟩
    refine ⟨(∑ m ∈ Finset.range k, f n m * f n (2 * k - m)) + d, ?_⟩
    omega
  rcases hmid with ⟨r, hr⟩
  refine ⟨(∑ l ∈ Finset.range n, ∑ m ∈ Finset.range (2 * k + 1),
    f l m * f (2 * n - l) (2 * k - m)) + r, ?_⟩
  omega

end ParityHelpers

/-! ### Two-Colored Rooted Non-Isomorphic Count `B_{n, k}` and Recurrences -/

section TwoColorRecurrence

/-- Number `B_{n, k}` of two-colored rooted non-isomorphic binary trees with `n` internal nodes
and `k` black (`true`) nodes (Section `\label{TCRNIBT}`). -/
def twoColorNonIsoCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => wedderburnEtherington (n + 1)
  | n + 1, k + 1 =>
    if Even (n + 1) then
      (∑ l ∈ (Finset.range (n + 1)).attach,
        (∑ m ∈ Finset.range (k + 1),
          twoColorNonIsoCount l.1 m * twoColorNonIsoCount (n - l.1) (k - m) +
        ∑ m ∈ Finset.range (k + 2),
          twoColorNonIsoCount l.1 m * twoColorNonIsoCount (n - l.1) (k + 1 - m))) / 2
    else
      ((∑ l ∈ (Finset.range (n + 1)).attach,
        (∑ m ∈ Finset.range (k + 1),
          twoColorNonIsoCount l.1 m * twoColorNonIsoCount (n - l.1) (k - m) +
        ∑ m ∈ Finset.range (k + 2),
          twoColorNonIsoCount l.1 m * twoColorNonIsoCount (n - l.1) (k + 1 - m))) +
        twoColorNonIsoCount (n / 2) ((k + 1) / 2)) / 2
termination_by n _ => n
decreasing_by
  · exact Finset.mem_range.mp l.2
  · omega
  · exact Finset.mem_range.mp l.2
  · omega
  · exact Finset.mem_range.mp l.2
  · omega
  · exact Finset.mem_range.mp l.2
  · omega
  · omega

/-- Base case `B_{0, 0} = 1`. -/
@[grind =]
theorem twoColorNonIsoCount_zero_zero : twoColorNonIsoCount 0 0 = 1 := by
  rw [twoColorNonIsoCount]

/-- Base case `B_{0, k + 1} = 0`. -/
@[simp, grind =]
theorem twoColorNonIsoCount_zero_succ (k : ℕ) : twoColorNonIsoCount 0 (k + 1) = 0 := by
  rw [twoColorNonIsoCount]

/-- Base case `B_{0, k} = 0` for `k > 0`. -/
theorem twoColorNonIsoCount_zero_of_pos {k : ℕ} (hk : 0 < k) : twoColorNonIsoCount 0 k = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 k', twoColorNonIsoCount_zero_succ]

/-- Base case `B_{n, 0} = B_n` (`wedderburnEtherington n`) for all `n ≥ 0`. -/
@[simp, grind =]
theorem twoColorNonIsoCount_zero_right (n : ℕ) :
    twoColorNonIsoCount n 0 = wedderburnEtherington n := by
  cases n with
  | zero => rw [twoColorNonIsoCount_zero_zero, wedderburnEtherington_zero]
  | succ n => rw [twoColorNonIsoCount]

/-- Base case `B_{1, 0} = 1`. -/
@[grind =]
theorem twoColorNonIsoCount_one_zero : twoColorNonIsoCount 1 0 = 1 := by
  simp

/-- Base case `B_{1, 1} = 1`. -/
@[grind =]
theorem twoColorNonIsoCount_one_one : twoColorNonIsoCount 1 1 = 1 := by
  rw [twoColorNonIsoCount]
  have hodd : ¬ Even 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    Finset.sum_attach (Finset.range 1) (fun l ↦
      (∑ m ∈ Finset.range 1, twoColorNonIsoCount l m * twoColorNonIsoCount (0 - l) (0 - m)) +
      (∑ m ∈ Finset.range 2, twoColorNonIsoCount l m * twoColorNonIsoCount (0 - l) (1 - m)))]
  simp [Finset.sum_range_succ]

/-- Base case `B_{1, k} = 0` for `k > 1`. -/
theorem twoColorNonIsoCount_one_of_gt_one {k : ℕ} (hk : 1 < k) : twoColorNonIsoCount 1 k = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk2 : 2 + k' = (k' + 1) + 1 := by omega
  rw [hk2, twoColorNonIsoCount]
  have hodd : ¬ Even 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    Finset.sum_attach (Finset.range 1) (fun l ↦
      (∑ m ∈ Finset.range (k' + 1 + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (0 - l) (k' + 1 - m)) +
      (∑ m ∈ Finset.range (k' + 1 + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (0 - l) (k' + 1 + 1 - m)))]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.zero_div]
  have hdiv : 0 < (k' + 1 + 1) / 2 := by omega
  rw [twoColorNonIsoCount_zero_of_pos hdiv, add_zero]
  have hs1 : ∑ m ∈ Finset.range (k' + 1 + 1),
      twoColorNonIsoCount 0 m * twoColorNonIsoCount 0 (k' + 1 - m) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    cases m <;> simp
  have hs2 : ∑ m ∈ Finset.range (k' + 1 + 2),
      twoColorNonIsoCount 0 m * twoColorNonIsoCount 0 (k' + 1 + 1 - m) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    cases m <;> simp
  rw [hs1, hs2]

/-- Exact integer recurrence for `B_{2n, k}` when `n > 0` and `k > 0`. -/
theorem two_mul_twoColorNonIsoCount_even {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    2 * twoColorNonIsoCount (2 * n) k =
      (∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range k,
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - 1 - l) (k - 1 - m)) +
      (∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range (k + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - 1 - l) (k - m)) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have hn2 : 2 * (1 + n') = (2 * n' + 1) + 1 := by omega
  have hk2 : 1 + k' = k' + 1 := by omega
  rw [hn2, hk2, twoColorNonIsoCount]
  have hev : Even ((2 * n' + 1) + 1) := ⟨n' + 1, by omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
    Finset.sum_attach (Finset.range ((2 * n' + 1) + 1)) (fun l ↦
      (∑ m ∈ Finset.range (k' + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n' + 1 - l) (k' - m)) +
      (∑ m ∈ Finset.range (k' + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n' + 1 - l) (k' + 1 - m))),
    Finset.sum_add_distrib]
  have hev1 := even_doubleSum_even_outer twoColorNonIsoCount (n' + 1) (k' + 1)
  have hev2 := even_doubleSum_even_outer twoColorNonIsoCount (n' + 1) (k' + 2)
  have htot : Even (
      (∑ l ∈ Finset.range ((2 * n' + 1) + 1), ∑ m ∈ Finset.range (k' + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n' + 1 - l) (k' - m)) +
      (∑ l ∈ Finset.range ((2 * n' + 1) + 1), ∑ m ∈ Finset.range (k' + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n' + 1 - l) (k' + 1 - m))) := by
    simpa [show 2 * (n' + 1) = (2 * n' + 1) + 1 by omega,
      show 2 * (n' + 1) - 1 = 2 * n' + 1 by omega] using Even.add hev1 hev2
  simpa [show 2 * (1 + n') - 1 = 2 * n' + 1 by omega] using
    Nat.mul_div_cancel' (even_iff_two_dvd.mp htot)

/-- Rational recurrence for `B_{2n, k}` when `n > 0` and `k > 0`. -/
theorem rat_twoColorNonIsoCount_even {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n) k : ℚ) =
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range k,
        (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (2 * n - 1 - l) (k - 1 - m) : ℚ)) +
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n), ∑ m ∈ Finset.range (k + 1),
        (twoColorNonIsoCount l m : ℚ) * (twoColorNonIsoCount (2 * n - 1 - l) (k - m) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_even hn hk)
  push_cast at h
  linarith

/-- Exact integer recurrence for `B_{2n+1, 2k}` when `n ≥ 0` and `k > 0`. -/
theorem two_mul_twoColorNonIsoCount_odd_even (n : ℕ) {k : ℕ} (hk : 0 < k) :
    2 * twoColorNonIsoCount (2 * n + 1) (2 * k) =
      (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - 1 - m)) +
      ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
        twoColorNonIsoCount n k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk2 : 2 * (1 + k') = (2 * k' + 1) + 1 := by omega
  rw [hk2, twoColorNonIsoCount]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨r, hr⟩; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    Finset.sum_attach (Finset.range (2 * n + 1)) (fun l ↦
      (∑ m ∈ Finset.range ((2 * k' + 1) + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k' + 1 - m)) +
      (∑ m ∈ Finset.range ((2 * k' + 1) + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k' + 1 + 1 - m))),
    Finset.sum_add_distrib,
    show (2 * n) / 2 = n by omega,
    show ((2 * k' + 1) + 1) / 2 = 1 + k' by omega,
    Nat.add_assoc]
  have hev1 := even_doubleSum_odd_outer_even_inner twoColorNonIsoCount n (1 + k')
  have hev2 := even_doubleSum_odd_outer_odd_inner_add_diag twoColorNonIsoCount n (1 + k')
  have htot : Even (
      (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range ((2 * k' + 1) + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k' + 1 - m)) +
      ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range ((2 * k' + 1) + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k' + 1 + 1 - m)) +
        twoColorNonIsoCount n (1 + k'))) := by
    simpa [hk2, show 2 * (1 + k') - 1 = 2 * k' + 1 by omega] using Even.add hev1 hev2
  simpa [hk2, show 2 * (1 + k') - 1 = 2 * k' + 1 by omega] using
    Nat.mul_div_cancel' (even_iff_two_dvd.mp htot)

/-- Rational recurrence for `B_{2n+1, 2k}` when `n ≥ 0` and `k > 0`. -/
theorem rat_twoColorNonIsoCount_odd_even (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k) : ℚ) =
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k),
        (twoColorNonIsoCount l m : ℚ) *
          (twoColorNonIsoCount (2 * n - l) (2 * k - 1 - m) : ℚ)) +
      (1 / 2 : ℚ) * ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
        (twoColorNonIsoCount l m : ℚ) *
          (twoColorNonIsoCount (2 * n - l) (2 * k - m) : ℚ)) +
        (twoColorNonIsoCount n k : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_odd_even n hk)
  push_cast at h
  linarith

/-- Exact integer recurrence for `B_{2n+1, 2k+1}` for all `n, k ≥ 0`. -/
theorem two_mul_twoColorNonIsoCount_odd_odd (n k : ℕ) :
    2 * twoColorNonIsoCount (2 * n + 1) (2 * k + 1) =
      ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
        twoColorNonIsoCount n k) +
      (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m)) := by
  rw [twoColorNonIsoCount]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨r, hr⟩; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    Finset.sum_attach (Finset.range (2 * n + 1)) (fun l ↦
      (∑ m ∈ Finset.range (2 * k + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
      (∑ m ∈ Finset.range (2 * k + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m))),
    Finset.sum_add_distrib,
    show (2 * n) / 2 = n by omega,
    show (2 * k + 1) / 2 = k by omega]
  have hev1 := even_doubleSum_odd_outer_odd_inner_add_diag twoColorNonIsoCount n k
  have hev2 := even_doubleSum_odd_outer_even_inner twoColorNonIsoCount n (k + 1)
  have htot : Even (
      (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
      (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 2),
        twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m)) +
      twoColorNonIsoCount n k) := by
    have hcomm :
        (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
        (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 2),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m)) +
        twoColorNonIsoCount n k =
        ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
          twoColorNonIsoCount n k) +
        (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * (k + 1)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * (k + 1) - 1 - m)) := by
      have hk1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have hk2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hk2, hk1]
      ring
    rw [hcomm]
    exact Even.add hev1 hev2
  have hdiv := Nat.mul_div_cancel' (even_iff_two_dvd.mp htot)
  omega

/-- Rational recurrence for `B_{2n+1, 2k+1}` for all `n, k ≥ 0`. -/
theorem rat_twoColorNonIsoCount_odd_odd (n k : ℕ) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k + 1) : ℚ) =
      (1 / 2 : ℚ) * ((∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 1),
        (twoColorNonIsoCount l m : ℚ) *
          (twoColorNonIsoCount (2 * n - l) (2 * k - m) : ℚ)) +
        (twoColorNonIsoCount n k : ℚ)) +
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * k + 2),
        (twoColorNonIsoCount l m : ℚ) *
          (twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_odd_odd n k)
  push_cast at h
  linarith

end TwoColorRecurrence

/-! ### Combinatorial Equivalence Classes and Color-Flip Symmetry -/

section CombinatorialBridge

/-- The finite set of flip-isomorphism equivalence classes of two-colored (`Bool`-labeled) binary
trees with `n` internal nodes and `k` black (`true`) nodes. -/
def twoColorNonIsoClasses (n k : ℕ) : Finset (Quotient (flipSetoid Bool)) :=
  (treesOfNumNodesAndBlack n k).image (Quotient.mk (flipSetoid Bool))

/-- Definitional unfolding of `twoColorNonIsoClasses`. -/
theorem twoColorNonIsoClasses_def (n k : ℕ) :
    twoColorNonIsoClasses n k =
      (treesOfNumNodesAndBlack n k).image (Quotient.mk (flipSetoid Bool)) := by
  unfold twoColorNonIsoClasses
  rfl

/-- Membership in `twoColorNonIsoClasses n k` characterizes classes with `n` nodes and `k` black
nodes. -/
@[simp, grind =]
theorem mem_twoColorNonIsoClasses_iff {q : Quotient (flipSetoid Bool)} {n k : ℕ} :
    q ∈ twoColorNonIsoClasses n k ↔ qNumNodes q = n ∧ qCountLabel true q = k := by
  simp only [twoColorNonIsoClasses_def, Finset.mem_image, mem_treesOfNumNodesAndBlack_iff]
  constructor
  · rintro ⟨t, ⟨hn, hk⟩, rfl⟩
    exact ⟨hn, hk⟩
  · rintro ⟨hn, hk⟩
    induction q using Quotient.ind with
    | _ t => exact ⟨t, ⟨hn, hk⟩, rfl⟩

private def qOfUnit : Quotient (flipSetoid Unit) → Quotient (flipSetoid Bool) :=
  Quotient.map ofUnit (fun _ _ h ↦ flipIso_ofUnit_iff.mpr h)

private lemma qOfUnit_mk (u : BinaryTree Unit) : qOfUnit ⟦u⟧ = ⟦ofUnit u⟧ :=
  rfl

private lemma qOfUnit_injective : Function.Injective qOfUnit := by
  intro q₁ q₂ h
  induction q₁, q₂ using Quotient.inductionOn₂ with
  | _ u v =>
    exact Quotient.sound (flipIso_ofUnit_iff.mp (Quotient.exact h))

private lemma card_twoColorNonIsoClasses_zero_right (n : ℕ) :
    #(twoColorNonIsoClasses n 0) = wedderburnEtherington n := by
  classical
  have himg : (nonIsoBinaryTreeClasses n).image qOfUnit = twoColorNonIsoClasses n 0 := by
    ext q
    simp only [Finset.mem_image, mem_nonIsoBinaryTreeClasses_iff, mem_twoColorNonIsoClasses_iff]
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      induction q₀ using Quotient.ind with
      | _ u =>
        rw [qOfUnit_mk]
        exact ⟨by simpa using hq₀, countLabel_true_ofUnit u⟩
    · rintro ⟨hn, hk⟩
      induction q using Quotient.ind with
      | _ t =>
        refine ⟨⟦t.map (fun _ ↦ ())⟧, ?_, ?_⟩
        · simpa [numNodes_map_unit] using hn
        · rw [qOfUnit_mk]
          exact Quotient.sound (by rw [ofUnit_map_of_countLabel_zero hk])
  rw [← himg, Finset.card_image_of_injective _ qOfUnit_injective, card_nonIsoBinaryTreeClasses]

private def childPairs (N C : ℕ) :
    Finset (Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool)) :=
  (Finset.range (N + 1)).biUnion fun l ↦
    (Finset.range (C + 1)).biUnion fun m ↦
      twoColorNonIsoClasses l m ×ˢ twoColorNonIsoClasses (N - l) (C - m)

private lemma mem_childPairs_iff {p : Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool)}
    {N C : ℕ} :
    p ∈ childPairs N C ↔
      qNumNodes p.1 + qNumNodes p.2 = N ∧
        qCountLabel true p.1 + qCountLabel true p.2 = C := by
  simp only [childPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    mem_twoColorNonIsoClasses_iff]
  constructor
  · rintro ⟨l, hl, m, hm, ⟨hn1, hc1⟩, ⟨hn2, hc2⟩⟩
    omega
  · rintro ⟨hn, hc⟩
    exact ⟨qNumNodes p.1, by omega, qCountLabel true p.1, by omega,
      ⟨rfl, rfl⟩, ⟨by omega, by omega⟩⟩

private lemma card_childPairs (N C : ℕ) :
    #(childPairs N C) =
      ∑ l ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (C + 1),
        #(twoColorNonIsoClasses l m) * #(twoColorNonIsoClasses (N - l) (C - m)) := by
  unfold childPairs
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.card_product]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, mem_twoColorNonIsoClasses_iff] at hp₁ hp₂
      exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  · intro l₁ _ l₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_biUnion, Finset.mem_product, mem_twoColorNonIsoClasses_iff] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, ⟨hn₁, _⟩, _⟩
    rcases hp₂ with ⟨_, _, ⟨hn₂, _⟩, _⟩
    exact hne (hn₁.symm.trans hn₂)

private lemma two_mul_card_image_nodeClass (b : Bool) (N C : ℕ) :
    2 * #((childPairs N C).image fun p ↦ nodeClass b s(p.1, p.2)) =
      #(childPairs N C) +
        if Even N ∧ Even C then #(twoColorNonIsoClasses (N / 2) (C / 2)) else 0 := by
  classical
  let S := (childPairs N C).image fun p ↦ nodeClass b s(p.1, p.2)
  have hmaps : ∀ p ∈ childPairs N C, nodeClass b s(p.1, p.2) ∈ S := fun p hp ↦
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hfib_eq := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool) ↦
      nodeClass b s(p.1, p.2)) hmaps
  let Diag := S.filter fun q ↦ ∃ q₀, q = nodeClass b s(q₀, q₀)
  have hsum2 :
      ∑ q ∈ S, (#((childPairs N C).filter fun p ↦ nodeClass b s(p.1, p.2) = q) +
        if q ∈ Diag then 1 else 0) = ∑ _q ∈ S, 2 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨⟨q₁, q₂⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [mem_childPairs_iff] at hp
    dsimp only at hp hq ⊢
    by_cases h12 : q₁ = q₂
    · subst h12
      have hmemD : nodeClass b s(q₁, q₁) ∈ Diag := Finset.mem_filter.mpr ⟨hq, ⟨q₁, rfl⟩⟩
      have hfib : ((childPairs N C).filter
          fun p ↦ nodeClass b s(p.1, p.2) = nodeClass b s(q₁, q₁)) = {(q₁, q₁)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, mem_childPairs_iff]
        constructor
        · rintro ⟨_, heq⟩
          have hs := (nodeClass_injective heq).2
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Prod.ext h1 h2
        · rintro rfl
          exact ⟨hp, rfl⟩
      simp [hmemD, hfib]
    · have hnotD : nodeClass b s(q₁, q₂) ∉ Diag := by
        simp only [Diag, Finset.mem_filter, not_and, not_exists]
        intro _ q₀ heq
        have hs := (nodeClass_injective heq).2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h12 rfl
      have hfib : ((childPairs N C).filter
          fun p ↦ nodeClass b s(p.1, p.2) = nodeClass b s(q₁, q₂)) = {(q₁, q₂), (q₂, q₁)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_childPairs_iff]
        constructor
        · rintro ⟨_, heq⟩
          have hs := (nodeClass_injective heq).2
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hp, rfl⟩
          · dsimp only
            exact ⟨⟨by omega, by omega⟩, by simp [Sym2.eq_swap]⟩
      have hne : (q₁, q₂) ≠ (q₂, q₁) := fun h ↦ h12 (congrArg Prod.fst h)
      simp [hnotD, hfib, Finset.card_pair hne]
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul,
    mul_comm, ← hfib_eq] at hsum2
  change #(childPairs N C) + #Diag = 2 * #S at hsum2
  have hDiag : #Diag =
      if Even N ∧ Even C then #(twoColorNonIsoClasses (N / 2) (C / 2)) else 0 := by
    split_ifs with hev
    · rcases hev with ⟨⟨n₀, hn₀⟩, ⟨c₀, hc₀⟩⟩
      have himg : Diag = (twoColorNonIsoClasses (N / 2) (C / 2)).image
          (fun q₀ ↦ nodeClass b s(q₀, q₀)) := by
        ext q
        simp only [Diag, S, Finset.mem_filter, Finset.mem_image, mem_childPairs_iff,
          mem_twoColorNonIsoClasses_iff]
        constructor
        · rintro ⟨⟨⟨p₁, p₂⟩, ⟨hpN, hpC⟩, hqp⟩, q₀, rfl⟩
          dsimp only at hpN hpC hqp
          have hs := (nodeClass_injective hqp).2
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
            · rw [hp1, hp2] at hpN hpC
              exact ⟨q₀, ⟨by omega, by omega⟩, rfl⟩
        · rintro ⟨q₀, ⟨hqN, hqC⟩, rfl⟩
          exact ⟨⟨(q₀, q₀), ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩, q₀, rfl⟩
      rw [himg, Finset.card_image_of_injective]
      intro q₁ q₂ heq
      have hs := (nodeClass_injective heq).2
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
    · have hemp : Diag = ∅ := by
        ext q
        simp only [Diag, S, Finset.mem_filter, Finset.mem_image, mem_childPairs_iff,
          Finset.notMem_empty, iff_false, not_and, not_exists]
        rintro ⟨⟨p₁, p₂⟩, ⟨hpN, hpC⟩, hqp⟩ q₀ rfl
        dsimp only at hpN hpC hqp
        have hs := (nodeClass_injective hqp).2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
          · rw [hp1, hp2] at hpN hpC
            exact hev ⟨⟨qNumNodes q₀, by omega⟩, ⟨qCountLabel true q₀, by omega⟩⟩
      simp [hemp]
  rw [hDiag] at hsum2
  change 2 * #S = _
  omega

/-- The number of flip-isomorphism equivalence classes of two-colored binary trees with `n`
internal nodes and `k` black nodes equals `twoColorNonIsoCount n k` (`B_{n, k}`). -/
theorem card_twoColorNonIsoClasses (n k : ℕ) :
    #(twoColorNonIsoClasses n k) = twoColorNonIsoCount n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases n with
    | zero =>
      cases k with
      | zero =>
        have h0 : twoColorNonIsoClasses 0 0 = {(⟦.nil⟧ : Quotient (flipSetoid Bool))} := by
          ext q
          simp only [mem_twoColorNonIsoClasses_iff, qNumNodes_eq_zero_iff, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro rfl
          simp
        simp [h0]
      | succ k =>
        have hemp : twoColorNonIsoClasses 0 (k + 1) = ∅ := by
          ext q
          simp only [mem_twoColorNonIsoClasses_iff, Finset.notMem_empty, iff_false, not_and]
          intro hq
          have hle := qCountLabel_le_qNumNodes true q
          omega
        simp [hemp]
    | succ n =>
      cases k with
      | zero =>
        rw [card_twoColorNonIsoClasses_zero_right, twoColorNonIsoCount_zero_right]
      | succ k =>
        let S₁ := (childPairs n k).image fun p ↦ nodeClass true s(p.1, p.2)
        let S₂ := (childPairs n (k + 1)).image fun p ↦ nodeClass false s(p.1, p.2)
        have hunion : twoColorNonIsoClasses (n + 1) (k + 1) = S₁ ∪ S₂ := by
          ext q
          simp only [S₁, S₂, mem_twoColorNonIsoClasses_iff, Finset.mem_union, Finset.mem_image,
            mem_childPairs_iff]
          constructor
          · rintro ⟨hn, hk⟩
            have hne : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Bool)) := by
              intro h; rw [h, qNumNodes_nil] at hn; omega
            obtain ⟨b, s, rfl⟩ := exists_nodeClass_of_ne_nil hne
            induction s using Sym2.ind with
            | _ q₁ q₂ =>
              rw [qNumNodes_nodeClass] at hn
              rw [qCountLabel_nodeClass] at hk
              cases b
              · exact Or.inr ⟨(q₁, q₂), ⟨by dsimp only; omega, by simpa using hk⟩, rfl⟩
              · exact Or.inl ⟨(q₁, q₂), ⟨by dsimp only; omega, by dsimp only; simp at hk; omega⟩,
                  rfl⟩
          · rintro (⟨⟨q₁, q₂⟩, ⟨hn, hk⟩, rfl⟩ | ⟨⟨q₁, q₂⟩, ⟨hn, hk⟩, rfl⟩)
            · dsimp only at hn hk
              simp [qNumNodes_nodeClass, qCountLabel_nodeClass, hn, hk]
            · dsimp only at hn hk
              simp [qNumNodes_nodeClass, qCountLabel_nodeClass, hn, hk]
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro q hq₁ hq₂
          obtain ⟨p₁, _, hp₁⟩ := Finset.mem_image.mp hq₁
          obtain ⟨p₂, _, hp₂⟩ := Finset.mem_image.mp hq₂
          have hb := (nodeClass_injective (hp₁.trans hp₂.symm)).1
          cases hb
        have hcard1 := two_mul_card_image_nodeClass true n k
        have hcard2 := two_mul_card_image_nodeClass false n (k + 1)
        have hP1 : #(childPairs n k) =
            ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 1),
              twoColorNonIsoCount l m * twoColorNonIsoCount (n - l) (k - m) := by
          rw [card_childPairs]
          refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          have hl' : l < n + 1 := Finset.mem_range.mp hl
          rw [ih l hl', ih (n - l) (by omega)]
        have hP2 : #(childPairs n (k + 1)) =
            ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 2),
              twoColorNonIsoCount l m * twoColorNonIsoCount (n - l) (k + 1 - m) := by
          rw [card_childPairs]
          refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          have hl' : l < n + 1 := Finset.mem_range.mp hl
          rw [ih l hl', ih (n - l) (by omega)]
        have h2card : 2 * #(twoColorNonIsoClasses (n + 1) (k + 1)) = 2 * #S₁ + 2 * #S₂ := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          ring
        rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hr1 : 0 < r := by omega
          have hn2r : n + 1 = 2 * r := by omega
          have hnot_ev_n : ¬ Even n := by rintro ⟨t, ht⟩; omega
          have hd1 : (if Even n ∧ Even k then
              #(twoColorNonIsoClasses (n / 2) (k / 2)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot_ev_n
          have hd2 : (if Even n ∧ Even (k + 1) then
              #(twoColorNonIsoClasses (n / 2) ((k + 1) / 2)) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot_ev_n
          rw [hd1, add_zero, hP1] at hcard1
          rw [hd2, add_zero, hP2] at hcard2
          have hrec := two_mul_twoColorNonIsoCount_even hr1 (Nat.succ_pos k)
          simp only [Nat.succ_eq_add_one] at hrec
          rw [← hn2r, show k + 1 + 1 = k + 2 by omega] at hrec
          simp only [Nat.add_sub_cancel] at hrec
          change 2 * #S₁ = _ at hcard1
          change 2 * #S₂ = _ at hcard2
          omega
        · have hn_ev : Even n := ⟨r, by omega⟩
          have hn2r : n + 1 = 2 * r + 1 := by omega
          have hdiv_n : n / 2 = r := by omega
          rcases Nat.even_or_odd (k + 1) with ⟨s, hs⟩ | ⟨s, hs⟩
          · have hs1 : 0 < s := by omega
            have hk2s : k + 1 = 2 * s := by omega
            have hnot_ev_k : ¬ Even k := by rintro ⟨t, ht⟩; omega
            have hk_ev1 : Even (k + 1) := ⟨s, by omega⟩
            have hd1 : (if Even n ∧ Even k then
                #(twoColorNonIsoClasses (n / 2) (k / 2)) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot_ev_k
            have hd2 : (if Even n ∧ Even (k + 1) then
                #(twoColorNonIsoClasses (n / 2) ((k + 1) / 2)) else 0) =
                twoColorNonIsoCount r s := by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn_ev, hk_ev1⟩ h, hdiv_n,
                show (k + 1) / 2 = s by omega, ih r (by omega)]
            rw [hd1, add_zero, hP1] at hcard1
            rw [hd2, hP2] at hcard2
            have hrec := two_mul_twoColorNonIsoCount_odd_even r hs1
            rw [← hn2r, ← hk2s, show 2 * r = n by omega,
              show k + 1 + 1 = k + 2 by omega] at hrec
            simp only [Nat.add_sub_cancel] at hrec
            change 2 * #S₁ = _ at hcard1
            change 2 * #S₂ = _ at hcard2
            omega
          · have hk2s : k + 1 = 2 * s + 1 := by omega
            have hk_ev : Even k := ⟨s, by omega⟩
            have hnot_ev_k1 : ¬ Even (k + 1) := by rintro ⟨t, ht⟩; omega
            have hd1 : (if Even n ∧ Even k then
                #(twoColorNonIsoClasses (n / 2) (k / 2)) else 0) =
                twoColorNonIsoCount r s := by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn_ev, hk_ev⟩ h, hdiv_n,
                show k / 2 = s by omega, ih r (by omega)]
            have hd2 : (if Even n ∧ Even (k + 1) then
                #(twoColorNonIsoClasses (n / 2) ((k + 1) / 2)) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot_ev_k1
            rw [hd1, hP1] at hcard1
            rw [hd2, add_zero, hP2] at hcard2
            have hrec := two_mul_twoColorNonIsoCount_odd_odd r s
            rw [← hn2r, show 2 * s + 2 = k + 2 by omega, ← hk2s, show 2 * r = n by omega,
              show 2 * s = k by omega] at hrec
            change 2 * #S₁ = _ at hcard1
            change 2 * #S₂ = _ at hcard2
            omega

/-- Vanishing above the diagonal: `B_{n, k} = 0` whenever `k > n`. -/
theorem twoColorNonIsoCount_eq_zero_of_gt {n k : ℕ} (hk : n < k) :
    twoColorNonIsoCount n k = 0 := by
  rw [← card_twoColorNonIsoClasses]
  suffices twoColorNonIsoClasses n k = ∅ by simp [this]
  ext q
  simp only [mem_twoColorNonIsoClasses_iff, Finset.notMem_empty, iff_false, not_and]
  intro hn hq
  have hle := qCountLabel_le_qNumNodes true q
  omega

private def qInvertColors : Quotient (flipSetoid Bool) → Quotient (flipSetoid Bool) :=
  Quotient.map invertColors (fun _ _ h ↦ flipIso_invertColors_iff.mpr h)

private lemma qInvertColors_mk (t : BinaryTree Bool) :
    qInvertColors ⟦t⟧ = ⟦invertColors t⟧ :=
  rfl

private lemma qInvertColors_involutive : Function.Involutive qInvertColors := by
  intro q
  induction q using Quotient.ind with
  | _ t => exact congrArg (Quotient.mk (flipSetoid Bool)) (invertColors_invertColors t)

/-- Color-flip symmetry `B_{n, n - k} = B_{n, k}` for `k ≤ n`. -/
theorem twoColorNonIsoCount_symm {n k : ℕ} (hk : k ≤ n) :
    twoColorNonIsoCount n (n - k) = twoColorNonIsoCount n k := by
  rw [← card_twoColorNonIsoClasses, ← card_twoColorNonIsoClasses]
  have himg :
      (twoColorNonIsoClasses n k).image qInvertColors = twoColorNonIsoClasses n (n - k) := by
    ext q
    simp only [Finset.mem_image, mem_twoColorNonIsoClasses_iff]
    constructor
    · rintro ⟨q₀, ⟨hn₀, hk₀⟩, rfl⟩
      induction q₀ using Quotient.ind with
      | _ t =>
        rw [qInvertColors_mk]
        rw [qNumNodes_mk] at hn₀
        rw [qCountLabel_mk] at hk₀
        simp [hn₀, hk₀]
    · rintro ⟨hn, hnk⟩
      refine ⟨qInvertColors q, ?_, qInvertColors_involutive q⟩
      induction q using Quotient.ind with
      | _ t =>
        rw [qInvertColors_mk]
        rw [qNumNodes_mk] at hn
        rw [qCountLabel_mk] at hnk
        refine ⟨by simp [hn], ?_⟩
        simp only [qCountLabel_mk, countLabel_true_invertColors]
        omega
  rw [← himg, Finset.card_image_of_injective _ qInvertColors_involutive.injective]

/-- All-black trees equal all-white trees: `B_{n, n} = B_n` (`wedderburnEtherington n`). -/
@[simp, grind =]
theorem twoColorNonIsoCount_self (n : ℕ) :
    twoColorNonIsoCount n n = wedderburnEtherington n := by
  have h := twoColorNonIsoCount_symm (le_refl n)
  rw [Nat.sub_self, twoColorNonIsoCount_zero_right] at h
  exact h.symm

end CombinatorialBridge

/-! ### Table 2 (`\label{tbla2color}`) Verification -/

section Table2

private def dpLookup (rows : List (List ℕ)) (n k : ℕ) : ℕ :=
  (rows.getD n []).getD k 0

private def dpNextEntry (rows : List (List ℕ)) (n k : ℕ) : ℕ :=
  match k with
  | 0 =>
    match n with
    | 0 => 1
    | m + 1 =>
      let s := ((List.range (m + 2)).map fun j ↦
        dpLookup rows (m + 1 - j) 0 * dpLookup rows j 0).sum
      if (m + 2) % 2 == 0 then s / 2 else (s + dpLookup rows ((m + 1) / 2) 0) / 2
  | k' + 1 =>
    let s := ((List.range (n + 1)).map fun l ↦
      ((List.range (k' + 1)).map fun m ↦
        dpLookup rows l m * dpLookup rows (n - l) (k' - m)).sum +
      ((List.range (k' + 2)).map fun m ↦
        dpLookup rows l m * dpLookup rows (n - l) (k' + 1 - m)).sum).sum
    if (n + 1) % 2 == 0 then s / 2
    else (s + dpLookup rows (n / 2) ((k' + 1) / 2)) / 2

private def dpRows : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    let prev := dpRows n
    prev ++ [(List.range (n + 2)).map (dpNextEntry prev n)]

private lemma dpRows_length (N : ℕ) : (dpRows N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [dpRows, ih]

private lemma list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma dpRows_correct (N : ℕ) :
    ∀ n ≤ N, ∀ k, dpLookup (dpRows N) n k = twoColorNonIsoCount n k := by
  induction N with
  | zero =>
    intro n hn k
    have hn0 : n = 0 := by omega
    subst hn0
    cases k <;> simp [dpLookup, dpRows]
  | succ N ih =>
    intro n hn k
    rcases Nat.lt_or_eq_of_le hn with hlt | rfl
    · have hle : n ≤ N := by omega
      have hlen : n < (dpRows N).length := by rw [dpRows_length]; omega
      simp only [dpRows, dpLookup, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlen]
      exact ih n hle k
    · have hlen : (dpRows N).length = N + 1 := dpRows_length N
      simp only [dpRows, dpLookup, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), show N + 1 - (dpRows N).length = 0 by omega]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      by_cases hk : k < N + 2
      · rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
        cases k with
        | zero =>
          cases N with
          | zero =>
            simp [dpNextEntry]
          | succ m =>
            simp only [dpNextEntry, twoColorNonIsoCount_zero_right]
            have hsum :
                ((List.range (m + 2)).map fun j ↦
                  dpLookup (dpRows (m + 1)) (m + 1 - j) 0 * dpLookup (dpRows (m + 1)) j 0).sum =
                ∑ j ∈ Finset.range (m + 2),
                  wedderburnEtherington (m + 1 - j) * wedderburnEtherington j := by
              rw [← list_sum_map_range]
              congr 1
              refine List.map_congr_left fun j hj ↦ ?_
              have hj' : j < m + 2 := List.mem_range.mp hj
              rw [ih (m + 1 - j) (by omega) 0, ih j (by omega) 0,
                twoColorNonIsoCount_zero_right, twoColorNonIsoCount_zero_right]
            rcases Nat.even_or_odd (m + 2) with ⟨r, hr⟩ | ⟨r, hr⟩
            · have hb : ((m + 2) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
              have hr1 : 1 ≤ r := by omega
              have hm2 : m + 2 = 2 * r := by omega
              have hm1 : m + 1 = 2 * r - 1 := by omega
              simp only [hb, ↓reduceIte]
              rw [hsum, hm2, hm1]
              have hrec := two_mul_wedderburnEtherington_two_mul hr1
              omega
            · have hb : ((m + 2) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
              have hr1 : 1 ≤ r := by omega
              have hm2 : m + 2 = 2 * r + 1 := by omega
              have hm1 : m + 1 = 2 * r := by omega
              have hdiv : (m + 1) / 2 = r := by omega
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              rw [hsum, hdiv, ih r (by omega) 0, twoColorNonIsoCount_zero_right, hm2, hm1]
              have hrec := two_mul_wedderburnEtherington_two_mul_add_one hr1
              omega
        | succ k' =>
          simp only [dpNextEntry]
          have hsum :
              ((List.range (N + 1)).map fun l ↦
                ((List.range (k' + 1)).map fun m ↦
                  dpLookup (dpRows N) l m * dpLookup (dpRows N) (N - l) (k' - m)).sum +
                ((List.range (k' + 2)).map fun m ↦
                  dpLookup (dpRows N) l m * dpLookup (dpRows N) (N - l) (k' + 1 - m)).sum).sum =
              ∑ l ∈ (Finset.range (N + 1)).attach,
                ((∑ m ∈ Finset.range (k' + 1),
                  twoColorNonIsoCount l.1 m * twoColorNonIsoCount (N - l.1) (k' - m)) +
                (∑ m ∈ Finset.range (k' + 2),
                  twoColorNonIsoCount l.1 m * twoColorNonIsoCount (N - l.1) (k' + 1 - m))) := by
            rw [Finset.sum_attach (Finset.range (N + 1)) (fun l ↦
              (∑ m ∈ Finset.range (k' + 1),
                twoColorNonIsoCount l m * twoColorNonIsoCount (N - l) (k' - m)) +
              (∑ m ∈ Finset.range (k' + 2),
                twoColorNonIsoCount l m * twoColorNonIsoCount (N - l) (k' + 1 - m))),
              ← list_sum_map_range]
            congr 1
            refine List.map_congr_left fun l hl ↦ ?_
            have hl' : l < N + 1 := List.mem_range.mp hl
            congr 1
            · rw [← list_sum_map_range]
              congr 1
              refine List.map_congr_left fun m _ ↦ ?_
              rw [ih l (by omega) m, ih (N - l) (by omega) (k' - m)]
            · rw [← list_sum_map_range]
              congr 1
              refine List.map_congr_left fun m _ ↦ ?_
              rw [ih l (by omega) m, ih (N - l) (by omega) (k' + 1 - m)]
          rw [hsum, twoColorNonIsoCount]
          by_cases hev : Even (N + 1)
          · have hb : ((N + 1) % 2 == 0) = true := beq_iff_eq.mpr (Nat.even_iff.mp hev)
            simp only [hb, ↓reduceIte, hev]
          · have hb : ((N + 1) % 2 == 0) = false :=
              beq_eq_false_iff_ne.mpr (mt Nat.even_iff.mpr hev)
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hev]
            rw [ih (N / 2) (by omega) ((k' + 1) / 2)]
      · have hlen_row : ((List.range (N + 2)).map (dpNextEntry (dpRows N) N)).length = N + 2 := by
          simp
        rw [List.getElem?_eq_none (by omega), Option.getD_none,
          twoColorNonIsoCount_eq_zero_of_gt (by omega)]

/-- Complete verification of Table 2 (`\label{tbla2color}`) for `0 ≤ n ≤ 10` and `0 ≤ k ≤ 10`. -/
theorem twoColorNonIsoCount_table2 :
    (List.range 11).map (fun n ↦ (List.range 11).map (fun k ↦ twoColorNonIsoCount n k)) =
      [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
       [2, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0],
       [3, 11, 16, 11, 3, 0, 0, 0, 0, 0, 0],
       [6, 26, 50, 50, 26, 6, 0, 0, 0, 0, 0],
       [11, 60, 143, 188, 143, 60, 11, 0, 0, 0, 0],
       [23, 142, 404, 656, 656, 404, 142, 23, 0, 0, 0],
       [46, 334, 1105, 2143, 2652, 2143, 1105, 334, 46, 0, 0],
       [98, 794, 2995, 6737, 9934, 9934, 6737, 2995, 794, 98, 0],
       [207, 1888, 7999, 20504, 35080, 41788, 35080, 20504, 7999, 1888, 207]] := by
  have heq :
      (List.range 11).map (fun n ↦ (List.range 11).map (fun k ↦ twoColorNonIsoCount n k)) =
      (List.range 11).map (fun n ↦ (List.range 11).map (fun k ↦ dpLookup (dpRows 10) n k)) := by
    refine List.map_congr_left fun n hn ↦ List.map_congr_left fun k _ ↦ ?_
    have hn' : n ≤ 10 := by have := List.mem_range.mp hn; omega
    exact (dpRows_correct 10 n hn' k).symm
  rw [heq]
  decide

end Table2

/-! ### Tightened Summation-Bound Recurrences -/

section TightenedBounds

private lemma sum_range_twoColorNonIsoCount_eq_Icc {L N C : ℕ} (hL : L ≤ N) :
    ∑ m ∈ Finset.range (C + 1),
      twoColorNonIsoCount L m * twoColorNonIsoCount (N - L) (C - m) =
    ∑ m ∈ Finset.Icc (max 0 (L + C - N)) (min L C),
      twoColorNonIsoCount L m * twoColorNonIsoCount (N - L) (C - m) := by
  symm
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    by_cases h1 : m ≤ L
    · have h2 : N - L < C - m := by omega
      rw [twoColorNonIsoCount_eq_zero_of_gt h2, mul_zero]
    · rw [twoColorNonIsoCount_eq_zero_of_gt (by omega : L < m), zero_mul]

/-- Integer tightened-bound recurrence for `B_{2n, k}` (`n > 0, k > 0`). -/
theorem two_mul_twoColorNonIsoCount_even_Icc {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    2 * twoColorNonIsoCount (2 * n) k =
      (∑ l ∈ Finset.range (2 * n),
        ∑ m ∈ Finset.Icc (max 0 (l + k - 2 * n)) (min l (k - 1)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - 1 - l) (k - 1 - m)) +
      (∑ l ∈ Finset.range (2 * n),
        ∑ m ∈ Finset.Icc (max 0 (l + k + 1 - 2 * n)) (min l k),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - 1 - l) (k - m)) := by
  rw [two_mul_twoColorNonIsoCount_even hn hk]
  congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n - 1 := by have := Finset.mem_range.mp hl; omega
    have hsub := sum_range_twoColorNonIsoCount_eq_Icc (C := k - 1) hl'
    rw [show k - 1 + 1 = k by omega, show l + (k - 1) - (2 * n - 1) = l + k - 2 * n by omega]
      at hsub
    exact hsub
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n - 1 := by have := Finset.mem_range.mp hl; omega
    rw [sum_range_twoColorNonIsoCount_eq_Icc hl']
    have heq : l + k - (2 * n - 1) = l + k + 1 - 2 * n := by omega
    rw [heq]

/-- Rational tightened-bound recurrence for `B_{2n, k}` (`n > 0, k > 0`), split form. -/
theorem rat_twoColorNonIsoCount_even_Icc {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n) k : ℚ) =
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n),
        ∑ m ∈ Finset.Icc (max 0 (l + k - 2 * n)) (min l (k - 1)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - 1 - l) (k - 1 - m) : ℚ)) +
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n),
        ∑ m ∈ Finset.Icc (max 0 (l + k + 1 - 2 * n)) (min l k),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - 1 - l) (k - m) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_even_Icc hn hk)
  push_cast at h
  linarith

/-- Combined `r ∈ {0, 1}` rational tightened-bound recurrence for `B_{2n, k}` (`n > 0, k > 0`). -/
theorem rat_twoColorNonIsoCount_even_Icc_sum_two {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n) k : ℚ) =
      (1 / 2 : ℚ) * ∑ r ∈ Finset.range 2, ∑ l ∈ Finset.range (2 * n),
        ∑ m ∈ Finset.Icc (max 0 (l + k + 1 - r - 2 * n)) (min l (k - r)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - 1 - l) (k - r - m) : ℚ) := by
  rw [rat_twoColorNonIsoCount_even_Icc hn hk, Finset.sum_range_succ (n := 1),
    Finset.sum_range_one]
  simp only [Nat.sub_zero, show ∀ l : ℕ, l + k + 1 - 1 = l + k from fun _ ↦ by omega]
  ring

/-- Integer tightened-bound recurrence for `B_{2n+1, 2k}` (`n ≥ 0, k > 0`). -/
theorem two_mul_twoColorNonIsoCount_odd_even_Icc (n : ℕ) {k : ℕ} (hk : 0 < k) :
    2 * twoColorNonIsoCount (2 * n + 1) (2 * k) =
      (∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 1 - 2 * n)) (min l (2 * k - 1)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - 1 - m)) +
      ((∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 2 * n)) (min l (2 * k)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
        twoColorNonIsoCount n k) := by
  rw [two_mul_twoColorNonIsoCount_odd_even n hk]
  congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n := by have := Finset.mem_range.mp hl; omega
    have hsub := sum_range_twoColorNonIsoCount_eq_Icc (C := 2 * k - 1) hl'
    rw [show 2 * k - 1 + 1 = 2 * k by omega,
      show l + (2 * k - 1) - 2 * n = l + 2 * k - 1 - 2 * n by omega] at hsub
    exact hsub
  · congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n := by have := Finset.mem_range.mp hl; omega
    exact sum_range_twoColorNonIsoCount_eq_Icc hl'

/-- Rational tightened-bound recurrence for `B_{2n+1, 2k}` (`n ≥ 0, k > 0`). -/
theorem rat_twoColorNonIsoCount_odd_even_Icc (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k) : ℚ) =
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 1 - 2 * n)) (min l (2 * k - 1)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k - 1 - m) : ℚ)) +
      (1 / 2 : ℚ) * ((∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 2 * n)) (min l (2 * k)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k - m) : ℚ)) +
        (twoColorNonIsoCount n k : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_odd_even_Icc n hk)
  push_cast at h
  linarith

/-- Combined `r ∈ {0, 1}` rational tightened-bound recurrence for `B_{2n+1, 2k}` (`n ≥ 0`,
`k > 0`). -/
theorem rat_twoColorNonIsoCount_odd_even_Icc_sum_two (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k) : ℚ) =
      (1 / 2 : ℚ) * (∑ r ∈ Finset.range 2, ∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - r - 2 * n)) (min l (2 * k - r)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k - r - m) : ℚ)) +
      (1 / 2 : ℚ) * (twoColorNonIsoCount n k : ℚ) := by
  rw [rat_twoColorNonIsoCount_odd_even_Icc n hk, Finset.sum_range_succ (n := 1),
    Finset.sum_range_one]
  simp only [Nat.sub_zero]
  ring

/-- Integer tightened-bound recurrence for `B_{2n+1, 2k+1}` (`n ≥ 0, k ≥ 0`). -/
theorem two_mul_twoColorNonIsoCount_odd_odd_Icc (n k : ℕ) :
    2 * twoColorNonIsoCount (2 * n + 1) (2 * k + 1) =
      ((∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 2 * n)) (min l (2 * k)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k - m)) +
        twoColorNonIsoCount n k) +
      (∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k + 1 - 2 * n)) (min l (2 * k + 1)),
          twoColorNonIsoCount l m * twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m)) := by
  rw [two_mul_twoColorNonIsoCount_odd_odd n k]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n := by have := Finset.mem_range.mp hl; omega
    exact sum_range_twoColorNonIsoCount_eq_Icc hl'
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l ≤ 2 * n := by have := Finset.mem_range.mp hl; omega
    simpa [Nat.add_assoc] using sum_range_twoColorNonIsoCount_eq_Icc (C := 2 * k + 1) hl'

/-- Rational tightened-bound recurrence for `B_{2n+1, 2k+1}` (`n ≥ 0, k ≥ 0`). -/
theorem rat_twoColorNonIsoCount_odd_odd_Icc (n k : ℕ) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k + 1) : ℚ) =
      (1 / 2 : ℚ) * ((∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k - 2 * n)) (min l (2 * k)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k - m) : ℚ)) +
        (twoColorNonIsoCount n k : ℚ)) +
      (1 / 2 : ℚ) * (∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k + 1 - 2 * n)) (min l (2 * k + 1)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k + 1 - m) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_twoColorNonIsoCount_odd_odd_Icc n k)
  push_cast at h
  linarith

/-- Combined `r ∈ {0, 1}` rational tightened-bound recurrence for `B_{2n+1, 2k+1}` (`n ≥ 0`,
`k ≥ 0`). -/
theorem rat_twoColorNonIsoCount_odd_odd_Icc_sum_two (n k : ℕ) :
    (twoColorNonIsoCount (2 * n + 1) (2 * k + 1) : ℚ) =
      (1 / 2 : ℚ) * (∑ r ∈ Finset.range 2, ∑ l ∈ Finset.range (2 * n + 1),
        ∑ m ∈ Finset.Icc (max 0 (l + 2 * k + r - 2 * n)) (min l (2 * k + r)),
          (twoColorNonIsoCount l m : ℚ) *
            (twoColorNonIsoCount (2 * n - l) (2 * k + r - m) : ℚ)) +
      (1 / 2 : ℚ) * (twoColorNonIsoCount n k : ℚ) := by
  rw [rat_twoColorNonIsoCount_odd_odd_Icc n k, Finset.sum_range_succ (n := 1),
    Finset.sum_range_one]
  simp only [Nat.add_zero]
  ring

end TightenedBounds

end Papers.arxiv_2503_02663
