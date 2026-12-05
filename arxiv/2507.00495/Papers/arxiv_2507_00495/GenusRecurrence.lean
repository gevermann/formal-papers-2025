module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Azim Shaikh, Amitabha Tripathi, "On
   the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II", arXiv:2507.00495
   (arXiv:2507.00495v1), https://arxiv.org/abs/2507.00495v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00495.AperySet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Genus Recurrences and Partial Apéry Sums for Even-Stepped Subsequences

This module formalizes the coupled first-order recurrences for the partial Apéry sums `A_k` and
`B_k` and the closed-form summation formula for almost-constant greedy decompositions from
Subsection 3.4 of Shaikh and Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci
Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_00495.aperySumA`, `Papers.arxiv_2507_00495.aperySumB`: partial Apéry sums
  `A_k = ∑_{x=1}^{F_{(k+1)d}/F_d - 1} s(x)` and
  `B_k = ∑_{x=1}^{(F_{(k+1)d} - F_{kd})/F_d - 1} s(x)`.
- `Papers.arxiv_2507_00495.sum_Ico_shift_mul_fibWeight`,
  `Papers.arxiv_2507_00495.two_mul_sum_Ico_mul_fibWeight`: shifted-interval and block-summation
  identities for `subseqAperyElem`.
- `Papers.arxiv_2507_00495.aperySumA_one`, `Papers.arxiv_2507_00495.aperySumA_one_rat`,
  `Papers.arxiv_2507_00495.aperySumB_one`, `Papers.arxiv_2507_00495.aperySumB_one_rat`:
  initial values of `A_1` and `B_1` in `ℕ` and `ℚ`.
- `Papers.arxiv_2507_00495.aperySumA_succ`, `Papers.arxiv_2507_00495.aperySumA_succ_rat`,
  `Papers.arxiv_2507_00495.aperySumB_succ`, `Papers.arxiv_2507_00495.aperySumB_succ_rat`:
  coupled first-order recurrences for `A_{k+1}` and `B_{k+1}` in `ℕ` and `ℚ`.
- `Papers.arxiv_2507_00495.sum_subseqAperyElem_of_almost_const_nat`,
  `Papers.arxiv_2507_00495.sum_subseqAperyElem_of_almost_const_fib_nat`,
  `Papers.arxiv_2507_00495.sum_subseqAperyElem_of_almost_const`: closed-form summation formulas
  for targets `X` whose lower greedy coefficients `λ_1, ..., λ_{k-2}` all equal `L_d - 2` (stating
  the result without the redundant `a, b ≤ L_{d-1}` assumption).
- `Papers.arxiv_2507_00495.genus_recurrence_literal_typo_counterexample`,
  `Papers.arxiv_2507_00495.almost_const_coeff_exceeds_lucas_pred`: standing-assumption
  counterexample to the misplaced-brace expression on line 1104 of `Ryan.tex`, and concrete witness
  showing that almost-constant greedy decompositions attain top coefficient `L_d - 1 > L_{d-1}`.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`), Subsection 3.4
(`\label{spcases_subsection}`, lines 1096–1178):

- `\label{genus_recurrence}` — `aperySumA`, `aperySumB`, `aperySumA_one`, `aperySumA_one_rat`,
  `aperySumB_one`, `aperySumB_one_rat`, `aperySumA_succ`, `aperySumA_succ_rat`, `aperySumB_succ`,
  `aperySumB_succ_rat`, `genus_recurrence_literal_typo_counterexample`.
- `\eqref{s_reduction}` and `\eqref{i_sum}` — `sum_Ico_shift_mul_fibWeight`,
  `two_mul_sum_Ico_mul_fibWeight`.
- `\eqref{ugly_sum}` — `sum_subseqAperyElem_of_almost_const_nat`,
  `sum_subseqAperyElem_of_almost_const_fib_nat`, `sum_subseqAperyElem_of_almost_const`,
  `almost_const_coeff_exceeds_lucas_pred`.

## Formalization Notes

* In `Ryan.tex` (`arXiv:2507.00495v1`, Proposition
  `\ref{genus_recurrence}`, line 1104), the printed numerator `F_{(k+2)d} - F_{(k+1)d - F_{kd}}`
  for `B_{k+1}` has a misplaced closing brace for `F_{(k+2)d} - F_{(k+1)d} - F_{kd}` (written
  correctly on line 1151 at the conclusion of its proof). Under all standing assumptions at
  `a = 1, b = 1, n = 5, d = 4, k = 1` (`gcd(F_5, F_4) = gcd(5, 3) = 1`, `(k + 1) * d - F_{kd} =
  8 - 3 = 5 > 0`), `F_{(k+1)d - F_{kd}} = F_5 = 5` whereas `F_{(k+1)d} - F_{kd} = 21 - 3 = 18`,
  and the literal line-1104 right-hand side disagrees with `B_2`
  (`genus_recurrence_literal_typo_counterexample`). The repaired recurrence holds for all `1 ≤ k`
  and even `d ≥ 2` (`aperySumB_succ`, `aperySumB_succ_rat`).
-/

public section

namespace Papers.arxiv_2507_00495

section Helpers

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp only [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma icc_insert_top {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma top_not_mem_icc (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : b ∉ Finset.Icc a (b - 1) := by
  simp only [Finset.mem_Icc]; omega

private lemma ico_split_union {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega

private lemma ico_disjoint (a b c : ℕ) : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
  rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega

end Helpers

section GenusRecurrenceAndAlmostConstantSum

/-- Partial Apéry sum `A_k = ∑_{x=1}^{F_{(k+1)d}/F_d - 1} s(x)` (`A_0 = 0`). -/
noncomputable def aperySumA (a b n d k : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico 1 (fibWeight d (k + 1)), subseqAperyElem a b n d x

/-- Definitional unfolding of `aperySumA`. -/
theorem aperySumA_def (a b n d k : ℕ) :
    aperySumA a b n d k =
      ∑ x ∈ Finset.Ico 1 (fibWeight d (k + 1)), subseqAperyElem a b n d x := by
  rfl

/-- `aperySumA a b n d 0 = 0` for `1 ≤ d`. -/
@[simp, grind =]
theorem aperySumA_zero {a b n d : ℕ} (hd : 1 ≤ d) : aperySumA a b n d 0 = 0 := by
  simp [aperySumA, fibWeight_one hd]

/-- Partial Apéry sum `B_k = ∑_{x=1}^{(F_{(k+1)d} - F_{kd})/F_d - 1} s(x)` (`B_0 = 0`). -/
noncomputable def aperySumB (a b n d k : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico 1 (fibWeight d (k + 1) - fibWeight d k), subseqAperyElem a b n d x

/-- Definitional unfolding of `aperySumB`. -/
theorem aperySumB_def (a b n d k : ℕ) :
    aperySumB a b n d k =
      ∑ x ∈ Finset.Ico 1 (fibWeight d (k + 1) - fibWeight d k), subseqAperyElem a b n d x := by
  rfl

/-- `aperySumB a b n d 0 = 0` for `1 ≤ d`. -/
@[simp, grind =]
theorem aperySumB_zero {a b n d : ℕ} (hd : 1 ≤ d) : aperySumB a b n d 0 = 0 := by
  simp [aperySumB, fibWeight_one hd]

/-- Since `s(0) = 0`, summing `s(x)` over `Ico 1 M` equals summing over `range M`. -/
theorem sum_Ico_one_subseqAperyElem_eq_range (a b n d M : ℕ) :
    ∑ x ∈ Finset.Ico 1 M, subseqAperyElem a b n d x =
      ∑ x ∈ Finset.range M, subseqAperyElem a b n d x := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hM, subseqAperyElem_zero, zero_add]

/-- Shifted-interval summation identity for `subseqAperyElem`: if `c * w_k + M ≤ w_{k+1}` with
`2 ≤ d` and `1 ≤ k`, then
`∑_{x = c * w_k}^{c * w_k + M - 1} s(x) = M * c * V_{n+kd} + ∑_{y = 0}^{M - 1} s(y)`. -/
theorem sum_Ico_shift_mul_fibWeight {a b n d k c M : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hbound : c * fibWeight d k + M ≤ fibWeight d (k + 1)) :
    ∑ x ∈ Finset.Ico (c * fibWeight d k) (c * fibWeight d k + M), subseqAperyElem a b n d x =
      M * (c * genFib a b (n + k * d)) + ∑ y ∈ Finset.range M, subseqAperyElem a b n d y := by
  have hbij : ∑ x ∈ Finset.Ico (c * fibWeight d k) (c * fibWeight d k + M),
        subseqAperyElem a b n d x =
      ∑ y ∈ Finset.range M, subseqAperyElem a b n d (y + c * fibWeight d k) := by
    refine Finset.sum_bij (fun x _ ↦ x - c * fibWeight d k)
      (fun x hx ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by simp only [Finset.mem_Ico] at hx₁ hx₂; omega)
      (fun y hy ↦ ⟨y + c * fibWeight d k,
        Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by simp only [Finset.mem_range] at hy; omega⟩,
        Nat.add_sub_cancel y _⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_Ico] at hx
        rw [Nat.sub_add_cancel hx.1])
  rw [hbij]
  have hcongr : ∑ y ∈ Finset.range M, subseqAperyElem a b n d (y + c * fibWeight d k) =
      ∑ y ∈ Finset.range M, (subseqAperyElem a b n d y + c * genFib a b (n + k * d)) :=
    Finset.sum_congr rfl fun y hy ↦
      subseqAperyElem_add_mul_fibWeight hd hk (by simp only [Finset.mem_range] at hy; omega)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm]

/-- Block-sum identity for `subseqAperyElem`: if `i * w_k ≤ w_{k+1}` with `2 ≤ d` and `1 ≤ k`,
then `2 * ∑_{x=1}^{i * w_k - 1} s(x) = 2 * i * A_{k-1} + i * (i - 1) * w_k * V_{n+kd}`. -/
theorem two_mul_sum_Ico_mul_fibWeight {a b n d k i : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hi : i * fibWeight d k ≤ fibWeight d (k + 1)) :
    2 * ∑ x ∈ Finset.Ico 1 (i * fibWeight d k), subseqAperyElem a b n d x =
      2 * i * aperySumA a b n d (k - 1) +
        i * (i - 1) * fibWeight d k * genFib a b (n + k * d) := by
  rw [sum_Ico_one_subseqAperyElem_eq_range]
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_le : i * fibWeight d k ≤ fibWeight d (k + 1) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ i)) hi
    have hsplit : Finset.range ((i + 1) * fibWeight d k) =
        Finset.range (i * fibWeight d k) ∪
          Finset.Ico (i * fibWeight d k) (i * fibWeight d k + fibWeight d k) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      rw [add_mul, one_mul]
      omega
    have hdisj : Disjoint (Finset.range (i * fibWeight d k))
        (Finset.Ico (i * fibWeight d k) (i * fibWeight d k + fibWeight d k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    have hshift := sum_Ico_shift_mul_fibWeight (a := a) (b := b) (n := n) (c := i)
      (M := fibWeight d k) hd hk (by rwa [add_mul, one_mul] at hi)
    have hA_prev : ∑ y ∈ Finset.range (fibWeight d k), subseqAperyElem a b n d y =
        aperySumA a b n d (k - 1) := by
      rw [← sum_Ico_one_subseqAperyElem_eq_range, aperySumA_def, Nat.sub_add_cancel hk]
    rw [hsplit, Finset.sum_union hdisj, hshift, hA_prev, mul_add, ih hi_le]
    have h1 : (i + 1) * (i + 1 - 1) = i * (i - 1) + 2 * i := by
      cases i with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    rw [h1]
    ring

/-- Initial value `2 * A_1 = V_{n+d} * L_d * (L_d - 1)` in `ℕ`. -/
theorem aperySumA_one {a b n d : ℕ} (hd : 2 ≤ d) :
    2 * aperySumA a b n d 1 = genFib a b (n + d) * Nat.lucas d * (Nat.lucas d - 1) := by
  rw [aperySumA_def, show 1 + 1 = 2 from rfl, fibWeight_two (by omega),
    sum_Ico_one_subseqAperyElem_eq_range]
  have hcongr : ∑ x ∈ Finset.range (Nat.lucas d), subseqAperyElem a b n d x =
      ∑ x ∈ Finset.range (Nat.lucas d), x * genFib a b (n + d) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hx1
    · simp
    · have hrank : greedyFibRank d x = 1 :=
        (greedyFibRank_eq_iff hd hx1).mpr
          ⟨le_rfl, by rw [fibWeight_one (by omega)]; exact hx1,
            by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; exact hx⟩
      rw [subseqAperyElem_eq_sum hx1, hrank, Finset.Icc_self, Finset.sum_singleton,
        greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one, one_mul]
  rw [hcongr, ← Finset.sum_mul, ← mul_assoc, mul_comm 2 _, Finset.sum_range_id_mul_two]
  ring

/-- Initial value `A_1 = (1/2) * V_{n+d} * L_d * (L_d - 1)` in `ℚ`. -/
theorem aperySumA_one_rat {a b n d : ℕ} (hd : 2 ≤ d) :
    (aperySumA a b n d 1 : ℚ) =
      (1 / 2 : ℚ) * genFib a b (n + d) * Nat.lucas d * ((Nat.lucas d : ℚ) - 1) := by
  have hL1 : 1 ≤ Nat.lucas d := Nat.one_le_lucas d
  have h := congrArg (Nat.cast (R := ℚ)) (aperySumA_one (a := a) (b := b) (n := n) hd)
  push_cast [hL1] at h
  linarith

/-- Initial value `2 * B_1 = V_{n+d} * (L_d - 1) * (L_d - 2)` in `ℕ`. -/
theorem aperySumB_one {a b n d : ℕ} (hd : 2 ≤ d) :
    2 * aperySumB a b n d 1 = genFib a b (n + d) * (Nat.lucas d - 1) * (Nat.lucas d - 2) := by
  rw [aperySumB_def, show 1 + 1 = 2 from rfl, fibWeight_two (by omega),
    fibWeight_one (by omega), sum_Ico_one_subseqAperyElem_eq_range]
  have hcongr : ∑ x ∈ Finset.range (Nat.lucas d - 1), subseqAperyElem a b n d x =
      ∑ x ∈ Finset.range (Nat.lucas d - 1), x * genFib a b (n + d) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hx1
    · simp
    · have hrank : greedyFibRank d x = 1 :=
        (greedyFibRank_eq_iff hd hx1).mpr
          ⟨le_rfl, by rw [fibWeight_one (by omega)]; exact hx1,
            by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩
      rw [subseqAperyElem_eq_sum hx1, hrank, Finset.Icc_self, Finset.sum_singleton,
        greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one, one_mul]
  rw [hcongr, ← Finset.sum_mul, ← mul_assoc, mul_comm 2 _, Finset.sum_range_id_mul_two]
  have hL3 := three_le_lucas_of_two_le hd
  rw [show Nat.lucas d - 1 - 1 = Nat.lucas d - 2 by omega]
  ring

/-- Initial value `B_1 = (1/2) * V_{n+d} * (L_d - 1) * (L_d - 2)` in `ℚ`. -/
theorem aperySumB_one_rat {a b n d : ℕ} (hd : 2 ≤ d) :
    (aperySumB a b n d 1 : ℚ) =
      (1 / 2 : ℚ) * genFib a b (n + d) * ((Nat.lucas d : ℚ) - 1) * ((Nat.lucas d : ℚ) - 2) := by
  have hL3 := three_le_lucas_of_two_le hd
  have h := congrArg (Nat.cast (R := ℚ)) (aperySumB_one (a := a) (b := b) (n := n) hd)
  push_cast [show 1 ≤ Nat.lucas d by omega, show 2 ≤ Nat.lucas d by omega] at h
  linarith

/-- Natural-number coupled recurrence for `A_{k+1}` (`1 ≤ k`, even `d ≥ 2`). -/
theorem aperySumA_succ {a b n d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    2 * aperySumA a b n d (k + 1) =
      2 * (Nat.lucas d - 1) * aperySumA a b n d k + 2 * aperySumB a b n d k +
        (Nat.lucas d - 1) * genFib a b (n + (k + 1) * d) *
          (fibWeight d (k + 2) - fibWeight d k) := by
  have hL3 := three_le_lucas_of_two_le hd
  have hrec := fibWeight_add_sub_two (d := d) (k := k + 2) hd hd_even (by omega)
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hrec
  have hw_lt : fibWeight d k < fibWeight d (k + 1) := fibWeight_lt hd (Nat.lt_succ_self k)
  have hmul : Nat.lucas d * fibWeight d (k + 1) =
      (Nat.lucas d - 1) * fibWeight d (k + 1) + fibWeight d (k + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.lucas d), add_mul, one_mul]
  have hw_split : fibWeight d (k + 2) =
      (Nat.lucas d - 1) * fibWeight d (k + 1) + (fibWeight d (k + 1) - fibWeight d k) := by omega
  have hc_pos : 1 ≤ (Nat.lucas d - 1) * fibWeight d (k + 1) :=
    Nat.mul_pos (by omega) (fibWeight_pos (by omega) (by omega))
  have hc_le : (Nat.lucas d - 1) * fibWeight d (k + 1) ≤ fibWeight d (k + 2) := by omega
  have h1 := two_mul_sum_Ico_mul_fibWeight (a := a) (b := b) (n := n) (k := k + 1)
    (i := Nat.lucas d - 1) hd (by omega) hc_le
  rw [Nat.add_sub_cancel] at h1
  have h2 := sum_Ico_shift_mul_fibWeight (a := a) (b := b) (n := n) (k := k + 1)
    (c := Nat.lucas d - 1) (M := fibWeight d (k + 1) - fibWeight d k) hd (by omega)
    (by rw [← hw_split])
  rw [← hw_split, ← sum_Ico_one_subseqAperyElem_eq_range] at h2
  change _ = _ + aperySumB a b n d k at h2
  rw [aperySumA_def, show k + 1 + 1 = k + 2 from rfl, ico_split_union hc_pos hc_le,
    Finset.sum_union (ico_disjoint _ _ _), mul_add, h1, h2]
  have hdiff : (Nat.lucas d - 1 - 1) * fibWeight d (k + 1) +
      2 * (fibWeight d (k + 1) - fibWeight d k) = fibWeight d (k + 2) - fibWeight d k := by
    have hL2 : (Nat.lucas d - 1 - 1) * fibWeight d (k + 1) + 2 * fibWeight d (k + 1) =
        Nat.lucas d * fibWeight d (k + 1) := by
      have hmul2 : Nat.lucas d = (Nat.lucas d - 1 - 1) + 2 := by omega
      conv_rhs => rw [hmul2, add_mul]
    omega
  rw [← hdiff]; ring

/-- Rational coupled recurrence for `A_{k+1}` (`1 ≤ k`, even `d ≥ 2`). -/
theorem aperySumA_succ_rat {a b n d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    (aperySumA a b n d (k + 1) : ℚ) =
      ((Nat.lucas d : ℚ) - 1) * aperySumA a b n d k + aperySumB a b n d k +
        ((Nat.lucas d : ℚ) - 1) * genFib a b (n + (k + 1) * d) *
          (((Nat.fib ((k + 2) * d) : ℚ) - Nat.fib (k * d)) / (2 * Nat.fib d)) := by
  have hL3 := three_le_lucas_of_two_le hd
  have hfd_pos : (0 : ℚ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hw_le : fibWeight d k ≤ fibWeight d (k + 2) := fibWeight_mono d (by omega)
  have hw_cast1 : (Nat.fib d : ℚ) * fibWeight d (k + 2) = Nat.fib ((k + 2) * d) := by
    exact_mod_cast fib_mul_fibWeight d (k + 2)
  have hw_cast2 : (Nat.fib d : ℚ) * fibWeight d k = Nat.fib (k * d) := by
    exact_mod_cast fib_mul_fibWeight d k
  have hnat := congrArg (Nat.cast (R := ℚ))
    (aperySumA_succ (a := a) (b := b) (n := n) hd hd_even hk)
  push_cast [show 1 ≤ Nat.lucas d by omega, hw_le] at hnat
  have hquot : ((fibWeight d (k + 2) : ℚ) - fibWeight d k) / 2 =
      ((Nat.fib ((k + 2) * d) : ℚ) - Nat.fib (k * d)) / (2 * Nat.fib d) := by
    rw [← hw_cast1, ← hw_cast2]; field_simp [hfd_pos.ne']
  rw [← hquot]
  linarith

/-- Natural-number coupled recurrence for `B_{k+1}` (`1 ≤ k`, even `d ≥ 2`). -/
theorem aperySumB_succ {a b n d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    2 * aperySumB a b n d (k + 1) =
      2 * (Nat.lucas d - 2) * aperySumA a b n d k + 2 * aperySumB a b n d k +
        (Nat.lucas d - 2) * genFib a b (n + (k + 1) * d) *
          (fibWeight d (k + 2) - fibWeight d (k + 1) - fibWeight d k) := by
  have hL3 := three_le_lucas_of_two_le hd
  have hrec := fibWeight_add_sub_two (d := d) (k := k + 2) hd hd_even (by omega)
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hrec
  have hw_lt : fibWeight d k < fibWeight d (k + 1) := fibWeight_lt hd (Nat.lt_succ_self k)
  have hmul : Nat.lucas d * fibWeight d (k + 1) =
      (Nat.lucas d - 2) * fibWeight d (k + 1) + 2 * fibWeight d (k + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ Nat.lucas d), add_mul]
  have hw_split : fibWeight d (k + 2) - fibWeight d (k + 1) =
      (Nat.lucas d - 2) * fibWeight d (k + 1) + (fibWeight d (k + 1) - fibWeight d k) := by omega
  have hc_pos : 1 ≤ (Nat.lucas d - 2) * fibWeight d (k + 1) :=
    Nat.mul_pos (by omega) (fibWeight_pos (by omega) (by omega))
  have hc_le_sub : (Nat.lucas d - 2) * fibWeight d (k + 1) ≤
      fibWeight d (k + 2) - fibWeight d (k + 1) := by omega
  have hsub_le_w : fibWeight d (k + 2) - fibWeight d (k + 1) ≤ fibWeight d (k + 2) :=
    Nat.sub_le _ _
  have h1 := two_mul_sum_Ico_mul_fibWeight (a := a) (b := b) (n := n) (k := k + 1)
    (i := Nat.lucas d - 2) hd (by omega) (le_trans hc_le_sub hsub_le_w)
  rw [Nat.add_sub_cancel] at h1
  have h2 := sum_Ico_shift_mul_fibWeight (a := a) (b := b) (n := n) (k := k + 1)
    (c := Nat.lucas d - 2) (M := fibWeight d (k + 1) - fibWeight d k) hd (by omega)
    (by rw [← hw_split]; exact hsub_le_w)
  rw [← hw_split, ← sum_Ico_one_subseqAperyElem_eq_range] at h2
  change _ = _ + aperySumB a b n d k at h2
  rw [aperySumB_def, show k + 1 + 1 = k + 2 from rfl, ico_split_union hc_pos hc_le_sub,
    Finset.sum_union (ico_disjoint _ _ _), mul_add, h1, h2]
  have hdiff : (Nat.lucas d - 2 - 1) * fibWeight d (k + 1) +
      2 * (fibWeight d (k + 1) - fibWeight d k) =
      fibWeight d (k + 2) - fibWeight d (k + 1) - fibWeight d k := by
    have hL2 : (Nat.lucas d - 2 - 1) * fibWeight d (k + 1) + 3 * fibWeight d (k + 1) =
        Nat.lucas d * fibWeight d (k + 1) := by
      have hmul2 : Nat.lucas d = (Nat.lucas d - 2 - 1) + 3 := by omega
      conv_rhs => rw [hmul2, add_mul]
    omega
  rw [← hdiff]; ring

/-- Rational coupled recurrence for `B_{k+1}` (`1 ≤ k`, even `d ≥ 2`). -/
theorem aperySumB_succ_rat {a b n d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    (aperySumB a b n d (k + 1) : ℚ) =
      ((Nat.lucas d : ℚ) - 2) * aperySumA a b n d k + aperySumB a b n d k +
        ((Nat.lucas d : ℚ) - 2) * genFib a b (n + (k + 1) * d) *
          (((Nat.fib ((k + 2) * d) : ℚ) - Nat.fib ((k + 1) * d) - Nat.fib (k * d)) /
            (2 * Nat.fib d)) := by
  have hL3 := three_le_lucas_of_two_le hd
  have hfd_pos : (0 : ℚ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hrec := fibWeight_add_sub_two (d := d) (k := k + 2) hd hd_even (by omega)
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hrec
  have hge3 : 3 * fibWeight d (k + 1) ≤ Nat.lucas d * fibWeight d (k + 1) :=
    Nat.mul_le_mul_right _ hL3
  have hw_lt : fibWeight d k < fibWeight d (k + 1) := fibWeight_lt hd (Nat.lt_succ_self k)
  have hle1 : fibWeight d (k + 1) ≤ fibWeight d (k + 2) := fibWeight_mono d (by omega)
  have hle2 : fibWeight d k ≤ fibWeight d (k + 2) - fibWeight d (k + 1) := by omega
  have hw_cast2 : (Nat.fib d : ℚ) * fibWeight d (k + 2) = Nat.fib ((k + 2) * d) := by
    exact_mod_cast fib_mul_fibWeight d (k + 2)
  have hw_cast1 : (Nat.fib d : ℚ) * fibWeight d (k + 1) = Nat.fib ((k + 1) * d) := by
    exact_mod_cast fib_mul_fibWeight d (k + 1)
  have hw_cast0 : (Nat.fib d : ℚ) * fibWeight d k = Nat.fib (k * d) := by
    exact_mod_cast fib_mul_fibWeight d k
  have hnat := congrArg (Nat.cast (R := ℚ))
    (aperySumB_succ (a := a) (b := b) (n := n) hd hd_even hk)
  push_cast [show 2 ≤ Nat.lucas d by omega, hle1, hle2] at hnat
  have hquot : ((fibWeight d (k + 2) : ℚ) - fibWeight d (k + 1) - fibWeight d k) / 2 =
      ((Nat.fib ((k + 2) * d) : ℚ) - Nat.fib ((k + 1) * d) - Nat.fib (k * d)) /
        (2 * Nat.fib d) := by
    rw [← hw_cast2, ← hw_cast1, ← hw_cast0]; field_simp [hfd_pos.ne']
  rw [← hquot]
  linarith

private lemma almost_const_bounds {d k X : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 3 ≤ k)
    (hx_lo : fibWeight d k ≤ X) (hx_hi : X < fibWeight d (k + 1)) :
    1 ≤ greedyFibCoeff d k X k ∧
      2 * fibWeight d (k - 2) ≤ (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) ∧
      2 * fibWeight d (k - 2) ≤
        (greedyFibCoeff d k X k - 1) * fibWeight d k +
          2 * (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) ∧
      2 * Nat.fib ((k - 2) * d) ≤
        (greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) ∧
      2 * Nat.fib ((k - 2) * d) ≤
        (greedyFibCoeff d k X k - 1) * Nat.fib (k * d) +
          2 * (greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) := by
  have hx1 : 1 ≤ X := le_trans (fibWeight_pos (by omega) (by omega)) hx_lo
  have hrank : greedyFibRank d X = k := (greedyFibRank_eq_iff hd hx1).mpr ⟨by omega, hx_lo, hx_hi⟩
  have ha'_pos : 1 ≤ greedyFibCoeff d k X k := by
    have h := (greedyFibCoeff_le_and_one_le_top hd hd_even hx1).2
    rwa [hrank] at h
  have h2wk_lt : 2 * fibWeight d (k - 2) < fibWeight d (k - 1) := by
    simpa [show k - 2 + 1 = k - 1 by omega] using
      two_mul_fibWeight_lt hd hd_even (k := k - 2) (by omega)
  have hle_b2 : 2 * fibWeight d (k - 2) ≤
      (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) :=
    le_trans h2wk_lt.le (Nat.le_mul_of_pos_left _ (by omega))
  have hle_ab2 : 2 * fibWeight d (k - 2) ≤
      (greedyFibCoeff d k X k - 1) * fibWeight d k +
        2 * (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) := by
    calc 2 * fibWeight d (k - 2)
        ≤ (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) := hle_b2
      _ ≤ 2 * (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) := by nlinarith
      _ ≤ _ := Nat.le_add_left _ _
  have hw0 : Nat.fib d * fibWeight d (k - 2) = Nat.fib ((k - 2) * d) :=
    fib_mul_fibWeight d (k - 2)
  have hw1 : Nat.fib d * fibWeight d (k - 1) = Nat.fib ((k - 1) * d) :=
    fib_mul_fibWeight d (k - 1)
  have hw2 : Nat.fib d * fibWeight d k = Nat.fib (k * d) := fib_mul_fibWeight d k
  have hle_fb2 : 2 * Nat.fib ((k - 2) * d) ≤
      (greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) := by
    rw [← hw0, ← hw1]; nlinarith
  have hle_fab2 : 2 * Nat.fib ((k - 2) * d) ≤
      (greedyFibCoeff d k X k - 1) * Nat.fib (k * d) +
        2 * (greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) := by
    rw [← hw0, ← hw1, ← hw2]; nlinarith
  exact ⟨ha'_pos, hle_b2, hle_ab2, hle_fb2, hle_fab2⟩

/-- Closed-form `ℕ` summation for almost-constant greedy decompositions (`3 ≤ k`, even `d ≥ 2`,
`fibWeight d k ≤ X < fibWeight d (k + 1)`, and `λ_i = L_d - 2` for `1 ≤ i ≤ k - 2`). -/
theorem sum_subseqAperyElem_of_almost_const_nat {a b n d k X : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) (hk : 3 ≤ k) (hx_lo : fibWeight d k ≤ X)
    (hx_hi : X < fibWeight d (k + 1))
    (hconst : ∀ i ∈ Finset.Icc 1 (k - 2), greedyFibCoeff d k X i = Nat.lucas d - 2) :
    2 * ∑ x ∈ Finset.Icc 1 X, subseqAperyElem a b n d x =
      2 * greedyFibCoeff d k X k * aperySumA a b n d (k - 1) +
        2 * aperySumB a b n d (k - 2) +
        2 * greedyFibCoeff d k X (k - 1) * aperySumA a b n d (k - 2) +
        greedyFibCoeff d k X k *
          ((greedyFibCoeff d k X k - 1) * fibWeight d k +
            2 * (greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) -
            2 * fibWeight d (k - 2)) * genFib a b (n + k * d) +
        greedyFibCoeff d k X (k - 1) *
          ((greedyFibCoeff d k X (k - 1) + 1) * fibWeight d (k - 1) -
            2 * fibWeight d (k - 2)) * genFib a b (n + (k - 1) * d) := by
  set a' := greedyFibCoeff d k X k
  set b' := greedyFibCoeff d k X (k - 1)
  obtain ⟨ha'_pos, hle_b2, hle_ab2, -, -⟩ := almost_const_bounds hd hd_even hk hx_lo hx_hi
  have hsum_X := sum_greedyFibCoeff_mul_fibWeight (d := d) (k := k) (x := X) (by omega) (by omega)
  have hsplit_top : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) :=
    icc_insert_top (by omega) (by omega)
  have hsplit_mid : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
    simpa [show k - 1 - 1 = k - 2 by omega] using
      icc_insert_top (a := 1) (b := k - 1) (by omega) (by omega)
  have hnot_top : k ∉ Finset.Icc 1 (k - 1) := top_not_mem_icc 1 (by omega)
  have hnot_mid : k - 1 ∉ Finset.Icc 1 (k - 2) := by
    simpa [show k - 1 - 1 = k - 2 by omega] using top_not_mem_icc 1 (b := k - 1) (by omega)
  have htail : ∑ i ∈ Finset.Icc 1 (k - 2), greedyFibCoeff d k X i * fibWeight d i =
      fibWeight d (k - 1) - fibWeight d (k - 2) - 1 := by
    have hcongr : ∑ i ∈ Finset.Icc 1 (k - 2), greedyFibCoeff d k X i * fibWeight d i =
        (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc 1 (k - 2), fibWeight d i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hconst i hi]
    rw [hcongr]
    simpa [show k - 2 + 1 = k - 1 by omega] using
      lucas_sub_two_mul_sum_fibWeight_one (k := k - 2) (d := d) (by omega) hd hd_even
  rw [hsplit_top, Finset.sum_insert hnot_top, hsplit_mid, Finset.sum_insert hnot_mid, htail]
    at hsum_X
  change a' * fibWeight d k + (b' * fibWeight d (k - 1) +
      (fibWeight d (k - 1) - fibWeight d (k - 2) - 1)) = X at hsum_X
  have hwk_lt : fibWeight d (k - 2) < fibWeight d (k - 1) := fibWeight_lt hd (by omega)
  have hdiff_pos : 1 ≤ fibWeight d (k - 1) - fibWeight d (k - 2) := by omega
  have hX_succ : X + 1 = a' * fibWeight d k + b' * fibWeight d (k - 1) +
      (fibWeight d (k - 1) - fibWeight d (k - 2)) := by omega
  have hpref_lt : b' * fibWeight d (k - 1) + (fibWeight d (k - 1) - fibWeight d (k - 2) - 1) <
      fibWeight d k := by
    have h := sum_greedyFibCoeff_prefix_lt (d := d) (k := k) (x := X) (j := k)
      (by omega) (by omega) le_rfl
    rw [hsplit_mid, Finset.sum_insert hnot_mid, htail] at h
    exact h
  have hpref_le1 : b' * fibWeight d (k - 1) ≤ fibWeight d k := by omega
  have hpref_le2 : b' * fibWeight d (k - 1) + (fibWeight d (k - 1) - fibWeight d (k - 2)) ≤
      fibWeight d k := by omega
  have hIco_X : Finset.Icc 1 X = Finset.Ico 1 (X + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  set p1 := a' * fibWeight d k
  set p2 := p1 + b' * fibWeight d (k - 1)
  have hp1_pos : 1 ≤ p1 := Nat.mul_pos ha'_pos (fibWeight_pos (by omega) (by omega))
  have hp1_le : p1 ≤ p2 := Nat.le_add_right _ _
  have hp2_le : p2 ≤ X + 1 := by dsimp [p1, p2]; omega
  have hS1 : 2 * ∑ x ∈ Finset.Ico 1 p1, subseqAperyElem a b n d x =
      2 * a' * aperySumA a b n d (k - 1) +
        a' * (a' - 1) * fibWeight d k * genFib a b (n + k * d) :=
    two_mul_sum_Ico_mul_fibWeight hd (by omega)
      (show a' * fibWeight d k ≤ fibWeight d (k + 1) by omega)
  have hS2 : 2 * ∑ x ∈ Finset.Ico p1 p2, subseqAperyElem a b n d x =
      2 * b' * fibWeight d (k - 1) * (a' * genFib a b (n + k * d)) +
        (2 * b' * aperySumA a b n d (k - 2) +
          b' * (b' - 1) * fibWeight d (k - 1) * genFib a b (n + (k - 1) * d)) := by
    have hs := sum_Ico_shift_mul_fibWeight (a := a) (b := b) (n := n) (k := k) (c := a')
      (M := b' * fibWeight d (k - 1)) hd (by omega)
      (show a' * fibWeight d k + b' * fibWeight d (k - 1) ≤ fibWeight d (k + 1) by omega)
    have hs_inner := two_mul_sum_Ico_mul_fibWeight (a := a) (b := b) (n := n) (k := k - 1)
      (i := b') hd (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    rw [sum_Ico_one_subseqAperyElem_eq_range, show k - 1 - 1 = k - 2 by omega] at hs_inner
    change _ = _ at hs_inner
    dsimp [p1, p2]
    rw [hs, mul_add, hs_inner]
    ring
  have hS3 : ∑ x ∈ Finset.Ico p2 (X + 1), subseqAperyElem a b n d x =
      (fibWeight d (k - 1) - fibWeight d (k - 2)) * (a' * genFib a b (n + k * d)) +
        ((fibWeight d (k - 1) - fibWeight d (k - 2)) * (b' * genFib a b (n + (k - 1) * d)) +
          aperySumB a b n d (k - 2)) := by
    have hbij : ∑ x ∈ Finset.Ico p2 (X + 1), subseqAperyElem a b n d x =
        ∑ z ∈ Finset.Ico (b' * fibWeight d (k - 1))
            (b' * fibWeight d (k - 1) + (fibWeight d (k - 1) - fibWeight d (k - 2))),
          subseqAperyElem a b n d (z + a' * fibWeight d k) := by
      refine Finset.sum_bij (fun x _ ↦ x - p1)
        (fun x hx ↦ by simp only [Finset.mem_Ico] at hx ⊢; dsimp [p1, p2] at hx; omega)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by simp only [Finset.mem_Ico] at hx₁ hx₂; omega)
        (fun z hz ↦ ⟨z + p1, Finset.mem_Ico.mpr (by
          simp only [Finset.mem_Ico] at hz; dsimp [p1, p2]; omega), Nat.add_sub_cancel z p1⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_Ico] at hx; dsimp [p1, p2] at hx ⊢
          rw [Nat.sub_add_cancel (by omega)])
    have hcongr : ∑ z ∈ Finset.Ico (b' * fibWeight d (k - 1))
          (b' * fibWeight d (k - 1) + (fibWeight d (k - 1) - fibWeight d (k - 2))),
          subseqAperyElem a b n d (z + a' * fibWeight d k) =
        ∑ z ∈ Finset.Ico (b' * fibWeight d (k - 1))
          (b' * fibWeight d (k - 1) + (fibWeight d (k - 1) - fibWeight d (k - 2))),
          (subseqAperyElem a b n d z + a' * genFib a b (n + k * d)) :=
      Finset.sum_congr rfl fun z hz ↦ by
        simp only [Finset.mem_Ico] at hz
        exact subseqAperyElem_add_mul_fibWeight hd (by omega) (by omega)
    have hshift := sum_Ico_shift_mul_fibWeight (a := a) (b := b) (n := n) (k := k - 1) (c := b')
      (M := fibWeight d (k - 1) - fibWeight d (k - 2)) hd (by omega)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
    have hB_prev : ∑ y ∈ Finset.range (fibWeight d (k - 1) - fibWeight d (k - 2)),
        subseqAperyElem a b n d y = aperySumB a b n d (k - 2) := by
      rw [← sum_Ico_one_subseqAperyElem_eq_range, aperySumB_def, show k - 2 + 1 = k - 1 by omega]
    rw [hbij, hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, smul_eq_mul, hshift, hB_prev]
    ring
  rw [hIco_X, ico_split_union (by omega : 1 ≤ p1) (le_trans hp1_le hp2_le),
    Finset.sum_union (ico_disjoint _ _ _), ico_split_union hp1_le hp2_le,
    Finset.sum_union (ico_disjoint _ _ _), mul_add, mul_add, hS1, hS2, hS3]
  have hsub1 : (b' * (b' - 1) : ℕ) + 2 * b' = b' * (b' + 1) := by
    cases b' with
    | zero => simp
    | succ b₀ => simp only [Nat.add_sub_cancel]; ring
  have ha'_pos' : 1 ≤ a' := ha'_pos
  have hle_b2' : 2 * fibWeight d (k - 2) ≤ (b' + 1) * fibWeight d (k - 1) := hle_b2
  have hle_ab2' : 2 * fibWeight d (k - 2) ≤
      (a' - 1) * fibWeight d k + 2 * (b' + 1) * fibWeight d (k - 1) := hle_ab2
  have h1 : 2 * b' * fibWeight d (k - 1) * (a' * genFib a b (n + k * d)) +
      (a' * (a' - 1) * fibWeight d k * genFib a b (n + k * d) +
        2 * ((fibWeight d (k - 1) - fibWeight d (k - 2)) * (a' * genFib a b (n + k * d)))) =
      a' * ((a' - 1) * fibWeight d k + 2 * (b' + 1) * fibWeight d (k - 1) -
        2 * fibWeight d (k - 2)) * genFib a b (n + k * d) := by
    zify [ha'_pos', hwk_lt.le, hle_ab2']
    ring
  have h2 : b' * (b' - 1) * fibWeight d (k - 1) * genFib a b (n + (k - 1) * d) +
      2 * ((fibWeight d (k - 1) - fibWeight d (k - 2)) * (b' * genFib a b (n + (k - 1) * d))) =
      b' * ((b' + 1) * fibWeight d (k - 1) - 2 * fibWeight d (k - 2)) *
        genFib a b (n + (k - 1) * d) := by
    have hsub1z : (b' : ℤ) * ((b' - 1 : ℕ) : ℤ) + 2 * (b' : ℤ) = (b' : ℤ) * ((b' : ℤ) + 1) := by
      exact_mod_cast hsub1
    zify [hwk_lt.le, hle_b2']
    linear_combination fibWeight d (k - 1) * genFib a b (n + (k - 1) * d) * hsub1z
  change 2 * a' * aperySumA a b n d (k - 1) +
        a' * (a' - 1) * fibWeight d k * genFib a b (n + k * d) +
      (2 * b' * fibWeight d (k - 1) * (a' * genFib a b (n + k * d)) +
        (2 * b' * aperySumA a b n d (k - 2) +
          b' * (b' - 1) * fibWeight d (k - 1) * genFib a b (n + (k - 1) * d)) +
        2 * ((fibWeight d (k - 1) - fibWeight d (k - 2)) * (a' * genFib a b (n + k * d)) +
          ((fibWeight d (k - 1) - fibWeight d (k - 2)) * (b' * genFib a b (n + (k - 1) * d)) +
            aperySumB a b n d (k - 2)))) =
    2 * a' * aperySumA a b n d (k - 1) + 2 * aperySumB a b n d (k - 2) +
      2 * b' * aperySumA a b n d (k - 2) +
      a' * ((a' - 1) * fibWeight d k + 2 * (b' + 1) * fibWeight d (k - 1) -
        2 * fibWeight d (k - 2)) * genFib a b (n + k * d) +
      b' * ((b' + 1) * fibWeight d (k - 1) - 2 * fibWeight d (k - 2)) *
        genFib a b (n + (k - 1) * d)
  linear_combination h1 + h2

/-- Cleared-denominator `ℕ` form in `Nat.fib` of `sum_subseqAperyElem_of_almost_const_nat`. -/
theorem sum_subseqAperyElem_of_almost_const_fib_nat {a b n d k X : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) (hk : 3 ≤ k) (hx_lo : fibWeight d k ≤ X)
    (hx_hi : X < fibWeight d (k + 1))
    (hconst : ∀ i ∈ Finset.Icc 1 (k - 2), greedyFibCoeff d k X i = Nat.lucas d - 2) :
    2 * Nat.fib d * ∑ x ∈ Finset.Icc 1 X, subseqAperyElem a b n d x =
      2 * Nat.fib d * greedyFibCoeff d k X k * aperySumA a b n d (k - 1) +
        2 * Nat.fib d * aperySumB a b n d (k - 2) +
        2 * Nat.fib d * greedyFibCoeff d k X (k - 1) * aperySumA a b n d (k - 2) +
        greedyFibCoeff d k X k *
          ((greedyFibCoeff d k X k - 1) * Nat.fib (k * d) +
            2 * (greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) -
            2 * Nat.fib ((k - 2) * d)) * genFib a b (n + k * d) +
        greedyFibCoeff d k X (k - 1) *
          ((greedyFibCoeff d k X (k - 1) + 1) * Nat.fib ((k - 1) * d) -
            2 * Nat.fib ((k - 2) * d)) * genFib a b (n + (k - 1) * d) := by
  have hnat := congrArg (Nat.fib d * ·)
    (sum_subseqAperyElem_of_almost_const_nat (a := a) (b := b) (n := n)
      hd hd_even hk hx_lo hx_hi hconst)
  obtain ⟨ha'_pos, hle_b2, hle_ab2, hle_fb2, hle_fab2⟩ :=
    almost_const_bounds hd hd_even hk hx_lo hx_hi
  have hw0z : (Nat.fib d : ℤ) * fibWeight d (k - 2) = Nat.fib ((k - 2) * d) := by
    exact_mod_cast fib_mul_fibWeight d (k - 2)
  have hw1z : (Nat.fib d : ℤ) * fibWeight d (k - 1) = Nat.fib ((k - 1) * d) := by
    exact_mod_cast fib_mul_fibWeight d (k - 1)
  have hw2z : (Nat.fib d : ℤ) * fibWeight d k = Nat.fib (k * d) := by
    exact_mod_cast fib_mul_fibWeight d k
  zify [ha'_pos, hle_b2, hle_ab2, hle_fb2, hle_fab2] at hnat ⊢
  linear_combination hnat +
    (greedyFibCoeff d k X k : ℤ) * (genFib a b (n + k * d) : ℤ) *
      (((greedyFibCoeff d k X k : ℤ) - 1) * hw2z +
        2 * ((greedyFibCoeff d k X (k - 1) : ℤ) + 1) * hw1z - 2 * hw0z) +
    (greedyFibCoeff d k X (k - 1) : ℤ) * (genFib a b (n + (k - 1) * d) : ℤ) *
      (((greedyFibCoeff d k X (k - 1) : ℤ) + 1) * hw1z - 2 * hw0z)

/-- Closed-form `ℚ` summation for almost-constant greedy decompositions (`3 ≤ k`, even `d ≥ 2`,
`fibWeight d k ≤ X < fibWeight d (k + 1)`, and `λ_i = L_d - 2` for `1 ≤ i ≤ k - 2`). -/
theorem sum_subseqAperyElem_of_almost_const {a b n d k X : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) (hk : 3 ≤ k) (hx_lo : fibWeight d k ≤ X)
    (hx_hi : X < fibWeight d (k + 1))
    (hconst : ∀ i ∈ Finset.Icc 1 (k - 2), greedyFibCoeff d k X i = Nat.lucas d - 2) :
    (∑ x ∈ Finset.Icc 1 X, (subseqAperyElem a b n d x : ℚ)) =
      (greedyFibCoeff d k X k : ℚ) * aperySumA a b n d (k - 1) +
        aperySumB a b n d (k - 2) +
        (greedyFibCoeff d k X (k - 1) : ℚ) * aperySumA a b n d (k - 2) +
        (greedyFibCoeff d k X k : ℚ) / Nat.fib d *
          (((greedyFibCoeff d k X k : ℚ) - 1) / 2 * Nat.fib (k * d) +
            ((greedyFibCoeff d k X (k - 1) : ℚ) + 1) * Nat.fib ((k - 1) * d) -
            Nat.fib ((k - 2) * d)) * genFib a b (n + k * d) +
        (greedyFibCoeff d k X (k - 1) : ℚ) / Nat.fib d *
          (((greedyFibCoeff d k X (k - 1) : ℚ) + 1) / 2 * Nat.fib ((k - 1) * d) -
            Nat.fib ((k - 2) * d)) * genFib a b (n + (k - 1) * d) := by
  have hfd_pos : (0 : ℚ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  obtain ⟨ha'_pos, -, -, hle_fb2, hle_fab2⟩ := almost_const_bounds hd hd_even hk hx_lo hx_hi
  have hnat := congrArg (Nat.cast (R := ℚ))
    (sum_subseqAperyElem_of_almost_const_fib_nat (a := a) (b := b) (n := n)
      hd hd_even hk hx_lo hx_hi hconst)
  push_cast [ha'_pos, hle_fb2, hle_fab2] at hnat
  field_simp [hfd_pos.ne']
  linarith

end GenusRecurrenceAndAlmostConstantSum

section ErrataAndGeneralityExamples

/-- Standing-assumption counterexample (`a = 1, b = 1, n = 5, d = 4, k = 1`, where
`gcd(F_5, F_4) = gcd(5, 3) = 1` and `(k + 1) * d - F_{kd} = 8 - 3 = 5 > 0`) showing that
`F_{(k+1)d - F_{kd}} = 5 ≠ 18 = F_{(k+1)d} - F_{kd}` and that the misplaced-brace numerator
`F_{(k+2)d} - F_{(k+1)d - F_{kd}}` disagrees with `aperySumB 1 1 5 4 2`. -/
theorem genus_recurrence_literal_typo_counterexample :
    (1 : ℕ).Coprime 1 ∧ (genFib 1 1 5).Coprime (Nat.fib 4) ∧ 2 ≤ 4 ∧ Even 4 ∧ 1 ≤ 1 ∧
      Nat.fib (1 * 4) < (1 + 1) * 4 ∧
      Nat.fib ((1 + 1) * 4 - Nat.fib (1 * 4)) = 5 ∧
      Nat.fib ((1 + 1) * 4) - Nat.fib (1 * 4) = 18 ∧
      (aperySumB 1 1 5 4 2 : ℚ) ≠
        ((Nat.lucas 4 : ℚ) - 2) * aperySumA 1 1 5 4 1 + aperySumB 1 1 5 4 1 +
          ((Nat.lucas 4 : ℚ) - 2) * genFib 1 1 (5 + (1 + 1) * 4) *
            (((Nat.fib ((1 + 2) * 4) : ℚ) - Nat.fib ((1 + 1) * 4 - Nat.fib (1 * 4))) /
              (2 * Nat.fib 4)) := by
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf8 : Nat.fib 8 = 21 := by decide
  have hf12 : Nat.fib 12 = 144 := by decide
  have hrec := aperySumB_succ_rat (a := 1) (b := 1) (n := 5) (d := 4) (k := 1)
    (by decide) ⟨2, rfl⟩ le_rfl
  refine ⟨by decide, by rw [genFib_one_one]; decide, by decide, ⟨2, rfl⟩, le_rfl,
    by rw [hf4]; decide, by simpa [hf4] using hf5, by simp [hf4, hf8], fun heq ↦ ?_⟩
  rw [hrec] at heq
  have hV13 : genFib 1 1 (5 + (1 + 1) * 4) = Nat.fib 13 := by rw [genFib_one_one]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two,
      show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hfd_ne : (2 * (Nat.fib 4 : ℚ)) ≠ 0 := by rw [hf4]; norm_num
  have hL_ne : ((Nat.lucas 4 : ℚ) - 2) ≠ 0 := by rw [hL4]; norm_num
  have hV_ne : (genFib 1 1 (5 + (1 + 1) * 4) : ℚ) ≠ 0 := by
    rw [hV13]; norm_num [show Nat.fib 13 = 233 by decide]
  have h1 : (((Nat.fib ((1 + 2) * 4) : ℚ) - Nat.fib ((1 + 1) * 4) - Nat.fib (1 * 4)) /
        (2 * Nat.fib 4)) =
      (((Nat.fib ((1 + 2) * 4) : ℚ) - Nat.fib ((1 + 1) * 4 - Nat.fib (1 * 4))) /
        (2 * Nat.fib 4)) := by
    apply mul_left_cancel₀ (mul_ne_zero hL_ne hV_ne); linarith
  have h2 := (div_left_inj₀ hfd_ne).mp h1
  rw [show (1 + 2) * 4 = 12 from rfl, show (1 + 1) * 4 = 8 from rfl, one_mul,
    hf12, hf8, hf4, show 8 - 3 = 5 from rfl, hf5] at h2
  norm_num at h2

/-- Concrete witness (`d = 4`, `k = 3`, `X = L_{12} - 1 = 321`) showing that an almost-constant
greedy decomposition attains top coefficient `L_d - 1 = 6 > 4 = L_{d - 1}`, confirming that
`sum_subseqAperyElem_of_almost_const` applies without assuming `a, b ≤ L_{d - 1}`. -/
theorem almost_const_coeff_exceeds_lucas_pred :
    fibWeight 4 3 ≤ Nat.lucas 12 - 1 ∧
      Nat.lucas 12 - 1 < fibWeight 4 4 ∧
      greedyFibCoeff 4 3 (Nat.lucas 12 - 1) 1 = Nat.lucas 4 - 2 ∧
      greedyFibCoeff 4 3 (Nat.lucas 12 - 1) 3 = Nat.lucas 4 - 1 ∧
      Nat.lucas (4 - 1) < greedyFibCoeff 4 3 (Nat.lucas 12 - 1) 3 := by
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  have hL12 : Nat.lucas 12 = 322 := by
    rw [← genFib_one_three (by decide : 1 ≤ 12)]; decide
  have hw1 : fibWeight 4 1 = 1 := fibWeight_one (by decide)
  have hw2 : fibWeight 4 2 = 7 := by decide
  have hw3 : fibWeight 4 3 = 48 := by decide
  have hw4 : fibWeight 4 4 = 329 := by decide
  let c : ℕ → ℕ := fun j ↦ if j = 1 then 5 else if j = 2 then 4 else if j = 3 then 6 else 0
  have hc_sum : ∑ i ∈ Finset.Icc 1 3, c i * fibWeight 4 i = 321 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide]
    simp [c, hw1, hw2, hw3]
  have hc_lt : ∀ j ∈ Finset.Icc 1 3,
      ∑ i ∈ Finset.Icc 1 (j - 1), c i * fibWeight 4 i < fibWeight 4 j := by
    intro j hj
    rw [show Finset.Icc 1 3 = {1, 2, 3} from by decide] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [hw1]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [c, hw1, hw2]
      · rw [Finset.mem_singleton.mp hj, show Finset.Icc 1 (3 - 1) = {1, 2} from by decide]
        simp [c, hw1, hw2, hw3]
  have hc1 : greedyFibCoeff 4 3 321 1 = 5 := by
    simpa [c] using greedyFibCoeff_eq_of_lt (by decide) hc_sum hc_lt 1 (by decide)
  have hc3 : greedyFibCoeff 4 3 321 3 = 6 := by
    rw [greedyFibCoeff_top (by decide), hw3]
  rw [hL12, hL4, hL3]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · simpa [show 322 - 1 = 321 from rfl] using hc1
  · simpa [show 322 - 1 = 321 from rfl] using hc3
  · rw [show 322 - 1 = 321 from rfl, hc3]; omega

end ErrataAndGeneralityExamples

end Papers.arxiv_2507_00495
