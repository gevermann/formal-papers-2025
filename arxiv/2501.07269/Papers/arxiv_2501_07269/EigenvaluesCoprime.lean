module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.EigenvaluesAppendix
public import Papers.arxiv_2501_07269.RepTheoryMultiplicities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coprime Coefficients, Explicit Eigenvalues, and Spectrum

This module specializes Appendix A to `g = gcd n k = 1`, proving
Proposition `\label{pr:bcoeficients}`, Corollary `\label{co:explicitlambda}`, and the unified main
spectral theorem `\label{thm:matrixresults}` (`main.tex:159-166`) of Jan Petr and Pavel Turek,
*The wreath matrix* (`arXiv:2501.07269`).

## Main declarations

* `bCoeff_coprime_zero`, `bCoeff_coprime_of_lt`, `bCoeff_coprime_self`: Proposition
  `\label{pr:bcoeficients}` (`main.tex:504-565`).
* `wreathEigenvalue_of_coprime`: Corollary `\label{co:explicitlambda}` (`main.tex:569-582`).
* `wreathMatrix_spectrum`: Theorem `\label{thm:matrixresults}` (`main.tex:159-166`), repaired with
  `2 ≤ k` alongside `2 * k < n` (matching `pr_multiplicities_counterexample_three_one` at `(3, 1)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 1
(`\label{thm:matrixresults}`, lines 159–166) and Section 4 (`\label{pr:bcoeficients}` and
`\label{co:explicitlambda}`, lines 504–588).

## Formalization Notes

Like `\label{pr:multiplicities}`, `\label{thm:matrixresults}` requires `2 ≤ k` in addition to
`k < n / 2` because `M(n, 1) = [[n]]` does not have `0` as an eigenvalue
(`pr_multiplicities_counterexample_three_one`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

private lemma double_diff_choose_eq {d l : ℕ} (hd2 : 2 ≤ d) (hl2 : 2 ≤ l) :
    ((d.choose l : ℝ) - 2 * ((d - 1).choose l : ℝ) + ((d - 2).choose l : ℝ)) =
      ((d - 2).choose (l - 2) : ℝ) := by
  have hd : d = (d - 2) + 2 := by omega
  have hl : l = (l - 2) + 2 := by omega
  set d' := d - 2
  set l' := l - 2
  rw [hd, hl, show d' + 2 - 1 = d' + 1 by omega,
    Nat.choose_succ_succ (d' + 1) (l' + 1), Nat.choose_succ_succ d' l',
    Nat.choose_succ_succ d' (l' + 1)]
  push_cast
  ring

private lemma double_diff_choose_one {l : ℕ} (hl2 : 2 ≤ l) :
    (((1 : ℕ).choose l : ℝ) - 2 * (((1 - 1 : ℕ)).choose l : ℝ) +
      (((1 - 2 : ℕ)).choose l : ℝ)) = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : 1 < l), Nat.sub_self,
    Nat.choose_eq_zero_of_lt (by omega : 0 < l)]
  simp

private lemma single_diff_choose_eq {d j : ℕ} (hd1 : 1 ≤ d) (hj1 : 1 ≤ j) :
    ((d.choose j : ℝ) - ((d - 1).choose j : ℝ)) = ((d - 1).choose (j - 1) : ℝ) := by
  have hd : d = (d - 1) + 1 := by omega
  have hj : j = (j - 1) + 1 := by omega
  set d' := d - 1
  set j' := j - 1
  rw [hd, hj, Nat.choose_succ_succ d' j']
  push_cast
  ring

private lemma two_mul_choose_two_add (m : ℕ) :
    2 * (m.choose 2 : ℝ) + (m : ℝ) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith [ih]

private lemma coprime_not_dvd {n k : ℕ} (hk2 : 2 ≤ k) (hcop : Nat.Coprime n k) : ¬ k ∣ n := by
  intro hdvd
  have h1 : k ∣ Nat.gcd n k := Nat.dvd_gcd hdvd (dvd_refl k)
  rw [hcop.gcd_eq_one] at h1
  have := Nat.le_of_dvd (by decide) h1
  omega

/-- **Proposition `pr:bcoeficients` (`j = 0`)** (`main.tex:509`): for `2 ≤ l ≤ k`, `2 * k < n`,
and `Nat.Coprime n k`,
`b_{l,0} = (1/2) * l! * k! * (n - k - l)! * (2 * C(k, l + 1) + (n - 2k + 1) * C(k, l))`. -/
theorem bCoeff_coprime_zero {n k l : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) (hcop : Nat.Coprime n k) :
    (bCoeff n k l 0 : ℝ) =
      (1 / 2 : ℝ) * (l.factorial : ℝ) * (k.factorial : ℝ) * ((n - k - l).factorial : ℝ) *
        (2 * (k.choose (l + 1) : ℝ) + ((n : ℝ) - 2 * (k : ℝ) + 1) * (k.choose l : ℝ)) := by
  have hk2 : 2 ≤ k := hl2.trans hlk
  have hndvd := coprime_not_dvd hk2 hcop
  rw [bCoeff_of_not_dvd_zero hl2 hlk h2k.le hndvd]
  simp only [hcop.gcd_eq_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one, div_one,
    Nat.div_one]
  have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have her : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsum_split : (∑ d ∈ Finset.Icc 1 k,
      ((n : ℝ) - (k : ℝ) - (d : ℝ) + 1) * ((k : ℝ) - (d : ℝ) + 1) *
        ((d.choose l : ℝ) - 2 * ((d - 1).choose l : ℝ) + ((d - 2).choose l : ℝ))) =
      ∑ x ∈ Finset.range ((k - 1) + 1),
        (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) +
          ((n : ℝ) - 2 * (k : ℝ) + 1) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
          ((x.choose (l - 2) : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h1_mem, her]
    have hd1_zero : ((n : ℝ) - (k : ℝ) - ((1 : ℕ) : ℝ) + 1) *
        ((k : ℝ) - ((1 : ℕ) : ℝ) + 1) *
        ((((1 : ℕ)).choose l : ℝ) - 2 * (((1 - 1 : ℕ)).choose l : ℝ) +
          (((1 - 2 : ℕ)).choose l : ℝ)) = 0 := by
      rw [double_diff_choose_one hl2, mul_zero]
    rw [hd1_zero, zero_add]
    have hbij : (∑ d ∈ Finset.Icc 2 k,
        ((n : ℝ) - (k : ℝ) - (d : ℝ) + 1) * ((k : ℝ) - (d : ℝ) + 1) *
          ((d.choose l : ℝ) - 2 * ((d - 1).choose l : ℝ) + ((d - 2).choose l : ℝ))) =
        ∑ x ∈ Finset.range (k - 1),
          (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) +
            ((n : ℝ) - 2 * (k : ℝ) + 1) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
            ((x.choose (l - 2) : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun d _ ↦ d - 2)
        (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hd₁).1
          have h2 := (Finset.mem_Icc.mp hd₂).1
          omega)
        (fun x hx ↦ ⟨x + 2, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hx; omega⟩, Nat.add_sub_cancel x 2⟩)
        (fun d hd ↦ ?_)
      obtain ⟨hd2, hdk⟩ := Finset.mem_Icc.mp hd
      rw [double_diff_choose_eq hd2 hl2]
      have hsub1 : (k : ℝ) - (d : ℝ) + 1 = ((k - 1 - (d - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hsub2 : (n : ℝ) - (k : ℝ) - (d : ℝ) + 1 =
          ((n : ℝ) - 2 * (k : ℝ)) + ((k - 1 - (d - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hsub1, hsub2, Nat.choose_one_right]
      have h2m := two_mul_choose_two_add (k - 1 - (d - 2))
      linear_combination -((d - 2).choose (l - 2) : ℝ) * h2m
    rw [hbij, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, Nat.choose_zero_succ]
    simp
  rw [hsum_split]
  have hsum_eval : (∑ x ∈ Finset.range ((k - 1) + 1),
      (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) +
        ((n : ℝ) - 2 * (k : ℝ) + 1) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
        ((x.choose (l - 2) : ℕ) : ℝ)) =
      2 * (k.choose (l + 1) : ℝ) + ((n : ℝ) - 2 * (k : ℝ) + 1) * (k.choose l : ℝ) := by
    have hsplit : (∑ x ∈ Finset.range ((k - 1) + 1),
        (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) +
          ((n : ℝ) - 2 * (k : ℝ) + 1) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
          ((x.choose (l - 2) : ℕ) : ℝ)) =
        2 * (∑ x ∈ Finset.range ((k - 1) + 1),
          ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 2 : ℕ) : ℝ)) +
        ((n : ℝ) - 2 * (k : ℝ) + 1) * (∑ x ∈ Finset.range ((k - 1) + 1),
          ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have h1 : (∑ x ∈ Finset.range ((k - 1) + 1),
        ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 2 : ℕ) : ℝ)) =
        (k.choose (l + 1) : ℝ) := by
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (l - 2) 2 (k - 1))
      push_cast at hm
      have hkeq : (k - 1) + 1 = k := by omega
      rw [hkeq] at hm ⊢
      rwa [show l - 2 + 2 + 1 = l + 1 by omega] at hm
    have h2 : (∑ x ∈ Finset.range ((k - 1) + 1),
        ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) =
        (k.choose l : ℝ) := by
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (l - 2) 1 (k - 1))
      push_cast at hm
      have hkeq : (k - 1) + 1 = k := by omega
      rw [hkeq] at hm ⊢
      rwa [show l - 2 + 1 + 1 = l by omega] at hm
    rw [hsplit, h1, h2]
  rw [hsum_eval]
  ring

/-- **Proposition `pr:bcoeficients` (`j = l`)** (`main.tex:511`): for `2 ≤ l ≤ k`, `2 * k < n`,
and `Nat.Coprime n k`,
`b_{l,l} = (1/2) * l! * (k - l)! * (n - k)! * (2 * C(k, l + 1) + C(k, l))`. -/
theorem bCoeff_coprime_self {n k l : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) (hcop : Nat.Coprime n k) :
    (bCoeff n k l l : ℝ) =
      (1 / 2 : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) * ((n - k).factorial : ℝ) *
        (2 * (k.choose (l + 1) : ℝ) + (k.choose l : ℝ)) := by
  have hk2 : 2 ≤ k := hl2.trans hlk
  have hndvd := coprime_not_dvd hk2 hcop
  rw [bCoeff_of_not_dvd_self hl2 hlk h2k.le hndvd]
  simp only [hcop.gcd_eq_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one, div_one,
    Nat.div_one]
  have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have her : (Finset.Icc 1 k).erase 1 = Finset.Icc 2 k := by
    ext d; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hsum_split : (∑ d ∈ Finset.Icc 1 k,
      ((k : ℝ) - (d : ℝ) + 1) ^ 2 *
        ((d.choose l : ℝ) - 2 * ((d - 1).choose l : ℝ) + ((d - 2).choose l : ℝ))) =
      ∑ x ∈ Finset.range ((k - 1) + 1),
        (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) + (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
          ((x.choose (l - 2) : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h1_mem, her]
    have hd1_zero : ((k : ℝ) - ((1 : ℕ) : ℝ) + 1) ^ 2 *
        ((((1 : ℕ)).choose l : ℝ) - 2 * (((1 - 1 : ℕ)).choose l : ℝ) +
          (((1 - 2 : ℕ)).choose l : ℝ)) = 0 := by
      rw [double_diff_choose_one hl2, mul_zero]
    rw [hd1_zero, zero_add]
    have hbij : (∑ d ∈ Finset.Icc 2 k,
        ((k : ℝ) - (d : ℝ) + 1) ^ 2 *
          ((d.choose l : ℝ) - 2 * ((d - 1).choose l : ℝ) + ((d - 2).choose l : ℝ))) =
        ∑ x ∈ Finset.range (k - 1),
          (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) + (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
            ((x.choose (l - 2) : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun d _ ↦ d - 2)
        (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          have h1 := (Finset.mem_Icc.mp hd₁).1
          have h2 := (Finset.mem_Icc.mp hd₂).1
          omega)
        (fun x hx ↦ ⟨x + 2, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hx; omega⟩, Nat.add_sub_cancel x 2⟩)
        (fun d hd ↦ ?_)
      obtain ⟨hd2, hdk⟩ := Finset.mem_Icc.mp hd
      rw [double_diff_choose_eq hd2 hl2]
      have hsub : (k : ℝ) - (d : ℝ) + 1 = ((k - 1 - (d - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hsub, Nat.choose_one_right, two_mul_choose_two_add]
    rw [hbij, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, Nat.choose_zero_succ]
    simp
  rw [hsum_split]
  have hsum_eval : (∑ x ∈ Finset.range ((k - 1) + 1),
      (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) + (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
        ((x.choose (l - 2) : ℕ) : ℝ)) =
      2 * (k.choose (l + 1) : ℝ) + (k.choose l : ℝ) := by
    have hsplit : (∑ x ∈ Finset.range ((k - 1) + 1),
        (2 * (((k - 1 - x).choose 2 : ℕ) : ℝ) + (((k - 1 - x).choose 1 : ℕ) : ℝ)) *
          ((x.choose (l - 2) : ℕ) : ℝ)) =
        2 * (∑ x ∈ Finset.range ((k - 1) + 1),
          ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 2 : ℕ) : ℝ)) +
        ∑ x ∈ Finset.range ((k - 1) + 1),
          ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have h1 : (∑ x ∈ Finset.range ((k - 1) + 1),
        ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 2 : ℕ) : ℝ)) =
        (k.choose (l + 1) : ℝ) := by
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (l - 2) 2 (k - 1))
      push_cast at hm
      have hkeq : (k - 1) + 1 = k := by omega
      rw [hkeq] at hm ⊢
      rwa [show l - 2 + 2 + 1 = l + 1 by omega] at hm
    have h2 : (∑ x ∈ Finset.range ((k - 1) + 1),
        ((x.choose (l - 2) : ℕ) : ℝ) * (((k - 1 - x).choose 1 : ℕ) : ℝ)) =
        (k.choose l : ℝ) := by
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (l - 2) 1 (k - 1))
      push_cast at hm
      have hkeq : (k - 1) + 1 = k := by omega
      rw [hkeq] at hm ⊢
      rwa [show l - 2 + 1 + 1 = l by omega] at hm
    rw [hsplit, h1, h2]
  rw [hsum_eval]
  ring

/-- **Proposition `pr:bcoeficients` (`0 < j < l`)** (`main.tex:510`): for `2 ≤ l ≤ k`,
`0 < j < l`, `2 * k < n`, and `Nat.Coprime n k`,
`b_{l,j} = j! * (l - j)! * (k - j)! * (n - k - l + j)! * C(k + 1, l + 1)`. -/
theorem bCoeff_coprime_of_lt {n k l j : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (hj0 : 0 < j) (hjl : j < l) (h2k : 2 * k < n) (hcop : Nat.Coprime n k) :
    (bCoeff n k l j : ℝ) =
      (j.factorial : ℝ) * ((l - j).factorial : ℝ) * ((k - j).factorial : ℝ) *
        ((n - k - l + j).factorial : ℝ) * ((k + 1).choose (l + 1) : ℝ) := by
  have hk2 : 2 ≤ k := hl2.trans hlk
  have hndvd := coprime_not_dvd hk2 hcop
  rw [bCoeff_of_not_dvd_of_lt hlk hj0 hjl h2k.le hndvd]
  simp only [hcop.gcd_eq_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one, div_one,
    Nat.div_one]
  have hinner : ∀ d ∈ Finset.Icc 1 k,
      (∑ δ ∈ Finset.Icc 1 (d - 1),
        ((δ.choose j : ℝ) - ((δ - 1).choose j : ℝ)) *
          (((d - δ).choose (l - j) : ℝ) - ((d - δ - 1).choose (l - j) : ℝ))) =
        (((d - 1).choose (l - 1) : ℕ) : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hdeq : d = 1
    · subst hdeq
      rw [Nat.sub_self, show Finset.Icc 1 0 = ∅ from by ext x; simp, Finset.sum_empty,
        Nat.choose_eq_zero_of_lt (by omega : 0 < l - 1), Nat.cast_zero]
    · have hd2 : 2 ≤ d := by omega
      have hbij : (∑ δ ∈ Finset.Icc 1 (d - 1),
          ((δ.choose j : ℝ) - ((δ - 1).choose j : ℝ)) *
            (((d - δ).choose (l - j) : ℝ) - ((d - δ - 1).choose (l - j) : ℝ))) =
          ∑ u ∈ Finset.range ((d - 2) + 1),
            ((u.choose (j - 1) : ℕ) : ℝ) * (((d - 2 - u).choose (l - j - 1) : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun δ _ ↦ δ - 1)
          (fun δ hδ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hδ; omega))
          (fun δ₁ h₁ δ₂ h₂ h ↦ by
            have ha := (Finset.mem_Icc.mp h₁).1
            have hb := (Finset.mem_Icc.mp h₂).1
            omega)
          (fun u hu ↦ ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hu; omega⟩, Nat.add_sub_cancel u 1⟩)
          (fun δ hδ ↦ ?_)
        obtain ⟨hδ1, hδd⟩ := Finset.mem_Icc.mp hδ
        rw [single_diff_choose_eq hδ1 hj0,
          single_diff_choose_eq (by omega : 1 ≤ d - δ) (by omega : 1 ≤ l - j),
          show d - δ - 1 = d - 2 - (δ - 1) by omega]
      rw [hbij]
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (j - 1) (l - j - 1) (d - 2))
      push_cast at hm
      have hdeq' : d - 2 + 1 = d - 1 := by omega
      rw [hdeq'] at hm ⊢
      rwa [show j - 1 + (l - j - 1) + 1 = l - 1 by omega] at hm
  have houter : (∑ d ∈ Finset.Icc 1 k, ((k : ℝ) - (d : ℝ) + 1) *
      ∑ δ ∈ Finset.Icc 1 (d - 1),
        ((δ.choose j : ℝ) - ((δ - 1).choose j : ℝ)) *
          (((d - δ).choose (l - j) : ℝ) - ((d - δ - 1).choose (l - j) : ℝ))) =
      ((k + 1).choose (l + 1) : ℝ) := by
    have hrew : (∑ d ∈ Finset.Icc 1 k, ((k : ℝ) - (d : ℝ) + 1) *
        ∑ δ ∈ Finset.Icc 1 (d - 1),
          ((δ.choose j : ℝ) - ((δ - 1).choose j : ℝ)) *
            (((d - δ).choose (l - j) : ℝ) - ((d - δ - 1).choose (l - j) : ℝ))) =
        ∑ x ∈ Finset.range (k + 1),
          ((x.choose (l - 1) : ℕ) : ℝ) * (((k - x).choose 1 : ℕ) : ℝ) := by
      have h1 : (∑ d ∈ Finset.Icc 1 k, ((k : ℝ) - (d : ℝ) + 1) *
          (((d - 1).choose (l - 1) : ℕ) : ℝ)) =
          ∑ x ∈ Finset.range k,
            ((x.choose (l - 1) : ℕ) : ℝ) * (((k - x).choose 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun d _ ↦ d - 1)
          (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
          (fun d₁ h₁ d₂ h₂ h ↦ by
            have ha := (Finset.mem_Icc.mp h₁).1
            have hb := (Finset.mem_Icc.mp h₂).1
            omega)
          (fun x hx ↦ ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hx; omega⟩, Nat.add_sub_cancel x 1⟩)
          (fun d hd ↦ ?_)
        obtain ⟨hd1, hdk⟩ := Finset.mem_Icc.mp hd
        rw [Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_sub hd1]
        push_cast; ring
      rw [Finset.sum_congr rfl fun d hd ↦ by rw [hinner d hd], h1, Finset.sum_range_succ,
        Nat.sub_self, Nat.choose_zero_succ]
      simp
    rw [hrew]
    have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (sum_choose_mul_choose (l - 1) 1 k)
    push_cast at hm
    rwa [show l - 1 + 1 + 1 = l + 1 by omega] at hm
  rw [houter]

/-- **Corollary `co:explicitlambda`** (`main.tex:569-582`): explicit formula for `λ_l` when
`2 ≤ l ≤ k`, `2 * k < n`, and `Nat.Coprime n k`. -/
theorem wreathEigenvalue_of_coprime {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (h2k : 2 * k < n) (hcop : Nat.Coprime n k) :
    wreathEigenvalue n l k =
      (-1 : ℝ) ^ l * (1 / 2 : ℝ) * (l.factorial : ℝ) * (k.factorial : ℝ) *
          ((n - k - l).factorial : ℝ) * ((n : ℝ) - 2 * (k : ℝ) - 1) * (k.choose l : ℝ) -
        (1 / 2 : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) +
        (l.factorial : ℝ) * ((k + 1).choose (l + 1) : ℝ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) * ((n - k - l + j).factorial : ℝ) := by
  rw [wreathEigenvalue_eq_sum_bCoeff hl2 hlk h2k]
  have h0_mem : 0 ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le l⟩
  have hl_mem : l ∈ (Finset.Icc 0 l).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨Nat.zero_le l, le_rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hl_mem]
  have hLHS_mid : ∑ j ∈ ((Finset.Icc 0 l).erase 0).erase l,
      (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ) * (bCoeff n k l j : ℝ) =
      (l.factorial : ℝ) * ((k + 1).choose (l + 1) : ℝ) *
        ∑ j ∈ ((Finset.Icc 0 l).erase 0).erase l,
          (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) * ((n - k - l + j).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjl, hj_er⟩ := Finset.mem_erase.mp hj
    obtain ⟨hj0, hj_icc⟩ := Finset.mem_erase.mp hj_er
    obtain ⟨_, hjle⟩ := Finset.mem_Icc.mp hj_icc
    rw [bCoeff_coprime_of_lt hl2 hlk (Nat.pos_of_ne_zero hj0) (by omega) h2k hcop]
    have hch : (l.choose j : ℝ) * (j.factorial : ℝ) * ((l - j).factorial : ℝ) =
        (l.factorial : ℝ) := by
      have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_mul_factorial_mul_factorial hjle)
      push_cast at hm
      exact hm
    linear_combination
      (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) * ((n - k - l + j).factorial : ℝ) *
        ((k + 1).choose (l + 1) : ℝ) * hch
  have hRHS_sum : (∑ j ∈ Finset.Icc 0 l,
      (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) * ((n - k - l + j).factorial : ℝ)) =
      (-1 : ℝ) ^ l * (k.factorial : ℝ) * ((n - k - l).factorial : ℝ) +
        (((k - l).factorial : ℝ) * ((n - k).factorial : ℝ) +
          ∑ j ∈ ((Finset.Icc 0 l).erase 0).erase l,
            (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) * ((n - k - l + j).factorial : ℝ)) := by
    conv_lhs => rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hl_mem]
    simp [Nat.sub_add_cancel (by omega : l ≤ n - k)]
  rw [hLHS_mid, hRHS_sum, bCoeff_coprime_zero hl2 hlk h2k hcop,
    bCoeff_coprime_self hl2 hlk h2k hcop]
  have hpas : ((k + 1).choose (l + 1) : ℝ) = (k.choose l : ℝ) + (k.choose (l + 1) : ℝ) := by
    have hp := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_succ_succ k l)
    push_cast at hp
    exact hp
  have hchk : (k.choose l : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) =
      (k.factorial : ℝ) := by
    have hm := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.choose_mul_factorial_mul_factorial hlk)
    push_cast at hm
    exact hm
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, one_mul, Nat.choose_self]
  rw [hpas]
  linear_combination -(1 / 2 : ℝ) * ((n - k).factorial : ℝ) * hchk

/-- **Theorem `thm:matrixresults`** (`main.tex:159-166`, repaired with `2 ≤ k` alongside
`2 * k < n`): describes the complete spectrum of `wreathMatrix n k` — eigenvalue range,
integrality, multiplicities, closed formulas for `λ_1`, and explicit coprime formulas for
`λ_2, ..., λ_k` when `gcd n k = 1`. (See `pr_multiplicities_counterexample_three_one` for the
`k = 1` boundary case `(3, 1)` where `0` is not an eigenvalue.) -/
theorem wreathMatrix_spectrum {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (h2k : 2 * k < n) :
    (∀ l ≤ k, l ≠ 1 → 0 < wreathEigenvalue n l k ∧
        wreathEigenvalue n l k ≤ wreathEigenvalue n 0 k ∧
        wreathEigenvalue n l k ∈
          Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ∧
        ∃ m : ℤ, 0 < m ∧ wreathEigenvalue n l k = (m : ℝ)) ∧
      (0 : ℝ) ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ ∧
      #{i : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} =
        Fintype.card (Wreath n k) - (n.choose k - n + 1) ∧
      0 < #{i : Fin (Fintype.card (Wreath n k)) |
        (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = 0} ∧
      (∀ μ ∈ Set.range (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀,
        μ = 0 ∨ μ = wreathEigenvalue n 0 k ∨
          ∃ l ∈ Finset.Icc 2 k, μ = wreathEigenvalue n l k) ∧
      (∀ μ : ℝ, μ ≠ 0 →
        #{i : Fin (Fintype.card (Wreath n k)) |
          (wreathMatrix_isSymm n k).isHermitian.eigenvalues₀ i = μ} =
          (if μ = wreathEigenvalue n 0 k then 1 else 0) +
            ∑ l ∈ Finset.Icc 2 k,
              if μ = wreathEigenvalue n l k then n.choose l - n.choose (l - 1) else 0) ∧
      (k ∣ n → wreathEigenvalue n 0 k =
        ((n : ℝ) ^ 2 * ((n - k).factorial : ℝ)) /
          ((k : ℝ) ^ 2 * (k.factorial : ℝ) ^ (n / k - 1) * ((n / k).factorial : ℝ))) ∧
      (¬ k ∣ n → wreathEigenvalue n 0 k =
        ((n : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ)) /
          (2 * (Nat.gcd n k : ℝ) * ((Nat.gcd n k).factorial : ℝ) ^ (n / Nat.gcd n k))) ∧
      (Nat.gcd n k = 1 → ∀ l ∈ Finset.Icc 2 k,
        wreathEigenvalue n l k =
          (-1 : ℝ) ^ l * (1 / 2 : ℝ) * (l.factorial : ℝ) * (k.factorial : ℝ) *
              ((n - k - l).factorial : ℝ) * ((n : ℝ) - 2 * (k : ℝ) - 1) * (k.choose l : ℝ) -
            (1 / 2 : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) +
            (l.factorial : ℝ) * ((k + 1).choose (l + 1) : ℝ) *
              ∑ j ∈ Finset.Icc 0 l,
                (-1 : ℝ) ^ (l - j) * ((k - j).factorial : ℝ) *
                  ((n - k - l + j).factorial : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hle, h0mem, hmult0, hpos0, hrange, hmult_nz⟩ := wreathMatrix_multiplicities hk2 h2k
  refine ⟨fun l hlk hl1 ↦ ?_, h0mem, hmult0, hpos0, hrange, hmult_nz, ?_, ?_, ?_⟩
  · obtain ⟨hpos, hle0, hmem⟩ := hle l hlk hl1
    refine ⟨hpos, hle0, hmem, ?_⟩
    by_cases hl0 : l = 0
    · subst hl0
      obtain ⟨m, hm⟩ := wreathEigenvalue_zero_int hk1 h2k
      have hm0 : 0 < m := by
        by_contra! h0
        have : m = 0 := by omega
        subst this
        simp at hm
        linarith
      exact ⟨(m : ℤ), Int.natCast_pos.mpr hm0, by simpa using hm⟩
    · exact wreathEigenvalue_int (by omega) hlk h2k
  · intro hdvd
    rw [wreathEigenvalue_zero_eq_eigenvalues₀ hk1 h2k]
    exact wreathMatrix_eigenvalues₀_zero_of_dvd hk1 (by omega) hdvd
  · intro hndvd
    rw [wreathEigenvalue_zero_eq_eigenvalues₀ hk1 h2k]
    exact wreathMatrix_eigenvalues₀_zero_of_not_dvd hk1 h2k.le hndvd
  · intro hgcd l hl
    obtain ⟨hl2, hlk⟩ := Finset.mem_Icc.mp hl
    exact wreathEigenvalue_of_coprime hl2 hlk h2k (Nat.coprime_iff_gcd_eq_one.mpr hgcd)

end Papers.arxiv_2501_07269
