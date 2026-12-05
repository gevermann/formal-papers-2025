module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa A. Huggan, M. E. Messinger, Dylan
   Pearson, "A note on the strength of a hypercube", arXiv:2507.21908,
   https://arxiv.org/abs/2507.21908. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21908.PreliminaryLemmas
public import Mathlib.Algebra.Order.Floor.Semiring

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrence and Closed-Form Ordering Strength of $S_n$

This module formalizes the case-by-case recurrence bounds and exact closed-form evaluation of
`(hypercubeGraph n).orderingStrength (paperBijection n)` in Section 2.2 of Huggan, Messinger, and
Pearson (`arXiv:2507.21908`):

1. **Exact one-step and two-step prefix formulas**: for any `(n - 2)`-bit or `(n - 3)`-bit string
   `u` of the appropriate weight parity, explicit integer and natural-number differences relate
   `f_n(0u1) + f_n(0u0)` to `f_{n-1}(u1) + f_{n-1}(u0)`, `f_n(11u1) + f_n(11u0)` to
   `f_{n-2}(u1) + f_{n-2}(u0)`, and `f_n(10u1) + f_n(10u0)` to
   `f_{n-2}(\overline{u}1) + f_{n-2}(\overline{u}0)` (requiring `Even n`).
2. **Closed-form evaluation of $\mathrm{str}_f(Q_m)$**: defining
   `paperUpper m := 2 + 2 ^ m + ∑ k ∈ Finset.Ico 1 (m - 1), k.choose ((k + 1) / 2)`, strong
   induction establishes the upper bound `orderingStrength (hypercubeGraph m) (paperBijection m) ≤
   paperUpper m`, and a 4-periodic prefix witness `z_m` of Hamming weight `2 * (m / 4)` proves the
   matching lower bound, giving `orderingStrength (hypercubeGraph m) (paperBijection m) =
   paperUpper m` for all `m ≥ 2`.
3. **Section 2.2 theorems and recurrence corollary**: faithful formalizations of the `0`-prefix,
   odd-`n` `1`-prefix, `11`-prefix (generalized without `Even n`), and even-`n` `10`-prefix
   theorems, together with the unconditional recurrence
   `(hypercubeGraph n).strength ≤ (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2))
   + 3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2)` for all
   `n ≥ 5`.

## Main declarations

- `Papers.arxiv_2507_21908.paperUpper`, `Papers.arxiv_2507_21908.paperUpper_def`,
  `Papers.arxiv_2507_21908.paperUpper_step`,
  `Papers.arxiv_2507_21908.paperUpper_two_step`.
- `Papers.arxiv_2507_21908.choose_le_ceil_div_two`,
  `Papers.arxiv_2507_21908.nat_ceil_div_two_eq`,
  `Papers.arxiv_2507_21908.choose_nat_ceil_sub_two_eq`,
  `Papers.arxiv_2507_21908.choose_nat_ceil_sub_three_eq`.
- `Papers.arxiv_2507_21908.paperBijection_prependBit_false_add`,
  `Papers.arxiv_2507_21908.paperBijection_prependBit_true_true_add`,
  `Papers.arxiv_2507_21908.paperBijection_prependBit_true_false_add_bitCompl`.
- `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper`,
  `Papers.arxiv_2507_21908.orderingStrength_hypercubeGraph_paperBijection_step`.
- `Papers.arxiv_2507_21908.orderingStrength_le_of_head_false`,
  `Papers.arxiv_2507_21908.orderingStrength_le_of_head_true_of_odd`,
  `Papers.arxiv_2507_21908.orderingStrength_le_of_head_true_true`,
  `Papers.arxiv_2507_21908.orderingStrength_le_of_head_true_false_of_even`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_le_recurrence`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_le_recurrence_ceil`,
  `Papers.arxiv_2507_21908.recurrence_hypotheses_witnesses`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 2.2):
- `\ref{YA}` (one-step `0`-prefix inequality): `paperBijection_prependBit_false_add`,
  `orderingStrength_hypercubeGraph_paperBijection_step`.
- `\label{thm:both0}`: `orderingStrength_le_of_head_false`.
- `\label{thm:both1odd}`: `orderingStrength_le_of_head_true_of_odd`.
- `\label{thm:both11even}`: `orderingStrength_le_of_head_true_true` (generalized to arbitrary parity
  of `n ≥ 5`, without requiring `Even n`).
- `\label{thm:both10even}`: `orderingStrength_le_of_head_true_false_of_even`.
- `\label{cor:recurrence}`: `strength_hypercubeGraph_le_recurrence`,
  `strength_hypercubeGraph_le_recurrence_ceil`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph
open scoped Papers.arxiv_2507_21908

/-! ### 1. Closed-Form Sum `paperUpper` and Ceiling Binomial Identities -/

section PaperUpperAndBinomial

/-- Closed-form value of `orderingStrength (hypercubeGraph m) (paperBijection m)` for `m ≥ 2`:
$2 + 2^m + \sum_{k=1}^{m-2} \binom{k}{\lceil k / 2 \rceil}$. -/
@[expose]
def paperUpper (m : ℕ) : ℕ :=
  2 + 2 ^ m + ∑ k ∈ Finset.Ico 1 (m - 1), k.choose ((k + 1) / 2)

/-- Definitional expansion of `paperUpper`. -/
theorem paperUpper_def (m : ℕ) :
    paperUpper m = 2 + 2 ^ m + ∑ k ∈ Finset.Ico 1 (m - 1), k.choose ((k + 1) / 2) := rfl

@[simp]
theorem paperUpper_two : paperUpper 2 = 6 := by
  simp [paperUpper_def]

@[simp]
theorem paperUpper_three : paperUpper 3 = 11 := by
  rw [paperUpper_def]
  decide

@[simp]
theorem paperUpper_four : paperUpper 4 = 21 := by
  rw [paperUpper_def]
  decide

@[simp]
theorem paperUpper_five : paperUpper 5 = 40 := by
  rw [paperUpper_def]
  decide

/-- One-step recurrence for `paperUpper` when `3 ≤ m`. -/
theorem paperUpper_step {m : ℕ} (hm : 3 ≤ m) :
    paperUpper m = paperUpper (m - 1) + 2 ^ (m - 1) + (m - 2).choose ((m - 1) / 2) := by
  have hico : Finset.Ico 1 (m - 1) = insert (m - 2) (Finset.Ico 1 (m - 2)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : m - 2 ∉ Finset.Ico 1 (m - 2) := by simp
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  have hsub : m - 1 - 1 = m - 2 := by omega
  have hk_arg : (m - 2 + 1) / 2 = (m - 1) / 2 := by
    congr 1; omega
  rw [paperUpper_def, paperUpper_def, hico, Finset.sum_insert hnot, hpow, hsub, hk_arg]
  omega

/-- Two-step recurrence for `paperUpper` when `4 ≤ m`. -/
theorem paperUpper_two_step {m : ℕ} (hm : 4 ≤ m) :
    paperUpper m =
      paperUpper (m - 2) + 3 * 2 ^ (m - 2) +
        (m - 3).choose ((m - 2) / 2) + (m - 2).choose ((m - 1) / 2) := by
  have h1 := paperUpper_step (m := m) (by omega)
  have h2 := paperUpper_step (m := m - 1) (by omega)
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    ring
  have hsub1 : m - 1 - 1 = m - 2 := by omega
  have hsub2 : m - 1 - 2 = m - 3 := by omega
  rw [h2, hsub1, hsub2, hpow] at h1
  omega

/-- For every `k` and `r`, `k.choose r ≤ k.choose ((k + 1) / 2)`. -/
theorem choose_le_ceil_div_two (k r : ℕ) : k.choose r ≤ k.choose ((k + 1) / 2) := by
  have hmid := Nat.choose_le_middle r k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) / 2 = m := by omega
    have h2 : (m + m + 1) / 2 = m := by omega
    simpa only [h1, h2] using hmid
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      have hs := (Nat.choose_symm (by omega : m ≤ 2 * m + 1)).symm
      rwa [show 2 * m + 1 - m = m + 1 by omega] at hs
    rw [h1, hsymm] at hmid
    rwa [h2]

/-- For every natural number `k`, `⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2`. -/
theorem nat_ceil_div_two_eq (k : ℕ) : ⌈(k : ℝ) / 2⌉₊ = (k + 1) / 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have heq : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    have hdiv : (m + m + 1) / 2 = m := by omega
    rw [heq, Nat.ceil_natCast, hdiv]
  · have hlo : (m : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
    have hhi : ((2 * m + 1 : ℕ) : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle : ⌈((2 * m + 1 : ℕ) : ℝ) / 2⌉₊ ≤ m + 1 := Nat.ceil_le.mpr hhi
    have hgt : m < ⌈((2 * m + 1 : ℕ) : ℝ) / 2⌉₊ := Nat.lt_ceil.mpr hlo
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    omega

/-- For `n ≥ 2`, `(n - 2).choose ⌈((n - 2 : ℝ) / 2)⌉₊ = (n - 2).choose ((n - 1) / 2)`. -/
theorem choose_nat_ceil_sub_two_eq {n : ℕ} (hn : 2 ≤ n) :
    (n - 2).choose ⌈((n : ℝ) - 2) / 2⌉₊ = (n - 2).choose ((n - 1) / 2) := by
  have hcast : ((n : ℝ) - 2) / 2 = (((n - 2 : ℕ) : ℝ) / 2) := by
    have h : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [h]
  rw [hcast, nat_ceil_div_two_eq, show n - 2 + 1 = n - 1 by omega]

/-- For `n ≥ 3`, `(n - 3).choose ⌈((n - 3 : ℝ) / 2)⌉₊ = (n - 3).choose ((n - 2) / 2)`. -/
theorem choose_nat_ceil_sub_three_eq {n : ℕ} (hn : 3 ≤ n) :
    (n - 3).choose ⌈((n : ℝ) - 3) / 2⌉₊ = (n - 3).choose ((n - 2) / 2) := by
  have hcast : ((n : ℝ) - 3) / 2 = (((n - 3 : ℕ) : ℝ) / 2) := by
    have h : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [h]
  rw [hcast, nat_ceil_div_two_eq, show n - 3 + 1 = n - 2 by omega]

end PaperUpperAndBinomial

/-! ### 2. Exact Prefix Edge-Sum Difference Identities -/

section ExactPrefixIdentities

/-- Exact `0`-prefix edge-sum shift: for `n ≥ 3` and `u : Fin (n - 2) → Bool` of even weight,
prefixing `0` increases `f(u1) + f(u0)` by `2 ^ (n - 1) + (n - 2).choose (bitWeight u)`. -/
theorem paperBijection_prependBit_false_add {n : ℕ} (hn : 3 ≤ n) {u : Fin (n - 2) → Bool}
    (hu : Even (bitWeight u)) :
    paperBijection n (appendBit (by omega) (prependBit (by omega) false u) true) +
        paperBijection n (appendBit (by omega) (prependBit (by omega) false u) false) =
      paperBijection (n - 1) (appendBit (by omega) u true) +
        paperBijection (n - 1) (appendBit (by omega) u false) +
        2 ^ (n - 1) + (n - 2).choose (bitWeight u) := by
  have hwt_w : Even (bitWeight (prependBit (by omega : 1 ≤ n - 1) false u)) := by
    rw [bitWeight_prependBit, Bool.toNat_false, zero_add]
    exact hu
  have hz_big := paperBijection_appendBit_add_int (n := n) (by omega) hwt_w
  have hz_small := paperBijection_appendBit_add_int (n := n - 1) (by omega) hu
  have hwt_val : bitWeight (prependBit (by omega : 1 ≤ n - 1) false u) = bitWeight u := by
    rw [bitWeight_prependBit, Bool.toNat_false, zero_add]
  have hsucc :
      (succAfterRev (appendBit (by omega : 1 ≤ n)
        (prependBit (by omega : 1 ≤ n - 1) false u) true)).card =
      (succAfterRev (appendBit (by omega : 1 ≤ n - 1) u true)).card := by
    rw [← prependBit_appendBit (by omega : 2 ≤ n) false u true]
    exact card_succAfterRev_prependBit_false (by omega : 1 ≤ n) _
  have hprec :
      (precBeforeLex (appendBit (by omega : 1 ≤ n)
        (prependBit (by omega : 1 ≤ n - 1) false u) false)).card =
      (precBeforeLex (appendBit (by omega : 1 ≤ n - 1) u false)).card := by
    rw [← prependBit_appendBit (by omega : 2 ≤ n) false u false]
    exact card_precBeforeLex_prependBit_false (by omega : 1 ≤ n) _
  have hpas : (n - 1).choose (bitWeight u + 1) =
      (n - 2).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.choose_succ_succ]
  have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hch_eq : (n - 1 - 1).choose (bitWeight u + 1) = (n - 2).choose (bitWeight u + 1) := by
    rw [show n - 1 - 1 = n - 2 by omega]
  rw [hwt_val, hsucc, hprec, hpas, hpow] at hz_big
  rw [hch_eq] at hz_small
  push_cast at hz_big hz_small
  have hz_diff :
      ((paperBijection n (appendBit (by omega) (prependBit (by omega) false u) true) +
        paperBijection n (appendBit (by omega) (prependBit (by omega) false u) false) : ℕ) : ℤ) =
      ((paperBijection (n - 1) (appendBit (by omega) u true) +
        paperBijection (n - 1) (appendBit (by omega) u false) +
        2 ^ (n - 1) + (n - 2).choose (bitWeight u) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz_diff

/-- Exact `11`-prefix edge-sum shift: for `n ≥ 4` and `u : Fin (n - 3) → Bool` of even weight,
prefixing `11` increases `f(u1) + f(u0)` by
`3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1)`. -/
theorem paperBijection_prependBit_true_true_add {n : ℕ} (hn : 4 ≤ n) {u : Fin (n - 3) → Bool}
    (hu : Even (bitWeight u)) :
    paperBijection n
        (appendBit (by omega)
          (prependBit (by omega) true (prependBit (by omega) true u)) true) +
      paperBijection n
        (appendBit (by omega)
          (prependBit (by omega) true (prependBit (by omega) true u)) false) =
      paperBijection (n - 2) (appendBit (by omega) u true) +
        paperBijection (n - 2) (appendBit (by omega) u false) +
        3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) + (n - 2).choose (bitWeight u + 1) := by
  let v := prependBit (by omega : 1 ≤ n - 2) true u
  let w := prependBit (by omega : 1 ≤ n - 1) true v
  have hw_wt : bitWeight w = bitWeight u + 2 := by
    simp only [w, v, bitWeight_prependBit, Bool.toNat_true]
    omega
  have hw_even : Even (bitWeight w) := by
    rw [hw_wt]
    obtain ⟨m, hm⟩ := hu
    exact ⟨m + 1, by omega⟩
  have hz_big := paperBijection_appendBit_add_int (n := n) (by omega) hw_even
  have hz_small := paperBijection_appendBit_add_int (n := n - 2) (by omega) hu
  have hx_eq : appendBit (by omega : 1 ≤ n) w true =
      prependBit (by omega : 1 ≤ n) true
        (prependBit (by omega : 1 ≤ n - 1) true (appendBit (by omega : 1 ≤ n - 2) u true)) := by
    dsimp only [w, v]
    rw [prependBit_appendBit (by omega : 2 ≤ n - 1) true u true,
      prependBit_appendBit (by omega : 2 ≤ n) true _ true]
  have hy_eq : appendBit (by omega : 1 ≤ n) w false =
      prependBit (by omega : 1 ≤ n) true
        (prependBit (by omega : 1 ≤ n - 1) true (appendBit (by omega : 1 ≤ n - 2) u false)) := by
    dsimp only [w, v]
    rw [prependBit_appendBit (by omega : 2 ≤ n - 1) true u false,
      prependBit_appendBit (by omega : 2 ≤ n) true _ false]
  have hsucc := card_succAfterRev_prependBit_true_true (n := n) (by omega)
    (appendBit (by omega : 1 ≤ n - 2) u true)
  have hprec := card_precBeforeLex_prependBit_true_true (n := n) (by omega)
    (appendBit (by omega : 1 ≤ n - 2) u false)
  rw [← hx_eq] at hsucc
  rw [← hy_eq] at hprec
  have hwt1 : bitWeight (appendBit (by omega : 1 ≤ n - 2) u true) = bitWeight u + 1 := by
    rw [bitWeight_appendBit, Bool.toNat_true]
  have hwt0 : bitWeight (appendBit (by omega : 1 ≤ n - 2) u false) = bitWeight u := by
    rw [bitWeight_appendBit, Bool.toNat_false, add_zero]
  rw [hwt1] at hsucc
  rw [hwt0] at hprec
  have hpas1 : (n - 1).choose (bitWeight u + 3) =
      (n - 2).choose (bitWeight u + 2) + (n - 2).choose (bitWeight u + 3) := by
    rw [show n - 1 = (n - 2) + 1 by omega, show bitWeight u + 3 = (bitWeight u + 2) + 1 by omega,
      Nat.choose_succ_succ]
  have hpas2 : (n - 2).choose (bitWeight u + 1) =
      (n - 3).choose (bitWeight u) + (n - 3).choose (bitWeight u + 1) := by
    rw [show n - 2 = (n - 3) + 1 by omega, Nat.choose_succ_succ]
  have hpow : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hch_eq : (n - 2 - 1).choose (bitWeight u + 1) = (n - 3).choose (bitWeight u + 1) := by
    rw [show n - 2 - 1 = n - 3 by omega]
  rw [hw_wt, show bitWeight u + 2 + 1 = bitWeight u + 3 by omega, hpas1, hpow] at hz_big
  rw [hch_eq] at hz_small
  have hsucc_z : ((succAfterRev (appendBit (by omega : 1 ≤ n) w true)).card : ℤ) =
      ((succAfterRev (appendBit (by omega : 1 ≤ n - 2) u true)).card : ℤ) +
        2 * ((n - 2).choose (bitWeight u + 2) : ℤ) +
        ((n - 2).choose (bitWeight u + 3) : ℤ) := by
    exact_mod_cast hsucc
  have hprec_z : ((precBeforeLex (appendBit (by omega : 1 ≤ n) w false)).card : ℤ) =
      ((n - 2).choose (bitWeight u + 2) : ℤ) +
        2 * ((n - 2).choose (bitWeight u + 1) : ℤ) +
        ((precBeforeLex (appendBit (by omega : 1 ≤ n - 2) u false)).card : ℤ) := by
    exact_mod_cast hprec
  have hpas2_z : ((n - 2).choose (bitWeight u + 1) : ℤ) =
      ((n - 3).choose (bitWeight u) : ℤ) + ((n - 3).choose (bitWeight u + 1) : ℤ) := by
    exact_mod_cast hpas2
  push_cast at hz_big hz_small
  have hz_diff :
      ((paperBijection n (appendBit (by omega) w true) +
        paperBijection n (appendBit (by omega) w false) : ℕ) : ℤ) =
      ((paperBijection (n - 2) (appendBit (by omega) u true) +
        paperBijection (n - 2) (appendBit (by omega) u false) +
        3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) +
        (n - 2).choose (bitWeight u + 1) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz_diff

/-- Exact `10`-prefix edge-sum shift with one's complement: for `n ≥ 4` with `Even n` and
`u : Fin (n - 3) → Bool` of odd weight, prefixing `10` relates `f_n(10u1) + f_n(10u0)` to
`f_{n-2}(\overline{u}1) + f_{n-2}(\overline{u}0)` with increment
`3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) + (n - 2).choose (bitWeight u)`. -/
theorem paperBijection_prependBit_true_false_add_bitCompl {n : ℕ} (hn : 4 ≤ n)
    (hn_even : Even n) {u : Fin (n - 3) → Bool} (hu : Odd (bitWeight u)) :
    paperBijection n
        (appendBit (by omega)
          (prependBit (by omega) true (prependBit (by omega) false u)) true) +
      paperBijection n
        (appendBit (by omega)
          (prependBit (by omega) true (prependBit (by omega) false u)) false) =
      paperBijection (n - 2) (appendBit (by omega) (bitCompl u) true) +
        paperBijection (n - 2) (appendBit (by omega) (bitCompl u) false) +
        3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) + (n - 2).choose (bitWeight u) := by
  let v := prependBit (by omega : 1 ≤ n - 2) false u
  let w := prependBit (by omega : 1 ≤ n - 1) true v
  have hw_wt : bitWeight w = bitWeight u + 1 := by
    simp only [w, v, bitWeight_prependBit, Bool.toNat_true, Bool.toNat_false, zero_add]
    omega
  have hw_even : Even (bitWeight w) := by
    rw [hw_wt]
    exact hu.add_one
  have hu_le : bitWeight u ≤ n - 3 := bitWeight_le u
  have hu_pos : 1 ≤ bitWeight u := hu.pos
  have hcu_wt : bitWeight (bitCompl u) = n - 3 - bitWeight u := bitWeight_bitCompl u
  have hcu_even : Even (bitWeight (bitCompl u)) := by
    rw [hcu_wt]
    obtain ⟨a, ha⟩ := hn_even
    obtain ⟨b, hb⟩ := hu
    exact ⟨a - b - 2, by omega⟩
  have hz_big := paperBijection_appendBit_add_int (n := n) (by omega) hw_even
  have hz_small := paperBijection_appendBit_add_int (n := n - 2) (by omega) hcu_even
  have hx_eq : appendBit (by omega : 1 ≤ n) w true =
      prependBit (by omega : 1 ≤ n) true
        (prependBit (by omega : 1 ≤ n - 1) false (appendBit (by omega : 1 ≤ n - 2) u true)) := by
    dsimp only [w, v]
    rw [prependBit_appendBit (by omega : 2 ≤ n - 1) false u true,
      prependBit_appendBit (by omega : 2 ≤ n) true _ true]
  have hy_eq : appendBit (by omega : 1 ≤ n) w false =
      prependBit (by omega : 1 ≤ n) true
        (prependBit (by omega : 1 ≤ n - 1) false (appendBit (by omega : 1 ≤ n - 2) u false)) := by
    dsimp only [w, v]
    rw [prependBit_appendBit (by omega : 2 ≤ n - 1) false u false,
      prependBit_appendBit (by omega : 2 ≤ n) true _ false]
  have hsucc := card_succAfterRev_prependBit_true_false (n := n) (by omega)
    (appendBit (by omega : 1 ≤ n - 2) u true)
  have hprec := card_precBeforeLex_prependBit_true_false (n := n) (by omega)
    (appendBit (by omega : 1 ≤ n - 2) u false)
  rw [← hx_eq] at hsucc
  rw [← hy_eq] at hprec
  have hc1 : bitCompl (appendBit (by omega : 1 ≤ n - 2) u true) =
      appendBit (by omega : 1 ≤ n - 2) (bitCompl u) false := by
    rw [bitCompl_appendBit, Bool.not_true]
  have hc0 : bitCompl (appendBit (by omega : 1 ≤ n - 2) u false) =
      appendBit (by omega : 1 ≤ n - 2) (bitCompl u) true := by
    rw [bitCompl_appendBit, Bool.not_false]
  rw [hc1, bitWeight_appendBit, Bool.toNat_true] at hsucc
  rw [hc0, bitWeight_appendBit, Bool.toNat_false, add_zero] at hprec
  have hsymm : (n - 3).choose (bitWeight (bitCompl u) + 1) = (n - 3).choose (bitWeight u - 1) := by
    rw [hcu_wt, show n - 3 - bitWeight u + 1 = (n - 3) - (bitWeight u - 1) by omega]
    exact Nat.choose_symm (by omega)
  have hpas1 : (n - 1).choose (bitWeight u + 2) =
      (n - 2).choose (bitWeight u + 1) + (n - 2).choose (bitWeight u + 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, show bitWeight u + 2 = (bitWeight u + 1) + 1 by omega,
      Nat.choose_succ_succ]
  have hpas2 : (n - 2).choose (bitWeight u) =
      (n - 3).choose (bitWeight u - 1) + (n - 3).choose (bitWeight u) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega,
      show bitWeight u = (bitWeight u - 1) + 1 by omega, Nat.choose_succ_succ]
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hu_pos]
  have hpow : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hch_eq :
      (n - 2 - 1).choose (bitWeight (bitCompl u) + 1) =
        (n - 3).choose (bitWeight (bitCompl u) + 1) := by
    rw [show n - 2 - 1 = n - 3 by omega]
  rw [hw_wt, show bitWeight u + 1 + 1 = bitWeight u + 2 by omega, hpas1, hpow] at hz_big
  rw [hch_eq, hsymm] at hz_small
  have hsucc_z : ((succAfterRev (appendBit (by omega : 1 ≤ n) w true)).card : ℤ) +
      ((precBeforeLex (appendBit (by omega : 1 ≤ n - 2) (bitCompl u) false)).card : ℤ) + 1 =
      2 * ((n - 2).choose (bitWeight u + 1) : ℤ) + ((n - 2).choose (bitWeight u + 2) : ℤ) := by
    exact_mod_cast hsucc
  have hprec_z : ((precBeforeLex (appendBit (by omega : 1 ≤ n) w false)).card : ℤ) +
      ((succAfterRev (appendBit (by omega : 1 ≤ n - 2) (bitCompl u) true)).card : ℤ) + 1 =
      2 * ((n - 2).choose (bitWeight u) : ℤ) + ((n - 2).choose (bitWeight u + 1) : ℤ) := by
    exact_mod_cast hprec
  have hpas2_z : ((n - 2).choose (bitWeight u) : ℤ) =
      ((n - 3).choose (bitWeight u - 1) : ℤ) + ((n - 3).choose (bitWeight u) : ℤ) := by
    exact_mod_cast hpas2
  push_cast at hz_big hz_small
  have hz_diff :
      ((paperBijection n (appendBit (by omega) w true) +
        paperBijection n (appendBit (by omega) w false) : ℕ) : ℤ) =
      ((paperBijection (n - 2) (appendBit (by omega) (bitCompl u) true) +
        paperBijection (n - 2) (appendBit (by omega) (bitCompl u) false) +
        3 * 2 ^ (n - 2) + (n - 3).choose (bitWeight u) +
        (n - 2).choose (bitWeight u) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz_diff

end ExactPrefixIdentities

/-! ### 3. Closed-Form Evaluation of `orderingStrength (hypercubeGraph m) (paperBijection m)` -/

section ClosedFormStrength

private lemma orderingStrength_paperBijection_two :
    (hypercubeGraph 2).orderingStrength (paperBijection 2) = 6 := by
  have hle : (hypercubeGraph 2).orderingStrength (paperBijection 2) ≤ 6 := by
    rw [orderingStrength_le_iff]
    intro u v huv
    revert u v huv
    decide
  have hge : 6 ≤ (hypercubeGraph 2).orderingStrength (paperBijection 2) := by
    have hadj : (hypercubeGraph 2).Adj
        (appendBit (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ false) true)
        (appendBit (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ false) false) :=
      hypercubeGraph_adj_appendBit _ _
    have hadd := add_le_orderingStrength (paperBijection 2) hadj
    have hval : paperBijection 2 (appendBit (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ false) true) +
        paperBijection 2 (appendBit (by omega : 1 ≤ 2) (fun _ : Fin 1 ↦ false) false) = 6 := by
      decide
    omega
  omega

private lemma orderingStrength_le_step_of_head_false {m : ℕ} (hm : 3 ≤ m) {x y : Fin m → Bool}
    (hxy : (hypercubeGraph m).Adj x y)
    (hmax : (hypercubeGraph m).orderingStrength (paperBijection m) =
      paperBijection m x + paperBijection m y)
    (hx0 : x ⟨0, by omega⟩ = false) (hy0 : y ⟨0, by omega⟩ = false) :
    (hypercubeGraph m).orderingStrength (paperBijection m) ≤
      (hypercubeGraph (m - 1)).orderingStrength (paperBijection (m - 1)) +
        2 ^ (m - 1) + (m - 2).choose ((m - 1) / 2) := by
  have hfrom_odd : ∀ {a b : Fin m → Bool}, (hypercubeGraph m).Adj a b → Odd (bitWeight a) →
      (hypercubeGraph m).orderingStrength (paperBijection m) =
        paperBijection m a + paperBijection m b →
      a ⟨0, by omega⟩ = false →
      (hypercubeGraph m).orderingStrength (paperBijection m) ≤
        (hypercubeGraph (m - 1)).orderingStrength (paperBijection (m - 1)) +
          2 ^ (m - 1) + (m - 2).choose ((m - 1) / 2) := by
    intro a b hab ha_odd hmax' ha0
    obtain ⟨w, hw_wt, ha_eq, hb_eq⟩ :=
      eq_appendBit_of_orderingStrength_eq (by omega : 2 ≤ m) hab ha_odd hmax'
    have hw0 : w ⟨0, by omega⟩ = false := by
      have h0 := congrFun ha_eq ⟨0, by omega⟩
      rw [appendBit_cast (by omega : 1 ≤ m) w true ⟨0, by omega⟩] at h0
      exact h0.symm.trans ha0
    let u : Fin (m - 2) → Bool := tailBits (by omega : 1 ≤ m - 1) w
    have hw_prepend : prependBit (by omega : 1 ≤ m - 1) false u = w := by
      simpa only [u, ← hw0] using prependBit_tailBits (by omega : 1 ≤ m - 1) w
    have hu_even : Even (bitWeight u) := by
      have hw_even : Even (bitWeight w) := by
        rw [hw_wt]
        obtain ⟨k, hk⟩ := ha_odd
        exact ⟨k, by omega⟩
      have h := congrArg bitWeight hw_prepend
      rw [bitWeight_prependBit, Bool.toNat_false, zero_add] at h
      rwa [h]
    have hsum := paperBijection_prependBit_false_add hm hu_even
    rw [hw_prepend] at hsum
    have hprev :
        paperBijection (m - 1) (appendBit (by omega) u true) +
          paperBijection (m - 1) (appendBit (by omega) u false) ≤
        (hypercubeGraph (m - 1)).orderingStrength (paperBijection (m - 1)) :=
      add_le_orderingStrength (paperBijection (m - 1)) (hypercubeGraph_adj_appendBit _ u)
    have hch := choose_le_ceil_div_two (m - 2) (bitWeight u)
    have hceil : (m - 2 + 1) / 2 = (m - 1) / 2 := by congr 1; omega
    rw [hceil] at hch
    rw [hmax', ha_eq, hb_eq, hsum]
    omega
  rcases Nat.even_or_odd (bitWeight x) with hx_even | hx_odd
  · have hy_odd : Odd (bitWeight y) := by
      rcases bitWeight_adj_eq_add_or_sub hxy with h | h
      · rw [h] at hx_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hx_even)
      · rw [h]; exact hx_even.add_one
    exact hfrom_odd hxy.symm hy_odd (by rw [hmax, add_comm]) hy0
  · exact hfrom_odd hxy hx_odd hmax hx0

private lemma flip_to_head_false_of_odd {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m)
    {x y : Fin m → Bool} (hxy : (hypercubeGraph m).Adj x y)
    (hmax : (hypercubeGraph m).orderingStrength (paperBijection m) =
      paperBijection m x + paperBijection m y)
    (hx1 : x ⟨0, by omega⟩ = true) (hy1 : y ⟨0, by omega⟩ = true) :
    ∃ x' y' : Fin m → Bool, (hypercubeGraph m).Adj x' y' ∧
      (hypercubeGraph m).orderingStrength (paperBijection m) =
        paperBijection m x' + paperBijection m y' ∧
      x' ⟨0, by omega⟩ = false ∧ y' ⟨0, by omega⟩ = false := by
  rcases Nat.even_or_odd (bitWeight x) with hx_even | hx_odd
  · have hy_odd : Odd (bitWeight y) := by
      rcases bitWeight_adj_eq_add_or_sub hxy with h | h
      · rw [h] at hx_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hx_even)
      · rw [h]; exact hx_even.add_one
    have hx_compl_odd : Odd (bitWeight (bitCompl x)) := by
      have := bitWeight_le x
      rw [bitWeight_bitCompl]
      obtain ⟨a, ha⟩ := hm_odd
      obtain ⟨b, hb⟩ := hx_even
      exact ⟨a - b, by omega⟩
    have hfx : paperBijection m (bitCompl x) + 2 ^ (m - 1) = paperBijection m x := by
      have h := paperBijection_bitCompl_of_odd hm_odd hx_compl_odd
      rwa [bitCompl_bitCompl] at h
    have hfy : paperBijection m y + 2 ^ (m - 1) = paperBijection m (bitCompl y) :=
      paperBijection_bitCompl_of_odd hm_odd hy_odd
    refine ⟨bitCompl y, bitCompl x, hypercubeGraph_adj_bitCompl_iff.mpr hxy.symm, ?_, ?_, ?_⟩
    · omega
    · simp [hy1]
    · simp [hx1]
  · have hy_even : Even (bitWeight y) := (even_bitWeight_of_adj_of_odd hxy hx_odd).1
    have hy_compl_odd : Odd (bitWeight (bitCompl y)) := by
      have := bitWeight_le y
      rw [bitWeight_bitCompl]
      obtain ⟨a, ha⟩ := hm_odd
      obtain ⟨b, hb⟩ := hy_even
      exact ⟨a - b, by omega⟩
    have hfx : paperBijection m x + 2 ^ (m - 1) = paperBijection m (bitCompl x) :=
      paperBijection_bitCompl_of_odd hm_odd hx_odd
    have hfy : paperBijection m (bitCompl y) + 2 ^ (m - 1) = paperBijection m y := by
      have h := paperBijection_bitCompl_of_odd hm_odd hy_compl_odd
      rwa [bitCompl_bitCompl] at h
    refine ⟨bitCompl x, bitCompl y, hypercubeGraph_adj_bitCompl_iff.mpr hxy, ?_, ?_, ?_⟩
    · omega
    · simp [hx1]
    · simp [hy1]

private lemma orderingStrength_le_two_step_of_head_true_true {m : ℕ} (hm : 4 ≤ m)
    {x y : Fin m → Bool} (hxy : (hypercubeGraph m).Adj x y)
    (hmax : (hypercubeGraph m).orderingStrength (paperBijection m) =
      paperBijection m x + paperBijection m y)
    (hx0 : x ⟨0, by omega⟩ = true) (hx1 : x ⟨1, by omega⟩ = true)
    (hy0 : y ⟨0, by omega⟩ = true) (hy1 : y ⟨1, by omega⟩ = true) :
    (hypercubeGraph m).orderingStrength (paperBijection m) ≤
      (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) +
        3 * 2 ^ (m - 2) + (m - 3).choose ((m - 2) / 2) + (m - 2).choose ((m - 1) / 2) := by
  have hfrom_odd : ∀ {a b : Fin m → Bool}, (hypercubeGraph m).Adj a b → Odd (bitWeight a) →
      (hypercubeGraph m).orderingStrength (paperBijection m) =
        paperBijection m a + paperBijection m b →
      a ⟨0, by omega⟩ = true → a ⟨1, by omega⟩ = true →
      (hypercubeGraph m).orderingStrength (paperBijection m) ≤
        (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) +
          3 * 2 ^ (m - 2) + (m - 3).choose ((m - 2) / 2) + (m - 2).choose ((m - 1) / 2) := by
    intro a b hab ha_odd hmax' ha0 ha1
    obtain ⟨w, hw_wt, ha_eq, hb_eq⟩ :=
      eq_appendBit_of_orderingStrength_eq (by omega : 2 ≤ m) hab ha_odd hmax'
    have hw0 : w ⟨0, by omega⟩ = true := by
      have h0 := congrFun ha_eq ⟨0, by omega⟩
      rw [appendBit_cast (by omega : 1 ≤ m) w true ⟨0, by omega⟩] at h0
      exact h0.symm.trans ha0
    have hw1 : w ⟨1, by omega⟩ = true := by
      have h1 := congrFun ha_eq ⟨1, by omega⟩
      rw [appendBit_cast (by omega : 1 ≤ m) w true ⟨1, by omega⟩] at h1
      exact h1.symm.trans ha1
    let v : Fin (m - 2) → Bool := tailBits (by omega : 1 ≤ m - 1) w
    have hv0 : v ⟨0, by omega⟩ = true := by
      simpa only [v, tailBits_def] using hw1
    let u : Fin (m - 3) → Bool := tailBits (by omega : 1 ≤ m - 2) v
    have hv_prepend : prependBit (by omega : 1 ≤ m - 2) true u = v := by
      simpa only [u, ← hv0] using prependBit_tailBits (by omega : 1 ≤ m - 2) v
    have hw_prepend : prependBit (by omega : 1 ≤ m - 1) true
        (prependBit (by omega : 1 ≤ m - 2) true u) = w := by
      rw [hv_prepend]
      simpa only [v, ← hw0] using prependBit_tailBits (by omega : 1 ≤ m - 1) w
    have hu_even : Even (bitWeight u) := by
      have hw_even : Even (bitWeight w) := by
        rw [hw_wt]
        obtain ⟨k, hk⟩ := ha_odd
        exact ⟨k, by omega⟩
      have h := congrArg bitWeight hw_prepend
      rw [bitWeight_prependBit, bitWeight_prependBit, Bool.toNat_true] at h
      have h2 : bitWeight w = bitWeight u + 2 := by omega
      rw [h2] at hw_even
      obtain ⟨k, hk⟩ := hw_even
      exact ⟨k - 1, by omega⟩
    have hsum := paperBijection_prependBit_true_true_add hm hu_even
    rw [hw_prepend] at hsum
    have hprev :
        paperBijection (m - 2) (appendBit (by omega) u true) +
          paperBijection (m - 2) (appendBit (by omega) u false) ≤
        (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) :=
      add_le_orderingStrength (paperBijection (m - 2)) (hypercubeGraph_adj_appendBit _ u)
    have hch1 : (m - 3).choose (bitWeight u) ≤ (m - 3).choose ((m - 2) / 2) := by
      simpa only [show m - 3 + 1 = m - 2 by omega] using
        choose_le_ceil_div_two (m - 3) (bitWeight u)
    have hch2 : (m - 2).choose (bitWeight u + 1) ≤ (m - 2).choose ((m - 1) / 2) := by
      simpa only [show m - 2 + 1 = m - 1 by omega] using
        choose_le_ceil_div_two (m - 2) (bitWeight u + 1)
    rw [hmax', ha_eq, hb_eq, hsum]
    omega
  rcases Nat.even_or_odd (bitWeight x) with hx_even | hx_odd
  · have hy_odd : Odd (bitWeight y) := by
      rcases bitWeight_adj_eq_add_or_sub hxy with h | h
      · rw [h] at hx_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hx_even)
      · rw [h]; exact hx_even.add_one
    exact hfrom_odd hxy.symm hy_odd (by rw [hmax, add_comm]) hy0 hy1
  · exact hfrom_odd hxy hx_odd hmax hx0 hx1

private lemma orderingStrength_le_two_step_of_head_true_false_of_even {m : ℕ} (hm : 4 ≤ m)
    (hm_even : Even m) {x y : Fin m → Bool} (hxy : (hypercubeGraph m).Adj x y)
    (hmax : (hypercubeGraph m).orderingStrength (paperBijection m) =
      paperBijection m x + paperBijection m y)
    (hx0 : x ⟨0, by omega⟩ = true) (hx1 : x ⟨1, by omega⟩ = false)
    (hy0 : y ⟨0, by omega⟩ = true) (hy1 : y ⟨1, by omega⟩ = false) :
    (hypercubeGraph m).orderingStrength (paperBijection m) ≤
      (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) +
        3 * 2 ^ (m - 2) + (m - 3).choose ((m - 2) / 2) + (m - 2).choose ((m - 1) / 2) := by
  have hfrom_odd : ∀ {a b : Fin m → Bool}, (hypercubeGraph m).Adj a b → Odd (bitWeight a) →
      (hypercubeGraph m).orderingStrength (paperBijection m) =
        paperBijection m a + paperBijection m b →
      a ⟨0, by omega⟩ = true → a ⟨1, by omega⟩ = false →
      (hypercubeGraph m).orderingStrength (paperBijection m) ≤
        (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) +
          3 * 2 ^ (m - 2) + (m - 3).choose ((m - 2) / 2) + (m - 2).choose ((m - 1) / 2) := by
    intro a b hab ha_odd hmax' ha0 ha1
    obtain ⟨w, hw_wt, ha_eq, hb_eq⟩ :=
      eq_appendBit_of_orderingStrength_eq (by omega : 2 ≤ m) hab ha_odd hmax'
    have hw0 : w ⟨0, by omega⟩ = true := by
      have h0 := congrFun ha_eq ⟨0, by omega⟩
      rw [appendBit_cast (by omega : 1 ≤ m) w true ⟨0, by omega⟩] at h0
      exact h0.symm.trans ha0
    have hw1 : w ⟨1, by omega⟩ = false := by
      have h1 := congrFun ha_eq ⟨1, by omega⟩
      rw [appendBit_cast (by omega : 1 ≤ m) w true ⟨1, by omega⟩] at h1
      exact h1.symm.trans ha1
    let v : Fin (m - 2) → Bool := tailBits (by omega : 1 ≤ m - 1) w
    have hv0 : v ⟨0, by omega⟩ = false := by
      simpa only [v, tailBits_def] using hw1
    let u : Fin (m - 3) → Bool := tailBits (by omega : 1 ≤ m - 2) v
    have hv_prepend : prependBit (by omega : 1 ≤ m - 2) false u = v := by
      simpa only [u, ← hv0] using prependBit_tailBits (by omega : 1 ≤ m - 2) v
    have hw_prepend : prependBit (by omega : 1 ≤ m - 1) true
        (prependBit (by omega : 1 ≤ m - 2) false u) = w := by
      rw [hv_prepend]
      simpa only [v, ← hw0] using prependBit_tailBits (by omega : 1 ≤ m - 1) w
    have hu_odd : Odd (bitWeight u) := by
      have hw_even : Even (bitWeight w) := by
        rw [hw_wt]
        obtain ⟨k, hk⟩ := ha_odd
        exact ⟨k, by omega⟩
      have h := congrArg bitWeight hw_prepend
      rw [bitWeight_prependBit, bitWeight_prependBit, Bool.toNat_true, Bool.toNat_false] at h
      have h1 : bitWeight w = bitWeight u + 1 := by omega
      rw [h1] at hw_even
      obtain ⟨k, hk⟩ := hw_even
      exact ⟨k - 1, by omega⟩
    have hsum := paperBijection_prependBit_true_false_add_bitCompl hm hm_even hu_odd
    rw [hw_prepend] at hsum
    have hprev :
        paperBijection (m - 2) (appendBit (by omega) (bitCompl u) true) +
          paperBijection (m - 2) (appendBit (by omega) (bitCompl u) false) ≤
        (hypercubeGraph (m - 2)).orderingStrength (paperBijection (m - 2)) :=
      add_le_orderingStrength (paperBijection (m - 2))
        (hypercubeGraph_adj_appendBit _ (bitCompl u))
    have hch1 : (m - 3).choose (bitWeight u) ≤ (m - 3).choose ((m - 2) / 2) := by
      simpa only [show m - 3 + 1 = m - 2 by omega] using
        choose_le_ceil_div_two (m - 3) (bitWeight u)
    have hch2 : (m - 2).choose (bitWeight u) ≤ (m - 2).choose ((m - 1) / 2) := by
      simpa only [show m - 2 + 1 = m - 1 by omega] using
        choose_le_ceil_div_two (m - 2) (bitWeight u)
    rw [hmax', ha_eq, hb_eq, hsum]
    omega
  rcases Nat.even_or_odd (bitWeight x) with hx_even | hx_odd
  · have hy_odd : Odd (bitWeight y) := by
      rcases bitWeight_adj_eq_add_or_sub hxy with h | h
      · rw [h] at hx_even
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hx_even)
      · rw [h]; exact hx_even.add_one
    exact hfrom_odd hxy.symm hy_odd (by rw [hmax, add_comm]) hy0 hy1
  · exact hfrom_odd hxy hx_odd hmax hx0 hx1

private def lowerWitness : (m : ℕ) → Fin (m - 1) → Bool
  | 0 => fun _ ↦ false
  | 1 => fun _ ↦ false
  | 2 => fun _ ↦ false
  | 3 => fun _ ↦ false
  | m + 4 =>
    if (m + 4) % 4 = 0 then
      prependBit (by omega) true (prependBit (by omega) false (bitCompl (lowerWitness (m + 2))))
    else
      prependBit (by omega) false (lowerWitness (m + 3))

private lemma lowerWitness_add_four (m : ℕ) :
    lowerWitness (m + 4) =
      if (m + 4) % 4 = 0 then
        prependBit (by omega) true (prependBit (by omega) false (bitCompl (lowerWitness (m + 2))))
      else
        prependBit (by omega) false (lowerWitness (m + 3)) := rfl

private lemma bitWeight_lowerWitness : ∀ m : ℕ, 2 ≤ m → bitWeight (lowerWitness m) = 2 * (m / 4)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by simp [lowerWitness]
  | 3, _ => by simp [lowerWitness]
  | m + 4, _ => by
    have ih1 := bitWeight_lowerWitness (m + 3) (by omega)
    have ih2 := bitWeight_lowerWitness (m + 2) (by omega)
    rw [lowerWitness_add_four]
    split_ifs with hmod
    · rw [bitWeight_prependBit, bitWeight_prependBit, bitWeight_bitCompl, Bool.toNat_true,
        Bool.toNat_false]
      have ih2' : bitWeight (lowerWitness (m + 2)) = 2 * ((m + 2) / 4) := ih2
      rw [ih2']
      omega
    · rw [bitWeight_prependBit, Bool.toNat_false, zero_add, ih1]
      omega

private lemma lowerWitness_spec : ∀ (m : ℕ) (hm : 2 ≤ m),
    paperBijection m (appendBit (by omega) (lowerWitness m) true) +
      paperBijection m (appendBit (by omega) (lowerWitness m) false) = paperUpper m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    have hval : paperBijection 2 (appendBit (by omega : 1 ≤ 2) (lowerWitness 2) true) +
        paperBijection 2 (appendBit (by omega : 1 ≤ 2) (lowerWitness 2) false) = 6 := by
      decide
    simpa [paperUpper_two] using hval
  | 3, _ => by
    have hval : paperBijection 3 (appendBit (by omega : 1 ≤ 3) (lowerWitness 3) true) +
        paperBijection 3 (appendBit (by omega : 1 ≤ 3) (lowerWitness 3) false) = 11 := by
      decide
    simpa [paperUpper_three] using hval
  | m + 4, _ => by
    have ih1 := lowerWitness_spec (m + 3) (by omega)
    have ih2 := lowerWitness_spec (m + 2) (by omega)
    have hwt1 := bitWeight_lowerWitness (m + 3) (by omega)
    have hwt2 := bitWeight_lowerWitness (m + 2) (by omega)
    have hev1 : Even (bitWeight (lowerWitness (m + 3))) := by
      rw [hwt1]; exact ⟨(m + 3) / 4, by ring⟩
    by_cases hmod : (m + 4) % 4 = 0
    · have hlw : lowerWitness (m + 4) =
          prependBit (by omega) true
            (prependBit (by omega) false (bitCompl (lowerWitness (m + 2)))) := by
        rw [lowerWitness_add_four]
        split_ifs
        rfl
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hm_even : Even (m + 4) := ⟨2 * k, by omega⟩
      have hcu_odd : Odd (bitWeight (bitCompl (lowerWitness (m + 2)))) := by
        rw [bitWeight_bitCompl, hwt2]
        refine ⟨k - 1, by omega⟩
      have hdiff := paperBijection_prependBit_true_false_add_bitCompl (n := m + 4) (by omega)
        hm_even hcu_odd
      rw [bitCompl_bitCompl] at hdiff
      have hwt_cu : bitWeight (bitCompl (lowerWitness (m + 2))) = (m + 2) / 2 := by
        rw [bitWeight_bitCompl, hwt2]
        omega
      have hstep := paperUpper_two_step (m := m + 4) (by omega)
      have hsub1 : m + 4 - 3 = m + 1 := by omega
      have hsub2 : m + 4 - 2 = m + 2 := by omega
      have hdiv1 : (m + 4 - 2) / 2 = (m + 2) / 2 := by omega
      have hdiv2 : (m + 4 - 1) / 2 = (m + 2) / 2 := by omega
      have ih2' :
          paperBijection (m + 4 - 2) (appendBit (by omega) (lowerWitness (m + 2)) true) +
            paperBijection (m + 4 - 2) (appendBit (by omega) (lowerWitness (m + 2)) false) =
          paperUpper (m + 4 - 2) := ih2
      rw [hwt_cu] at hdiff
      rw [hlw, hdiff, ih2', hstep, hsub1, hsub2, hdiv2]
    · have hlw : lowerWitness (m + 4) = prependBit (by omega) false (lowerWitness (m + 3)) := by
        rw [lowerWitness_add_four]
        split_ifs
        rfl
      have hdiff := paperBijection_prependBit_false_add (n := m + 4) (by omega) hev1
      have hstep := paperUpper_step (m := m + 4) (by omega)
      have hsub1 : m + 4 - 1 = m + 3 := by omega
      have hwt_eq : (m + 4 - 2).choose (bitWeight (lowerWitness (m + 3))) =
          (m + 4 - 2).choose ((m + 3) / 2) := by
        rw [hwt1]
        have hlen : m + 4 - 2 = m + 2 := by omega
        rw [hlen]
        by_cases h1 : (m + 4) % 4 = 1
        · rw [show 2 * ((m + 3) / 4) = (m + 3) / 2 by omega]
        · rw [show 2 * ((m + 3) / 4) = (m + 2) - (m + 3) / 2 by omega,
            Nat.choose_symm (by omega : (m + 3) / 2 ≤ m + 2)]
      have ih1' :
          paperBijection (m + 4 - 1) (appendBit (by omega) (lowerWitness (m + 3)) true) +
            paperBijection (m + 4 - 1) (appendBit (by omega) (lowerWitness (m + 3)) false) =
          paperUpper (m + 4 - 1) := ih1
      rw [hlw, hdiff, ih1', hstep, hsub1, hwt_eq]

private lemma orderingStrength_le_paperUpper : ∀ m : ℕ, 2 ≤ m →
    (hypercubeGraph m).orderingStrength (paperBijection m) ≤ paperUpper m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by rw [orderingStrength_paperBijection_two, paperUpper_two]
  | 3, _ => by rw [orderingStrength_hypercubeGraph_paperBijection_three, paperUpper_three]
  | m + 4, _ => by
    have ih1 := orderingStrength_le_paperUpper (m + 3) (by omega)
    have ih2 := orderingStrength_le_paperUpper (m + 2) (by omega)
    obtain ⟨x, y, hxy, hmax, hx_odd, _, _⟩ :=
      exists_adj_orderingStrength_paperBijection_eq_odd (by omega : 1 ≤ m + 4)
    obtain ⟨w, _, hx_eq, hy_eq⟩ :=
      eq_appendBit_of_orderingStrength_eq (by omega : 2 ≤ m + 4) hxy hx_odd hmax
    have hx0_eq_y0 : x ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by
      rw [hx_eq, hy_eq, appendBit_cast (by omega : 1 ≤ m + 4) w true ⟨0, by omega⟩,
        appendBit_cast (by omega : 1 ≤ m + 4) w false ⟨0, by omega⟩]
    have hx1_eq_y1 : x ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by
      rw [hx_eq, hy_eq, appendBit_cast (by omega : 1 ≤ m + 4) w true ⟨1, by omega⟩,
        appendBit_cast (by omega : 1 ≤ m + 4) w false ⟨1, by omega⟩]
    have hsub1 : m + 4 - 1 = m + 3 := by omega
    have hsub2 : m + 4 - 2 = m + 2 := by omega
    have hsub3 : m + 4 - 3 = m + 1 := by omega
    cases hx0 : x ⟨0, by omega⟩ with
    | false =>
      have hy0 : y ⟨0, by omega⟩ = false := hx0_eq_y0.symm.trans hx0
      have h1 := orderingStrength_le_step_of_head_false (by omega : 3 ≤ m + 4) hxy hmax hx0 hy0
      have hstep := paperUpper_step (m := m + 4) (by omega)
      rw [hsub1, hsub2] at h1 hstep
      omega
    | true =>
      have hy0 : y ⟨0, by omega⟩ = true := hx0_eq_y0.symm.trans hx0
      rcases Nat.even_or_odd (m + 4) with hm_even | hm_odd
      · cases hx1 : x ⟨1, by omega⟩ with
        | true =>
          have hy1 : y ⟨1, by omega⟩ = true := hx1_eq_y1.symm.trans hx1
          have h2 := orderingStrength_le_two_step_of_head_true_true (by omega : 4 ≤ m + 4)
            hxy hmax hx0 hx1 hy0 hy1
          have hstep := paperUpper_two_step (m := m + 4) (by omega)
          rw [hsub2, hsub3, hsub1] at h2 hstep
          omega
        | false =>
          have hy1 : y ⟨1, by omega⟩ = false := hx1_eq_y1.symm.trans hx1
          have h2 := orderingStrength_le_two_step_of_head_true_false_of_even (by omega : 4 ≤ m + 4)
            hm_even hxy hmax hx0 hx1 hy0 hy1
          have hstep := paperUpper_two_step (m := m + 4) (by omega)
          rw [hsub2, hsub3, hsub1] at h2 hstep
          omega
      · obtain ⟨x', y', hxy', hmax', hx'0, hy'0⟩ :=
          flip_to_head_false_of_odd (by omega : 3 ≤ m + 4) hm_odd hxy hmax hx0 hy0
        have h1 := orderingStrength_le_step_of_head_false
          (by omega : 3 ≤ m + 4) hxy' hmax' hx'0 hy'0
        have hstep := paperUpper_step (m := m + 4) (by omega)
        rw [hsub1, hsub2] at h1 hstep
        omega

/-- Exact closed-form evaluation of the ordering strength of `paperBijection m` on `Q_m` for every
`m ≥ 2`. -/
theorem orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper {m : ℕ} (hm : 2 ≤ m) :
    (hypercubeGraph m).orderingStrength (paperBijection m) = paperUpper m := by
  refine le_antisymm (orderingStrength_le_paperUpper m hm) ?_
  rw [← lowerWitness_spec m hm]
  exact add_le_orderingStrength (paperBijection m)
    (hypercubeGraph_adj_appendBit _ (lowerWitness m))

/-- Exact one-step recurrence for `orderingStrength (hypercubeGraph m) (paperBijection m)` when
`m ≥ 3`. -/
theorem orderingStrength_hypercubeGraph_paperBijection_step {m : ℕ} (hm : 3 ≤ m) :
    (hypercubeGraph m).orderingStrength (paperBijection m) =
      (hypercubeGraph (m - 1)).orderingStrength (paperBijection (m - 1)) +
        2 ^ (m - 1) + (m - 2).choose ((m - 1) / 2) := by
  rw [orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ m),
    orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ m - 1)]
  exact paperUpper_step hm

end ClosedFormStrength

/-! ### 4. Prefix Case Theorems and Recurrence Corollary -/

section MainTheorems

/-- For `n ≥ 5`, if an adjacent pair `(x, y)` achieves
`(hypercubeGraph n).orderingStrength (paperBijection n)` and both `x` and `y` begin with `0`
(`false`), then the two-step recurrence upper bound holds. -/
theorem orderingStrength_le_of_head_false {n : ℕ} (hn : 5 ≤ n) {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y)
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y)
    (hx0 : x ⟨0, by omega⟩ = false) (hy0 : y ⟨0, by omega⟩ = false) :
    (hypercubeGraph n).orderingStrength (paperBijection n) ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) := by
  have h1 := orderingStrength_le_step_of_head_false (by omega : 3 ≤ n) hxy hmax hx0 hy0
  have hprev := orderingStrength_hypercubeGraph_paperBijection_step (m := n - 1) (by omega)
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hsub1, hsub2] at hprev
  omega

/-- For odd `n ≥ 5`, if an adjacent pair `(x, y)` achieves
`(hypercubeGraph n).orderingStrength (paperBijection n)` and both `x` and `y` begin with `1`
(`true`), then the two-step recurrence upper bound holds. -/
theorem orderingStrength_le_of_head_true_of_odd {n : ℕ} (hn : 5 ≤ n) (hn_odd : Odd n)
    {x y : Fin n → Bool} (hxy : (hypercubeGraph n).Adj x y)
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y)
    (hx1 : x ⟨0, by omega⟩ = true) (hy1 : y ⟨0, by omega⟩ = true) :
    (hypercubeGraph n).orderingStrength (paperBijection n) ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) := by
  obtain ⟨x', y', hxy', hmax', hx'0, hy'0⟩ :=
    flip_to_head_false_of_odd (by omega : 3 ≤ n) hn_odd hxy hmax hx1 hy1
  exact orderingStrength_le_of_head_false hn hxy' hmax' hx'0 hy'0

/-- For `n ≥ 5`, if an adjacent pair `(x, y)` achieves
`(hypercubeGraph n).orderingStrength (paperBijection n)` and both `x` and `y` begin with `11`
(`true, true`), then the two-step recurrence upper bound holds (regardless of the parity of `n`). -/
theorem orderingStrength_le_of_head_true_true {n : ℕ} (hn : 5 ≤ n) {x y : Fin n → Bool}
    (hxy : (hypercubeGraph n).Adj x y)
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y)
    (hx0 : x ⟨0, by omega⟩ = true) (hx1 : x ⟨1, by omega⟩ = true)
    (hy0 : y ⟨0, by omega⟩ = true) (hy1 : y ⟨1, by omega⟩ = true) :
    (hypercubeGraph n).orderingStrength (paperBijection n) ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) :=
  orderingStrength_le_two_step_of_head_true_true (by omega : 4 ≤ n) hxy hmax hx0 hx1 hy0 hy1

/-- For even `n ≥ 5`, if an adjacent pair `(x, y)` achieves
`(hypercubeGraph n).orderingStrength (paperBijection n)` and both `x` and `y` begin with `10`
(`true, false`), then the two-step recurrence upper bound holds. -/
theorem orderingStrength_le_of_head_true_false_of_even {n : ℕ} (hn : 5 ≤ n) (hn_even : Even n)
    {x y : Fin n → Bool} (hxy : (hypercubeGraph n).Adj x y)
    (hmax : (hypercubeGraph n).orderingStrength (paperBijection n) =
      paperBijection n x + paperBijection n y)
    (hx0 : x ⟨0, by omega⟩ = true) (hx1 : x ⟨1, by omega⟩ = false)
    (hy0 : y ⟨0, by omega⟩ = true) (hy1 : y ⟨1, by omega⟩ = false) :
    (hypercubeGraph n).orderingStrength (paperBijection n) ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) :=
  orderingStrength_le_two_step_of_head_true_false_of_even (by omega : 4 ≤ n) hn_even
    hxy hmax hx0 hx1 hy0 hy1

private lemma orderingStrength_hypercubeGraph_paperBijection_le_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (hypercubeGraph n).orderingStrength (paperBijection n) ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) := by
  obtain ⟨x, y, hxy, hmax, hx_odd, _, _⟩ :=
    exists_adj_orderingStrength_paperBijection_eq_odd (by omega : 1 ≤ n)
  obtain ⟨w, _, hx_eq, hy_eq⟩ :=
    eq_appendBit_of_orderingStrength_eq (by omega : 2 ≤ n) hxy hx_odd hmax
  have hx0_eq : x ⟨0, by omega⟩ = y ⟨0, by omega⟩ := by
    rw [hx_eq, hy_eq, appendBit_cast (by omega : 1 ≤ n) w true ⟨0, by omega⟩,
      appendBit_cast (by omega : 1 ≤ n) w false ⟨0, by omega⟩]
  have hx1_eq : x ⟨1, by omega⟩ = y ⟨1, by omega⟩ := by
    rw [hx_eq, hy_eq, appendBit_cast (by omega : 1 ≤ n) w true ⟨1, by omega⟩,
      appendBit_cast (by omega : 1 ≤ n) w false ⟨1, by omega⟩]
  cases hx0 : x ⟨0, by omega⟩ with
  | false =>
    exact orderingStrength_le_of_head_false hn hxy hmax hx0 (hx0_eq.symm.trans hx0)
  | true =>
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · cases hx1 : x ⟨1, by omega⟩ with
      | true =>
        exact orderingStrength_le_of_head_true_true hn hxy hmax hx0 hx1
          (hx0_eq.symm.trans hx0) (hx1_eq.symm.trans hx1)
      | false =>
        exact orderingStrength_le_of_head_true_false_of_even hn hn_even hxy hmax hx0 hx1
          (hx0_eq.symm.trans hx0) (hx1_eq.symm.trans hx1)
    · exact orderingStrength_le_of_head_true_of_odd hn hn_odd hxy hmax hx0
        (hx0_eq.symm.trans hx0)

/-- Main two-step recurrence upper bound on hypercube strength for all `n ≥ 5`:
$\mathrm{str}(Q_n) \le \mathrm{str}_f(Q_{n-2}) + 3 \cdot 2^{n-2} +
\binom{n-3}{\lfloor (n-2)/2 \rfloor} + \binom{n-2}{\lfloor (n-1)/2 \rfloor}$. -/
theorem strength_hypercubeGraph_le_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (hypercubeGraph n).strength ≤
      (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
        3 * 2 ^ (n - 2) + (n - 3).choose ((n - 2) / 2) + (n - 2).choose ((n - 1) / 2) :=
  ((hypercubeGraph n).strength_le_orderingStrength (isVertexOrdering_paperBijection n)).trans
    (orderingStrength_hypercubeGraph_paperBijection_le_recurrence hn)

/-- Ceiling-form two-step recurrence upper bound on hypercube strength for all `n ≥ 5`,
matching Introduction line 46 and Corollary 2.9 verbatim:
$\mathrm{str}(Q_n) \le \mathrm{str}_f(Q_{n-2}) + 3 \cdot 2^{n-2} +
\binom{n-3}{\lceil (n-3)/2 \rceil} + \binom{n-2}{\lceil (n-2)/2 \rceil}$. -/
theorem strength_hypercubeGraph_le_recurrence_ceil {n : ℕ} (hn : 5 ≤ n) :
    (hypercubeGraph n).strength ≤ (hypercubeGraph n).orderingStrength (paperBijection n) ∧
      (hypercubeGraph n).orderingStrength (paperBijection n) ≤
        (hypercubeGraph (n - 2)).orderingStrength (paperBijection (n - 2)) +
          3 * 2 ^ (n - 2) +
          (n - 3).choose ⌈((n : ℝ) - 3) / 2⌉₊ +
          (n - 2).choose ⌈((n : ℝ) - 2) / 2⌉₊ := by
  refine ⟨(hypercubeGraph n).strength_le_orderingStrength (isVertexOrdering_paperBijection n), ?_⟩
  rw [choose_nat_ceil_sub_three_eq (by omega : 3 ≤ n),
    choose_nat_ceil_sub_two_eq (by omega : 2 ≤ n)]
  exact orderingStrength_hypercubeGraph_paperBijection_le_recurrence hn

/-- Non-vacuity witnesses for the case-split hypotheses in Section 2.2:
- For `n = 5` (odd), there exist maximizing adjacent pairs starting with `0` (`false`, `thm:both0`)
  and starting with `1` (`true`, `thm:both1odd`).
- For `n = 8` (even), there exists a maximizing adjacent pair starting with `10` (`true, false`,
  `thm:both10even`). -/
theorem recurrence_hypotheses_witnesses :
    (∃ x y : Fin 5 → Bool, (hypercubeGraph 5).Adj x y ∧
      (hypercubeGraph 5).orderingStrength (paperBijection 5) =
        paperBijection 5 x + paperBijection 5 y ∧
      x ⟨0, by omega⟩ = false ∧ y ⟨0, by omega⟩ = false) ∧
    (∃ x' y' : Fin 5 → Bool, (hypercubeGraph 5).Adj x' y' ∧
      (hypercubeGraph 5).orderingStrength (paperBijection 5) =
        paperBijection 5 x' + paperBijection 5 y' ∧
      x' ⟨0, by omega⟩ = true ∧ y' ⟨0, by omega⟩ = true) ∧
    (∃ x y : Fin 8 → Bool, (hypercubeGraph 8).Adj x y ∧
      (hypercubeGraph 8).orderingStrength (paperBijection 8) =
        paperBijection 8 x + paperBijection 8 y ∧
      x ⟨0, by omega⟩ = true ∧ x ⟨1, by omega⟩ = false ∧
      y ⟨0, by omega⟩ = true ∧ y ⟨1, by omega⟩ = false) := by
  let x₅ : Fin 5 → Bool := appendBit (by omega : 1 ≤ 5) (lowerWitness 5) true
  let y₅ : Fin 5 → Bool := appendBit (by omega : 1 ≤ 5) (lowerWitness 5) false
  have hx₅y₅ : (hypercubeGraph 5).Adj x₅ y₅ := hypercubeGraph_adj_appendBit _ (lowerWitness 5)
  have hmax₅ : (hypercubeGraph 5).orderingStrength (paperBijection 5) =
      paperBijection 5 x₅ + paperBijection 5 y₅ := by
    rw [orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ 5),
      ← lowerWitness_spec 5 (by omega : 2 ≤ 5)]
  have hx₅_0 : x₅ ⟨0, by omega⟩ = false := by decide
  have hy₅_0 : y₅ ⟨0, by omega⟩ = false := by decide
  have hx₅_odd : Odd (bitWeight x₅) := by decide
  have hfx₅ : paperBijection 5 x₅ + 2 ^ 4 = paperBijection 5 (bitCompl x₅) :=
    paperBijection_bitCompl_of_odd ⟨2, rfl⟩ hx₅_odd
  have hfy₅ : paperBijection 5 (bitCompl y₅) + 2 ^ 4 = paperBijection 5 y₅ := by
    have h := paperBijection_bitCompl_of_odd ⟨2, rfl⟩
      (show Odd (bitWeight (bitCompl y₅)) by decide)
    rwa [bitCompl_bitCompl] at h
  let x₈ : Fin 8 → Bool := appendBit (by omega : 1 ≤ 8) (lowerWitness 8) true
  let y₈ : Fin 8 → Bool := appendBit (by omega : 1 ≤ 8) (lowerWitness 8) false
  have hx₈y₈ : (hypercubeGraph 8).Adj x₈ y₈ := hypercubeGraph_adj_appendBit _ (lowerWitness 8)
  have hmax₈ : (hypercubeGraph 8).orderingStrength (paperBijection 8) =
      paperBijection 8 x₈ + paperBijection 8 y₈ := by
    rw [orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ 8),
      ← lowerWitness_spec 8 (by omega : 2 ≤ 8)]
  refine ⟨⟨x₅, y₅, hx₅y₅, hmax₅, hx₅_0, hy₅_0⟩,
    ⟨bitCompl x₅, bitCompl y₅, hypercubeGraph_adj_bitCompl_iff.mpr hx₅y₅, by omega,
      by decide, by decide⟩,
    ⟨x₈, y₈, hx₈y₈, hmax₈, by decide, by decide, by decide, by decide⟩⟩

end MainTheorems

end Papers.arxiv_2507_21908
