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
public import Papers.arxiv_2507_00495.GreedyFibonacci
public import Papers.arxiv_2507_00495.GreedyLucas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Frobenius Number and Genus of Generalized Fibonacci Subsequence Semigroups

This module formalizes the Frobenius-number and genus formulas from Subsection 3.4 of Shaikh and
Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II*
(`arXiv:2507.00495v1`), under standard Lean axioms.

We derive the general Frobenius number and genus formulas for `genFibSubseqSemigroup a b n d` from
Selmer's Apéry-set identities and the strict monotonicity of `subseqAperyElem`, specialize the
Frobenius number to the even-stepped Fibonacci (`V_n = F_n`) and Lucas (`V_n = L_n`) subsequences
with exact signed `ℤ` formulas, sharp domain equivalences, unconditional `d = 2` corollaries, and
concrete counterexamples under all standing assumptions in each excluded regime, and verify concrete
numerical benchmark examples.

## Main declarations

- `Papers.arxiv_2507_00495.numericalFrobenius_genFibSubseqSemigroup`,
  `Papers.arxiv_2507_00495.frobeniusNumber_genFibSubseqSemigroup`: general Frobenius number
  `F(S) = s(V_n - 1) - V_n`.
- `Papers.arxiv_2507_00495.two_mul_mul_numericalGenus_genFibSubseqSemigroup`,
  `Papers.arxiv_2507_00495.numericalGenus_genFibSubseqSemigroup`: general genus formula
  `g(S) = (∑_{x=1}^{V_n - 1} s(x)) / V_n - (V_n - 1) / 2`.
- `Papers.arxiv_2507_00495.numericalFrobenius_fibSubseq_int`,
  `Papers.arxiv_2507_00495.numericalFrobenius_fibSubseq`,
  `Papers.arxiv_2507_00495.frobeniusNumber_fibSubseq`,
  `Papers.arxiv_2507_00495.numericalFrobenius_fibSubseq_d_two`,
  `Papers.arxiv_2507_00495.numericalFrobenius_fibSubseq_eq_iff`: exact signed formula,
  valid-domain evaluation, `d = 2` specialization, and sharp equivalence for the Fibonacci
  subsequence Frobenius number.
- `Papers.arxiv_2507_00495.numericalFrobenius_lucasSubseq_int`,
  `Papers.arxiv_2507_00495.numericalFrobenius_lucasSubseq`,
  `Papers.arxiv_2507_00495.frobeniusNumber_lucasSubseq`,
  `Papers.arxiv_2507_00495.numericalFrobenius_lucasSubseq_d_two`,
  `Papers.arxiv_2507_00495.numericalFrobenius_lucasSubseq_eq_iff`: exact signed formula,
  valid-domain evaluation, `d = 2` specialization, and sharp equivalence for the Lucas subsequence
  Frobenius number.
- `Papers.arxiv_2507_00495.not_eq_d_of_three_le_coprime_fib`,
  `Papers.arxiv_2507_00495.frob_special_part_i_counterexample_even_lt_two_d`,
  `Papers.arxiv_2507_00495.frob_special_part_i_counterexample_even_lt_d`,
  `Papers.arxiv_2507_00495.frob_special_part_i_counterexample_odd_lt_d_sub_one`,
  `Papers.arxiv_2507_00495.frob_special_part_ii_counterexample_eq_d`,
  `Papers.arxiv_2507_00495.frob_special_part_ii_counterexample_lt_d`,
  `Papers.arxiv_2507_00495.frob_special_part_ii_counterexample_odd_lt_two_d`: standing-assumption
  counterexamples in the excluded boundary regimes.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`), Subsection 3.4
(`\label{spcases_subsection}`, lines 1063–1090):

- `\label{Frob_gen}`(i) — `numericalFrobenius_genFibSubseqSemigroup`,
  `frobeniusNumber_genFibSubseqSemigroup`.
- `\label{Frob_gen}`(ii) — `two_mul_mul_numericalGenus_genFibSubseqSemigroup`,
  `numericalGenus_genFibSubseqSemigroup`.
- `\label{Frob_special}`(i) — `numericalFrobenius_fibSubseq_int`, `numericalFrobenius_fibSubseq`,
  `frobeniusNumber_fibSubseq`, `numericalFrobenius_fibSubseq_d_two`,
  `numericalFrobenius_fibSubseq_eq_iff`.
- `\label{Frob_special}`(ii) — `numericalFrobenius_lucasSubseq_int`,
  `numericalFrobenius_lucasSubseq`, `frobeniusNumber_lucasSubseq`,
  `numericalFrobenius_lucasSubseq_d_two`, `numericalFrobenius_lucasSubseq_eq_iff`.

## Formalization Notes

* In `Ryan.tex` (`arXiv:2507.00495v1`, Corollary
  `\ref{Frob_special}`(i)–(ii), lines 1078–1086), the hypotheses `n ≥ 3` for
  `S_1 = ⟨F_n, F_{n+d}, F_{n+2d}, ...⟩` and `n ≥ 4` for `S_2 = ⟨L_n, L_{n+d}, L_{n+2d}, ...⟩`
  carry over from the `d = 2` case (`numericalFrobenius_fibSubseq_d_two`,
  `numericalFrobenius_lucasSubseq_d_two`) and do not suffice for general even `d ≥ 4`, even under
  all standing assumptions (`gcd(F_n, F_d) = 1` respectively `gcd(L_n, F_d) = 1`, `d` even):
  - For `S_1` (`n ≥ 3`, `gcd(F_n, F_d) = 1`, `d ≥ 2` even), `F(S_1) = F_d F_{2n} - F_{n+d}` holds
    if and only if `2 * d ≤ n ∨ (d ≤ n ∧ Odd n) ∨ n + 1 = d`
    (`numericalFrobenius_fibSubseq_eq_iff`). Under `n ≥ 3` and `gcd(F_n, F_d) = 1`, `n = d` cannot
    occur (`not_eq_d_of_three_le_coprime_fib`), and the remaining three excluded regimes all admit
    standing-assumption counterexamples: `(n, d) = (8, 6)` (`F(S_1) = 7498 ≠ 7519`),
    `(n, d) = (4, 6)` (`F(S_1) = 107 ≠ 113`), and `(n, d) = (5, 8)` (`F(S_1) = 927 ≠ 922`).
  - For `S_2` (`n ≥ 4`, `gcd(L_n, F_d) = 1`, `d ≥ 2` even),
    `F(S_2) = F_d (L_{2n+1} + L_{2n-1}) - L_{n+d}` holds if and only if
    `2 * d ≤ n ∨ (d < n ∧ Even n)` (`numericalFrobenius_lucasSubseq_eq_iff`), with
    standing-assumption counterexamples in all three excluded regimes: `(n, d) = (4, 4)`
    (`F(S_2) = 275 ≠ 268`), `(n, d) = (5, 6)`, and `(n, d) = (5, 4)`.
-/

public section

namespace Papers.arxiv_2507_00495

section Helpers

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp only [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma ico_split_union {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega

private lemma ico_disjoint (a b c : ℕ) : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
  rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega

end Helpers

section FrobeniusAndGenus

/-- **Frobenius number of generalized Fibonacci subsequence semigroups**:
`F(S) = s(V_n - 1) - V_n` in `ℤ` (including `F(⊤) = -1` when `V_n = 1`). -/
theorem numericalFrobenius_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    (genFibSubseqSemigroup a b n d).numericalFrobenius =
      (subseqAperyElem a b n d (genFib a b n - 1) : ℤ) - genFib a b n := by
  have hS := isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd
  have hVn_mem : genFib a b n ∈ genFibSubseqSemigroup a b n d := by
    simpa using genFib_add_mul_mem_genFibSubseqSemigroup a b n d 0
  have hVn_pos : 0 < genFib a b n := genFib_pos ha hb hn
  rw [apery_frobenius_eq hS hVn_mem hVn_pos]
  have hfin : ((hS.finite_aperySet (genFib a b n)).toFinset.max'
      ⟨0, by simp [AddSubmonoid.zero_mem_aperySet _ hVn_pos]⟩) =
      subseqAperyElem a b n d (genFib a b n - 1) := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      rw [toFinset_aperySet_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hx
      exact (subseqAperyElem_strictMono ha hb hn hd hd_even).monotone (by omega)
    · refine Finset.le_max' _ _ ?_
      rw [toFinset_aperySet_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  rw [hfin]

/-- `FrobeniusNumber` form of `numericalFrobenius_genFibSubseqSemigroup` when `1 < V_n`. -/
theorem frobeniusNumber_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) (hVn : 1 < genFib a b n) :
    FrobeniusNumber (subseqAperyElem a b n d (genFib a b n - 1) - genFib a b n)
      (Set.range fun k : ℕ ↦ genFib a b (n + k * d)) := by
  have hS := isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd
  have hmult := numericalMultiplicity_genFibSubseqSemigroup ha hb hn hd hab hnd
  have hne : genFibSubseqSemigroup a b n d ≠ ⊤ := by
    intro htop
    rw [htop, AddSubmonoid.numericalMultiplicity_top] at hmult
    omega
  have hfn := AddSubmonoid.frobeniusNumber_numericalFrobenius
    (s := Set.range fun k : ℕ ↦ genFib a b (n + k * d))
    (by rwa [← genFibSubseqSemigroup_def]) (by rwa [← genFibSubseqSemigroup_def])
  have hV_le : genFib a b n ≤ subseqAperyElem a b n d (genFib a b n - 1) := by
    have h1 : genFib a b n < genFib a b (n + d) := genFib_lt_add_even ha hb hn hd
    have h2 : genFib a b (n + d) = subseqAperyElem a b n d 1 := (subseqAperyElem_one hd).symm
    have h3 : subseqAperyElem a b n d 1 ≤ subseqAperyElem a b n d (genFib a b n - 1) :=
      (subseqAperyElem_strictMono ha hb hn hd hd_even).monotone (by omega)
    omega
  have htoNat : (genFibSubseqSemigroup a b n d).numericalFrobenius.toNat =
      subseqAperyElem a b n d (genFib a b n - 1) - genFib a b n := by
    rw [numericalFrobenius_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd]
    omega
  rw [← genFibSubseqSemigroup_def, htoNat] at hfn
  exact hfn

/-- Natural-number Selmer genus identity for `genFibSubseqSemigroup a b n d`:
`2 * V_n * g(S) + V_n * (V_n - 1) = 2 * ∑_{x=1}^{V_n - 1} s(x)`. -/
theorem two_mul_mul_numericalGenus_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    2 * genFib a b n * (genFibSubseqSemigroup a b n d).numericalGenus +
        genFib a b n * (genFib a b n - 1) =
      2 * ∑ x ∈ Finset.Ico 1 (genFib a b n), subseqAperyElem a b n d x := by
  have hS := isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd
  have hVn_mem : genFib a b n ∈ genFibSubseqSemigroup a b n d := by
    simpa using genFib_add_mul_mem_genFibSubseqSemigroup a b n d 0
  have hVn_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hsel := AddSubmonoid.two_mul_mul_numericalGenus_add hS hVn_mem hVn_pos
  have hsum : ∑ w ∈ (hS.finite_aperySet (genFib a b n)).toFinset, w =
      ∑ x ∈ Finset.Ico 1 (genFib a b n), subseqAperyElem a b n d x := by
    rw [toFinset_aperySet_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd,
      Finset.sum_image fun x _ y _ heq ↦
        (subseqAperyElem_strictMono ha hb hn hd hd_even).injective heq,
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hVn_pos,
      subseqAperyElem_zero, zero_add]
  rwa [hsum] at hsel

/-- **Genus of generalized Fibonacci subsequence semigroups**:
`g(S) = (∑_{x=1}^{V_n - 1} s(x)) / V_n - (V_n - 1) / 2` in `ℚ`. -/
theorem numericalGenus_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    ((genFibSubseqSemigroup a b n d).numericalGenus : ℚ) =
      (∑ x ∈ Finset.Ico 1 (genFib a b n), (subseqAperyElem a b n d x : ℚ)) /
        (genFib a b n : ℚ) - ((genFib a b n : ℚ) - 1) / 2 := by
  have hVn_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hVn1 : 1 ≤ genFib a b n := hVn_pos
  have hVn_ne : (genFib a b n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hVn_pos.ne'
  have hnat := congrArg (Nat.cast (R := ℚ))
    (two_mul_mul_numericalGenus_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd)
  push_cast [hVn1] at hnat
  field_simp
  linarith

end FrobeniusAndGenus

section SpecialFrobenius

/-- Exact signed `ℤ` formula for the Frobenius number of the Fibonacci subsequence numerical
semigroup `⟨F_n, F_{n+d}, F_{n+2d}, ...⟩` across all `3 ≤ n` and even `d ≥ 2` with
`gcd(F_n, F_d) = 1`. -/
theorem numericalFrobenius_fibSubseq_int {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hnd : (Nat.fib n).Coprime (Nat.fib d)) :
    (genFibSubseqSemigroup 1 1 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * Nat.fib (2 * n) - Nat.fib (n + d) +
        if 2 * d ≤ n ∨ (d ≤ n ∧ Odd n) then 0
        else if n < d then (-((-1 : ℤ) ^ n * Nat.fib (d - n)) - 1) * Nat.fib n
        else -(Nat.fib n : ℤ) := by
  have hnd' : (genFib 1 1 n).Coprime (Nat.fib d) := by rwa [genFib_one_one]
  rw [numericalFrobenius_genFibSubseqSemigroup one_pos one_pos (by omega) hd hd_even
    (by decide) hnd', genFib_one_one,
    subseqAperyElem_fib_sub_one_int (a := 1) (b := 1) (m := n) (by omega) hd hd_even hn]
  simp only [genFib_one_one, show n + n = 2 * n by ring]
  split_ifs <;> ring

/-- **Frobenius number of even-stepped Fibonacci subsequence semigroups** on its valid domain:
when `3 ≤ n`, `2 ≤ d` is even, `gcd(F_n, F_d) = 1`, and
`2 * d ≤ n ∨ (d ≤ n ∧ Odd n) ∨ n + 1 = d`,
`F(⟨F_n, F_{n+d}, F_{n+2d}, ...⟩) = F_d * F_{2n} - F_{n+d}`. -/
theorem numericalFrobenius_fibSubseq {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hnd : (Nat.fib n).Coprime (Nat.fib d))
    (hvalid : 2 * d ≤ n ∨ (d ≤ n ∧ Odd n) ∨ n + 1 = d) :
    (genFibSubseqSemigroup 1 1 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * Nat.fib (2 * n) - Nat.fib (n + d) := by
  have hnd' : (genFib 1 1 n).Coprime (Nat.fib d) := by rwa [genFib_one_one]
  rw [numericalFrobenius_genFibSubseqSemigroup one_pos one_pos (by omega) hd hd_even
    (by decide) hnd', genFib_one_one,
    subseqAperyElem_fib_sub_one_eq (a := 1) (b := 1) (m := n) (by omega) hd hd_even hn hvalid]
  simp only [genFib_one_one, show n + n = 2 * n by ring]
  ring

/-- `FrobeniusNumber` form of `numericalFrobenius_fibSubseq`. -/
theorem frobeniusNumber_fibSubseq {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hnd : (Nat.fib n).Coprime (Nat.fib d))
    (hvalid : 2 * d ≤ n ∨ (d ≤ n ∧ Odd n) ∨ n + 1 = d) :
    FrobeniusNumber (Nat.fib d * Nat.fib (2 * n) - Nat.fib (n + d))
      (Set.range fun k : ℕ ↦ Nat.fib (n + k * d)) := by
  have hnd' : (genFib 1 1 n).Coprime (Nat.fib d) := by rwa [genFib_one_one]
  have hFn2 : 1 < genFib 1 1 n := by
    rw [genFib_one_one]
    have h3 : 2 ≤ Nat.fib n := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hn
    omega
  have hfn := frobeniusNumber_genFibSubseqSemigroup one_pos one_pos (by omega) hd hd_even
    (by decide) hnd' hFn2
  have hs := subseqAperyElem_fib_sub_one_eq (a := 1) (b := 1) (n := n) (d := d) (m := n)
    (by omega) hd hd_even hn hvalid
  simp only [genFib_one_one, show n + n = 2 * n by ring] at hs hfn
  have hle : Nat.fib (n + d) ≤ Nat.fib d * Nat.fib (2 * n) := by
    have hpos : (0 : ℤ) ≤ subseqAperyElem 1 1 n d (Nat.fib n - 1) := Nat.cast_nonneg _
    have hV_le : (Nat.fib n : ℤ) ≤ subseqAperyElem 1 1 n d (Nat.fib n - 1) := by
      have h1 : genFib 1 1 n < genFib 1 1 (n + d) :=
        genFib_lt_add_even one_pos one_pos (by omega) hd
      have h2 : genFib 1 1 (n + d) = subseqAperyElem 1 1 n d 1 := (subseqAperyElem_one hd).symm
      have h3 : subseqAperyElem 1 1 n d 1 ≤ subseqAperyElem 1 1 n d (Nat.fib n - 1) :=
        (subseqAperyElem_strictMono one_pos one_pos (by omega) hd hd_even).monotone
          (by rw [genFib_one_one] at hFn2; omega)
      rw [genFib_one_one] at h1
      exact_mod_cast le_trans h1.le (h2 ▸ h3)
    zify; linarith
  have heq : subseqAperyElem 1 1 n d (Nat.fib n - 1) - Nat.fib n =
      Nat.fib d * Nat.fib (2 * n) - Nat.fib (n + d) := by
    zify [hle]
    have hV_le : Nat.fib n ≤ subseqAperyElem 1 1 n d (Nat.fib n - 1) := by
      zify [hle] at hs ⊢; linarith
    zify [hV_le]; linarith
  rwa [heq] at hfn

/-- At `d = 2`, the Fibonacci subsequence Frobenius formula holds unconditionally for all `3 ≤ n`:
`F(⟨F_n, F_{n+2}, F_{n+4}, ...⟩) = F_{2n} - F_{n+2}`. -/
theorem numericalFrobenius_fibSubseq_d_two {n : ℕ} (hn : 3 ≤ n) :
    (genFibSubseqSemigroup 1 1 n 2).numericalFrobenius =
      (Nat.fib (2 * n) : ℤ) - Nat.fib (n + 2) := by
  have hvalid : 2 * 2 ≤ n ∨ (2 ≤ n ∧ Odd n) ∨ n + 1 = 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn4
    · exact Or.inr (Or.inl ⟨by omega, ⟨1, rfl⟩⟩)
    · exact Or.inl (by omega)
  have hcop : (Nat.fib n).Coprime (Nat.fib 2) := by simp
  simpa using numericalFrobenius_fibSubseq hn le_rfl ⟨1, rfl⟩ hcop hvalid

/-- Sharp domain equivalence for `F(S_1) = F_d * F_{2n} - F_{n+d}` when `3 ≤ n`, `2 ≤ d` is even,
and `gcd(F_n, F_d) = 1`. -/
theorem numericalFrobenius_fibSubseq_eq_iff {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hnd : (Nat.fib n).Coprime (Nat.fib d)) :
    ((genFibSubseqSemigroup 1 1 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * Nat.fib (2 * n) - Nat.fib (n + d)) ↔
      (2 * d ≤ n ∨ (d ≤ n ∧ Odd n) ∨ n + 1 = d) := by
  have hnd' : (genFib 1 1 n).Coprime (Nat.fib d) := by rwa [genFib_one_one]
  rw [numericalFrobenius_genFibSubseqSemigroup one_pos one_pos (by omega) hd hd_even
    (by decide) hnd', genFib_one_one]
  have hiff := subseqAperyElem_fib_sub_one_eq_iff (a := 1) (b := 1) (n := n) (d := d) (m := n)
    one_pos one_pos (by omega) hd hd_even hn
  simp only [genFib_one_one, show n + n = 2 * n by ring] at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by have := hiff.mpr h; linarith⟩

/-- Exact signed `ℤ` formula for the Frobenius number of the Lucas subsequence numerical semigroup
`⟨L_n, L_{n+d}, L_{n+2d}, ...⟩` across all `2 ≤ n` and even `d ≥ 2` with `gcd(L_n, F_d) = 1`. -/
theorem numericalFrobenius_lucasSubseq_int {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hnd : (Nat.lucas n).Coprime (Nat.fib d)) :
    (genFibSubseqSemigroup 1 3 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) - Nat.lucas (n + d) +
        if 2 * d ≤ n ∨ (d < n ∧ Even n) then 0
        else if n = d then (Nat.lucas n : ℤ)
        else if n < d then ((-1 : ℤ) ^ n * Nat.lucas (d - n) - 1) * Nat.lucas n
        else -(Nat.lucas n : ℤ) := by
  have hnd' : (genFib 1 3 n).Coprime (Nat.fib d) := by rwa [genFib_one_three (by omega)]
  rw [numericalFrobenius_genFibSubseqSemigroup one_pos (by decide) (by omega) hd hd_even
    (by decide) hnd', genFib_one_three (by omega),
    subseqAperyElem_lucas_sub_one_int (a := 1) (b := 3) (m := n) (by omega) hd hd_even hn,
    genFib_one_three (by omega : 1 ≤ n + n + 1), genFib_one_three (by omega : 1 ≤ n + n - 1),
    genFib_one_three (by omega : 1 ≤ n + d), genFib_one_three (by omega : 1 ≤ n),
    show n + n + 1 = 2 * n + 1 by omega, show n + n - 1 = 2 * n - 1 by omega]
  split_ifs <;> ring

/-- **Frobenius number of even-stepped Lucas subsequence semigroups** on its valid domain:
when `2 ≤ n`, `2 ≤ d` is even, `gcd(L_n, F_d) = 1`, and `2 * d ≤ n ∨ (d < n ∧ Even n)`,
`F(⟨L_n, L_{n+d}, L_{n+2d}, ...⟩) = F_d * (L_{2n+1} + L_{2n-1}) - L_{n+d}`. -/
theorem numericalFrobenius_lucasSubseq {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hnd : (Nat.lucas n).Coprime (Nat.fib d))
    (hvalid : 2 * d ≤ n ∨ (d < n ∧ Even n)) :
    (genFibSubseqSemigroup 1 3 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) - Nat.lucas (n + d) := by
  rw [numericalFrobenius_lucasSubseq_int hn hd hd_even hnd]
  simp only [hvalid, ↓reduceIte, add_zero]

/-- `FrobeniusNumber` form of `numericalFrobenius_lucasSubseq`. -/
theorem frobeniusNumber_lucasSubseq {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hnd : (Nat.lucas n).Coprime (Nat.fib d))
    (hvalid : 2 * d ≤ n ∨ (d < n ∧ Even n)) :
    FrobeniusNumber (Nat.fib d * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) -
        Nat.lucas (n + d))
      (Set.range fun k : ℕ ↦ Nat.lucas (n + k * d)) := by
  have hnd' : (genFib 1 3 n).Coprime (Nat.fib d) := by rwa [genFib_one_three (by omega)]
  have hLn3 : 1 < genFib 1 3 n := by
    rw [genFib_one_three (by omega)]
    have := three_le_lucas_of_two_le hn
    omega
  have hfn := frobeniusNumber_genFibSubseqSemigroup one_pos (by decide) (by omega) hd hd_even
    (by decide) hnd' hLn3
  have hrange : (Set.range fun k : ℕ ↦ genFib 1 3 (n + k * d)) =
      (Set.range fun k : ℕ ↦ Nat.lucas (n + k * d)) := by
    ext x; simp only [Set.mem_range]
    exact exists_congr fun k ↦ by rw [genFib_one_three (by omega)]
  rw [hrange, genFib_one_three (by omega)] at hfn
  have hs := subseqAperyElem_lucas_sub_one_eq (a := 1) (b := 3) (n := n) (d := d) (m := n)
    (by omega) hd hd_even hn hvalid
  rw [genFib_one_three (by omega : 1 ≤ n + n + 1), genFib_one_three (by omega : 1 ≤ n + n - 1),
    genFib_one_three (by omega : 1 ≤ n + d), genFib_one_three (by omega : 1 ≤ n),
    show n + n + 1 = 2 * n + 1 by omega, show n + n - 1 = 2 * n - 1 by omega] at hs
  have hV_le : Nat.lucas n ≤ subseqAperyElem 1 3 n d (Nat.lucas n - 1) := by
    have h1 : genFib 1 3 n < genFib 1 3 (n + d) :=
      genFib_lt_add_even one_pos (by decide) (by omega) hd
    have h2 : genFib 1 3 (n + d) = subseqAperyElem 1 3 n d 1 := (subseqAperyElem_one hd).symm
    have h3 : subseqAperyElem 1 3 n d 1 ≤ subseqAperyElem 1 3 n d (Nat.lucas n - 1) :=
      (subseqAperyElem_strictMono one_pos (by decide) (by omega) hd hd_even).monotone
        (by rw [genFib_one_three (by omega)] at hLn3; omega)
    rw [genFib_one_three (by omega)] at h1
    exact le_trans h1.le (h2 ▸ h3)
  have hle : Nat.lucas (n + d) ≤
      Nat.fib d * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) := by
    zify at hV_le ⊢; linarith
  have heq : subseqAperyElem 1 3 n d (Nat.lucas n - 1) - Nat.lucas n =
      Nat.fib d * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) - Nat.lucas (n + d) := by
    zify [hV_le, hle]; linarith
  rwa [heq] at hfn

/-- At `d = 2`, the Lucas subsequence Frobenius formula holds unconditionally for all `4 ≤ n`:
`F(⟨L_n, L_{n+2}, L_{n+4}, ...⟩) = L_{2n+1} + L_{2n-1} - L_{n+2}`. -/
theorem numericalFrobenius_lucasSubseq_d_two {n : ℕ} (hn : 4 ≤ n) :
    (genFibSubseqSemigroup 1 3 n 2).numericalFrobenius =
      (Nat.lucas (2 * n + 1) : ℤ) + Nat.lucas (2 * n - 1) - Nat.lucas (n + 2) := by
  have hcop : (Nat.lucas n).Coprime (Nat.fib 2) := by simp
  simpa using numericalFrobenius_lucasSubseq (by omega) le_rfl ⟨1, rfl⟩ hcop (Or.inl hn)

/-- Sharp domain equivalence for `F(S_2) = F_d * (L_{2n+1} + L_{2n-1}) - L_{n+d}` when `2 ≤ n`,
`2 ≤ d` is even, and `gcd(L_n, F_d) = 1`. -/
theorem numericalFrobenius_lucasSubseq_eq_iff {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hnd : (Nat.lucas n).Coprime (Nat.fib d)) :
    ((genFibSubseqSemigroup 1 3 n d).numericalFrobenius =
      (Nat.fib d : ℤ) * (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1)) - Nat.lucas (n + d)) ↔
      (2 * d ≤ n ∨ (d < n ∧ Even n)) := by
  have hnd' : (genFib 1 3 n).Coprime (Nat.fib d) := by rwa [genFib_one_three (by omega)]
  rw [numericalFrobenius_genFibSubseqSemigroup one_pos (by decide) (by omega) hd hd_even
    (by decide) hnd', genFib_one_three (by omega)]
  have hiff := subseqAperyElem_lucas_sub_one_eq_iff (a := 1) (b := 3) (n := n) (d := d) (m := n)
    one_pos (by decide) (by omega) hd hd_even hn
  rw [genFib_one_three (by omega : 1 ≤ n + n + 1), genFib_one_three (by omega : 1 ≤ n + n - 1),
    genFib_one_three (by omega : 1 ≤ n + d), genFib_one_three (by omega : 1 ≤ n),
    show n + n + 1 = 2 * n + 1 by omega, show n + n - 1 = 2 * n - 1 by omega] at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by have := hiff.mpr h; linarith⟩

end SpecialFrobenius

section ErrataAndBenchmarkExamples

/-- Under `3 ≤ n` and `gcd(F_n, F_d) = 1`, the equality `n = d` cannot occur (since `F_n ≥ 2`). -/
theorem not_eq_d_of_three_le_coprime_fib {n d : ℕ} (hn : 3 ≤ n)
    (hnd : (Nat.fib n).Coprime (Nat.fib d)) : n ≠ d := by
  rintro rfl
  rw [Nat.coprime_self] at hnd
  have hge2 : 2 ≤ Nat.fib n := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hn
  omega

/-- Standing-assumption counterexample for the Fibonacci subsequence Frobenius formula in the
regime `d < n < 2 * d` with even `n` (`n = 8, d = 6`, so `gcd(F_8, F_6) = gcd(21, 8) = 1`):
`F(S_1) = 7498 ≠ 7519 = F_6 * F_{16} - F_{14}`. -/
theorem frob_special_part_i_counterexample_even_lt_two_d :
    3 ≤ 8 ∧ 2 ≤ 6 ∧ Even 6 ∧ (Nat.fib 8).Coprime (Nat.fib 6) ∧
      6 < 8 ∧ 8 < 2 * 6 ∧ Even 8 ∧
      (genFibSubseqSemigroup 1 1 8 6).numericalFrobenius = 7498 ∧
      (genFibSubseqSemigroup 1 1 8 6).numericalFrobenius ≠
        (Nat.fib 6 : ℤ) * Nat.fib (2 * 8) - Nat.fib (8 + 6) := by
  have hfrob : (genFibSubseqSemigroup 1 1 8 6).numericalFrobenius = 7498 := by
    rw [numericalFrobenius_fibSubseq_int (by decide) (by decide) ⟨3, rfl⟩ (by decide)]
    simp only [show ¬ (2 * 6 ≤ 8 ∨ 6 ≤ 8 ∧ Odd 8) by decide, show ¬ (8 < 6) by decide, ↓reduceIte]
    decide
  refine ⟨by decide, by decide, ⟨3, rfl⟩, by decide, by decide, by decide, ⟨4, rfl⟩, hfrob, ?_⟩
  rw [hfrob]; decide

/-- Standing-assumption counterexample for the Fibonacci subsequence Frobenius formula in the
regime `3 ≤ n < d` with even `n` (`n = 4, d = 6`, so `gcd(F_4, F_6) = gcd(3, 8) = 1`):
`F(S_1) = 107 ≠ 113 = F_6 * F_8 - F_{10}`. -/
theorem frob_special_part_i_counterexample_even_lt_d :
    3 ≤ 4 ∧ 2 ≤ 6 ∧ Even 6 ∧ (Nat.fib 4).Coprime (Nat.fib 6) ∧
      4 < 6 ∧ Even 4 ∧
      (genFibSubseqSemigroup 1 1 4 6).numericalFrobenius = 107 ∧
      (genFibSubseqSemigroup 1 1 4 6).numericalFrobenius ≠
        (Nat.fib 6 : ℤ) * Nat.fib (2 * 4) - Nat.fib (4 + 6) := by
  have hfrob : (genFibSubseqSemigroup 1 1 4 6).numericalFrobenius = 107 := by
    rw [numericalFrobenius_fibSubseq_int (by decide) (by decide) ⟨3, rfl⟩ (by decide)]
    simp only [show ¬ (2 * 6 ≤ 4 ∨ 6 ≤ 4 ∧ Odd 4) by decide, show (4 : ℕ) < 6 by decide,
      ↓reduceIte]
    decide
  refine ⟨by decide, by decide, ⟨3, rfl⟩, by decide, by decide, ⟨2, rfl⟩, hfrob, ?_⟩
  rw [hfrob]; decide

/-- Standing-assumption counterexample for the Fibonacci subsequence Frobenius formula in the
regime `3 ≤ n` odd with `n + 1 < d` (`n = 5, d = 8`, so `gcd(F_5, F_8) = gcd(5, 21) = 1`):
`F(S_1) = 927 ≠ 922 = F_8 * F_{10} - F_{13}`. -/
theorem frob_special_part_i_counterexample_odd_lt_d_sub_one :
    3 ≤ 5 ∧ 2 ≤ 8 ∧ Even 8 ∧ (Nat.fib 5).Coprime (Nat.fib 8) ∧
      5 + 1 < 8 ∧ Odd 5 ∧
      (genFibSubseqSemigroup 1 1 5 8).numericalFrobenius = 927 ∧
      (genFibSubseqSemigroup 1 1 5 8).numericalFrobenius ≠
        (Nat.fib 8 : ℤ) * Nat.fib (2 * 5) - Nat.fib (5 + 8) := by
  have hfrob : (genFibSubseqSemigroup 1 1 5 8).numericalFrobenius = 927 := by
    rw [numericalFrobenius_fibSubseq_int (by decide) (by decide) ⟨4, rfl⟩ (by decide)]
    simp only [show ¬ (2 * 8 ≤ 5 ∨ 8 ≤ 5 ∧ Odd 5) by decide, show (5 : ℕ) < 8 by decide,
      ↓reduceIte]
    decide
  refine ⟨by decide, by decide, ⟨4, rfl⟩, by decide, by decide, ⟨2, rfl⟩, hfrob, ?_⟩
  rw [hfrob]; decide

/-- Standing-assumption counterexample for the Lucas subsequence Frobenius formula in the regime
`n = d` (`n = 4, d = 4`, so `gcd(L_4, F_4) = gcd(7, 3) = 1`):
`F(S_2) = 275 ≠ 268 = F_4 * (L_9 + L_7) - L_8`. -/
theorem frob_special_part_ii_counterexample_eq_d :
    4 ≤ 4 ∧ 2 ≤ 4 ∧ Even 4 ∧ (Nat.lucas 4).Coprime (Nat.fib 4) ∧
      (genFibSubseqSemigroup 1 3 4 4).numericalFrobenius = 275 ∧
      (genFibSubseqSemigroup 1 3 4 4).numericalFrobenius ≠
        (Nat.fib 4 : ℤ) * (Nat.lucas (2 * 4 + 1) + Nat.lucas (2 * 4 - 1)) - Nat.lucas (4 + 4) := by
  have hL4 : Nat.lucas 4 = 7 := by rw [← genFib_one_three (by decide : 1 ≤ 4)]; decide
  have hL7 : Nat.lucas 7 = 29 := by rw [← genFib_one_three (by decide : 1 ≤ 7)]; decide
  have hL8 : Nat.lucas 8 = 47 := by rw [← genFib_one_three (by decide : 1 ≤ 8)]; decide
  have hL9 : Nat.lucas 9 = 76 := by rw [← genFib_one_three (by decide : 1 ≤ 9)]; decide
  have hcop : (Nat.lucas 4).Coprime (Nat.fib 4) := by rw [hL4]; decide
  have hfrob : (genFibSubseqSemigroup 1 3 4 4).numericalFrobenius = 275 := by
    rw [numericalFrobenius_lucasSubseq_int (by decide) (by decide) ⟨2, rfl⟩ hcop]
    simp only [show ¬ (2 * 4 ≤ 4 ∨ 4 < 4 ∧ Even 4) by decide, ↓reduceIte,
      show 2 * 4 + 1 = 9 from rfl, show 2 * 4 - 1 = 7 from rfl, show 4 + 4 = 8 from rfl,
      hL4, hL7, hL8, hL9]
    decide
  refine ⟨by decide, by decide, ⟨2, rfl⟩, hcop, hfrob, ?_⟩
  rw [hfrob, show 2 * 4 + 1 = 9 from rfl, show 2 * 4 - 1 = 7 from rfl, show 4 + 4 = 8 from rfl,
    hL7, hL8, hL9]
  decide

/-- Standing-assumption counterexample for the Lucas subsequence Frobenius formula in the regime
`4 ≤ n < d` (`n = 5, d = 6`, so `gcd(L_5, F_6) = gcd(11, 8) = 1`):
`F(S_2) ≠ F_6 * (L_{11} + L_9) - L_{11}`. -/
theorem frob_special_part_ii_counterexample_lt_d :
    4 ≤ 5 ∧ 2 ≤ 6 ∧ Even 6 ∧ (Nat.lucas 5).Coprime (Nat.fib 6) ∧ 5 < 6 ∧
      (genFibSubseqSemigroup 1 3 5 6).numericalFrobenius ≠
        (Nat.fib 6 : ℤ) * (Nat.lucas (2 * 5 + 1) + Nat.lucas (2 * 5 - 1)) - Nat.lucas (5 + 6) := by
  have hL5 : Nat.lucas 5 = 11 := by rw [← genFib_one_three (by decide : 1 ≤ 5)]; decide
  have hcop : (Nat.lucas 5).Coprime (Nat.fib 6) := by rw [hL5]; decide
  refine ⟨by decide, by decide, ⟨3, rfl⟩, hcop, by decide, fun h ↦ ?_⟩
  have hiff := (numericalFrobenius_lucasSubseq_eq_iff (by decide) (by decide) ⟨3, rfl⟩ hcop).mp h
  rcases hiff with h2d | ⟨hlt, _⟩ <;> omega

/-- Standing-assumption counterexample for the Lucas subsequence Frobenius formula in the regime
`d < n < 2 * d` with odd `n` (`n = 5, d = 4`, so `gcd(L_5, F_4) = gcd(11, 3) = 1`):
`F(S_2) ≠ F_4 * (L_{11} + L_9) - L_9`. -/
theorem frob_special_part_ii_counterexample_odd_lt_two_d :
    4 ≤ 5 ∧ 2 ≤ 4 ∧ Even 4 ∧ (Nat.lucas 5).Coprime (Nat.fib 4) ∧
      4 < 5 ∧ 5 < 2 * 4 ∧ Odd 5 ∧
      (genFibSubseqSemigroup 1 3 5 4).numericalFrobenius ≠
        (Nat.fib 4 : ℤ) * (Nat.lucas (2 * 5 + 1) + Nat.lucas (2 * 5 - 1)) - Nat.lucas (5 + 4) := by
  have hL5 : Nat.lucas 5 = 11 := by rw [← genFib_one_three (by decide : 1 ≤ 5)]; decide
  have hcop : (Nat.lucas 5).Coprime (Nat.fib 4) := by rw [hL5]; decide
  refine ⟨by decide, by decide, ⟨2, rfl⟩, hcop, by decide, by decide, ⟨2, rfl⟩, fun h ↦ ?_⟩
  have hiff := (numericalFrobenius_lucasSubseq_eq_iff (by decide) (by decide) ⟨2, rfl⟩ hcop).mp h
  rcases hiff with h2d | ⟨_, ⟨t, ht⟩⟩ <;> omega

/-- Benchmark example (`V_n = F_5 = 5`, `d = 4`): `S = ⟨5, 34, 233, ...⟩` has Apéry set
`{0, 34, 68, 102, 136}`, Frobenius number `131`, and genus `66`. -/
theorem aperyFrobeniusGenus_fib_five_four :
    (genFibSubseqSemigroup 1 1 5 4).aperySet 5 = {0, 34, 68, 102, 136} ∧
      (genFibSubseqSemigroup 1 1 5 4).numericalFrobenius = 131 ∧
      (genFibSubseqSemigroup 1 1 5 4).numericalGenus = 66 := by
  have hnd : (genFib 1 1 5).Coprime (Nat.fib 4) := by rw [genFib_one_one]; decide
  have heven : Even 4 := ⟨2, rfl⟩
  have hV5 : genFib 1 1 5 = 5 := by rw [genFib_one_one]; decide
  have hV9 : genFib 1 1 9 = 34 := by rw [genFib_one_one]; decide
  have hw2 : fibWeight 4 2 = 7 := by decide
  have hs_val : ∀ x < 5, subseqAperyElem 1 1 5 4 x = 34 * x := fun x hx ↦ by
    rcases Nat.eq_zero_or_pos x with rfl | hx1
    · simp
    · have hr : greedyFibRank 4 x = 1 := (greedyFibRank_eq_iff (by decide) hx1).mpr
        ⟨le_rfl, by rw [fibWeight_one (by decide)]; exact hx1,
          by rw [show 1 + 1 = 2 from rfl, hw2]; omega⟩
      rw [subseqAperyElem_eq_sum hx1, hr, Finset.Icc_self, Finset.sum_singleton,
        greedyFibCoeff_top le_rfl, fibWeight_one (by decide), Nat.div_one, one_mul,
        show 5 + 1 * 4 = 9 from rfl, hV9, mul_comm]
  have hap : (genFibSubseqSemigroup 1 1 5 4).aperySet 5 = {0, 34, 68, 102, 136} := by
    have h := aperySet_genFibSubseqSemigroup (a := 1) (b := 1) (n := 5) (d := 4)
      one_pos one_pos (by decide) (by decide) heven (by decide) hnd
    rw [hV5] at h; rw [h]
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hs_val x hx]; interval_cases x <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp [hs_val]⟩
      · exact ⟨1, by decide, by simp [hs_val]⟩
      · exact ⟨2, by decide, by simp [hs_val]⟩
      · exact ⟨3, by decide, by simp [hs_val]⟩
      · exact ⟨4, by decide, by simp [hs_val]⟩
  have hfrob : (genFibSubseqSemigroup 1 1 5 4).numericalFrobenius = 131 := by
    rw [numericalFrobenius_fibSubseq (n := 5) (d := 4) (by decide) (by decide) heven (by decide)
      (Or.inr (Or.inl ⟨by decide, ⟨2, rfl⟩⟩))]
    decide
  have hgen : (genFibSubseqSemigroup 1 1 5 4).numericalGenus = 66 := by
    have h := two_mul_mul_numericalGenus_genFibSubseqSemigroup (a := 1) (b := 1) (n := 5) (d := 4)
      one_pos one_pos (by decide) (by decide) heven (by decide) hnd
    rw [hV5] at h
    have hsum : ∑ x ∈ Finset.Ico 1 5, subseqAperyElem 1 1 5 4 x = 340 := by
      rw [Finset.sum_congr rfl fun x hx ↦ hs_val x (Finset.mem_Ico.mp hx).2]; decide
    rw [hsum] at h; omega
  exact ⟨hap, hfrob, hgen⟩

/-- Benchmark example (`V_n = F_7 = 13`, `d = 4`): `S = ⟨13, 89, 610, ...⟩` has `s(12) = 1055`,
Frobenius number `1042`, and genus `522`. -/
theorem aperyFrobeniusGenus_fib_seven_four :
    subseqAperyElem 1 1 7 4 12 = 1055 ∧
      (genFibSubseqSemigroup 1 1 7 4).numericalFrobenius = 1042 ∧
      (genFibSubseqSemigroup 1 1 7 4).numericalGenus = 522 := by
  have hnd : (genFib 1 1 7).Coprime (Nat.fib 4) := by rw [genFib_one_one]; decide
  have heven : Even 4 := ⟨2, rfl⟩
  have hV7 : genFib 1 1 7 = 13 := by rw [genFib_one_one]; decide
  have hV11 : genFib 1 1 11 = 89 := by rw [genFib_one_one]; decide
  have hV15 : genFib 1 1 15 = 610 := by rw [genFib_one_one]; decide
  have hw2 : fibWeight 4 2 = 7 := by decide
  have hw3 : fibWeight 4 3 = 48 := by decide
  have hs_small : ∀ y < 7, subseqAperyElem 1 1 7 4 y = 89 * y := fun y hy ↦ by
    rcases Nat.eq_zero_or_pos y with rfl | hy1
    · simp
    · have hr : greedyFibRank 4 y = 1 := (greedyFibRank_eq_iff (by decide) hy1).mpr
        ⟨le_rfl, by rw [fibWeight_one (by decide)]; exact hy1,
          by rw [show 1 + 1 = 2 from rfl, hw2]; exact hy⟩
      rw [subseqAperyElem_eq_sum hy1, hr, Finset.Icc_self, Finset.sum_singleton,
        greedyFibCoeff_top le_rfl, fibWeight_one (by decide), Nat.div_one, one_mul,
        show 7 + 1 * 4 = 11 from rfl, hV11, mul_comm]
  have hs_large : ∀ y < 7, subseqAperyElem 1 1 7 4 (y + 7) = 610 + 89 * y := fun y hy ↦ by
    have hy_lt : y + fibWeight 4 2 < fibWeight 4 (2 + 1) := by
      rw [hw2, show 2 + 1 = 3 from rfl, hw3]; omega
    have h := subseqAperyElem_add_fibWeight (a := 1) (b := 1) (n := 7) (d := 4) (k := 2)
      (by decide) (by decide) hy_lt
    rw [hw2, show 7 + 2 * 4 = 15 from rfl, hV15, hs_small y hy] at h; omega
  have hs12 : subseqAperyElem 1 1 7 4 12 = 1055 := by simpa using hs_large 5 (by decide)
  have hfrob : (genFibSubseqSemigroup 1 1 7 4).numericalFrobenius = 1042 := by
    rw [numericalFrobenius_fibSubseq (n := 7) (d := 4) (by decide) (by decide) heven (by decide)
      (Or.inr (Or.inl ⟨by decide, ⟨3, rfl⟩⟩))]
    decide
  have hgen : (genFibSubseqSemigroup 1 1 7 4).numericalGenus = 522 := by
    have h := two_mul_mul_numericalGenus_genFibSubseqSemigroup (a := 1) (b := 1) (n := 7) (d := 4)
      one_pos one_pos (by decide) (by decide) heven (by decide) hnd
    rw [hV7] at h
    have h1 : ∑ x ∈ Finset.Ico 1 7, subseqAperyElem 1 1 7 4 x = 1869 := by
      rw [Finset.sum_congr rfl fun x hx ↦ hs_small x (Finset.mem_Ico.mp hx).2]; decide
    have h2 : ∑ x ∈ Finset.Ico 7 13, subseqAperyElem 1 1 7 4 x = 4995 := by
      have hcongr : ∑ x ∈ Finset.Ico 7 13, subseqAperyElem 1 1 7 4 x =
          ∑ x ∈ Finset.Ico 7 13, (610 + 89 * (x - 7)) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp only [Finset.mem_Ico] at hx
          simpa [Nat.sub_add_cancel hx.1] using hs_large (x - 7) (by omega)
      rw [hcongr]; decide
    rw [ico_split_union (by decide : 1 ≤ 7) (by decide : 7 ≤ 13),
      Finset.sum_union (ico_disjoint 1 7 13), h1, h2] at h
    omega
  exact ⟨hs12, hfrob, hgen⟩

/-- Benchmark example (`V_n = L_4 = 7`, `d = 2`): `S_2 = ⟨7, 18, 47, ...⟩` satisfies `2 * d ≤ n`
and has Frobenius number `L_9 + L_7 - L_6 = 76 + 29 - 18 = 87`. -/
theorem frob_lucas_four_two :
    (genFibSubseqSemigroup 1 3 4 2).numericalFrobenius = 87 := by
  have hL6 : Nat.lucas 6 = 18 := by rw [← genFib_one_three (by decide : 1 ≤ 6)]; decide
  have hL7 : Nat.lucas 7 = 29 := by rw [← genFib_one_three (by decide : 1 ≤ 7)]; decide
  have hL9 : Nat.lucas 9 = 76 := by rw [← genFib_one_three (by decide : 1 ≤ 9)]; decide
  rw [numericalFrobenius_lucasSubseq_d_two le_rfl,
    show 2 * 4 + 1 = 9 from rfl, show 2 * 4 - 1 = 7 from rfl, show 4 + 2 = 6 from rfl,
    hL6, hL7, hL9]
  decide

end ErrataAndBenchmarkExamples

end Papers.arxiv_2507_00495
