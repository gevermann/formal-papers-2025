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

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2503_02663.OrderedTrees

/-!
# Non-Isomorphic Rooted Binary Trees by Non-Isomorphic Siblings (`K_{n,ℓ}`)

This module formalizes the recurrence, combinatorial equivalence-class interpretation, base cases,
Table 1, row-sum identities, and tightened summation bounds of Section `\label{NNIRBTWNNISG}` of
David Serena and William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism --
Generating Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard
Lean axioms:

1. The two-parameter count `siblingParamCount n ℓ` (`K_{n, ℓ}`) of flip-isomorphism equivalence
   classes of rooted `n`-node binary trees having `ℓ` non-isomorphic sibling pairs (equivalently,
   equivalence classes of cardinality `2 ^ ℓ`), together with its integer and rational parity
   recurrences for `(2n, ℓ)`, `(2n + 1, 2ℓ)`, and `(2n + 1, 2ℓ + 1)`.
2. Combinatorial bridge (`nonIsoBinaryTreeClassesWithSiblings`,
   `card_nonIsoBinaryTreeClassesWithSiblings`) identifying `siblingParamCount n ℓ` with the number
   of flip-isomorphism classes on `Quotient (flipSetoid Unit)` of node count `n` and cardinality
   `2 ^ ℓ`.
3. Base cases `K_{n, 0}` (`\label{bc0}`), `K_{s, t} = 0` for `t ≥ s > 0` (`\label{bc2}`), and
   `K_{s, s - 1} = 1` (`\label{bc3}`), complete verification of Table 1 (`\label{tbla}` for
   `0 ≤ n ≤ 11`), weighted and unweighted row-sum identities recovering Catalan numbers `C_n` and
   Wedderburn-Etherington numbers `B_n`, and integer and rational tightened summation bounds.

For the bivariate generating function `L(x, y)` (`siblingParamSeries`), parity component system,
main functional equation Eq. (7), and specializations at `y = 1` and `y = 2` (Subsections
4.1 and 4.2), see `Papers.arxiv_2503_02663.SiblingParamSeries`.

## Main declarations

* Two-parameter sibling counts and parity recurrences:
  `Papers.arxiv_2503_02663.siblingParamCount`,
  `Papers.arxiv_2503_02663.two_mul_siblingParamCount_two_mul`,
  `Papers.arxiv_2503_02663.two_mul_siblingParamCount_two_mul_add_one_two_mul`,
  `Papers.arxiv_2503_02663.two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_two_mul`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_two_mul_add_one_two_mul`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_odd_odd_unsimplified`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_two_mul_add_one_two_mul_add_one`.
* Combinatorial classes, base cases, Table 1, row sums, and tightened bounds:
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeClassesWithSiblings`,
  `Papers.arxiv_2503_02663.mem_nonIsoBinaryTreeClassesWithSiblings_mk_iff_card`,
  `Papers.arxiv_2503_02663.card_nonIsoBinaryTreeClassesWithSiblings`,
  `Papers.arxiv_2503_02663.siblingParamCount_eq_zero_of_le`,
  `Papers.arxiv_2503_02663.siblingParamCount_zero_right`,
  `Papers.arxiv_2503_02663.siblingParamCount_zero_right_eq_one_iff`,
  `Papers.arxiv_2503_02663.siblingParamCount_zero_right_eq_zero_iff`,
  `Papers.arxiv_2503_02663.siblingParamCount_sub_one`,
  `Papers.arxiv_2503_02663.siblingParamCount_table1`,
  `Papers.arxiv_2503_02663.catalan_eq_sum_two_pow_mul_siblingParamCount`,
  `Papers.arxiv_2503_02663.wedderburnEtherington_eq_sum_siblingParamCount`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_two_mul_tight_int`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_odd_even_tight_int`,
  `Papers.arxiv_2503_02663.rat_siblingParamCount_odd_odd_tight_int`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`),
Section 4 (lines 342–474, base cases on lines 398–401, and Table 1).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Parity Lemmas and Recurrence Definition of `siblingParamCount` (`K_{n, ℓ}`) -/

section RecurrenceAndCombinatorics

private lemma even_double_sum_even_nodes (f : ℕ → ℕ → ℕ) (n ℓ : ℕ) :
    Even (∑ k ∈ Finset.range (2 * n), ∑ v ∈ Finset.range ℓ,
      f k v * f (2 * n - 1 - k) (ℓ - 1 - v)) := by
  let g : ℕ → ℕ := fun k ↦
    ∑ v ∈ Finset.range ℓ, f k v * f (2 * n - 1 - k) (ℓ - 1 - v)
  have hg_symm : ∀ k < 2 * n, g (2 * n - 1 - k) = g k := by
    intro k hk
    dsimp only [g]
    rw [← Finset.sum_range_reflect (fun v ↦ f (2 * n - 1 - k) v * f (2 * n - 1 - (2 * n - 1 - k))
      (ℓ - 1 - v)) ℓ]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : v < ℓ := Finset.mem_range.mp hv
    have hk1 : 2 * n - 1 - (2 * n - 1 - k) = k := by omega
    have hv1 : ℓ - 1 - (ℓ - 1 - v) = v := by omega
    rw [hk1, hv1, mul_comm]
  have hsplit : ∑ k ∈ Finset.range (2 * n), g k = 2 * ∑ k ∈ Finset.range n, g k := by
    rw [Nat.two_mul n, Finset.sum_range_add]
    have hsec : ∑ x ∈ Finset.range n, g (n + x) = ∑ k ∈ Finset.range n, g k := by
      rw [← Finset.sum_range_reflect g n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have hsub : n - 1 - x = 2 * n - 1 - (n + x) := by omega
      rw [hsub, hg_symm (n + x) (by omega)]
    omega
  change Even (∑ k ∈ Finset.range (2 * n), g k)
  rw [hsplit]
  exact even_two_mul _

private lemma even_double_sum_odd_even (f : ℕ → ℕ → ℕ) (n ℓ : ℕ) :
    Even (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ),
      f k v * f (2 * n - k) (2 * ℓ - 1 - v)) := by
  let g : ℕ → ℕ := fun k ↦
    ∑ v ∈ Finset.range (2 * ℓ), f k v * f (2 * n - k) (2 * ℓ - 1 - v)
  have hg_symm : ∀ k ≤ 2 * n, g (2 * n - k) = g k := by
    intro k hk
    dsimp only [g]
    rw [← Finset.sum_range_reflect (fun v ↦ f (2 * n - k) v * f (2 * n - (2 * n - k))
      (2 * ℓ - 1 - v)) (2 * ℓ)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : v < 2 * ℓ := Finset.mem_range.mp hv
    have hk1 : 2 * n - (2 * n - k) = k := by omega
    have hv1 : 2 * ℓ - 1 - (2 * ℓ - 1 - v) = v := by omega
    rw [hk1, hv1, mul_comm]
  have hgn_even : Even (g n) := by
    dsimp only [g]
    have hsub : 2 * n - n = n := by omega
    simp only [hsub]
    rw [Nat.two_mul ℓ, Finset.sum_range_add]
    have hsec :
        ∑ x ∈ Finset.range ℓ, f n (ℓ + x) * f n (ℓ + ℓ - 1 - (ℓ + x)) =
          ∑ v ∈ Finset.range ℓ, f n v * f n (ℓ + ℓ - 1 - v) := by
      rw [← Finset.sum_range_reflect (fun v ↦ f n v * f n (ℓ + ℓ - 1 - v)) ℓ]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < ℓ := Finset.mem_range.mp hx
      have he1 : ℓ + ℓ - 1 - (ℓ + x) = ℓ - 1 - x := by omega
      have he2 : ℓ + ℓ - 1 - (ℓ - 1 - x) = ℓ + x := by omega
      rw [he1, he2, mul_comm]
    exact ⟨∑ v ∈ Finset.range ℓ, f n v * f n (ℓ + ℓ - 1 - v), by omega⟩
  have hsplit :
      ∑ k ∈ Finset.range (2 * n + 1), g k = 2 * (∑ k ∈ Finset.range n, g k) + g n := by
    rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hsec : ∑ x ∈ Finset.range n, g (n + 1 + x) = ∑ k ∈ Finset.range n, g k := by
      rw [← Finset.sum_range_reflect g n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have hsub : n - 1 - x = 2 * n - (n + 1 + x) := by omega
      rw [hsub, hg_symm (n + 1 + x) (by omega)]
    omega
  change Even (∑ k ∈ Finset.range (2 * n + 1), g k)
  rw [hsplit]
  exact Even.add (even_two_mul _) hgn_even

private lemma le_and_even_double_sum_odd_odd (f : ℕ → ℕ → ℕ) (n ℓ : ℕ) :
    f n ℓ ≤
        (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          f k v * f (2 * n - k) (2 * ℓ - v)) ∧
      Even ((∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
        f k v * f (2 * n - k) (2 * ℓ - v)) - f n ℓ) := by
  let g : ℕ → ℕ := fun k ↦
    ∑ v ∈ Finset.range (2 * ℓ + 1), f k v * f (2 * n - k) (2 * ℓ - v)
  have hg_symm : ∀ k ≤ 2 * n, g (2 * n - k) = g k := by
    intro k hk
    dsimp only [g]
    rw [← Finset.sum_range_reflect (fun v ↦ f (2 * n - k) v * f (2 * n - (2 * n - k))
      (2 * ℓ - v)) (2 * ℓ + 1)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : v < 2 * ℓ + 1 := Finset.mem_range.mp hv
    have hk1 : 2 * n - (2 * n - k) = k := by omega
    have hv2 : 2 * ℓ + 1 - 1 - v = 2 * ℓ - v := by omega
    have hv1 : 2 * ℓ - (2 * ℓ - v) = v := by omega
    rw [hk1, hv2, hv1, mul_comm]
  have hgn :
      g n = 2 * (∑ v ∈ Finset.range ℓ, f n v * f n (2 * ℓ - v)) + f n ℓ * f n ℓ := by
    dsimp only [g]
    have hsub : 2 * n - n = n := by omega
    simp only [hsub]
    rw [show 2 * ℓ + 1 = ℓ + 1 + ℓ by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hmid : f n ℓ * f n (2 * ℓ - ℓ) = f n ℓ * f n ℓ := by
      rw [show 2 * ℓ - ℓ = ℓ by omega]
    have hsec :
        ∑ x ∈ Finset.range ℓ, f n (ℓ + 1 + x) * f n (2 * ℓ - (ℓ + 1 + x)) =
          ∑ v ∈ Finset.range ℓ, f n v * f n (2 * ℓ - v) := by
      rw [← Finset.sum_range_reflect (fun v ↦ f n v * f n (2 * ℓ - v)) ℓ]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < ℓ := Finset.mem_range.mp hx
      have he1 : 2 * ℓ - (ℓ + 1 + x) = ℓ - 1 - x := by omega
      have he2 : 2 * ℓ - (ℓ - 1 - x) = ℓ + 1 + x := by omega
      rw [he1, he2, mul_comm]
    rw [hmid, hsec]
    ring
  have hsplit :
      ∑ k ∈ Finset.range (2 * n + 1), g k = 2 * (∑ k ∈ Finset.range n, g k) + g n := by
    rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hsec : ∑ x ∈ Finset.range n, g (n + 1 + x) = ∑ k ∈ Finset.range n, g k := by
      rw [← Finset.sum_range_reflect g n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have hsub : n - 1 - x = 2 * n - (n + 1 + x) := by omega
      rw [hsub, hg_symm (n + 1 + x) (by omega)]
    omega
  have hself : f n ℓ ≤ f n ℓ * f n ℓ := Nat.le_mul_self (f n ℓ)
  have hsq_even : Even (f n ℓ * f n ℓ - f n ℓ) := by
    rcases Nat.even_or_odd (f n ℓ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨2 * (m * m) - m, ?_⟩
      rw [hm]
      have hmul : (m + m) * (m + m) = 4 * (m * m) := by ring
      omega
    · refine ⟨2 * (m * m) + m, ?_⟩
      rw [hm]
      have hmul : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
      omega
  change f n ℓ ≤ ∑ k ∈ Finset.range (2 * n + 1), g k ∧
    Even ((∑ k ∈ Finset.range (2 * n + 1), g k) - f n ℓ)
  rw [hsplit, hgn]
  refine ⟨by omega, ?_⟩
  rcases hsq_even with ⟨r, hr⟩
  exact ⟨(∑ k ∈ Finset.range n, g k) + (∑ v ∈ Finset.range ℓ, f n v * f n (2 * ℓ - v)) + r,
    by omega⟩

/-- Number `K_{n, ℓ}` of flip-isomorphism equivalence classes of rooted binary trees with `n`
internal nodes and `ℓ` non-isomorphic sibling pairs (Section `\label{NNIRBTWNNISG}`). -/
def siblingParamCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, ℓ =>
    if Even (m + 1) then
      let n := (m + 1) / 2
      (∑ k ∈ (Finset.range (2 * n)).attach,
        ∑ v ∈ Finset.range ℓ,
          siblingParamCount k.1 v * siblingParamCount (2 * n - 1 - k.1) (ℓ - 1 - v)) / 2
    else
      let n := m / 2
      if Even ℓ then
        let l := ℓ / 2
        siblingParamCount n l +
          (∑ k ∈ (Finset.range (2 * n + 1)).attach,
            ∑ v ∈ Finset.range (2 * l),
              siblingParamCount k.1 v * siblingParamCount (2 * n - k.1) (2 * l - 1 - v)) / 2
      else
        let l := ℓ / 2
        ((∑ k ∈ (Finset.range (2 * n + 1)).attach,
          ∑ v ∈ Finset.range (2 * l + 1),
            siblingParamCount k.1 v * siblingParamCount (2 * n - k.1) (2 * l - v)) -
          siblingParamCount n l) / 2
decreasing_by
  all_goals simp_wf
  all_goals try have := Finset.mem_range.mp k.2
  all_goals omega

@[simp, grind =]
theorem siblingParamCount_zero_zero : siblingParamCount 0 0 = 1 := by
  rw [siblingParamCount]

@[simp, grind =]
theorem siblingParamCount_zero_succ (ℓ : ℕ) : siblingParamCount 0 (ℓ + 1) = 0 := by
  rw [siblingParamCount]

/-- Exact integer recurrence
`2 * K_{2n, ℓ} = ∑_{k=0}^{2n-1} ∑_{v=0}^{ℓ-1} K_{k,v} K_{2n-1-k, ℓ-1-v}` for `n ≥ 1`. -/
theorem two_mul_siblingParamCount_two_mul {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    2 * siblingParamCount (2 * n) ℓ =
      ∑ k ∈ Finset.range (2 * n), ∑ v ∈ Finset.range ℓ,
        siblingParamCount k v * siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : 2 * (1 + m) = (2 * m + 1) + 1 := by omega
  conv_lhs => rw [h2, siblingParamCount]
  have hev : Even ((2 * m + 1) + 1) := ⟨1 + m, by omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
  dsimp only
  have hdiv : ((2 * m + 1) + 1) / 2 = 1 + m := by omega
  rw [hdiv, Finset.sum_attach (Finset.range (2 * (1 + m)))
    (fun k ↦ ∑ v ∈ Finset.range ℓ,
      siblingParamCount k v * siblingParamCount (2 * (1 + m) - 1 - k) (ℓ - 1 - v))]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (even_double_sum_even_nodes siblingParamCount (1 + m) ℓ))

/-- Exact integer recurrence
`2 * K_{2n+1, 2ℓ} = 2 * K_{n, ℓ} + ∑_{k=0}^{2n} ∑_{v=0}^{2ℓ-1} K_{k,v} K_{2n-k, 2ℓ-1-v}`. -/
theorem two_mul_siblingParamCount_two_mul_add_one_two_mul (n ℓ : ℕ) :
    2 * siblingParamCount (2 * n + 1) (2 * ℓ) =
      2 * siblingParamCount n ℓ +
        ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ),
          siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - 1 - v) := by
  conv_lhs => rw [siblingParamCount]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨r, hr⟩; omega
  have hevℓ : Even (2 * ℓ) := ⟨ℓ, by omega⟩
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hevℓ h]
  have hdn : (2 * n) / 2 = n := by omega
  have hdℓ : (2 * ℓ) / 2 = ℓ := by omega
  rw [hdn, hdℓ, Finset.sum_attach (Finset.range (2 * n + 1))
    (fun k ↦ ∑ v ∈ Finset.range (2 * ℓ),
      siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - 1 - v)),
    mul_add, Nat.mul_div_cancel' (even_iff_two_dvd.mp
      (even_double_sum_odd_even siblingParamCount n ℓ))]

/-- Exact integer recurrence
`2 * K_{2n+1, 2ℓ+1} + K_{n, ℓ} = ∑_{k=0}^{2n} ∑_{v=0}^{2ℓ} K_{k,v} K_{2n-k, 2ℓ-v}`. -/
theorem two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one (n ℓ : ℕ) :
    2 * siblingParamCount (2 * n + 1) (2 * ℓ + 1) + siblingParamCount n ℓ =
      ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
        siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - v) := by
  conv_lhs => lhs; rw [siblingParamCount]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨r, hr⟩; omega
  have hoddℓ : ¬ Even (2 * ℓ + 1) := by rintro ⟨r, hr⟩; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoddℓ]
  have hdn : (2 * n) / 2 = n := by omega
  have hdℓ : (2 * ℓ + 1) / 2 = ℓ := by omega
  rw [hdn, hdℓ, Finset.sum_attach (Finset.range (2 * n + 1))
    (fun k ↦ ∑ v ∈ Finset.range (2 * ℓ + 1),
      siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - v))]
  obtain ⟨hle, heven⟩ := le_and_even_double_sum_odd_odd siblingParamCount n ℓ
  have hmul := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  omega

/-- Rational recurrence
`K_{2n, ℓ} = (1 / 2) * ∑_{k=0}^{2n-1} ∑_{v=0}^{ℓ-1} K_{k,v} K_{2n-1-k, ℓ-1-v}` for `n ≥ 1`. -/
theorem rat_siblingParamCount_two_mul {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (siblingParamCount (2 * n) ℓ : ℚ) =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n), ∑ v ∈ Finset.range ℓ,
        (siblingParamCount k v : ℚ) * (siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_two_mul hn ℓ)
  push_cast at h
  linarith

/-- Rational recurrence
`K_{2n+1, 2ℓ} = K_{n, ℓ} + (1 / 2) * ∑_{k=0}^{2n} ∑_{v=0}^{2ℓ-1} K_{k,v} K_{2n-k, 2ℓ-1-v}`. -/
theorem rat_siblingParamCount_two_mul_add_one_two_mul (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ) : ℚ) =
      (siblingParamCount n ℓ : ℚ) +
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ),
          (siblingParamCount k v : ℚ) * (siblingParamCount (2 * n - k) (2 * ℓ - 1 - v) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ))
    (two_mul_siblingParamCount_two_mul_add_one_two_mul n ℓ)
  push_cast at h
  linarith

/-- Intermediate integer form
`2 * K_{2n+1, 2ℓ+1} = K_{n,ℓ} * (K_{n,ℓ} - 1) - K_{n,ℓ}^2 + ∑_{k=0}^{2n} ∑_{v=0}^{2ℓ} ...`
over `ℤ`. -/
theorem int_two_mul_siblingParamCount_odd_odd_unsimplified (n ℓ : ℕ) :
    2 * (siblingParamCount (2 * n + 1) (2 * ℓ + 1) : ℤ) =
      (siblingParamCount n ℓ : ℤ) * ((siblingParamCount n ℓ : ℤ) - 1) -
        (siblingParamCount n ℓ : ℤ) ^ 2 +
        ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          (siblingParamCount k v : ℤ) * (siblingParamCount (2 * n - k) (2 * ℓ - v) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ))
    (two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n ℓ)
  push_cast at h
  linarith

/-- Unsimplified rational recurrence for `K_{2n+1, 2ℓ+1}` retaining the diagonal adjustment
`K_{n,ℓ} * (K_{n,ℓ} - 1) - K_{n,ℓ}^2`. -/
theorem rat_siblingParamCount_odd_odd_unsimplified (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ + 1) : ℚ) =
      (1 / 2 : ℚ) * ((siblingParamCount n ℓ : ℚ) * ((siblingParamCount n ℓ : ℚ) - 1) -
        (siblingParamCount n ℓ : ℚ) ^ 2 +
        ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          (siblingParamCount k v : ℚ) * (siblingParamCount (2 * n - k) (2 * ℓ - v) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ))
    (two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n ℓ)
  push_cast at h
  linarith

/-- Simplified rational recurrence
`K_{2n+1, 2ℓ+1} = (1 / 2) * (-K_{n, ℓ} + ∑_{k=0}^{2n} ∑_{v=0}^{2ℓ} K_{k,v} K_{2n-k, 2ℓ-v})`. -/
theorem rat_siblingParamCount_two_mul_add_one_two_mul_add_one (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ + 1) : ℚ) =
      (1 / 2 : ℚ) * (-(siblingParamCount n ℓ : ℚ) +
        ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          (siblingParamCount k v : ℚ) * (siblingParamCount (2 * n - k) (2 * ℓ - v) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ))
    (two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n ℓ)
  push_cast at h
  linarith

/-! ### Combinatorial Bridge to Flip-Isomorphism Equivalence Classes -/

/-- The finite set of flip-isomorphism equivalence classes of uncolored binary trees with `n`
internal nodes and `ℓ` non-isomorphic sibling pairs. -/
noncomputable def nonIsoBinaryTreeClassesWithSiblings (n ℓ : ℕ) :
    Finset (Quotient (flipSetoid Unit)) :=
  (nonIsoBinaryTreeClasses n).filter fun q ↦ qNumNonIsoSiblings q = ℓ

/-- Definitional unfolding of `nonIsoBinaryTreeClassesWithSiblings`. -/
theorem nonIsoBinaryTreeClassesWithSiblings_def (n ℓ : ℕ) :
    nonIsoBinaryTreeClassesWithSiblings n ℓ =
      (nonIsoBinaryTreeClasses n).filter fun q ↦ qNumNonIsoSiblings q = ℓ := by
  rfl

/-- Membership in `nonIsoBinaryTreeClassesWithSiblings n ℓ` characterizes `n`-node
flip-isomorphism classes having `ℓ` non-isomorphic sibling pairs. -/
@[simp, grind =]
theorem mem_nonIsoBinaryTreeClassesWithSiblings_iff {q : Quotient (flipSetoid Unit)} {n ℓ : ℕ} :
    q ∈ nonIsoBinaryTreeClassesWithSiblings n ℓ ↔ qNumNodes q = n ∧ qNumNonIsoSiblings q = ℓ := by
  simp [nonIsoBinaryTreeClassesWithSiblings_def]

/-- Equivalence-class cardinality characterization: `⟦t⟧` belongs to
`nonIsoBinaryTreeClassesWithSiblings n ℓ` if and only if `t` has `n` nodes and its
flip-isomorphism class has cardinality `2 ^ ℓ`. -/
theorem mem_nonIsoBinaryTreeClassesWithSiblings_mk_iff_card {t : BinaryTree Unit} {n ℓ : ℕ} :
    (⟦t⟧ : Quotient (flipSetoid Unit)) ∈ nonIsoBinaryTreeClassesWithSiblings n ℓ ↔
      t.numNodes = n ∧ #(flipIsoClass t) = 2 ^ ℓ := by
  rw [mem_nonIsoBinaryTreeClassesWithSiblings_iff, qNumNodes_mk, qNumNonIsoSiblings_mk,
    card_flipIsoClass_eq_two_pow, Nat.pow_right_inj (by omega : 1 < 2)]

private lemma card_offDiag_classes_succ (m ℓ : ℕ)
    [DecidablePred fun q : Quotient (flipSetoid Unit) ↦ ∃ q₀, q = nodeClass () s(q₀, q₀)] :
    2 * #((nonIsoBinaryTreeClassesWithSiblings (m + 1) ℓ).filter
        fun q ↦ ¬ ∃ q₀, q = nodeClass () s(q₀, q₀)) =
      if ℓ = 0 then 0
      else
        (∑ k ∈ Finset.range (m + 1), ∑ v ∈ Finset.range ℓ,
          #(nonIsoBinaryTreeClassesWithSiblings k v) *
            #(nonIsoBinaryTreeClassesWithSiblings (m - k) (ℓ - 1 - v))) -
          if Even m ∧ Odd ℓ then
            #(nonIsoBinaryTreeClassesWithSiblings (m / 2) ((ℓ - 1) / 2))
          else 0 := by
  let Off := (nonIsoBinaryTreeClassesWithSiblings (m + 1) ℓ).filter
    fun q ↦ ¬ ∃ q₀, q = nodeClass () s(q₀, q₀)
  cases ℓ with
  | zero =>
    have hemp : Off = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      simp only [Off, Finset.mem_filter, mem_nonIsoBinaryTreeClassesWithSiblings_iff] at hq
      rcases hq with ⟨⟨hqn, hqs⟩, hnot⟩
      have hne : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Unit)) := by
        intro h; rw [h, qNumNodes_nil] at hqn; omega
      obtain ⟨⟨⟩, s, rfl⟩ := exists_nodeClass_of_ne_nil hne
      induction s using Sym2.ind with
      | _ q₁ q₂ =>
        rw [qNumNonIsoSiblings_nodeClass] at hqs
        by_cases h12 : q₁ = q₂
        · exact hnot ⟨q₁, by rw [h12]⟩
        · simp [h12] at hqs
    change 2 * #Off = _
    rw [hemp]
    simp
  | succ L =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero L)]
    let P := (Finset.range (m + 1)).biUnion fun k ↦
      (Finset.range (L + 1)).biUnion fun v ↦
        nonIsoBinaryTreeClassesWithSiblings k v ×ˢ
          nonIsoBinaryTreeClassesWithSiblings (m - k) (L - v)
    have hmemP : ∀ p : Quotient (flipSetoid Unit) × Quotient (flipSetoid Unit),
        p ∈ P ↔ qNumNodes p.1 + qNumNodes p.2 = m ∧
          qNumNonIsoSiblings p.1 + qNumNonIsoSiblings p.2 = L := by
      intro ⟨q₁, q₂⟩
      simp only [P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
        mem_nonIsoBinaryTreeClassesWithSiblings_iff]
      constructor
      · rintro ⟨k, hk, v, hv, ⟨hn₁, hs₁⟩, ⟨hn₂, hs₂⟩⟩
        omega
      · rintro ⟨hn, hs⟩
        exact ⟨qNumNodes q₁, by omega, qNumNonIsoSiblings q₁, by omega,
          ⟨rfl, rfl⟩, ⟨by omega, by omega⟩⟩
    have hP_card :
        #P = ∑ k ∈ Finset.range (m + 1), ∑ v ∈ Finset.range (L + 1),
          #(nonIsoBinaryTreeClassesWithSiblings k v) *
            #(nonIsoBinaryTreeClassesWithSiblings (m - k) (L - v)) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ ↦ Finset.card_product _ _
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_product, mem_nonIsoBinaryTreeClassesWithSiblings_iff] at hp₁ hp₂
          exact hne (hp₁.1.2.symm.trans hp₂.1.2)
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_biUnion, Finset.mem_product,
          mem_nonIsoBinaryTreeClassesWithSiblings_iff] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, ⟨hn₁, _⟩, _⟩
        rcases hp₂ with ⟨_, _, ⟨hn₂, _⟩, _⟩
        exact hne (hn₁.symm.trans hn₂)
    let P_diag := P.filter fun p ↦ p.1 = p.2
    let P_off := P.filter fun p ↦ ¬ p.1 = p.2
    have hP_split : #P = #P_diag + #P_off :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hP_diag_card :
        #P_diag = if Even m ∧ Odd (L + 1) then
          #(nonIsoBinaryTreeClassesWithSiblings (m / 2) (L / 2)) else 0 := by
      split_ifs with hpar
      · rcases hpar with ⟨⟨n, hn⟩, hoddL⟩
        have hevL : Even L := by
          rcases hoddL with ⟨l, hl⟩
          exact ⟨l, by omega⟩
        rcases hevL with ⟨l, hl⟩
        have himg : P_diag = (nonIsoBinaryTreeClassesWithSiblings n l).image fun q ↦ (q, q) := by
          ext ⟨q₁, q₂⟩
          simp only [P_diag, Finset.mem_filter, hmemP, Finset.mem_image,
            mem_nonIsoBinaryTreeClassesWithSiblings_iff]
          constructor
          · rintro ⟨⟨hqn, hqs⟩, rfl⟩
            exact ⟨q₁, ⟨by omega, by omega⟩, rfl⟩
          · rintro ⟨q, ⟨hqn, hqs⟩, heq⟩
            cases heq
            exact ⟨⟨by omega, by omega⟩, rfl⟩
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
        have hm2 : m / 2 = n := by omega
        have hL2 : L / 2 = l := by omega
        rw [hm2, hL2]
      · have hemp : P_diag = ∅ := by
          ext ⟨q₁, q₂⟩
          simp only [P_diag, Finset.mem_filter, hmemP, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hqn, hqs⟩ rfl
          apply hpar
          exact ⟨⟨qNumNodes q₁, by omega⟩, ⟨qNumNonIsoSiblings q₁, by omega⟩⟩
        simp [hemp]
    have hP_off_maps : ∀ p ∈ P_off, nodeClass () s(p.1, p.2) ∈ Off := by
      intro ⟨q₁, q₂⟩ hp
      simp only [P_off, Finset.mem_filter, hmemP] at hp
      rcases hp with ⟨⟨hqn, hqs⟩, hne⟩
      simp only [Off, Finset.mem_filter, mem_nonIsoBinaryTreeClassesWithSiblings_iff,
        qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, hne, ↓reduceIte]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨q₀, heq⟩
      have hs := (nodeClass_injective heq).2
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
    have hP_off_card : #P_off = 2 * #Off := by
      rw [Finset.card_eq_sum_card_fiberwise hP_off_maps]
      have hfib2 : ∀ q ∈ Off, #(P_off.filter fun p ↦ nodeClass () s(p.1, p.2) = q) = 2 := by
        intro q hq
        simp only [Off, Finset.mem_filter, mem_nonIsoBinaryTreeClassesWithSiblings_iff] at hq
        rcases hq with ⟨⟨hqn, hqs⟩, hnotD⟩
        have hne_nil : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Unit)) := by
          intro h; rw [h, qNumNodes_nil] at hqn; omega
        obtain ⟨⟨⟩, s, rfl⟩ := exists_nodeClass_of_ne_nil hne_nil
        induction s using Sym2.ind with
        | _ q₁ q₂ =>
          have h12 : q₁ ≠ q₂ := fun h ↦ hnotD ⟨q₁, by rw [h]⟩
          rw [qNumNodes_nodeClass] at hqn
          rw [qNumNonIsoSiblings_nodeClass, ite_eq_right_iff.mpr fun h ↦ absurd h h12] at hqs
          have hfib_eq :
              (P_off.filter fun p ↦ nodeClass () s(p.1, p.2) = nodeClass () s(q₁, q₂)) =
                {(q₁, q₂), (q₂, q₁)} := by
            ext ⟨p₁, p₂⟩
            simp only [P_off, Finset.mem_filter, hmemP, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, heq⟩
              have hs := (nodeClass_injective heq).2
              rw [Sym2.eq_iff] at hs
              rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (heq | heq)
              · cases heq
                exact ⟨⟨⟨by omega, by omega⟩, h12⟩, rfl⟩
              · cases heq
                exact ⟨⟨⟨by omega, by omega⟩, h12.symm⟩, by simp [Sym2.eq_swap]⟩
          rw [hfib_eq, Finset.card_pair (fun h ↦ h12 (Prod.mk.inj h).1)]
      rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]
    change 2 * #Off = _
    simp only [Nat.add_sub_cancel] at *
    omega

/-- The number of flip-isomorphism equivalence classes of binary trees on `n` nodes with `ℓ`
non-isomorphic sibling pairs equals `siblingParamCount n ℓ` (`K_{n, ℓ}`). -/
theorem card_nonIsoBinaryTreeClassesWithSiblings (n ℓ : ℕ) :
    #(nonIsoBinaryTreeClassesWithSiblings n ℓ) = siblingParamCount n ℓ := by
  classical
  induction n using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    cases n with
    | zero =>
      cases ℓ with
      | zero =>
        have h0 : nonIsoBinaryTreeClassesWithSiblings 0 0 =
            {(⟦.nil⟧ : Quotient (flipSetoid Unit))} := by
          ext q
          simp only [mem_nonIsoBinaryTreeClassesWithSiblings_iff, Finset.mem_singleton,
            qNumNodes_eq_zero_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
        simp [h0]
      | succ ℓ =>
        have h0 : nonIsoBinaryTreeClassesWithSiblings 0 (ℓ + 1) = ∅ := by
          ext q
          simp only [mem_nonIsoBinaryTreeClassesWithSiblings_iff, Finset.notMem_empty, iff_false,
            not_and, qNumNodes_eq_zero_iff]
          rintro rfl
          simp
        simp [h0]
    | succ m =>
      let Diag := (nonIsoBinaryTreeClassesWithSiblings (m + 1) ℓ).filter
        fun q ↦ ∃ q₀, q = nodeClass () s(q₀, q₀)
      let Off := (nonIsoBinaryTreeClassesWithSiblings (m + 1) ℓ).filter
        fun q ↦ ¬ ∃ q₀, q = nodeClass () s(q₀, q₀)
      have hpart : #(nonIsoBinaryTreeClassesWithSiblings (m + 1) ℓ) = #Diag + #Off :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hDiag :
          #Diag = if Even m ∧ Even ℓ then
            siblingParamCount (m / 2) (ℓ / 2) else 0 := by
        split_ifs with hpar
        · rcases hpar with ⟨⟨n₀, hn₀⟩, ⟨l₀, hl₀⟩⟩
          have himg :
              Diag = (nonIsoBinaryTreeClassesWithSiblings n₀ l₀).image
                fun q₀ ↦ nodeClass () s(q₀, q₀) := by
            ext q
            simp only [Diag, Finset.mem_filter, mem_nonIsoBinaryTreeClassesWithSiblings_iff,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨hqn, hqs⟩, q₀, rfl⟩
              simp only [qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, ↓reduceIte,
                add_zero] at hqn hqs
              exact ⟨q₀, ⟨by omega, by omega⟩, rfl⟩
            · rintro ⟨q₀, ⟨hqn, hqs⟩, rfl⟩
              simp only [qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, ↓reduceIte, add_zero]
              exact ⟨⟨by omega, by omega⟩, q₀, rfl⟩
          rw [himg, Finset.card_image_of_injective]
          · have hm2 : m / 2 = n₀ := by omega
            have hl2 : ℓ / 2 = l₀ := by omega
            rw [hm2, hl2, ih n₀ (by omega) l₀]
          · intro q₁ q₂ heq
            have hs := (nodeClass_injective heq).2
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        · have hemp : Diag = ∅ := by
            ext q
            simp only [Diag, Finset.mem_filter, mem_nonIsoBinaryTreeClassesWithSiblings_iff,
              Finset.notMem_empty, iff_false, not_and, not_exists]
            rintro ⟨hqn, hqs⟩ q₀ rfl
            simp only [qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, ↓reduceIte,
              add_zero] at hqn hqs
            exact hpar ⟨⟨qNumNodes q₀, by omega⟩, ⟨qNumNonIsoSiblings q₀, by omega⟩⟩
          simp [hemp]
      have hOff := card_offDiag_classes_succ m ℓ
      change 2 * #Off = _ at hOff
      have hsum_ih :
          ∑ k ∈ Finset.range (m + 1), ∑ v ∈ Finset.range ℓ,
            #(nonIsoBinaryTreeClassesWithSiblings k v) *
              #(nonIsoBinaryTreeClassesWithSiblings (m - k) (ℓ - 1 - v)) =
          ∑ k ∈ Finset.range (m + 1), ∑ v ∈ Finset.range ℓ,
            siblingParamCount k v * siblingParamCount (m - k) (ℓ - 1 - v) := by
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hk' : k < m + 1 := Finset.mem_range.mp hk
        rw [ih k hk' v, ih (m - k) (by omega) (ℓ - 1 - v)]
      rw [hsum_ih] at hOff
      rcases Nat.even_or_odd (m + 1) with ⟨n₀, hn₀⟩ | ⟨n₀, hn₀⟩
      · have hn₀1 : 1 ≤ n₀ := by omega
        have hm1 : m + 1 = 2 * n₀ := by omega
        have hm : m = 2 * n₀ - 1 := by omega
        have hnotEvM : ¬ Even m := by rintro ⟨r, hr⟩; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnotEvM] at hDiag
        have hrec := two_mul_siblingParamCount_two_mul hn₀1 ℓ
        rw [hm1] at hpart ⊢
        cases ℓ with
        | zero =>
          simp only [↓reduceIte] at hOff
          simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero] at hrec
          omega
        | succ L =>
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero L),
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnotEvM, tsub_zero, hm1, hm] at hOff
          omega
      · have hm1 : m + 1 = 2 * n₀ + 1 := by omega
        have hm : m = 2 * n₀ := by omega
        have hevM : Even m := ⟨n₀, by omega⟩
        rcases Nat.even_or_odd ℓ with ⟨l₀, hl₀⟩ | ⟨l₀, hl₀⟩
        · have hl_eq : ℓ = 2 * l₀ := by omega
          have hevL : Even ℓ := ⟨l₀, hl₀⟩
          have hnotOddL : ¬ Odd ℓ := by rintro ⟨r, hr⟩; omega
          have hm2 : m / 2 = n₀ := by omega
          have hl2 : ℓ / 2 = l₀ := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hevM, hevL⟩ h, hm2, hl2] at hDiag
          have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul n₀ l₀
          cases l₀ with
          | zero =>
            have hl0 : ℓ = 0 := by omega
            rw [hm1, hl0] at hpart ⊢
            rw [hl0] at hOff
            simp only [↓reduceIte] at hOff
            simp only [mul_zero, Finset.range_zero, Finset.sum_empty,
              Finset.sum_const_zero] at hrec
            omega
          | succ l' =>
            have hnz : ¬ (ℓ = 0) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz,
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnotOddL, tsub_zero, hm1, hm, hl_eq] at hOff
            rw [hm1, hl_eq] at hpart ⊢
            omega
        · have hl_eq : ℓ = 2 * l₀ + 1 := by omega
          have hoddL : Odd ℓ := ⟨l₀, hl₀⟩
          have hnotEvL : ¬ Even ℓ := by rintro ⟨r, hr⟩; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnotEvL] at hDiag
          have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n₀ l₀
          have hm2 : m / 2 = n₀ := by omega
          have hl2 : (ℓ - 1) / 2 = l₀ := by omega
          have hnz : ¬ (ℓ = 0) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hevM, hoddL⟩ h,
            hm2, hl2, ih n₀ (by omega) l₀, hm1, hm, hl_eq] at hOff
          simp only [Nat.add_sub_cancel] at hOff
          rw [hm1, hl_eq] at hpart ⊢
          omega

/-! ### Base Cases (`\label{bc0}`, `\label{bc2}`, `\label{bc3}`) -/

/-- Base case `\label{bc2}`: `K_{s, t} = 0` whenever `t ≥ s > 0`. -/
theorem siblingParamCount_eq_zero_of_le {s t : ℕ} (hs : 0 < s) (hst : s ≤ t) :
    siblingParamCount s t = 0 := by
  rw [← card_nonIsoBinaryTreeClassesWithSiblings, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_nonIsoBinaryTreeClassesWithSiblings_iff] at hq
  have hlt := qNumNonIsoSiblings_lt_qNumNodes (q := q) (by omega)
  omega

/-- Vanishing outside the region of definition: `K_{n, ℓ} = 0` whenever `n < ℓ`. -/
theorem siblingParamCount_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ) :
    siblingParamCount n ℓ = 0 := by
  cases n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ s =>
    exact siblingParamCount_eq_zero_of_le (Nat.succ_pos s) (by omega)

private lemma exists_le_mersenne_iff (n : ℕ) :
    (∃ m ≤ n, n = 2 ^ m - 1) ↔ ∃ m, n = 2 ^ m - 1 := by
  constructor
  · rintro ⟨m, _, h⟩
    exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    exact ⟨m, by omega, h⟩

/-- Base case `\label{bc0}`: `K_{n, 0} = 1` if `n = 2 ^ m - 1` for some `m ≤ n`, and `0`
otherwise (complete binary trees have zero non-isomorphic sibling pairs). -/
theorem siblingParamCount_zero_right (n : ℕ) :
    siblingParamCount n 0 = if ∃ m ≤ n, n = 2 ^ m - 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp
    | succ k =>
      rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr1 : 1 ≤ r := by omega
        have hk1 : k + 1 = 2 * r := by omega
        have hrec := two_mul_siblingParamCount_two_mul hr1 0
        simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero] at hrec
        have hnot : ¬ ∃ m ≤ 2 * r, 2 * r = 2 ^ m - 1 := by
          rintro ⟨m, _, hm⟩
          cases m with
          | zero => omega
          | succ m =>
            have hpow : 2 ≤ 2 ^ (m + 1) := by
              rw [pow_succ]
              have := Nat.one_le_two_pow (n := m)
              omega
            have hev : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; ring⟩
            rcases hev with ⟨u, hu⟩
            omega
        rw [hk1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        omega
      · have hk1 : k + 1 = 2 * r + 1 := by omega
        have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul r 0
        simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero,
          add_zero] at hrec
        have hiff : (∃ m ≤ 2 * r + 1, 2 * r + 1 = 2 ^ m - 1) ↔ (∃ m' ≤ r, r = 2 ^ m' - 1) := by
          rw [exists_le_mersenne_iff, exists_le_mersenne_iff]
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero => omega
            | succ m' =>
              refine ⟨m', ?_⟩
              have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
              have hpos := Nat.one_le_two_pow (n := m')
              omega
          · rintro ⟨m', rfl⟩
            refine ⟨m' + 1, ?_⟩
            have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
            have hpos := Nat.one_le_two_pow (n := m')
            omega
        rw [hk1]
        by_cases hex : ∃ m' ≤ r, r = 2 ^ m' - 1
        · have hex1 : ∃ m ≤ 2 * r + 1, 2 * r + 1 = 2 ^ m - 1 := hiff.mpr hex
          have ihr := ih r (by omega)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h] at ihr
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hex1 h]
          omega
        · have hex1 : ¬ ∃ m ≤ 2 * r + 1, 2 * r + 1 = 2 ^ m - 1 := mt hiff.mp hex
          have ihr := ih r (by omega)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex] at ihr
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex1]
          omega

/-- Unbounded characterization of `\label{bc0}`: `K_{n, 0} = 1` if and only if `n = 2 ^ m - 1`
for some `m : ℕ`. -/
theorem siblingParamCount_zero_right_eq_one_iff (n : ℕ) :
    siblingParamCount n 0 = 1 ↔ ∃ m : ℕ, n = 2 ^ m - 1 := by
  rw [siblingParamCount_zero_right, ← exists_le_mersenne_iff]
  split_ifs with h <;> simp [h]

/-- Unbounded vanishing characterization of `\label{bc0}`: `K_{n, 0} = 0` if and only if
`n ≠ 2 ^ m - 1` for every `m : ℕ`. -/
theorem siblingParamCount_zero_right_eq_zero_iff (n : ℕ) :
    siblingParamCount n 0 = 0 ↔ ∀ m : ℕ, n ≠ 2 ^ m - 1 := by
  rw [siblingParamCount_zero_right, ← not_exists, ← exists_le_mersenne_iff]
  split_ifs with h <;> simp [h]

/-- Base case `\label{bc3}` (for all `s ≥ 1`): `K_{s, s - 1} = 1` (trees of maximum depth have
all non-leaf internal nodes bearing non-isomorphic children). -/
theorem siblingParamCount_sub_one_of_pos {s : ℕ} (hs : 1 ≤ s) :
    siblingParamCount s (s - 1) = 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases eq_or_lt_of_le hs with rfl | hs2
    · rw [Nat.sub_self, siblingParamCount_zero_right_eq_one_iff]
      exact ⟨1, rfl⟩
    · have hconv :
          ∀ m ≥ 1,
            (∀ r, 1 ≤ r → r ≤ m → siblingParamCount r (r - 1) = 1) →
              ∑ k ∈ Finset.range (m + 1), ∑ v ∈ Finset.range m,
                siblingParamCount k v * siblingParamCount (m - k) (m - 1 - v) = 2 := by
        intro m hm ihm
        have hterm :
            ∀ k ∈ Finset.range (m + 1),
              ∑ v ∈ Finset.range m,
                siblingParamCount k v * siblingParamCount (m - k) (m - 1 - v) =
              if k = 0 ∨ k = m then 1 else 0 := by
          intro k hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hk0 : k = 0
          · subst hk0
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
            obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
            rw [Nat.add_comm 1 m', Finset.sum_range_succ']
            have hrest :
                ∑ x ∈ Finset.range m',
                  siblingParamCount 0 (x + 1) *
                    siblingParamCount (m' + 1 - 0) (m' + 1 - 1 - (x + 1)) = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by simp
            rw [hrest, zero_add, siblingParamCount_zero_zero, one_mul]
            simpa using ihm (m' + 1) (by omega) (by omega)
          · by_cases hkm : k = m
            · subst hkm
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, Nat.sub_self]
              obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
              rw [Nat.add_comm 1 m', Finset.sum_range_succ]
              have hrest :
                  ∑ x ∈ Finset.range m',
                    siblingParamCount (m' + 1) x * siblingParamCount 0 (m' + 1 - 1 - x) = 0 := by
                refine Finset.sum_eq_zero fun x hx ↦ ?_
                have hx' : x < m' := Finset.mem_range.mp hx
                have hsub : m' + 1 - 1 - x = (m' - 1 - x) + 1 := by omega
                rw [hsub, siblingParamCount_zero_succ, mul_zero]
              rw [hrest, zero_add, Nat.add_sub_cancel, Nat.sub_self, siblingParamCount_zero_zero,
                mul_one]
              simpa using ihm (m' + 1) (by omega) (by omega)
            · have hnot : ¬ (k = 0 ∨ k = m) := by
                rintro (rfl | rfl)
                · exact hk0 rfl
                · exact hkm rfl
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
              refine Finset.sum_eq_zero fun v hv ↦ ?_
              have hv' : v < m := Finset.mem_range.mp hv
              by_cases hkv : k ≤ v
              · rw [siblingParamCount_eq_zero_of_le (by omega) hkv, zero_mul]
              · have hmk : m - k ≤ m - 1 - v := by omega
                rw [siblingParamCount_eq_zero_of_le (by omega) hmk, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [Nat.add_comm 1 m', Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid :
            ∑ x ∈ Finset.range m',
              (if x + 1 = 0 ∨ x + 1 = m' + 1 then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx' : x < m' := Finset.mem_range.mp hx
          have hne : ¬ (x + 1 = 0 ∨ x + 1 = m' + 1) := by omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        rw [hmid]
        simp
      rcases Nat.even_or_odd s with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hn1 : 1 ≤ n := by omega
        have hs_eq : s = 2 * n := by omega
        have hrec := two_mul_siblingParamCount_two_mul hn1 (2 * n - 1)
        have hc := hconv (2 * n - 1) (by omega) (fun r hr1 hrm ↦ ih r (by omega) hr1)
        rw [show 2 * n - 1 + 1 = 2 * n by omega,
          show 2 * n - 1 - 1 = 2 * n - 2 by omega] at hc
        have hrec' :
            2 * siblingParamCount (2 * n) (2 * n - 1) =
              ∑ k ∈ Finset.range (2 * n), ∑ v ∈ Finset.range (2 * n - 1),
                siblingParamCount k v * siblingParamCount (2 * n - 1 - k) (2 * n - 2 - v) := by
          simpa [show 2 * n - 1 - 1 = 2 * n - 2 by omega] using hrec
        rw [hs_eq]
        omega
      · have hn1 : 1 ≤ n := by omega
        have hs_eq : s = 2 * n + 1 := by omega
        have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul n n
        have hdiag : siblingParamCount n n = 0 :=
          siblingParamCount_eq_zero_of_le (by omega) (le_refl n)
        have hc := hconv (2 * n) (by omega) (fun r hr1 hrm ↦ ih r (by omega) hr1)
        rw [hs_eq, Nat.add_sub_cancel]
        omega

/-- Base case `\label{bc3}` as stated for `s > 1`: `K_{s, s - 1} = 1`. -/
theorem siblingParamCount_sub_one {s : ℕ} (hs : 1 < s) :
    siblingParamCount s (s - 1) = 1 :=
  siblingParamCount_sub_one_of_pos (by omega)

/-! ### Table 1 (`\label{tbla}`): Exact Values for `0 ≤ n ≤ 11` -/

private def nextSiblingParamRow (rows : Array (Array ℕ)) : Array ℕ :=
  let m1 := rows.size
  let getK (r c : ℕ) : ℕ := (rows.getD r #[]).getD c 0
  Array.ofFn fun (ℓ : Fin (m1 + 1)) ↦
    if m1 % 2 == 0 then
      let n := m1 / 2
      (∑ k ∈ Finset.range (2 * n), ∑ v ∈ Finset.range ℓ.val,
        getK k v * getK (2 * n - 1 - k) (ℓ.val - 1 - v)) / 2
    else
      let n := (m1 - 1) / 2
      if ℓ.val % 2 == 0 then
        let l := ℓ.val / 2
        getK n l +
          (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * l),
            getK k v * getK (2 * n - k) (2 * l - 1 - v)) / 2
      else
        let l := ℓ.val / 2
        ((∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * l + 1),
          getK k v * getK (2 * n - k) (2 * l - v)) - getK n l) / 2

private def siblingParamDP : ℕ → Array (Array ℕ)
  | 0 => #[#[1]]
  | n + 1 =>
    let prev := siblingParamDP n
    prev.push (nextSiblingParamRow prev)

private lemma size_siblingParamDP (N : ℕ) : (siblingParamDP N).size = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [siblingParamDP, ih]

private lemma siblingParamDP_getD (N : ℕ) :
    ∀ r ≤ N, ∀ c, ((siblingParamDP N).getD r #[]).getD c 0 = siblingParamCount r c := by
  induction N with
  | zero =>
    intro r hr c
    have hr0 : r = 0 := by omega
    subst hr0
    cases c with
    | zero => simp [siblingParamDP, Array.getD]
    | succ c => simp [siblingParamDP, Array.getD]
  | succ N ih =>
    intro r hr c
    have hsize := size_siblingParamDP N
    rcases Nat.lt_or_eq_of_le hr with hlt | rfl
    · have hrN : r ≤ N := by omega
      have hlt' : r < (siblingParamDP N).size := by omega
      have hlt_push : r < (siblingParamDP N).size + 1 := by omega
      have hrow :
          ((siblingParamDP N).push (nextSiblingParamRow (siblingParamDP N))).getD r #[] =
            (siblingParamDP N).getD r #[] := by
        simpa [Array.getD, hlt', hlt_push] using Array.getElem_push_lt hlt'
      rw [siblingParamDP, hrow]
      exact ih r hrN c
    · have hrow :
          ((siblingParamDP N).push (nextSiblingParamRow (siblingParamDP N))).getD (N + 1) #[] =
            nextSiblingParamRow (siblingParamDP N) := by
        simp [Array.getD, ← hsize]
      rw [siblingParamDP, hrow]
      by_cases hc : c < N + 1 + 1
      · have hofFn :
            (nextSiblingParamRow (siblingParamDP N)).getD c 0 =
              (nextSiblingParamRow (siblingParamDP N))[c]'(by
                simp [nextSiblingParamRow, hsize]; omega) := by
          simp [Array.getD, nextSiblingParamRow, hsize, hc]
        rw [hofFn]
        simp only [nextSiblingParamRow, hsize, Array.getElem_ofFn]
        rcases Nat.even_or_odd (N + 1) with ⟨n₀, hn₀⟩ | ⟨n₀, hn₀⟩
        · have hn₀1 : 1 ≤ n₀ := by omega
          have hN1 : N + 1 = 2 * n₀ := by omega
          have hmod : ((2 * n₀) % 2 == 0) = true := by simp [Nat.mul_mod_right]
          simp only [hN1, hmod, ↓reduceIte]
          have hdiv : (2 * n₀) / 2 = n₀ := by omega
          rw [hdiv]
          have hcongr :
              (∑ k ∈ Finset.range (2 * n₀), ∑ v ∈ Finset.range c,
                ((siblingParamDP N).getD k #[]).getD v 0 *
                  ((siblingParamDP N).getD (2 * n₀ - 1 - k) #[]).getD (c - 1 - v) 0) =
              2 * siblingParamCount (2 * n₀) c := by
            rw [two_mul_siblingParamCount_two_mul hn₀1 c]
            refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            have hk' : k < 2 * n₀ := Finset.mem_range.mp hk
            rw [ih k (by omega) v, ih (2 * n₀ - 1 - k) (by omega) (c - 1 - v)]
          rw [hcongr, Nat.mul_div_right _ (by omega : 0 < 2)]
        · have hN1 : N + 1 = 2 * n₀ + 1 := by omega
          have hmod : ((2 * n₀ + 1) % 2 == 0) = false := by
            have : (2 * n₀ + 1) % 2 = 1 := by omega
            simp [this]
          simp only [hN1, hmod, Bool.false_eq_true, ↓reduceIte]
          have hdiv : (2 * n₀ + 1 - 1) / 2 = n₀ := by omega
          rw [hdiv]
          rcases Nat.even_or_odd c with ⟨l₀, hl₀⟩ | ⟨l₀, hl₀⟩
          · have hc_eq : c = 2 * l₀ := by omega
            have hcmod : ((2 * l₀) % 2 == 0) = true := by simp [Nat.mul_mod_right]
            simp only [hc_eq, hcmod, ↓reduceIte]
            have hcdiv : (2 * l₀) / 2 = l₀ := by omega
            rw [hcdiv, ih n₀ (by omega) l₀]
            have hcongr :
                (∑ k ∈ Finset.range (2 * n₀ + 1), ∑ v ∈ Finset.range (2 * l₀),
                  ((siblingParamDP N).getD k #[]).getD v 0 *
                    ((siblingParamDP N).getD (2 * n₀ - k) #[]).getD (2 * l₀ - 1 - v) 0) =
                2 * (siblingParamCount (2 * n₀ + 1) (2 * l₀) - siblingParamCount n₀ l₀) := by
              have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul n₀ l₀
              have hsum_eq :
                  ∑ k ∈ Finset.range (2 * n₀ + 1), ∑ v ∈ Finset.range (2 * l₀),
                    ((siblingParamDP N).getD k #[]).getD v 0 *
                      ((siblingParamDP N).getD (2 * n₀ - k) #[]).getD (2 * l₀ - 1 - v) 0 =
                  ∑ k ∈ Finset.range (2 * n₀ + 1), ∑ v ∈ Finset.range (2 * l₀),
                    siblingParamCount k v * siblingParamCount (2 * n₀ - k) (2 * l₀ - 1 - v) := by
                refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                have hk' : k < 2 * n₀ + 1 := Finset.mem_range.mp hk
                rw [ih k (by omega) v, ih (2 * n₀ - k) (by omega) (2 * l₀ - 1 - v)]
              rw [hsum_eq]
              omega
            have hle_diag :
                siblingParamCount n₀ l₀ ≤ siblingParamCount (2 * n₀ + 1) (2 * l₀) := by
              have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul n₀ l₀
              omega
            rw [hcongr, Nat.mul_div_right _ (by omega : 0 < 2), Nat.add_sub_of_le hle_diag]
          · have hc_eq : c = 2 * l₀ + 1 := by omega
            have hcmod : ((2 * l₀ + 1) % 2 == 0) = false := by
              have : (2 * l₀ + 1) % 2 = 1 := by omega
              simp [this]
            simp only [hc_eq, hcmod, Bool.false_eq_true, ↓reduceIte]
            have hcdiv : (2 * l₀ + 1) / 2 = l₀ := by omega
            rw [hcdiv, ih n₀ (by omega) l₀]
            have hsum_eq :
                ∑ k ∈ Finset.range (2 * n₀ + 1), ∑ v ∈ Finset.range (2 * l₀ + 1),
                  ((siblingParamDP N).getD k #[]).getD v 0 *
                    ((siblingParamDP N).getD (2 * n₀ - k) #[]).getD (2 * l₀ - v) 0 =
                ∑ k ∈ Finset.range (2 * n₀ + 1), ∑ v ∈ Finset.range (2 * l₀ + 1),
                  siblingParamCount k v * siblingParamCount (2 * n₀ - k) (2 * l₀ - v) := by
              refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              have hk' : k < 2 * n₀ + 1 := Finset.mem_range.mp hk
              rw [ih k (by omega) v, ih (2 * n₀ - k) (by omega) (2 * l₀ - v)]
            rw [hsum_eq]
            have hrec := two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n₀ l₀
            omega
      · have hgt : N + 1 < c := by omega
        simp [Array.getD, nextSiblingParamRow, hsize, hc, siblingParamCount_eq_zero_of_lt hgt]

/-- Fast dynamic-programming evaluator for `siblingParamCount n ℓ`. -/
def siblingParamCountEval (n ℓ : ℕ) : ℕ :=
  ((siblingParamDP n).getD n #[]).getD ℓ 0

/-- `siblingParamCountEval` agrees everywhere with `siblingParamCount`. -/
theorem siblingParamCountEval_eq (n ℓ : ℕ) :
    siblingParamCountEval n ℓ = siblingParamCount n ℓ :=
  siblingParamDP_getD n n (le_refl n) ℓ

/-- Exact rows `0 ≤ n ≤ 11` of Table 1 (`\label{tbla}`) for `K_{n, ℓ}` (`0 ≤ ℓ ≤ n`). -/
def siblingParamTable1 : Array (Array ℕ) :=
  #[#[1],
    #[1, 0],
    #[0, 1, 0],
    #[1, 0, 1, 0],
    #[0, 1, 1, 1, 0],
    #[0, 1, 2, 2, 1, 0],
    #[0, 0, 3, 3, 4, 1, 0],
    #[1, 0, 1, 7, 7, 6, 1, 0],
    #[0, 1, 1, 6, 14, 14, 9, 1, 0],
    #[0, 1, 3, 4, 21, 28, 28, 12, 1, 0],
    #[0, 0, 3, 8, 17, 54, 58, 50, 16, 1, 0],
    #[0, 1, 2, 9, 27, 61, 126, 119, 85, 20, 1, 0]]

private lemma siblingParamDP_11_eq_table1 : siblingParamDP 11 = siblingParamTable1 := by
  decide

/-- Verification of every entry of Table 1 (`\label{tbla}`, `0 ≤ n ≤ 11`, `0 ≤ ℓ ≤ 11`, with
entries for `ℓ > n` equal to `0`). -/
theorem siblingParamCount_table1 {n : ℕ} (hn : n ≤ 11) (ℓ : ℕ) :
    siblingParamCount n ℓ = (siblingParamTable1.getD n #[]).getD ℓ 0 := by
  rw [← siblingParamDP_getD 11 n hn ℓ, siblingParamDP_11_eq_table1]

/-! ### Row-Sum Identities and Tightened Summation Bounds -/

/-- Weighted row-sum identity `C_n = ∑_{k=0}^n 2^k K_{n, k}` relating Catalan numbers to
`siblingParamCount` via flip-isomorphism equivalence class sizes `2 ^ k`. -/
theorem catalan_eq_sum_two_pow_mul_siblingParamCount (n : ℕ) :
    catalan n = ∑ k ∈ Finset.range (n + 1), 2 ^ k * siblingParamCount n k := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  have hmaps_q : ∀ t ∈ BinaryTree.treesOfNumNodesEq n,
      (⟦t⟧ : Quotient (flipSetoid Unit)) ∈ nonIsoBinaryTreeClasses n := by
    intro t ht
    rw [mem_nonIsoBinaryTreeClasses_iff, qNumNodes_mk]
    exact BinaryTree.mem_treesOfNumNodesEq.mp ht
  rw [Finset.card_eq_sum_card_fiberwise hmaps_q]
  have hfib_card :
      ∀ q ∈ nonIsoBinaryTreeClasses n,
        #((BinaryTree.treesOfNumNodesEq n).filter
          fun t ↦ (⟦t⟧ : Quotient (flipSetoid Unit)) = q) =
          2 ^ qNumNonIsoSiblings q := by
    intro q hq
    have hqn : qNumNodes q = n := mem_nonIsoBinaryTreeClasses_iff.mp hq
    induction q using Quotient.ind with
    | _ t₀ =>
      rw [qNumNodes_mk] at hqn
      have hset :
          ((BinaryTree.treesOfNumNodesEq n).filter
            fun t ↦ (⟦t⟧ : Quotient (flipSetoid Unit)) = ⟦t₀⟧) = flipIsoClass t₀ := by
        ext t
        simp only [Finset.mem_filter, BinaryTree.mem_treesOfNumNodesEq, quotient_mk_eq_iff,
          mem_flipIsoClass_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.numNodes_eq.trans hqn, h⟩⟩
      rw [hset, card_flipIsoClass_eq_two_pow, qNumNonIsoSiblings_mk]
  rw [Finset.sum_congr rfl hfib_card]
  have hmaps_k :
      ∀ q ∈ nonIsoBinaryTreeClasses n, qNumNonIsoSiblings q ∈ Finset.range (n + 1) := by
    intro q hq
    rw [Finset.mem_range]
    have hle := qNumNonIsoSiblings_le_qNumNodes q
    have hqn := mem_nonIsoBinaryTreeClasses_iff.mp hq
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ x ∈ (nonIsoBinaryTreeClasses n).filter (fun q ↦ qNumNonIsoSiblings q = k),
        2 ^ qNumNonIsoSiblings x =
      ∑ _ ∈ nonIsoBinaryTreeClassesWithSiblings n k, 2 ^ k := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [(Finset.mem_filter.mp hq).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_nonIsoBinaryTreeClassesWithSiblings, mul_comm]

/-- Unweighted row-sum identity `B_n = ∑_{k=0}^n K_{n, k}` relating Wedderburn-Etherington numbers
to `siblingParamCount`. -/
theorem wedderburnEtherington_eq_sum_siblingParamCount (n : ℕ) :
    wedderburnEtherington n = ∑ k ∈ Finset.range (n + 1), siblingParamCount n k := by
  rw [← card_nonIsoBinaryTreeClasses]
  have hmaps_k :
      ∀ q ∈ nonIsoBinaryTreeClasses n, qNumNonIsoSiblings q ∈ Finset.range (n + 1) := by
    intro q hq
    rw [Finset.mem_range]
    have hle := qNumNonIsoSiblings_le_qNumNodes q
    have hqn := mem_nonIsoBinaryTreeClasses_iff.mp hq
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact card_nonIsoBinaryTreeClassesWithSiblings n k

private lemma sum_range_siblingParamCount_eq_Icc_nat {M L k : ℕ} (hk : k ≤ M) :
    ∑ v ∈ Finset.range (L + 1),
      siblingParamCount k v * siblingParamCount (M - k) (L - v) =
    ∑ v ∈ Finset.Icc (k + L - M) (min L k),
      siblingParamCount k v * siblingParamCount (M - k) (L - v) := by
  symm
  refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hv
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hv
    rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hlo | hhi
    · have hlt : M - k < L - v := by omega
      rw [siblingParamCount_eq_zero_of_lt hlt, mul_zero]
    · have hlt : k < v := by omega
      rw [siblingParamCount_eq_zero_of_lt hlt, zero_mul]

private lemma sum_Icc_nat_eq_sum_Icc_int (M L k : ℕ) :
    ∑ v ∈ Finset.Icc (k + L - M) (min L k),
      siblingParamCount k v * siblingParamCount (M - k) (L - v) =
    ∑ v ∈ Finset.Icc (max (0 : ℤ) ((k : ℤ) + L - M)) (min (L : ℤ) k),
      siblingParamCount k v.toNat * siblingParamCount (M - k) (L - v.toNat) := by
  refine Finset.sum_bij (fun (v : ℕ) _ ↦ (v : ℤ)) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_Icc] at hv ⊢
    omega
  · intro v₁ _ v₂ _ h
    exact Int.ofNat.inj h
  · intro z hz
    rw [Finset.mem_Icc] at hz
    have hz0 : 0 ≤ z := le_trans (le_max_left _ _) hz.1
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz0⟩
    rw [Finset.mem_Icc]
    omega
  · intro v _
    simp

/-- Tightened summation bounds for `2 * K_{2n, ℓ}` (`n ≥ 1`, valid for all `ℓ ≥ 0` with `ℤ`
interval endpoints matching Footnote 1). -/
theorem two_mul_siblingParamCount_two_mul_tight_int {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    2 * siblingParamCount (2 * n) ℓ =
      ∑ k ∈ Finset.range (2 * n),
        ∑ v ∈ Finset.Icc (max (0 : ℤ) ((ℓ : ℤ) + k - 2 * n)) (min ((ℓ : ℤ) - 1) k),
          siblingParamCount k v.toNat *
            siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v.toNat) := by
  rw [two_mul_siblingParamCount_two_mul hn ℓ]
  cases ℓ with
  | zero =>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  | succ L =>
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ 2 * n - 1 := by
      have := Finset.mem_range.mp hk
      omega
    simp only [Nat.add_sub_cancel]
    rw [sum_range_siblingParamCount_eq_Icc_nat hk', sum_Icc_nat_eq_sum_Icc_int]
    congr 1
    congr 1 <;> push_cast <;> omega

/-- Rational tightened-bound recurrence for `K_{2n, ℓ}` (`n ≥ 1`, valid for all `ℓ ≥ 0` with `ℤ`
interval endpoints). -/
theorem rat_siblingParamCount_two_mul_tight_int {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    (siblingParamCount (2 * n) ℓ : ℚ) =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n),
        ∑ v ∈ Finset.Icc (max (0 : ℤ) ((ℓ : ℤ) + k - 2 * n)) (min ((ℓ : ℤ) - 1) k),
          (siblingParamCount k v.toNat : ℚ) *
            (siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v.toNat) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_two_mul_tight_int hn ℓ)
  push_cast at h
  linarith

/-- Tightened `ℕ`-indexed summation bounds for `2 * K_{2n, ℓ}` when `n ≥ 1` and `ℓ ≥ 1`. -/
theorem two_mul_siblingParamCount_two_mul_tight {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    2 * siblingParamCount (2 * n) ℓ =
      ∑ k ∈ Finset.range (2 * n),
        ∑ v ∈ Finset.Icc (ℓ + k - 2 * n) (min (ℓ - 1) k),
          siblingParamCount k v * siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v) := by
  rw [two_mul_siblingParamCount_two_mul hn ℓ]
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_comm 1 L]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ 2 * n - 1 := by
    have := Finset.mem_range.mp hk
    omega
  simp only [Nat.add_sub_cancel]
  rw [sum_range_siblingParamCount_eq_Icc_nat hk']
  have hsub : k + L - (2 * n - 1) = L + 1 + k - 2 * n := by omega
  rw [hsub]

/-- Rational `ℕ`-indexed tightened-bound recurrence for `K_{2n, ℓ}` when `n ≥ 1` and `ℓ ≥ 1`. -/
theorem rat_siblingParamCount_two_mul_tight {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    (siblingParamCount (2 * n) ℓ : ℚ) =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n),
        ∑ v ∈ Finset.Icc (max 0 (ℓ + k - 2 * n)) (min (ℓ - 1) k),
          (siblingParamCount k v : ℚ) *
            (siblingParamCount (2 * n - 1 - k) (ℓ - 1 - v) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_two_mul_tight hn hℓ)
  push_cast at h
  simp only [Nat.zero_max]
  linarith

/-- Tightened summation bounds for `2 * K_{2n+1, 2ℓ}` (valid for all `n, ℓ ≥ 0` with `ℤ` interval
endpoints). -/
theorem two_mul_siblingParamCount_odd_even_tight_int (n ℓ : ℕ) :
    2 * siblingParamCount (2 * n + 1) (2 * ℓ) =
      2 * siblingParamCount n ℓ +
        ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (max (0 : ℤ) ((k : ℤ) + 2 * ℓ - 2 * n - 1))
              (min (2 * (ℓ : ℤ) - 1) k),
            siblingParamCount k v.toNat *
              siblingParamCount (2 * n - k) (2 * ℓ - 1 - v.toNat) := by
  rw [two_mul_siblingParamCount_two_mul_add_one_two_mul n ℓ]
  congr 1
  cases ℓ with
  | zero =>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  | succ l =>
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2l : 2 * (l + 1) = (2 * l + 1) + 1 := by omega
    rw [h2l]
    simp only [Nat.add_sub_cancel]
    rw [sum_range_siblingParamCount_eq_Icc_nat hk', sum_Icc_nat_eq_sum_Icc_int]
    congr 1
    congr 1 <;> push_cast <;> omega

/-- Rational tightened-bound recurrence for `K_{2n+1, 2ℓ}` (valid for all `n, ℓ ≥ 0` with `ℤ`
interval endpoints). -/
theorem rat_siblingParamCount_odd_even_tight_int (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ) : ℚ) =
      (siblingParamCount n ℓ : ℚ) +
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (max (0 : ℤ) ((k : ℤ) + 2 * ℓ - 2 * n - 1))
              (min (2 * (ℓ : ℤ) - 1) k),
            (siblingParamCount k v.toNat : ℚ) *
              (siblingParamCount (2 * n - k) (2 * ℓ - 1 - v.toNat) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_odd_even_tight_int n ℓ)
  push_cast at h
  linarith

/-- Tightened `ℕ`-indexed summation bounds for `2 * K_{2n+1, 2ℓ}` when `ℓ ≥ 1`. -/
theorem two_mul_siblingParamCount_odd_even_tight {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 * siblingParamCount (2 * n + 1) (2 * ℓ) =
      2 * siblingParamCount n ℓ +
        ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (k + 2 * ℓ - 2 * n - 1) (min (2 * ℓ - 1) k),
            siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - 1 - v) := by
  rw [two_mul_siblingParamCount_two_mul_add_one_two_mul n ℓ]
  congr 1
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2l : 2 * (1 + l) = (2 * l + 1) + 1 := by omega
  rw [h2l]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_siblingParamCount_eq_Icc_nat hk']
  have hsub : k + (2 * l + 1) - 2 * n = k + ((2 * l + 1) + 1) - 2 * n - 1 := by omega
  rw [hsub]

/-- Rational `ℕ`-indexed tightened-bound recurrence for `K_{2n+1, 2ℓ}` when `ℓ ≥ 1`. -/
theorem rat_siblingParamCount_odd_even_tight {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ) : ℚ) =
      (siblingParamCount n ℓ : ℚ) +
        (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (max 0 (k + 2 * ℓ - 2 * n - 1)) (min (2 * ℓ - 1) k),
            (siblingParamCount k v : ℚ) *
              (siblingParamCount (2 * n - k) (2 * ℓ - 1 - v) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_odd_even_tight (n := n) hℓ)
  push_cast at h
  simp only [Nat.zero_max]
  linarith

/-- Tightened `ℕ`-indexed summation bounds for `2 * K_{2n+1, 2ℓ+1} + K_{n, ℓ}` (valid for all
`n, ℓ ≥ 0`). -/
theorem two_mul_siblingParamCount_odd_odd_tight (n ℓ : ℕ) :
    2 * siblingParamCount (2 * n + 1) (2 * ℓ + 1) + siblingParamCount n ℓ =
      ∑ k ∈ Finset.range (2 * n + 1),
        ∑ v ∈ Finset.Icc (k + 2 * ℓ - 2 * n) (min (2 * ℓ) k),
          siblingParamCount k v * siblingParamCount (2 * n - k) (2 * ℓ - v) := by
  rw [two_mul_siblingParamCount_two_mul_add_one_two_mul_add_one n ℓ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact sum_range_siblingParamCount_eq_Icc_nat hk'

/-- Rational `ℕ`-indexed tightened-bound recurrence for `K_{2n+1, 2ℓ+1}` (valid for all
`n, ℓ ≥ 0`). -/
theorem rat_siblingParamCount_odd_odd_tight (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ + 1) : ℚ) =
      (1 / 2 : ℚ) * (-(siblingParamCount n ℓ : ℚ) +
        ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (max 0 (k + 2 * ℓ - 2 * n)) (min (2 * ℓ) k),
            (siblingParamCount k v : ℚ) * (siblingParamCount (2 * n - k) (2 * ℓ - v) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_siblingParamCount_odd_odd_tight n ℓ)
  push_cast at h
  simp only [Nat.zero_max]
  linarith

/-- Rational `ℤ`-indexed tightened-bound recurrence for `K_{2n+1, 2ℓ+1}` (valid for all
`n, ℓ ≥ 0`). -/
theorem rat_siblingParamCount_odd_odd_tight_int (n ℓ : ℕ) :
    (siblingParamCount (2 * n + 1) (2 * ℓ + 1) : ℚ) =
      (1 / 2 : ℚ) * (-(siblingParamCount n ℓ : ℚ) +
        ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.Icc (max (0 : ℤ) ((k : ℤ) + 2 * ℓ - 2 * n)) (min (2 * (ℓ : ℤ)) k),
            (siblingParamCount k v.toNat : ℚ) *
              (siblingParamCount (2 * n - k) (2 * ℓ - v.toNat) : ℚ)) := by
  rw [rat_siblingParamCount_odd_odd_tight n ℓ]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnat := sum_Icc_nat_eq_sum_Icc_int (2 * n) (2 * ℓ) k
  have hcast := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast at hcast
  simp only [Nat.zero_max]
  exact hcast

end RecurrenceAndCombinatorics

end Papers.arxiv_2503_02663
