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

public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2503_02663.Defs

import Mathlib.Tactic.Positivity

/-!
# Ordered Binary Trees and Rooted Non-Isomorphic Binary Trees (`B_n` and `G(s)`)

This module formalizes Sections `\label{OBT}` and `\label{NIBT}` of David Serena and
William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating
Functions* (`arXiv:2503.02663`, https://arxiv.org/abs/2503.02663):

1. Ordered binary trees and the Catalan generating function `F(z)` (`\label{GFE0}`):
   recurrence `C_n = ∑_{k=0}^{n-1} C_{n-1-k} C_k`, closed form `C_n = (1/(n+1)) * choose (2n) n`,
   quadratic functional equation `z F(z)^2 = F(z) - 1`, uniqueness, and closed-form square-root
   identity `2 z F(z) = 1 - sqrt(1 - 4 z)`.
2. Rooted non-isomorphic binary trees (Wedderburn-Etherington numbers `B_n`), combinatorial
   connection to `Quotient (flipSetoid Unit)`, and generating functions `G(s)`, `H(s)`, `I(s)`:
   parity recurrences for `B_{2n}` and `B_{2n+1}`, splitting `G(s) = H(s^2) + s I(s^2)`,
   coupled equations `H(s) = 1 + s I(s) H(s)` and `I(s) = (1/2)(G(s) + s I(s)^2 + H(s)^2)`,
   and Etherington's functional equation `G(s) = 1 + (s/2)(G(s)^2 + G(s^2))` (`\label{GFE}`).

## Main declarations

* Ordered binary trees (Section 2):
  `Papers.arxiv_2503_02663.catalan_rec_of_pos`,
  `Papers.arxiv_2503_02663.card_treesOfNumNodesEq_rec_of_pos`,
  `Papers.arxiv_2503_02663.rat_catalan_eq_div_mul_centralBinom`,
  `Papers.arxiv_2503_02663.rat_catalan_eq_choose`,
  `Papers.arxiv_2503_02663.orderedBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.X_mul_orderedBinaryTreeSeries_sq`,
  `Papers.arxiv_2503_02663.orderedBinaryTreeSeries_eq_one_add`,
  `Papers.arxiv_2503_02663.orderedBinaryTreeSeries_unique`,
  `Papers.arxiv_2503_02663.two_mul_X_mul_orderedBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.sq_sub_one_sub_two_mul_X_mul_orderedBinaryTreeSeries`.
* Wedderburn-Etherington numbers `B_n` and combinatorial class counts (Section 3):
  `Papers.arxiv_2503_02663.wedderburnEtherington`,
  `Papers.arxiv_2503_02663.wedderburnEtherington_zero`,
  `Papers.arxiv_2503_02663.wedderburnEtherington_one`,
  `Papers.arxiv_2503_02663.two_mul_wedderburnEtherington_two_mul`,
  `Papers.arxiv_2503_02663.two_mul_wedderburnEtherington_two_mul_add_one`,
  `Papers.arxiv_2503_02663.rat_wedderburnEtherington_two_mul`,
  `Papers.arxiv_2503_02663.rat_wedderburnEtherington_two_mul_add_one`,
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeClasses`,
  `Papers.arxiv_2503_02663.card_nonIsoBinaryTreeClasses`.
* Generating functions `G(s)`, `H(s)`, `I(s)` (Section 3.2, Eq. (2)):
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.evenNonIsoBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.oddNonIsoBinaryTreeSeries`,
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeSeries_eq_even_add_odd`,
  `Papers.arxiv_2503_02663.evenNonIsoBinaryTreeSeries_eq`,
  `Papers.arxiv_2503_02663.oddNonIsoBinaryTreeSeries_eq`,
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeSeries_functional_eq`,
  `Papers.arxiv_2503_02663.nonIsoBinaryTreeSeries_unique`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663`):
* Section 2 (lines 136–173, Eq. (1)).
* Section 3 (lines 174–340, Section 3.2 and Eq. (2); see `README.md#formalization-notes` and
  `CombinatorialBridges.lean` for line 295).
-/

@[expose] public section

open Finset

open Finset.HasAntidiagonal.antidiagonal (fst_le snd_le)

namespace Papers.arxiv_2503_02663

/-! ### Section 2: Ordered Binary Trees and Catalan Generating Function -/

section OrderedBinaryTrees

/-- For every `n ≥ 1`, the `n`-th Catalan number satisfies the convolution recurrence
`catalan n = ∑ k ∈ Finset.range n, catalan (n - 1 - k) * catalan k`. -/
theorem catalan_rec_of_pos {n : ℕ} (hn : 1 ≤ n) :
    catalan n = ∑ k ∈ Finset.range n, catalan (n - 1 - k) * catalan k := by
  cases n with
  | zero => simp at hn
  | succ m =>
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun k ↦ catalan k * catalan (m - k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel, mul_comm]

/-- Combinatorial recurrence for the number of ordered binary trees on `n ≥ 1` internal nodes. -/
theorem card_treesOfNumNodesEq_rec_of_pos {n : ℕ} (hn : 1 ≤ n) :
    #(BinaryTree.treesOfNumNodesEq n) =
      ∑ k ∈ Finset.range n,
        #(BinaryTree.treesOfNumNodesEq (n - 1 - k)) * #(BinaryTree.treesOfNumNodesEq k) := by
  simp only [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  exact catalan_rec_of_pos hn

/-- Rational formula for the `n`-th Catalan number in terms of the central binomial coefficient. -/
theorem rat_catalan_eq_div_mul_centralBinom (n : ℕ) :
    (catalan n : ℚ) = (1 / ((n : ℚ) + 1)) * (Nat.centralBinom n : ℚ) := by
  have hmul : ((n : ℚ) + 1) * (catalan n : ℚ) = (Nat.centralBinom n : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Rational closed-form formula `C_n = (1 / (n + 1)) * choose (2 * n) n` for Catalan numbers. -/
theorem rat_catalan_eq_choose (n : ℕ) :
    (catalan n : ℚ) = (1 / ((n : ℚ) + 1)) * ((2 * n).choose n : ℚ) := by
  rw [rat_catalan_eq_div_mul_centralBinom, Nat.centralBinom_eq_two_mul_choose]

/-- The ordinary generating function `F(z) = ∑_{n ≥ 0} C_n z^n` of ordered binary trees over `ℚ`. -/
noncomputable def orderedBinaryTreeSeries : PowerSeries ℚ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)

/-- Definitional unfolding of `orderedBinaryTreeSeries`. -/
theorem orderedBinaryTreeSeries_def :
    orderedBinaryTreeSeries = PowerSeries.catalanSeries.map (Nat.castRingHom ℚ) :=
  rfl

/-- The `n`-th coefficient of `orderedBinaryTreeSeries` is the `n`-th Catalan number. -/
@[simp, grind =]
theorem coeff_orderedBinaryTreeSeries (n : ℕ) :
    PowerSeries.coeff n orderedBinaryTreeSeries = (catalan n : ℚ) := by
  rw [orderedBinaryTreeSeries_def, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]
  simp

/-- The constant coefficient of `orderedBinaryTreeSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_orderedBinaryTreeSeries :
    PowerSeries.constantCoeff orderedBinaryTreeSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, orderedBinaryTreeSeries_def,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.catalanSeries_constantCoeff, map_one]

/-- The `n`-th coefficient of `orderedBinaryTreeSeries` equals the cardinality of
`BinaryTree.treesOfNumNodesEq n`. -/
theorem coeff_orderedBinaryTreeSeries_eq_card (n : ℕ) :
    PowerSeries.coeff n orderedBinaryTreeSeries = (#(BinaryTree.treesOfNumNodesEq n) : ℚ) := by
  rw [coeff_orderedBinaryTreeSeries, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Quadratic functional equation `X * F^2 = F - 1` (`\label{GFE0}`) for the ordered binary tree
generating function. -/
theorem X_mul_orderedBinaryTreeSeries_sq :
    PowerSeries.X * orderedBinaryTreeSeries ^ 2 = orderedBinaryTreeSeries - 1 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  rw [← orderedBinaryTreeSeries_def] at h
  linear_combination h

/-- Fixed-point form `F = 1 + X * F^2` of the ordered binary tree generating function equation. -/
theorem orderedBinaryTreeSeries_eq_one_add :
    orderedBinaryTreeSeries = 1 + PowerSeries.X * orderedBinaryTreeSeries ^ 2 := by
  linear_combination -X_mul_orderedBinaryTreeSeries_sq

/-- Uniqueness of solutions `F : PowerSeries ℚ` to the functional equation `X * F^2 = F - 1`. -/
theorem orderedBinaryTreeSeries_unique {F : PowerSeries ℚ}
    (hF : PowerSeries.X * F ^ 2 = F - 1) : F = orderedBinaryTreeSeries := by
  have hF' : F = 1 + F ^ 2 * PowerSeries.X := by linear_combination -hF
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hF'
      simp only [map_add, PowerSeries.coeff_one, ↓reduceIte,
        PowerSeries.coeff_zero_mul_X, add_zero] at h0
      rw [h0, coeff_orderedBinaryTreeSeries, catalan_zero, Nat.cast_one]
    | succ n =>
      have hs_eq : orderedBinaryTreeSeries = 1 + orderedBinaryTreeSeries ^ 2 * PowerSeries.X := by
        linear_combination -X_mul_orderedBinaryTreeSeries_sq
      have hn := congrArg (PowerSeries.coeff (n + 1)) hF'
      have hs := congrArg (PowerSeries.coeff (n + 1)) hs_eq
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_mul_X, sq, PowerSeries.coeff_mul] at hn hs
      rw [hn, hs]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hi : ij.1 < n + 1 := Nat.lt_succ_of_le (fst_le hij)
      have hj : ij.2 < n + 1 := Nat.lt_succ_of_le (snd_le hij)
      rw [ih ij.1 hi, ih ij.2 hj]

/-- Closed-form square-root identity `2 * X * F = 1 - posSqrt (1 - 4 * X)` for the ordered binary
tree generating function over `ℚ`. -/
theorem two_mul_X_mul_orderedBinaryTreeSeries :
    2 * PowerSeries.X * orderedBinaryTreeSeries =
      1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X) := by
  rw [PowerSeries.posSqrt_one_sub_four_mul_X (R := ℚ), ← orderedBinaryTreeSeries_def]
  ring

/-- Squaring relation `(1 - 2 * X * F)^2 = 1 - 4 * X` for the ordered binary tree generating
function. -/
theorem sq_sub_one_sub_two_mul_X_mul_orderedBinaryTreeSeries :
    (1 - 2 * PowerSeries.X * orderedBinaryTreeSeries) ^ 2 = 1 - 4 * PowerSeries.X := by
  linear_combination 4 * PowerSeries.X * X_mul_orderedBinaryTreeSeries_sq

end OrderedBinaryTrees

/-! ### Section 3: Wedderburn-Etherington Numbers `B_n` and Generating Functions `G(s), H(s)` -/

section WedderburnEtherington

private lemma even_sum_wedderburn (f : ℕ → ℕ) (n : ℕ) :
    Even (∑ k ∈ Finset.range (2 * n), f (2 * n - 1 - k) * f k) := by
  have hsplit :
      ∑ k ∈ Finset.range (2 * n), f (2 * n - 1 - k) * f k =
        2 * ∑ k ∈ Finset.range n, f (2 * n - 1 - k) * f k := by
    have h2n : 2 * n = n + n := Nat.two_mul n
    rw [h2n, Finset.sum_range_add]
    have hsec :
        ∑ x ∈ Finset.range n, f (n + n - 1 - (n + x)) * f (n + x) =
          ∑ k ∈ Finset.range n, f (n + n - 1 - k) * f k := by
      rw [← Finset.sum_range_reflect (fun k ↦ f (n + n - 1 - k) * f k) n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have heq1 : n + n - 1 - (n + x) = n - 1 - x := by omega
      have heq2 : n + n - 1 - (n - 1 - x) = n + x := by omega
      rw [heq1, heq2, mul_comm]
    omega
  exact ⟨∑ k ∈ Finset.range n, f (2 * n - 1 - k) * f k, by omega⟩

private lemma even_sum_odd_wedderburn (f : ℕ → ℕ) (n : ℕ) :
    Even ((∑ k ∈ Finset.range (2 * n + 1), f (2 * n - k) * f k) + f n) := by
  have hsplit :
      (∑ k ∈ Finset.range (2 * n + 1), f (2 * n - k) * f k) + f n =
        2 * (∑ k ∈ Finset.range n, f (2 * n - k) * f k) + f n * (f n + 1) := by
    rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
    have hmid : f (2 * n - n) * f n = f n * f n := by
      rw [show 2 * n - n = n by omega]
    have hsec :
        ∑ x ∈ Finset.range n, f (2 * n - (n + 1 + x)) * f (n + 1 + x) =
          ∑ k ∈ Finset.range n, f (2 * n - k) * f k := by
      rw [← Finset.sum_range_reflect (fun k ↦ f (2 * n - k) * f k) n]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x < n := Finset.mem_range.mp hx
      have heq1 : 2 * n - (n + 1 + x) = n - 1 - x := by omega
      have heq2 : 2 * n - (n - 1 - x) = n + 1 + x := by omega
      rw [heq1, heq2, mul_comm]
    rw [hmid, hsec]
    ring
  rw [hsplit]
  exact Even.add (even_two_mul _) (Nat.even_mul_succ_self (f n))

/-- The Wedderburn-Etherington numbers `B_n`, counting rooted non-isomorphic binary trees with
`n` internal nodes (`\label{NIBT}`). -/
def wedderburnEtherington : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    if Even (n + 2) then
      (∑ k ∈ (Finset.range (n + 2)).attach,
        wedderburnEtherington (n + 1 - k.1) * wedderburnEtherington k.1) / 2
    else
      ((∑ k ∈ (Finset.range (n + 2)).attach,
        wedderburnEtherington (n + 1 - k.1) * wedderburnEtherington k.1) +
        wedderburnEtherington ((n + 1) / 2)) / 2
decreasing_by
  · simp_wf
  · simp_wf; have := Finset.mem_range.mp k.2; omega
  · simp_wf
  · simp_wf; have := Finset.mem_range.mp k.2; omega
  · simp_wf; omega

@[simp, grind =]
theorem wedderburnEtherington_zero : wedderburnEtherington 0 = 1 := by
  rw [wedderburnEtherington]

@[simp, grind =]
theorem wedderburnEtherington_one : wedderburnEtherington 1 = 1 := by
  rw [wedderburnEtherington]

/-- Exact integer recurrence `2 * B_{2n} = ∑_{k=0}^{2n-1} B_{2n-1-k} B_k` for `n ≥ 1`. -/
theorem two_mul_wedderburnEtherington_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 * wedderburnEtherington (2 * n) =
      ∑ k ∈ Finset.range (2 * n),
        wedderburnEtherington (2 * n - 1 - k) * wedderburnEtherington k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : 2 * (1 + m) = 2 * m + 2 := by omega
  rw [h2, wedderburnEtherington]
  have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
    Finset.sum_attach (Finset.range (2 * m + 2))
      (fun k ↦ wedderburnEtherington (2 * m + 1 - k) * wedderburnEtherington k)]
  have hsum_ev : Even (∑ k ∈ Finset.range (2 * m + 2),
      wedderburnEtherington (2 * m + 1 - k) * wedderburnEtherington k) := by
    simpa [h2] using even_sum_wedderburn wedderburnEtherington (1 + m)
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hsum_ev)

/-- Exact integer recurrence `2 * B_{2n+1} = (∑_{k=0}^{2n} B_{2n-k} B_k) + B_n` for `n ≥ 1`. -/
theorem two_mul_wedderburnEtherington_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * wedderburnEtherington (2 * n + 1) =
      (∑ k ∈ Finset.range (2 * n + 1),
        wedderburnEtherington (2 * n - k) * wedderburnEtherington k) +
        wedderburnEtherington n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : 2 * (1 + m) + 1 = (2 * m + 1) + 2 := by omega
  rw [h2, wedderburnEtherington]
  have hodd : ¬ Even ((2 * m + 1) + 2) := by
    rintro ⟨k, hk⟩
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    Finset.sum_attach (Finset.range ((2 * m + 1) + 2))
      (fun k ↦ wedderburnEtherington ((2 * m + 1) + 1 - k) * wedderburnEtherington k)]
  have hdiv : ((2 * m + 1) + 1) / 2 = 1 + m := by omega
  rw [hdiv]
  have hsum_ev : Even ((∑ k ∈ Finset.range ((2 * m + 1) + 2),
      wedderburnEtherington ((2 * m + 1) + 1 - k) * wedderburnEtherington k) +
      wedderburnEtherington (1 + m)) := by
    simpa [show (2 * m + 1) + 1 = 2 * (1 + m) by omega, h2] using
      even_sum_odd_wedderburn wedderburnEtherington (1 + m)
  simpa [show (2 * m + 1) + 1 = 2 * (1 + m) by omega] using
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hsum_ev)

/-- Rational form `B_{2n} = (1 / 2) * ∑_{k=0}^{2n-1} B_{2n-k-1} B_k` for `n ≥ 1`. -/
theorem rat_wedderburnEtherington_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (wedderburnEtherington (2 * n) : ℚ) =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.range (2 * n),
        (wedderburnEtherington (2 * n - 1 - k) : ℚ) * (wedderburnEtherington k : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_wedderburnEtherington_two_mul hn)
  push_cast at h
  linarith

/-- Rational form `B_{2n+1} = (1 / 2) * ((∑_{k=0}^{2n} B_{2n-k} B_k) + B_n)` for `n ≥ 1`. -/
theorem rat_wedderburnEtherington_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    (wedderburnEtherington (2 * n + 1) : ℚ) =
      (1 / 2 : ℚ) * ((∑ k ∈ Finset.range (2 * n + 1),
        (wedderburnEtherington (2 * n - k) : ℚ) * (wedderburnEtherington k : ℚ)) +
        (wedderburnEtherington n : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_wedderburnEtherington_two_mul_add_one hn)
  push_cast at h
  linarith

/-- The finite set of flip-isomorphism equivalence classes of uncolored binary trees with `n`
internal nodes. -/
noncomputable def nonIsoBinaryTreeClasses (n : ℕ) : Finset (Quotient (flipSetoid Unit)) := by
  classical
  exact (BinaryTree.treesOfNumNodesEq n).image (Quotient.mk (flipSetoid Unit))

/-- Membership in `nonIsoBinaryTreeClasses n` characterizes flip-isomorphism classes with `n`
internal nodes. -/
@[simp, grind =]
theorem mem_nonIsoBinaryTreeClasses_iff {q : Quotient (flipSetoid Unit)} {n : ℕ} :
    q ∈ nonIsoBinaryTreeClasses n ↔ qNumNodes q = n := by
  classical
  simp only [nonIsoBinaryTreeClasses, Finset.mem_image, BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨t, rfl, rfl⟩
    rfl
  · intro h
    induction q using Quotient.ind with
    | _ t => exact ⟨t, h, rfl⟩

/-- The number of flip-isomorphism classes of binary trees with `n` internal nodes equals
`wedderburnEtherington n` (`B_n`). -/
theorem card_nonIsoBinaryTreeClasses (n : ℕ) :
    #(nonIsoBinaryTreeClasses n) = wedderburnEtherington n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : nonIsoBinaryTreeClasses 0 = {(⟦.nil⟧ : Quotient (flipSetoid Unit))} := by
        ext q
        simp [qNumNodes_eq_zero_iff]
      simp [h0]
    | succ m =>
      cases m with
      | zero =>
        have h1 : nonIsoBinaryTreeClasses 1 =
            {nodeClass () s(⟦.nil⟧, ⟦.nil⟧)} := by
          ext q
          simp only [mem_nonIsoBinaryTreeClasses_iff, Finset.mem_singleton]
          constructor
          · intro hq
            have hne : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Unit)) := by
              intro h; rw [h, qNumNodes_nil] at hq; omega
            obtain ⟨⟨⟩, s, rfl⟩ := exists_nodeClass_of_ne_nil hne
            induction s using Sym2.ind with
            | _ q₁ q₂ =>
              rw [qNumNodes_nodeClass] at hq
              have hq₁ : q₁ = (⟦.nil⟧ : Quotient (flipSetoid Unit)) :=
                qNumNodes_eq_zero_iff.mp (by omega)
              have hq₂ : q₂ = (⟦.nil⟧ : Quotient (flipSetoid Unit)) :=
                qNumNodes_eq_zero_iff.mp (by omega)
              rw [hq₁, hq₂]
          · rintro rfl
            simp
        simp [h1]
      | succ m' =>
        -- Every class in `nonIsoBinaryTreeClasses (m' + 2)` has the form `nodeClass () s(q₁, q₂)`
        -- with `qNumNodes q₁ + qNumNodes q₂ = m' + 1`.
        have hbi :
            nonIsoBinaryTreeClasses (m' + 2) =
              ((Finset.range (m' + 2)).biUnion fun k ↦
                (nonIsoBinaryTreeClasses (m' + 1 - k) ×ˢ nonIsoBinaryTreeClasses k).image
                  fun p ↦ nodeClass () s(p.1, p.2)) := by
          ext q
          simp only [mem_nonIsoBinaryTreeClasses_iff, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_image, Finset.mem_product]
          constructor
          · intro hq
            have hne : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Unit)) := by
              intro h; rw [h, qNumNodes_nil] at hq; omega
            obtain ⟨⟨⟩, s, rfl⟩ := exists_nodeClass_of_ne_nil hne
            induction s using Sym2.ind with
            | _ q₁ q₂ =>
              rw [qNumNodes_nodeClass] at hq
              refine ⟨qNumNodes q₂, by omega, (q₁, q₂), ⟨?_, rfl⟩, rfl⟩
              dsimp only
              omega
          · rintro ⟨k, hk, ⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, rfl⟩
            rw [qNumNodes_nodeClass, hq₁, hq₂]
            omega
        have hdouble :
            2 * #(nonIsoBinaryTreeClasses (m' + 2)) =
              (∑ k ∈ Finset.range (m' + 2),
                wedderburnEtherington (m' + 1 - k) * wedderburnEtherington k) +
              if Even (m' + 2) then 0 else wedderburnEtherington ((m' + 1) / 2) := by
          let P := (Finset.range (m' + 2)).biUnion fun k ↦
            nonIsoBinaryTreeClasses (m' + 1 - k) ×ˢ nonIsoBinaryTreeClasses k
          have hP_card :
              #P = ∑ k ∈ Finset.range (m' + 2),
                wedderburnEtherington (m' + 1 - k) * wedderburnEtherington k := by
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' : k < m' + 2 := Finset.mem_range.mp hk
              rw [Finset.card_product, ih (m' + 1 - k) (by omega), ih k (by omega)]
            · intro k₁ _ k₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp₁ hp₂
              simp only [Finset.mem_product, mem_nonIsoBinaryTreeClasses_iff] at hp₁ hp₂
              exact hne (hp₁.2.symm.trans hp₂.2)
          have hP_maps : ∀ p ∈ P, nodeClass () s(p.1, p.2) ∈ nonIsoBinaryTreeClasses (m' + 2) := by
            intro p hp
            obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.mp hp
            rw [hbi]
            exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨p, hmem, rfl⟩⟩
          have hcard_P_fiber := Finset.card_eq_sum_card_fiberwise
            (f := fun p : Quotient (flipSetoid Unit) × Quotient (flipSetoid Unit) ↦
              nodeClass () s(p.1, p.2)) hP_maps
          let Diag := nonIsoBinaryTreeClasses (m' + 2) |>.filter
            fun q ↦ ∃ q₀, q = nodeClass () s(q₀, q₀)
          have hfiber_sum :
              ∑ q ∈ nonIsoBinaryTreeClasses (m' + 2),
                #(P.filter fun p ↦ nodeClass () s(p.1, p.2) = q) + #Diag =
              2 * #(nonIsoBinaryTreeClasses (m' + 2)) := by
            have h1 :
                ∑ q ∈ nonIsoBinaryTreeClasses (m' + 2),
                  (#(P.filter fun p ↦ nodeClass () s(p.1, p.2) = q) +
                    if q ∈ Diag then 1 else 0) =
                  ∑ q ∈ nonIsoBinaryTreeClasses (m' + 2), 2 := by
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hq_nodes : qNumNodes q = m' + 2 := mem_nonIsoBinaryTreeClasses_iff.mp hq
              have hne : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Unit)) := by
                intro h; rw [h, qNumNodes_nil] at hq_nodes; omega
              obtain ⟨⟨⟩, s, rfl⟩ := exists_nodeClass_of_ne_nil hne
              induction s using Sym2.ind with
              | _ q₁ q₂ =>
                rw [qNumNodes_nodeClass] at hq_nodes
                by_cases h12 : q₁ = q₂
                · subst h12
                  have hmemD : nodeClass () s(q₁, q₁) ∈ Diag :=
                    Finset.mem_filter.mpr ⟨hq, ⟨q₁, rfl⟩⟩
                  have hfib :
                      (P.filter fun p ↦ nodeClass () s(p.1, p.2) = nodeClass () s(q₁, q₁)) =
                        {(q₁, q₁)} := by
                    ext p
                    simp only [Finset.mem_filter, Finset.mem_singleton, P, Finset.mem_biUnion,
                      Finset.mem_range, Finset.mem_product, mem_nonIsoBinaryTreeClasses_iff]
                    constructor
                    · rintro ⟨_, heq⟩
                      have hs := (nodeClass_injective heq).2
                      rw [Sym2.eq_iff] at hs
                      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Prod.ext h1 h2
                    · rintro rfl
                      refine ⟨⟨qNumNodes q₁, by omega, ⟨?_, rfl⟩⟩, rfl⟩
                      dsimp only
                      omega
                  simp [hmemD, hfib]
                · have hnotD : nodeClass () s(q₁, q₂) ∉ Diag := by
                    simp only [Diag, Finset.mem_filter, not_and, not_exists]
                    intro _ q₀ heq
                    have hs := (nodeClass_injective heq).2
                    rw [Sym2.eq_iff] at hs
                    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h12 rfl
                  have hfib :
                      (P.filter fun p ↦ nodeClass () s(p.1, p.2) = nodeClass () s(q₁, q₂)) =
                        {(q₁, q₂), (q₂, q₁)} := by
                    ext p
                    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, P,
                      Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
                      mem_nonIsoBinaryTreeClasses_iff]
                    constructor
                    · rintro ⟨_, heq⟩
                      have hs := (nodeClass_injective heq).2
                      rw [Sym2.eq_iff] at hs
                      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                    · rintro (rfl | rfl)
                      · refine ⟨⟨qNumNodes q₂, by omega, ⟨?_, rfl⟩⟩, rfl⟩
                        dsimp only; omega
                      · refine ⟨⟨qNumNodes q₁, by omega, ⟨?_, rfl⟩⟩, ?_⟩
                        · dsimp only; omega
                        · simp [Sym2.eq_swap]
                  have hpair_ne : (q₁, q₂) ≠ (q₂, q₁) := fun h ↦ h12 (congrArg Prod.fst h)
                  simp [hnotD, hfib, Finset.card_pair hpair_ne]
            rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
              smul_eq_mul, mul_comm] at h1
            exact h1
          have hDiag_card :
              #Diag = if Even (m' + 2) then 0 else wedderburnEtherington ((m' + 1) / 2) := by
            split_ifs with hev
            · have hemp : Diag = ∅ := by
                ext q
                simp only [Diag, Finset.mem_filter, mem_nonIsoBinaryTreeClasses_iff,
                  Finset.notMem_empty, iff_false, not_and, not_exists]
                intro hq q₀ hq0
                rw [hq0, qNumNodes_nodeClass] at hq
                rcases hev with ⟨k, hk⟩
                omega
              simp [hemp]
            · have himg :
                  Diag = (nonIsoBinaryTreeClasses ((m' + 1) / 2)).image
                    fun q₀ ↦ nodeClass () s(q₀, q₀) := by
                ext q
                simp only [Diag, Finset.mem_filter, mem_nonIsoBinaryTreeClasses_iff,
                  Finset.mem_image]
                constructor
                · rintro ⟨hq, q₀, rfl⟩
                  rw [qNumNodes_nodeClass] at hq
                  refine ⟨q₀, ?_, rfl⟩
                  omega
                · rintro ⟨q₀, hq₀, rfl⟩
                  have hodd_m : Odd (m' + 2) := Nat.not_even_iff_odd.mp hev
                  rcases hodd_m with ⟨k, hk⟩
                  refine ⟨?_, q₀, rfl⟩
                  rw [qNumNodes_nodeClass, hq₀]
                  omega
              rw [himg, Finset.card_image_of_injective]
              · exact ih ((m' + 1) / 2) (by omega)
              · intro q₁ q₂ heq
                have hs := (nodeClass_injective heq).2
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
          omega
        rcases Nat.even_or_odd (m' + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk1 : 1 ≤ k := by omega
          have h2k : m' + 2 = 2 * k := by omega
          have hev : Even (2 * k) := ⟨k, by omega⟩
          rw [h2k, show m' + 1 = 2 * k - 1 by omega] at hdouble
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, add_zero] at hdouble
          have hrec := two_mul_wedderburnEtherington_two_mul hk1
          rw [← hrec] at hdouble
          rw [show m' + 1 + 1 = 2 * k by omega]
          omega
        · have hk1 : 1 ≤ k := by omega
          have h2k : m' + 2 = 2 * k + 1 := by omega
          have hodd : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
          rw [h2k, show m' + 1 = 2 * k by omega] at hdouble
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
            show (2 * k) / 2 = k by omega] at hdouble
          have hrec := two_mul_wedderburnEtherington_two_mul_add_one hk1
          rw [← hrec] at hdouble
          rw [show m' + 1 + 1 = 2 * k + 1 by omega]
          omega

/-- Generating function `G(s) = ∑_{k ≥ 0} B_k s^k` of rooted non-isomorphic binary trees. -/
noncomputable def nonIsoBinaryTreeSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (wedderburnEtherington n : ℚ)

/-- Even-indexed generating function `H(s) = ∑_{k ≥ 0} B_{2k} s^k`. -/
noncomputable def evenNonIsoBinaryTreeSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (wedderburnEtherington (2 * n) : ℚ)

/-- Odd-indexed generating function `I(s) = ∑_{k ≥ 0} B_{2k+1} s^k`. -/
noncomputable def oddNonIsoBinaryTreeSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (wedderburnEtherington (2 * n + 1) : ℚ)

@[simp, grind =]
theorem coeff_nonIsoBinaryTreeSeries (n : ℕ) :
    PowerSeries.coeff n nonIsoBinaryTreeSeries = (wedderburnEtherington n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem coeff_evenNonIsoBinaryTreeSeries (n : ℕ) :
    PowerSeries.coeff n evenNonIsoBinaryTreeSeries = (wedderburnEtherington (2 * n) : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem coeff_oddNonIsoBinaryTreeSeries (n : ℕ) :
    PowerSeries.coeff n oddNonIsoBinaryTreeSeries = (wedderburnEtherington (2 * n + 1) : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_nonIsoBinaryTreeSeries :
    PowerSeries.constantCoeff nonIsoBinaryTreeSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_nonIsoBinaryTreeSeries]
  simp

@[simp, grind =]
theorem constantCoeff_evenNonIsoBinaryTreeSeries :
    PowerSeries.constantCoeff evenNonIsoBinaryTreeSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evenNonIsoBinaryTreeSeries]
  simp

@[simp, grind =]
theorem constantCoeff_oddNonIsoBinaryTreeSeries :
    PowerSeries.constantCoeff oddNonIsoBinaryTreeSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oddNonIsoBinaryTreeSeries]
  simp

/-- Even/odd decomposition `G(s) = H(s^2) + s * I(s^2)` (Section `\label{SIMPLEGEN}`). -/
theorem nonIsoBinaryTreeSeries_eq_even_add_odd :
    nonIsoBinaryTreeSeries =
      evenNonIsoBinaryTreeSeries.subst (PowerSeries.X ^ 2) +
        PowerSeries.X * oddNonIsoBinaryTreeSeries.subst (PowerSeries.X ^ 2) := by
  ext n
  rw [map_add, PowerSeries.coeff_subst_X_pow (by norm_num), coeff_nonIsoBinaryTreeSeries,
    coeff_evenNonIsoBinaryTreeSeries]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    cases k with
    | zero => simp
    | succ k =>
      have hd1 : 2 ∣ 2 * (k + 1) := ⟨k + 1, by omega⟩
      have hd2 : ¬ (2 ∣ 2 * k + 1) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hd1 h]
      conv_rhs =>
        rhs
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_subst_X_pow (by norm_num),
          ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
      simp [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  · have hn : n = 2 * k + 1 := by omega
    subst hn
    have hd1 : ¬ (2 ∣ 2 * k + 1) := by omega
    have hd2 : 2 ∣ 2 * k := ⟨k, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_subst_X_pow (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h hd1,
      ite_eq_left_iff.mpr fun h ↦ absurd hd2 h]
    simp [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

/-- Coupled functional equation `H(s) = 1 + s * I(s) * H(s)` (Section `\label{SIMPLEGEN}`). -/
theorem evenNonIsoBinaryTreeSeries_eq :
    evenNonIsoBinaryTreeSeries =
      1 + PowerSeries.X * oddNonIsoBinaryTreeSeries * evenNonIsoBinaryTreeSeries := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      coeff_evenNonIsoBinaryTreeSeries,
      rat_wedderburnEtherington_two_mul (by omega : 1 ≤ n + 1),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit :
        ∑ k ∈ Finset.range (2 * (n + 1)),
          (wedderburnEtherington (2 * (n + 1) - 1 - k) : ℚ) * (wedderburnEtherington k : ℚ) =
        2 * ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * (n - j) + 1) : ℚ) * (wedderburnEtherington (2 * j) : ℚ) := by
      have hsub :
          ∀ j ∈ Finset.range (n + 1),
            (wedderburnEtherington (2 * (n + 1) - 1 - 2 * j) : ℚ) *
              (wedderburnEtherington (2 * j) : ℚ) +
            (wedderburnEtherington (2 * (n + 1) - 1 - (2 * j + 1)) : ℚ) *
              (wedderburnEtherington (2 * j + 1) : ℚ) =
            (wedderburnEtherington (2 * (n - j) + 1) : ℚ) * (wedderburnEtherington (2 * j) : ℚ) +
            (wedderburnEtherington (2 * j + 1) : ℚ) *
              (wedderburnEtherington (2 * (n - j)) : ℚ) := by
        intro j hj
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he1 : 2 * (n + 1) - 1 - 2 * j = 2 * (n - j) + 1 := by omega
        have he2 : 2 * (n + 1) - 1 - (2 * j + 1) = 2 * (n - j) := by omega
        rw [he1, he2, mul_comm (wedderburnEtherington (2 * (n - j)) : ℚ)]
      have hrefl :
          ∑ j ∈ Finset.range (n + 1),
            (wedderburnEtherington (2 * j + 1) : ℚ) * (wedderburnEtherington (2 * (n - j)) : ℚ) =
          ∑ j ∈ Finset.range (n + 1),
            (wedderburnEtherington (2 * (n - j) + 1) : ℚ) *
              (wedderburnEtherington (2 * j) : ℚ) := by
        rw [← Finset.sum_range_reflect
          (fun j ↦ (wedderburnEtherington (2 * (n - j) + 1) : ℚ) *
            (wedderburnEtherington (2 * j) : ℚ)) (n + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he1 : n + 1 - 1 - j = n - j := by omega
        have he2 : n - (n - j) = j := by omega
        rw [he1, he2]
      have h2sum :
          ∀ m : ℕ, ∀ g : ℕ → ℚ,
            ∑ k ∈ Finset.range (2 * m), g k =
              ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
        intro m g
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ihm, Finset.sum_range_succ]
          ring
      rw [h2sum (n + 1), Finset.sum_congr rfl hsub, Finset.sum_add_distrib, hrefl]
      ring
    rw [hsplit, ← Finset.sum_range_reflect
      (fun j ↦ (wedderburnEtherington (2 * (n - j) + 1) : ℚ) *
        (wedderburnEtherington (2 * j) : ℚ)) (n + 1)]
    simp only [coeff_oddNonIsoBinaryTreeSeries, coeff_evenNonIsoBinaryTreeSeries]
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * (n - (n + 1 - 1 - j)) + 1) : ℚ) *
            (wedderburnEtherington (2 * (n + 1 - 1 - j)) : ℚ) =
        ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * j + 1) : ℚ) *
            (wedderburnEtherington (2 * (n - j)) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have he1 : n + 1 - 1 - j = n - j := by omega
      have he2 : n - (n - j) = j := by omega
      rw [he1, he2]
    rw [hcongr]
    ring

/-- Coupled functional equation `I(s) = (1 / 2) * (G(s) + s * I(s)^2 + H(s)^2)`
(Section `\label{SIMPLEGEN}`). -/
theorem oddNonIsoBinaryTreeSeries_eq :
    oddNonIsoBinaryTreeSeries =
      (1 / 2 : ℚ) • (nonIsoBinaryTreeSeries +
        PowerSeries.X * oddNonIsoBinaryTreeSeries ^ 2 + evenNonIsoBinaryTreeSeries ^ 2) := by
  ext n
  cases n with
  | zero =>
    simp [sq]
    ring
  | succ n =>
    simp only [PowerSeries.coeff_smul, smul_eq_mul, map_add, coeff_oddNonIsoBinaryTreeSeries,
      coeff_nonIsoBinaryTreeSeries]
    rw [rat_wedderburnEtherington_two_mul_add_one (by omega : 1 ≤ n + 1),
      sq, sq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h2sum :
        ∀ m : ℕ, ∀ g : ℕ → ℚ,
          ∑ k ∈ Finset.range (2 * m + 1), g k =
            (∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1))) + g (2 * m) := by
      intro m g
      induction m with
      | zero => simp
      | succ m ihm =>
        have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
        rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
        abel
    rw [h2sum (n + 1)]
    have heven_part :
        ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * (n + 1) - 2 * j) : ℚ) *
            (wedderburnEtherington (2 * j) : ℚ) =
        (∑ j ∈ Finset.range (n + 2),
          (wedderburnEtherington (2 * j) : ℚ) * (wedderburnEtherington (2 * (n + 1 - j)) : ℚ)) -
          (wedderburnEtherington (2 * (n + 1)) : ℚ) := by
      rw [Finset.sum_range_succ (n := n + 1)]
      have h0 : (wedderburnEtherington (2 * (n + 1)) : ℚ) *
          (wedderburnEtherington (2 * (n + 1 - (n + 1))) : ℚ) =
          (wedderburnEtherington (2 * (n + 1)) : ℚ) := by
        simp
      rw [h0]
      have hcongr :
          ∑ j ∈ Finset.range (n + 1),
            (wedderburnEtherington (2 * (n + 1) - 2 * j) : ℚ) *
              (wedderburnEtherington (2 * j) : ℚ) =
          ∑ j ∈ Finset.range (n + 1),
            (wedderburnEtherington (2 * j) : ℚ) *
              (wedderburnEtherington (2 * (n + 1 - j)) : ℚ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have he : 2 * (n + 1) - 2 * j = 2 * (n + 1 - j) := by omega
        rw [he, mul_comm]
      rw [hcongr]
      ring
    have hodd_part :
        ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * (n + 1) - (2 * j + 1)) : ℚ) *
            (wedderburnEtherington (2 * j + 1) : ℚ) =
        ∑ j ∈ Finset.range (n + 1),
          (wedderburnEtherington (2 * j + 1) : ℚ) *
            (wedderburnEtherington (2 * (n - j) + 1) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have he : 2 * (n + 1) - (2 * j + 1) = 2 * (n - j) + 1 := by omega
      rw [he, mul_comm]
    have hlast :
        (wedderburnEtherington (2 * (n + 1) - 2 * (n + 1)) : ℚ) *
          (wedderburnEtherington (2 * (n + 1)) : ℚ) =
        (wedderburnEtherington (2 * (n + 1)) : ℚ) := by
      simp
    simp only [Finset.sum_add_distrib, coeff_oddNonIsoBinaryTreeSeries,
      coeff_evenNonIsoBinaryTreeSeries]
    rw [heven_part, hodd_part, hlast]
    ring

/-- Etherington's functional equation `G(s) = 1 + (s / 2) * (G(s)^2 + G(s^2))` (`\label{GFE}`). -/
theorem nonIsoBinaryTreeSeries_functional_eq :
    nonIsoBinaryTreeSeries =
      1 + ((1 / 2 : ℚ) • PowerSeries.X) *
        (nonIsoBinaryTreeSeries ^ 2 + nonIsoBinaryTreeSeries.subst (PowerSeries.X ^ 2)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, map_add, coeff_nonIsoBinaryTreeSeries,
      PowerSeries.coeff_subst_X_pow (by norm_num)]
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hn : n + 1 = 2 * k := by omega
      have hn1 : n = 2 * k - 1 := by omega
      have hndiv : ¬ (2 ∣ 2 * k - 1) := by omega
      rw [hn, hn1, rat_wedderburnEtherington_two_mul hk1, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hndiv, add_zero,
        show (2 * k - 1).succ = 2 * k by omega]
      have hcongr :
          ∑ j ∈ Finset.range (2 * k),
            (wedderburnEtherington (2 * k - 1 - j) : ℚ) * (wedderburnEtherington j : ℚ) =
          ∑ j ∈ Finset.range (2 * k),
            (PowerSeries.coeff j nonIsoBinaryTreeSeries) *
              (PowerSeries.coeff (2 * k - 1 - j) nonIsoBinaryTreeSeries) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [coeff_nonIsoBinaryTreeSeries]
        ring
      rw [hcongr]
    · cases k with
      | zero =>
        have hn1 : n = 0 := by omega
        simp [hn1, sq]
        ring
      | succ k =>
        have hk1 : 1 ≤ k + 1 := by omega
        have hn : n + 1 = 2 * (k + 1) + 1 := by omega
        have hn1 : n = 2 * (k + 1) := by omega
        have hdiv : 2 ∣ 2 * (k + 1) := ⟨k + 1, by omega⟩
        rw [hn, hn1, rat_wedderburnEtherington_two_mul_add_one hk1, sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ite_eq_left_iff.mpr fun h ↦ absurd hdiv h]
        have hcongr :
            ∑ j ∈ Finset.range (2 * (k + 1) + 1),
              (wedderburnEtherington (2 * (k + 1) - j) : ℚ) * (wedderburnEtherington j : ℚ) =
            ∑ j ∈ Finset.range (2 * (k + 1) + 1),
              (PowerSeries.coeff j nonIsoBinaryTreeSeries) *
                (PowerSeries.coeff (2 * (k + 1) - j) nonIsoBinaryTreeSeries) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [coeff_nonIsoBinaryTreeSeries]
          ring
        rw [hcongr]
        simp only [coeff_nonIsoBinaryTreeSeries, map_natCast, Nat.succ_eq_add_one,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

/-- Uniqueness of solutions `G : PowerSeries ℚ` to Etherington's functional equation
`G(s) = 1 + (s / 2) * (G(s)^2 + G(s^2))`. -/
theorem nonIsoBinaryTreeSeries_unique {G : PowerSeries ℚ}
    (hG : G = 1 + ((1 / 2 : ℚ) • PowerSeries.X) * (G ^ 2 + G.subst (PowerSeries.X ^ 2))) :
    G = nonIsoBinaryTreeSeries := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hG
      rw [map_add, PowerSeries.coeff_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_zero_X_mul,
        mul_zero, add_zero] at h0
      rw [h0, coeff_nonIsoBinaryTreeSeries, wedderburnEtherington_zero, Nat.cast_one]
    | succ n =>
      have hn := congrArg (PowerSeries.coeff (n + 1)) hG
      have hs := congrArg (PowerSeries.coeff (n + 1)) nonIsoBinaryTreeSeries_functional_eq
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
        smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul,
        PowerSeries.coeff_succ_X_mul, map_add, sq, PowerSeries.coeff_mul,
        PowerSeries.coeff_subst_X_pow (by norm_num)] at hn hs
      rw [hn, hs]
      congr 2
      · refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hi : ij.1 < n + 1 := Nat.lt_succ_of_le (fst_le hij)
        have hj : ij.2 < n + 1 := Nat.lt_succ_of_le (snd_le hij)
        rw [ih ij.1 hi, ih ij.2 hj]
      · split_ifs with hdiv
        · have hk : n / 2 < n + 1 := by omega
          rw [ih (n / 2) hk]
        · rfl

end WedderburnEtherington

end Papers.arxiv_2503_02663
