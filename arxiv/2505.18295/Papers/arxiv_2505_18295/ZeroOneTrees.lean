module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Stack-sorting preimages and
   0-1-trees", arXiv:2505.18295, https://arxiv.org/abs/2505.18295, DOI:
   https://doi.org/10.46298/dmtcs.16393. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.PlanarBinaryTree.ZeroOneTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Stack-Sorting Preimages of `21`-Avoiding Permutations and 0-1 Trees

Formalizes Sections 1 and 2 of Miklós Bóna, *Stack-sorting preimages and 0-1-trees*
(`arXiv:2505.18295`, published in *Discrete Mathematics & Theoretical Computer Science*, vol. 28:1,
2026, `doi:10.46298/dmtcs.16393`) under standard Lean axioms.

## Main declarations

- **Section 1 (Introduction — pattern containment and `21`-avoiding preimages)**:
  - `Papers.arxiv_2505_18295.perm3752416` and
    `Papers.arxiv_2505_18295.perm2413_le_perm3752416`: concrete witness that $p = 3752416$
    contains $q = 2413$ via the subsequence $3726$.
  - `Papers.arxiv_2505_18295.stackPreimage21`,
    `Papers.arxiv_2505_18295.mem_stackPreimage21_iff`,
    `Papers.arxiv_2505_18295.mem_stackPreimage21_iff_stackSort_eq_one`,
    `Papers.arxiv_2505_18295.mem_stackPreimage21_iff_avoidsPattern_perm231`, and
    `Papers.arxiv_2505_18295.card_stackPreimage21`: the stack-sorting preimage
    $s^{-1}(\mathrm{Av}_n(21))$ and the classical Catalan enumeration
    $|s^{-1}(\mathrm{Av}_n(21))| = C_n$.
- **Section 2 (0-1-Trees and Boolean-Catalan generating functions)**:
  - `Papers.arxiv_2505_18295.zeroOneTreeCount`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_zero`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_one`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_eq_booleanCatalan`: the counting sequence
    $\{a_n\}_{n \ge 0}$ with $a_0 = 0$ and $a_n$ equal to the number of 0-1 planar binary trees
    on $n$ internal vertices for $n \ge 1$.
  - `Papers.arxiv_2505_18295.zeroOneTreeCount_recurrence`: the quadratic convolution recurrence
    $a_n = 2 a_{n-1} + 2 \sum_{i=2}^{n-1} a_{i-1} a_{n-i}$ for $n \ge 2$.
  - `Papers.arxiv_2505_18295.zeroOneTreesThreeList`,
    `Papers.arxiv_2505_18295.zeroOneTreesOfNumNodesEq_three_eq`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_three`, and
    `Papers.arxiv_2505_18295.zeroOneTreeCount_values`: explicit enumeration of the six
    0-1 trees on three vertices and the initial values $[0, 1, 2, 6, 20, 72, 272]$.
  - `Papers.arxiv_2505_18295.zeroOneTreeOGF`,
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_eq_booleanCatalanSeries`,
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_functional_eq`,
    `Papers.arxiv_2505_18295.zeroOneTreeOGFQ`,
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_quadratic_eq`,
    `Papers.arxiv_2505_18295.summable_zeroOneTreeCount_real`, and
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_analytic_closed_form`: the functional equation
    $A(z) = z + 2 z A(z) + 2 z A(z)^2$ and closed form
    $A(z) = (1 - 2 z - \sqrt{1 - 4 z - 4 z^2}) / (4 z)$.

## Source correspondence

Corresponds to Sections 1 and 2 of `0-1-trees_final.tex`:
- Section 1 (`\section{Introduction}`, pattern containment example $p = 3752416$, $q = 2413$):
  `perm3752416`, `perm2413_le_perm3752416`.
- Section 1 (`\section{Introduction}`, $|s^{-1}(\mathrm{Av}_n(21))| = C_n$):
  `stackPreimage21`, `mem_stackPreimage21_iff`, `mem_stackPreimage21_iff_stackSort_eq_one`,
  `mem_stackPreimage21_iff_avoidsPattern_perm231`, `card_stackPreimage21`.
- Section 2 (`\section{0-1-Trees}`, Definition 2.1): `zeroOneTreeCount`,
  `zeroOneTreeCount_zero`, `zeroOneTreeCount_one`, `zeroOneTreeCount_eq_booleanCatalan`,
  `zeroOneTreeCount_pos`.
- Section 2 (`\label{trees-0-1}`, Figure 1): `zeroOneTreesThreeList`,
  `zeroOneTreesOfNumNodesEq_three_eq`, `zeroOneTreeCount_three`, `zeroOneTreeCount_values`.
- Section 2 (`\label{recurrence}`, Equation (1)): `zeroOneTreeCount_recurrence`,
  `zeroOneTreeCount_succ_succ`, `zeroOneTreeCount_succ_succ_range`.
- Section 2 (Proposition 2.2): `zeroOneTreeOGF`, `zeroOneTreeOGF_eq_booleanCatalanSeries`,
  `zeroOneTreeOGF_functional_eq`, `zeroOneTreeOGFQ`, `zeroOneTreeOGF_quadratic_eq`,
  `zeroOneTreeOGFQ_quad_zero`, `eq_zeroOneTreeOGFQ_of_functional_eq`,
  `summable_zeroOneTreeCount_real`, `zeroOneTreeOGF_analytic_closed_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

/-! ### Section 1: Pattern containment example and stack-sorting preimage of `Av_n(21)` -/

section Section1

/-- The length-7 permutation pattern `3752416` (`0 ↦ 2, 1 ↦ 6, 2 ↦ 4, 3 ↦ 1, 4 ↦ 3, 5 ↦ 0,
6 ↦ 5`). -/
def perm3752416 : PatternPerm :=
  PatternPerm.ofList [3, 7, 5, 2, 4, 1, 6] (by decide) (by decide) (by decide)

@[simp, grind =]
theorem size_perm3752416 : perm3752416.size = 7 := rfl

/-- Entry values of the pattern `perm3752416`. -/
theorem val_perm_perm3752416 (i : Fin 7) :
    (perm3752416.perm i).val = ([2, 6, 4, 1, 3, 0, 5] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

/-- The permutation `3752416` contains the pattern `2413` (realized by the subsequence `3726` at
positions `1, 2, 4, 7`). -/
theorem perm2413_le_perm3752416 : PatternPerm.perm2413 ≤ perm3752416 := by
  decide

/-- The finite set $s^{-1}(\mathrm{Av}_n(21))$ of permutations $\omega \in S_n$ whose West
stack-sorted image `ω.stackSort` avoids the pattern `21`. -/
def stackPreimage21 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.stackSort.AvoidsPattern PatternPerm.perm21

@[simp, grind =]
theorem mem_stackPreimage21_iff {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ stackPreimage21 n ↔ ω.stackSort.AvoidsPattern PatternPerm.perm21 := by
  simp [stackPreimage21]

private theorem avoidsPattern_perm21_iff_eq_one {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm21 ↔ ω = 1 := by
  by_cases hn : 0 < n
  · constructor
    · intro hav
      ext i
      have hsm : StrictMono ω := by
        intro a b hab
        by_contra hge
        have hlt : ω b < ω a := lt_of_le_of_ne (not_lt.mp hge) (ω.injective.ne hab.ne')
        let pos : Fin 2 → Fin n := fun t ↦ if t = 0 then a else b
        have hpos_sm : StrictMono pos := fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> simp_all [pos]
        have hanti : StrictAnti (fun t : Fin 2 ↦ ω (pos t)) := fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> simp_all [pos]
        refine hav ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding ω
          PatternPerm.perm21).mpr ⟨OrderEmbedding.ofStrictMono pos hpos_sm, fun x y ↦ ?_⟩)
        let x' : Fin 2 := x
        let y' : Fin 2 := y
        exact (hanti.lt_iff_gt (a := x') (b := y')).trans (Fin.rev_lt_rev (i := x') (j := y')).symm
      exact congrArg Fin.val (congrFun hsm.eq_id i)
    · rintro rfl hcon
      obtain ⟨e, hiso⟩ :=
        (Equiv.Perm.containsPattern_iff_exists_orderEmbedding
          (1 : Equiv.Perm (Fin n)) PatternPerm.perm21).mp hcon
      have h01 : (0 : Fin 2) < 1 := by decide
      have he : e ⟨0, by decide⟩ < e ⟨1, by decide⟩ := e.strictMono h01
      have hp : PatternPerm.perm21.perm ⟨1, by decide⟩ <
          PatternPerm.perm21.perm ⟨0, by decide⟩ := by decide
      exact not_lt_of_gt he ((hiso ⟨1, by decide⟩ ⟨0, by decide⟩).mpr hp)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact ⟨fun _ ↦ Subsingleton.elim ω 1, fun _ ↦ Equiv.Perm.avoidsPattern_zero ω _⟩

/-- A permutation lies in $s^{-1}(\mathrm{Av}_n(21))$ iff its West stack-sorted image is the
identity permutation. -/
theorem mem_stackPreimage21_iff_stackSort_eq_one {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ stackPreimage21 n ↔ ω.stackSort = 1 :=
  mem_stackPreimage21_iff.trans (avoidsPattern_perm21_iff_eq_one ω.stackSort)

/-- Identification of `stackPreimage21 n` with the single-pass stack-sortable permutations in
`Equiv.Perm (Fin n)`. -/
theorem stackPreimage21_eq_filter_stackSort_eq_one (n : ℕ) :
    stackPreimage21 n = Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.stackSort = 1 := by
  ext ω
  simp only [mem_stackPreimage21_iff_stackSort_eq_one, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- A permutation lies in $s^{-1}(\mathrm{Av}_n(21))$ iff it avoids the pattern `231`. -/
theorem mem_stackPreimage21_iff_avoidsPattern_perm231 {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ stackPreimage21 n ↔ ω.AvoidsPattern PatternPerm.perm231 := by
  rw [mem_stackPreimage21_iff_stackSort_eq_one,
    Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231]

/-- The cardinality of $s^{-1}(\mathrm{Av}_n(21))$ is the `n`-th Catalan number $C_n$. -/
theorem card_stackPreimage21 (n : ℕ) : (stackPreimage21 n).card = catalan n := by
  have heq : stackPreimage21 n = Equiv.Perm.avoidsFinset n PatternPerm.perm231 := by
    ext ω
    rw [mem_stackPreimage21_iff_avoidsPattern_perm231, Equiv.Perm.mem_avoidsFinset]
  rw [heq, Equiv.Perm.card_avoidsFinset_perm231]

end Section1

/-! ### Section 2: 0-1-trees, recurrence, and generating function -/

section Section2

/-- The counting sequence $\{a_n\}_{n \ge 0}$ of 0-1 planar binary trees, defined by $a_0 = 0$ and
$a_n = |\mathrm{ZeroOneTrees}(n)|$ for $n \ge 1$. -/
def zeroOneTreeCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (BinaryTree.zeroOneTreesOfNumNodesEq (n + 1)).card

@[simp, grind =]
theorem zeroOneTreeCount_zero : zeroOneTreeCount 0 = 0 := rfl

@[simp, grind =]
theorem zeroOneTreeCount_one : zeroOneTreeCount 1 = 1 := by
  rw [zeroOneTreeCount, BinaryTree.card_zeroOneTreesOfNumNodesEq_succ 0, Nat.booleanCatalan_one]

/-- For every $n \ge 1$, `zeroOneTreeCount n` is the cardinality of
`BinaryTree.zeroOneTreesOfNumNodesEq n`. -/
theorem zeroOneTreeCount_of_pos {n : ℕ} (hn : 1 ≤ n) :
    zeroOneTreeCount n = (BinaryTree.zeroOneTreesOfNumNodesEq n).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

/-- Agreement of `zeroOneTreeCount` with the Boolean-Catalan sequence `Nat.booleanCatalan` for all
`n : ℕ`. -/
theorem zeroOneTreeCount_eq_booleanCatalan (n : ℕ) :
    zeroOneTreeCount n = Nat.booleanCatalan n := by
  cases n with
  | zero => simp
  | succ m => exact BinaryTree.card_zeroOneTreesOfNumNodesEq_succ m

/-- Positivity of `zeroOneTreeCount n` for all $n \ge 1$. -/
theorem zeroOneTreeCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < zeroOneTreeCount n := by
  rw [zeroOneTreeCount_eq_booleanCatalan]
  exact Nat.booleanCatalan_pos hn

/-- The quadratic convolution recurrence for 0-1 trees:
$$a_n = 2 a_{n-1} + 2 \sum_{i=2}^{n-1} a_{i-1} a_{n-i}$$
for every $n \ge 2$. -/
theorem zeroOneTreeCount_recurrence {n : ℕ} (hn : 2 ≤ n) :
    zeroOneTreeCount n =
      2 * zeroOneTreeCount (n - 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n - 1), zeroOneTreeCount (i - 1) * zeroOneTreeCount (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  simp only [zeroOneTreeCount_eq_booleanCatalan]
  exact Nat.booleanCatalan_succ_succ m

/-- Shifted index form of the recurrence for `zeroOneTreeCount (n + 2)`. -/
theorem zeroOneTreeCount_succ_succ (n : ℕ) :
    zeroOneTreeCount (n + 2) =
      2 * zeroOneTreeCount (n + 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n + 1),
          zeroOneTreeCount (i - 1) * zeroOneTreeCount (n + 2 - i) := by
  simp only [zeroOneTreeCount_eq_booleanCatalan]
  exact Nat.booleanCatalan_succ_succ n

/-- Convolution form of the recurrence over `Finset.range (n + 2)`. -/
theorem zeroOneTreeCount_succ_succ_range (n : ℕ) :
    zeroOneTreeCount (n + 2) =
      2 * zeroOneTreeCount (n + 1) +
        2 * ∑ k ∈ Finset.range (n + 2), zeroOneTreeCount k * zeroOneTreeCount (n + 1 - k) := by
  simp only [zeroOneTreeCount_eq_booleanCatalan]
  exact Nat.booleanCatalan_succ_succ_range n

/-- Explicit list of the six 0-1 planar binary trees on three vertices: four unary-branched chains
(with `none` at every node) and two V-shaped trees whose binary root carries `some false` or
`some true`. -/
def zeroOneTreesThreeList : List (BinaryTree (Option Bool)) :=
  [ .node none (.node none (.node none .nil .nil) .nil) .nil,
    .node none (.node none .nil (.node none .nil .nil)) .nil,
    .node none .nil (.node none (.node none .nil .nil) .nil),
    .node none .nil (.node none .nil (.node none .nil .nil)),
    .node (some false) (.node none .nil .nil) (.node none .nil .nil),
    .node (some true) (.node none .nil .nil) (.node none .nil .nil) ]

/-- Exhaustive enumeration of the six 0-1 trees on three vertices. -/
theorem zeroOneTreesOfNumNodesEq_three_eq :
    BinaryTree.zeroOneTreesOfNumNodesEq 3 = zeroOneTreesThreeList.toFinset := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    rw [BinaryTree.mem_zeroOneTreesOfNumNodesEq_iff]
    revert t ht
    decide
  · rw [BinaryTree.zeroOneTreesOfNumNodesEq_three_card]
    decide

/-- There are exactly six 0-1 trees on three vertices ($a_3 = 6$). -/
@[simp, grind =]
theorem zeroOneTreeCount_three : zeroOneTreeCount 3 = 6 := by
  rw [zeroOneTreeCount_eq_booleanCatalan, Nat.booleanCatalan_three]

/-- Initial values $a_0, a_1, \dots, a_6$ of the 0-1 tree counting sequence
(OEIS A071356 shifted). -/
theorem zeroOneTreeCount_values :
    [0, 1, 2, 3, 4, 5, 6].map zeroOneTreeCount = [0, 1, 2, 6, 20, 72, 272] := by
  simp [zeroOneTreeCount_eq_booleanCatalan]

/-- The formal ordinary generating function $A(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{N}[[X]]$
of 0-1 trees. -/
def zeroOneTreeOGF : PowerSeries ℕ := PowerSeries.mk zeroOneTreeCount

@[simp]
theorem coeff_zeroOneTreeOGF (n : ℕ) :
    PowerSeries.coeff n zeroOneTreeOGF = zeroOneTreeCount n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_zeroOneTreeOGF : PowerSeries.constantCoeff zeroOneTreeOGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zeroOneTreeOGF, zeroOneTreeCount_zero]

/-- Equality of `zeroOneTreeOGF` with `PowerSeries.booleanCatalanSeries`. -/
theorem zeroOneTreeOGF_eq_booleanCatalanSeries :
    zeroOneTreeOGF = PowerSeries.booleanCatalanSeries := by
  ext n
  simp [zeroOneTreeCount_eq_booleanCatalan]

/-- The formal functional equation $A(X) = X + 2 X A(X) + 2 X A(X)^2$ in $\mathbb{N}[[X]]$. -/
theorem zeroOneTreeOGF_functional_eq :
    zeroOneTreeOGF =
      PowerSeries.X + 2 * PowerSeries.X * zeroOneTreeOGF +
        2 * PowerSeries.X * zeroOneTreeOGF ^ 2 := by
  rw [zeroOneTreeOGF_eq_booleanCatalanSeries]
  exact PowerSeries.booleanCatalanSeries_eq

/-- The rational ordinary generating function
$A(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{Q}[[X]]$ of 0-1 trees. -/
def zeroOneTreeOGFQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) zeroOneTreeOGF

/-- Equality of `zeroOneTreeOGFQ` with `PowerSeries.booleanCatalanSeriesQ`. -/
theorem zeroOneTreeOGFQ_eq_booleanCatalanSeriesQ :
    zeroOneTreeOGFQ = PowerSeries.booleanCatalanSeriesQ := by
  rw [zeroOneTreeOGFQ, zeroOneTreeOGF_eq_booleanCatalanSeries]
  rfl

/-- The completed-square quadratic equation $(1 - 2 X - 4 X A(X))^2 = 1 - 4 X - 4 X^2$ satisfied by
the rational ordinary generating function $A(X)$ of 0-1 trees. -/
theorem zeroOneTreeOGF_quadratic_eq :
    (1 - 2 * PowerSeries.X - 4 * PowerSeries.X * zeroOneTreeOGFQ) ^ 2 =
      1 - 4 * PowerSeries.X - 4 * PowerSeries.X ^ 2 := by
  rw [zeroOneTreeOGFQ_eq_booleanCatalanSeriesQ]
  exact PowerSeries.booleanCatalanSeriesQ_sq_identity

/-- Homogeneous quadratic equation $2 X A(X)^2 + (2 X - 1) A(X) + X = 0$ in $\mathbb{Q}[[X]]$. -/
theorem zeroOneTreeOGFQ_quad_zero :
    2 * PowerSeries.X * zeroOneTreeOGFQ ^ 2 + (2 * PowerSeries.X - 1) * zeroOneTreeOGFQ +
      PowerSeries.X = 0 := by
  have h := PowerSeries.booleanCatalanSeriesQ_eq
  rw [← zeroOneTreeOGFQ_eq_booleanCatalanSeriesQ] at h
  linear_combination -h

/-- Uniqueness of the formal power series solution to $F = X + 2 X F + 2 X F^2$ with constant term
zero over $\mathbb{Q}$. -/
theorem eq_zeroOneTreeOGFQ_of_functional_eq {F : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff F = 0)
    (heq : F = PowerSeries.X + 2 * PowerSeries.X * F + 2 * PowerSeries.X * F ^ 2) :
    F = zeroOneTreeOGFQ := by
  rw [zeroOneTreeOGFQ_eq_booleanCatalanSeriesQ]
  exact PowerSeries.eq_booleanCatalanSeriesQ_of_functional_eq h0 heq

/-- Absolute convergence of the ordinary generating function $\sum_{n=0}^{\infty} a_n z^n$ for
$|z| < (\sqrt{2} - 1) / 2$. -/
theorem summable_zeroOneTreeCount_real {z : ℝ} (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    Summable fun n ↦ (zeroOneTreeCount n : ℝ) * z ^ n := by
  simpa only [zeroOneTreeCount_eq_booleanCatalan] using Real.summable_booleanCatalan_real hz

/-- Closed-form analytic evaluation of the ordinary generating function of 0-1 trees:
$$A(z) = \sum_{n=0}^{\infty} a_n z^n = \frac{1 - 2 z - \sqrt{1 - 4 z - 4 z^2}}{4 z}$$
for $0 < |z| < (\sqrt{2} - 1) / 2$. -/
theorem zeroOneTreeOGF_analytic_closed_form {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    ∑' n, (zeroOneTreeCount n : ℝ) * z ^ n =
      (1 - 2 * z - Real.sqrt (1 - 4 * z - 4 * z ^ 2)) / (4 * z) := by
  simpa only [zeroOneTreeCount_eq_booleanCatalan] using Real.tsum_booleanCatalan_eq hz0 hz

end Section2

end Papers.arxiv_2505_18295
