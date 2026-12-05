module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ArithmeticAntimagic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2503_15296.HighCopiesConstructions
public import Papers.arxiv_2503_15296.LowCopiesConstructions
public import Papers.arxiv_2503_15296.UpperBounds

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $(a, d)$-Antimagic Labelings, Negative Pell Solutions, and $P_3$-Component Structure

Formalization under standard Lean axioms of the $(1, 1)$-antimagic results from Section 4 of
Wei-Tian Li and Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths
on three vertices* (`arXiv:2503.15296v1`): the negative Pell equation
$(2n + 1)^2 - 2(2m + 1)^2 = -1$ and its first four positive solutions, the classification of
connected $(1, 1)$-antimagic graphs as $P_3$, double-star constructions and impossibilities at
$(20, 14)$, $(119, 84)$, and $(696, 492)$, the forced $P_3$-component decomposition and
double-counting upgrade for general $(1, 1)$-antimagic graphs, the isolated-vertex necessity
counterexample, and the Pell-equation $(1, 1)$-antimagic conjecture.

## Main declarations

- **Negative Pell equation and smallest solutions**: `IsNegativePellSolution`,
  `isNegativePellSolution_def`, `isNegativePellSolution_iff`,
  `isNegativePellSolution_of_isArithmeticAntimagic_one_one`, `IsNegativePellSolution.next`,
  `infinite_negativePell_solutions`, `isNegativePellSolution_three_two`,
  `isNegativePellSolution_twenty_fourteen`, `isNegativePellSolution_oneOneNine_eightyFour`,
  `isNegativePellSolution_sixNineSix_fourNineTwo`, `three_le_of_isNegativePellSolution`,
  `IsNegativePellSolution.eq_of_fst_eq`, `eq_two_of_isNegativePellSolution_three`,
  `eq_fourteen_of_isNegativePellSolution_twenty`,
  `eq_eightyFour_of_isNegativePellSolution_oneOneNine`,
  `eq_fourNineTwo_of_isNegativePellSolution_sixNineSix`,
  `twenty_le_of_isNegativePellSolution_gt_three`,
  `oneOneNine_le_of_isNegativePellSolution_gt_twenty`,
  `sixNineSix_le_of_isNegativePellSolution_gt_oneOneNine`.
- **Connected $(1, 1)$-antimagic classification**:
  `natCard_le_three_of_connected_isArithmeticAntimagic_one_one`,
  `iso_pathGraph_three_of_card_three_two`,
  `connected_isArithmeticAntimagic_one_one_iff_iso_pathGraph_three`,
  `isAntimagicLabeling_pathGraph_three_isArithmeticAntimagic`.
- **Double-star $(1, 1)$-antimagic cases**:
  `isArithmeticAntimagic_one_one_doubleStar_one_two_five`,
  `isArithmeticAntimagic_one_one_doubleStar_thirtyFour`,
  `not_isAntimagic_doubleStar_thirtyFour_of_le_two`,
  `not_isArithmeticAntimagic_one_one_doubleStar_thirtyFour_of_le_two`,
  `doubleStar_unionThreePaths_sixNineSix_fourNineTwo_params`,
  `not_isAntimagic_doubleStar_696_492`,
  `not_isArithmeticAntimagic_one_one_doubleStar_696_492`.
- **General $P_3$-component structure, double counting, and counterexample**:
  `no_isolated_of_isArithmeticAntimagic_one_one`,
  `isEmpty_component_iso_pathGraph_two_of_isAntimagic`,
  `three_four_card_le_edges_of_no_small_components`,
  `exists_threePathComponent_of_isNegativePellSolution`,
  `exists_threePathComponent_of_isArithmeticAntimagic_one_one`,
  `exists_iso_unionThreePaths_of_isArithmeticAntimagic_one_one`,
  `isArithmeticAntimagicLabeling_one_one_of_unionThreePaths`,
  `isArithmeticAntimagic_one_one_of_unionThreePaths`,
  `isolatedStarSixFourPaths_counterexample`,
  `natCard_isolatedStarSixFourPaths_counterexample`,
  `ncard_edgeSet_isolatedStarSixFourPaths_counterexample`,
  `isNegativePellSolution_isolatedStarSixFourPaths_counterexample`,
  `isAntimagic_isolatedStarSixFourPaths_counterexample`,
  `not_isArithmeticAntimagic_one_one_isolatedStarSixFourPaths_counterexample`,
  `exists_counterexample_unionThreePaths_pell_not_one_one`.
- **Conjecture and verified instances**: `OneOneAntimagicPellConjecture`,
  `oneOneAntimagicPellConjecture_def`, `oneOneAntimagicPellConjecture_iff`,
  `oneOneAntimagicPell_witness_three_two`, `oneOneAntimagicPell_witness_twenty_fourteen`,
  `oneOneAntimagicPell_witness_oneOneNine_eightyFour`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`lines 891–945`):
- Equation (13) (`\label{pell}`, `lines 903–908, 911, 922, 926`): negative Pell equation,
  infinitely many solutions, and first four positive solutions $(3,2)$, $(20,14)$, $(119,84)$,
  and $(696,492)$.
- Connected $(1, 1)$-antimagic graphs (`lines 908–909`):
  `connected_isArithmeticAntimagic_one_one_iff_iso_pathGraph_three` and
  `isAntimagicLabeling_pathGraph_three_isArithmeticAntimagic`.
- Double-star instances at $(20,14)$, $(119,84)$, and $(696,492)$ (`lines 911–912, 921–930`):
  `isArithmeticAntimagic_one_one_doubleStar_one_two_five`,
  `isArithmeticAntimagic_one_one_doubleStar_thirtyFour`,
  `not_isAntimagic_doubleStar_thirtyFour_of_le_two`, and
  `not_isAntimagic_doubleStar_696_492`.
- Forced $P_3$-component structure and double-counting upgrade (`lines 932–936`):
  `exists_threePathComponent_of_isNegativePellSolution`,
  `exists_threePathComponent_of_isArithmeticAntimagic_one_one`,
  `exists_iso_unionThreePaths_of_isArithmeticAntimagic_one_one`, and
  `isArithmeticAntimagicLabeling_one_one_of_unionThreePaths` (with the standing
  no-isolated-vertex hypothesis on $G$ from `line 932`, whose necessity for the standalone
  remark at `line 935` is witnessed by `isolatedStarSixFourPaths_counterexample`,
  $K_1 + S_6 + 4 P_3$).
- Conjecture 5 (`lines 941–944`): `OneOneAntimagicPellConjecture` and witnesses for
  $(3,2)$, $(20,14)$, and $(119,84)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Negative Pell Equation and First Four Positive Solutions -/

/-- Predicate expressing that `(n, m)` is a positive-vertex solution to the negative Pell equation
`(2n + 1)^2 - 2(2m + 1)^2 = -1` arising from `(1, 1)`-antimagic graphs. -/
def IsNegativePellSolution (n m : ℕ) : Prop :=
  1 ≤ n ∧ (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1

/-- Definitional unfolding of `IsNegativePellSolution`. -/
theorem isNegativePellSolution_def (n m : ℕ) :
    IsNegativePellSolution n m =
      (1 ≤ n ∧ (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1) := by rfl

/-- Characterization of `IsNegativePellSolution`. -/
@[simp, grind =]
theorem isNegativePellSolution_iff {n m : ℕ} :
    IsNegativePellSolution n m ↔
      1 ≤ n ∧ (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1 := Iff.rfl

/-- Every nonempty finite `(1, 1)`-antimagic graph has vertex and edge counts satisfying
`IsNegativePellSolution`. -/
theorem isNegativePellSolution_of_isArithmeticAntimagic_one_one {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (h : G.IsArithmeticAntimagic 1 1) :
    IsNegativePellSolution (Nat.card V) G.edgeSet.ncard :=
  isNegativePellSolution_iff.mpr ⟨Nat.card_pos, h.pell_eq_of_one_one⟩

/-- Recurrence step generating a larger negative Pell solution from `(n, m)` by multiplying
`(2n + 1) + (2m + 1)√2` by the norm-`1` unit `3 + 2√2`. -/
theorem IsNegativePellSolution.next {n m : ℕ} (h : IsNegativePellSolution n m) :
    IsNegativePellSolution (3 * n + 4 * m + 3) (2 * n + 3 * m + 2) := by
  rw [isNegativePellSolution_iff] at h ⊢
  refine ⟨by omega, ?_⟩
  push_cast
  linear_combination h.2

/-- `(3, 2)` is a negative Pell solution. -/
theorem isNegativePellSolution_three_two : IsNegativePellSolution 3 2 :=
  isNegativePellSolution_iff.mpr ⟨by omega, by norm_num⟩

/-- `(20, 14)` is a negative Pell solution. -/
theorem isNegativePellSolution_twenty_fourteen : IsNegativePellSolution 20 14 :=
  isNegativePellSolution_iff.mpr ⟨by omega, by norm_num⟩

/-- `(119, 84)` is a negative Pell solution. -/
theorem isNegativePellSolution_oneOneNine_eightyFour : IsNegativePellSolution 119 84 :=
  isNegativePellSolution_iff.mpr ⟨by omega, by norm_num⟩

/-- `(696, 492)` is a negative Pell solution. -/
theorem isNegativePellSolution_sixNineSix_fourNineTwo : IsNegativePellSolution 696 492 :=
  isNegativePellSolution_iff.mpr ⟨by omega, by norm_num⟩

/-- There exist infinitely many solutions `(n, m)` to `IsNegativePellSolution n m`. -/
theorem infinite_negativePell_solutions (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ IsNegativePellSolution n m := by
  induction N with
  | zero => exact ⟨3, 2, by omega, isNegativePellSolution_three_two⟩
  | succ N ih =>
    obtain ⟨n, m, hNn, hnm⟩ := ih
    have hn1 : 1 ≤ n := (isNegativePellSolution_iff.mp hnm).1
    exact ⟨3 * n + 4 * m + 3, 2 * n + 3 * m + 2, by omega, hnm.next⟩

/-- Every `IsNegativePellSolution n m` satisfies `3 ≤ n`. -/
theorem three_le_of_isNegativePellSolution {n m : ℕ} (h : IsNegativePellSolution n m) :
    3 ≤ n := by
  rw [isNegativePellSolution_iff] at h
  rcases h with ⟨hn1, heq⟩
  by_contra hlt
  have hn12 : n = 1 ∨ n = 2 := by omega
  rcases hn12 with rfl | rfl
  · norm_num at heq
    have hm : (2 * (m : ℤ) + 1) ^ 2 = 5 := by linarith
    have hm_le : m ≤ 1 := by exact_mod_cast (by nlinarith : (m : ℤ) ≤ 1)
    interval_cases m <;> norm_num at hm
  · norm_num at heq
    have hm : (2 * (m : ℤ) + 1) ^ 2 = 13 := by linarith
    have hm_le : m ≤ 2 := by exact_mod_cast (by nlinarith : (m : ℤ) ≤ 2)
    interval_cases m <;> norm_num at hm

/-- In `IsNegativePellSolution n m`, the edge count `m` is uniquely determined by `n`. -/
theorem IsNegativePellSolution.eq_of_fst_eq {n m₁ m₂ : ℕ}
    (h₁ : IsNegativePellSolution n m₁) (h₂ : IsNegativePellSolution n m₂) : m₁ = m₂ := by
  rw [isNegativePellSolution_iff] at h₁ h₂
  have hsq : (2 * (m₁ : ℤ) + 1) ^ 2 = (2 * (m₂ : ℤ) + 1) ^ 2 := by linarith [h₁.2, h₂.2]
  have hdiff : ((2 * (m₁ : ℤ) + 1) - (2 * (m₂ : ℤ) + 1)) *
      ((2 * (m₁ : ℤ) + 1) + (2 * (m₂ : ℤ) + 1)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h <;> omega

/-- If `IsNegativePellSolution 3 m`, then `m = 2`. -/
theorem eq_two_of_isNegativePellSolution_three {m : ℕ} (h : IsNegativePellSolution 3 m) :
    m = 2 :=
  h.eq_of_fst_eq isNegativePellSolution_three_two

/-- If `IsNegativePellSolution 20 m`, then `m = 14`. -/
theorem eq_fourteen_of_isNegativePellSolution_twenty {m : ℕ} (h : IsNegativePellSolution 20 m) :
    m = 14 :=
  h.eq_of_fst_eq isNegativePellSolution_twenty_fourteen

/-- If `IsNegativePellSolution 119 m`, then `m = 84`. -/
theorem eq_eightyFour_of_isNegativePellSolution_oneOneNine {m : ℕ}
    (h : IsNegativePellSolution 119 m) : m = 84 :=
  h.eq_of_fst_eq isNegativePellSolution_oneOneNine_eightyFour

/-- If `IsNegativePellSolution 696 m`, then `m = 492`. -/
theorem eq_fourNineTwo_of_isNegativePellSolution_sixNineSix {m : ℕ}
    (h : IsNegativePellSolution 696 m) : m = 492 :=
  h.eq_of_fst_eq isNegativePellSolution_sixNineSix_fourNineTwo

private lemma pell_descent {n m : ℕ} (h : IsNegativePellSolution n m) (hgt : 3 < n) :
    ∃ n' m' : ℕ, IsNegativePellSolution n' m' ∧ n' < n ∧
      n = 3 * n' + 4 * m' + 3 ∧ m = 2 * n' + 3 * m' + 2 := by
  rw [isNegativePellSolution_iff] at h
  set x : ℤ := 2 * (n : ℤ) + 1
  set y : ℤ := 2 * (m : ℤ) + 1
  have hx9 : 9 ≤ x := by dsimp [x]; omega
  have hy1 : 1 ≤ y := by dsimp [y]; omega
  have hpell : x ^ 2 - 2 * y ^ 2 = -1 := h.2
  set x' : ℤ := 3 * x - 4 * y
  set y' : ℤ := -2 * x + 3 * y
  have hpell' : x' ^ 2 - 2 * y' ^ 2 = -1 := by
    dsimp [x', y']; linear_combination hpell
  have hx'_pos : 0 < x' := by
    have h9 : 0 < (3 * x - 4 * y) * (3 * x + 4 * y) := by nlinarith
    have hsum_pos : 0 < 3 * x + 4 * y := by omega
    exact pos_of_mul_pos_left h9 hsum_pos.le
  have hx'_ne1 : x' ≠ 1 := by
    intro h1
    have h4y : 4 * y = 3 * x - 1 := by dsimp [x'] at h1; omega
    have hquad : (x - 7) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hquad with hx7 | hx1 <;> omega
  have hx'_ge3 : 3 ≤ x' := by
    have hodd : x' = 2 * (3 * (n : ℤ) - 4 * (m : ℤ) - 1) + 1 := by dsimp [x', x, y]; ring
    omega
  have hy'_pos : 0 < y' := by
    have h18 : 0 < (3 * y - 2 * x) * (3 * y + 2 * x) := by nlinarith
    have hsum_pos : 0 < 3 * y + 2 * x := by omega
    dsimp [y']; exact pos_of_mul_pos_left h18 hsum_pos.le
  have hx'_lt : x' < x := by
    have h4 : x ^ 2 < (2 * y) ^ 2 := by nlinarith
    have hlt : x < 2 * y := by nlinarith
    dsimp [x']; omega
  let n' : ℕ := (3 * (n : ℤ) - 4 * (m : ℤ) - 1).toNat
  let m' : ℕ := (-2 * (n : ℤ) + 3 * (m : ℤ)).toNat
  have hn'_eq : (n' : ℤ) = 3 * (n : ℤ) - 4 * (m : ℤ) - 1 := by
    refine Int.toNat_of_nonneg ?_
    have : 2 * (3 * (n : ℤ) - 4 * (m : ℤ) - 1) + 1 = x' := by dsimp [x', x, y]; ring
    omega
  have hm'_eq : (m' : ℤ) = -2 * (n : ℤ) + 3 * (m : ℤ) := by
    refine Int.toNat_of_nonneg ?_
    have : 2 * (-2 * (n : ℤ) + 3 * (m : ℤ)) + 1 = y' := by dsimp [y', x, y]; ring
    omega
  refine ⟨n', m', isNegativePellSolution_iff.mpr ⟨by omega, ?_⟩, ?_, ?_, ?_⟩
  · have hx'_rew : 2 * (n' : ℤ) + 1 = x' := by rw [hn'_eq]; dsimp [x', x, y]; ring
    have hy'_rew : 2 * (m' : ℤ) + 1 = y' := by rw [hm'_eq]; dsimp [y', x, y]; ring
    rw [hx'_rew, hy'_rew]; exact hpell'
  · have : (n' : ℤ) < (n : ℤ) := by
      have hx'_rew : 2 * (n' : ℤ) + 1 = x' := by rw [hn'_eq]; dsimp [x', x, y]; ring
      dsimp [x] at hx'_lt; omega
    omega
  · have : (n : ℤ) = 3 * (n' : ℤ) + 4 * (m' : ℤ) + 3 := by rw [hn'_eq, hm'_eq]; ring
    exact_mod_cast this
  · have : (m : ℤ) = 2 * (n' : ℤ) + 3 * (m' : ℤ) + 2 := by rw [hn'_eq, hm'_eq]; ring
    exact_mod_cast this

/-- Every `IsNegativePellSolution n m` strictly exceeding `3` satisfies `20 ≤ n`. -/
theorem twenty_le_of_isNegativePellSolution_gt_three {n m : ℕ}
    (h : IsNegativePellSolution n m) (hgt : 3 < n) : 20 ≤ n := by
  obtain ⟨n', m', h', _, hn_eq, _⟩ := pell_descent h hgt
  have hn'3 : 3 ≤ n' := three_le_of_isNegativePellSolution h'
  have hp' := (isNegativePellSolution_iff.mp h').2
  have hm'2 : 2 ≤ m' := by
    have hsq : 49 ≤ (2 * (n' : ℤ) + 1) ^ 2 := by nlinarith
    have hy : 25 ≤ (2 * (m' : ℤ) + 1) ^ 2 := by linarith
    nlinarith
  omega

/-- Every `IsNegativePellSolution n m` strictly exceeding `20` satisfies `119 ≤ n`. -/
theorem oneOneNine_le_of_isNegativePellSolution_gt_twenty {n m : ℕ}
    (h : IsNegativePellSolution n m) (hgt : 20 < n) : 119 ≤ n := by
  obtain ⟨n', m', h', _, hn_eq, _⟩ := pell_descent h (by omega)
  have hn'3 : 3 < n' := by
    by_contra hle
    have hn'3' : n' = 3 := by have := three_le_of_isNegativePellSolution h'; omega
    subst hn'3'
    have hm'2 : m' = 2 := eq_two_of_isNegativePellSolution_three h'
    omega
  have hn'20 : 20 ≤ n' := twenty_le_of_isNegativePellSolution_gt_three h' hn'3
  have hp' := (isNegativePellSolution_iff.mp h').2
  have hm'14 : 14 ≤ m' := by
    have hsq : 1681 ≤ (2 * (n' : ℤ) + 1) ^ 2 := by nlinarith
    have hy : 841 ≤ (2 * (m' : ℤ) + 1) ^ 2 := by linarith
    nlinarith
  omega

/-- Every `IsNegativePellSolution n m` strictly exceeding `119` satisfies `696 ≤ n`. -/
theorem sixNineSix_le_of_isNegativePellSolution_gt_oneOneNine {n m : ℕ}
    (h : IsNegativePellSolution n m) (hgt : 119 < n) : 696 ≤ n := by
  obtain ⟨n', m', h', _, hn_eq, _⟩ := pell_descent h (by omega)
  have hn'20 : 20 < n' := by
    by_contra hle
    rcases le_or_gt n' 3 with hle3 | hgt3
    · have hn'3 : n' = 3 := by have := three_le_of_isNegativePellSolution h'; omega
      subst hn'3
      have hm'2 := eq_two_of_isNegativePellSolution_three h'
      omega
    · have hn'20' : n' = 20 := by
        have := twenty_le_of_isNegativePellSolution_gt_three h' hgt3; omega
      subst hn'20'
      have hm'14 := eq_fourteen_of_isNegativePellSolution_twenty h'
      omega
  have hn'119 : 119 ≤ n' := oneOneNine_le_of_isNegativePellSolution_gt_twenty h' hn'20
  have hp' := (isNegativePellSolution_iff.mp h').2
  have hm'84 : 84 ≤ m' := by
    have hsq : 57121 ≤ (2 * (n' : ℤ) + 1) ^ 2 := by nlinarith
    have hy : 28561 ≤ (2 * (m' : ℤ) + 1) ^ 2 := by linarith
    nlinarith
  omega

/-! ### 2. Connected `(1, 1)`-Antimagic Classification -/

/-- Any connected finite `(1, 1)`-antimagic graph has at most `3` vertices. -/
theorem natCard_le_three_of_connected_isArithmeticAntimagic_one_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (h : G.IsArithmeticAntimagic 1 1) :
    Nat.card V ≤ 3 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ Nat.card V := Nat.card_pos
  have hpell := h.pell_eq_of_one_one
  have hconn_le : Nat.card V ≤ G.edgeSet.ncard + 1 := by
    simpa [Nat.card_coe_set_eq] using hconn.card_vert_le_card_edgeSet_add_one
  have hn_z : (1 : ℤ) ≤ (Nat.card V : ℤ) := by exact_mod_cast h1
  have hnm_z : (Nat.card V : ℤ) ≤ (G.edgeSet.ncard : ℤ) + 1 := by exact_mod_cast hconn_le
  have hlin : 2 * (Nat.card V : ℤ) - 1 ≤ 2 * (G.edgeSet.ncard : ℤ) + 1 := by omega
  have hsq : (2 * (Nat.card V : ℤ) - 1) ^ 2 ≤ (2 * (G.edgeSet.ncard : ℤ) + 1) ^ 2 := by nlinarith
  have hquad : (Nat.card V : ℤ) * ((Nat.card V : ℤ) - 3) ≤ 0 := by linarith
  have hn_le : (Nat.card V : ℤ) ≤ 3 := by nlinarith
  exact_mod_cast hn_le

/-- Every finite graph on `3` vertices with `2` edges is isomorphic to
`SimpleGraph.pathGraph 3`. -/
theorem iso_pathGraph_three_of_card_three_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V = 3) (hE : G.edgeSet.ncard = 2) :
    Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hsum : ∑ v : V, G.degree v = 4 := by
    rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset, Set.toFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hE]
  have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardV] at hle
  have hex_deg2 : ∃ c : V, G.degree c = 2 := by
    by_contra hno
    push Not at hno
    have hle1 : ∀ v : V, G.degree v ≤ 1 := fun v ↦ by
      have := hdeg_le v; have := hno v; omega
    have hle_sum : ∑ v : V, G.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hle1 v
    rw [Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul, mul_one] at hle_sum
    omega
  obtain ⟨c, hdeg_c⟩ := hex_deg2
  have hcard_er : (Finset.univ.erase c).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcardV]
  obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hmem_er : ∀ v : V, v = a ∨ v = b ∨ v = c := fun v ↦ by
    by_cases hvc : v = c
    · exact Or.inr (Or.inr hvc)
    · have hv : v ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩
      rw [her_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      exact hv.imp id Or.inl
  have hac : a ≠ c := (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_self a {b})).1
  have hbc : b ≠ c := (Finset.mem_erase.mp (her_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b))).1
  have hnb_c : G.neighborFinset c = Finset.univ.erase c := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset c w).mp hw)).symm, Finset.mem_univ w⟩) ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_c, hcard_er]
  have hadj_ca : G.Adj c a := (G.mem_neighborFinset c a).mp
    (hnb_c ▸ her_eq ▸ Finset.mem_insert_self a {b})
  have hadj_cb : G.Adj c b := (G.mem_neighborFinset c b).mp
    (hnb_c ▸ her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have huniv_eq : (Finset.univ : Finset V) = {a, b, c} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem_er v
  have hsum3 : G.degree a + G.degree b + G.degree c = 4 := by
    have hsum' := hsum
    rw [huniv_eq, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hsum'
    omega
  have hdeg_a_ge1 : 1 ≤ G.degree a := Finset.card_pos.mpr
    ⟨c, (G.mem_neighborFinset a c).mpr hadj_ca.symm⟩
  have hdeg_b_ge1 : 1 ≤ G.degree b := Finset.card_pos.mpr
    ⟨c, (G.mem_neighborFinset b c).mpr hadj_cb.symm⟩
  have hdeg_a : G.degree a = 1 := by omega
  have hnot_ab : ¬ G.Adj a b := by
    intro hadj_ab
    have hsub : ({c, b} : Finset V) ⊆ G.neighborFinset a := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwc | hwb
      · rw [hwc]; exact (G.mem_neighborFinset a c).mpr hadj_ca.symm
      · rw [hwb]; exact (G.mem_neighborFinset a b).mpr hadj_ab
    have h2 : 2 ≤ (G.neighborFinset a).card := by
      rw [← Finset.card_pair hbc.symm]
      exact Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_a] at h2
    omega
  have hnot_ba : ¬ G.Adj b a := fun h ↦ hnot_ab h.symm
  let toV : Fin 3 → V := fun i ↦ if i = 0 then a else if i = 1 then c else b
  have htoV_inj : Function.Injective toV := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [toV]
  have htoV_surj : Function.Surjective toV := fun v ↦ by
    rcases hmem_er v with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  let φ : SimpleGraph.pathGraph 3 ≃g G :=
    { toEquiv := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [toV] <;> dsimp
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hadj_ca.symm (by decide)
        · exact iff_of_false hnot_ab (by decide)
        · exact iff_of_true hadj_ca (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hadj_cb (by decide)
        · exact iff_of_false hnot_ba (by decide)
        · exact iff_of_true hadj_cb.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide) }
  exact ⟨φ.symm⟩

/-- A connected finite graph is `(1, 1)`-antimagic if and only if it is isomorphic to
`SimpleGraph.pathGraph 3`. -/
theorem connected_isArithmeticAntimagic_one_one_iff_iso_pathGraph_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsArithmeticAntimagic 1 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  refine ⟨fun h ↦ ?_, fun ⟨φ⟩ ↦
    (φ.isArithmeticAntimagic_iff 1 1).mpr SimpleGraph.isArithmeticAntimagic_pathGraph_three⟩
  have : Nonempty V := hconn.nonempty
  have hpell := isNegativePellSolution_of_isArithmeticAntimagic_one_one h
  have h3_le : 3 ≤ Nat.card V := three_le_of_isNegativePellSolution hpell
  have hle_3 : Nat.card V ≤ 3 :=
    natCard_le_three_of_connected_isArithmeticAntimagic_one_one hconn h
  have hV : Nat.card V = 3 := by omega
  have hE : G.edgeSet.ncard = 2 :=
    eq_two_of_isNegativePellSolution_three (hV ▸ hpell)
  exact iso_pathGraph_three_of_card_three_two hV hE

/-- Every antimagic edge labeling of `SimpleGraph.pathGraph 3` is `(1, 1)`-antimagic. -/
theorem isAntimagicLabeling_pathGraph_three_isArithmeticAntimagic
    (f : (SimpleGraph.pathGraph 3).EdgeLabeling ℕ)
    (hf : (SimpleGraph.pathGraph 3).IsAntimagicLabeling f) :
    (SimpleGraph.pathGraph 3).IsArithmeticAntimagicLabeling 1 1 f := by
  have hno_iso : ∀ v : Fin 3, ∃ w : Fin 3, (SimpleGraph.pathGraph 3).Adj v w := fun v ↦ by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hV : Nat.card (Fin 3) = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : (SimpleGraph.pathGraph 3).edgeSet.ncard = 2 := by
    have htree := (SimpleGraph.isTree_pathGraph.mpr (by decide : 3 ≠ 0)).ncard_edgeSet_add_one
    rw [hV] at htree; omega
  exact hf.isArithmeticAntimagicLabeling_one_one_of_card_eq hno_iso (by rw [hV, hE])

/-! ### 3. Double-Star `(1, 1)`-Antimagic Cases `(20, 14)`, `(119, 84)`, `(696, 492)` -/

private lemma no_isolated_unionThreePaths {V : Type*} {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) (c : ℕ) :
    ∀ x : V ⊕ (Σ _ : Fin c, Fin 3), ∃ y, (unionThreePaths G c).Adj x y := by
  rintro (v | ⟨i, k⟩)
  · obtain ⟨w, hw⟩ := hno_iso v
    exact ⟨.inl w, by rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]⟩
  · fin_cases k
    · exact ⟨.inr ⟨i, 1⟩, adj_unionThreePaths_inr_zero_one G c i⟩
    · exact ⟨.inr ⟨i, 0⟩, (adj_unionThreePaths_inr_zero_one G c i).symm⟩
    · exact ⟨.inr ⟨i, 1⟩, adj_unionThreePaths_inr_two_one G c i⟩

/-- For `(n, m) = (20, 14)`, `unionThreePaths (SimpleGraph.doubleStar 1 2) 5` is
`(1, 1)`-antimagic. -/
theorem isArithmeticAntimagic_one_one_doubleStar_one_two_five :
    (unionThreePaths (SimpleGraph.doubleStar 1 2) 5).IsArithmeticAntimagic 1 1 := by
  have hanti : (unionThreePaths (SimpleGraph.doubleStar 1 2) 5).IsAntimagic :=
    isAntimagic_doubleStar_unionThreePaths_five (by decide) (by decide) (by decide)
  have hV : Nat.card ((Option (Fin 1) ⊕ Option (Fin 2)) ⊕ (Σ _ : Fin 5, Fin 3)) = 20 := by
    rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  have hE : (unionThreePaths (SimpleGraph.doubleStar 1 2) 5).edgeSet.ncard = 14 := by
    rw [ncard_edgeSet_doubleStar_unionThreePaths]
  exact hanti.isArithmeticAntimagic_one_one_of_card_eq
    (no_isolated_unionThreePaths (doubleStar_no_isolated 1 2) 5) (by rw [hV, hE])

/-- For `(n, m) = (119, 84)` and `3 ≤ a ≤ b` with `a + b = 15`,
`unionThreePaths (SimpleGraph.doubleStar a b) 34` is `(1, 1)`-antimagic. -/
theorem isArithmeticAntimagic_one_one_doubleStar_thirtyFour {a b : ℕ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hsum : a + b = 15) :
    (unionThreePaths (SimpleGraph.doubleStar a b) 34).IsArithmeticAntimagic 1 1 := by
  have htau : 2 * ((a + b + 1 : ℕ) : ℤ) + 2 ≤ tauZero (a + b + 1) := by
    have hm : a + b + 1 = 16 := by omega
    rw [hm, tauZero_sixteen]
    norm_num
  have hanti : (unionThreePaths (SimpleGraph.doubleStar a b) 34).IsAntimagic := by
    have h34 : 2 * (a + b + 1) + 2 = 34 := by omega
    rw [← h34]
    exact isAntimagic_doubleStar_two_mul_add_two ha hab htau
  have hV : Nat.card ((Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin 34, Fin 3)) = 119 := by
    rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    omega
  have hE : (unionThreePaths (SimpleGraph.doubleStar a b) 34).edgeSet.ncard = 84 := by
    rw [ncard_edgeSet_doubleStar_unionThreePaths]; omega
  exact hanti.isArithmeticAntimagic_one_one_of_card_eq
    (no_isolated_unionThreePaths (doubleStar_no_isolated a b) 34) (by rw [hV, hE])

/-- Sharpness of `3 ≤ a` at `(119, 84)`: for `1 ≤ a ≤ 2`, `a ≤ b`, and `a + b = 15`,
`unionThreePaths (SimpleGraph.doubleStar a b) 34` is not antimagic. -/
theorem not_isAntimagic_doubleStar_thirtyFour_of_le_two {a b : ℕ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hab : a ≤ b) (hsum : a + b = 15) :
    ¬ (unionThreePaths (SimpleGraph.doubleStar a b) 34).IsAntimagic := by
  intro h
  have hle := c_le_doubleStarTauFormula_of_isAntimagic ha hab h
  rw [doubleStarTauFormula_of_le_two ha2, le_min_iff, tauLinear_def] at hle
  omega

/-- Sharpness of `3 ≤ a` at `(119, 84)`: for `1 ≤ a ≤ 2`, `a ≤ b`, and `a + b = 15`,
`unionThreePaths (SimpleGraph.doubleStar a b) 34` is not `(1, 1)`-antimagic. -/
theorem not_isArithmeticAntimagic_one_one_doubleStar_thirtyFour_of_le_two {a b : ℕ}
    (ha : 1 ≤ a) (ha2 : a ≤ 2) (hab : a ≤ b) (hsum : a + b = 15) :
    ¬ (unionThreePaths (SimpleGraph.doubleStar a b) 34).IsArithmeticAntimagic 1 1 :=
  fun h ↦ not_isAntimagic_doubleStar_thirtyFour_of_le_two ha ha2 hab hsum h.isAntimagic

/-- Any `S_{a,b} + c P_3` on `696` vertices and `492` edges satisfies `a + b + 1 = 86` and
`c = 203`. -/
theorem doubleStar_unionThreePaths_sixNineSix_fourNineTwo_params {a b c : ℕ}
    (hV : Nat.card ((Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)) = 696)
    (hE : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = 492) :
    a + b + 1 = 86 ∧ c = 203 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hV
  rw [ncard_edgeSet_doubleStar_unionThreePaths] at hE
  omega

/-- At `(696, 492)`, no double-star union `unionThreePaths (SimpleGraph.doubleStar a b) c` with
`1 ≤ a ≤ b` is antimagic. -/
theorem not_isAntimagic_doubleStar_696_492 {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hV : Nat.card ((Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)) = 696)
    (hE : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = 492) :
    ¬ (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  intro h
  obtain ⟨hm, hc⟩ := doubleStar_unionThreePaths_sixNineSix_fourNineTwo_params hV hE
  have hb : 1 ≤ b := ha.trans hab
  have hlin := c_le_linear_bound_of_isAntimagic h
  rw [ncard_edgeSet_doubleStar a b, internalEdgeCount_doubleStar ha hb,
    threePathComponentCount_doubleStar ha hb] at hlin
  omega

/-- At `(696, 492)`, no double-star union `unionThreePaths (SimpleGraph.doubleStar a b) c` with
`1 ≤ a ≤ b` is `(1, 1)`-antimagic. -/
theorem not_isArithmeticAntimagic_one_one_doubleStar_696_492 {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b)
    (hV : Nat.card ((Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)) = 696)
    (hE : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = 492) :
    ¬ (unionThreePaths (SimpleGraph.doubleStar a b) c).IsArithmeticAntimagic 1 1 :=
  fun h ↦ not_isAntimagic_doubleStar_696_492 ha hab hV hE h.isAntimagic

/-! ### 4. General `(1, 1)`-Antimagic $P_3$-Component Structure and Double Counting -/

/-- Every `(1, 1)`-antimagic finite graph has no isolated vertices. -/
theorem no_isolated_of_isArithmeticAntimagic_one_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.IsArithmeticAntimagic 1 1) (v : V) : ∃ w : V, G.Adj v w := by
  obtain ⟨f, hf⟩ := SimpleGraph.isArithmeticAntimagic_iff.mp h
  have hv_mem : G.inducedWeight f v ∈ G.weightSet f := SimpleGraph.mem_weightSet_iff.mpr ⟨v, rfl⟩
  rw [hf.weightSet_eq] at hv_mem
  obtain ⟨i, hi⟩ := hv_mem
  simp only [mul_one] at hi
  have hpos : 1 ≤ G.inducedWeight f v := by omega
  by_contra hno
  push Not at hno
  have h0 := SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f hno
  omega

/-- No connected component of a finite antimagic graph is isomorphic to
`SimpleGraph.pathGraph 2`. -/
theorem isEmpty_component_iso_pathGraph_two_of_isAntimagic {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : G.IsAntimagic) (K : G.ConnectedComponent) :
    IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2) := by
  refine ⟨fun φ ↦ ?_⟩
  let u : V := (φ.symm 0).1
  let v : V := (φ.symm 1).1
  have huv_ne : u ≠ v := fun heq ↦ by
    have := φ.symm.injective (Subtype.ext heq)
    simp at this
  have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
  have huv : G.Adj u v := φ.symm.map_rel_iff.mpr h01
  have hu_leaf : G.IsLeaf u := by
    refine ⟨v, huv, fun w hw ↦ ?_⟩
    have hw_supp : w ∈ K.supp := K.mem_supp_of_adj_mem_supp (φ.symm 0).2 hw
    have hadj_ind : (G.induce K.supp).Adj (φ.symm 0) ⟨w, hw_supp⟩ := hw
    have hadj_p2 : (SimpleGraph.pathGraph 2).Adj 0 (φ ⟨w, hw_supp⟩) := by
      simpa using φ.map_rel_iff.mpr hadj_ind
    have hfin : φ ⟨w, hw_supp⟩ = 1 := by
      by_cases h0 : φ ⟨w, hw_supp⟩ = 0
      · rw [h0] at hadj_p2; exact absurd hadj_p2 (by decide)
      · have hlt := (φ ⟨w, hw_supp⟩).isLt
        have hv0 : (φ ⟨w, hw_supp⟩).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
        exact Fin.ext (by omega)
    have hsub : (⟨w, hw_supp⟩ : K.supp) = φ.symm 1 :=
      (φ.symm_apply_apply ⟨w, hw_supp⟩).symm.trans (congrArg φ.symm hfin)
    exact congrArg Subtype.val hsub
  have hv_leaf : G.IsLeaf v := by
    refine ⟨u, huv.symm, fun w hw ↦ ?_⟩
    have hw_supp : w ∈ K.supp := K.mem_supp_of_adj_mem_supp (φ.symm 1).2 hw
    have hadj_ind : (G.induce K.supp).Adj (φ.symm 1) ⟨w, hw_supp⟩ := hw
    have hadj_p2 : (SimpleGraph.pathGraph 2).Adj 1 (φ ⟨w, hw_supp⟩) := by
      simpa using φ.map_rel_iff.mpr hadj_ind
    have hfin : φ ⟨w, hw_supp⟩ = 0 := by
      by_cases h1 : φ ⟨w, hw_supp⟩ = 1
      · rw [h1] at hadj_p2; exact absurd hadj_p2 (by decide)
      · have hlt := (φ ⟨w, hw_supp⟩).isLt
        have hv1 : (φ ⟨w, hw_supp⟩).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
        exact Fin.ext (by omega)
    have hsub : (⟨w, hw_supp⟩ : K.supp) = φ.symm 0 :=
      (φ.symm_apply_apply ⟨w, hw_supp⟩).symm.trans (congrArg φ.symm hfin)
    exact congrArg Subtype.val hsub
  obtain ⟨f, _, hf_inj⟩ := SimpleGraph.isAntimagic_iff.mp h
  have heq_w : G.inducedWeight f u = G.inducedWeight f v := by
    rw [SimpleGraph.inducedWeight_of_isLeaf f hu_leaf huv,
      SimpleGraph.inducedWeight_of_isLeaf f hv_leaf huv.symm]
    exact congrArg f (Subtype.ext Sym2.eq_swap)
  exact huv_ne (hf_inj heq_w)

private lemma iso_pathGraph_two_of_card_two_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V = 2) (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = 2 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨b, hab⟩ := hno_iso a
  have hne : a ≠ b := G.ne_of_adj hab
  have hmem : ∀ v : V, v = a ∨ v = b := fun v ↦ by
    by_contra hnot
    push Not at hnot
    have hsub : ({a, b, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : 3 ≤ Fintype.card V := by
      have h3 : ({a, b, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hnot.2.symm]
        simp [hne, hnot.1.symm]
      rw [← h3, ← Finset.card_univ]
      exact Finset.card_le_card hsub
    omega
  let toV : Fin 2 → V := fun i ↦ if i = 0 then a else b
  have htoV_inj : Function.Injective toV := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [toV]
  have htoV_surj : Function.Surjective toV := fun v ↦ by
    rcases hmem v with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let φ : SimpleGraph.pathGraph 2 ≃g G :=
    { toEquiv := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [toV] <;> dsimp
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hab (by decide)
        · exact iff_of_true hab.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide) }
  exact ⟨φ.symm⟩

/-- If a finite graph `G` has no isolated vertices, no $K_2$ components, and no $P_3$ components,
then `3 * Nat.card V ≤ 4 * G.edgeSet.ncard`. -/
theorem three_four_card_le_edges_of_no_small_components {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hno_k2 : ∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2))
    (hno_p3 : ∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)) :
    3 * Nat.card V ≤ 4 * G.edgeSet.ncard := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcomp_no_iso : ∀ (K : G.ConnectedComponent) (x : K), ∃ y : K, K.toSimpleGraph.Adj x y := by
    intro K x
    obtain ⟨w, hw⟩ := hno_iso x.1
    exact ⟨⟨w, K.mem_supp_of_adj_mem_supp x.2 hw⟩, hw⟩
  have hcomp_bound : ∀ K : G.ConnectedComponent,
      3 * K.supp.ncard ≤ 4 * K.toSimpleGraph.edgeSet.ncard := by
    intro K
    have hconn := K.connected_toSimpleGraph
    have hvert_le : K.supp.ncard ≤ K.toSimpleGraph.edgeSet.ncard + 1 := by
      simpa [SimpleGraph.ConnectedComponent.ncard_supp, Nat.card_coe_set_eq] using
        hconn.card_vert_le_card_edgeSet_add_one
    have h2_le_vert : 2 ≤ K.supp.ncard := by
      obtain ⟨x⟩ := hconn.nonempty
      obtain ⟨y, hy⟩ := hcomp_no_iso K x
      have hinj : Function.Injective (fun b : Bool ↦ if b then x else y) := by
        intro b₁ b₂ heq
        cases b₁ <;> cases b₂ <;> simp_all [K.toSimpleGraph.ne_of_adj hy]
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa [SimpleGraph.ConnectedComponent.ncard_supp] using hle
    have hne_vert2 : K.supp.ncard ≠ 2 := fun h2 ↦ by
      rw [SimpleGraph.ConnectedComponent.ncard_supp] at h2
      obtain ⟨φ⟩ := iso_pathGraph_two_of_card_two_adj h2 (hcomp_no_iso K)
      exact (hno_k2 K).false φ
    have h3_le_edge : 3 ≤ K.toSimpleGraph.edgeSet.ncard := by
      by_contra hlt
      have hle2 : K.toSimpleGraph.edgeSet.ncard ≤ 2 := by omega
      have hvert3 : K.supp.ncard = 3 := by omega
      have hedge2 : K.toSimpleGraph.edgeSet.ncard = 2 := by omega
      rw [SimpleGraph.ConnectedComponent.ncard_supp] at hvert3
      obtain ⟨φ⟩ := iso_pathGraph_three_of_card_three_two hvert3 hedge2
      exact (hno_p3 K).false φ
    omega
  calc
    3 * Nat.card V
        = 3 * ∑ K : G.ConnectedComponent, K.supp.ncard := by
            rw [SimpleGraph.sum_connectedComponent_ncard_supp]
    _ = ∑ K : G.ConnectedComponent, 3 * K.supp.ncard := Finset.mul_sum _ _ _
    _ ≤ ∑ K : G.ConnectedComponent, 4 * K.toSimpleGraph.edgeSet.ncard :=
          Finset.sum_le_sum fun K _ ↦ hcomp_bound K
    _ = 4 * ∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeSet.ncard :=
          (Finset.mul_sum _ _ _).symm
    _ = 4 * G.edgeSet.ncard := by rw [SimpleGraph.sum_connectedComponent_ncard_edgeSet]

/-- Every finite graph whose vertex and edge counts satisfy `IsNegativePellSolution` and which has
no isolated vertices and no $K_2$ components contains at least one connected component isomorphic
to `SimpleGraph.pathGraph 3`. -/
theorem exists_threePathComponent_of_isNegativePellSolution {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (hpell : IsNegativePellSolution (Nat.card V) G.edgeSet.ncard)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hno_k2 : ∀ K : G.ConnectedComponent,
      IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 2)) :
    ∃ K : G.ConnectedComponent, Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3) := by
  by_contra hno
  push Not at hno
  have hno_p3 :
      ∀ K : G.ConnectedComponent, IsEmpty (G.induce K.supp ≃g SimpleGraph.pathGraph 3) :=
    hno
  have h34 := three_four_card_le_edges_of_no_small_components hno_iso hno_k2 hno_p3
  rw [isNegativePellSolution_iff] at hpell
  have h1 : (1 : ℤ) ≤ (Nat.card V : ℤ) := by exact_mod_cast hpell.1
  have h34_z : 3 * (Nat.card V : ℤ) ≤ 4 * (G.edgeSet.ncard : ℤ) := by exact_mod_cast h34
  have hlin : 3 * (Nat.card V : ℤ) + 2 ≤ 2 * (2 * (G.edgeSet.ncard : ℤ) + 1) := by omega
  have hsq : (3 * (Nat.card V : ℤ) + 2) ^ 2 ≤
      4 * (2 * (G.edgeSet.ncard : ℤ) + 1) ^ 2 := by nlinarith
  nlinarith [hpell.2]

/-- Every nonempty finite `(1, 1)`-antimagic graph contains at least one connected component
isomorphic to `SimpleGraph.pathGraph 3`. -/
theorem exists_threePathComponent_of_isArithmeticAntimagic_one_one {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (h : G.IsArithmeticAntimagic 1 1) :
    ∃ K : G.ConnectedComponent, Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3) :=
  exists_threePathComponent_of_isNegativePellSolution
    (isNegativePellSolution_of_isArithmeticAntimagic_one_one h)
    (no_isolated_of_isArithmeticAntimagic_one_one h)
    (isEmpty_component_iso_pathGraph_two_of_isAntimagic h.isAntimagic)

/-- Every nonempty finite `(1, 1)`-antimagic graph decomposes as `unionThreePaths G' c` with
`1 ≤ c`, no isolated vertices in `G'`, and `threePathComponentCount G' = 0`. -/
theorem exists_iso_unionThreePaths_of_isArithmeticAntimagic_one_one {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (h : G.IsArithmeticAntimagic 1 1) :
    ∃ (W : Type) (_ : Fintype W) (G' : SimpleGraph W) (c : ℕ),
      1 ≤ c ∧ (∀ w : W, ∃ u : W, G'.Adj w u) ∧ threePathComponentCount G' = 0 ∧
        Nonempty (G ≃g unionThreePaths G' c) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let TFin : Finset G.ConnectedComponent :=
    Finset.univ.filter fun K ↦ Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)
  let c : ℕ := TFin.card
  obtain ⟨K₀, hK₀⟩ := exists_threePathComponent_of_isArithmeticAntimagic_one_one h
  have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨K₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₀⟩⟩
  let eT : Fin c ≃ TFin := (Finset.equivFin TFin).symm
  let φ : ∀ i : Fin c, G.induce (eT i).1.supp ≃g SimpleGraph.pathGraph 3 :=
    fun i ↦ Classical.choice (Finset.mem_filter.mp (eT i).2).2
  let S_non : Set V := {v : V | G.connectedComponentMk v ∉ TFin}
  let G_non : SimpleGraph S_non := G.induce S_non
  have hS_fin : Finite S_non := Subtype.finite
  let eW : S_non ≃ Fin (Nat.card S_non) := Finite.equivFin S_non
  let W : Type := Fin (Nat.card S_non)
  let G' : SimpleGraph W := G_non.comap eW.symm
  have ψW : G_non ≃g G' :=
    { toEquiv := eW
      map_rel_iff' := fun {a b} ↦ by
        change G_non.Adj (eW.symm (eW a)) (eW.symm (eW b)) ↔ G_non.Adj a b
        rw [eW.symm_apply_apply, eW.symm_apply_apply] }
  have hcomp_supp : ∀ {i : Fin c} {v : V} (hv : G.connectedComponentMk v ∈ TFin),
      eT.symm ⟨G.connectedComponentMk v, hv⟩ = i → v ∈ (eT i).1.supp := by
    intro i v hv hi
    have heq : (eT (eT.symm ⟨G.connectedComponentMk v, hv⟩)).1 = G.connectedComponentMk v :=
      congrArg Subtype.val (eT.apply_symm_apply ⟨G.connectedComponentMk v, hv⟩)
    rw [hi] at heq
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr heq.symm
  let toFun : V → S_non ⊕ (Σ _ : Fin c, Fin 3) := fun v ↦
    if hv : G.connectedComponentMk v ∈ TFin then
      let i := eT.symm ⟨G.connectedComponentMk v, hv⟩
      .inr ⟨i, φ i ⟨v, hcomp_supp hv rfl⟩⟩
    else .inl ⟨v, hv⟩
  let invFun : S_non ⊕ (Σ _ : Fin c, Fin 3) → V
    | .inl w => w.1
    | .inr ⟨i, u⟩ => ((φ i).symm u).1
  have hto_inr : ∀ (i : Fin c) (v : V) (hv : v ∈ (eT i).1.supp),
      toFun v = .inr ⟨i, φ i ⟨v, hv⟩⟩ := by
    intro i v hv
    have hK_eq : G.connectedComponentMk v = (eT i).1 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv
    have hmem : G.connectedComponentMk v ∈ TFin := hK_eq ▸ (eT i).2
    have hi : eT.symm ⟨G.connectedComponentMk v, hmem⟩ = i :=
      eT.symm_apply_eq.mpr (Subtype.ext hK_eq)
    dsimp only [toFun]
    split_ifs
    congr 1
    generalize_proofs hp
    subst hi
    rfl
  have hto_inl : ∀ (v : V) (hv : G.connectedComponentMk v ∉ TFin), toFun v = .inl ⟨v, hv⟩ := by
    intro v hv; dsimp only [toFun]; split_ifs; rfl
  have ψ_decomp : G ≃g (G_non ⊕g disjointCopies c (SimpleGraph.pathGraph 3)) :=
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun v ↦ by
            by_cases hv : G.connectedComponentMk v ∈ TFin
            · dsimp only [toFun]
              split_ifs
              change ((φ _).symm (φ _ ⟨v, _⟩)).1 = v
              rw [(φ _).symm_apply_apply]
            · rw [hto_inl v hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨i, u⟩)
            · exact hto_inl v hv
            · change toFun ((φ i).symm u).1 = .inr ⟨i, u⟩
              rw [hto_inr i ((φ i).symm u).1 ((φ i).symm u).2, (φ i).apply_symm_apply] }
      map_rel_iff' := by
        intro u v
        change (G_non ⊕g disjointCopies c (SimpleGraph.pathGraph 3)).Adj (toFun u) (toFun v) ↔
          G.Adj u v
        by_cases hu : G.connectedComponentMk u ∈ TFin <;>
          by_cases hv : G.connectedComponentMk v ∈ TFin
        · obtain ⟨i, hi⟩ : ∃ i, eT.symm ⟨G.connectedComponentMk u, hu⟩ = i := ⟨_, rfl⟩
          obtain ⟨j, hj⟩ : ∃ j, eT.symm ⟨G.connectedComponentMk v, hv⟩ = j := ⟨_, rfl⟩
          have hu_supp : u ∈ (eT i).1.supp := hcomp_supp hu hi
          have hv_supp : v ∈ (eT j).1.supp := hcomp_supp hv hj
          rw [hto_inr i u hu_supp, hto_inr j v hv_supp, SimpleGraph.sum_adj_inr,
            disjointCopies_adj]
          dsimp only
          refine ⟨fun ⟨hij, hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
          · subst hij
            exact (φ i).map_rel_iff.mp hadj
          · have hK_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
              SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
            have hij : i = j := by
              rw [← hi, ← hj]
              congr 1; exact Subtype.ext hK_eq
            subst hij
            exact ⟨rfl, (φ i).map_rel_iff.mpr hadj⟩
        · rw [hto_inr _ u (hcomp_supp hu rfl), hto_inl v hv]
          refine ⟨fun h ↦ by simp at h, fun hadj ↦ ?_⟩
          have hK_eq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          exact absurd (hK_eq ▸ hu) hv
        · rw [hto_inl u hu, hto_inr _ v (hcomp_supp hv rfl)]
          refine ⟨fun h ↦ by simp at h, fun hadj ↦ ?_⟩
          have hK_eq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          exact absurd hv (hK_eq ▸ hu)
        · rw [hto_inl u hu, hto_inl v hv, SimpleGraph.sum_adj_inl]
          rfl }
  have ψ_rew : (G' ⊕g disjointCopies c (SimpleGraph.pathGraph 3)) ≃g unionThreePaths G' c :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {_ _} ↦ by rw [unionThreePaths_def]; rfl }
  have ψ_iso : G ≃g unionThreePaths G' c :=
    (ψ_decomp.trans (SimpleGraph.Iso.sumCongr ψW SimpleGraph.Iso.refl)).trans ψ_rew
  have hno_iso_G' : ∀ w : W, ∃ u : W, G'.Adj w u := by
    intro w
    obtain ⟨v', hv'⟩ := no_isolated_of_isArithmeticAntimagic_one_one h (ψ_iso.symm (.inl w))
    have hadj : (unionThreePaths G' c).Adj (.inl w) (ψ_iso v') := by
      have := ψ_iso.map_rel_iff.mpr hv'
      rwa [ψ_iso.apply_symm_apply] at this
    rcases hres : ψ_iso v' with u | p
    · rw [hres, unionThreePaths_def, SimpleGraph.sum_adj_inl] at hadj
      exact ⟨u, hadj⟩
    · rw [hres, unionThreePaths_def] at hadj; simp at hadj
  have ht0_non : threePathComponentCount G_non = 0 := by
    rw [threePathComponentCount_def]
    suffices hempty : {L : G_non.ConnectedComponent |
        Nonempty (G_non.induce L.supp ≃g SimpleGraph.pathGraph 3)} = ∅ by
      rw [hempty, Set.ncard_empty]
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
    refine ⟨fun ψ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := L.nonempty_supp
    let K : G.ConnectedComponent := G.connectedComponentMk x₀.1
    have hK_not : K ∉ TFin := x₀.2
    have hsub_S : ∀ y : V, y ∈ K.supp → y ∈ S_non := fun y hy ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
      change G.connectedComponentMk y ∉ TFin
      rw [hy]; exact hK_not
    have hvS : ∀ {u v : V}, G.Walk u v → u ∈ S_non → v ∈ S_non := fun p hu ↦ by
      change G.connectedComponentMk _ ∉ TFin
      rwa [SimpleGraph.ConnectedComponent.sound p.reachable.symm]
    have hwalk_lift : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S_non),
        ∃ _q : G_non.Walk ⟨u, hu⟩ ⟨v, hvS p hu⟩, True := by
      intro u v p hu
      induction p with
      | nil => exact ⟨.nil, trivial⟩
      | @cons a b d hab p ih =>
        have hbS : b ∈ S_non := by
          change G.connectedComponentMk b ∉ TFin
          rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hab]
          exact hu
        have hab' : G_non.Adj ⟨a, hu⟩ ⟨b, hbS⟩ := hab
        obtain ⟨q, _⟩ := ih hbS
        exact ⟨.cons hab' q, trivial⟩
    have h_to_supp : ∀ (y : V) (hy : y ∈ K.supp), (⟨y, hsub_S y hy⟩ : S_non) ∈ L.supp := by
      intro y hy
      have hreach : G.Reachable x₀.1 y := K.reachable_of_mem_supp
        (SimpleGraph.ConnectedComponent.connectedComponentMk_mem) hy
      obtain ⟨p⟩ := hreach
      obtain ⟨q, _⟩ := hwalk_lift p x₀.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₀ ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr q.reachable.symm).trans hx₀
    have h_from_supp : ∀ x : S_non, x ∈ L.supp → x.1 ∈ K.supp := by
      intro x hx
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hx₀ ⊢
      have hreach : G_non.Reachable x₀ x :=
        SimpleGraph.ConnectedComponent.exact (hx₀.trans hx.symm)
      obtain ⟨q⟩ := hreach
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        (q.map (SimpleGraph.Embedding.induce S_non).toHom).reachable.symm)
    let χ : G.induce K.supp ≃g G_non.induce L.supp :=
      { toFun := fun y ↦ ⟨⟨y.1, hsub_S y.1 y.2⟩, h_to_supp y.1 y.2⟩
        invFun := fun x ↦ ⟨x.1.1, h_from_supp x.1 x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact hK_not (Finset.mem_filter.mpr ⟨Finset.mem_univ K, ⟨χ.trans ψ⟩⟩)
  have ht0 : threePathComponentCount G' = 0 :=
    (threePathComponentCount_eq_of_iso ψW).symm.trans ht0_non
  exact ⟨W, inferInstance, G', c, hc_pos, hno_iso_G', ht0, ⟨ψ_iso⟩⟩

/-- **Double-counting upgrade for $G + c P_3$ (labeling form)**: if `G` is finite without
isolated vertices, `unionThreePaths G c` satisfies the negative Pell equation, and `f` is any
antimagic edge labeling of `unionThreePaths G c`, then `f` is `(1, 1)`-antimagic. -/
theorem isArithmeticAntimagicLabeling_one_one_of_unionThreePaths {V : Type*} [Finite V]
    {G : SimpleGraph V} (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) {c : ℕ}
    (hpell : (2 * ((Nat.card V + 3 * c : ℕ) : ℤ) + 1) ^ 2 -
      2 * (2 * ((G.edgeSet.ncard + 2 * c : ℕ) : ℤ) + 1) ^ 2 = -1)
    {f : (unionThreePaths G c).EdgeLabeling ℕ}
    (hf : (unionThreePaths G c).IsAntimagicLabeling f) :
    (unionThreePaths G c).IsArithmeticAntimagicLabeling 1 1 f := by
  refine hf.isArithmeticAntimagicLabeling_one_one_of_card_eq
    (no_isolated_unionThreePaths hno_iso c) ?_
  rw [natCard_unionThreePaths_verts, ncard_edgeSet_unionThreePaths]
  set N : ℕ := Nat.card V + 3 * c
  set M : ℕ := G.edgeSet.ncard + 2 * c
  have hz : (N : ℤ) * ((N : ℤ) + 1) = 2 * (M : ℤ) * ((M : ℤ) + 1) := by linarith
  exact_mod_cast hz

/-- **Double-counting upgrade for $G + c P_3$**: if `G` is finite without isolated vertices,
`unionThreePaths G c` satisfies the negative Pell equation, and `unionThreePaths G c` is
antimagic, then `unionThreePaths G c` is `(1, 1)`-antimagic. -/
theorem isArithmeticAntimagic_one_one_of_unionThreePaths {V : Type*} [Finite V]
    {G : SimpleGraph V} (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) {c : ℕ}
    (hpell : (2 * ((Nat.card V + 3 * c : ℕ) : ℤ) + 1) ^ 2 -
      2 * (2 * ((G.edgeSet.ncard + 2 * c : ℕ) : ℤ) + 1) ^ 2 = -1)
    (h : (unionThreePaths G c).IsAntimagic) :
    (unionThreePaths G c).IsArithmeticAntimagic 1 1 :=
  let ⟨f, hf⟩ := h
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨f, isArithmeticAntimagicLabeling_one_one_of_unionThreePaths hno_iso hpell hf⟩

/-- The 20-vertex, 14-edge graph $K_1 + S_6 + 4 P_3$, witnessing the necessity of the
no-isolated-vertex hypothesis in the double-counting upgrade to `(1, 1)`-antimagicness. -/
abbrev isolatedStarSixFourPaths_counterexample :
    SimpleGraph ((Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3)) :=
  unionThreePaths ((⊥ : SimpleGraph Unit) ⊕g SimpleGraph.starGraph (none : Option (Fin 6))) 4

private def starSixTag : Option (Fin 6) → Option (Fin 6) → Fin 6
  | none, some k => k
  | some k, none => k
  | _, _ => 0

private lemma starSixTag_symm (x y : Option (Fin 6)) : starSixTag x y = starSixTag y x := by
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

private def starSixEdgeEquiv :
    Fin 6 ≃ (SimpleGraph.starGraph (none : Option (Fin 6))).edgeSet where
  toFun k := ⟨s(none, some k), by simp⟩
  invFun e := Sym2.lift ⟨starSixTag, starSixTag_symm⟩ e.1
  left_inv k := rfl
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (SimpleGraph.starGraph (none : Option (Fin 6))).Adj x y := by
        simpa using he
      apply Subtype.ext
      rcases x with _ | k <;> rcases y with _ | k' <;> simp_all [starSixTag, Sym2.eq_swap]

private def isolatedStarSixFourPathsEdgeEquiv :
    (Fin 6 ⊕ (Fin 4 × Fin 2)) ≃ isolatedStarSixFourPaths_counterexample.edgeSet :=
  let S₆ := SimpleGraph.starGraph (none : Option (Fin 6))
  let G₀ := (⊥ : SimpleGraph Unit) ⊕g S₆
  have : IsEmpty (⊥ : SimpleGraph Unit).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => simp at he⟩
  let hG₀ : S₆.edgeSet ≃ G₀.edgeSet :=
    (Equiv.emptySum (⊥ : SimpleGraph Unit).edgeSet S₆.edgeSet).symm.trans
      SimpleGraph.edgeSetSumEquiv.symm
  (Equiv.sumCongr (starSixEdgeEquiv.trans hG₀) (disjointCopiesThreePathsEdgeEquiv 4)).trans
    (unionThreePathsEdgeEquiv G₀ 4).symm

private lemma isolatedStarSixFourPathsEdgeEquiv_inl (k : Fin 6) :
    (isolatedStarSixFourPathsEdgeEquiv (.inl k) :
      Sym2 ((Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3))) =
      s(.inl (.inr none), .inl (.inr (some k))) := by
  change (((unionThreePathsEdgeEquiv _ 4).symm
      (.inl (SimpleGraph.edgeSetSumEquiv.symm (.inr (starSixEdgeEquiv k)))) :
        isolatedStarSixFourPaths_counterexample.edgeSet) :
      Sym2 ((Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3))) = _
  rw [coe_unionThreePathsEdgeEquiv_symm_inl, SimpleGraph.coe_edgeSetSumEquiv_symm_inr]
  rfl

private lemma isolatedStarSixFourPathsEdgeEquiv_inr (i : Fin 4) (r : Fin 2) :
    isolatedStarSixFourPathsEdgeEquiv (.inr (i, r)) =
      unionThreePathsRightEdge
        ((⊥ : SimpleGraph Unit) ⊕g SimpleGraph.starGraph (none : Option (Fin 6))) 4 i r := by
  change (unionThreePathsEdgeEquiv _ 4).symm
      (.inr (disjointCopiesThreePathsEdgeEquiv 4 (i, r))) = _
  rw [disjointCopiesThreePathsEdgeEquiv_apply, ← unionThreePathsRightEdge_def]

/-- `isolatedStarSixFourPaths_counterexample` has `20` vertices. -/
theorem natCard_isolatedStarSixFourPaths_counterexample :
    Nat.card ((Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_option, Fintype.card_fin]

/-- `isolatedStarSixFourPaths_counterexample` has `14` edges. -/
theorem ncard_edgeSet_isolatedStarSixFourPaths_counterexample :
    isolatedStarSixFourPaths_counterexample.edgeSet.ncard = 14 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr isolatedStarSixFourPathsEdgeEquiv.symm,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

/-- `isolatedStarSixFourPaths_counterexample` satisfies `IsNegativePellSolution`. -/
theorem isNegativePellSolution_isolatedStarSixFourPaths_counterexample :
    IsNegativePellSolution
      (Nat.card ((Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3)))
      isolatedStarSixFourPaths_counterexample.edgeSet.ncard := by
  rw [natCard_isolatedStarSixFourPaths_counterexample,
    ncard_edgeSet_isolatedStarSixFourPaths_counterexample]
  exact isNegativePellSolution_twenty_fourteen

private def isolatedStarSixLabels : Fin 6 ⊕ (Fin 4 × Fin 2) → ℕ
  | .inl k =>
    if k.val = 0 then 1 else if k.val = 1 then 2 else if k.val = 2 then 3
    else if k.val = 3 then 4 else if k.val = 4 then 6 else 8
  | .inr (i, r) =>
    if i.val = 0 then (if r.val = 0 then 5 else 13)
    else if i.val = 1 then (if r.val = 0 then 7 else 12)
    else if i.val = 2 then (if r.val = 0 then 10 else 11)
    else (if r.val = 0 then 9 else 14)

private def isolatedStarSixExpectedWeights :
    (Unit ⊕ Option (Fin 6)) ⊕ (Σ _ : Fin 4, Fin 3) → ℕ
  | .inl (.inl ()) => 0
  | .inl (.inr none) => 24
  | .inl (.inr (some k)) => isolatedStarSixLabels (.inl k)
  | .inr ⟨i, u⟩ =>
    if u.val = 0 then isolatedStarSixLabels (.inr (i, 0))
    else if u.val = 1 then
      isolatedStarSixLabels (.inr (i, 0)) + isolatedStarSixLabels (.inr (i, 1))
    else isolatedStarSixLabels (.inr (i, 1))

private lemma isLeaf_counterexample_star_leaf (k : Fin 6) :
    isolatedStarSixFourPaths_counterexample.IsLeaf (.inl (.inr (some k))) := by
  refine ⟨.inl (.inr none), by simp [unionThreePaths_def], ?_⟩
  rintro ((⟨⟩ | (_ | k')) | ⟨j, u⟩) hw
  · simp [unionThreePaths_def] at hw
  · rfl
  · simp only [unionThreePaths_def, SimpleGraph.sum_adj_inl, SimpleGraph.sum_adj_inr,
      SimpleGraph.starGraph_adj] at hw
    rcases hw with ⟨_, h1 | h2⟩
    · simp at h1
    · simp at h2
  · simp [unionThreePaths_def] at hw

/-- `isolatedStarSixFourPaths_counterexample` is antimagic (edge labels `1, 2, 3, 4, 6, 8` on
$S_6$ and `{5, 13}, {7, 12}, {10, 11}, {9, 14}` on $4 P_3$, yielding distinct weights `0`, `1, 2,
3, 4, 6, 8`, `24`, `5, 7, 9, 10, 11, 12, 13, 14`, and `18, 19, 21, 23`). -/
theorem isAntimagic_isolatedStarSixFourPaths_counterexample :
    isolatedStarSixFourPaths_counterexample.IsAntimagic := by
  classical
  let H := isolatedStarSixFourPaths_counterexample
  let f : H.EdgeLabeling ℕ := fun e ↦
    isolatedStarSixLabels (isolatedStarSixFourPathsEdgeEquiv.symm e)
  have hf_eq :
      ∀ q, f (isolatedStarSixFourPathsEdgeEquiv q) = isolatedStarSixLabels q := fun q ↦ by
    dsimp [f]; rw [Equiv.symm_apply_apply]
  have hf_bij : H.IsBijectiveEdgeLabeling f := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff,
      ncard_edgeSet_isolatedStarSixFourPaths_counterexample]
    refine ⟨fun e _ ↦ ?_, fun _ _ _ _ h ↦ ?_, fun y hy ↦ ?_⟩
    · have hbd : ∀ q, 1 ≤ isolatedStarSixLabels q ∧ isolatedStarSixLabels q ≤ 14 := by decide
      simpa [f] using hbd (isolatedStarSixFourPathsEdgeEquiv.symm e)
    · have hinj : Function.Injective isolatedStarSixLabels := by decide
      exact isolatedStarSixFourPathsEdgeEquiv.symm.injective (hinj h)
    · have hsurj : ∀ y ∈ Finset.Icc 1 14, ∃ q, isolatedStarSixLabels q = y := by decide
      obtain ⟨q, hq⟩ := hsurj y (Finset.mem_Icc.mpr hy)
      exact ⟨isolatedStarSixFourPathsEdgeEquiv q, Set.mem_univ _, (hf_eq q).trans hq⟩
  have hw_eq : ∀ v, H.inducedWeight f v = isolatedStarSixExpectedWeights v := by
    rintro ((⟨⟩ | (_ | k)) | ⟨i, u⟩)
    · exact SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f fun w hw ↦ by
        rcases w with ((⟨⟩ | _) | _) <;> simp [H, unionThreePaths_def] at hw
    · rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
      let g : Fin 6 → { v // v ∈ H.neighborFinset (.inl (.inr none)) } := fun k ↦
        ⟨.inl (.inr (some k)), (H.mem_neighborFinset _ _).mpr
          (by simp [H, unionThreePaths_def])⟩
      have hbij : ∑ k : Fin 6, f (isolatedStarSixFourPathsEdgeEquiv (.inl k)) =
          ∑ w ∈ (H.neighborFinset (.inl (.inr none))).attach,
            f ⟨s(.inl (.inr none), w.1), H.mem_edgeSet.mpr
              ((H.mem_neighborFinset _ _).mp w.2)⟩ := by
        refine Finset.sum_bij (fun k _ ↦ g k) (fun k _ ↦ Finset.mem_attach _ _)
          (fun _ _ _ _ h ↦ Option.some.inj (Sum.inr.inj (Sum.inl.inj (Subtype.ext_iff.mp h))))
          (fun w _ ↦ ?_) (fun k _ ↦ ?_)
        · rcases w with ⟨((⟨⟩ | (_ | k)) | ⟨j, u⟩), hw⟩
          · rw [H.mem_neighborFinset] at hw; simp [H, unionThreePaths_def] at hw
          · rw [H.mem_neighborFinset] at hw; simp [H, unionThreePaths_def] at hw
          · exact ⟨k, Finset.mem_univ k, rfl⟩
          · rw [H.mem_neighborFinset] at hw; simp [H, unionThreePaths_def] at hw
        · congr 1; apply Subtype.ext
          exact isolatedStarSixFourPathsEdgeEquiv_inl k
      rw [← hbij]
      simp_rw [hf_eq]
      decide
    · have hl := isLeaf_counterexample_star_leaf k
      have hadj : H.Adj (.inl (.inr (some k))) (.inl (.inr none)) := by
        simp [H, unionThreePaths_def]
      rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
      have hsub : (⟨s(.inl (.inr (some k)), .inl (.inr none)), H.mem_edgeSet.mpr hadj⟩ :
          H.edgeSet) = isolatedStarSixFourPathsEdgeEquiv (.inl k) := by
        apply Subtype.ext
        change s(Sum.inl (Sum.inr (some k)), Sum.inl (Sum.inr none)) = _
        rw [Sym2.eq_swap, isolatedStarSixFourPathsEdgeEquiv_inl]
      rw [hsub, hf_eq]; rfl
    · let G₀ := (⊥ : SimpleGraph Unit) ⊕g SimpleGraph.starGraph (none : Option (Fin 6))
      fin_cases u
      · change H.inducedWeight f (.inr ⟨i, 0⟩) = isolatedStarSixExpectedWeights (.inr ⟨i, 0⟩)
        have hl := isLeaf_unionThreePaths_inr_zero G₀ 4 i
        have hadj := adj_unionThreePaths_inr_zero_one G₀ 4 i
        rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
        have hsub : (⟨s(.inr ⟨i, 0⟩, .inr ⟨i, 1⟩), H.mem_edgeSet.mpr hadj⟩ : H.edgeSet) =
            isolatedStarSixFourPathsEdgeEquiv (.inr (i, 0)) := by
          apply Subtype.ext
          rw [isolatedStarSixFourPathsEdgeEquiv_inr]
          exact (coe_unionThreePathsRightEdge_zero G₀ 4 i).symm
        rw [hsub, hf_eq]; rfl
      · change H.inducedWeight f (.inr ⟨i, 1⟩) = isolatedStarSixExpectedWeights (.inr ⟨i, 1⟩)
        rw [inducedWeight_unionThreePaths_inr_one,
          ← isolatedStarSixFourPathsEdgeEquiv_inr, ← isolatedStarSixFourPathsEdgeEquiv_inr,
          hf_eq, hf_eq]; rfl
      · change H.inducedWeight f (.inr ⟨i, 2⟩) = isolatedStarSixExpectedWeights (.inr ⟨i, 2⟩)
        have hl := isLeaf_unionThreePaths_inr_two G₀ 4 i
        have hadj := adj_unionThreePaths_inr_two_one G₀ 4 i
        rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
        have hsub : (⟨s(.inr ⟨i, 2⟩, .inr ⟨i, 1⟩), H.mem_edgeSet.mpr hadj⟩ : H.edgeSet) =
            isolatedStarSixFourPathsEdgeEquiv (.inr (i, 1)) := by
          apply Subtype.ext
          rw [isolatedStarSixFourPathsEdgeEquiv_inr]
          exact Sym2.eq_swap.trans (coe_unionThreePathsRightEdge_one G₀ 4 i).symm
        rw [hsub, hf_eq]; rfl
  refine ⟨f, hf_bij, fun u v huv ↦ ?_⟩
  rw [hw_eq u, hw_eq v] at huv
  have hinj_w : Function.Injective isolatedStarSixExpectedWeights := by decide
  exact hinj_w huv

/-- `isolatedStarSixFourPaths_counterexample` is not `(1, 1)`-antimagic (since its isolated
vertex always has weight `0 ∉ [1, 20]`). -/
theorem not_isArithmeticAntimagic_one_one_isolatedStarSixFourPaths_counterexample :
    ¬ isolatedStarSixFourPaths_counterexample.IsArithmeticAntimagic 1 1 := by
  intro h
  obtain ⟨w, hw⟩ := no_isolated_of_isArithmeticAntimagic_one_one h (.inl (.inl ()))
  rcases w with ((⟨⟩ | _) | _) <;>
    simp [isolatedStarSixFourPaths_counterexample, unionThreePaths_def] at hw

/-- Existential counterexample proving the necessity of the no-isolated-vertex hypothesis in the
double-counting upgrade for `unionThreePaths G c`. -/
theorem exists_counterexample_unionThreePaths_pell_not_one_one :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
      IsNegativePellSolution (Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)))
        (unionThreePaths G c).edgeSet.ncard ∧
      (unionThreePaths G c).IsAntimagic ∧
      ¬ (unionThreePaths G c).IsArithmeticAntimagic 1 1 :=
  ⟨Unit ⊕ Option (Fin 6), inferInstance,
    (⊥ : SimpleGraph Unit) ⊕g SimpleGraph.starGraph (none : Option (Fin 6)), 4,
    isNegativePellSolution_isolatedStarSixFourPaths_counterexample,
    isAntimagic_isolatedStarSixFourPaths_counterexample,
    not_isArithmeticAntimagic_one_one_isolatedStarSixFourPaths_counterexample⟩

/-! ### 5. Conjecture and Verified Witnesses -/

/-- **Li–Yang $(1, 1)$-antimagic Pell conjecture**: for every positive integer solution `(n, m)`
of `(2n + 1)^2 - 2(2m + 1)^2 = -1`, there exist a finite graph `G` and `c : ℕ` such that
`unionThreePaths G c` has `n` vertices, `m` edges, and is `(1, 1)`-antimagic. -/
def OneOneAntimagicPellConjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1 →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
      Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = n ∧
      (unionThreePaths G c).edgeSet.ncard = m ∧
      (unionThreePaths G c).IsArithmeticAntimagic 1 1

/-- Definitional unfolding of `OneOneAntimagicPellConjecture`. -/
theorem oneOneAntimagicPellConjecture_def :
    OneOneAntimagicPellConjecture =
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1 →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
          Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = n ∧
          (unionThreePaths G c).edgeSet.ncard = m ∧
          (unionThreePaths G c).IsArithmeticAntimagic 1 1) := by rfl

/-- Characterization of `OneOneAntimagicPellConjecture`. -/
@[simp, grind =]
theorem oneOneAntimagicPellConjecture_iff :
    OneOneAntimagicPellConjecture ↔
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (2 * (n : ℤ) + 1) ^ 2 - 2 * (2 * (m : ℤ) + 1) ^ 2 = -1 →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
          Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = n ∧
          (unionThreePaths G c).edgeSet.ncard = m ∧
          (unionThreePaths G c).IsArithmeticAntimagic 1 1 := Iff.rfl

/-- Verified conjecture instance at `(n, m) = (3, 2)` via
`unionThreePaths (⊥ : SimpleGraph Empty) 1`. -/
theorem oneOneAntimagicPell_witness_three_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
      Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = 3 ∧
      (unionThreePaths G c).edgeSet.ncard = 2 ∧
      (unionThreePaths G c).IsArithmeticAntimagic 1 1 := by
  let φ : unionThreePaths (⊥ : SimpleGraph Empty) 1 ≃g SimpleGraph.pathGraph 3 :=
    { toFun
        | .inl x => x.elim
        | .inr ⟨_, u⟩ => u
      invFun u := .inr ⟨0, u⟩
      left_inv
        | .inl x => x.elim
        | .inr ⟨i, u⟩ => by rw [Fin.eq_zero i]
      right_inv _ := rfl
      map_rel_iff' := by
        rintro (x | ⟨i, u⟩) (y | ⟨j, v⟩)
        · exact x.elim
        · exact x.elim
        · exact y.elim
        · rw [unionThreePaths_def, SimpleGraph.sum_adj_inr, disjointCopies_adj,
            Fin.eq_zero i, Fin.eq_zero j]
          simp }
  refine ⟨Empty, inferInstance, ⊥, 1, ?_, ?_, ?_⟩
  · rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_empty]
  · rw [ncard_edgeSet_unionThreePaths]
    have hempty : (⊥ : SimpleGraph Empty).edgeSet = ∅ := by ext e; simp
    rw [hempty, Set.ncard_empty]
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr SimpleGraph.isArithmeticAntimagic_pathGraph_three

/-- Verified conjecture instance at `(n, m) = (20, 14)` via
`unionThreePaths (SimpleGraph.doubleStar 1 2) 5`. -/
theorem oneOneAntimagicPell_witness_twenty_fourteen :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
      Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = 20 ∧
      (unionThreePaths G c).edgeSet.ncard = 14 ∧
      (unionThreePaths G c).IsArithmeticAntimagic 1 1 :=
  ⟨Option (Fin 1) ⊕ Option (Fin 2), inferInstance, SimpleGraph.doubleStar 1 2, 5,
    by
      rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card]
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin],
    by rw [ncard_edgeSet_doubleStar_unionThreePaths],
    isArithmeticAntimagic_one_one_doubleStar_one_two_five⟩

/-- Verified conjecture instance at `(n, m) = (119, 84)` via
`unionThreePaths (SimpleGraph.doubleStar 3 12) 34`. -/
theorem oneOneAntimagicPell_witness_oneOneNine_eightyFour :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (c : ℕ),
      Nat.card (V ⊕ (Σ _ : Fin c, Fin 3)) = 119 ∧
      (unionThreePaths G c).edgeSet.ncard = 84 ∧
      (unionThreePaths G c).IsArithmeticAntimagic 1 1 :=
  ⟨Option (Fin 3) ⊕ Option (Fin 12), inferInstance, SimpleGraph.doubleStar 3 12, 34,
    by
      rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card]
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin],
    by rw [ncard_edgeSet_doubleStar_unionThreePaths],
    isArithmeticAntimagic_one_one_doubleStar_thirtyFour (by decide) (by decide) rfl⟩

end Papers.arxiv_2503_15296

end
