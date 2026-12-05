module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Sierpiński Triangle", arXiv:2510.06493, https://arxiv.org/abs/2510.06493. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06493.Defs

import Mathlib.Tactic
import Papers.arxiv_2510_06493.Preliminaries
import Papers.arxiv_2510_06493.Recursions

/-!
# Base Pattern Counts, Coupled Recursions, and Main Complexity Theorem

This module proves the small-size base pattern counts ($A_1, B_2, C_2, D_2, D_3, A'_1, A'_2,
A'_3$), proves the index-shift identity `lemma_ABequalsCD` ($A_n = C_{n+1}$ and $B_n = D_{n+1}$
for $n \ge 2$), derives the coupled $(A_n, B_n)$ and $A'_n$ recursions, proves the main theorem
(`thm_main`, equations `eq:MainUpwards` and `eq:MainDownwards`), verifies all initial values in
Tables 1 and 2, and establishes the upward-downward connection (`eq:ConnectionABandAprim`).

## Main declarations

* `countA_one`, `countB_two`, `countC_two`, `countD_two`, `countD_three`: upward base counts.
* `countA'_one`, `countA'_two`, `countA'_three`: downward base counts.
* `lemma_ABequalsCD`: $A_n = C_{n+1}$ and $B_n = D_{n+1}$ for all $n \ge 2$.
* `rec_AB_int`, `rec_AB`, `rec_Aprim_int`, `rec_Aprim`: coupled Section 5 recursions.
* `countA_countB_formula_int`, `countA'_formula_int`, `thm_main`, `thm_main_nat`: closed-form
  formulas $A_n = 4n^2 - 6n + 4$ ($n \ge 1$) and $A'_n = n^2 - 3n + 4$ ($n \ge 2$).
* `table1_initial_values`, `table2_initial_values`: exact verification of Tables 1 and 2.
* `connection_AB_and_Aprim`: $A'_{2n} = A_n$ and $A'_{2n-1} = B_n$ for all $n \ge 2$.
* `patternSetInSuperTile_eq_patternSet_of_le`, `patternSetInSuperTile_four_four_eq_patternSet`,
  `patternSetInSuperTile_four_four_eq_five_four`, `patternSet_upFull_four_ncard`,
  `patternSetInSuperTile_four_three_eq_patternSet`: size-4 and size-3 stabilization
  (Example 2.3).

## Source correspondence

* Theorem 1.1 (`thm:main`, `eq:MainUpwards`, `eq:MainDownwards`, `SierpinskiComplexity.tex`,
  lines 106–119 and 1573–1598).
* Example 2.3 (`ex:patterncount`, $m = 3, 4$ stabilization, `SierpinskiComplexity.tex`,
  lines 431–436).
* Section 5 (`table:initialvaluesABCD`, `table:initialvaluesAprim`, `lemma:ABequalsCD`,
  `eq:ABequalsCD`, `eq:recAB`, `eq:recAprim`, `eq:ConnectionABandAprim`,
  `SierpinskiComplexity.tex`, lines 1460–1609).
-/

public section

namespace Papers.arxiv_2510_06493

/-! ## Bitwise parity lemma and small-size base pattern counts -/

private lemma sierpinskiTriangle_eval (r c : ℕ) :
    sierpinskiTriangle r c = decide (c ≤ 2 * r ∧ c % 2 = 0 ∧ r &&& (c / 2) = c / 2) :=
  sierpinskiTriangle_eq_bitwise r c

private lemma land_eq_self_div_two_iff (r k : ℕ) :
    (r &&& k = k) ↔ ((r / 2) &&& (k / 2) = k / 2) ∧ (k % 2 = 1 → r % 2 = 1) := by
  constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun i ↦ ?_, fun hk ↦ ?_⟩
    · have hi := congrArg (·.testBit (i + 1)) h
      simp only [Nat.testBit_and, Nat.testBit_div_two] at hi ⊢
      exact hi
    · have h0 := congrArg (·.testBit 0) h
      rw [Nat.testBit_and] at h0
      simp only [Nat.testBit_zero] at h0
      have h0p : k % 2 = 1 → r % 2 = 1 := by simpa using h0
      exact h0p hk
  · rintro ⟨hdiv, hmod⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and]
      simp only [Nat.testBit_zero]
      by_cases hk : k % 2 = 1
      · simp [hk, hmod hk]
      · simp [hk]
    | succ i =>
      have hi := congrArg (·.testBit i) hdiv
      simp only [Nat.testBit_and, Nat.testBit_div_two] at hi ⊢
      exact hi

private lemma triple_land_parity (r k : ℕ) :
    (decide (r &&& k = k) = false ∧ decide (r &&& (k + 1) = k + 1) = false ∧
        decide ((r + 1) &&& (k + 1) = k + 1) = false) ∨
      (decide (r &&& k = k) = false ∧ decide (r &&& (k + 1) = k + 1) = true ∧
        decide ((r + 1) &&& (k + 1) = k + 1) = true) ∨
      (decide (r &&& k = k) = true ∧ decide (r &&& (k + 1) = k + 1) = false ∧
        decide ((r + 1) &&& (k + 1) = k + 1) = true) ∨
      (decide (r &&& k = k) = true ∧ decide (r &&& (k + 1) = k + 1) = true ∧
        decide ((r + 1) &&& (k + 1) = k + 1) = false) := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h2 : decide (r &&& (k + 1) = k + 1) = false := by
        rw [decide_eq_false_iff_not, land_eq_self_div_two_iff]
        omega
      have h13 : (r &&& k = k) ↔ ((r + 1) &&& (k + 1) = k + 1) := by
        rw [land_eq_self_div_two_iff r k, land_eq_self_div_two_iff (r + 1) (k + 1),
          show (r + 1) / 2 = r / 2 by omega, show (k + 1) / 2 = k / 2 by omega]
        omega
      by_cases h1 : r &&& k = k
      · right; right; left; exact ⟨decide_eq_true h1, h2, decide_eq_true (h13.mp h1)⟩
      · left; exact ⟨decide_eq_false h1, h2, decide_eq_false (mt h13.mpr h1)⟩
    · have h1 : decide (r &&& k = k) = false := by
        rw [decide_eq_false_iff_not, land_eq_self_div_two_iff]
        omega
      have h23 : (r &&& (k + 1) = k + 1) ↔ ((r + 1) &&& (k + 1) = k + 1) := by
        rw [land_eq_self_div_two_iff r (k + 1), land_eq_self_div_two_iff (r + 1) (k + 1),
          show (r + 1) / 2 = r / 2 by omega]
        omega
      by_cases h2 : r &&& (k + 1) = k + 1
      · right; left; exact ⟨h1, decide_eq_true h2, decide_eq_true (h23.mp h2)⟩
      · left; exact ⟨h1, decide_eq_false h2, decide_eq_false (mt h23.mpr h2)⟩
    · have h3 : decide ((r + 1) &&& (k + 1) = k + 1) = false := by
        rw [decide_eq_false_iff_not, land_eq_self_div_two_iff]
        omega
      have h12 : (r &&& k = k) ↔ (r &&& (k + 1) = k + 1) := by
        rw [land_eq_self_div_two_iff r k, land_eq_self_div_two_iff r (k + 1),
          show (k + 1) / 2 = k / 2 by omega]
        omega
      by_cases h1 : r &&& k = k
      · right; right; right; exact ⟨decide_eq_true h1, decide_eq_true (h12.mp h1), h3⟩
      · left; exact ⟨decide_eq_false h1, decide_eq_false (mt h12.mpr h1), h3⟩
    · have h1 : (r &&& k = k) ↔ ((r / 2) &&& (k / 2) = k / 2) := by
        rw [land_eq_self_div_two_iff r k]; omega
      have h2 : (r &&& (k + 1) = k + 1) ↔ ((r / 2) &&& (k / 2 + 1) = k / 2 + 1) := by
        rw [land_eq_self_div_two_iff r (k + 1), show (k + 1) / 2 = k / 2 + 1 by omega]; omega
      have h3 : ((r + 1) &&& (k + 1) = k + 1) ↔
          ((r / 2 + 1) &&& (k / 2 + 1) = k / 2 + 1) := by
        rw [land_eq_self_div_two_iff (r + 1) (k + 1), show (r + 1) / 2 = r / 2 + 1 by omega,
          show (k + 1) / 2 = k / 2 + 1 by omega]
        omega
      simpa [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2, decide_eq_decide.mpr h3] using
        ih (k / 2) (by omega) (r / 2)

/-- $A_1 = |P(\Delta, T, 1)| = 2$. -/
theorem countA_one : countA 1 = 2 := by
  have hne : unfilledPattern .upFull 1 ≠ topCornerPattern .upFull 1 := fun h ↦ by
    have hij : inShape .upFull 1 0 0 := by rw [inShape_upFull]; omega
    simpa [hij] using congrArg (·.cell 0 0) h
  have heq : patternSet .upFull 1 = {unfilledPattern .upFull 1, topCornerPattern .upFull 1} := by
    ext u
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      have hcase : u.cell 0 0 = false ∨ u.cell 0 0 = true :=
        (Bool.eq_false_or_eq_true _).symm
      rcases hcase with hc | hc
      · left
        ext i j
        by_cases hij : inShape .upFull 1 i j
        · rw [inShape_upFull] at hij
          rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
          simp [hc]
        · rw [u.cell_eq_false_of_not_mem i j hij, unfilledPattern_cell]
      · right
        ext i j
        by_cases hij : inShape .upFull 1 i j
        · have hij' := hij
          rw [inShape_upFull] at hij'
          rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
          simp [hij, hc]
        · rw [u.cell_eq_false_of_not_mem i j hij,
            (topCornerPattern .upFull 1).cell_eq_false_of_not_mem _ _ hij]
    · rintro (rfl | rfl)
      · refine mem_patternSet.mpr ⟨2, 2, ?_, ?_⟩
        · rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull]; omega
        · ext i j
          by_cases hij : inShape .upFull 1 i j
          · have hij' := hij; rw [inShape_upFull] at hij'
            rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
            rw [unfilledPattern_cell,
              extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
              sierpinskiTriangle_eval]
            decide
          · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
      · refine mem_patternSet.mpr ⟨0, 0, ?_, ?_⟩
        · rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull]; omega
        · ext i j
          by_cases hij : inShape .upFull 1 i j
          · have hij' := hij; rw [inShape_upFull] at hij'
            rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
            rw [topCornerPattern_cell, ite_eq_left hij,
              extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
              sierpinskiTriangle_eval]
            decide
          · rw [(topCornerPattern .upFull 1).cell_eq_false_of_not_mem _ _ hij,
              extractPattern_cell_of_not_mem hij]
  rw [countA_eq, patternCount_def, heq, Set.ncard_pair hne]

private def upTopTwo (b c : Bool) : TriPattern .upTop 2 :=
  TriPattern.mkOf .upTop 2 fun i j ↦
    if i = 1 ∧ j = 0 then b else if i = 1 ∧ j = 2 then c else false

private lemma upTopTwo_cell_10 (b c : Bool) : (upTopTwo b c).cell 1 0 = b := by
  have hij : inShape .upTop 2 1 0 := by rw [inShape_upTop]; omega
  rw [upTopTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTopTwo_cell_12 (b c : Bool) : (upTopTwo b c).cell 1 2 = c := by
  have hij : inShape .upTop 2 1 2 := by rw [inShape_upTop]; omega
  rw [upTopTwo, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma upTopTwo_injective :
    Function.Injective (fun p : Bool × Bool ↦ upTopTwo p.1 p.2) := by
  rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
  have h10 := congrArg (·.cell 1 0) h
  have h12 := congrArg (·.cell 1 2) h
  simp only [upTopTwo_cell_10, upTopTwo_cell_12] at h10 h12
  subst h10; subst h12; rfl

/-- $B_2 = |P(\Delta_{\mathrm{top}}, T, 2)| = 4$. -/
theorem countB_two : countB 2 = 4 := by
  have hup := PatternShape.isUpward_upTop
  let S : Finset (TriPattern .upTop 2) :=
    (Finset.univ : Finset (Bool × Bool)).image fun p ↦ upTopTwo p.1 p.2
  have heq : patternSet .upTop 2 = (S : Set (TriPattern .upTop 2)) := by
    ext u
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_of_isUpward hup] at hpos
      refine ⟨(extractPattern sierpinskiTriangle .upTop R C 2).cell 1 0,
        (extractPattern sierpinskiTriangle .upTop R C 2).cell 1 2, ?_⟩
      ext i j
      by_cases hij : inShape .upTop 2 i j
      · have hij' := hij; rw [inShape_upTop] at hij'
        have hi10 : inShape .upTop 2 1 0 := by rw [inShape_upTop]; omega
        have hi12 : inShape .upTop 2 1 2 := by rw [inShape_upTop]; omega
        rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [upTopTwo_cell_10]
        · rw [upTopTwo, TriPattern.mkOf_cell_of_mem hij,
            extractPattern_cell_of_upward hup hij]
          simp [sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)]
        · rw [upTopTwo_cell_12]
      · rw [(upTopTwo _ _).cell_eq_false_of_not_mem _ _ hij, extractPattern_cell_of_not_mem hij]
    · rintro ⟨b, c, rfl⟩
      have mkPos : ∀ R C : ℕ, C % 2 = 0 → C ≤ 2 * R →
          sierpinskiTriangle (R + 1) C = b → sierpinskiTriangle (R + 1) (C + 2) = c →
          upTopTwo b c ∈ patternSet .upTop 2 := by
        intro R C hCe hCle hb hc
        refine mem_patternSet.mpr ⟨R, C, (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨hCe, hCle⟩, ?_⟩
        ext i j
        by_cases hij : inShape .upTop 2 i j
        · have hij' := hij; rw [inShape_upTop] at hij'
          rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [upTopTwo_cell_10, extractPattern_cell_of_upward hup hij, add_zero, hb]
          · rw [upTopTwo, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)]
          · rw [upTopTwo_cell_12, extractPattern_cell_of_upward hup hij, hc]
        · rw [(upTopTwo b c).cell_eq_false_of_not_mem _ _ hij, extractPattern_cell_of_not_mem hij]
      cases b <;> cases c
      · exact mkPos 4 4 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide) (by rw [sierpinskiTriangle_eval]; decide)
      · exact mkPos 1 2 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide) (by rw [sierpinskiTriangle_eval]; decide)
      · exact mkPos 1 0 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide) (by rw [sierpinskiTriangle_eval]; decide)
      · exact mkPos 0 0 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide) (by rw [sierpinskiTriangle_eval]; decide)
  rw [countB_eq, patternCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ upTopTwo_injective]
  decide

/-- $C_2 = |P(\Delta_{\mathrm{lower}}, T, 2)| = 2$. -/
theorem countC_two : countC 2 = 2 := by
  have hup := PatternShape.isUpward_upLower
  have hne : unfilledPattern .upLower 2 ≠ topCornerPattern .upLower 2 := fun h ↦ by
    have hij : inShape .upLower 2 0 0 := by rw [inShape_upLower]; omega
    simpa [hij] using congrArg (·.cell 0 0) h
  have heq : patternSet .upLower 2 =
      {unfilledPattern .upLower 2, topCornerPattern .upLower 2} := by
    ext u
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_of_isUpward hup] at hpos
      have h11 : sierpinskiTriangle (R + 1) (C + 1) = false :=
        sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)
      by_cases h00 : sierpinskiTriangle R C = false
      · left
        ext i j
        by_cases hij : inShape .upLower 2 i j
        · have hij' := hij; rw [inShape_upLower] at hij'
          rw [unfilledPattern_cell, extractPattern_cell_of_upward hup hij]
          rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h00, h11]
        · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
      · right
        have ht : sierpinskiTriangle R C = true := Bool.eq_true_of_not_eq_false h00
        ext i j
        by_cases hij : inShape .upLower 2 i j
        · have hij' := hij; rw [inShape_upLower] at hij'
          rw [topCornerPattern_cell, ite_eq_left hij, extractPattern_cell_of_upward hup hij]
          rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ht, h11]
        · rw [(topCornerPattern .upLower 2).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
    · rintro (rfl | rfl)
      · refine mem_patternSet.mpr ⟨2, 2, (isValidGridPos_of_isUpward hup _ _ _).mpr (by omega), ?_⟩
        ext i j
        by_cases hij : inShape .upLower 2 i j
        · have hij' := hij; rw [inShape_upLower] at hij'
          rw [unfilledPattern_cell, extractPattern_cell_of_upward hup hij]
          rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [sierpinskiTriangle_eval] <;> decide
        · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
      · refine mem_patternSet.mpr ⟨0, 0, (isValidGridPos_of_isUpward hup _ _ _).mpr (by omega), ?_⟩
        ext i j
        by_cases hij : inShape .upLower 2 i j
        · have hij' := hij; rw [inShape_upLower] at hij'
          rw [topCornerPattern_cell, ite_eq_left hij, extractPattern_cell_of_upward hup hij]
          rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [sierpinskiTriangle_eval] <;> decide
        · rw [(topCornerPattern .upLower 2).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
  rw [countC_eq, patternCount_def, heq, Set.ncard_pair hne]

/-- $D_2 = |P(\Delta_{\mathrm{all}}, T, 2)| = 1$. -/
theorem countD_two : countD 2 = 1 := by
  have hup := PatternShape.isUpward_upAll
  have heq : patternSet .upAll 2 = {unfilledPattern .upAll 2} := by
    ext u
    rw [Set.mem_singleton_iff]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_of_isUpward hup] at hpos
      ext i j
      by_cases hij : inShape .upAll 2 i j
      · have hij' := hij; rw [inShape_upAll] at hij'
        rcases (by omega : i = 1 ∧ j = 1) with ⟨rfl, rfl⟩
        rw [unfilledPattern_cell, extractPattern_cell_of_upward hup hij]
        exact sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)
      · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
    · rintro rfl
      refine mem_patternSet.mpr ⟨0, 0, (isValidGridPos_of_isUpward hup _ _ _).mpr (by omega), ?_⟩
      ext i j
      by_cases hij : inShape .upAll 2 i j
      · have hij' := hij; rw [inShape_upAll] at hij'
        rcases (by omega : i = 1 ∧ j = 1) with ⟨rfl, rfl⟩
        rw [unfilledPattern_cell, extractPattern_cell_of_upward hup hij]
        exact (sierpinskiTriangle_odd_col 1 1 rfl).symm
      · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
  rw [countD_eq, patternCount_def, heq, Set.ncard_singleton]

private def allThree (x y z : Bool) : TriPattern .upAll 3 :=
  TriPattern.mkOf .upAll 3 fun i j ↦
    if i = 1 ∧ j = 0 then x
    else if i = 1 ∧ j = 2 then y
    else if i = 2 ∧ j = 2 then z
    else false

private lemma allThree_cell_10 (x y z : Bool) : (allThree x y z).cell 1 0 = x := by
  have hij : inShape .upAll 3 1 0 := by rw [inShape_upAll]; omega
  rw [allThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma allThree_cell_12 (x y z : Bool) : (allThree x y z).cell 1 2 = y := by
  have hij : inShape .upAll 3 1 2 := by rw [inShape_upAll]; omega
  rw [allThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma allThree_cell_22 (x y z : Bool) : (allThree x y z).cell 2 2 = z := by
  have hij : inShape .upAll 3 2 2 := by rw [inShape_upAll]; omega
  rw [allThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma allThree_injective :
    Function.Injective (fun p : Bool × Bool × Bool ↦ allThree p.1 p.2.1 p.2.2) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  have h1 := congrArg (·.cell 1 0) h
  have h2 := congrArg (·.cell 1 2) h
  have h3 := congrArg (·.cell 2 2) h
  simp only [allThree_cell_10, allThree_cell_12, allThree_cell_22] at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

/-- $D_3 = |P(\Delta_{\mathrm{all}}, T, 3)| = 4$. -/
theorem countD_three : countD 3 = 4 := by
  have hup := PatternShape.isUpward_upAll
  let triples : Finset (Bool × Bool × Bool) :=
    {(false, false, false), (false, true, true), (true, false, true), (true, true, false)}
  let S : Finset (TriPattern .upAll 3) := triples.image fun p ↦ allThree p.1 p.2.1 p.2.2
  have heq : patternSet .upAll 3 = (S : Set (TriPattern .upAll 3)) := by
    ext u
    simp only [Finset.mem_coe, S, Finset.mem_image, triples, Finset.mem_insert,
      Finset.mem_singleton, Prod.exists]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_of_isUpward hup] at hpos
      rcases hpos with ⟨hCe, hCle⟩
      let k := C / 2
      have hC_eq : C = 2 * k := by omega
      have h10 : (extractPattern sierpinskiTriangle .upAll R C 3).cell 1 0 =
          decide ((R + 1) &&& k = k) := by
        have hij : inShape .upAll 3 1 0 := by rw [inShape_upAll]; omega
        rw [extractPattern_cell_of_upward hup hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C ≤ 2 * (R + 1) := by omega
        dsimp only [k]
        simp [hle, hCe]
      have h12 : (extractPattern sierpinskiTriangle .upAll R C 3).cell 1 2 =
          decide ((R + 1) &&& (k + 1) = k + 1) := by
        have hij : inShape .upAll 3 1 2 := by rw [inShape_upAll]; omega
        rw [extractPattern_cell_of_upward hup hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C + 2 ≤ 2 * (R + 1) := by omega
        have he2 : (C + 2) % 2 = 0 := by omega
        simp [hle, he2, show (C + 2) / 2 = k + 1 by omega]
      have h22 : (extractPattern sierpinskiTriangle .upAll R C 3).cell 2 2 =
          decide ((R + 2) &&& (k + 1) = k + 1) := by
        have hij : inShape .upAll 3 2 2 := by rw [inShape_upAll]; omega
        rw [extractPattern_cell_of_upward hup hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C + 2 ≤ 2 * (R + 2) := by omega
        have he2 : (C + 2) % 2 = 0 := by omega
        simp [hle, he2, show (C + 2) / 2 = k + 1 by omega]
      have hsub_eq : ∀ x y z : Bool,
          (extractPattern sierpinskiTriangle .upAll R C 3).cell 1 0 = x →
          (extractPattern sierpinskiTriangle .upAll R C 3).cell 1 2 = y →
          (extractPattern sierpinskiTriangle .upAll R C 3).cell 2 2 = z →
          allThree x y z = extractPattern sierpinskiTriangle .upAll R C 3 := by
        intro x y z hx hy hz
        ext i j
        by_cases hij : inShape .upAll 3 i j
        · have hij' := hij; rw [inShape_upAll] at hij'
          rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [allThree_cell_10, hx]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)]
          · rw [allThree_cell_12, hy]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 1) (by omega)]
          · rw [allThree_cell_22, hz]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 3) (by omega)]
        · rw [(allThree x y z).cell_eq_false_of_not_mem _ _ hij, extractPattern_cell_of_not_mem hij]
      rcases triple_land_parity (R + 1) k with
        ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
      · refine ⟨false, false, false, Or.inl rfl,
          hsub_eq _ _ _ (h10.trans p1) (h12.trans p2) (h22.trans p3)⟩
      · refine ⟨false, true, true, Or.inr (Or.inl rfl),
          hsub_eq _ _ _ (h10.trans p1) (h12.trans p2) (h22.trans p3)⟩
      · refine ⟨true, false, true, Or.inr (Or.inr (Or.inl rfl)),
          hsub_eq _ _ _ (h10.trans p1) (h12.trans p2) (h22.trans p3)⟩
      · refine ⟨true, true, false, Or.inr (Or.inr (Or.inr rfl)),
          hsub_eq _ _ _ (h10.trans p1) (h12.trans p2) (h22.trans p3)⟩
    · rintro ⟨x, y, z, hmem, rfl⟩
      have mkPos : ∀ R C : ℕ, C % 2 = 0 → C ≤ 2 * R →
          sierpinskiTriangle (R + 1) C = x →
          sierpinskiTriangle (R + 1) (C + 2) = y →
          sierpinskiTriangle (R + 2) (C + 2) = z →
          allThree x y z ∈ patternSet .upAll 3 := by
        intro R C hCe hCle hx hy hz
        refine mem_patternSet.mpr ⟨R, C, (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨hCe, hCle⟩, ?_⟩
        ext i j
        by_cases hij : inShape .upAll 3 i j
        · have hij' := hij; rw [inShape_upAll] at hij'
          rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [allThree_cell_10, extractPattern_cell_of_upward hup hij, add_zero, hx]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 1) (by omega)]
          · rw [allThree_cell_12, extractPattern_cell_of_upward hup hij, hy]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 1) (by omega)]
          · rw [allThree_cell_22, extractPattern_cell_of_upward hup hij, hz]
          · rw [allThree, TriPattern.mkOf_cell_of_mem hij,
              extractPattern_cell_of_upward hup hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 3) (by omega)]
        · rw [(allThree x y z).cell_eq_false_of_not_mem _ _ hij, extractPattern_cell_of_not_mem hij]
      rcases hmem with h1 | h2 | h3 | h4
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        exact mkPos 3 2 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        exact mkPos 1 2 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h3
        exact mkPos 1 0 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h4
        exact mkPos 0 0 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
  rw [countD_eq, patternCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ allThree_injective]
  decide

/-- $A'_1 = |P(\nabla, T, 1)| = 1$. -/
theorem countA'_one : countA' 1 = 1 := by
  have heq : patternSet .downFull 1 = {unfilledPattern .downFull 1} := by
    ext u
    rw [Set.mem_singleton_iff]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_downFull] at hpos
      ext i j
      by_cases hij : inShape .downFull 1 i j
      · have hij' := hij; rw [inShape_downFull] at hij'
        rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
        rw [unfilledPattern_cell, extractPattern_cell_downFull hij]
        simp only [add_zero, mul_zero]
        exact sierpinskiTriangle_odd_col R C hpos.1
      · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
    · rintro rfl
      refine mem_patternSet.mpr ⟨1, 1, (isValidGridPos_downFull _ _ _).mpr (by omega), ?_⟩
      ext i j
      by_cases hij : inShape .downFull 1 i j
      · have hij' := hij; rw [inShape_downFull] at hij'
        rcases (by omega : i = 0 ∧ j = 0) with ⟨rfl, rfl⟩
        rw [unfilledPattern_cell, extractPattern_cell_downFull hij]
        simp only [add_zero, mul_zero]
        exact (sierpinskiTriangle_odd_col 1 1 rfl).symm
      · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
  rw [countA'_eq, patternCount_def, heq, Set.ncard_singleton]

/-- $A'_2 = |P(\nabla, T, 2)| = 2$. -/
theorem countA'_two : countA' 2 = 2 := by
  have hne : unfilledPattern .downFull 2 ≠ downTopEdgePattern 2 := fun h ↦ by
    have hij : inShape .downFull 2 0 1 := by rw [inShape_downFull]; omega
    simpa [hij] using congrArg (·.cell 0 1) h
  have heq : patternSet .downFull 2 = {unfilledPattern .downFull 2, downTopEdgePattern 2} := by
    ext u
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_downFull] at hpos
      have h00 : sierpinskiTriangle R C = false := sierpinskiTriangle_odd_col R C hpos.1
      have h02 : sierpinskiTriangle R (C + 2) = false :=
        sierpinskiTriangle_odd_col R (C + 2) (by omega)
      have h10 : sierpinskiTriangle (R + 1) (C + 2) = false :=
        sierpinskiTriangle_odd_col (R + 1) (C + 2) (by omega)
      by_cases h01 : sierpinskiTriangle R (C + 1) = false
      · left
        ext i j
        by_cases hij : inShape .downFull 2 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rw [unfilledPattern_cell, extractPattern_cell_downFull hij]
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h00, h01, h02, h10]
        · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
      · right
        have ht : sierpinskiTriangle R (C + 1) = true := Bool.eq_true_of_not_eq_false h01
        ext i j
        by_cases hij : inShape .downFull 2 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rw [downTopEdgePattern_cell, ite_eq_left hij, extractPattern_cell_downFull hij]
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h00, ht, h02, h10]
        · rw [(downTopEdgePattern 2).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
    · rintro (rfl | rfl)
      · refine mem_patternSet.mpr ⟨2, 1, (isValidGridPos_downFull _ _ _).mpr (by omega), ?_⟩
        ext i j
        by_cases hij : inShape .downFull 2 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rw [unfilledPattern_cell, extractPattern_cell_downFull hij]
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rw [sierpinskiTriangle_eval] <;> decide
        · rw [unfilledPattern_cell, extractPattern_cell_of_not_mem hij]
      · refine mem_patternSet.mpr ⟨3, 1, (isValidGridPos_downFull _ _ _).mpr (by omega), ?_⟩
        ext i j
        by_cases hij : inShape .downFull 2 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rw [downTopEdgePattern_cell, ite_eq_left hij, extractPattern_cell_downFull hij]
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rw [sierpinskiTriangle_eval] <;> decide
        · rw [(downTopEdgePattern 2).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
  rw [countA'_eq, patternCount_def, heq, Set.ncard_pair hne]

private def downThree (x y z : Bool) : TriPattern .downFull 3 :=
  TriPattern.mkOf .downFull 3 fun i j ↦
    if i = 0 ∧ j = 1 then x
    else if i = 0 ∧ j = 3 then y
    else if i = 1 ∧ j = 1 then z
    else false

private lemma downThree_cell_01 (x y z : Bool) : (downThree x y z).cell 0 1 = x := by
  have hij : inShape .downFull 3 0 1 := by rw [inShape_downFull]; omega
  rw [downThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma downThree_cell_03 (x y z : Bool) : (downThree x y z).cell 0 3 = y := by
  have hij : inShape .downFull 3 0 3 := by rw [inShape_downFull]; omega
  rw [downThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma downThree_cell_11 (x y z : Bool) : (downThree x y z).cell 1 1 = z := by
  have hij : inShape .downFull 3 1 1 := by rw [inShape_downFull]; omega
  rw [downThree, TriPattern.mkOf_cell_of_mem hij]
  simp

private lemma downThree_injective :
    Function.Injective (fun p : Bool × Bool × Bool ↦ downThree p.1 p.2.1 p.2.2) := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
  have h1 := congrArg (·.cell 0 1) h
  have h2 := congrArg (·.cell 0 3) h
  have h3 := congrArg (·.cell 1 1) h
  simp only [downThree_cell_01, downThree_cell_03, downThree_cell_11] at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

/-- $A'_3 = |P(\nabla, T, 3)| = 4$. -/
theorem countA'_three : countA' 3 = 4 := by
  let triples : Finset (Bool × Bool × Bool) :=
    {(false, false, false), (false, true, true), (true, false, true), (true, true, false)}
  let S : Finset (TriPattern .downFull 3) := triples.image fun p ↦ downThree p.1 p.2.1 p.2.2
  have heq : patternSet .downFull 3 = (S : Set (TriPattern .downFull 3)) := by
    ext u
    simp only [Finset.mem_coe, S, Finset.mem_image, triples, Finset.mem_insert,
      Finset.mem_singleton, Prod.exists]
    constructor
    · intro hu
      rw [mem_patternSet] at hu
      rcases hu with ⟨R, C, hpos, rfl⟩
      rw [isValidGridPos_downFull] at hpos
      rcases hpos with ⟨hCo, hCle⟩
      let k := (C + 1) / 2
      have hC_eq : C + 1 = 2 * k := by omega
      have h01 : (extractPattern sierpinskiTriangle .downFull R C 3).cell 0 1 =
          decide (R &&& k = k) := by
        have hij : inShape .downFull 3 0 1 := by rw [inShape_downFull]; omega
        rw [extractPattern_cell_downFull hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C + 1 ≤ 2 * R := by omega
        have he : (C + 1) % 2 = 0 := by omega
        have hdiv : (C + 1) / 2 = k := rfl
        simp [hle, he, hdiv]
      have h03 : (extractPattern sierpinskiTriangle .downFull R C 3).cell 0 3 =
          decide (R &&& (k + 1) = k + 1) := by
        have hij : inShape .downFull 3 0 3 := by rw [inShape_downFull]; omega
        rw [extractPattern_cell_downFull hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C + 3 ≤ 2 * R := by omega
        have he : (C + 3) % 2 = 0 := by omega
        have hdiv : (C + 3) / 2 = k + 1 := by omega
        simp [hle, he, hdiv]
      have h11 : (extractPattern sierpinskiTriangle .downFull R C 3).cell 1 1 =
          decide ((R + 1) &&& (k + 1) = k + 1) := by
        have hij : inShape .downFull 3 1 1 := by rw [inShape_downFull]; omega
        rw [extractPattern_cell_downFull hij, sierpinskiTriangle_eval, decide_eq_decide]
        have hle : C + 2 * 1 + 1 ≤ 2 * (R + 1) := by omega
        have he : (C + 2 * 1 + 1) % 2 = 0 := by omega
        have hdiv : (C + 2 * 1 + 1) / 2 = k + 1 := by omega
        simp [hle, he, hdiv]
      have hsub_eq : ∀ x y z : Bool,
          (extractPattern sierpinskiTriangle .downFull R C 3).cell 0 1 = x →
          (extractPattern sierpinskiTriangle .downFull R C 3).cell 0 3 = y →
          (extractPattern sierpinskiTriangle .downFull R C 3).cell 1 1 = z →
          downThree x y z = extractPattern sierpinskiTriangle .downFull R C 3 := by
        intro x y z hx hy hz
        ext i j
        by_cases hij : inShape .downFull 3 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
              (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R C hCo]
          · rw [downThree_cell_01, hx]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R (C + 2) (by omega)]
          · rw [downThree_cell_03, hy]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R (C + 4) (by omega)]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 2) (by omega)]
          · rw [downThree_cell_11, hz]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 4) (by omega)]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 4) (by omega)]
        · rw [(downThree x y z).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
      rcases triple_land_parity R k with
        ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
      · refine ⟨false, false, false, Or.inl rfl,
          hsub_eq _ _ _ (h01.trans p1) (h03.trans p2) (h11.trans p3)⟩
      · refine ⟨false, true, true, Or.inr (Or.inl rfl),
          hsub_eq _ _ _ (h01.trans p1) (h03.trans p2) (h11.trans p3)⟩
      · refine ⟨true, false, true, Or.inr (Or.inr (Or.inl rfl)),
          hsub_eq _ _ _ (h01.trans p1) (h03.trans p2) (h11.trans p3)⟩
      · refine ⟨true, true, false, Or.inr (Or.inr (Or.inr rfl)),
          hsub_eq _ _ _ (h01.trans p1) (h03.trans p2) (h11.trans p3)⟩
    · rintro ⟨x, y, z, hmem, rfl⟩
      have mkPos : ∀ R C : ℕ, C % 2 = 1 → C + 4 ≤ 2 * R →
          sierpinskiTriangle R (C + 1) = x →
          sierpinskiTriangle R (C + 3) = y →
          sierpinskiTriangle (R + 1) (C + 3) = z →
          downThree x y z ∈ patternSet .downFull 3 := by
        intro R C hCo hCle hx hy hz
        refine mem_patternSet.mpr ⟨R, C, (isValidGridPos_downFull _ _ _).mpr ⟨hCo, hCle⟩, ?_⟩
        ext i j
        by_cases hij : inShape .downFull 3 i j
        · have hij' := hij; rw [inShape_downFull] at hij'
          rcases (by omega :
              (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
              (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R C hCo]
          · rw [downThree_cell_01, extractPattern_cell_downFull hij]
            simp only [add_zero, mul_zero]; exact hx.symm
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R (C + 2) (by omega)]
          · rw [downThree_cell_03, extractPattern_cell_downFull hij]
            simp only [add_zero, mul_zero]; exact hy.symm
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col R (C + 4) (by omega)]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 2) (by omega)]
          · rw [downThree_cell_11, extractPattern_cell_downFull hij, hz]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 1) (C + 4) (by omega)]
          · rw [downThree, TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_downFull hij]
            simp [sierpinskiTriangle_odd_col (R + 2) (C + 4) (by omega)]
        · rw [(downThree x y z).cell_eq_false_of_not_mem _ _ hij,
            extractPattern_cell_of_not_mem hij]
      rcases hmem with h1 | h2 | h3 | h4
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        exact mkPos 5 3 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        exact mkPos 6 1 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h3
        exact mkPos 5 1 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
      · obtain ⟨rfl, rfl, rfl⟩ := h4
        exact mkPos 3 1 rfl (by omega)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
          (by rw [sierpinskiTriangle_eval]; decide)
  rw [countA'_eq, patternCount_def, heq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ downThree_injective]
  decide

/-- $A_3 = |P(\Delta, T, 3)| = 22$. -/
theorem countA_three : countA 3 = 22 := by
  have h := rec_A_odd (n := 1) (by omega)
  rw [countA_two, countD_three, show 2 * 1 + 1 = 3 by rfl] at h
  omega

/-- $B_3 = |P(\Delta_{\mathrm{top}}, T, 3)| = 14$. -/
theorem countB_three : countB 3 = 14 := by
  have h := rec_B_odd (n := 1) (by omega)
  rw [countA_two, countB_two, countD_three, show 2 * 1 + 1 = 3 by rfl] at h
  omega

/-- $C_3 = |P(\Delta_{\mathrm{lower}}, T, 3)| = 8$. -/
theorem countC_three : countC 3 = 8 := by
  have h := rec_C_odd (n := 1) (by omega)
  rw [countC_two, countB_two, countD_three, show 2 * 1 + 1 = 3 by rfl] at h
  omega

private lemma countC_four : countC 4 = 22 := by
  have h := rec_C_even (n := 2) (by omega)
  rw [countA_two, countC_three, countD_three, show 2 * 2 = 4 by rfl] at h
  omega

private lemma countD_four : countD 4 = 14 := by
  have h := rec_D_even (n := 2) (by omega)
  rw [countA_two, countD_three, show 2 * 2 = 4 by rfl] at h
  omega

/-! ## Section 5: Index-Shift Identity, Coupled Recursions, and Main Theorem -/

/-- Lemma 5.1 (`lemma:ABequalsCD`, `eq:ABequalsCD`): for all $n \ge 2$,
$A_n = C_{n+1}$ and $B_n = D_{n+1}$. -/
theorem lemma_ABequalsCD {n : ℕ} (hn : 2 ≤ n) :
    countA n = countC (n + 1) ∧ countB n = countD (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · exact ⟨by rw [countA_two, countC_three], by rw [countB_two, countD_three]⟩
    · exact ⟨by rw [countA_three, countC_four], by rw [countB_three, countD_four]⟩
    · rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
      · have hp : 2 ≤ p := by omega
        obtain ⟨hAp, _⟩ := ih p (by omega) hp
        obtain ⟨_, hBp1⟩ := ih (p + 1) (by omega) (by omega)
        rw [show p + 1 + 1 = p + 2 by omega] at hBp1
        have hAe := rec_A_even hp
        have hCo := rec_C_odd (by omega : 1 ≤ p)
        have hBe := rec_B_even hp
        have hDo := rec_D_odd (by omega : 1 ≤ p)
        exact ⟨by omega, by omega⟩
      · have hp : 2 ≤ p := by omega
        obtain ⟨hAp1, hBp1⟩ := ih (p + 1) (by omega) (by omega)
        rw [show p + 1 + 1 = p + 2 by omega] at hAp1 hBp1
        have hAo := rec_A_odd (by omega : 1 ≤ p)
        have hCe := rec_C_even (by omega : 2 ≤ p + 1)
        have hBo := rec_B_odd (by omega : 1 ≤ p)
        have hDe := rec_D_even (by omega : 2 ≤ p + 1)
        rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega,
          show p + 1 + 1 = p + 2 by omega] at hCe hDe
        exact ⟨by omega, by omega⟩

/-- Coupled integer recursions for $A_{2n}, A_{2n+1}, B_{2n}, B_{2n+1}$ (`eq:recAB`,
$n \ge 2$). -/
theorem rec_AB_int {n : ℕ} (hn : 2 ≤ n) :
    (countA (2 * n) : ℤ) = -6 + (countA n : ℤ) + 3 * (countB (n + 1) : ℤ) ∧
      (countA (2 * n + 1) : ℤ) = -6 + 3 * (countA (n + 1) : ℤ) + (countB (n + 1) : ℤ) ∧
      (countB (2 * n) : ℤ) = -6 + 3 * (countA n : ℤ) + (countB (n + 1) : ℤ) ∧
      (countB (2 * n + 1) : ℤ) = -6 + (countA (n + 1) : ℤ) + 3 * (countB (n + 1) : ℤ) := by
  have hAe := rec_A_even_int hn
  have hAo := rec_A_odd_int (by omega : 1 ≤ n)
  have hBe := rec_B_even_int hn
  have hBo := rec_B_odd_int (by omega : 1 ≤ n)
  obtain ⟨hAC, _⟩ := lemma_ABequalsCD hn
  obtain ⟨_, hBD⟩ := lemma_ABequalsCD (by omega : 2 ≤ n + 1)
  have hACz : (countC (n + 1) : ℤ) = (countA n : ℤ) := by exact_mod_cast hAC.symm
  have hBDz : (countD (n + 2) : ℤ) = (countB (n + 1) : ℤ) := by exact_mod_cast hBD.symm
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Coupled natural-number recursions for $A_{2n}, A_{2n+1}, B_{2n}, B_{2n+1}$ (`eq:recAB`,
$n \ge 2$). -/
theorem rec_AB {n : ℕ} (hn : 2 ≤ n) :
    countA (2 * n) + 6 = countA n + 3 * countB (n + 1) ∧
      countA (2 * n + 1) + 6 = 3 * countA (n + 1) + countB (n + 1) ∧
      countB (2 * n) + 6 = 3 * countA n + countB (n + 1) ∧
      countB (2 * n + 1) + 6 = countA (n + 1) + 3 * countB (n + 1) := by
  have h := rec_AB_int hn
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Coupled integer recursions for $A'_{2n}$ and $A'_{2n+1}$ (`eq:recAprim`, $n \ge 2$). -/
theorem rec_Aprim_int {n : ℕ} (hn : 2 ≤ n) :
    (countA' (2 * n) : ℤ) = -6 + (countA' n : ℤ) + 3 * (countA' (n + 1) : ℤ) ∧
      (countA' (2 * n + 1) : ℤ) = -6 + 3 * (countA' (n + 1) : ℤ) + (countA' (n + 2) : ℤ) := by
  have h1 := rec_A'_even_int hn
  have h2 := rec_A'_odd_int (by omega : 1 ≤ n)
  exact ⟨by linarith, by linarith⟩

/-- Coupled natural-number recursions for $A'_{2n}$ and $A'_{2n+1}$ (`eq:recAprim`,
$n \ge 2$). -/
theorem rec_Aprim {n : ℕ} (hn : 2 ≤ n) :
    countA' (2 * n) + 6 = countA' n + 3 * countA' (n + 1) ∧
      countA' (2 * n + 1) + 6 = 3 * countA' (n + 1) + countA' (n + 2) := by
  have h := rec_Aprim_int hn
  exact ⟨by omega, by omega⟩

/-- Simultaneous closed-form integer formulas for $A_n$ and $B_n$ (`eq:Aformula`, `eq:Bformula`,
$n \ge 2$). -/
theorem countA_countB_formula_int {n : ℕ} (hn : 2 ≤ n) :
    (countA n : ℤ) = 4 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 4 ∧
      (countB n : ℤ) = 4 * (n : ℤ) ^ 2 - 10 * (n : ℤ) + 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · rw [countA_two, countB_two]; exact ⟨by norm_num, by norm_num⟩
    · rw [countA_three, countB_three]; exact ⟨by norm_num, by norm_num⟩
    · rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
      · have hp : 2 ≤ p := by omega
        obtain ⟨hAp, _⟩ := ih p (by omega) hp
        obtain ⟨_, hBp1⟩ := ih (p + 1) (by omega) (by omega)
        obtain ⟨hAe, _, hBe, _⟩ := rec_AB_int hp
        push_cast at hAe hBe hBp1 ⊢
        exact ⟨by linarith, by linarith⟩
      · have hp : 2 ≤ p := by omega
        obtain ⟨hAp1, hBp1⟩ := ih (p + 1) (by omega) (by omega)
        obtain ⟨_, hAo, _, hBo⟩ := rec_AB_int hp
        push_cast at hAo hBo hAp1 hBp1 ⊢
        exact ⟨by linarith, by linarith⟩

/-- Closed-form integer formula for $A'_n$ (`eq:MainDownwards`, $n \ge 2$). -/
theorem countA'_formula_int {n : ℕ} (hn : 2 ≤ n) :
    (countA' n : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · rw [countA'_two]; norm_num
    · rw [countA'_three]; norm_num
    · rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
      · have hp : 2 ≤ p := by omega
        have hAp := ih p (by omega) hp
        have hAp1 := ih (p + 1) (by omega) (by omega)
        obtain ⟨hAe, _⟩ := rec_Aprim_int hp
        push_cast at hAe hAp1 ⊢
        linarith
      · have hp : 2 ≤ p := by omega
        have hAp1 := ih (p + 1) (by omega) (by omega)
        have hAp2 := ih (p + 2) (by omega) (by omega)
        obtain ⟨_, hAo⟩ := rec_Aprim_int hp
        push_cast at hAo hAp1 hAp2 ⊢
        linarith

/-- Theorem 1.1 (`thm:main`, `eq:MainUpwards`, `eq:MainDownwards`): exact pattern complexity of
the Sierpiński triangle in integer form:
* $A_n = 4n^2 - 6n + 4$ for all $n \ge 1$;
* $A'_1 = 1$ and $A'_n = n^2 - 3n + 4$ for all $n \ge 2$. -/
theorem thm_main :
    (∀ n : ℕ, 1 ≤ n → (countA n : ℤ) = 4 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 4) ∧
      countA' 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → (countA' n : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 4) := by
  refine ⟨fun n hn ↦ ?_, countA'_one, fun n hn ↦ countA'_formula_int hn⟩
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · rw [countA_one]; norm_num
  · exact (countA_countB_formula_int hn2).1

/-- Natural-number form of Theorem 1.1 (`thm:main`), guarding truncated subtraction. -/
theorem thm_main_nat :
    (∀ n : ℕ, 1 ≤ n → countA n + 6 * n = 4 * n ^ 2 + 4) ∧
      (∀ n : ℕ, 2 ≤ n → countA n = 4 * n ^ 2 - 6 * n + 4) ∧
      countA' 1 = 1 ∧
      (∀ n : ℕ, 2 ≤ n → countA' n + 3 * n = n ^ 2 + 4) ∧
      (∀ n : ℕ, 3 ≤ n → countA' n = n ^ 2 - 3 * n + 4) := by
  obtain ⟨hA, hA'1, hA'⟩ := thm_main
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, hA'1, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have h := hA n hn; zify; linarith
  · have h := hA n (by omega); have hle : 6 * n ≤ 4 * n ^ 2 := by nlinarith
    zify [hle]; linarith
  · have h := hA' n hn; zify; linarith
  · have h := hA' n (by omega); have hle : 3 * n ≤ n ^ 2 := by nlinarith
    zify [hle]; linarith

/-- Explicit formulas for $B_n$, $C_n$, and $D_n$ ($n \ge 2$). -/
theorem countB_countC_countD_formula_int {n : ℕ} (hn : 2 ≤ n) :
    (countB n : ℤ) = 4 * (n : ℤ) ^ 2 - 10 * (n : ℤ) + 8 ∧
      (countC n : ℤ) = 4 * (n : ℤ) ^ 2 - 14 * (n : ℤ) + 14 ∧
      (countD 2 = 1 ∧ (3 ≤ n → (countD n : ℤ) = 4 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + 22)) := by
  refine ⟨(countA_countB_formula_int hn).2, ?_, countD_two, fun hn3 ↦ ?_⟩
  · rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · rw [countC_two]; norm_num
    · obtain ⟨hAC, _⟩ := lemma_ABequalsCD (n := n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hAC
      have hA := thm_main.1 (n - 1) (by omega)
      rw [hAC] at hA
      have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hsub] at hA
      linarith
  · obtain ⟨_, hBD⟩ := lemma_ABequalsCD (n := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hBD
    have hB := (countA_countB_formula_int (n := n - 1) (by omega)).2
    rw [hBD] at hB
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hsub] at hB
    linarith

/-- Verification of Table 1 (`table:initialvaluesABCD`, `n = 1..10`). -/
theorem table1_initial_values :
    [countA 1, countA 2, countA 3, countA 4, countA 5,
      countA 6, countA 7, countA 8, countA 9, countA 10] =
        [2, 8, 22, 44, 74, 112, 158, 212, 274, 344] ∧
      [countB 2, countB 3, countB 4, countB 5,
        countB 6, countB 7, countB 8, countB 9, countB 10] =
        [4, 14, 32, 58, 92, 134, 184, 242, 308] ∧
      [countC 2, countC 3, countC 4, countC 5,
        countC 6, countC 7, countC 8, countC 9, countC 10] =
        [2, 8, 22, 44, 74, 112, 158, 212, 274] ∧
      [countD 2, countD 3, countD 4, countD 5,
        countD 6, countD 7, countD 8, countD 9, countD 10] =
        [1, 4, 14, 32, 58, 92, 134, 184, 242] := by
  have hA : ∀ k, 1 ≤ k → countA k + 6 * k = 4 * k ^ 2 + 4 := thm_main_nat.1
  have hB : ∀ k, 2 ≤ k → countB k + 10 * k = 4 * k ^ 2 + 8 := fun k hk ↦ by
    have h := (countA_countB_formula_int hk).2; zify; linarith
  have hC : ∀ k, 2 ≤ k → countC k + 14 * k = 4 * k ^ 2 + 14 := fun k hk ↦ by
    have h := (countB_countC_countD_formula_int hk).2.1; zify; linarith
  have hD : ∀ k, 3 ≤ k → countD k + 18 * k = 4 * k ^ 2 + 22 := fun k hk ↦ by
    have h := (countB_countC_countD_formula_int (by omega : 2 ≤ k)).2.2.2 hk; zify; linarith
  have a1 : countA 1 = 2 := countA_one
  have a2 : countA 2 = 8 := countA_two
  have a3 : countA 3 = 22 := countA_three
  have a4 : countA 4 = 44 := by have := hA 4 (by omega); omega
  have a5 : countA 5 = 74 := by have := hA 5 (by omega); omega
  have a6 : countA 6 = 112 := by have := hA 6 (by omega); omega
  have a7 : countA 7 = 158 := by have := hA 7 (by omega); omega
  have a8 : countA 8 = 212 := by have := hA 8 (by omega); omega
  have a9 : countA 9 = 274 := by have := hA 9 (by omega); omega
  have a10 : countA 10 = 344 := by have := hA 10 (by omega); omega
  have b2 : countB 2 = 4 := countB_two
  have b3 : countB 3 = 14 := countB_three
  have b4 : countB 4 = 32 := by have := hB 4 (by omega); omega
  have b5 : countB 5 = 58 := by have := hB 5 (by omega); omega
  have b6 : countB 6 = 92 := by have := hB 6 (by omega); omega
  have b7 : countB 7 = 134 := by have := hB 7 (by omega); omega
  have b8 : countB 8 = 184 := by have := hB 8 (by omega); omega
  have b9 : countB 9 = 242 := by have := hB 9 (by omega); omega
  have b10 : countB 10 = 308 := by have := hB 10 (by omega); omega
  have c2 : countC 2 = 2 := countC_two
  have c3 : countC 3 = 8 := countC_three
  have c4 : countC 4 = 22 := countC_four
  have c5 : countC 5 = 44 := by have := hC 5 (by omega); omega
  have c6 : countC 6 = 74 := by have := hC 6 (by omega); omega
  have c7 : countC 7 = 112 := by have := hC 7 (by omega); omega
  have c8 : countC 8 = 158 := by have := hC 8 (by omega); omega
  have c9 : countC 9 = 212 := by have := hC 9 (by omega); omega
  have c10 : countC 10 = 274 := by have := hC 10 (by omega); omega
  have d2 : countD 2 = 1 := countD_two
  have d3 : countD 3 = 4 := countD_three
  have d4 : countD 4 = 14 := countD_four
  have d5 : countD 5 = 32 := by have := hD 5 (by omega); omega
  have d6 : countD 6 = 58 := by have := hD 6 (by omega); omega
  have d7 : countD 7 = 92 := by have := hD 7 (by omega); omega
  have d8 : countD 8 = 134 := by have := hD 8 (by omega); omega
  have d9 : countD 9 = 184 := by have := hD 9 (by omega); omega
  have d10 : countD 10 = 242 := by have := hD 10 (by omega); omega
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    b2, b3, b4, b5, b6, b7, b8, b9, b10,
    c2, c3, c4, c5, c6, c7, c8, c9, c10,
    d2, d3, d4, d5, d6, d7, d8, d9, d10]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Verification of Table 2 (`table:initialvaluesAprim`, `n = 1..10`). -/
theorem table2_initial_values :
    [countA' 1, countA' 2, countA' 3, countA' 4, countA' 5,
      countA' 6, countA' 7, countA' 8, countA' 9, countA' 10] =
        [1, 2, 4, 8, 14, 22, 32, 44, 58, 74] := by
  have hA' : ∀ k, 2 ≤ k → countA' k + 3 * k = k ^ 2 + 4 := thm_main_nat.2.2.2.1
  have p1 : countA' 1 = 1 := countA'_one
  have p2 : countA' 2 = 2 := countA'_two
  have p3 : countA' 3 = 4 := countA'_three
  have p4 : countA' 4 = 8 := by have := hA' 4 (by omega); omega
  have p5 : countA' 5 = 14 := by have := hA' 5 (by omega); omega
  have p6 : countA' 6 = 22 := by have := hA' 6 (by omega); omega
  have p7 : countA' 7 = 32 := by have := hA' 7 (by omega); omega
  have p8 : countA' 8 = 44 := by have := hA' 8 (by omega); omega
  have p9 : countA' 9 = 58 := by have := hA' 9 (by omega); omega
  have p10 : countA' 10 = 74 := by have := hA' 10 (by omega); omega
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

/-- Upward-downward connection (`eq:ConnectionABandAprim`): for all $n \ge 2$,
$A'_{2n} = A_n$ and $A'_{2n-1} = B_n$. -/
theorem connection_AB_and_Aprim {n : ℕ} (hn : 2 ≤ n) :
    countA' (2 * n) = countA n ∧ countA' (2 * n - 1) = countB n := by
  have hA := thm_main.1 n (by omega)
  have hB := (countA_countB_formula_int hn).2
  have hA'e := countA'_formula_int (n := 2 * n) (by omega)
  have hA'o := countA'_formula_int (n := 2 * n - 1) (by omega)
  have hsub : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [hsub] at hA'o
  push_cast at hA'e
  have h1 : (countA' (2 * n) : ℤ) = (countA n : ℤ) := by rw [hA'e, hA]; ring
  have h2 : (countA' (2 * n - 1) : ℤ) = (countB n : ℤ) := by rw [hA'o, hB]; ring
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- If $T_k$ realizes every upward pattern of size $m$, then it realizes every upward pattern
of any smaller size $m' \le m$ (Example 2.3, `ex:patterncount`). -/
theorem patternSetInSuperTile_eq_patternSet_of_le {k m' m : ℕ} (hle : m' ≤ m)
    (h : patternSetInSuperTile .upFull k m = patternSet .upFull m) :
    patternSetInSuperTile .upFull k m' = patternSet .upFull m' := by
  apply Set.Subset.antisymm (patternSetInSuperTile_subset_patternSet .upFull k m')
  intro u hu
  rw [mem_patternSet] at hu
  rcases hu with ⟨R, C, hpos, rfl⟩
  have hpos_m : IsValidGridPos .upFull R C m := by
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos ⊢
    exact hpos
  have hm_mem : extractPattern sierpinskiTriangle .upFull R C m ∈
      patternSetInSuperTile .upFull k m := by
    rw [h]
    exact mem_patternSet.mpr ⟨R, C, hpos_m, rfl⟩
  rw [mem_patternSetInSuperTile] at hm_mem
  rcases hm_mem with ⟨R', C', hpos', hEq⟩
  rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos'
  have hpos'_m' : IsValidSuperTilePos .upFull (2 ^ k) R' C' m' := by
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    exact ⟨hpos'.1, by omega⟩
  refine mem_patternSetInSuperTile.mpr ⟨R', C', hpos'_m', ?_⟩
  ext i j
  by_cases hij : inShape .upFull m' i j
  · have hij' := hij; rw [inShape_upFull] at hij'
    have hij_m : inShape .upFull m i j := (inShape_upFull m i j).mpr ⟨by omega, hij'.2⟩
    have hc := congrArg (·.cell i j) hEq
    simpa [extractPattern_cell_of_upward PatternShape.isUpward_upFull hij,
      extractPattern_cell_of_upward PatternShape.isUpward_upFull hij_m] using hc
  · rw [extractPattern_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

private def upFourCoords : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 4), (3, 6)]

private def upFourKey (u : TriPattern .upFull 4) : List Bool :=
  upFourCoords.map (fun q ↦ u.cell q.1 q.2)

private def upFourPosKey (R C : ℕ) : List Bool :=
  upFourCoords.map fun q ↦
    decide (C + q.2 ≤ 2 * (R + q.1) ∧ (C + q.2) % 2 = 0 ∧
      (R + q.1) &&& ((C + q.2) / 2) = (C + q.2) / 2)

private lemma upFourKey_extract {R C : ℕ} (hR : R + 4 ≤ 16) :
    upFourKey (extractPattern (sierpinskiSuperTile 4).cell .upFull R C 4) =
      upFourPosKey R C := by
  have hup := PatternShape.isUpward_upFull
  have h00 : inShape .upFull 4 0 0 := by rw [inShape_upFull]; omega
  have h10 : inShape .upFull 4 1 0 := by rw [inShape_upFull]; omega
  have h12 : inShape .upFull 4 1 2 := by rw [inShape_upFull]; omega
  have h20 : inShape .upFull 4 2 0 := by rw [inShape_upFull]; omega
  have h22 : inShape .upFull 4 2 2 := by rw [inShape_upFull]; omega
  have h24 : inShape .upFull 4 2 4 := by rw [inShape_upFull]; omega
  have h30 : inShape .upFull 4 3 0 := by rw [inShape_upFull]; omega
  have h32 : inShape .upFull 4 3 2 := by rw [inShape_upFull]; omega
  have h34 : inShape .upFull 4 3 4 := by rw [inShape_upFull]; omega
  have h36 : inShape .upFull 4 3 6 := by rw [inShape_upFull]; omega
  have hlt0 : R < 16 := by omega
  have hlt1 : R + 1 < 16 := by omega
  have hlt2 : R + 2 < 16 := by omega
  have hlt3 : R + 3 < 16 := by omega
  simp only [upFourKey, upFourPosKey, upFourCoords, List.map_cons, List.map_nil]
  simp only [extractPattern_cell_of_upward hup h00, extractPattern_cell_of_upward hup h10,
    extractPattern_cell_of_upward hup h12, extractPattern_cell_of_upward hup h20,
    extractPattern_cell_of_upward hup h22, extractPattern_cell_of_upward hup h24,
    extractPattern_cell_of_upward hup h30, extractPattern_cell_of_upward hup h32,
    extractPattern_cell_of_upward hup h34, extractPattern_cell_of_upward hup h36,
    sierpinskiSuperTile_cell]
  simp [hlt0, hlt1, hlt2, hlt3]

private def upFourWitnesses : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 4), (3, 6), (4, 2),
   (4, 4), (4, 6), (5, 2), (5, 4), (5, 6), (5, 8), (6, 2), (6, 4), (6, 6), (6, 10), (7, 2),
   (7, 4), (7, 6), (7, 10), (7, 12), (8, 2), (8, 4), (8, 6), (8, 8), (8, 10), (8, 12), (8, 14),
   (9, 4), (9, 6), (9, 12), (9, 14), (10, 6), (10, 10), (10, 14), (11, 8), (11, 10), (11, 12),
   (11, 14)]

private lemma upFourWitnesses_valid :
    upFourWitnesses.all (fun p ↦ decide (p.1 + 4 ≤ 16 ∧ p.2 % 2 = 0 ∧ p.2 ≤ 2 * p.1)) = true := by
  decide

private lemma upFourWitnesses_nodup :
    (upFourWitnesses.map (fun p ↦ upFourPosKey p.1 p.2)).Nodup := by
  decide

private lemma upFourWitnesses_len : upFourWitnesses.length = 44 := by decide

/-- $|P(\Delta, T, 4)| = 44$ (Example 2.3, `ex:patterncount`). -/
theorem patternSet_upFull_four_ncard : (patternSet .upFull 4).ncard = 44 := by
  have h := thm_main_nat.1 4 (by omega)
  rw [countA_eq, patternCount_def] at h
  omega

/-- Stabilization of size-4 upward patterns at $T_4$: $P(\Delta, T_4, 4) = P(\Delta, T, 4)$
(Example 2.3, `ex:patterncount`). -/
theorem patternSetInSuperTile_four_four_eq_patternSet :
    patternSetInSuperTile .upFull 4 4 = patternSet .upFull 4 := by
  let patList : List (TriPattern .upFull 4) :=
    upFourWitnesses.map (fun p ↦ extractPattern (sierpinskiSuperTile 4).cell .upFull p.1 p.2 4)
  have hkey_eq : patList.map upFourKey = upFourWitnesses.map (fun p ↦ upFourPosKey p.1 p.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    have hv := List.all_eq_true.mp upFourWitnesses_valid p hp
    simp only [decide_eq_true_eq] at hv
    exact upFourKey_extract hv.1
  have hnodup : patList.Nodup :=
    List.Nodup.of_map upFourKey (hkey_eq ▸ upFourWitnesses_nodup)
  have hsub : (patList.toFinset : Set (TriPattern .upFull 4)) ⊆
      patternSetInSuperTile .upFull 4 4 := by
    intro u hu
    rw [Finset.mem_coe, List.mem_toFinset] at hu
    rw [List.mem_map] at hu
    rcases hu with ⟨p, hp, rfl⟩
    have hv := List.all_eq_true.mp upFourWitnesses_valid p hp
    simp only [decide_eq_true_eq] at hv
    refine mem_patternSetInSuperTile.mpr ⟨p.1, p.2, ?_, rfl⟩
    rw [isValidSuperTilePos_iff, isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
    exact ⟨⟨hv.2.1, hv.2.2⟩, by rw [show (2 : ℕ) ^ 4 = 16 by norm_num]; exact hv.1⟩
  have hle : (patternSet .upFull 4).ncard ≤ (patternSetInSuperTile .upFull 4 4).ncard := by
    calc
      (patternSet .upFull 4).ncard = 44 := patternSet_upFull_four_ncard
      _ = patList.length := by simp [patList, upFourWitnesses_len]
      _ = patList.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ = (patList.toFinset : Set (TriPattern .upFull 4)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (patternSetInSuperTile .upFull 4 4).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  exact Set.eq_of_subset_of_ncard_le (patternSetInSuperTile_subset_patternSet .upFull 4 4) hle
    (Set.toFinite _)

/-- Plateau equality at $n = 4, m = 4$: $P(\Delta, T_4, 4) = P(\Delta, T_5, 4)$
(Example 2.3, `ex:patterncount`). -/
theorem patternSetInSuperTile_four_four_eq_five_four :
    patternSetInSuperTile .upFull 4 4 = patternSetInSuperTile .upFull 5 4 := by
  apply Set.Subset.antisymm (patternSetInSuperTile_mono_succ .upFull 4 4)
  exact (patternSetInSuperTile_subset_patternSet .upFull 5 4).trans
    patternSetInSuperTile_four_four_eq_patternSet.symm.subset

/-- Stabilization of size-3 upward patterns at $T_4$: $P(\Delta, T_4, 3) = P(\Delta, T, 3)$
(Example 2.3, `ex:patterncount`). -/
theorem patternSetInSuperTile_four_three_eq_patternSet :
    patternSetInSuperTile .upFull 4 3 = patternSet .upFull 3 :=
  patternSetInSuperTile_eq_patternSet_of_le (by omega)
    patternSetInSuperTile_four_four_eq_patternSet

end Papers.arxiv_2510_06493

end
