module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iwan Praton, Weiran Zeng, "Amicable
   Triangle and Rectangles on the Integer Lattice", arXiv:2503.20458,
   https://arxiv.org/abs/2503.20458. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20458.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Rectangle Linear System Repair and Counterexamples

This module formalizes, under standard Lean axioms, the repaired algebraic solution to the
rectangle amicability system together with concrete lattice-rectangle counterexamples to the
misprinted formula in the source paper.

## Main declarations

* `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_int`: exact integer determinant
  identities and divisibility relations for the rectangle amicability system.
* `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_rat`: unique rational solution of
  the rectangle amicability linear system when `a * x ≠ 4`.
* `Papers.arxiv_2503_20458.erratum_rectangle_linear_system_counterexample`: genuine amicable
  lattice rectangles of side lengths `(1, 34)` and `(7, 10)` falsifying both the misprinted
  rational expression and the misprinted divisibility condition.
* `Papers.arxiv_2503_20458.erratum_rectangle_nat_div_counterexample`: genuine amicable lattice
  rectangles of side lengths `(1, 38)` and `(6, 13)` falsifying even natural-number floor
  division in the misprinted formula.

## Source correspondence

* `main.tex` (`arXiv:2503.20458`, Section *Rectangles*, proof of the
  rectangle classification theorem):
  - Repaired linear system solution and divisibility:
    `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_int`,
    `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_rat`.
  - Concrete counterexamples from the first two amicable lattice rectangle pairs:
    `Papers.arxiv_2503_20458.erratum_rectangle_linear_system_counterexample`,
    `Papers.arxiv_2503_20458.erratum_rectangle_nat_div_counterexample`.

## Formalization Notes

* In `main.tex` (`arXiv:2503.20458`, Section *Rectangles*), while
  solving the linear system `a * b - 2 * y = 2 * x` and `-2 * b + x * y = 2 * a` for `a * x ≠ 4`,
  the numerator of `y` is misprinted as `4 * x + 4 * a` rather than `4 * x + 2 * a ^ 2`, and the
  text states that `a * x - 4` must divide `4 * x + 4 * a`. Whenever `a ≠ 2` and `a ≠ 0`,
  `2 * a ^ 2 ≠ 4 * a`. For the first amicable pair `(a, b) = (1, 34)` and `(x, y) = (7, 10)`,
  `a * x - 4 = 3` does not divide `4 * x + 4 * a = 32` and `10 ≠ 32 / 3`, whereas `3 ∣ 30` and
  `10 = 30 / 3`. For the second amicable pair `(a, b) = (1, 38)` and `(x, y) = (6, 13)`, even
  natural-number floor division fails since `13 ≠ 28 / 2`. Note that the subsequent case `a = 1`
  in the source text substitutes the corrected expression `(4 * x + 2) / (x - 4)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20458

private lemma edgeLength_latticeRectangle_zero {a b : ℕ} :
    (latticeRectangle a b).edgeLength 0 = a := by
  simpa [latticeRectangle_def] using edgeLength_axisAlignedRectangle_zero (Nat.cast_nonneg a)

private lemma edgeLength_latticeRectangle_one {a b : ℕ} :
    (latticeRectangle a b).edgeLength 1 = b := by
  simpa [latticeRectangle_def] using edgeLength_axisAlignedRectangle_one (Nat.cast_nonneg b)

private lemma areAmicableRectangles_latticeRectangle {a b x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (h1 : a * b = 2 * (x + y)) (h2 : x * y = 2 * (a + b)) (hne : a ≠ x ∧ a ≠ y) :
    AreAmicableRectangles (latticeRectangle a b) (latticeRectangle x y) := by
  have hr1 : IsRectangle (latticeRectangle a b) :=
    (isLatticeRectangle_latticeRectangle ha hb).1
  have hr2 : IsRectangle (latticeRectangle x y) :=
    (isLatticeRectangle_latticeRectangle hx hy).1
  rw [areAmicableRectangles_iff, areCongruentRectangles_iff_side_multiset hr1 hr2,
    rectangleSideMultiset_def, rectangleSideMultiset_def,
    polygonArea_latticeRectangle ha hb, polygonArea_latticeRectangle hx hy,
    perimeter_latticeRectangle a b, perimeter_latticeRectangle x y,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one]
  refine ⟨fun h ↦ ?_, by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hmem : (a : ℝ) ∈ (↑[(x : ℝ), (y : ℝ)] : Multiset ℝ) :=
    h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
      (a : ℝ) ∈ (↑[(a : ℝ), (b : ℝ)] : Multiset ℝ))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hax | hay
  · exact hne.1 (Nat.cast_injective hax)
  · exact hne.2 (Nat.cast_injective hay)

/-- Repaired integer identities and divisibility conditions for the rectangle amicability system
`a * b = 2 * (x + y)` and `2 * (a + b) = x * y`. -/
theorem repaired_rectangle_linear_system_int {a b x y : ℤ}
    (h₁ : a * b = 2 * (x + y)) (h₂ : 2 * (a + b) = x * y) :
    (a * x - 4) * b = 2 * x ^ 2 + 4 * a ∧
      (a * x - 4) * y = 4 * x + 2 * a ^ 2 ∧
      (a * x - 4) ∣ (2 * x ^ 2 + 4 * a) ∧
      (a * x - 4) ∣ (4 * x + 2 * a ^ 2) := by
  have hb : (a * x - 4) * b = 2 * x ^ 2 + 4 * a := by
    linear_combination x * h₁ - 2 * h₂
  have hy : (a * x - 4) * y = 4 * x + 2 * a ^ 2 := by
    linear_combination 2 * h₁ - a * h₂
  exact ⟨hb, hy, ⟨b, hb.symm⟩, ⟨y, hy.symm⟩⟩

/-- Unique rational solution of the rectangle amicability linear system `a * b = 2 * (x + y)`
and `2 * (a + b) = x * y` when the determinant `a * x - 4` is nonzero. -/
theorem repaired_rectangle_linear_system_rat {a b x y : ℚ}
    (h₁ : a * b = 2 * (x + y)) (h₂ : 2 * (a + b) = x * y) (hdet : a * x ≠ 4) :
    b = (2 * x ^ 2 + 4 * a) / (a * x - 4) ∧
      y = (4 * x + 2 * a ^ 2) / (a * x - 4) := by
  have hsub : a * x - 4 ≠ 0 := sub_ne_zero.mpr hdet
  refine ⟨(eq_div_iff hsub).mpr ?_, (eq_div_iff hsub).mpr ?_⟩
  · linear_combination x * h₁ - 2 * h₂
  · linear_combination 2 * h₁ - a * h₂

/-- Concrete counterexample on genuine amicable lattice rectangles of side lengths `(1, 34)` and
`(7, 10)` showing that the misprinted rational formula and divisibility claim fail while the
repaired `4 * x + 2 * a ^ 2` numerator succeeds. -/
theorem erratum_rectangle_linear_system_counterexample :
    ∃ (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (a b x y : ℕ),
      0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧
      R₁.edgeLength 0 = a ∧ R₁.edgeLength 1 = b ∧
      R₂.edgeLength 0 = x ∧ R₂.edgeLength 1 = y ∧
      IsLatticeRectangle R₁ ∧ IsLatticeRectangle R₂ ∧ AreAmicableRectangles R₁ R₂ ∧
      a ≤ b ∧ x ≤ y ∧ polygonArea R₁ ≤ R₁.perimeter ∧
      ((a : ℤ) * x ≠ 4) ∧
      ((y : ℚ) ≠ (4 * (x : ℚ) + 4 * a) / ((a : ℚ) * x - 4)) ∧
      ¬ (((a : ℤ) * x - 4) ∣ (4 * (x : ℤ) + 4 * a)) ∧
      ¬ ((a * x - 4) ∣ (4 * x + 4 * a)) ∧
      (((a : ℤ) * x - 4) ∣ (4 * (x : ℤ) + 2 * a ^ 2)) ∧
      ((y : ℚ) = (4 * (x : ℚ) + 2 * a ^ 2) / ((a : ℚ) * x - 4)) := by
  refine ⟨latticeRectangle 1 34, latticeRectangle 7 10, 1, 34, 7, 10, ?_⟩
  have harea : polygonArea (latticeRectangle 1 34) ≤ (latticeRectangle 1 34).perimeter := by
    rw [polygonArea_latticeRectangle (by norm_num) (by norm_num), perimeter_latticeRectangle]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one,
    isLatticeRectangle_one_34, isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num),
    areAmicableRectangles_one_34_seven_10, by norm_num, by norm_num, harea,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨10, by norm_num⟩, by norm_num⟩

/-- Concrete counterexample on genuine amicable lattice rectangles of side lengths `(1, 38)` and
`(6, 13)` showing that even natural-number floor division fails in the misprinted formula
(`13 ≠ 28 / 2`), whereas the repaired formula gives `13 = 26 / 2`. -/
theorem erratum_rectangle_nat_div_counterexample :
    ∃ (R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (a b x y : ℕ),
      0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧
      R₁.edgeLength 0 = a ∧ R₁.edgeLength 1 = b ∧
      R₂.edgeLength 0 = x ∧ R₂.edgeLength 1 = y ∧
      IsLatticeRectangle R₁ ∧ IsLatticeRectangle R₂ ∧ AreAmicableRectangles R₁ R₂ ∧
      a ≤ b ∧ x ≤ y ∧ polygonArea R₁ ≤ R₁.perimeter ∧
      a * x ≠ 4 ∧
      y ≠ (4 * x + 4 * a) / (a * x - 4) ∧
      y = (4 * x + 2 * a ^ 2) / (a * x - 4) := by
  refine ⟨latticeRectangle 1 38, latticeRectangle 6 13, 1, 38, 6, 13, ?_⟩
  have hamic : AreAmicableRectangles (latticeRectangle 1 38) (latticeRectangle 6 13) :=
    areAmicableRectangles_latticeRectangle (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have harea : polygonArea (latticeRectangle 1 38) ≤ (latticeRectangle 1 38).perimeter := by
    rw [polygonArea_latticeRectangle (by norm_num) (by norm_num), perimeter_latticeRectangle]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one,
    edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one,
    isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num),
    isLatticeRectangle_latticeRectangle (by norm_num) (by norm_num),
    hamic, by norm_num, by norm_num, harea, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2503_20458
