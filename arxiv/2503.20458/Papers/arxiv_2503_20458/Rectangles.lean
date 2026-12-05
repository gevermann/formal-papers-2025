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

public import Papers.arxiv_2503_20458.AmicablePolygon

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Amicable Lattice Rectangles

This module proves, under standard Lean axioms, the complete classification of amicable pairs of
lattice rectangles on $\mathbb{Z}^2$ up to rigid-motion congruence:

* **Short-side bound (`nat_amicable_rect_short_side_eq_one_or_two`,
  `amicable_lattice_rectangle_short_side_eq_one_or_two`)**: if a pair of amicable lattice
  rectangles has side lengths `a ≤ b` and `x ≤ y` with `a * b ≤ 2 * (a + b)`, then `a = 1` or
  `a = 2`.
* **Linear-system divisibility and Diophantine classification (`amicable_rect_linear_system_div`,
  `nat_amicable_rectangles_unique`)**: using the repaired determinant identities
  `(a * x - 4) * b = 2 * x ^ 2 + 4 * a` and `(a * x - 4) * y = 4 * x + 2 * a ^ 2`, every
  non-congruent positive integer solution to `a * b = 2 * (x + y)` and `2 * (a + b) = x * y` with
  `a ≤ b` and `x ≤ y` is, up to swapping the two rectangles, one of `(1, 34, 7, 10)`,
  `(1, 38, 6, 13)`, `(1, 54, 5, 22)`, `(2, 10, 4, 6)`, or `(2, 13, 3, 10)`.
* **Unordered pair congruence and the five canonical pairs (`CongruentRectanglePair`,
  `amicableRectPair1`–`amicableRectPair5`, `amicableRectPairs_areLattice_and_amicable`,
  `amicableRectPairs_pairwise_not_congruent`)**: verification that the five canonical pairs of
  lattice rectangles are amicable and pairwise non-congruent.
* **Main classification (`amicable_lattice_rectangles_unique`, `amicable_lattice_rectangles_iff`)**:
  two lattice rectangles in $\mathbb{R}^2$ are amicable if and only if they are congruent as an
  unordered pair to one of the five canonical pairs.

## Main declarations

* `Papers.arxiv_2503_20458.nat_amicable_rect_short_side_eq_one_or_two`
* `Papers.arxiv_2503_20458.amicable_lattice_rectangle_short_side_eq_one_or_two`
* `Papers.arxiv_2503_20458.amicable_rect_linear_system_div`
* `Papers.arxiv_2503_20458.nat_amicable_rectangles_unique`
* `Papers.arxiv_2503_20458.CongruentRectanglePair`,
  `Papers.arxiv_2503_20458.congruentRectanglePair_def`,
  `Papers.arxiv_2503_20458.congruentRectanglePair_iff`,
  `Papers.arxiv_2503_20458.congruentRectanglePair_refl`,
  `Papers.arxiv_2503_20458.CongruentRectanglePair.symm`,
  `Papers.arxiv_2503_20458.CongruentRectanglePair.trans`
* `Papers.arxiv_2503_20458.amicableRectPair1`,
  `Papers.arxiv_2503_20458.amicableRectPair2`,
  `Papers.arxiv_2503_20458.amicableRectPair3`,
  `Papers.arxiv_2503_20458.amicableRectPair4`,
  `Papers.arxiv_2503_20458.amicableRectPair5`
* `Papers.arxiv_2503_20458.amicableRectPairs_areLattice_and_amicable`
* `Papers.arxiv_2503_20458.amicableRectPairs_pairwise_not_congruent`
* `Papers.arxiv_2503_20458.amicable_lattice_rectangles_unique`
* `Papers.arxiv_2503_20458.amicable_lattice_rectangles_iff`

## Source correspondence

* `main.tex` (`arXiv:2503.20458`, Section *Rectangles*):
  - Short-side lemma: `nat_amicable_rect_short_side_eq_one_or_two`,
    `amicable_lattice_rectangle_short_side_eq_one_or_two`.
  - Linear-system divisibility and Diophantine uniqueness: `amicable_rect_linear_system_div`,
    `nat_amicable_rectangles_unique`.
  - Five canonical pairs and full classification theorem: `CongruentRectanglePair`,
    `amicableRectPair1`–`amicableRectPair5`, `amicableRectPairs_areLattice_and_amicable`,
    `amicableRectPairs_pairwise_not_congruent`, `amicable_lattice_rectangles_unique`,
    `amicable_lattice_rectangles_iff`.

## Formalization Notes

* In `main.tex` (`arXiv:2503.20458`, Section *Rectangles*), the
  numerator of `y` in the solved linear system is misprinted as `4 * x + 4 * a` rather than the
  true numerator `4 * x + 2 * a ^ 2` (verified with concrete counterexamples in `Errata`). The
  proof here uses the repaired identity `(a * x - 4) * y = 4 * x + 2 * a ^ 2` in
  `amicable_rect_linear_system_div`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20458

/-! ### Short-side bound for amicable lattice rectangles -/

section ShortSideBound

private lemma edgeLength_latticeRectangle_zero {a b : ℕ} :
    (latticeRectangle a b).edgeLength 0 = a := by
  simpa [latticeRectangle_def] using edgeLength_axisAlignedRectangle_zero (Nat.cast_nonneg a)

private lemma edgeLength_latticeRectangle_one {a b : ℕ} :
    (latticeRectangle a b).edgeLength 1 = b := by
  simpa [latticeRectangle_def] using edgeLength_axisAlignedRectangle_one (Nat.cast_nonneg b)

private lemma rectangleSideMultiset_latticeRectangle (a b : ℕ) :
    rectangleSideMultiset (latticeRectangle a b) = ↑[(a : ℝ), (b : ℝ)] := by
  rw [rectangleSideMultiset_def, edgeLength_latticeRectangle_zero, edgeLength_latticeRectangle_one]

private lemma sort_two_nat (u v : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ a * b = u * v ∧ a + b = u + v ∧
      (↑[(u : ℝ), (v : ℝ)] : Multiset ℝ) = ↑[(a : ℝ), (b : ℝ)] := by
  by_cases huv : u ≤ v
  · exact ⟨u, v, huv, rfl, rfl, rfl⟩
  · exact ⟨v, u, by omega, mul_comm v u, add_comm v u,
      Multiset.coe_eq_coe.mpr (List.Perm.swap (v : ℝ) (u : ℝ) [])⟩

private lemma exists_sorted_nat_sides_of_amicable_lattice_rectangles
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hL₁ : IsLatticeRectangle R₁) (hL₂ : IsLatticeRectangle R₂)
    (ham : AreAmicableRectangles R₁ R₂) :
    ∃ a b x y : ℕ,
      0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧ a ≤ b ∧ x ≤ y ∧
      rectangleSideMultiset R₁ = ↑[(a : ℝ), (b : ℝ)] ∧
      rectangleSideMultiset R₂ = ↑[(x : ℝ), (y : ℝ)] ∧
      a * b = 2 * (x + y) ∧ 2 * (a + b) = x * y ∧ ¬ (a = x ∧ b = y) := by
  obtain ⟨a₀, b₀, x₀, y₀, ha₀, hb₀, hx₀, hy₀, hR₁0, hR₁1, hR₂0, hR₂1, h1, h2⟩ :=
    exists_nat_sides_of_amicable_lattice_rectangles hL₁ hL₂ ham
  obtain ⟨a, b, hab, hmul1, hadd1, hperm1⟩ := sort_two_nat a₀ b₀
  obtain ⟨x, y, hxy, hmul2, hadd2, hperm2⟩ := sort_two_nat x₀ y₀
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hmul1 ▸ Nat.mul_pos ha₀ hb₀)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx : 0 < x := Nat.pos_of_mul_pos_right (hmul2 ▸ Nat.mul_pos hx₀ hy₀)
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hm₁ : rectangleSideMultiset R₁ = ↑[(a : ℝ), (b : ℝ)] := by
    rw [rectangleSideMultiset_def, hR₁0, hR₁1, hperm1]
  have hm₂ : rectangleSideMultiset R₂ = ↑[(x : ℝ), (y : ℝ)] := by
    rw [rectangleSideMultiset_def, hR₂0, hR₂1, hperm2]
  have h1' : a * b = 2 * (x + y) := by rw [hmul1, hadd2, h1]
  have h2' : 2 * (a + b) = x * y := by rw [hadd1, hmul2, h2]
  have hne : ¬ (a = x ∧ b = y) := by
    rintro ⟨rfl, rfl⟩
    exact (areAmicableRectangles_iff.mp ham).1
      ((areCongruentRectangles_iff_side_multiset hL₁.1 hL₂.1).mpr (hm₁.trans hm₂.symm))
  exact ⟨a, b, x, y, ha, hb, hx, hy, hab, hxy, hm₁, hm₂, h1', h2', hne⟩

/-- If positive integers `a ≤ b` and `x ≤ y` satisfy the rectangle amicability equations
`a * b = 2 * (x + y)` and `2 * (a + b) = x * y` with `(a, b) ≠ (x, y)` and `a * b ≤ 2 * (a + b)`,
then `a = 1` or `a = 2`. -/
theorem nat_amicable_rect_short_side_eq_one_or_two {a b x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hab : a ≤ b) (hxy : x ≤ y) (hle : a * b ≤ 2 * (a + b))
    (h1 : a * b = 2 * (x + y)) (h2 : 2 * (a + b) = x * y)
    (hne : ¬ (a = x ∧ b = y)) :
    a = 1 ∨ a = 2 := by
  have ha_le : a ≤ 4 := by
    by_contra ha_gt
    nlinarith
  interval_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have hb_le : b ≤ 6 := by omega
    interval_cases b
    · omega
    · have hsum : x + y = 6 := by omega
      have hprod : x * y = 14 := by omega
      have hx_le : x ≤ 3 := by omega
      interval_cases x <;> omega
    · omega
    · have hsum : x + y = 9 := by omega
      have hprod : x * y = 18 := by omega
      have hx_le : x ≤ 4 := by omega
      interval_cases x
      · omega
      · omega
      · have hy6 : y = 6 := by omega
        exact absurd ⟨rfl, hy6.symm⟩ hne
      · omega
  · have hb4 : b = 4 := by omega
    subst hb4
    have hsum : x + y = 8 := by omega
    have hprod : x * y = 16 := by omega
    have hx_le : x ≤ 16 := (Nat.le_mul_of_pos_right x hy).trans hprod.le
    interval_cases x <;> omega

/-- If `R₁, R₂` are amicable lattice rectangles in $\mathbb{R}^2$ with
`polygonArea R₁ ≤ R₁.perimeter`, then `R₁` has sorted integer side lengths `a ≤ b` with `a = 1` or
`a = 2`. -/
theorem amicable_lattice_rectangle_short_side_eq_one_or_two
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hL₁ : IsLatticeRectangle R₁) (hL₂ : IsLatticeRectangle R₂)
    (ham : AreAmicableRectangles R₁ R₂)
    (hle : polygonArea R₁ ≤ R₁.perimeter) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧
      rectangleSideMultiset R₁ = ↑[(a : ℝ), (b : ℝ)] ∧ (a = 1 ∨ a = 2) := by
  obtain ⟨a, b, x, y, ha, hb, hx, hy, hab, hxy, hm₁, _, h1, h2, hne⟩ :=
    exists_sorted_nat_sides_of_amicable_lattice_rectangles hL₁ hL₂ ham
  rw [hL₁.1.polygonArea_eq, hL₁.1.perimeter_eq] at hle
  have hprod : R₁.edgeLength 0 * R₁.edgeLength 1 = (a : ℝ) * b := by
    have := congrArg Multiset.prod hm₁
    simpa [rectangleSideMultiset_def, mul_assoc] using this
  have hsum : R₁.edgeLength 0 + R₁.edgeLength 1 = (a : ℝ) + b := by
    have := congrArg Multiset.sum hm₁
    simpa [rectangleSideMultiset_def, add_assoc] using this
  rw [hprod, hsum] at hle
  have hle_nat : a * b ≤ 2 * (a + b) := by exact_mod_cast hle
  exact ⟨a, b, ha, hab, hm₁,
    nat_amicable_rect_short_side_eq_one_or_two ha hb hx hy hab hxy hle_nat h1 h2 hne⟩

end ShortSideBound

/-! ### Linear system divisibility and Diophantine classification -/

section DiophantineClassification

/-- Repaired integer identities and divisibility relations for the rectangle amicability system
`a * b = 2 * (x + y)` and `2 * (a + b) = x * y`. -/
theorem amicable_rect_linear_system_div {a b x y : ℤ}
    (h1 : a * b = 2 * (x + y)) (h2 : 2 * (a + b) = x * y) :
    (a * x - 4) * b = 2 * x ^ 2 + 4 * a ∧
      (a * x - 4) * y = 4 * x + 2 * a ^ 2 ∧
      (a * x - 4) ∣ (2 * x ^ 2 + 4 * a) ∧
      (a * x - 4) ∣ (4 * x + 2 * a ^ 2) := by
  have hb : (a * x - 4) * b = 2 * x ^ 2 + 4 * a := by
    linear_combination x * h1 - 2 * h2
  have hy : (a * x - 4) * y = 4 * x + 2 * a ^ 2 := by
    linear_combination 2 * h1 - a * h2
  exact ⟨hb, hy, ⟨b, hb.symm⟩, ⟨y, hy.symm⟩⟩

private lemma nat_amicable_rectangles_unique_of_le {a b x y : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (hxy : x ≤ y)
    (hle : a * b ≤ 2 * (a + b))
    (h1 : a * b = 2 * (x + y)) (h2 : 2 * (a + b) = x * y)
    (hne : ¬ (a = x ∧ b = y)) :
    (a, b, x, y) = (1, 34, 7, 10) ∨
      (a, b, x, y) = (1, 38, 6, 13) ∨
      (a, b, x, y) = (1, 54, 5, 22) ∨
      (a, b, x, y) = (2, 10, 4, 6) ∨
      (a, b, x, y) = (2, 13, 3, 10) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have ha12 := nat_amicable_rect_short_side_eq_one_or_two ha hb hx hy hab hxy hle h1 h2 hne
  have hsys := amicable_rect_linear_system_div
    (a := (a : ℤ)) (b := (b : ℤ)) (x := (x : ℤ)) (y := (y : ℤ))
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  rcases ha12 with rfl | rfl
  · have hxy_eq : ((x : ℤ) - 4) * ((y : ℤ) - 4) = 18 := by
      have hy_eq : ((1 : ℤ) * (x : ℤ) - 4) * (y : ℤ) = 4 * (x : ℤ) + 2 * (1 : ℤ) ^ 2 := hsys.2.1
      linear_combination hy_eq
    have hx_pos : (0 : ℤ) < (x : ℤ) - 4 := by
      by_contra hle0
      have h1' : -3 ≤ (x : ℤ) - 4 := by omega
      have h2' : (x : ℤ) - 4 ≤ (y : ℤ) - 4 := by omega
      nlinarith
    have hx_le : x ≤ 8 := by
      have h2' : (x : ℤ) - 4 ≤ (y : ℤ) - 4 := by omega
      have hsq : ((x : ℤ) - 4) ^ 2 ≤ 18 := by nlinarith
      nlinarith
    have hx_ge : 5 ≤ x := by omega
    interval_cases x
    · have hy22 : y = 22 := by omega
      subst hy22
      have hb54 : b = 54 := by omega
      subst hb54
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hy13 : y = 13 := by omega
      subst hy13
      have hb38 : b = 38 := by omega
      subst hb38
      exact Or.inr (Or.inl rfl)
    · have hy10 : y = 10 := by omega
      subst hy10
      have hb34 : b = 34 := by omega
      subst hb34
      exact Or.inl rfl
    · omega
  · have hxy_eq2 : 2 * (((x : ℤ) - 2) * ((y : ℤ) - 2)) = 16 := by
      have hy_eq : ((2 : ℤ) * (x : ℤ) - 4) * (y : ℤ) = 4 * (x : ℤ) + 2 * (2 : ℤ) ^ 2 := hsys.2.1
      linear_combination hy_eq
    have hxy_eq : ((x : ℤ) - 2) * ((y : ℤ) - 2) = 8 := by omega
    have hx_pos : (0 : ℤ) < (x : ℤ) - 2 := by
      by_contra hle0
      have h1' : -1 ≤ (x : ℤ) - 2 := by omega
      have h2' : (x : ℤ) - 2 ≤ (y : ℤ) - 2 := by omega
      nlinarith
    have hx_le : x ≤ 4 := by
      have h2' : (x : ℤ) - 2 ≤ (y : ℤ) - 2 := by omega
      have hsq : ((x : ℤ) - 2) ^ 2 ≤ 8 := by nlinarith
      nlinarith
    have hx_ge : 3 ≤ x := by omega
    interval_cases x
    · have hy10 : y = 10 := by omega
      subst hy10
      have hb13 : b = 13 := by omega
      subst hb13
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have hy6 : y = 6 := by omega
      subst hy6
      have hb10 : b = 10 := by omega
      subst hb10
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Every positive integer solution to `a * b = 2 * (x + y)` and `2 * (a + b) = x * y` with
`a ≤ b`, `x ≤ y`, and `(a, b) ≠ (x, y)` has `(a, b, x, y)` or `(x, y, a, b)` equal to one of
`(1, 34, 7, 10)`, `(1, 38, 6, 13)`, `(1, 54, 5, 22)`, `(2, 10, 4, 6)`, or `(2, 13, 3, 10)`. -/
theorem nat_amicable_rectangles_unique {a b x y : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (hxy : x ≤ y)
    (h1 : a * b = 2 * (x + y)) (h2 : 2 * (a + b) = x * y)
    (hne : ¬ (a = x ∧ b = y)) :
    ((a, b, x, y) = (1, 34, 7, 10) ∨
      (a, b, x, y) = (1, 38, 6, 13) ∨
      (a, b, x, y) = (1, 54, 5, 22) ∨
      (a, b, x, y) = (2, 10, 4, 6) ∨
      (a, b, x, y) = (2, 13, 3, 10)) ∨
    ((x, y, a, b) = (1, 34, 7, 10) ∨
      (x, y, a, b) = (1, 38, 6, 13) ∨
      (x, y, a, b) = (1, 54, 5, 22) ∨
      (x, y, a, b) = (2, 10, 4, 6) ∨
      (x, y, a, b) = (2, 13, 3, 10)) := by
  rcases le_or_gt (a * b) (2 * (a + b)) with hle | hgt
  · exact Or.inl (nat_amicable_rectangles_unique_of_le ha hab hx hxy hle h1 h2 hne)
  · have hle' : x * y ≤ 2 * (x + y) := by omega
    have hne' : ¬ (x = a ∧ y = b) := fun ⟨hxa, hyb⟩ ↦ hne ⟨hxa.symm, hyb.symm⟩
    exact Or.inr (nat_amicable_rectangles_unique_of_le hx hxy ha hab hle' h2.symm h1.symm hne')

end DiophantineClassification

/-! ### Unordered pair congruence, canonical pairs, and main classification -/

section Classification

/-- Two pairs of planar rectangles in $\mathbb{R}^2$ are **congruent as an unordered pair** if
either their first components and second components are respectively congruent, or their first and
second components are cross-congruent. -/
def CongruentRectanglePair
    (P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  (AreCongruentRectangles P.1 Q.1 ∧ AreCongruentRectangles P.2 Q.2) ∨
    (AreCongruentRectangles P.1 Q.2 ∧ AreCongruentRectangles P.2 Q.1)

/-- Definitional unfolding of `CongruentRectanglePair`. -/
theorem congruentRectanglePair_def
    (P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    CongruentRectanglePair P Q ↔
      (AreCongruentRectangles P.1 Q.1 ∧ AreCongruentRectangles P.2 Q.2) ∨
        (AreCongruentRectangles P.1 Q.2 ∧ AreCongruentRectangles P.2 Q.1) :=
  Iff.rfl

/-- Characterization of `CongruentRectanglePair`. -/
@[simp, grind =]
theorem congruentRectanglePair_iff
    {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    CongruentRectanglePair P Q ↔
      (AreCongruentRectangles P.1 Q.1 ∧ AreCongruentRectangles P.2 Q.2) ∨
        (AreCongruentRectangles P.1 Q.2 ∧ AreCongruentRectangles P.2 Q.1) :=
  Iff.rfl

/-- Reflexivity of `CongruentRectanglePair`. -/
theorem congruentRectanglePair_refl
    (P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    CongruentRectanglePair P P :=
  Or.inl ⟨areCongruentRectangles_refl P.1, areCongruentRectangles_refl P.2⟩

/-- Symmetry of `CongruentRectanglePair`. -/
theorem CongruentRectanglePair.symm
    {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : CongruentRectanglePair P Q) : CongruentRectanglePair Q P := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- Transitivity of `CongruentRectanglePair`. -/
theorem CongruentRectanglePair.trans
    {P Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hPQ : CongruentRectanglePair P Q) (hQR : CongruentRectanglePair Q R) :
    CongruentRectanglePair P R := by
  rcases hPQ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hQR with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact Or.inl ⟨h1.trans g1, h2.trans g2⟩
  · exact Or.inr ⟨h1.trans g1, h2.trans g2⟩
  · exact Or.inr ⟨h1.trans g2, h2.trans g1⟩
  · exact Or.inl ⟨h1.trans g2, h2.trans g1⟩

/-- First canonical pair of amicable lattice rectangles: `1 × 34` and `7 × 10`. -/
noncomputable def amicableRectPair1 :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (latticeRectangle 1 34, latticeRectangle 7 10)

/-- Definitional unfolding of `amicableRectPair1`. -/
theorem amicableRectPair1_def :
    amicableRectPair1 = (latticeRectangle 1 34, latticeRectangle 7 10) := rfl

/-- First component of `amicableRectPair1`. -/
@[simp, grind =]
theorem amicableRectPair1_fst : amicableRectPair1.1 = latticeRectangle 1 34 := rfl

/-- Second component of `amicableRectPair1`. -/
@[simp, grind =]
theorem amicableRectPair1_snd : amicableRectPair1.2 = latticeRectangle 7 10 := rfl

/-- Second canonical pair of amicable lattice rectangles: `1 × 38` and `6 × 13`. -/
noncomputable def amicableRectPair2 :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (latticeRectangle 1 38, latticeRectangle 6 13)

/-- Definitional unfolding of `amicableRectPair2`. -/
theorem amicableRectPair2_def :
    amicableRectPair2 = (latticeRectangle 1 38, latticeRectangle 6 13) := rfl

/-- First component of `amicableRectPair2`. -/
@[simp, grind =]
theorem amicableRectPair2_fst : amicableRectPair2.1 = latticeRectangle 1 38 := rfl

/-- Second component of `amicableRectPair2`. -/
@[simp, grind =]
theorem amicableRectPair2_snd : amicableRectPair2.2 = latticeRectangle 6 13 := rfl

/-- Third canonical pair of amicable lattice rectangles: `1 × 54` and `5 × 22`. -/
noncomputable def amicableRectPair3 :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (latticeRectangle 1 54, latticeRectangle 5 22)

/-- Definitional unfolding of `amicableRectPair3`. -/
theorem amicableRectPair3_def :
    amicableRectPair3 = (latticeRectangle 1 54, latticeRectangle 5 22) := rfl

/-- First component of `amicableRectPair3`. -/
@[simp, grind =]
theorem amicableRectPair3_fst : amicableRectPair3.1 = latticeRectangle 1 54 := rfl

/-- Second component of `amicableRectPair3`. -/
@[simp, grind =]
theorem amicableRectPair3_snd : amicableRectPair3.2 = latticeRectangle 5 22 := rfl

/-- Fourth canonical pair of amicable lattice rectangles: `2 × 10` and `4 × 6`. -/
noncomputable def amicableRectPair4 :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (latticeRectangle 2 10, latticeRectangle 4 6)

/-- Definitional unfolding of `amicableRectPair4`. -/
theorem amicableRectPair4_def :
    amicableRectPair4 = (latticeRectangle 2 10, latticeRectangle 4 6) := rfl

/-- First component of `amicableRectPair4`. -/
@[simp, grind =]
theorem amicableRectPair4_fst : amicableRectPair4.1 = latticeRectangle 2 10 := rfl

/-- Second component of `amicableRectPair4`. -/
@[simp, grind =]
theorem amicableRectPair4_snd : amicableRectPair4.2 = latticeRectangle 4 6 := rfl

/-- Fifth canonical pair of amicable lattice rectangles: `2 × 13` and `3 × 10`. -/
noncomputable def amicableRectPair5 :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (latticeRectangle 2 13, latticeRectangle 3 10)

/-- Definitional unfolding of `amicableRectPair5`. -/
theorem amicableRectPair5_def :
    amicableRectPair5 = (latticeRectangle 2 13, latticeRectangle 3 10) := rfl

/-- First component of `amicableRectPair5`. -/
@[simp, grind =]
theorem amicableRectPair5_fst : amicableRectPair5.1 = latticeRectangle 2 13 := rfl

/-- Second component of `amicableRectPair5`. -/
@[simp, grind =]
theorem amicableRectPair5_snd : amicableRectPair5.2 = latticeRectangle 3 10 := rfl

private lemma not_areCongruentRectangles_latticeRectangle {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hne1 : ¬ (a = c ∧ b = d)) (hne2 : ¬ (a = d ∧ b = c)) :
    ¬ AreCongruentRectangles (latticeRectangle a b) (latticeRectangle c d) := by
  have hr1 : IsRectangle (latticeRectangle a b) := (isLatticeRectangle_latticeRectangle ha hb).1
  have hr2 : IsRectangle (latticeRectangle c d) := (isLatticeRectangle_latticeRectangle hc hd).1
  rw [areCongruentRectangles_iff_side_multiset hr1 hr2,
    rectangleSideMultiset_latticeRectangle, rectangleSideMultiset_latticeRectangle]
  intro h
  have hmem : (a : ℝ) ∈ (↑[(c : ℝ), (d : ℝ)] : Multiset ℝ) :=
    h ▸ (by simp only [Multiset.mem_coe, List.mem_cons, true_or] :
      (a : ℝ) ∈ (↑[(a : ℝ), (b : ℝ)] : Multiset ℝ))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hac | had
  · rw [hac] at h
    change (c : ℝ) ::ₘ ↑[(b : ℝ)] = (c : ℝ) ::ₘ ↑[(d : ℝ)] at h
    have hbd : (b : ℝ) = d := Multiset.singleton_inj.mp ((Multiset.cons_inj_right (c : ℝ)).mp h)
    exact hne1 ⟨Nat.cast_injective hac, Nat.cast_injective hbd⟩
  · have hswap : (↑[(c : ℝ), (d : ℝ)] : Multiset ℝ) = ↑[(d : ℝ), (c : ℝ)] :=
      Multiset.coe_eq_coe.mpr (List.Perm.swap (d : ℝ) (c : ℝ) [])
    have h' : (↑[(a : ℝ), (b : ℝ)] : Multiset ℝ) = ↑[(d : ℝ), (c : ℝ)] := h.trans hswap
    rw [had] at h'
    change (d : ℝ) ::ₘ ↑[(b : ℝ)] = (d : ℝ) ::ₘ ↑[(c : ℝ)] at h'
    have hbc : (b : ℝ) = c := Multiset.singleton_inj.mp ((Multiset.cons_inj_right (d : ℝ)).mp h')
    exact hne2 ⟨Nat.cast_injective had, Nat.cast_injective hbc⟩

private lemma isLattice_and_amicable_latticeRectangle {a b x y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (h1 : a * b = 2 * (x + y)) (h2 : x * y = 2 * (a + b))
    (hne1 : ¬ (a = x ∧ b = y)) (hne2 : ¬ (a = y ∧ b = x)) :
    IsLatticeRectangle (latticeRectangle a b) ∧
      IsLatticeRectangle (latticeRectangle x y) ∧
      AreAmicableRectangles (latticeRectangle a b) (latticeRectangle x y) := by
  refine ⟨isLatticeRectangle_latticeRectangle ha hb, isLatticeRectangle_latticeRectangle hx hy, ?_⟩
  rw [areAmicableRectangles_iff, polygonArea_latticeRectangle ha hb,
    polygonArea_latticeRectangle hx hy, perimeter_latticeRectangle a b,
    perimeter_latticeRectangle x y]
  exact ⟨not_areCongruentRectangles_latticeRectangle ha hb hx hy hne1 hne2,
    by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- All five canonical pairs `amicableRectPair1` through `amicableRectPair5` consist of lattice
rectangles and satisfy `AreAmicableRectangles`. -/
theorem amicableRectPairs_areLattice_and_amicable :
    (IsLatticeRectangle amicableRectPair1.1 ∧ IsLatticeRectangle amicableRectPair1.2 ∧
      AreAmicableRectangles amicableRectPair1.1 amicableRectPair1.2) ∧
    (IsLatticeRectangle amicableRectPair2.1 ∧ IsLatticeRectangle amicableRectPair2.2 ∧
      AreAmicableRectangles amicableRectPair2.1 amicableRectPair2.2) ∧
    (IsLatticeRectangle amicableRectPair3.1 ∧ IsLatticeRectangle amicableRectPair3.2 ∧
      AreAmicableRectangles amicableRectPair3.1 amicableRectPair3.2) ∧
    (IsLatticeRectangle amicableRectPair4.1 ∧ IsLatticeRectangle amicableRectPair4.2 ∧
      AreAmicableRectangles amicableRectPair4.1 amicableRectPair4.2) ∧
    (IsLatticeRectangle amicableRectPair5.1 ∧ IsLatticeRectangle amicableRectPair5.2 ∧
      AreAmicableRectangles amicableRectPair5.1 amicableRectPair5.2) := by
  simp only [amicableRectPair1_fst, amicableRectPair1_snd, amicableRectPair2_fst,
    amicableRectPair2_snd, amicableRectPair3_fst, amicableRectPair3_snd, amicableRectPair4_fst,
    amicableRectPair4_snd, amicableRectPair5_fst, amicableRectPair5_snd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isLattice_and_amicable_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact isLattice_and_amicable_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact isLattice_and_amicable_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact isLattice_and_amicable_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact isLattice_and_amicable_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)

private lemma not_congruentRectanglePair_of_fst_ne
    {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h1 : ¬ AreCongruentRectangles P.1 Q.1) (h2 : ¬ AreCongruentRectangles P.1 Q.2) :
    ¬ CongruentRectanglePair P Q := by
  rintro (⟨hpq, _⟩ | ⟨hpq, _⟩)
  · exact h1 hpq
  · exact h2 hpq

/-- The five canonical pairs `amicableRectPair1` through `amicableRectPair5` are pairwise
non-congruent under `CongruentRectanglePair`. -/
theorem amicableRectPairs_pairwise_not_congruent :
    ¬ CongruentRectanglePair amicableRectPair1 amicableRectPair2 ∧
    ¬ CongruentRectanglePair amicableRectPair1 amicableRectPair3 ∧
    ¬ CongruentRectanglePair amicableRectPair1 amicableRectPair4 ∧
    ¬ CongruentRectanglePair amicableRectPair1 amicableRectPair5 ∧
    ¬ CongruentRectanglePair amicableRectPair2 amicableRectPair3 ∧
    ¬ CongruentRectanglePair amicableRectPair2 amicableRectPair4 ∧
    ¬ CongruentRectanglePair amicableRectPair2 amicableRectPair5 ∧
    ¬ CongruentRectanglePair amicableRectPair3 amicableRectPair4 ∧
    ¬ CongruentRectanglePair amicableRectPair3 amicableRectPair5 ∧
    ¬ CongruentRectanglePair amicableRectPair4 amicableRectPair5 := by
  rw [amicableRectPair1_def, amicableRectPair2_def, amicableRectPair3_def,
    amicableRectPair4_def, amicableRectPair5_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    (refine not_congruentRectanglePair_of_fst_ne ?_ ?_
     · exact not_areCongruentRectangles_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
         (by norm_num) (by omega) (by omega)
     · exact not_areCongruentRectangles_latticeRectangle (by norm_num) (by norm_num) (by norm_num)
         (by norm_num) (by omega) (by omega))

private lemma areCongruentRectangles_of_side_multiset_eq
    {R : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hR : IsRectangle R)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hm : rectangleSideMultiset R = ↑[(u : ℝ), (v : ℝ)]) :
    AreCongruentRectangles R (latticeRectangle u v) :=
  (areCongruentRectangles_iff_side_multiset hR (isLatticeRectangle_latticeRectangle hu hv).1).mpr
    (hm.trans (rectangleSideMultiset_latticeRectangle u v).symm)

/-- Every pair of amicable lattice rectangles in $\mathbb{R}^2$ is congruent as an unordered pair
to one of the five canonical pairs `amicableRectPair1` through `amicableRectPair5`. -/
theorem amicable_lattice_rectangles_unique
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hL₁ : IsLatticeRectangle R₁) (hL₂ : IsLatticeRectangle R₂)
    (ham : AreAmicableRectangles R₁ R₂) :
    CongruentRectanglePair (R₁, R₂) amicableRectPair1 ∨
      CongruentRectanglePair (R₁, R₂) amicableRectPair2 ∨
      CongruentRectanglePair (R₁, R₂) amicableRectPair3 ∨
      CongruentRectanglePair (R₁, R₂) amicableRectPair4 ∨
      CongruentRectanglePair (R₁, R₂) amicableRectPair5 := by
  obtain ⟨a, b, x, y, ha, hb, hx, hy, hab, hxy, hm₁, hm₂, h1, h2, hne⟩ :=
    exists_sorted_nat_sides_of_amicable_lattice_rectangles hL₁ hL₂ ham
  have hc₁ : AreCongruentRectangles R₁ (latticeRectangle a b) :=
    areCongruentRectangles_of_side_multiset_eq hL₁.1 ha hb hm₁
  have hc₂ : AreCongruentRectangles R₂ (latticeRectangle x y) :=
    areCongruentRectangles_of_side_multiset_eq hL₂.1 hx hy hm₂
  rcases nat_amicable_rectangles_unique ha hab hx hxy h1 h2 hne with
    (h | h | h | h | h) | (h | h | h | h | h)
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl (Or.inl ⟨hc₁, hc₂⟩)
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl (Or.inl ⟨hc₁, hc₂⟩))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hc₁, hc₂⟩)))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hc₁, hc₂⟩))))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc₁, hc₂⟩))))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inl (Or.inr ⟨hc₁, hc₂⟩)
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl (Or.inr ⟨hc₁, hc₂⟩))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hc₁, hc₂⟩)))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hc₁, hc₂⟩))))
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc₁, hc₂⟩))))

private lemma polygonArea_and_perimeter_eq_of_congruent
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h₁ : IsRectangle R₁) (h₂ : IsRectangle R₂)
    (hc : AreCongruentRectangles R₁ R₂) :
    polygonArea R₁ = polygonArea R₂ ∧ R₁.perimeter = R₂.perimeter := by
  have hm := (areCongruentRectangles_iff_side_multiset h₁ h₂).mp hc
  rw [rectangleSideMultiset_def, rectangleSideMultiset_def] at hm
  have hprod : R₁.edgeLength 0 * R₁.edgeLength 1 = R₂.edgeLength 0 * R₂.edgeLength 1 := by
    have := congrArg Multiset.prod hm
    simpa [mul_assoc] using this
  have hsum : R₁.edgeLength 0 + R₁.edgeLength 1 = R₂.edgeLength 0 + R₂.edgeLength 1 := by
    have := congrArg Multiset.sum hm
    simpa [add_assoc] using this
  rw [h₁.polygonArea_eq, h₂.polygonArea_eq, h₁.perimeter_eq, h₂.perimeter_eq, hprod, hsum]
  exact ⟨rfl, rfl⟩

private lemma areAmicableRectangles_of_congruent_ordered
    {R₁ R₂ Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hR₁ : IsRectangle R₁) (hR₂ : IsRectangle R₂)
    (hQ₁ : IsRectangle Q₁) (hQ₂ : IsRectangle Q₂)
    (hc₁ : AreCongruentRectangles R₁ Q₁) (hc₂ : AreCongruentRectangles R₂ Q₂)
    (ham : AreAmicableRectangles Q₁ Q₂) :
    AreAmicableRectangles R₁ R₂ := by
  obtain ⟨hneq, harea1, harea2⟩ := areAmicableRectangles_iff.mp ham
  obtain ⟨ha1, hp1⟩ := polygonArea_and_perimeter_eq_of_congruent hR₁ hQ₁ hc₁
  obtain ⟨ha2, hp2⟩ := polygonArea_and_perimeter_eq_of_congruent hR₂ hQ₂ hc₂
  refine areAmicableRectangles_iff.mpr ⟨fun h ↦ hneq (hc₁.symm.trans (h.trans hc₂)), ?_, ?_⟩
  · rw [ha1, harea1, hp2]
  · rw [ha2, harea2, hp1]

private lemma areAmicableRectangles_of_congruentPair
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) 4 × Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hR₁ : IsRectangle R₁) (hR₂ : IsRectangle R₂)
    (hP₁ : IsRectangle P.1) (hP₂ : IsRectangle P.2)
    (hcong : CongruentRectanglePair (R₁, R₂) P)
    (ham : AreAmicableRectangles P.1 P.2) :
    AreAmicableRectangles R₁ R₂ := by
  rcases hcong with ⟨hc₁, hc₂⟩ | ⟨hc₁, hc₂⟩
  · exact areAmicableRectangles_of_congruent_ordered hR₁ hR₂ hP₁ hP₂ hc₁ hc₂ ham
  · exact areAmicableRectangles_of_congruent_ordered hR₁ hR₂ hP₂ hP₁ hc₁ hc₂ ham.symm

/-- Two lattice rectangles in $\mathbb{R}^2$ are amicable if and only if they are congruent as an
unordered pair to one of the five canonical pairs `amicableRectPair1` through `amicableRectPair5`.
-/
theorem amicable_lattice_rectangles_iff
    {R₁ R₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hL₁ : IsLatticeRectangle R₁) (hL₂ : IsLatticeRectangle R₂) :
    AreAmicableRectangles R₁ R₂ ↔
      CongruentRectanglePair (R₁, R₂) amicableRectPair1 ∨
        CongruentRectanglePair (R₁, R₂) amicableRectPair2 ∨
        CongruentRectanglePair (R₁, R₂) amicableRectPair3 ∨
        CongruentRectanglePair (R₁, R₂) amicableRectPair4 ∨
        CongruentRectanglePair (R₁, R₂) amicableRectPair5 := by
  refine ⟨amicable_lattice_rectangles_unique hL₁ hL₂, fun h ↦ ?_⟩
  obtain ⟨⟨h1a, h1b, h1m⟩, ⟨h2a, h2b, h2m⟩, ⟨h3a, h3b, h3m⟩, ⟨h4a, h4b, h4m⟩, ⟨h5a, h5b, h5m⟩⟩ :=
    amicableRectPairs_areLattice_and_amicable
  rcases h with h | h | h | h | h
  · exact areAmicableRectangles_of_congruentPair hL₁.1 hL₂.1 h1a.1 h1b.1 h h1m
  · exact areAmicableRectangles_of_congruentPair hL₁.1 hL₂.1 h2a.1 h2b.1 h h2m
  · exact areAmicableRectangles_of_congruentPair hL₁.1 hL₂.1 h3a.1 h3b.1 h h3m
  · exact areAmicableRectangles_of_congruentPair hL₁.1 hL₂.1 h4a.1 h4b.1 h h4m
  · exact areAmicableRectangles_of_congruentPair hL₁.1 hL₂.1 h5a.1 h5b.1 h h5m

end Classification

end Papers.arxiv_2503_20458
