module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaiya Malik, Reyan Ahmed, Md. Manzurul
   Hasan, "Online Facility Assignments on Polygons", arXiv:2504.04556,
   https://arxiv.org/abs/2504.04556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import Papers.arxiv_2504_04556.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Facility Assignment on an Equilateral Triangle (Section 3)

This module formalizes Section 3 (*Facility assignment on a Triangle*, `main.tex:108-436`) of
*Online Facility Assignments on Polygons* (`arXiv:2504.04556`), covering both the Euclidean
metric on the boundary of an equilateral triangle in `EuclideanSpace ℝ (Fin 2)` (reusing
`PaperLib.Geometry.Euclidean.EquilateralTriangle` and `Mathlib.Geometry.Polygon.Basic`) and
the intrinsic perimeter metric on `AddCircle (3 * S)`.

## Main definitions

- `Papers.arxiv_2504_04556.triangleInstance`: facility instance on the vertices and boundary
  of any `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
- `Papers.arxiv_2504_04556.equilateralTriangleInstance`: canonical equilateral triangle
  instance of side length `S > 0` and uniform capacity `cap` (default `2`).
- `Papers.arxiv_2504_04556.equilateralTrianglePerimeterInstance`: perimeter-metric equilateral
  triangle instance on `AddCircle (3 * S)`.

## Main results

- `Papers.arxiv_2504_04556.lemma1_triangle_opt_lower_bound_false` and
  `Papers.arxiv_2504_04556.lemma1_triangle_opt_lower_bound_false_strict_interior`: formal
  disproofs of Lemma 1 (`main.tex:168-174`), showing that the universal optimal-cost lower bound
  `Cost_OPT(I) ≥ (n / 3) * (S / 2)` fails even for distinct customers strictly in open edge
  interiors.
- `Papers.arxiv_2504_04556.theorem1_triangle_lower_bound` and
  `Papers.arxiv_2504_04556.theorem1_triangle_lower_bound_strict`: Theorem 1 (`main.tex:184-187`),
  establishing a competitive ratio lower bound of `5` (both exact and tie-breaking-independent).
- `Papers.arxiv_2504_04556.equidistant_three_greedy_le_five_mul_opt` and
  `Papers.arxiv_2504_04556.theorem2_triangle_upper_bound`: Theorem 2 (`main.tex:249-254`),
  proving that the greedy algorithm is `5`-competitive on any equilateral triangle for any
  uniform capacity `cap`.
- `Papers.arxiv_2504_04556.triangle_competitive_ratio_eq_five`: matching lower and upper
  bounds showing the exact competitive ratio is `5`.
- `Papers.arxiv_2504_04556.edgePath_mem_boundary`,
  `Papers.arxiv_2504_04556.vertex_mem_boundary`, and
  `Papers.arxiv_2504_04556.midpoint_edge_mem_boundary`: polygon boundary membership lemmas
  shared across the polygonal sections (`Triangle`, `Rectangle`, `RegularPolygon`).
-/

public section

namespace Papers.arxiv_2504_04556

open EuclideanGeometry

/-! ### Geometric Instances for Equilateral Triangles -/

/-- Online facility assignment instance placing `3` facilities of uniform capacity `cap` at the
vertices of a planar triangle `T`, with customers arriving on `(T.toPolygon).boundary ℝ`. -/
noncomputable def triangleInstance (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (cap : ℕ) : FacilityInstance (EuclideanSpace ℝ (Fin 2)) 3 where
  pos := T.points
  cap := fun _ ↦ cap
  domain := (T.toPolygon).boundary ℝ

/-- Canonical equilateral triangle OFA instance of side length `S > 0` and uniform capacity `cap`
(in Section 3 of `arXiv:2504.04556`, `cap = 2`). -/
noncomputable def equilateralTriangleInstance (S : ℝ) (hS : 0 < S) (cap : ℕ := 2) :
    FacilityInstance (EuclideanSpace ℝ (Fin 2)) 3 :=
  triangleInstance (modelEquilateralTriangle S hS) cap

/-- Perimeter-metric equilateral triangle OFA instance on `AddCircle (3 * S)` with `3` equally
spaced vertex facilities of uniform capacity `cap`. -/
noncomputable def equilateralTrianglePerimeterInstance (S : ℝ) (cap : ℕ := 2) :
    FacilityInstance (AddCircle (3 * S)) 3 where
  pos := fun f ↦ (((f.1 : ℝ) * S : ℝ) : AddCircle (3 * S))
  cap := fun _ ↦ cap
  domain := Set.univ

/-- Any point along edge `i` at parameter `t ∈ [0, 1]` lies in `poly.boundary ℝ`. -/
theorem edgePath_mem_boundary {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    poly.edgePath ℝ i t ∈ poly.boundary ℝ :=
  Set.mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩

/-- Every vertex of a polygon lies on its boundary. -/
theorem vertex_mem_boundary {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    poly i ∈ poly.boundary ℝ := by
  have h := edgePath_mem_boundary poly i (t := 0) ⟨le_rfl, zero_le_one⟩
  simpa [Polygon.edgePath] using h

/-- The midpoint of any polygon edge lies on the polygon boundary. -/
theorem midpoint_edge_mem_boundary {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) :
    midpoint ℝ (poly i) (poly (finRotate n i)) ∈ poly.boundary ℝ := by
  have h := edgePath_mem_boundary poly i (t := (2 : ℝ)⁻¹) ⟨by positivity, by norm_num⟩
  simpa [Polygon.edgePath, lineMap_inv_two] using h

/-! ### Theorem 2: General 5-Competitiveness for Three Equidistant Facilities -/

/-- General upper bound for three equidistant facilities in any pseudometric space: if three
facilities have uniform capacity `l` and equal pairwise distance `S`, then any greedy online
assignment has cost at most `5` times any feasible offline assignment. -/
theorem equidistant_three_greedy_le_five_mul_opt {M : Type*} [PseudoMetricSpace M]
    {inst : FacilityInstance M 3} {l m : ℕ} {S : ℝ}
    (hcap : ∀ f : Fin 3, inst.cap f = l)
    (hdist : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → dist (inst.pos f₁) (inst.pos f₂) = S)
    {cust : Fin m → M} {g o : Fin m → Fin 3}
    (hg : IsGreedyAssignment inst cust g) (ho : IsFeasibleAssignment inst o) :
    assignmentCost inst cust g ≤ 5 * assignmentCost inst cust o := by
  classical
  have hS_nonneg : 0 ≤ S := by
    rw [← hdist 0 1 (by decide)]
    exact dist_nonneg
  let fullSet (f : Fin 3) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m ↦ l ≤ loadBefore g i f)
  let t (f : Fin 3) : ℕ :=
    if h : (fullSet f).Nonempty then ((fullSet f).min' h).1 else m
  have havail_of_lt : ∀ (f : Fin 3) (i : Fin m), i.1 < t f → IsAvailableBefore inst g i f := by
    intro f i hi
    rw [isAvailableBefore_iff, hcap f]
    by_contra hnot
    push Not at hnot
    have hi_mem : i ∈ fullSet f := by simp [fullSet, hnot]
    have hne : (fullSet f).Nonempty := ⟨i, hi_mem⟩
    have hmin_le : (fullSet f).min' hne ≤ i := Finset.min'_le _ _ hi_mem
    have ht_eq : t f = ((fullSet f).min' hne).1 := by simp [t, hne]
    rw [ht_eq] at hi
    exact not_le.mpr hi hmin_le
  have hfull_of_ge : ∀ (f : Fin 3) (i : Fin m), t f ≤ i.1 → g i ≠ f := by
    intro f i hi hEq
    have htm : t f < m := lt_of_le_of_lt hi i.2
    have hne : (fullSet f).Nonempty := by
      by_contra hempty
      have : t f = m := by simp [t, hempty]
      omega
    let i₀ : Fin m := (fullSet f).min' hne
    have hi₀_mem : i₀ ∈ fullSet f := Finset.min'_mem _ hne
    have hi₀_le : i₀ ≤ i := by
      change i₀.1 ≤ i.1
      have : t f = i₀.1 := by simp [t, hne, i₀]
      omega
    have hle : l ≤ loadBefore g i f :=
      le_trans (by simpa [fullSet] using hi₀_mem) (loadBefore_mono g f hi₀_le)
    have havail := isAvailableBefore_self hg.feasible i
    rw [hEq, isAvailableBefore_iff, hcap f] at havail
    omega
  have hcard_before_t : ∀ (f : Fin 3), t f < m →
      (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f ∧ g j = f)).card = l := by
    intro f htm
    have hne : (fullSet f).Nonempty := by
      by_contra hempty
      have : t f = m := by simp [t, hempty]
      omega
    let i₀ : Fin m := (fullSet f).min' hne
    have ht_eq : t f = i₀.1 := by simp [t, hne, i₀]
    have hi₀_mem : i₀ ∈ fullSet f := Finset.min'_mem _ hne
    have hge : l ≤ loadBefore g i₀ f := by simpa [fullSet] using hi₀_mem
    have hle : loadBefore g i₀ f ≤ l :=
      le_trans (loadBefore_le_facilityLoad g i₀ f) (by simpa [hcap f] using hg.feasible.load_le f)
    have hEq : loadBefore g i₀ f = l := le_antisymm hle hge
    rw [loadBefore_eq_card] at hEq
    rw [ht_eq]
    exact hEq
  -- Order the 3 facilities by their fill times `t f₀ ≤ t f₁ ≤ t f₂`.
  have hex_ord : ∃ f₀ f₁ f₂ : Fin 3, f₀ ≠ f₁ ∧ f₀ ≠ f₂ ∧ f₁ ≠ f₂ ∧
      t f₀ ≤ t f₁ ∧ t f₁ ≤ t f₂ := by
    rcases le_total (t 0) (t 1) with h01 | h10
    · rcases le_total (t 1) (t 2) with h12 | h21
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
      · rcases le_total (t 0) (t 2) with h02 | h20
        · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
    · rcases le_total (t 0) (t 2) with h02 | h20
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
      · rcases le_total (t 1) (t 2) with h12 | h21
        · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩
  rcases hex_ord with ⟨f₀, f₁, f₂, h01, h02, h12, ht01, ht12⟩
  have hcover3 : ∀ f : Fin 3, f = f₀ ∨ f = f₁ ∨ f = f₂ := by
    intro f
    fin_cases f₀ <;> fin_cases f₁ <;> fin_cases f₂ <;> fin_cases f <;> simp_all
  let P₂ : Finset (Fin m) := Finset.univ.filter (fun i ↦ t f₀ ≤ i.1 ∧ i.1 < t f₁ ∧ o i = f₀)
  let P₃ : Finset (Fin m) := Finset.univ.filter (fun i ↦ t f₁ ≤ i.1 ∧ o i = f₀)
  let Q₃ : Finset (Fin m) := Finset.univ.filter (fun i ↦ t f₁ ≤ i.1 ∧ o i = f₁)
  let A₁ : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.1 < t f₀ ∧ g i = f₀ ∧ o i ≠ f₀)
  let B₁ : Finset (Fin m) := Finset.univ.filter (fun i ↦ i.1 < t f₀ ∧ g i = f₁ ∧ o i ≠ f₁)
  let B₂ : Finset (Fin m) :=
    Finset.univ.filter (fun i ↦ t f₀ ≤ i.1 ∧ i.1 < t f₁ ∧ g i = f₁ ∧ o i = f₂)
  let B₃ : Finset (Fin m) :=
    Finset.univ.filter (fun i ↦ t f₀ ≤ i.1 ∧ i.1 < t f₁ ∧ g i = f₁ ∧ o i = f₀)
  -- Step 1: Cardinality bound `P₂.card + P₃.card ≤ A₁.card`.
  have hP_le_A : P₂.card + P₃.card ≤ A₁.card := by
    by_cases hne : (P₂ ∪ P₃).Nonempty
    · rcases hne with ⟨i, hi⟩
      have htm : t f₀ < m := by
        simp only [Finset.mem_union, P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> omega
      have hgl : (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀)).card = l :=
        hcard_before_t f₀ htm
      have hol : (Finset.univ.filter (fun j : Fin m ↦ o j = f₀)).card ≤ l := by
        rw [← facilityLoad_eq_card]
        simpa [hcap f₀] using ho.load_le f₀
      have hsplit_o :
          (Finset.univ.filter (fun j : Fin m ↦ o j = f₀)).card =
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ o j = f₀)).card +
            (P₂.card + P₃.card) := by
        have hdisjP : Disjoint P₂ P₃ := by
          rw [Finset.disjoint_left]
          intro j hj2 hj3
          simp only [P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and] at hj2 hj3
          omega
        have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ o j = f₀))
            (P₂ ∪ P₃) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_union, P₂, P₃, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj1 hj2
          rcases hj2 with ⟨hge, _, _⟩ | ⟨hge, _⟩ <;> omega
        have hunion :
            Finset.univ.filter (fun j : Fin m ↦ o j = f₀) =
              Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ o j = f₀) ∪ (P₂ ∪ P₃) := by
          ext j
          simp only [Finset.mem_union, P₂, P₃, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hoj
            by_cases hlt0 : j.1 < t f₀
            · exact Or.inl ⟨hlt0, hoj⟩
            · by_cases hlt1 : j.1 < t f₁
              · exact Or.inr (Or.inl ⟨by omega, hlt1, hoj⟩)
              · exact Or.inr (Or.inr ⟨by omega, hoj⟩)
          · rintro (⟨_, hoj⟩ | ⟨_, _, hoj⟩ | ⟨_, hoj⟩) <;> exact hoj
        rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisjP]
      have hsplit_g :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀)).card =
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀ ∧ o j = f₀)).card +
            A₁.card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀ ∧ o j = f₀)) A₁ := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact hj2.2.2 hj1.2.2
        have hunion :
            Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀) =
              Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀ ∧ o j = f₀) ∪ A₁ := by
          ext j
          simp only [Finset.mem_union, A₁, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsub :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ g j = f₀ ∧ o j = f₀)).card ≤
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₀ ∧ o j = f₀)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, hj.2.2⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
      simp [hne.1, hne.2]
  -- Step 2: Cardinality bound `Q₃.card ≤ B₁.card + B₂.card + P₂.card`.
  have hQ_le_B : Q₃.card ≤ B₁.card + B₂.card + P₂.card := by
    by_cases hne : Q₃.Nonempty
    · rcases hne with ⟨i, hi⟩
      have htm : t f₁ < m := by
        simp only [Q₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      have hgl : (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁)).card = l :=
        hcard_before_t f₁ htm
      have hol : (Finset.univ.filter (fun j : Fin m ↦ o j = f₁)).card ≤ l := by
        rw [← facilityLoad_eq_card]
        simpa [hcap f₁] using ho.load_le f₁
      have hsplit_o :
          (Finset.univ.filter (fun j : Fin m ↦ o j = f₁)).card =
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ o j = f₁)).card + Q₃.card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ o j = f₁)) Q₃ := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Q₃, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        have hunion :
            Finset.univ.filter (fun j : Fin m ↦ o j = f₁) =
              Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ o j = f₁) ∪ Q₃ := by
          ext j
          simp only [Finset.mem_union, Q₃, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hoj
            by_cases hlt1 : j.1 < t f₁
            · exact Or.inl ⟨hlt1, hoj⟩
            · exact Or.inr ⟨by omega, hoj⟩
          · rintro (⟨_, hoj⟩ | ⟨_, hoj⟩) <;> exact hoj
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsplit_g :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁)).card =
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j = f₁)).card +
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j ≠ f₁)).card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j = f₁))
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j ≠ f₁)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact hj2.2.2 hj1.2.2
        have hunion :
            Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁) =
              Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j = f₁) ∪
              Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j ≠ f₁) := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsub :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j = f₁)).card ≤
            (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ o j = f₁)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, hj.2.2⟩
      have hB_cover :
          Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j ≠ f₁) ⊆
            B₁ ∪ B₂ ∪ B₃ := by
        intro j hj
        simp only [Finset.mem_union, B₁, B₂, B₃, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj ⊢
        by_cases hlt0 : j.1 < t f₀
        · exact Or.inl (Or.inl ⟨hlt0, hj.2.1, hj.2.2⟩)
        · rcases hcover3 (o j) with ho0 | ho1 | ho2
          · exact Or.inr ⟨by omega, hj.1, hj.2.1, ho0⟩
          · exact absurd ho1 hj.2.2
          · exact Or.inl (Or.inr ⟨by omega, hj.1, hj.2.1, ho2⟩)
      have hB3_le_P2 : B₃.card ≤ P₂.card := by
        apply Finset.card_le_card
        intro j hj
        simp only [B₃, P₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1, hj.2.1, hj.2.2.2⟩
      have hcard_B :
          (Finset.univ.filter (fun j : Fin m ↦ j.1 < t f₁ ∧ g j = f₁ ∧ o j ≠ f₁)).card ≤
            B₁.card + B₂.card + B₃.card :=
        le_trans (Finset.card_le_card hB_cover)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  -- Step 3: Charging set `C := A₁ ∪ B₁ ∪ B₂` is pairwise disjoint with `S ≤ 2 * d(c_i, o_i)`.
  have hdisj_AB1 : Disjoint A₁ B₁ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [A₁, B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact h01 (hj1.2.1.symm.trans hj2.2.1)
  have hdisj_AB2 : Disjoint (A₁ ∪ B₁) B₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, A₁, B₁, B₂, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj1 hj2
    rcases hj1 with ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩ <;> omega
  let C : Finset (Fin m) := A₁ ∪ B₁ ∪ B₂
  have hC_card : C.card = A₁.card + B₁.card + B₂.card := by
    simp only [C, Finset.card_union_of_disjoint hdisj_AB2, Finset.card_union_of_disjoint hdisj_AB1]
  have hC_charge : ∀ i ∈ C, S ≤ 2 * dist (cust i) (inst.pos (o i)) := by
    intro i hi
    simp only [C, Finset.mem_union, A₁, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with (⟨hlt0, hg0, ho0⟩ | ⟨hlt0, hg1, ho1⟩) | ⟨_, hlt1, hg1, ho2⟩
    · have ho_avail : IsAvailableBefore inst g i (o i) := by
        apply havail_of_lt
        rcases hcover3 (o i) with h | h | h <;> rw [h] <;> omega
      have hle := hg.dist_le i (o i) ho_avail
      have hne : g i ≠ o i := by rw [hg0]; exact Ne.symm ho0
      have htri := dist_triangle_left (inst.pos (g i)) (inst.pos (o i)) (cust i)
      rw [hdist (g i) (o i) hne] at htri
      linarith
    · have ho_avail : IsAvailableBefore inst g i (o i) := by
        apply havail_of_lt
        rcases hcover3 (o i) with h | h | h <;> rw [h] <;> omega
      have hle := hg.dist_le i (o i) ho_avail
      have hne : g i ≠ o i := by rw [hg1]; exact Ne.symm ho1
      have htri := dist_triangle_left (inst.pos (g i)) (inst.pos (o i)) (cust i)
      rw [hdist (g i) (o i) hne] at htri
      linarith
    · have ho_avail : IsAvailableBefore inst g i (o i) := by
        apply havail_of_lt; rw [ho2]; omega
      have hle := hg.dist_le i (o i) ho_avail
      have hne : g i ≠ o i := by rw [hg1, ho2]; exact h12
      have htri := dist_triangle_left (inst.pos (g i)) (inst.pos (o i)) (cust i)
      rw [hdist (g i) (o i) hne] at htri
      linarith
  have hC_sum : (C.card : ℝ) * S ≤ 2 * assignmentCost inst cust o := by
    have h1 : (C.card : ℝ) * S = ∑ _i ∈ C, S := by simp
    have h2 : ∑ _i ∈ C, S ≤ ∑ i ∈ C, (2 * dist (cust i) (inst.pos (o i))) :=
      Finset.sum_le_sum (fun i hi ↦ hC_charge i hi)
    have h3 : ∑ i ∈ C, (2 * dist (cust i) (inst.pos (o i))) =
        2 * ∑ i ∈ C, dist (cust i) (inst.pos (o i)) := (Finset.mul_sum _ _ _).symm
    have h4 : ∑ i ∈ C, dist (cust i) (inst.pos (o i)) ≤ assignmentCost inst cust o := by
      rw [assignmentCost_eq_sum]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ dist_nonneg)
    linarith
  -- Step 4: Pointwise excess bound `d(c_i, g_i) ≤ d(c_i, o_i) + S * 1_{i ∈ P₂ ∪ P₃ ∪ Q₃}`.
  let E : Finset (Fin m) := P₂ ∪ P₃ ∪ Q₃
  have hE_card : E.card ≤ P₂.card + P₃.card + Q₃.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hpt : ∀ i : Fin m,
      dist (cust i) (inst.pos (g i)) ≤
        dist (cust i) (inst.pos (o i)) + if i ∈ E then S else 0 := by
    intro i
    by_cases hlt0 : i.1 < t f₀
    · have ho_avail : IsAvailableBefore inst g i (o i) := by
        apply havail_of_lt
        rcases hcover3 (o i) with h | h | h <;> rw [h] <;> omega
      have hle := hg.dist_le i (o i) ho_avail
      split_ifs <;> linarith
    · by_cases hlt1 : i.1 < t f₁
      · rcases hcover3 (o i) with ho0 | ho1 | ho2
        · have hiE : i ∈ E := by
            simp only [E, Finset.mem_union, P₂, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (Or.inl ⟨by omega, hlt1, ho0⟩)
          simp only [hiE, ↓reduceIte]
          have hne : g i ≠ o i := by
            rw [ho0]; exact hfull_of_ge f₀ i (by omega)
          have htri := dist_triangle (cust i) (inst.pos (o i)) (inst.pos (g i))
          rw [hdist (o i) (g i) hne.symm] at htri
          exact htri
        · have ho_avail : IsAvailableBefore inst g i (o i) := by
            apply havail_of_lt; rw [ho1]; omega
          have hle := hg.dist_le i (o i) ho_avail
          split_ifs <;> linarith
        · have ho_avail : IsAvailableBefore inst g i (o i) := by
            apply havail_of_lt; rw [ho2]; omega
          have hle := hg.dist_le i (o i) ho_avail
          split_ifs <;> linarith
      · have hne0 : g i ≠ f₀ := hfull_of_ge f₀ i (by omega)
        have hne1 : g i ≠ f₁ := hfull_of_ge f₁ i (by omega)
        have hg2 : g i = f₂ := by
          rcases hcover3 (g i) with h | h | h
          · exact absurd h hne0
          · exact absurd h hne1
          · exact h
        rcases hcover3 (o i) with ho0 | ho1 | ho2
        · have hiE : i ∈ E := by
            simp only [E, Finset.mem_union, P₃, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (Or.inr ⟨by omega, ho0⟩)
          simp only [hiE, ↓reduceIte]
          have htri := dist_triangle (cust i) (inst.pos (o i)) (inst.pos (g i))
          rw [ho0, hg2, hdist f₀ f₂ h02] at htri
          simpa [ho0, hg2] using htri
        · have hiE : i ∈ E := by
            simp only [E, Finset.mem_union, Q₃, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr ⟨by omega, ho1⟩
          simp only [hiE, ↓reduceIte]
          have htri := dist_triangle (cust i) (inst.pos (o i)) (inst.pos (g i))
          rw [ho1, hg2, hdist f₁ f₂ h12] at htri
          simpa [ho1, hg2] using htri
        · rw [hg2, ho2]
          split_ifs <;> linarith
  -- Step 5: Sum over `i : Fin m` and combine the cardinality and charging bounds.
  have hsum_pt : assignmentCost inst cust g ≤ assignmentCost inst cust o + (E.card : ℝ) * S := by
    rw [assignmentCost_eq_sum, assignmentCost_eq_sum]
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ ↦ hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul] at h1
    exact h1
  have hE_le_2C : E.card ≤ 2 * C.card := by omega
  have hE_mul : (E.card : ℝ) * S ≤ 2 * ((C.card : ℝ) * S) := by
    have hcast : (E.card : ℝ) ≤ 2 * (C.card : ℝ) := by exact_mod_cast hE_le_2C
    nlinarith
  linarith

/-- Theorem 2 (Upper Bound, `main.tex:249-254`) for any equilateral triangle in `ℝ²` and any
uniform capacity `cap`: the greedy online algorithm is `5`-competitive. -/
theorem theorem2_triangle_upper_bound_general
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral) (cap : ℕ) :
    IsCompetitive (triangleInstance T cap) 5 := by
  obtain ⟨S, _, hdist⟩ := hT.exists_pos_dist_eq
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ := exists_optAssignment (triangleInstance T cap) cust hval.le_totalCap
  rw [← hopt]
  exact equidistant_three_greedy_le_five_mul_opt (l := cap) (S := S) (fun _ ↦ rfl)
    (fun f₁ f₂ hne ↦ hdist f₁ f₂ hne) hg ho

/-- Theorem 2 (Upper Bound, `main.tex:249-254`) for the canonical equilateral triangle of side
length `S > 0` and uniform capacity `cap` (including `cap = 2`). -/
theorem theorem2_triangle_upper_bound {S : ℝ} (hS : 0 < S) (cap : ℕ := 2) :
    IsCompetitive (equilateralTriangleInstance S hS cap) 5 :=
  theorem2_triangle_upper_bound_general (equilateral_modelEquilateralTriangle hS) cap

private lemma perimeter_triangle_dist {S : ℝ} (hS : 0 < S) (cap : ℕ) {f₁ f₂ : Fin 3}
    (hne : f₁ ≠ f₂) :
    dist ((equilateralTrianglePerimeterInstance S cap).pos f₁)
      ((equilateralTrianglePerimeterInstance S cap).pos f₂) = S := by
  have h3S : 0 < 3 * S := by positivity
  fin_cases f₁ <;> fin_cases f₂
  all_goals try exact absurd rfl hne
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
    rw [dist_comm, addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul]
    rw [dist_comm, addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_right (by linarith)]
    ring
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    rw [dist_comm, addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_right (by linarith)]
    ring
  · dsimp only [equilateralTrianglePerimeterInstance]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring

/-- Theorem 2 (Upper Bound, `main.tex:249-254`) in the intrinsic boundary perimeter metric on
`AddCircle (3 * S)`. -/
theorem theorem2_triangle_perimeter_upper_bound {S : ℝ} (hS : 0 < S) (cap : ℕ := 2) :
    IsCompetitive (equilateralTrianglePerimeterInstance S cap) 5 := by
  refine IsCompetitive.mk (fun m cust g hval hg ↦ ?_)
  obtain ⟨o, ho, hopt⟩ :=
    exists_optAssignment (equilateralTrianglePerimeterInstance S cap) cust hval.le_totalCap
  rw [← hopt]
  exact equidistant_three_greedy_le_five_mul_opt (l := cap) (S := S) (fun _ ↦ rfl)
    (fun _ _ hne ↦ perimeter_triangle_dist hS cap hne) hg ho

/-! ### Theorem 1: Lower Bound of 5 on an Equilateral Triangle -/

private lemma triangle_midpoint_dist_eq {S : ℝ} (hS : 0 < S) :
    let T := modelEquilateralTriangle S hS
    let M := midpoint ℝ (T.points 2) (T.points 0)
    dist M (T.points 0) = S / 2 ∧
    dist M (T.points 2) = S / 2 ∧
    dist M (T.points 1) = Real.sqrt 3 / 2 * S := by
  intro T M
  have hd02 : dist (T.points 2) (T.points 0) = S :=
    dist_modelEquilateralTriangle_points hS (by decide)
  have hm0 : dist M (T.points 0) = S / 2 := by
    rw [dist_midpoint_right, hd02, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hm2 : dist M (T.points 2) = S / 2 := by
    rw [dist_midpoint_left, hd02, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hm1 : dist M (T.points 1) = Real.sqrt 3 / 2 * S := by
    rw [dist_comm, (equilateral_modelEquilateralTriangle hS).dist_point_midpoint
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0),
      hd02]
  exact ⟨hm0, hm2, hm1⟩

private def blockAssign (l : ℕ) (i : Fin (3 * l)) : Fin 3 :=
  if i.1 < l then 0 else if i.1 < 2 * l then 1 else 2

private lemma blockAssign_eq_zero_iff {l : ℕ} (i : Fin (3 * l)) :
    blockAssign l i = 0 ↔ i.1 < l := by
  unfold blockAssign
  by_cases h1 : i.1 < l
  · simp [h1]
  · by_cases h2 : i.1 < 2 * l <;> simp [h1, h2]

private lemma blockAssign_eq_one_iff {l : ℕ} (i : Fin (3 * l)) :
    blockAssign l i = 1 ↔ l ≤ i.1 ∧ i.1 < 2 * l := by
  unfold blockAssign
  by_cases h1 : i.1 < l
  · simp only [h1, ↓reduceIte, not_le.mpr h1, false_and, iff_false]
    decide
  · by_cases h2 : i.1 < 2 * l
    · simp only [h1, h2, ↓reduceIte, true_iff, and_true]
      omega
    · simp only [h1, h2, ↓reduceIte, and_false, iff_false]
      decide

private lemma blockAssign_eq_two_iff {l : ℕ} (i : Fin (3 * l)) :
    blockAssign l i = 2 ↔ 2 * l ≤ i.1 := by
  unfold blockAssign
  by_cases h1 : i.1 < l
  · simp only [h1, ↓reduceIte]
    constructor
    · intro h; exact absurd h (by decide)
    · omega
  · by_cases h2 : i.1 < 2 * l
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by decide)
      · omega
    · simp only [h1, h2, ↓reduceIte, true_iff]
      omega

private lemma card_block_fin {l : ℕ} (b : Fin 3) :
    (Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = b)).card = l := by
  fin_cases b
  · have hbij :
        (Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0)).card =
        (Finset.univ : Finset (Fin l)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · exact (blockAssign_eq_zero_iff i).mp (Finset.mem_filter.mp hi).2
      · intro a _ b _ hEq
        exact Fin.ext (congrArg (Fin.val (n := l)) hEq)
      · intro j _
        refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (blockAssign_eq_zero_iff _).mpr j.2⟩, by ext; rfl⟩
    simpa using hbij
  · have hbij :
        (Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 1)).card =
        (Finset.univ : Finset (Fin l)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1 - l, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · have h := (blockAssign_eq_one_iff i).mp (Finset.mem_filter.mp hi).2
        omega
      · intro a ha b hb hEq
        have ha' := (blockAssign_eq_one_iff a).mp (Finset.mem_filter.mp ha).2
        have hb' := (blockAssign_eq_one_iff b).mp (Finset.mem_filter.mp hb).2
        have hval : a.1 - l = b.1 - l := congrArg (Fin.val (n := l)) hEq
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨l + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (blockAssign_eq_one_iff _).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, by ext; simp⟩
    simpa using hbij
  · have hbij :
        (Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 2)).card =
        (Finset.univ : Finset (Fin l)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.1 - 2 * l, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · have h := (blockAssign_eq_two_iff i).mp (Finset.mem_filter.mp hi).2
        omega
      · intro a ha b hb hEq
        have ha' := (blockAssign_eq_two_iff a).mp (Finset.mem_filter.mp ha).2
        have hb' := (blockAssign_eq_two_iff b).mp (Finset.mem_filter.mp hb).2
        have hval : a.1 - 2 * l = b.1 - 2 * l := congrArg (Fin.val (n := l)) hEq
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨2 * l + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (blockAssign_eq_two_iff _).mpr (by dsimp; omega)⟩, by ext; simp⟩
    simpa using hbij

private lemma sum_three_blocks {l : ℕ} (a b c : ℝ) :
    (∑ i : Fin (3 * l), if i.1 < l then a else if i.1 < 2 * l then b else c) =
      (l : ℝ) * (a + b + c) := by
  have hpt : ∀ i : Fin (3 * l),
      (if i.1 < l then a else if i.1 < 2 * l then b else c) =
        (if blockAssign l i = 0 then a else 0) +
        (if blockAssign l i = 1 then b else 0) +
        (if blockAssign l i = 2 then c else 0) := by
    intro i
    by_cases h1 : i.1 < l
    · simp [blockAssign, h1]
    · by_cases h2 : i.1 < 2 * l
      · simp [blockAssign, h1, h2]
      · simp [blockAssign, h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, card_block_fin (l := l) 0, card_block_fin (l := l) 1,
    card_block_fin (l := l) 2]
  ring

private lemma loadBefore_block_full_zero {l : ℕ} (i : Fin (3 * l)) (hi : l ≤ i.1) :
    loadBefore (blockAssign l) i 0 = l := by
  have hEq :
      Finset.univ.filter (fun j : Fin (3 * l) ↦ j < i ∧ blockAssign l j = 0) =
      Finset.univ.filter (fun j : Fin (3 * l) ↦ blockAssign l j = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hj
    exact Fin.lt_def.mpr (lt_of_lt_of_le ((blockAssign_eq_zero_iff j).mp hj) hi)
  rw [loadBefore_eq_card, hEq]
  exact card_block_fin 0

private lemma loadBefore_block_full_one {l : ℕ} (i : Fin (3 * l)) (hi : 2 * l ≤ i.1) :
    loadBefore (blockAssign l) i 1 = l := by
  have hEq :
      Finset.univ.filter (fun j : Fin (3 * l) ↦ j < i ∧ blockAssign l j = 1) =
      Finset.univ.filter (fun j : Fin (3 * l) ↦ blockAssign l j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hj
    exact Fin.lt_def.mpr (lt_of_lt_of_le ((blockAssign_eq_one_iff j).mp hj).2 hi)
  rw [loadBefore_eq_card, hEq]
  exact card_block_fin 1

/-- Shared lower-bound construction for any three-facility equidistant metric configuration
equipped with a midpoint `M` of edge `(pos 2, pos 0)` in `inst.domain`. -/
private lemma equidistant_three_lower_bound_of_midpoint {M : Type*} [PseudoMetricSpace M]
    {inst : FacilityInstance M 3} {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l)
    (hcap : ∀ f : Fin 3, inst.cap f = l)
    (hdist : ∀ f₁ f₂ : Fin 3, f₁ ≠ f₂ → dist (inst.pos f₁) (inst.pos f₂) = S)
    {mid : M} (hmid_dom : mid ∈ inst.domain)
    (h0_dom : inst.pos 0 ∈ inst.domain) (h1_dom : inst.pos 1 ∈ inst.domain)
    (hM0 : dist mid (inst.pos 0) = S / 2)
    (hM2 : dist mid (inst.pos 2) = S / 2)
    (hM1 : S / 2 ≤ dist mid (inst.pos 1)) :
    ∃ (cust : Fin (3 * l) → M) (g : Fin (3 * l) → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = (l : ℝ) * (S / 2) ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 5 := by
  let cust : Fin (3 * l) → M := fun i ↦
    if i.1 < l then mid else if i.1 < 2 * l then inst.pos 0 else inst.pos 1
  let g : Fin (3 * l) → Fin 3 := blockAssign l
  let o : Fin (3 * l) → Fin 3 := fun i ↦
    if i.1 < l then 2 else if i.1 < 2 * l then 0 else 1
  have htot : inst.totalCap = 3 * l := by
    rw [FacilityInstance.totalCap_eq_sum]
    simp [hcap]
  have hval : IsValidInput inst cust := by
    refine IsValidInput.mk (fun i ↦ ?_) (by rw [htot])
    simp only [cust]
    split_ifs
    · exact hmid_dom
    · exact h0_dom
    · exact h1_dom
  have hg_feas : IsFeasibleAssignment inst g := IsFeasibleAssignment.mk (fun f ↦ by
    rw [facilityLoad_eq_card, hcap f]
    exact (card_block_fin (l := l) f).le)
  have hg : IsGreedyAssignment inst cust g := by
    refine IsGreedyAssignment.mk hg_feas (fun i f hf ↦ ?_)
    by_cases h1 : i.1 < l
    · simp only [cust, g, blockAssign, h1, ↓reduceIte]
      rw [hM0]
      fin_cases f
      · exact hM0.ge
      · exact hM1
      · exact hM2.ge
    · by_cases h2 : i.1 < 2 * l
      · have hf0 : f ≠ 0 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff, hcap 0] at hf
          have hfull := loadBefore_block_full_zero i (by omega)
          rw [hfull] at hf
          exact lt_irrefl l hf
        simp only [cust, g, blockAssign, h1, h2, ↓reduceIte]
        rw [hdist 0 1 (by decide)]
        fin_cases f
        · exact absurd rfl hf0
        · exact (hdist 0 1 (by decide)).ge
        · exact (hdist 0 2 (by decide)).ge
      · have hf0 : f ≠ 0 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff, hcap 0] at hf
          have hfull := loadBefore_block_full_zero i (by omega)
          rw [hfull] at hf
          exact lt_irrefl l hf
        have hf1 : f ≠ 1 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff, hcap 1] at hf
          have hfull := loadBefore_block_full_one i (by omega)
          rw [hfull] at hf
          exact lt_irrefl l hf
        have hf2 : f = 2 := by fin_cases f <;> simp_all
        simp only [cust, g, blockAssign, h1, h2, ↓reduceIte, hf2, le_rfl]
  have ho_feas : IsFeasibleAssignment inst o := IsFeasibleAssignment.mk (fun f ↦ by
    have hrot : ∀ i : Fin (3 * l), o i = f ↔ g i = finRotate 3 f := by
      intro i
      by_cases h1 : i.1 < l
      · simp only [o, g, blockAssign, h1, ↓reduceIte]; fin_cases f <;> decide
      · by_cases h2 : i.1 < 2 * l
        · simp only [o, g, blockAssign, h1, h2, ↓reduceIte]; fin_cases f <;> decide
        · simp only [o, g, blockAssign, h1, h2, ↓reduceIte]; fin_cases f <;> decide
    have hcard : facilityLoad o f = facilityLoad g (finRotate 3 f) := by
      rw [facilityLoad_eq_card, facilityLoad_eq_card]
      congr 1; ext i; simp [hrot i]
    rw [hcard, hcap f]
    have hle := hg_feas.load_le (finRotate 3 f)
    rwa [hcap (finRotate 3 f)] at hle)
  have hcost_o : assignmentCost inst cust o = (l : ℝ) * (S / 2) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin (3 * l),
        dist (cust i) (inst.pos (o i)) =
          if i.1 < l then S / 2 else if i.1 < 2 * l then 0 else 0 := by
      intro i
      by_cases h1 : i.1 < l
      · simp [cust, o, h1, hM2]
      · by_cases h2 : i.1 < 2 * l
        · simp [cust, o, h1, h2]
        · simp [cust, o, h1, h2]
    simp_rw [hpt]
    rw [sum_three_blocks]
    ring
  have hopt_eq : optCost inst cust = (l : ℝ) * (S / 2) := by
    apply le_antisymm
    · rw [← hcost_o]; exact optCost_le ho_feas
    · apply le_optCost hval.le_totalCap
      intro o' _
      have hsub :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0), (S / 2) ≤
            assignmentCost inst cust o' := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0), (S / 2)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0),
                dist (cust i) (inst.pos (o' i)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hi' : i.1 < l :=
                (blockAssign_eq_zero_iff i).mp (Finset.mem_filter.mp hi).2
              simp only [cust, hi', ↓reduceIte]
              generalize o' i = fi
              fin_cases fi
              · exact hM0.ge
              · exact hM1
              · exact hM2.ge
          _ ≤ assignmentCost inst cust o' := by
              rw [assignmentCost_eq_sum]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ dist_nonneg)
      simpa [card_block_fin (l := l) 0] using hsub
  have hcost_g : assignmentCost inst cust g = 5 * ((l : ℝ) * (S / 2)) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin (3 * l),
        dist (cust i) (inst.pos (g i)) =
          if i.1 < l then S / 2 else if i.1 < 2 * l then S else S := by
      intro i
      by_cases h1 : i.1 < l
      · simp [cust, g, blockAssign, h1, hM0]
      · by_cases h2 : i.1 < 2 * l
        · simp [cust, g, blockAssign, h1, h2, hdist 0 1 (by decide)]
        · simp [cust, g, blockAssign, h1, h2, hdist 1 2 (by decide)]
    simp_rw [hpt]
    rw [sum_three_blocks]
    ring
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hopt_pos : 0 < optCost inst cust := by rw [hopt_eq]; positivity
  refine ⟨cust, g, hval, hg, hopt_eq, hopt_pos, by rw [hcost_g, hopt_eq], ?_⟩
  rw [hcost_g, hopt_eq]
  have hne : (l : ℝ) * (S / 2) ≠ 0 := by positivity
  field_simp [hne]

/-- Theorem 1 (Lower Bound, `main.tex:184-187`) on an equilateral triangle of side length `S > 0`
and uniform capacity `l ≥ 1` (including `l = 2`, `6` customers): there exists a valid input
sequence of `3 * l` customers on the triangle boundary and a valid greedy execution achieving
exact competitive ratio `5` (`optCost = l * (S / 2) > 0` and `assignmentCost = 5 * optCost`). -/
theorem theorem1_triangle_lower_bound {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l) :
    let inst := equilateralTriangleInstance S hS l
    ∃ (cust : Fin (3 * l) → EuclideanSpace ℝ (Fin 2)) (g : Fin (3 * l) → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = (l : ℝ) * (S / 2) ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 5 := by
  intro inst
  let T := modelEquilateralTriangle S hS
  have hMdist := triangle_midpoint_dist_eq hS
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hM_mem : midpoint ℝ (T.points 2) (T.points 0) ∈ inst.domain := by
    have h := midpoint_edge_mem_boundary T.toPolygon 2
    have hrot : finRotate 3 (2 : Fin 3) = 0 := by decide
    simpa [inst, equilateralTriangleInstance, triangleInstance, T, hrot] using h
  exact equidistant_three_lower_bound_of_midpoint hS hl (fun _ ↦ rfl)
    (fun _ _ hne ↦ dist_modelEquilateralTriangle_points hS hne) hM_mem
    (vertex_mem_boundary T.toPolygon 0) (vertex_mem_boundary T.toPolygon 1)
    hMdist.1 hMdist.2.1 (by
      change S / 2 ≤ dist (midpoint ℝ (T.points 2) (T.points 0)) (T.points 1)
      rw [hMdist.2.2]
      nlinarith)

/-- Specialization of Theorem 1 (`main.tex:184-187`) to capacity `2` (`6` customers): any
competitive ratio `ρ` of the greedy algorithm on the equilateral triangle satisfies `5 ≤ ρ`. -/
theorem theorem1_triangle_lower_bound_cap2 {S : ℝ} (hS : 0 < S) {ρ : ℝ}
    (hcomp : IsCompetitive (equilateralTriangleInstance S hS 2) ρ) :
    5 ≤ ρ := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    theorem1_triangle_lower_bound hS (l := 2) (by decide)
  exact hcomp.le_of_witness hval hg hopt_pos hcost.ge

/-- Theorem 1 (Lower Bound, `main.tex:184-187`) in the intrinsic boundary perimeter metric on
`AddCircle (3 * S)`. -/
theorem theorem1_triangle_perimeter_lower_bound {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l) :
    let inst := equilateralTrianglePerimeterInstance S l
    ∃ (cust : Fin (3 * l) → AddCircle (3 * S)) (g : Fin (3 * l) → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      optCost inst cust = (l : ℝ) * (S / 2) ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust ∧
      assignmentCost inst cust g / optCost inst cust = 5 := by
  intro inst
  have h3S : 0 < 3 * S := by positivity
  let M : AddCircle (3 * S) := ((5 * S / 2 : ℝ) : AddCircle (3 * S))
  have hM0 : dist M (inst.pos 0) = S / 2 := by
    simp only [M, inst, equilateralTrianglePerimeterInstance, Fin.val_zero, Nat.cast_zero, zero_mul]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_right (by linarith)]
    ring
  have hM1 : dist M (inst.pos 1) = 3 * S / 2 := by
    simp only [M, inst, equilateralTrianglePerimeterInstance, Fin.val_one, Nat.cast_one, one_mul]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring
  have hM2 : dist M (inst.pos 2) = S / 2 := by
    simp only [M, inst, equilateralTrianglePerimeterInstance, Fin.val_two, Nat.cast_ofNat]
    rw [addCircle_dist_coe_eq_min h3S (by linarith) (by linarith),
      min_eq_left (by linarith)]
    ring
  exact equidistant_three_lower_bound_of_midpoint hS hl (fun _ ↦ rfl)
    (fun _ _ hne ↦ perimeter_triangle_dist hS l hne)
    (Set.mem_univ M) (Set.mem_univ _) (Set.mem_univ _) hM0 hM2 (by rw [hM1]; linarith)

/-- Tie-breaking-independent strengthening of Theorem 1 (`main.tex:184-187`): for every `ε > 0`,
there exists a valid `3 * l`-customer sequence on the equilateral triangle boundary whose
**unique** (strict) greedy assignment satisfies `(5 - ε) * optCost < assignmentCost`. -/
theorem theorem1_triangle_lower_bound_strict {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l)
    {ε : ℝ} (hε : 0 < ε) :
    let inst := equilateralTriangleInstance S hS l
    ∃ (cust : Fin (3 * l) → EuclideanSpace ℝ (Fin 2)) (g : Fin (3 * l) → Fin 3),
      IsValidInput inst cust ∧
      IsStrictGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      (5 - ε) * optCost inst cust < assignmentCost inst cust g := by
  intro inst
  let T := modelEquilateralTriangle S hS
  let δ : ℝ := min (S / 8) (ε * S / 32)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_S8 : δ ≤ S / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε * S / 32 := min_le_right _ _
  let t₁ : ℝ := 1 / 2 + δ / S
  let t₂ : ℝ := δ / S
  have hδS_le : δ / S ≤ 1 / 8 := (div_le_iff₀ hS).mpr (by linarith)
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by simp only [t₁]; linarith⟩
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by simp only [t₂]; linarith⟩
  let p₁ : EuclideanSpace ℝ (Fin 2) := (T.toPolygon).edgePath ℝ 2 t₁
  let p₂ : EuclideanSpace ℝ (Fin 2) := (T.toPolygon).edgePath ℝ 0 t₂
  have hp₁_mem : p₁ ∈ (T.toPolygon).boundary ℝ := edgePath_mem_boundary T.toPolygon 2 ht₁_mem
  have hp₂_mem : p₂ ∈ (T.toPolygon).boundary ℝ := edgePath_mem_boundary T.toPolygon 0 ht₂_mem
  have h1_mem : T.points 1 ∈ (T.toPolygon).boundary ℝ := vertex_mem_boundary T.toPolygon 1
  have hp₁_eq : p₁ = AffineMap.lineMap (T.points 2) (T.points 0) t₁ := by
    have hrot : finRotate 3 (2 : Fin 3) = 0 := by decide
    simp [p₁, Polygon.edgePath, T, hrot]
  have hp₂_eq : p₂ = AffineMap.lineMap (T.points 0) (T.points 1) t₂ := by
    have hrot : finRotate 3 (0 : Fin 3) = 1 := by decide
    simp [p₂, Polygon.edgePath, T, hrot]
  have hd_p₁_0 : dist p₁ (T.points 0) = S / 2 - δ := by
    rw [hp₁_eq, dist_lineMap_right,
      dist_modelEquilateralTriangle_points hS (by decide : (2 : Fin 3) ≠ 0),
      Real.norm_of_nonneg (by linarith [ht₁_mem.2])]
    have hS_ne : S ≠ 0 := hS.ne'
    simp only [t₁]
    field_simp [hS_ne]
    ring
  have hd_p₁_2 : dist p₁ (T.points 2) = S / 2 + δ := by
    rw [hp₁_eq, dist_lineMap_left,
      dist_modelEquilateralTriangle_points hS (by decide : (2 : Fin 3) ≠ 0),
      Real.norm_of_nonneg ht₁_mem.1]
    have hS_ne : S ≠ 0 := hS.ne'
    simp only [t₁]
    field_simp [hS_ne]
  have hd_p₁_1_gt : S / 2 - δ < dist p₁ (T.points 1) := by
    let M := midpoint ℝ (T.points 2) (T.points 0)
    have hMdist := triangle_midpoint_dist_eq hS
    have hp₁M : dist p₁ M = δ := by
      have hM_eq : M = AffineMap.lineMap (T.points 2) (T.points 0) (1 / 2 : ℝ) :=
        (lineMap_one_half (T.points 2) (T.points 0)).symm
      rw [hp₁_eq, hM_eq, dist_lineMap_lineMap,
        dist_modelEquilateralTriangle_points hS (by decide : (2 : Fin 3) ≠ 0),
        Real.dist_eq]
      have hsub : t₁ - 1 / 2 = δ / S := by simp [t₁]
      rw [hsub, abs_of_nonneg (by positivity)]
      field_simp [hS.ne']
    have htri := dist_triangle M p₁ (T.points 1)
    rw [dist_comm M p₁, hp₁M, hMdist.2.2] at htri
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hd_p₂_0 : dist p₂ (T.points 0) = δ := by
    rw [hp₂_eq, dist_lineMap_left,
      dist_modelEquilateralTriangle_points hS (by decide : (0 : Fin 3) ≠ 1),
      Real.norm_of_nonneg ht₂_mem.1]
    simp only [t₂]
    field_simp [hS.ne']
  have hd_p₂_1 : dist p₂ (T.points 1) = S - δ := by
    rw [hp₂_eq, dist_lineMap_right,
      dist_modelEquilateralTriangle_points hS (by decide : (0 : Fin 3) ≠ 1),
      Real.norm_of_nonneg (by linarith [ht₂_mem.2])]
    simp only [t₂]
    field_simp [hS.ne']
  have hd_p₂_2_gt : dist p₂ (T.points 1) < dist p₂ (T.points 2) := by
    have hsq : dist p₂ (T.points 1) ^ 2 < dist p₂ (T.points 2) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      rw [hp₂_eq, dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [AffineMap.lineMap_apply_module, T, modelEquilateralTriangle_points,
        modelEquilateralVertices_zero, modelEquilateralVertices_one, modelEquilateralVertices_two,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have ht₂_pos : 0 < t₂ := by positivity
      have ht₂_lt : t₂ < 1 := by simp only [t₂]; linarith
      nlinarith [h3, mul_pos ht₂_pos (mul_pos hS hS)]
    nlinarith [dist_nonneg (x := p₂) (y := T.points 1), dist_nonneg (x := p₂) (y := T.points 2)]
  let cust : Fin (3 * l) → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i.1 < l then p₁ else if i.1 < 2 * l then p₂ else T.points 1
  let g : Fin (3 * l) → Fin 3 := blockAssign l
  let o : Fin (3 * l) → Fin 3 := fun i ↦
    if i.1 < l then 2 else if i.1 < 2 * l then 0 else 1
  have hval : IsValidInput inst cust := by
    refine IsValidInput.mk (fun i ↦ ?_) (by simp [inst, equilateralTriangleInstance,
      triangleInstance])
    simp only [cust]
    split_ifs
    · exact hp₁_mem
    · exact hp₂_mem
    · exact h1_mem
  have hg_feas : IsFeasibleAssignment inst g := IsFeasibleAssignment.mk (fun f ↦ by
    rw [facilityLoad_eq_card]
    exact (card_block_fin (l := l) f).le)
  have hsg : IsStrictGreedyAssignment inst cust g := by
    refine IsStrictGreedyAssignment.mk hg_feas (fun i f hf hne ↦ ?_)
    by_cases h1 : i.1 < l
    · simp only [cust, g, blockAssign, h1, ↓reduceIte, inst, equilateralTriangleInstance,
        triangleInstance] at hne ⊢
      rw [hd_p₁_0]
      fin_cases f
      · exact absurd rfl hne
      · exact hd_p₁_1_gt
      · exact lt_of_lt_of_le (by linarith) hd_p₁_2.ge
    · by_cases h2 : i.1 < 2 * l
      · have hf0 : f ≠ 0 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff] at hf
          have hfull := loadBefore_block_full_zero i (by omega)
          have hcap0 : inst.cap 0 = l := rfl
          rw [hfull, hcap0] at hf
          exact lt_irrefl l hf
        simp only [cust, g, blockAssign, h1, h2, ↓reduceIte, inst, equilateralTriangleInstance,
          triangleInstance] at hne ⊢
        fin_cases f
        · exact absurd rfl hf0
        · exact absurd rfl hne
        · exact hd_p₂_2_gt
      · have hf0 : f ≠ 0 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff] at hf
          have hfull := loadBefore_block_full_zero i (by omega)
          have hcap0 : inst.cap 0 = l := rfl
          rw [hfull, hcap0] at hf
          exact lt_irrefl l hf
        have hf1 : f ≠ 1 := by
          intro hEq
          rw [hEq, isAvailableBefore_iff] at hf
          have hfull := loadBefore_block_full_one i (by omega)
          have hcap1 : inst.cap 1 = l := rfl
          rw [hfull, hcap1] at hf
          exact lt_irrefl l hf
        have hf2 : f = 2 := by fin_cases f <;> simp_all
        simp only [g, blockAssign, h1, h2, ↓reduceIte] at hne
        exact absurd hf2 hne
  have ho_feas : IsFeasibleAssignment inst o := IsFeasibleAssignment.mk (fun f ↦ by
    have hrot : ∀ i : Fin (3 * l), o i = f ↔ g i = finRotate 3 f := by
      intro i
      by_cases h1 : i.1 < l
      · simp only [o, g, blockAssign, h1, ↓reduceIte]; fin_cases f <;> decide
      · by_cases h2 : i.1 < 2 * l
        · simp only [o, g, blockAssign, h1, h2, ↓reduceIte]; fin_cases f <;> decide
        · simp only [o, g, blockAssign, h1, h2, ↓reduceIte]; fin_cases f <;> decide
    have hcard : facilityLoad o f = facilityLoad g (finRotate 3 f) := by
      rw [facilityLoad_eq_card, facilityLoad_eq_card]; congr 1; ext i; simp [hrot i]
    rw [hcard]
    simpa [inst, equilateralTriangleInstance, triangleInstance] using
      hg_feas.load_le (finRotate 3 f))
  have hcost_o : assignmentCost inst cust o = (l : ℝ) * (S / 2 + 2 * δ) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin (3 * l),
        dist (cust i) (inst.pos (o i)) =
          if i.1 < l then S / 2 + δ else if i.1 < 2 * l then δ else 0 := by
      intro i
      by_cases h1 : i.1 < l
      · simp only [cust, o, h1, ↓reduceIte]
        change dist p₁ (T.points 2) = S / 2 + δ
        exact hd_p₁_2
      · by_cases h2 : i.1 < 2 * l
        · simp only [cust, o, h1, h2, ↓reduceIte]
          change dist p₂ (T.points 0) = δ
          exact hd_p₂_0
        · simp [cust, o, h1, h2, inst, equilateralTriangleInstance, triangleInstance, T]
    simp_rw [hpt]
    rw [sum_three_blocks]
    ring
  have hcost_g : assignmentCost inst cust g = (l : ℝ) * (5 * S / 2 - 2 * δ) := by
    rw [assignmentCost_eq_sum]
    have hpt : ∀ i : Fin (3 * l),
        dist (cust i) (inst.pos (g i)) =
          if i.1 < l then S / 2 - δ else if i.1 < 2 * l then S - δ else S := by
      intro i
      by_cases h1 : i.1 < l
      · simp only [cust, g, blockAssign, h1, ↓reduceIte]
        change dist p₁ (T.points 0) = S / 2 - δ
        exact hd_p₁_0
      · by_cases h2 : i.1 < 2 * l
        · simp only [cust, g, blockAssign, h1, h2, ↓reduceIte]
          change dist p₂ (T.points 1) = S - δ
          exact hd_p₂_1
        · simp only [cust, g, blockAssign, h1, h2, ↓reduceIte]
          change dist (T.points 1) (T.points 2) = S
          exact dist_modelEquilateralTriangle_points hS (by decide : (1 : Fin 3) ≠ 2)
    simp_rw [hpt]
    rw [sum_three_blocks]
    ring
  have hopt_ge : (l : ℝ) * (S / 2 - δ) ≤ optCost inst cust := by
    apply le_optCost hval.le_totalCap
    intro o' _
    have hsub :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0), (S / 2 - δ) ≤
          assignmentCost inst cust o' := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0), (S / 2 - δ)
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * l) ↦ blockAssign l i = 0),
              dist (cust i) (inst.pos (o' i)) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : i.1 < l :=
              (blockAssign_eq_zero_iff i).mp (Finset.mem_filter.mp hi).2
            simp only [cust, hi', ↓reduceIte, inst, equilateralTriangleInstance, triangleInstance]
            generalize o' i = fi
            fin_cases fi
            · exact hd_p₁_0.ge
            · exact hd_p₁_1_gt.le
            · exact le_trans (by linarith) hd_p₁_2.ge
        _ ≤ assignmentCost inst cust o' := by
            rw [assignmentCost_eq_sum]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ dist_nonneg)
    rw [Finset.sum_const, nsmul_eq_mul, card_block_fin (l := l) 0] at hsub
    exact hsub
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hopt_pos : 0 < optCost inst cust := by
    have : 0 < (l : ℝ) * (S / 2 - δ) := mul_pos hl_pos (by linarith)
    linarith
  have hopt_le : optCost inst cust ≤ (l : ℝ) * (S / 2 + 2 * δ) := by
    rw [← hcost_o]
    exact optCost_le ho_feas
  refine ⟨cust, g, hval, hsg, hopt_pos, ?_⟩
  rw [hcost_g]
  by_cases h5 : 0 ≤ 5 - ε
  · have hmul : (5 - ε) * optCost inst cust ≤ (5 - ε) * ((l : ℝ) * (S / 2 + 2 * δ)) :=
      mul_le_mul_of_nonneg_left hopt_le h5
    have hlt : (5 - ε) * (S / 2 + 2 * δ) < 5 * S / 2 - 2 * δ := by nlinarith
    have hlt' : (5 - ε) * ((l : ℝ) * (S / 2 + 2 * δ)) < (l : ℝ) * (5 * S / 2 - 2 * δ) := by
      have : (5 - ε) * ((l : ℝ) * (S / 2 + 2 * δ)) = (l : ℝ) * ((5 - ε) * (S / 2 + 2 * δ)) := by
        ring
      rw [this]
      exact mul_lt_mul_of_pos_left hlt hl_pos
    linarith
  · push Not at h5
    have hneg : (5 - ε) * optCost inst cust < 0 := mul_neg_of_neg_of_pos h5 hopt_pos
    have hpos : 0 < (l : ℝ) * (5 * S / 2 - 2 * δ) := mul_pos hl_pos (by linarith)
    linarith

/-- Combined tight result (Theorems 1 and 2, `main.tex:184-254`): on an equilateral triangle of
side length `S > 0` with uniform capacity `l ≥ 1`, the exact competitive ratio of the greedy
algorithm is `5`. -/
theorem triangle_competitive_ratio_eq_five {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l) :
    IsCompetitive (equilateralTriangleInstance S hS l) 5 ∧
      ∀ ρ : ℝ, IsCompetitive (equilateralTriangleInstance S hS l) ρ → 5 ≤ ρ := by
  refine ⟨theorem2_triangle_upper_bound hS l, fun ρ hcomp ↦ ?_⟩
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ := theorem1_triangle_lower_bound hS hl
  exact hcomp.le_of_witness hval hg hopt_pos hcost.ge

/-! ### Formal Disproofs of Lemma 1 (`main.tex:168-174`) and Proof Notes -/

private lemma card_mod_fin {n k l : ℕ} (hk : 0 < k) (hn : n ≤ k * l) (f : Fin k) :
    (Finset.univ.filter (fun i : Fin n ↦ (⟨i.1 % k, Nat.mod_lt i.1 hk⟩ : Fin k) = f)).card ≤
      l := by
  have hsub :
      (Finset.univ.filter (fun i : Fin n ↦ (⟨i.1 % k, Nat.mod_lt i.1 hk⟩ : Fin k) = f)).card ≤
      (Finset.univ : Finset (Fin l)).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.1 / k, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_
    · have hi : i.1 < k * l := lt_of_lt_of_le i.2 hn
      exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hi)
    · intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hdiv : a.1 / k = b.1 / k := by
        simpa using congrArg (Fin.val (n := l)) hEq
      have hmod : a.1 % k = b.1 % k := by
        simpa using congrArg (Fin.val (n := k)) (ha'.trans hb'.symm)
      ext
      rw [← Nat.div_add_mod a.1 k, ← Nat.div_add_mod b.1 k, hdiv, hmod]
  simpa using hsub

/-- Disproof of Lemma 1 (`main.tex:168-174`): for every side length `S > 0`, uniform capacity
`l ≥ 1`, and customer count `1 ≤ n ≤ 3 * l`, there exists a valid input sequence of `n` customers
on the equilateral triangle boundary whose optimal cost is `0 < (n / 3) * (S / 2)`. -/
theorem lemma1_triangle_opt_lower_bound_false {S : ℝ} (hS : 0 < S) {l n : ℕ}
    (hn1 : 1 ≤ n) (hnl : n ≤ 3 * l) :
    ¬ (∀ cust : Fin n → EuclideanSpace ℝ (Fin 2),
        IsValidInput (equilateralTriangleInstance S hS l) cust →
        ((n : ℝ) / 3) * (S / 2) ≤ optCost (equilateralTriangleInstance S hS l) cust) := by
  intro hall
  let inst := equilateralTriangleInstance S hS l
  let T := modelEquilateralTriangle S hS
  let assign : Fin n → Fin 3 := fun i ↦ ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩
  let cust : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ T.points (assign i)
  have hval : IsValidInput inst cust := IsValidInput.mk
    (fun i ↦ vertex_mem_boundary T.toPolygon (assign i))
    (by simpa [inst, equilateralTriangleInstance, triangleInstance] using hnl)
  have hfeas : IsFeasibleAssignment inst assign := IsFeasibleAssignment.mk (fun f ↦ by
    rw [facilityLoad_eq_card]
    exact card_mod_fin (k := 3) (by decide) hnl f)
  have hopt_le : optCost inst cust ≤ 0 := by
    calc optCost inst cust ≤ assignmentCost inst cust assign := optCost_le hfeas
      _ = 0 := by
          rw [assignmentCost_eq_sum]
          simp [cust, T, inst, equilateralTriangleInstance, triangleInstance]
  have hbound := hall cust hval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < ((n : ℝ) / 3) * (S / 2) := by positivity
  linarith

/-- Strengthened disproof of Lemma 1 (`main.tex:168-174`): even when all `n` customers are
pairwise distinct and lie strictly in the open interior of edges (not coinciding with any
facility vertex), the optimal cost can still be strictly smaller than `(n / 3) * (S / 2)`. -/
theorem lemma1_triangle_opt_lower_bound_false_strict_interior {S : ℝ} (hS : 0 < S) {l n : ℕ}
    (hn1 : 1 ≤ n) (hnl : n ≤ 3 * l) :
    let inst := equilateralTriangleInstance S hS l
    let T := modelEquilateralTriangle S hS
    ∃ cust : Fin n → EuclideanSpace ℝ (Fin 2),
      IsValidInput inst cust ∧
      Function.Injective cust ∧
      (∀ (i : Fin n) (f : Fin 3), cust i ≠ inst.pos f) ∧
      (∀ i : Fin n, ∃ (e : Fin 3) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧
        cust i = (T.toPolygon).edgePath ℝ e t) ∧
      optCost inst cust < ((n : ℝ) / 3) * (S / 2) := by
  intro inst T
  let assign : Fin n → Fin 3 := fun i ↦ ⟨i.1 % 3, Nat.mod_lt i.1 (by decide)⟩
  let step : ℝ := 1 / (12 * ((n : ℝ) + 1))
  have hstep_pos : 0 < step := by positivity
  let tVal (i : Fin n) : ℝ := ((i.1 : ℝ) + 1) * step
  have ht_pos : ∀ i : Fin n, 0 < tVal i := fun i ↦ by positivity
  have ht_lt_twelfth : ∀ i : Fin n, tVal i < 1 / 12 := by
    intro i
    have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [tVal, step]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
    linarith
  let cust : Fin n → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (T.toPolygon).edgePath ℝ (assign i) (tVal i)
  have hdist_own : ∀ i : Fin n, dist (cust i) (T.points (assign i)) = tVal i * S := by
    intro i
    have hrot_ne : assign i ≠ finRotate 3 (assign i) := by
      generalize assign i = a; fin_cases a <;> decide
    have hc : cust i = AffineMap.lineMap (T.points (assign i))
        (T.points (finRotate 3 (assign i))) (tVal i) := rfl
    rw [hc, dist_lineMap_left,
      dist_modelEquilateralTriangle_points hS hrot_ne,
      Real.norm_of_nonneg (ht_pos i).le]
  have hdist_other : ∀ (i : Fin n) (f : Fin 3), f ≠ assign i →
      S / 2 < dist (cust i) (T.points f) := by
    intro i f hne
    have htri := dist_triangle (T.points (assign i)) (cust i) (T.points f)
    rw [dist_modelEquilateralTriangle_points hS hne.symm, dist_comm (T.points (assign i)) (cust i),
      hdist_own i] at htri
    have hlt := ht_lt_twelfth i
    nlinarith
  have hval : IsValidInput inst cust := IsValidInput.mk
    (fun i ↦ edgePath_mem_boundary T.toPolygon (assign i)
      ⟨(ht_pos i).le, by linarith [ht_lt_twelfth i]⟩)
    (by simpa [inst, equilateralTriangleInstance, triangleInstance] using hnl)
  have hinj : Function.Injective cust := by
    intro i j hij
    have hass : assign i = assign j := by
      by_contra hne
      have hgt := hdist_other i (assign j) (Ne.symm hne)
      rw [hij, hdist_own j] at hgt
      have hlt := ht_lt_twelfth j
      nlinarith
    have hd : dist (cust i) (T.points (assign i)) = dist (cust j) (T.points (assign j)) := by
      rw [hij, hass]
    rw [hdist_own i, hdist_own j] at hd
    have htEq : tVal i = tVal j := mul_right_cancel₀ hS.ne' hd
    have hnat : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := mul_right_cancel₀ hstep_pos.ne' htEq
    have hvalEq : i.1 = j.1 := by exact_mod_cast (show (i.1 : ℝ) = (j.1 : ℝ) by linarith)
    exact Fin.ext hvalEq
  have hne_pos : ∀ (i : Fin n) (f : Fin 3), cust i ≠ inst.pos f := by
    intro i f hEq
    have hEq' : cust i = T.points f := hEq
    by_cases hf : f = assign i
    · have hd := hdist_own i
      rw [hEq', hf, dist_self] at hd
      have hpos : 0 < tVal i * S := mul_pos (ht_pos i) hS
      linarith
    · have hgt := hdist_other i f hf
      rw [hEq', dist_self] at hgt
      linarith
  have hfeas : IsFeasibleAssignment inst assign := IsFeasibleAssignment.mk (fun f ↦ by
    rw [facilityLoad_eq_card]
    exact card_mod_fin (k := 3) (by decide) hnl f)
  have hcost_lt : assignmentCost inst cust assign < ((n : ℝ) / 3) * (S / 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc assignmentCost inst cust assign
        = ∑ i : Fin n, tVal i * S := by
          rw [assignmentCost_eq_sum]
          exact Finset.sum_congr rfl (fun i _ ↦ hdist_own i)
      _ ≤ ∑ _i : Fin n, (S / 12) := by
          apply Finset.sum_le_sum
          intro i _
          have hlt := ht_lt_twelfth i
          nlinarith
      _ = (n : ℝ) * (S / 12) := by simp
      _ < ((n : ℝ) / 3) * (S / 2) := by nlinarith
  refine ⟨cust, hval, hinj, hne_pos, fun i ↦ ⟨assign i, tVal i, ⟨ht_pos i,
    by linarith [ht_lt_twelfth i]⟩, rfl⟩, lt_of_le_of_lt (optCost_le hfeas) hcost_lt⟩

/-- Standing-hypothesis non-vacuity witness for Section 3 (equilateral triangle of side `S = 2`,
capacity `2`, `6` customers): demonstrates that the standing assumptions are jointly inhabited
on a concrete non-degenerate configuration with positive optimal cost. -/
theorem lemma1_triangle_standing_hyps_nonvacuous :
    let inst := equilateralTriangleInstance 2 (by norm_num) 2
    ∃ (cust : Fin 6 → EuclideanSpace ℝ (Fin 2)) (g : Fin 6 → Fin 3),
      IsValidInput inst cust ∧
      IsGreedyAssignment inst cust g ∧
      0 < optCost inst cust ∧
      assignmentCost inst cust g = 5 * optCost inst cust := by
  obtain ⟨cust, g, hval, hg, _, hopt_pos, hcost, _⟩ :=
    theorem1_triangle_lower_bound (S := 2) (by norm_num) (l := 2) (by decide)
  exact ⟨cust, g, hval, hg, hopt_pos, hcost⟩

/-- Disproof of the intermediate `CR ≤ 2` claim in the proof of Theorem 2 (`main.tex:274-318`):
the greedy algorithm on the equilateral triangle is not `2`-competitive. -/
theorem triangle_proof_cr_le_two_false {S : ℝ} (hS : 0 < S) {l : ℕ} (hl : 1 ≤ l) :
    ¬ IsCompetitive (equilateralTriangleInstance S hS l) 2 := by
  intro hcomp
  have h5 := (triangle_competitive_ratio_eq_five hS hl).2 2 hcomp
  linarith

/-- Auxiliary calculus identity from Case 1 of Theorem 2 (`main.tex:348-386`): the derivative of
`R(x) = x / (S - x)` at any `x ≠ S` is `S / (S - x) ^ 2`. -/
theorem triangle_ratio_hasDerivAt {S x : ℝ} (hx : x ≠ S) :
    HasDerivAt (fun t : ℝ ↦ t / (S - t)) (S / (S - x) ^ 2) x := by
  have hsub : S - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ S - t) (-1) x := by
    have hc : HasDerivAt (fun _ : ℝ ↦ S) 0 x := hasDerivAt_const x S
    convert hc.sub h1 using 1
    ring
  have hdiv := h1.div h2 hsub
  convert hdiv using 1
  ring

end Papers.arxiv_2504_04556
