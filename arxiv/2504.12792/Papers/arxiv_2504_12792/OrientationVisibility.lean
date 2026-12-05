module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mahdi Shavarani, Bela Vizvari, Kovacs
   Gergely, "Open Loop Layout Optimization: Feasible Path Planning and Exact Door-to-Door
   Distance Calculation", arXiv:2504.12792 (v1), https://arxiv.org/abs/2504.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2504_12792.CellGeometry
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Orientation Predicates, Visibility Feasibility, and Big-$M$ Edge-Crossing Penalties

This module formalizes the computational-geometry visibility predicates and the mixed-integer
edge-crossing penalty system for the Open Loop Layout Problem (OLLP) with exact Euclidean
door-to-door distances under standard Lean axioms.

## Main declarations

* `orient`, `inBoundingBox`, `orient_eq_zero_iff_collinear`,
  `mem_segment_iff_orient_eq_zero_and_inBoundingBox`,
  `openSegment_inter_nonempty_iff_orient_mul_neg`,
  `segment_inter_nonempty_iff_of_not_collinear`, `segment_inter_nonempty_iff`.
* `PlacedCell.openEdge`, `PlacedCell.openDiag₁`, `PlacedCell.openDiag₂`, `IsSegmentFeasible`,
  `isSegmentFeasible_intraCellAdj`, `openSegment_inter_openRect_nonempty_iff_openDiag`.
* `EdgeLineEqs`, `BigMEdgeIndicator`, `existsUnique_edgeLineEqs_vertical`,
  `existsUnique_edgeLineEqs_horizontal`, `fig4Layout`, `diagCounterexampleLayout`,
  `erratum_diagonal_interior_zero_penalty`, `generalPosition_openEdge_iff_openRect`,
  `exactInterCellDist`.

## Source correspondence

* `main.tex`, `\label{2cell20}`–
  `\label{2cell34}`, `Figs/Intersecting_boxes.tex`, `Figs/L2_Distance.tex`.

## Formalization Notes

In `\label{2cell20}`–`\label{2cell34}` of `arXiv:2504.12792v1`: (1) parallel horizontal/vertical
pairs have no real solution to `EdgeLineEqs` (`not_exists_edgeLineEqs_fig4Layout`), while
non-parallel pairs admit unique solutions; (2) corner-to-corner diagonal crossings enter
`cp.openRect` with zero penalty (`erratum_diagonal_interior_zero_penalty`), whereas excluding
corners restores exactness (`generalPosition_openEdge_iff_openRect`).
-/

@[expose] public section

namespace Papers.arxiv_2504_12792

/-! ### Orientation Function and Preparata–Shamos Segment Intersection -/

/-- Planar orientation determinant $(Q_x - P_x)(R_y - P_y) - (Q_y - P_y)(R_x - P_x)$. -/
def orient (P Q R : Plane) : ℝ := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)
theorem orient_def (P Q R : Plane) :
    orient P Q R = (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) := rfl
@[simp] theorem orient_self_left (P R : Plane) : orient P P R = 0 := by simp [orient]
@[simp] theorem orient_self_mid (P Q : Plane) : orient P Q P = 0 := by simp [orient]
@[simp] theorem orient_self_right (P Q : Plane) : orient P Q Q = 0 := by simp [orient]; ring
theorem orient_swap_left_mid (P Q R : Plane) : orient Q P R = -orient P Q R := by
  simp only [orient]; ring
theorem orient_cycle (P Q R : Plane) : orient Q R P = orient P Q R := by simp only [orient]; ring

/-- Affine linearity of $\mathrm{orient}(P, Q, \cdot)$ in its third argument. -/
@[simp] theorem orient_affine_right (P Q A B : Plane) (t : ℝ) :
    orient P Q ((1 - t) • A + t • B) = (1 - t) * orient P Q A + t * orient P Q B := by
  have hx : ((1 - t) • A + t • B) 0 = (1 - t) * A 0 + t * B 0 := rfl
  have hy : ((1 - t) • A + t • B) 1 = (1 - t) * A 1 + t * B 1 := rfl
  simp only [orient, hx, hy]; ring

private lemma exists_affine_param_of_orient_zero {A B C : Plane} (hAB : A ≠ B)
    (hC : orient A B C = 0) : ∃ u : ℝ, C = (1 - u) • A + u • B := by
  by_cases hx : A 0 ≠ B 0
  · have hs := sub_ne_zero.mpr hx.symm; refine ⟨(C 0 - A 0) / (B 0 - A 0), plane_ext ?_ ?_⟩
    · change C 0 = (1 - (C 0 - A 0) / (B 0 - A 0)) * A 0 + (C 0 - A 0) / (B 0 - A 0) * B 0
      field_simp [hs]; ring
    · change C 1 = (1 - (C 0 - A 0) / (B 0 - A 0)) * A 1 + (C 0 - A 0) / (B 0 - A 0) * B 1
      simp only [orient] at hC; field_simp [hs]; linarith
  · push Not at hx; have hy : A 1 ≠ B 1 := fun hy ↦ hAB (plane_ext hx hy)
    have hs := sub_ne_zero.mpr hy.symm
    have hCx : C 0 = A 0 := by
      simp only [orient, ← hx, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hC
      exact sub_eq_zero.mp (hC.resolve_left hs)
    refine ⟨(C 1 - A 1) / (B 1 - A 1), plane_ext ?_ ?_⟩
    · change C 0 = (1 - (C 1 - A 1) / (B 1 - A 1)) * A 0 + (C 1 - A 1) / (B 1 - A 1) * B 0
      rw [← hx, hCx]; ring
    · change C 1 = (1 - (C 1 - A 1) / (B 1 - A 1)) * A 1 + (C 1 - A 1) / (B 1 - A 1) * B 1
      field_simp [hs]; ring

/-- Three planar points have zero orientation determinant if and only if they are collinear. -/
theorem orient_eq_zero_iff_collinear (P Q R : Plane) :
    orient P Q R = 0 ↔ Collinear ℝ ({P, Q, R} : Set Plane) := by
  rw [collinear_iff_of_mem (Set.mem_insert P {Q, R})]; constructor
  · intro hor; by_cases hPQ : P = Q
    · refine ⟨R - P, fun X hX ↦ ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl; exacts [⟨0, by simp⟩, ⟨0, by simp [hPQ]⟩, ⟨1, by simp⟩]
    · obtain ⟨u, hRu⟩ := exists_affine_param_of_orient_zero hPQ hor
      refine ⟨Q - P, fun X hX ↦ ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl; exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨u, by
        rw [hRu]; change (1 - u) • P + u • Q = u • (Q - P) + P
        simp only [sub_smul, smul_sub, one_smul]; abel⟩]
  · rintro ⟨v, hv⟩; obtain ⟨q, hQ⟩ := hv Q (by simp); obtain ⟨r, hR⟩ := hv R (by simp)
    change Q = q • v + P at hQ; change R = r • v + P at hR
    have hQx : Q 0 = q * v 0 + P 0 := congr_arg (· 0) hQ
    have hQy : Q 1 = q * v 1 + P 1 := congr_arg (· 1) hQ
    have hRx : R 0 = r * v 0 + P 0 := congr_arg (· 0) hR
    have hRy : R 1 = r * v 1 + P 1 := congr_arg (· 1) hR
    simp only [orient, hQx, hQy, hRx, hRy]; ring

/-- Axis-aligned bounding-box predicate testing whether $C$ lies coordinatewise between $A, B$. -/
def inBoundingBox (A B C : Plane) : Prop :=
  (min (A 0) (B 0) ≤ C 0 ∧ C 0 ≤ max (A 0) (B 0)) ∧ (min (A 1) (B 1) ≤ C 1 ∧ C 1 ≤ max (A 1) (B 1))
theorem inBoundingBox_def (A B C : Plane) :
    inBoundingBox A B C ↔ (min (A 0) (B 0) ≤ C 0 ∧ C 0 ≤ max (A 0) (B 0)) ∧
      (min (A 1) (B 1) ≤ C 1 ∧ C 1 ≤ max (A 1) (B 1)) := Iff.rfl
@[simp, grind =] theorem inBoundingBox_iff {A B C : Plane} :
    inBoundingBox A B C ↔ (min (A 0) (B 0) ≤ C 0 ∧ C 0 ≤ max (A 0) (B 0)) ∧
      (min (A 1) (B 1) ≤ C 1 ∧ C 1 ≤ max (A 1) (B 1)) := Iff.rfl

private lemma min_max_iff_mul_nonneg {a b c : ℝ} :
    (min a b ≤ c ∧ c ≤ max a b) ↔ 0 ≤ (c - a) * (b - c) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact ⟨fun ⟨h1, h2⟩ ↦ mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      fun h ↦ ⟨by by_contra hn; push Not at hn; nlinarith,
        by by_contra hn; push Not at hn; nlinarith⟩⟩
  · rw [min_eq_right hba, max_eq_left hba]
    exact ⟨fun ⟨h1, h2⟩ ↦ mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
      fun h ↦ ⟨by by_contra hn; push Not at hn; nlinarith,
        by by_contra hn; push Not at hn; nlinarith⟩⟩
private lemma convex_mem_min_max {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ max a b := by
  rw [min_max_iff_mul_nonneg, show ((1 - t) * a + t * b - a) * (b - ((1 - t) * a + t * b)) =
    t * (1 - t) * (b - a) ^ 2 by ring]
  exact mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
private lemma ratio_mem_unit_of_min_max {a b c : ℝ} (hab : a ≠ b)
    (hlo : min a b ≤ c) (hhi : c ≤ max a b) : 0 ≤ (c - a) / (b - a) ∧ (c - a) / (b - a) ≤ 1 := by
  have hprod := min_max_iff_mul_nonneg.mp ⟨hlo, hhi⟩
  have hsq : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hp := sub_pos.mpr hlt
    exact ⟨div_nonneg (by nlinarith) hp.le, (div_le_one hp).mpr (by nlinarith)⟩
  · have hn := sub_neg.mpr hgt
    exact ⟨div_nonneg_of_nonpos (by nlinarith) hn.le, (div_le_one_of_neg hn).mpr (by nlinarith)⟩

/-- $C \in [A, B]$ if and only if $\mathrm{orient}(A, B, C) = 0$ and `inBoundingBox A B C`. -/
theorem mem_segment_iff_orient_eq_zero_and_inBoundingBox (A B C : Plane) :
    C ∈ segment ℝ A B ↔ orient A B C = 0 ∧ inBoundingBox A B C := by
  rw [segment_eq_image]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hx : ((1 - t) • A + t • B) 0 = (1 - t) * A 0 + t * B 0 := rfl
    have hy : ((1 - t) • A + t • B) 1 = (1 - t) * A 1 + t * B 1 := rfl
    exact ⟨by simp, by simp only [inBoundingBox_iff, hx, hy]; exact
      ⟨convex_mem_min_max ht0 ht1, convex_mem_min_max ht0 ht1⟩⟩
  · rintro ⟨hor, ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩⟩; by_cases hAB : A = B
    · subst hAB; simp only [min_self, max_self] at hxlo hxhi hylo hyhi
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [plane_ext (le_antisymm hxlo hxhi)
        (le_antisymm hylo hyhi)]⟩
    · obtain ⟨t, hCeq⟩ := exists_affine_param_of_orient_zero hAB hor; by_cases hx : A 0 ≠ B 0
      · have hCx : C 0 = (1 - t) * A 0 + t * B 0 := congr_arg (· 0) hCeq
        have ht : t = (C 0 - A 0) / (B 0 - A 0) := by field_simp [sub_ne_zero.mpr hx.symm]; linarith
        exact ⟨t, ht ▸ ratio_mem_unit_of_min_max hx hxlo hxhi, hCeq.symm⟩
      · push Not at hx; have hy : A 1 ≠ B 1 := fun hy ↦ hAB (plane_ext hx hy)
        have hCy : C 1 = (1 - t) * A 1 + t * B 1 := congr_arg (· 1) hCeq
        have ht : t = (C 1 - A 1) / (B 1 - A 1) := by field_simp [sub_ne_zero.mpr hy.symm]; linarith
        exact ⟨t, ht ▸ ratio_mem_unit_of_min_max hy hylo hyhi, hCeq.symm⟩

/-- When $\mathrm{orient}(A, B, C) = 0$, $C \in [A, B]$ iff `inBoundingBox A B C`. -/
theorem mem_segment_iff_inBoundingBox_of_orient_eq_zero {A B C : Plane} (h : orient A B C = 0) :
    C ∈ segment ℝ A B ↔ inBoundingBox A B C := by
  rw [mem_segment_iff_orient_eq_zero_and_inBoundingBox, and_iff_right h]

private lemma orient_mul_nonpos_left {A B C D : Plane}
    (h : (segment ℝ A B ∩ segment ℝ C D).Nonempty) : orient A B C * orient A B D ≤ 0 := by
  rcases h with ⟨X, hXAB, hXCD⟩
  have horX := ((mem_segment_iff_orient_eq_zero_and_inBoundingBox A B X).mp hXAB).1
  rw [segment_eq_image] at hXCD; rcases hXCD with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rw [orient_affine_right] at horX; by_cases hs0' : s = 0
  · subst hs0'; simp only [sub_zero, one_mul, zero_mul, add_zero] at horX; simp [horX]
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
    have hD : orient A B D = -((1 - s) / s) * orient A B C := by field_simp [hspos.ne']; linarith
    rw [hD]; nlinarith [div_nonneg (sub_nonneg.mpr hs1) hspos.le, sq_nonneg (orient A B C)]

/-- Nonpositive orientation products whenever $[A, B] \cap [C, D] \neq \emptyset$. -/
theorem orient_mul_nonpos_of_segment_inter {A B C D : Plane}
    (h : (segment ℝ A B ∩ segment ℝ C D).Nonempty) :
    orient A B C * orient A B D ≤ 0 ∧ orient C D A * orient C D B ≤ 0 :=
  ⟨orient_mul_nonpos_left h, orient_mul_nonpos_left (Set.inter_comm _ _ ▸ h)⟩

private lemma collinear_four_of_orient_zero {A B C D : Plane} (hAB : A ≠ B)
    (hC : orient A B C = 0) (hD : orient A B D = 0) : Collinear ℝ ({A, B, C, D} : Set Plane) := by
  obtain ⟨u, hCu⟩ := exists_affine_param_of_orient_zero hAB hC
  obtain ⟨w, hDw⟩ := exists_affine_param_of_orient_zero hAB hD
  rw [collinear_iff_of_mem (Set.mem_insert A {B, C, D})]; refine ⟨B - A, fun X hX ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX; rcases hX with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨u, ?_⟩; rw [hCu]; change (1 - u) • A + u • B = u • (B - A) + A
    simp only [sub_smul, smul_sub, one_smul]; abel
  · refine ⟨w, ?_⟩; rw [hDw]; change (1 - w) • A + w • B = w • (B - A) + A
    simp only [sub_smul, smul_sub, one_smul]; abel
private lemma ratio_mem_Ioo_of_mul_neg {x y : ℝ} (h : x * y < 0) :
    x - y ≠ 0 ∧ x / (x - y) ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxy : x - y < 0 := by nlinarith
    exact ⟨hxy.ne, div_pos_of_neg_of_neg hx hxy, (div_lt_one_of_neg hxy).mpr (by nlinarith)⟩
  · simp at h
  · have hxy : 0 < x - y := by nlinarith
    exact ⟨hxy.ne', div_pos hx hxy, (div_lt_one hxy).mpr (by nlinarith)⟩
private lemma openSegment_orient_neg_left {A B C D : Plane}
    (hnc : ¬ Collinear ℝ ({A, B, C, D} : Set Plane))
    (hinter : (openSegment ℝ A B ∩ openSegment ℝ C D).Nonempty) :
    orient A B C * orient A B D < 0 := by
  rcases hinter with ⟨X, hXAB, hXCD⟩
  have horABX := ((mem_segment_iff_orient_eq_zero_and_inBoundingBox A B X).mp
    (openSegment_subset_segment ℝ A B hXAB)).1
  have hAB : A ≠ B := fun h ↦ by
    subst h; rw [openSegment_same, Set.mem_singleton_iff] at hXAB; subst hXAB
    exact hnc <| ((orient_eq_zero_iff_collinear C D X).mp
      ((mem_segment_iff_orient_eq_zero_and_inBoundingBox C D X).mp
        (openSegment_subset_segment ℝ C D hXCD)).1).subset fun Y hY ↦ by simp at hY ⊢; tauto
  rw [openSegment_eq_image] at hXCD; rcases hXCD with ⟨s, ⟨hs0, hs1⟩, rfl⟩
  rw [orient_affine_right] at horABX
  have hC0 : orient A B C ≠ 0 := fun h0 ↦ hnc (collinear_four_of_orient_zero hAB h0
    ((mul_eq_zero.mp (by simpa [h0] using horABX)).resolve_left hs0.ne'))
  have hD : orient A B D = -((1 - s) / s) * orient A B C := by field_simp [hs0.ne']; linarith
  rw [hD]; nlinarith [div_pos (sub_pos.mpr hs1) hs0, sq_pos_of_ne_zero hC0]

/-- Opposite-sign orientation products iff non-collinear and $(A, B) \cap (C, D) \neq \emptyset$. -/
theorem openSegment_inter_nonempty_iff_orient_mul_neg (A B C D : Plane) :
    orient A B C * orient A B D < 0 ∧ orient C D A * orient C D B < 0 ↔
      ¬ Collinear ℝ ({A, B, C, D} : Set Plane) ∧
        (openSegment ℝ A B ∩ openSegment ℝ C D).Nonempty := by
  constructor
  · rintro ⟨h1, h2⟩; have hc1 : orient A B C ≠ 0 := fun h ↦ by simp [h] at h1
    have hnc : ¬ Collinear ℝ ({A, B, C, D} : Set Plane) := fun hcol ↦ hc1 <|
      (orient_eq_zero_iff_collinear A B C).mpr <| hcol.subset fun X hX ↦ by simp at hX ⊢; tauto
    obtain ⟨_, ht⟩ := ratio_mem_Ioo_of_mul_neg h2; obtain ⟨hd2, hs⟩ := ratio_mem_Ioo_of_mul_neg h1
    let t := orient C D A / (orient C D A - orient C D B)
    let s := orient A B C / (orient A B C - orient A B D)
    refine ⟨hnc, ⟨(1 - t) • A + t • B, by rw [openSegment_eq_image]; exact ⟨t, ht, rfl⟩, ?_⟩⟩
    rw [openSegment_eq_image]; refine ⟨s, hs, ?_⟩
    have hd : orient C D A - orient C D B = -(orient A B C - orient A B D) := by
      simp only [orient]; ring
    apply plane_ext <;>
      (change (1 - s) * C _ + s * D _ = (1 - t) * A _ + t * B _
       simp only [s, t, hd]; field_simp [hd2]; simp only [orient]; ring)
  · rintro ⟨hnc, hinter⟩; exact ⟨openSegment_orient_neg_left hnc hinter,
      openSegment_orient_neg_left (fun hc ↦ hnc (hc.subset fun Y hY ↦ by simp at hY ⊢; tauto))
        (Set.inter_comm _ _ ▸ hinter)⟩
private lemma mem_segment_of_orient_zero_and_opp {A B C D : Plane}
    (hnc : ¬ Collinear ℝ ({A, B, C, D} : Set Plane))
    (hC : orient A B C = 0) (hCD : orient C D A * orient C D B ≤ 0) : C ∈ segment ℝ A B := by
  by_cases hAB : A = B
  · subst hAB; exfalso; have hCDA : orient C D A ≠ 0 := fun h0 ↦ hnc <|
      ((orient_eq_zero_iff_collinear C D A).mp h0).subset fun Y hY ↦ by simp at hY ⊢; tauto
    nlinarith [sq_pos_of_ne_zero hCDA]
  · have hD0 : orient A B D ≠ 0 := fun hD ↦ hnc (collinear_four_of_orient_zero hAB hC hD)
    obtain ⟨u, hCeq⟩ := exists_affine_param_of_orient_zero hAB hC
    have hCx : C 0 = (1 - u) * A 0 + u * B 0 := congr_arg (· 0) hCeq
    have hCy : C 1 = (1 - u) * A 1 + u * B 1 := congr_arg (· 1) hCeq
    have hCDA : orient C D A = u * orient A B D := by simp only [orient, hCx, hCy]; ring
    have hCDB : orient C D B = -(1 - u) * orient A B D := by simp only [orient, hCx, hCy]; ring
    rw [hCDA, hCDB] at hCD; have : 0 ≤ u * (1 - u) := by nlinarith [sq_pos_of_ne_zero hD0]
    rw [segment_eq_image]; exact ⟨u, ⟨by by_contra h; push Not at h; nlinarith,
      by by_contra h; push Not at h; nlinarith⟩, hCeq.symm⟩

/-- Non-collinear closed-segment intersection iff nonpositive orientation products. -/
theorem segment_inter_nonempty_iff_of_not_collinear {A B C D : Plane}
    (hnc : ¬ Collinear ℝ ({A, B, C, D} : Set Plane)) :
    (segment ℝ A B ∩ segment ℝ C D).Nonempty ↔
      orient A B C * orient A B D ≤ 0 ∧ orient C D A * orient C D B ≤ 0 := by
  refine ⟨orient_mul_nonpos_of_segment_inter, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hp : ∀ {P Q R S : Plane}, ({A, B, C, D} : Set Plane) ⊆ {P, Q, R, S} →
      ¬ Collinear ℝ ({P, Q, R, S} : Set Plane) := fun hs hc ↦ hnc (hc.subset hs)
  rcases lt_or_eq_of_le h1 with h1lt | h1eq
  · rcases lt_or_eq_of_le h2 with h2lt | h2eq
    · obtain ⟨_, X, hXAB, hXCD⟩ :=
        (openSegment_inter_nonempty_iff_orient_mul_neg A B C D).mp ⟨h1lt, h2lt⟩
      exact ⟨X, openSegment_subset_segment ℝ A B hXAB, openSegment_subset_segment ℝ C D hXCD⟩
    · rcases mul_eq_zero.mp h2eq with hCDA | hCDB
      · exact ⟨A, left_mem_segment ℝ A B,
          mem_segment_of_orient_zero_and_opp (hp fun Y hY ↦ by simp at hY ⊢; tauto) hCDA h1⟩
      · have h1' : orient B A C * orient B A D ≤ 0 := by
          linarith [show orient B A C * orient B A D = orient A B C * orient A B D by
            simp only [orient]; ring]
        exact ⟨B, right_mem_segment ℝ A B,
          mem_segment_of_orient_zero_and_opp (hp fun Y hY ↦ by simp at hY ⊢; tauto) hCDB h1'⟩
  · rcases mul_eq_zero.mp h1eq with hABC | hABD
    · exact ⟨C, mem_segment_of_orient_zero_and_opp hnc hABC h2, left_mem_segment ℝ C D⟩
    · have h2' : orient D C A * orient D C B ≤ 0 := by
        linarith [show orient D C A * orient D C B = orient C D A * orient C D B by
          simp only [orient]; ring]
      exact ⟨D, mem_segment_of_orient_zero_and_opp
        (hp fun Y hY ↦ by simp at hY ⊢; tauto) hABD h2', right_mem_segment ℝ C D⟩
private lemma real_segment_inter_endpoint {a b c d x : ℝ}
    (hxab : min a b ≤ x ∧ x ≤ max a b) (hxcd : min c d ≤ x ∧ x ≤ max c d) :
    (min a b ≤ c ∧ c ≤ max a b) ∨ (min a b ≤ d ∧ d ≤ max a b) ∨
      (min c d ≤ a ∧ a ≤ max c d) ∨ (min c d ≤ b ∧ b ≤ max c d) := by
  rcases le_total (min a b) (min c d) with hmin | hmin
  · have hm := le_trans hxcd.1 hxab.2; rcases min_cases c d with ⟨hc, -⟩ | ⟨hd, -⟩
    exacts [Or.inl ⟨hc ▸ hmin, hc ▸ hm⟩, Or.inr (Or.inl ⟨hd ▸ hmin, hd ▸ hm⟩)]
  · have hm := le_trans hxab.1 hxcd.2; rcases min_cases a b with ⟨ha, -⟩ | ⟨hb, -⟩
    exacts [Or.inr (Or.inr (Or.inl ⟨ha ▸ hmin, ha ▸ hm⟩)),
      Or.inr (Or.inr (Or.inr ⟨hb ▸ hmin, hb ▸ hm⟩))]
private lemma affine_min_max {p q r m a : ℝ} (h : min p q ≤ r ∧ r ≤ max p q) :
    min (p * m + a) (q * m + a) ≤ r * m + a ∧ r * m + a ≤ max (p * m + a) (q * m + a) := by
  rw [min_max_iff_mul_nonneg, show (r * m + a - (p * m + a)) * (q * m + a - (r * m + a)) =
    m ^ 2 * ((r - p) * (q - r)) by ring]
  exact mul_nonneg (sq_nonneg _) (min_max_iff_mul_nonneg.mp h)
private lemma ray_inBoundingBox (A v : Plane) {p q r : ℝ} (h : min p q ≤ r ∧ r ≤ max p q) :
    inBoundingBox (p • v + A) (q • v + A) (r • v + A) := ⟨affine_min_max h, affine_min_max h⟩

/-- Complete Preparata–Shamos closed-segment intersection characterization for all $A, B, C, D$. -/
theorem segment_inter_nonempty_iff (A B C D : Plane) :
    (segment ℝ A B ∩ segment ℝ C D).Nonempty ↔
      (orient A B C * orient A B D < 0 ∧ orient C D A * orient C D B < 0) ∨
      (orient A B C = 0 ∧ inBoundingBox A B C) ∨ (orient A B D = 0 ∧ inBoundingBox A B D) ∨
      (orient C D A = 0 ∧ inBoundingBox C D A) ∨ (orient C D B = 0 ∧ inBoundingBox C D B) := by
  simp only [← mem_segment_iff_orient_eq_zero_and_inBoundingBox]; constructor
  · rintro ⟨X, hXAB, hXCD⟩; by_cases hnc : Collinear ℝ ({A, B, C, D} : Set Plane)
    · have h0_sub : ∀ P Q R : Plane, ({P, Q, R} : Set Plane) ⊆ {A, B, C, D} → orient P Q R = 0 :=
        fun P Q R hs ↦ (orient_eq_zero_iff_collinear P Q R).mpr (hnc.subset hs)
      have hABC := h0_sub A B C (fun Y hY ↦ by simp at hY ⊢; tauto)
      have hABD := h0_sub A B D (fun Y hY ↦ by simp at hY ⊢; tauto)
      have hCDA := h0_sub C D A (fun Y hY ↦ by simp at hY ⊢; tauto)
      have hCDB := h0_sub C D B (fun Y hY ↦ by simp at hY ⊢; tauto)
      rw [collinear_iff_of_mem (Set.mem_insert A {B, C, D})] at hnc; rcases hnc with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · obtain ⟨r, hr⟩ := hv C (by simp); change C = r • v + A at hr
        exact Or.inr (Or.inl ((by simpa [hv0] using hr : C = A) ▸ left_mem_segment ℝ A B))
      · obtain ⟨b, hB⟩ := hv B (by simp); obtain ⟨c, hC⟩ := hv C (by simp)
        obtain ⟨d, hD⟩ := hv D (by simp)
        change B = b • v + A at hB; change C = c • v + A at hC; change D = d • v + A at hD
        rw [segment_eq_image] at hXAB hXCD
        rcases hXAB with ⟨t, ⟨ht0, ht1⟩, hXt⟩; rcases hXCD with ⟨s, ⟨hs0, hs1⟩, hXs⟩
        change (1 - t) • A + t • B = X at hXt; change (1 - s) • C + s • D = X at hXs
        have hX_param : (t * b) • v = ((1 - s) * c + s * d) • v := by
          have h1 : (1 - t) • A + t • B = (t * b) • v + A := by
            rw [hB]; apply plane_ext <;>
              (change (1 - t) * A _ + t * (b * v _ + A _) = t * b * v _ + A _; ring)
          have h2 : (1 - s) • C + s • D = ((1 - s) * c + s * d) • v + A := by
            rw [hC, hD]; apply plane_ext <;>
              (change (1 - s) * (c * v _ + A _) + s * (d * v _ + A _) =
                ((1 - s) * c + s * d) * v _ + A _; ring)
          exact add_right_cancel (h1 ▸ h2 ▸ hXt.trans hXs.symm)
        have hpeq : t * b = (1 - s) * c + s * d := by
          by_cases hvx : v 0 ≠ 0
          · exact mul_right_cancel₀ hvx (congr_arg (fun p : Plane ↦ p 0) hX_param)
          · push Not at hvx; exact mul_right_cancel₀ (fun hvy ↦ hv0 (plane_ext hvx hvy))
              (congr_arg (fun p : Plane ↦ p 1) hX_param)
        have hx0b : min 0 b ≤ t * b ∧ t * b ≤ max 0 b := by
          simpa using convex_mem_min_max (a := 0) (b := b) ht0 ht1
        have hxcd : min c d ≤ t * b ∧ t * b ≤ max c d := by
          simpa [hpeq] using convex_mem_min_max (a := c) (b := d) hs0 hs1
        have hA0 : (0 : ℝ) • v + A = A := by simp
        have hseg {P Q R : Plane} (ho : orient P Q R = 0) (hb : inBoundingBox P Q R) :
            R ∈ segment ℝ P Q :=
          (mem_segment_iff_orient_eq_zero_and_inBoundingBox P Q R).mpr ⟨ho, hb⟩
        rcases real_segment_inter_endpoint hx0b hxcd with hc_in | hd_in | ha_in | hb_in
        · have h := ray_inBoundingBox A v hc_in; rw [hA0, ← hB, ← hC] at h
          exact Or.inr (Or.inl (hseg hABC h))
        · have h := ray_inBoundingBox A v hd_in; rw [hA0, ← hB, ← hD] at h
          exact Or.inr (Or.inr (Or.inl (hseg hABD h)))
        · have h := ray_inBoundingBox A v ha_in; rw [hA0, ← hC, ← hD] at h
          exact Or.inr (Or.inr (Or.inr (Or.inl (hseg hCDA h))))
        · have h := ray_inBoundingBox A v hb_in; rw [← hB, ← hC, ← hD] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (hseg hCDB h))))
    · by_cases hXA : A = X
      · subst hXA; exact Or.inr (Or.inr (Or.inr (Or.inl hXCD)))
      · by_cases hXB : B = X
        · subst hXB; exact Or.inr (Or.inr (Or.inr (Or.inr hXCD)))
        · by_cases hXC : C = X
          · subst hXC; exact Or.inr (Or.inl hXAB)
          · by_cases hXD : D = X
            · subst hXD; exact Or.inr (Or.inr (Or.inl hXAB))
            · exact Or.inl <| (openSegment_inter_nonempty_iff_orient_mul_neg A B C D).mpr
                ⟨hnc, ⟨X, mem_openSegment_of_ne_left_right hXA hXB hXAB,
                  mem_openSegment_of_ne_left_right hXC hXD hXCD⟩⟩
  · rintro (hs | hC | hD | hA | hB)
    · obtain ⟨_, X, hXAB, hXCD⟩ := (openSegment_inter_nonempty_iff_orient_mul_neg A B C D).mp hs
      exact ⟨X, openSegment_subset_segment ℝ A B hXAB, openSegment_subset_segment ℝ C D hXCD⟩
    · exact ⟨C, hC, left_mem_segment ℝ C D⟩
    · exact ⟨D, hD, right_mem_segment ℝ C D⟩
    · exact ⟨A, left_mem_segment ℝ A B, hA⟩
    · exact ⟨B, right_mem_segment ℝ A B, hB⟩

/-! ### Open Cell Edges, Open Diagonals, and Segment Visibility Feasibility -/

private lemma nodeX_UL_eq (c : PlacedCell) : c.nodeX nodeUL = c.xMin := by
  change c.a - (1 - c.z) / 2 * c.t - c.z / 2 * c.s = c.a - ((1 - c.z) * c.t + c.z * c.s) / 2; ring
private lemma nodeY_UL_eq (c : PlacedCell) : c.nodeY nodeUL = c.yMax := by
  change c.b + (1 - c.z) / 2 * c.s + c.z / 2 * c.t = c.b + ((1 - c.z) * c.s + c.z * c.t) / 2; ring
private lemma nodeX_UR_eq (c : PlacedCell) : c.nodeX nodeUR = c.xMax := by
  change c.a + (1 - c.z) / 2 * c.t + c.z / 2 * c.s = c.a + ((1 - c.z) * c.t + c.z * c.s) / 2; ring
private lemma nodeY_UR_eq (c : PlacedCell) : c.nodeY nodeUR = c.yMax := nodeY_UL_eq c
private lemma nodeX_LR_eq (c : PlacedCell) : c.nodeX nodeLR = c.xMax := nodeX_UR_eq c
private lemma nodeY_LR_eq (c : PlacedCell) : c.nodeY nodeLR = c.yMin := by
  change c.b - (1 - c.z) / 2 * c.s - c.z / 2 * c.t = c.b - ((1 - c.z) * c.s + c.z * c.t) / 2; ring
private lemma nodeX_LL_eq (c : PlacedCell) : c.nodeX nodeLL = c.xMin := nodeX_UL_eq c
private lemma nodeY_LL_eq (c : PlacedCell) : c.nodeY nodeLL = c.yMin := nodeY_LR_eq c
private lemma node_UL_eq (c : PlacedCell) : c.node nodeUL = pt c.xMin c.yMax :=
  plane_ext (nodeX_UL_eq c) (nodeY_UL_eq c)
private lemma node_UR_eq (c : PlacedCell) : c.node nodeUR = pt c.xMax c.yMax :=
  plane_ext (nodeX_UR_eq c) (nodeY_UR_eq c)
private lemma node_LR_eq (c : PlacedCell) : c.node nodeLR = pt c.xMax c.yMin :=
  plane_ext (nodeX_LR_eq c) (nodeY_LR_eq c)
private lemma node_LL_eq (c : PlacedCell) : c.node nodeLL = pt c.xMin c.yMin :=
  plane_ext (nodeX_LL_eq c) (nodeY_LL_eq c)

/-- Open boundary edge `r : Fin 4` of a placed cell (`0 = edgeRight`, `1 = edgeBottom`,
`2 = edgeLeft`, `3 = edgeTop`). -/
noncomputable def PlacedCell.openEdge (c : PlacedCell) : Fin 4 → Set Plane
  | 0 => openSegment ℝ (c.node nodeUR) (c.node nodeLR)
  | 1 => openSegment ℝ (c.node nodeLL) (c.node nodeLR)
  | 2 => openSegment ℝ (c.node nodeUL) (c.node nodeLL)
  | 3 => openSegment ℝ (c.node nodeUL) (c.node nodeUR)

/-- First open diagonal of a placed cell, connecting `nodeUL` to `nodeLR`. -/
noncomputable def PlacedCell.openDiag₁ (c : PlacedCell) : Set Plane :=
  openSegment ℝ (c.node nodeUL) (c.node nodeLR)

/-- Second open diagonal of a placed cell, connecting `nodeUR` to `nodeLL`. -/
noncomputable def PlacedCell.openDiag₂ (c : PlacedCell) : Set Plane :=
  openSegment ℝ (c.node nodeUR) (c.node nodeLL)

private lemma openSeg_pt_vert_iff {x₀ lo hi : ℝ} (h : lo < hi) {p : Plane} :
    p ∈ openSegment ℝ (pt x₀ hi) (pt x₀ lo) ↔ p 0 = x₀ ∧ lo < p 1 ∧ p 1 < hi := by
  rw [openSegment_eq_image]; refine ⟨?_, fun ⟨hx, hylo, hyhi⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; dsimp only; rw [pt_smul, pt_smul, pt_add, pt_x, pt_y]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · have hpos := sub_pos.mpr h; refine ⟨(hi - p 1) / (hi - lo),
      ⟨div_pos (sub_pos.mpr hyhi) hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
    dsimp only; rw [pt_smul, pt_smul, pt_add]
    exact plane_ext (by rw [pt_x, hx]; ring) (by rw [pt_y]; field_simp [hpos.ne']; ring)
private lemma openSeg_pt_horiz_iff {lo hi y₀ : ℝ} (h : lo < hi) {p : Plane} :
    p ∈ openSegment ℝ (pt lo y₀) (pt hi y₀) ↔ p 1 = y₀ ∧ lo < p 0 ∧ p 0 < hi := by
  rw [openSegment_eq_image]; refine ⟨?_, fun ⟨hy, hxlo, hxhi⟩ ↦ ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; dsimp only; rw [pt_smul, pt_smul, pt_add, pt_x, pt_y]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · have hpos := sub_pos.mpr h; refine ⟨(p 0 - lo) / (hi - lo),
      ⟨div_pos (sub_pos.mpr hxlo) hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
    dsimp only; rw [pt_smul, pt_smul, pt_add]
    exact plane_ext (by rw [pt_x]; field_simp [hpos.ne']; ring) (by rw [pt_y, hy]; ring)
private lemma mem_openEdge_right_iff {c : PlacedCell} (hc : c.IsWellFormed) {p : Plane} :
    p ∈ c.openEdge edgeRight ↔ p 0 = c.xMax ∧ c.yMin < p 1 ∧ p 1 < c.yMax := by
  change p ∈ openSegment ℝ (c.node nodeUR) (c.node nodeLR) ↔ _
  rw [node_UR_eq, node_LR_eq]; exact openSeg_pt_vert_iff hc.yMin_lt_yMax
private lemma mem_openEdge_bottom_iff {c : PlacedCell} (hc : c.IsWellFormed) {p : Plane} :
    p ∈ c.openEdge edgeBottom ↔ p 1 = c.yMin ∧ c.xMin < p 0 ∧ p 0 < c.xMax := by
  change p ∈ openSegment ℝ (c.node nodeLL) (c.node nodeLR) ↔ _
  rw [node_LL_eq, node_LR_eq]; exact openSeg_pt_horiz_iff hc.xMin_lt_xMax
private lemma mem_openEdge_left_iff {c : PlacedCell} (hc : c.IsWellFormed) {p : Plane} :
    p ∈ c.openEdge edgeLeft ↔ p 0 = c.xMin ∧ c.yMin < p 1 ∧ p 1 < c.yMax := by
  change p ∈ openSegment ℝ (c.node nodeUL) (c.node nodeLL) ↔ _
  rw [node_UL_eq, node_LL_eq]; exact openSeg_pt_vert_iff hc.yMin_lt_yMax
private lemma mem_openEdge_top_iff {c : PlacedCell} (hc : c.IsWellFormed) {p : Plane} :
    p ∈ c.openEdge edgeTop ↔ p 1 = c.yMax ∧ c.xMin < p 0 ∧ p 0 < c.xMax := by
  change p ∈ openSegment ℝ (c.node nodeUL) (c.node nodeUR) ↔ _
  rw [node_UL_eq, node_UR_eq]; exact openSeg_pt_horiz_iff hc.xMin_lt_xMax

/-- Both open diagonals of a well-formed cell lie inside its open rectangular interior. -/
theorem PlacedCell.IsWellFormed.openDiag_subset_openRect {c : PlacedCell} (hc : c.IsWellFormed) :
    c.openDiag₁ ∪ c.openDiag₂ ⊆ c.openRect := by
  have hxlt := hc.xMin_lt_xMax; have hylt := hc.yMin_lt_yMax; rintro p (hp | hp)
  · change p ∈ openSegment ℝ (c.node nodeUL) (c.node nodeLR) at hp
    rw [node_UL_eq, node_LR_eq, openSegment_eq_image] at hp; rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only; rw [pt_smul, pt_smul, pt_add, PlacedCell.mem_openRect_iff, pt_x, pt_y]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · change p ∈ openSegment ℝ (c.node nodeUR) (c.node nodeLL) at hp
    rw [node_UR_eq, node_LL_eq, openSegment_eq_image] at hp; rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only; rw [pt_smul, pt_smul, pt_add, PlacedCell.mem_openRect_iff, pt_x, pt_y]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Obstacle-free open-segment feasibility: the open segment $(P, Q)$ is disjoint from the open
rectangular interior of every cell in the layout `L`. -/
def IsSegmentFeasible {ι : Type*} (L : ι → PlacedCell) (P Q : Plane) : Prop :=
  ∀ p : ι, Disjoint (openSegment ℝ P Q) (L p).openRect

theorem isSegmentFeasible_def {ι : Type*} (L : ι → PlacedCell) (P Q : Plane) :
    IsSegmentFeasible L P Q ↔ ∀ p : ι, Disjoint (openSegment ℝ P Q) (L p).openRect := Iff.rfl
@[simp, grind =] theorem isSegmentFeasible_iff {ι : Type*} {L : ι → PlacedCell} {P Q : Plane} :
    IsSegmentFeasible L P Q ↔ ∀ p : ι, Disjoint (openSegment ℝ P Q) (L p).openRect := Iff.rfl

/-- Symmetry of `IsSegmentFeasible` in the segment endpoints. -/
theorem IsSegmentFeasible.symm {ι : Type*} {L : ι → PlacedCell} {P Q : Plane}
    (h : IsSegmentFeasible L P Q) : IsSegmentFeasible L Q P := fun p ↦ openSegment_symm ℝ Q P ▸ h p

private lemma disjoint_openSegment_openRect_of_bdry_coord {c : PlacedCell} {A B : Plane}
    (h : (A 0 = c.xMin ∧ B 0 = c.xMin) ∨ (A 0 = c.xMax ∧ B 0 = c.xMax) ∨
      (A 1 = c.yMin ∧ B 1 = c.yMin) ∨ (A 1 = c.yMax ∧ B 1 = c.yMax)) :
    Disjoint (openSegment ℝ A B) c.openRect := by
  rw [Set.disjoint_left]; intro X hX ho; rw [openSegment_eq_image] at hX
  rcases hX with ⟨t, -, rfl⟩; rw [PlacedCell.mem_openRect_iff] at ho
  have hx : ((1 - t) • A + t • B) 0 = (1 - t) * A 0 + t * B 0 := rfl
  have hy : ((1 - t) • A + t • B) 1 = (1 - t) * A 1 + t * B 1 := rfl
  rw [hx, hy] at ho; rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    (rw [hA, hB] at ho; linarith [ho.1.1, ho.1.2, ho.2.1, ho.2.2])
private lemma door_active_bdry_coord {c : PlacedCell} (hc : c.IsWellFormed) {v : Fin 4}
    (hv : c.isActiveDoorCorner v) :
    (c.door 0 = c.xMin ∧ (c.node v.castSucc) 0 = c.xMin) ∨
      (c.door 0 = c.xMax ∧ (c.node v.castSucc) 0 = c.xMax) ∨
      (c.door 1 = c.yMin ∧ (c.node v.castSucc) 1 = c.yMin) ∨
      (c.door 1 = c.yMax ∧ (c.node v.castSucc) 1 = c.yMax) := by
  have hdR : c.lam qRight = 1 → c.door 0 = c.xMax := fun hq ↦ by
    rw [hc.door_eq_midpoint_qRight hq, node_UR_eq, node_LR_eq, pt_midpoint, pt_x]; ring
  have hdB : c.lam qBottom = 1 → c.door 1 = c.yMin := fun hq ↦ by
    rw [hc.door_eq_midpoint_qBottom hq, node_LR_eq, node_LL_eq, pt_midpoint, pt_y]; ring
  have hdL : c.lam qLeft = 1 → c.door 0 = c.xMin := fun hq ↦ by
    rw [hc.door_eq_midpoint_qLeft hq, node_UL_eq, node_LL_eq, pt_midpoint, pt_x]; ring
  have hdT : c.lam qTop = 1 → c.door 1 = c.yMax := fun hq ↦ by
    rw [hc.door_eq_midpoint_qTop hq, node_UL_eq, node_UR_eq, pt_midpoint, pt_y]; ring
  fin_cases v
  · exact hv.elim (fun hq ↦ Or.inr (Or.inr (Or.inr ⟨hdT hq, nodeY_UL_eq c⟩)))
      (fun hq ↦ Or.inl ⟨hdL hq, nodeX_UL_eq c⟩)
  · exact hv.elim (fun hq ↦ Or.inr (Or.inl ⟨hdR hq, nodeX_UR_eq c⟩))
      (fun hq ↦ Or.inr (Or.inr (Or.inr ⟨hdT hq, nodeY_UR_eq c⟩)))
  · exact hv.elim (fun hq ↦ Or.inr (Or.inr (Or.inl ⟨hdB hq, nodeY_LR_eq c⟩)))
      (fun hq ↦ Or.inr (Or.inl ⟨hdR hq, nodeX_LR_eq c⟩))
  · exact hv.elim (fun hq ↦ Or.inr (Or.inr (Or.inl ⟨hdB hq, nodeY_LL_eq c⟩)))
      (fun hq ↦ Or.inl ⟨hdL hq, nodeX_LL_eq c⟩)

/-- Every intra-cell adjacent segment (boundary edges and active door half-edges, including edges
shared with neighboring touching cells) is feasible in any `IsFeasibleLayout`. -/
theorem isSegmentFeasible_intraCellAdj {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {i : ι} {k l : Fin 5} (hadj : (L i).intraCellAdj k l) :
    IsSegmentFeasible L ((L i).node k) ((L i).node l) := by
  obtain ⟨hWF, hPair⟩ := isFeasibleLayout_iff.mp hL; have hci := hWF i; intro p
  by_cases hpi : i = p
  · subst hpi; apply disjoint_openSegment_openRect_of_bdry_coord
    rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, v, rfl, hv⟩ | ⟨rfl, v, rfl, hv⟩
    · exact Or.inr (Or.inr (Or.inr ⟨nodeY_UL_eq _, nodeY_UR_eq _⟩))
    · exact Or.inl ⟨nodeX_UL_eq _, nodeX_LL_eq _⟩
    · exact Or.inr (Or.inr (Or.inr ⟨nodeY_UR_eq _, nodeY_UL_eq _⟩))
    · exact Or.inr (Or.inl ⟨nodeX_UR_eq _, nodeX_LR_eq _⟩)
    · exact Or.inr (Or.inl ⟨nodeX_LR_eq _, nodeX_UR_eq _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨nodeY_LR_eq _, nodeY_LL_eq _⟩))
    · exact Or.inl ⟨nodeX_LL_eq _, nodeX_UL_eq _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨nodeY_LL_eq _, nodeY_LR_eq _⟩))
    · exact door_active_bdry_coord hci hv
    · exact (door_active_bdry_coord hci hv).imp And.symm
        (Or.imp And.symm (Or.imp And.symm And.symm))
  · have hdisj_cl : Disjoint (L i).closedRect (L p).openRect :=
      hci.closure_openRect ▸ (hPair hpi).closure_left (L p).isOpen_openRect
    exact hdisj_cl.mono_left <| (openSegment_subset_segment ℝ _ _).trans <|
      (L i).convex_closedRect.segment_subset (hci.node_mem_closedRect k) (hci.node_mem_closedRect l)

private noncomputable def entryTime (a b lo hi : ℝ) : ℝ :=
  if a < b then (lo - a) / (b - a) else if b < a then (hi - a) / (b - a) else -1
private noncomputable def exitTime (a b lo hi : ℝ) : ℝ :=
  if a < b then (hi - a) / (b - a) else if b < a then (lo - a) / (b - a) else 2
private lemma entry_exit_spec {a b lo hi t₀ : ℝ}
    (h₀ : lo < (1 - t₀) * a + t₀ * b ∧ (1 - t₀) * a + t₀ * b < hi) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((lo < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < hi) ↔
      entryTime a b lo hi < t ∧ t < exitTime a b lo hi)) ∧
    (∀ t : ℝ, entryTime a b lo hi ≤ t → t ≤ exitTime a b lo hi → 0 ≤ t → t ≤ 1 →
      lo ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ hi) ∧
    (0 ≤ entryTime a b lo hi → (1 - entryTime a b lo hi) * a + entryTime a b lo hi * b = lo ∨
      (1 - entryTime a b lo hi) * a + entryTime a b lo hi * b = hi) ∧
    (exitTime a b lo hi ≤ 1 → (1 - exitTime a b lo hi) * a + exitTime a b lo hi * b = lo ∨
      (1 - exitTime a b lo hi) * a + exitTime a b lo hi * b = hi) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hp := sub_pos.mpr hab
    have hent : entryTime a b lo hi = (lo - a) / (b - a) := by simp [entryTime, hab]
    have hext : exitTime a b lo hi = (hi - a) / (b - a) := by simp [exitTime, hab]
    refine ⟨fun t _ _ ↦ ?_, fun t hle hge _ _ ↦ ?_, fun _ ↦ Or.inl ?_, fun _ ↦ Or.inr ?_⟩
    · rw [hent, hext, div_lt_iff₀ hp, lt_div_iff₀ hp]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    · rw [hent, div_le_iff₀ hp] at hle; rw [hext, le_div_iff₀ hp] at hge
      exact ⟨by linarith, by linarith⟩
    · rw [hent]; field_simp [hp.ne']; ring
    · rw [hext]; field_simp [hp.ne']; ring
  · have hc : lo < a ∧ a < hi := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
    have hent : entryTime a a lo hi = -1 := by simp [entryTime]
    have hext : exitTime a a lo hi = 2 := by simp [exitTime]
    refine ⟨fun t _ _ ↦ ?_, fun t _ _ _ _ ↦ ?_, by rw [hent]; intro h; linarith,
      by rw [hext]; intro h; linarith⟩
    · rw [hent, hext, show (1 - t) * a + t * a = a by ring]
      exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ hc⟩
    · rw [show (1 - t) * a + t * a = a by ring]; exact ⟨hc.1.le, hc.2.le⟩
  · have hn := sub_neg.mpr hba; have hnlt := not_lt.mpr hba.le
    have hent : entryTime a b lo hi = (hi - a) / (b - a) := by simp [entryTime, hnlt, hba]
    have hext : exitTime a b lo hi = (lo - a) / (b - a) := by simp [exitTime, hnlt, hba]
    refine ⟨fun t _ _ ↦ ?_, fun t hle hge _ _ ↦ ?_, fun _ ↦ Or.inr ?_, fun _ ↦ Or.inl ?_⟩
    · rw [hent, hext, div_lt_iff_of_neg hn, lt_div_iff_of_neg hn]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    · rw [hent, div_le_iff_of_neg hn] at hle; rw [hext, le_div_iff_of_neg hn] at hge
      exact ⟨by linarith, by linarith⟩
    · rw [hent]; field_simp [hn.ne]; ring
    · rw [hext]; field_simp [hn.ne]; ring
private noncomputable def diagFun₁ (c : PlacedCell) (p : Plane) : ℝ :=
  (p 0 - c.xMin) * (c.yMax - c.yMin) + (p 1 - c.yMin) * (c.xMax - c.xMin) -
    (c.xMax - c.xMin) * (c.yMax - c.yMin)
private noncomputable def diagFun₂ (c : PlacedCell) (p : Plane) : ℝ :=
  (p 0 - c.xMin) * (c.yMax - c.yMin) - (p 1 - c.yMin) * (c.xMax - c.xMin)
private lemma diagFun₁_affine (c : PlacedCell) (A B : Plane) (s : ℝ) :
    diagFun₁ c ((1 - s) • A + s • B) = (1 - s) * diagFun₁ c A + s * diagFun₁ c B := by
  simp only [diagFun₁]; change (((1 - s) * A 0 + s * B 0) - c.xMin) * (c.yMax - c.yMin) +
    (((1 - s) * A 1 + s * B 1) - c.yMin) * (c.xMax - c.xMin) -
    (c.xMax - c.xMin) * (c.yMax - c.yMin) = _; ring
private lemma diagFun₂_affine (c : PlacedCell) (A B : Plane) (s : ℝ) :
    diagFun₂ c ((1 - s) • A + s • B) = (1 - s) * diagFun₂ c A + s * diagFun₂ c B := by
  simp only [diagFun₂]; change (((1 - s) * A 0 + s * B 0) - c.xMin) * (c.yMax - c.yMin) -
    (((1 - s) * A 1 + s * B 1) - c.yMin) * (c.xMax - c.xMin) = _; ring
private lemma mem_openDiag₁_of_diagFun₁_zero {c : PlacedCell} (hc : c.IsWellFormed)
    {p : Plane} (hp : p ∈ c.openRect) (hz : diagFun₁ c p = 0) : p ∈ c.openDiag₁ := by
  change p ∈ openSegment ℝ (c.node nodeUL) (c.node nodeLR)
  rw [node_UL_eq, node_LR_eq, openSegment_eq_image]; rw [PlacedCell.mem_openRect_iff] at hp
  have hw := sub_pos.mpr hc.xMin_lt_xMax; let s := (p 0 - c.xMin) / (c.xMax - c.xMin)
  refine ⟨s, ⟨div_pos (sub_pos.mpr hp.1.1) hw, (div_lt_one hw).mpr (by linarith [hp.1.2])⟩, ?_⟩
  dsimp only; rw [pt_smul, pt_smul, pt_add]
  exact plane_ext (by rw [pt_x]; simp only [s]; field_simp [hw.ne']; ring)
    (by rw [pt_y]; simp only [s]; simp only [diagFun₁] at hz; field_simp [hw.ne']; linarith)
private lemma mem_openDiag₂_of_diagFun₂_zero {c : PlacedCell} (hc : c.IsWellFormed)
    {p : Plane} (hp : p ∈ c.openRect) (hz : diagFun₂ c p = 0) : p ∈ c.openDiag₂ := by
  change p ∈ openSegment ℝ (c.node nodeUR) (c.node nodeLL)
  rw [node_UR_eq, node_LL_eq, openSegment_eq_image]; rw [PlacedCell.mem_openRect_iff] at hp
  have hw := sub_pos.mpr hc.xMin_lt_xMax; let s := (c.xMax - p 0) / (c.xMax - c.xMin)
  refine ⟨s, ⟨div_pos (sub_pos.mpr hp.1.2) hw, (div_lt_one hw).mpr (by linarith [hp.1.1])⟩, ?_⟩
  dsimp only; rw [pt_smul, pt_smul, pt_add]
  exact plane_ext (by rw [pt_x]; simp only [s]; field_simp [hw.ne']; ring)
    (by rw [pt_y]; simp only [s]; simp only [diagFun₂] at hz; field_simp [hw.ne']; linarith)
private lemma unitSquare_chord_x {ax ay bx by_ : ℝ}
    (hax : 0 ≤ ax ∧ ax ≤ 1) (hay : 0 ≤ ay ∧ ay ≤ 1) (hbx : 0 ≤ bx ∧ bx ≤ 1)
    (hby : 0 ≤ by_ ∧ by_ ≤ 1) (hmx : 0 < ax + bx ∧ ax + bx < 2) (hmy : 0 < ay + by_ ∧ ay + by_ < 2)
    (hAx : ax = 0 ∨ ax = 1) (hBb : bx = 0 ∨ bx = 1 ∨ by_ = 0 ∨ by_ = 1) :
    (ax + ay - 1 = 0 ∧ bx + by_ - 1 = 0) ∨
      (ax + ay - 1) * (bx + by_ - 1) < 0 ∨ (ax - ay) * (bx - by_) < 0 := by
  rcases hAx with rfl | rfl <;> rcases hBb with rfl | rfl | rfl | rfl <;> try (exfalso; linarith)
  · rcases lt_or_eq_of_le hay.2 with h1 | rfl <;> rcases lt_or_eq_of_le hby.1 with h2 | h2
    exacts [Or.inr (Or.inl (by nlinarith)), Or.inr (Or.inr (by rw [← h2]; nlinarith)),
      Or.inr (Or.inr (by nlinarith)), Or.inl (by rw [← h2]; norm_num)]
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inr (Or.inl (by nlinarith))
  · rcases lt_or_eq_of_le hay.1 with h1 | h1 <;> rcases lt_or_eq_of_le hby.2 with h2 | rfl
    exacts [Or.inr (Or.inl (by nlinarith)), Or.inr (Or.inr (by nlinarith)),
      Or.inr (Or.inr (by rw [← h1]; nlinarith)), Or.inl (by rw [← h1]; norm_num)]
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))
private lemma unitSquare_chord_diag_sign {ax ay bx by_ : ℝ}
    (hax : 0 ≤ ax ∧ ax ≤ 1) (hay : 0 ≤ ay ∧ ay ≤ 1) (hbx : 0 ≤ bx ∧ bx ≤ 1)
    (hby : 0 ≤ by_ ∧ by_ ≤ 1) (hmx : 0 < ax + bx ∧ ax + bx < 2) (hmy : 0 < ay + by_ ∧ ay + by_ < 2)
    (hAb : ax = 0 ∨ ax = 1 ∨ ay = 0 ∨ ay = 1) (hBb : bx = 0 ∨ bx = 1 ∨ by_ = 0 ∨ by_ = 1) :
    (ax + ay - 1 = 0 ∧ bx + by_ - 1 = 0) ∨
      (ax + ay - 1) * (bx + by_ - 1) < 0 ∨ (ax - ay) * (bx - by_) < 0 := by
  have hBb' : by_ = 0 ∨ by_ = 1 ∨ bx = 0 ∨ bx = 1 := by tauto
  rcases hAb with h | h | h | h
  · exact unitSquare_chord_x hax hay hbx hby hmx hmy (Or.inl h) hBb
  · exact unitSquare_chord_x hax hay hbx hby hmx hmy (Or.inr h) hBb
  · rcases unitSquare_chord_x hay hax hby hbx hmy hmx (Or.inl h) hBb' with ⟨h1, h2⟩ | h1 | h2
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inl (by nlinarith)),
      Or.inr (Or.inr (by nlinarith))]
  · rcases unitSquare_chord_x hay hax hby hbx hmy hmx (Or.inr h) hBb' with ⟨h1, h2⟩ | h1 | h2
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr (Or.inl (by nlinarith)),
      Or.inr (Or.inr (by nlinarith))]
private lemma norm_pair_bounds {a b lo hi : ℝ} (hlt : lo < hi) (ha : lo ≤ a ∧ a ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hm : lo < (a + b) / 2 ∧ (a + b) / 2 < hi) :
    (0 ≤ (a - lo) / (hi - lo) ∧ (a - lo) / (hi - lo) ≤ 1) ∧
      (0 ≤ (b - lo) / (hi - lo) ∧ (b - lo) / (hi - lo) ≤ 1) ∧
      (0 < (a - lo) / (hi - lo) + (b - lo) / (hi - lo) ∧
        (a - lo) / (hi - lo) + (b - lo) / (hi - lo) < 2) := by
  have hp := sub_pos.mpr hlt
  have hs : (a - lo) / (hi - lo) + (b - lo) / (hi - lo) = (a + b - 2 * lo) / (hi - lo) := by
    field_simp [hp.ne']; ring
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ha.1) hp.le, (div_le_one hp).mpr (by linarith)⟩,
    ⟨div_nonneg (sub_nonneg.mpr hb.1) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  rw [hs, div_pos_iff_of_pos_right hp, div_lt_iff₀ hp]; exact ⟨by linarith, by linarith⟩
private lemma bdry_chord_diag_sign {c : PlacedCell} (hc : c.IsWellFormed) {A B : Plane}
    (hA : A ∈ c.closedRect) (hB : B ∈ c.closedRect)
    (hAb : A 0 = c.xMin ∨ A 0 = c.xMax ∨ A 1 = c.yMin ∨ A 1 = c.yMax)
    (hBb : B 0 = c.xMin ∨ B 0 = c.xMax ∨ B 1 = c.yMin ∨ B 1 = c.yMax)
    (hmid : ((1 : ℝ) / 2) • A + ((1 : ℝ) / 2) • B ∈ c.openRect) :
    (diagFun₁ c A = 0 ∧ diagFun₁ c B = 0) ∨
      diagFun₁ c A * diagFun₁ c B < 0 ∨ diagFun₂ c A * diagFun₂ c B < 0 := by
  rw [PlacedCell.mem_closedRect_iff] at hA hB; rw [PlacedCell.mem_openRect_iff] at hmid
  have hmx_eq : (((1 : ℝ) / 2) • A + ((1 : ℝ) / 2) • B) 0 = (A 0 + B 0) / 2 := by
    change 1 / 2 * A 0 + 1 / 2 * B 0 = (A 0 + B 0) / 2; ring
  have hmy_eq : (((1 : ℝ) / 2) • A + ((1 : ℝ) / 2) • B) 1 = (A 1 + B 1) / 2 := by
    change 1 / 2 * A 1 + 1 / 2 * B 1 = (A 1 + B 1) / 2; ring
  rw [hmx_eq, hmy_eq] at hmid
  have hw := sub_pos.mpr hc.xMin_lt_xMax; have hh := sub_pos.mpr hc.yMin_lt_yMax
  obtain ⟨hax, hbx, hmx⟩ := norm_pair_bounds hc.xMin_lt_xMax hA.1 hB.1 hmid.1
  obtain ⟨hay, hby, hmy⟩ := norm_pair_bounds hc.yMin_lt_yMax hA.2 hB.2 hmid.2
  set ax := (A 0 - c.xMin) / (c.xMax - c.xMin); set ay := (A 1 - c.yMin) / (c.yMax - c.yMin)
  set bx := (B 0 - c.xMin) / (c.xMax - c.xMin); set by_ := (B 1 - c.yMin) / (c.yMax - c.yMin)
  have hf₁A : diagFun₁ c A = (ax + ay - 1) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) := by
    simp only [diagFun₁, ax, ay]; field_simp [hw.ne', hh.ne']
  have hf₁B : diagFun₁ c B = (bx + by_ - 1) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) := by
    simp only [diagFun₁, bx, by_]; field_simp [hw.ne', hh.ne']
  have hf₂A : diagFun₂ c A = (ax - ay) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) := by
    simp only [diagFun₂, ax, ay]; field_simp [hw.ne', hh.ne']
  have hf₂B : diagFun₂ c B = (bx - by_) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) := by
    simp only [diagFun₂, bx, by_]; field_simp [hw.ne', hh.ne']
  have hbd : ∀ {p : Plane}, (p 0 = c.xMin ∨ p 0 = c.xMax ∨ p 1 = c.yMin ∨ p 1 = c.yMax) →
      (p 0 - c.xMin) / (c.xMax - c.xMin) = 0 ∨ (p 0 - c.xMin) / (c.xMax - c.xMin) = 1 ∨
        (p 1 - c.yMin) / (c.yMax - c.yMin) = 0 ∨ (p 1 - c.yMin) / (c.yMax - c.yMin) = 1 := by
    rintro p (h | h | h | h); exacts [Or.inl (by simp [h]),
      Or.inr (Or.inl (by simp [h, div_self hw.ne'])), Or.inr (Or.inr (Or.inl (by simp [h]))),
      Or.inr (Or.inr (Or.inr (by simp [h, div_self hh.ne'])))]
  have hsq : 0 < ((c.xMax - c.xMin) * (c.yMax - c.yMin)) ^ 2 := sq_pos_of_pos (mul_pos hw hh)
  rcases unitSquare_chord_diag_sign hax hay hbx hby hmx hmy (hbd hAb) (hbd hBb) with
    ⟨hzA, hzB⟩ | hneg₁ | hneg₂
  · left; rw [hf₁A, hf₁B, hzA, hzB]; simp
  · right; left; rw [show diagFun₁ c A * diagFun₁ c B =
      ((ax + ay - 1) * (bx + by_ - 1)) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) ^ 2 by
      rw [hf₁A, hf₁B]; ring]; exact mul_neg_of_neg_of_pos hneg₁ hsq
  · right; right; rw [show diagFun₂ c A * diagFun₂ c B =
      ((ax - ay) * (bx - by_)) * ((c.xMax - c.xMin) * (c.yMax - c.yMin)) ^ 2 by
      rw [hf₂A, hf₂B]; ring]; exact mul_neg_of_neg_of_pos hneg₂ hsq
private lemma exists_entry_exit_chord {c : PlacedCell} {P Q : Plane}
    (hP : P ∉ c.openRect) (hQ : Q ∉ c.openRect) (hne : (openSegment ℝ P Q ∩ c.openRect).Nonempty) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 1 ∧
      (∀ t ∈ Set.Ioo t₁ t₂, (1 - t) • P + t • Q ∈ c.openRect) ∧
      ((1 - t₁) • P + t₁ • Q) ∈ c.closedRect ∧ ((1 - t₂) • P + t₂ • Q) ∈ c.closedRect ∧
      (((1 - t₁) • P + t₁ • Q) 0 = c.xMin ∨ ((1 - t₁) • P + t₁ • Q) 0 = c.xMax ∨
        ((1 - t₁) • P + t₁ • Q) 1 = c.yMin ∨ ((1 - t₁) • P + t₁ • Q) 1 = c.yMax) ∧
      (((1 - t₂) • P + t₂ • Q) 0 = c.xMin ∨ ((1 - t₂) • P + t₂ • Q) 0 = c.xMax ∨
        ((1 - t₂) • P + t₂ • Q) 1 = c.yMin ∨ ((1 - t₂) • P + t₂ • Q) 1 = c.yMax) := by
  rcases hne with ⟨X₀, hX₀seg, hX₀open⟩; rw [openSegment_eq_image] at hX₀seg
  rcases hX₀seg with ⟨t₀, ⟨ht₀0, ht₀1⟩, rfl⟩; rw [PlacedCell.mem_openRect_iff] at hX₀open
  have hx₀ : ((1 - t₀) • P + t₀ • Q) 0 = (1 - t₀) * P 0 + t₀ * Q 0 := rfl
  have hy₀ : ((1 - t₀) • P + t₀ • Q) 1 = (1 - t₀) * P 1 + t₀ * Q 1 := rfl
  rw [hx₀, hy₀] at hX₀open
  obtain ⟨hx_iff, hx_cl, hx_ent, hx_ext⟩ := entry_exit_spec hX₀open.1
  obtain ⟨hy_iff, hy_cl, hy_ent, hy_ext⟩ := entry_exit_spec hX₀open.2
  let t₁ := max (entryTime (P 0) (Q 0) c.xMin c.xMax) (entryTime (P 1) (Q 1) c.yMin c.yMax)
  let t₂ := min (exitTime (P 0) (Q 0) c.xMin c.xMax) (exitTime (P 1) (Q 1) c.yMin c.yMax)
  have ht₀_x := (hx_iff t₀ ht₀0.le ht₀1.le).mp hX₀open.1
  have ht₀_y := (hy_iff t₀ ht₀0.le ht₀1.le).mp hX₀open.2
  have ht₁_lt_t₀ : t₁ < t₀ := max_lt ht₀_x.1 ht₀_y.1
  have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀_x.2 ht₀_y.2
  have ht₁0 : 0 ≤ t₁ := by
    by_contra hlt; push Not at hlt; apply hP
    rw [PlacedCell.mem_openRect_iff, show P 0 = (1 - 0) * P 0 + 0 * Q 0 by ring,
      show P 1 = (1 - 0) * P 1 + 0 * Q 1 by ring, hx_iff 0 le_rfl zero_le_one,
      hy_iff 0 le_rfl zero_le_one]
    exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hlt, lt_trans ht₀0 ht₀_x.2⟩,
      ⟨lt_of_le_of_lt (le_max_right _ _) hlt, lt_trans ht₀0 ht₀_y.2⟩⟩
  have ht₂1 : t₂ ≤ 1 := by
    by_contra hgt; push Not at hgt; apply hQ
    rw [PlacedCell.mem_openRect_iff, show Q 0 = (1 - 1) * P 0 + 1 * Q 0 by ring,
      show Q 1 = (1 - 1) * P 1 + 1 * Q 1 by ring, hx_iff 1 zero_le_one le_rfl,
      hy_iff 1 zero_le_one le_rfl]
    exact ⟨⟨lt_trans ht₀_x.1 ht₀1, lt_of_lt_of_le hgt (min_le_left _ _)⟩,
      ⟨lt_trans ht₀_y.1 ht₀1, lt_of_lt_of_le hgt (min_le_right _ _)⟩⟩
  refine ⟨t₁, t₂, ht₁0, lt_trans ht₁_lt_t₀ ht₀_lt_t₂, ht₂1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨ht1, ht2⟩; rw [PlacedCell.mem_openRect_iff]
    have hxt : ((1 - t) • P + t • Q) 0 = (1 - t) * P 0 + t * Q 0 := rfl
    have hyt : ((1 - t) • P + t • Q) 1 = (1 - t) * P 1 + t * Q 1 := rfl
    rw [hxt, hyt, hx_iff t (by linarith) (by linarith), hy_iff t (by linarith) (by linarith)]
    exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) ht1, lt_of_lt_of_le ht2 (min_le_left _ _)⟩,
      ⟨lt_of_le_of_lt (le_max_right _ _) ht1, lt_of_lt_of_le ht2 (min_le_right _ _)⟩⟩
  · exact PlacedCell.mem_closedRect_iff.mpr
      ⟨hx_cl t₁ (le_max_left _ _) (le_trans (by linarith) (min_le_left _ _)) ht₁0 (by linarith),
       hy_cl t₁ (le_max_right _ _) (le_trans (by linarith) (min_le_right _ _)) ht₁0 (by linarith)⟩
  · exact PlacedCell.mem_closedRect_iff.mpr
      ⟨hx_cl t₂ (le_trans (le_max_left _ _) (by linarith)) (min_le_left _ _) (by linarith) ht₂1,
       hy_cl t₂ (le_trans (le_max_right _ _) (by linarith)) (min_le_right _ _) (by linarith) ht₂1⟩
  · rcases max_cases (entryTime (P 0) (Q 0) c.xMin c.xMax)
      (entryTime (P 1) (Q 1) c.yMin c.yMax) with ⟨heq, -⟩ | ⟨heq, -⟩
    · have h : t₁ = _ := heq; rw [h] at ht₁0 ⊢; exact (hx_ent ht₁0).imp id Or.inl
    · have h : t₁ = _ := heq; rw [h] at ht₁0 ⊢; exact Or.inr (Or.inr (hy_ent ht₁0))
  · rcases min_cases (exitTime (P 0) (Q 0) c.xMin c.xMax)
      (exitTime (P 1) (Q 1) c.yMin c.yMax) with ⟨heq, -⟩ | ⟨heq, -⟩
    · have h : t₂ = _ := heq; rw [h] at ht₂1 ⊢; exact (hx_ext ht₂1).imp id Or.inl
    · have h : t₂ = _ := heq; rw [h] at ht₂1 ⊢; exact Or.inr (Or.inr (hy_ext ht₂1))

/-- When neither endpoint $P$ nor $Q$ lies in the open interior `c.openRect` of a well-formed cell,
the open segment $(P, Q)$ enters `c.openRect` if and only if it intersects one of the two open
diagonals `c.openDiag₁` or `c.openDiag₂`. -/
theorem openSegment_inter_openRect_nonempty_iff_openDiag {c : PlacedCell} (hc : c.IsWellFormed)
    {P Q : Plane} (hP : P ∉ c.openRect) (hQ : Q ∉ c.openRect) :
    (openSegment ℝ P Q ∩ c.openRect).Nonempty ↔
      (openSegment ℝ P Q ∩ (c.openDiag₁ ∪ c.openDiag₂)).Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨X, hXseg, hXdiag⟩ ↦ ⟨X, hXseg, hc.openDiag_subset_openRect hXdiag⟩⟩
  obtain ⟨t₁, t₂, ht₁0, ht₁₂, ht₂1, hIoo, hAcl, hBcl, hAb, hBb⟩ := exists_entry_exit_chord hP hQ hne
  obtain ⟨A, hAeq⟩ : ∃ A : Plane, A = (1 - t₁) • P + t₁ • Q := ⟨_, rfl⟩
  obtain ⟨B, hBeq⟩ : ∃ B : Plane, B = (1 - t₂) • P + t₂ • Q := ⟨_, rfl⟩
  rw [← hAeq] at hAcl hAb; rw [← hBeq] at hBcl hBb
  have hconv : ∀ s : ℝ, (1 - s) • A + s • B =
      (1 - ((1 - s) * t₁ + s * t₂)) • P + ((1 - s) * t₁ + s * t₂) • Q := fun s ↦ by
    rw [hAeq, hBeq]; apply plane_ext <;>
      (change (1 - s) * ((1 - t₁) * P _ + t₁ * Q _) + s * ((1 - t₂) * P _ + t₂ * Q _) =
        (1 - ((1 - s) * t₁ + s * t₂)) * P _ + ((1 - s) * t₁ + s * t₂) * Q _; ring)
  have hmid_open : ((1 : ℝ) / 2) • A + ((1 : ℝ) / 2) • B ∈ c.openRect := by
    have heq := hconv (1 / 2); rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at heq; rw [heq]
    exact hIoo ((1 / 2) * t₁ + (1 / 2) * t₂) ⟨by linarith, by linarith⟩
  have hstep : ∀ (f : Plane → ℝ) (D : Set Plane),
      (∀ s : ℝ, f ((1 - s) • A + s • B) = (1 - s) * f A + s * f B) →
      (∀ {p : Plane}, p ∈ c.openRect → f p = 0 → p ∈ D) →
      f A * f B < 0 → ∃ X ∈ openSegment ℝ P Q, X ∈ D := by
    intro f D haff hD hneg; obtain ⟨hd, hs0, hs1⟩ := ratio_mem_Ioo_of_mul_neg hneg
    set s := f A / (f A - f B); set t := (1 - s) * t₁ + s * t₂
    have ht_mem : t ∈ Set.Ioo t₁ t₂ := ⟨by nlinarith, by nlinarith⟩
    refine ⟨(1 - t) • P + t • Q, by
      rw [openSegment_eq_image]
      exact ⟨t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, rfl⟩, hD (hIoo t ht_mem) ?_⟩
    rw [← hconv s, haff]; simp only [s]; field_simp [hd]; ring
  rcases bdry_chord_diag_sign hc hAcl hBcl hAb hBb hmid_open with ⟨hzA, hzB⟩ | hneg₁ | hneg₂
  · set t := (1 - (1 / 2 : ℝ)) * t₁ + (1 / 2 : ℝ) * t₂ with ht_def
    have ht_mem : t ∈ Set.Ioo t₁ t₂ := ⟨by linarith [ht_def], by linarith [ht_def]⟩
    refine ⟨(1 - t) • P + t • Q, by rw [openSegment_eq_image]; exact
      ⟨t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, rfl⟩, Or.inl ?_⟩
    exact mem_openDiag₁_of_diagFun₁_zero hc (hIoo t ht_mem)
      (by rw [← hconv (1 / 2), diagFun₁_affine, hzA, hzB]; ring)
  · obtain ⟨X, hX, hD⟩ := hstep (diagFun₁ c) c.openDiag₁ (diagFun₁_affine c A B)
      (mem_openDiag₁_of_diagFun₁_zero hc) hneg₁; exact ⟨X, hX, Or.inl hD⟩
  · obtain ⟨X, hX, hD⟩ := hstep (diagFun₂ c) c.openDiag₂ (diagFun₂_affine c A B)
      (mem_openDiag₂_of_diagFun₂_zero hc) hneg₂; exact ⟨X, hX, Or.inr hD⟩

/-! ### Algebraic Edge-Crossing System, Soundness, Errata Counterexamples, and Exact Penalty -/

/-- Exact two-equation affine line-intersection system coupling the line through $P$ and $Q$ with
boundary edge `r : Fin 4` of cell `cp` (`0 = edgeRight`, `1 = edgeBottom`, `2 = edgeLeft`,
`3 = edgeTop`). -/
noncomputable def EdgeLineEqs (P Q : Plane) (cp : PlacedCell) (r : Fin 4)
    (gamma delta : ℝ) : Prop :=
  match r with
  | 0 => cp.nodeX nodeUR = gamma * P 0 + (1 - gamma) * Q 0 ∧
      gamma * P 1 + (1 - gamma) * Q 1 = delta * cp.nodeY nodeUR + (1 - delta) * cp.nodeY nodeLR
  | 1 => cp.nodeY nodeLL = delta * P 1 + (1 - delta) * Q 1 ∧
      delta * P 0 + (1 - delta) * Q 0 = gamma * cp.nodeX nodeLL + (1 - gamma) * cp.nodeX nodeLR
  | 2 => cp.nodeX nodeUL = gamma * P 0 + (1 - gamma) * Q 0 ∧
      gamma * P 1 + (1 - gamma) * Q 1 = delta * cp.nodeY nodeUL + (1 - delta) * cp.nodeY nodeLL
  | 3 => cp.nodeY nodeUL = delta * P 1 + (1 - delta) * Q 1 ∧
      delta * P 0 + (1 - delta) * Q 0 = gamma * cp.nodeX nodeUL + (1 - gamma) * cp.nodeX nodeUR

@[simp, grind =] theorem edgeLineEqs_right {P Q : Plane} {cp : PlacedCell} {gamma delta : ℝ} :
    EdgeLineEqs P Q cp edgeRight gamma delta ↔ cp.nodeX nodeUR = gamma * P 0 + (1 - gamma) * Q 0 ∧
      gamma * P 1 + (1 - gamma) * Q 1 = delta * cp.nodeY nodeUR + (1 - delta) * cp.nodeY nodeLR :=
  Iff.rfl
@[simp, grind =] theorem edgeLineEqs_bottom {P Q : Plane} {cp : PlacedCell} {gamma delta : ℝ} :
    EdgeLineEqs P Q cp edgeBottom gamma delta ↔ cp.nodeY nodeLL = delta * P 1 + (1 - delta) * Q 1 ∧
      delta * P 0 + (1 - delta) * Q 0 = gamma * cp.nodeX nodeLL + (1 - gamma) * cp.nodeX nodeLR :=
  Iff.rfl
@[simp, grind =] theorem edgeLineEqs_left {P Q : Plane} {cp : PlacedCell} {gamma delta : ℝ} :
    EdgeLineEqs P Q cp edgeLeft gamma delta ↔ cp.nodeX nodeUL = gamma * P 0 + (1 - gamma) * Q 0 ∧
      gamma * P 1 + (1 - gamma) * Q 1 = delta * cp.nodeY nodeUL + (1 - delta) * cp.nodeY nodeLL :=
  Iff.rfl
@[simp, grind =] theorem edgeLineEqs_top {P Q : Plane} {cp : PlacedCell} {gamma delta : ℝ} :
    EdgeLineEqs P Q cp edgeTop gamma delta ↔ cp.nodeY nodeUL = delta * P 1 + (1 - delta) * Q 1 ∧
      delta * P 0 + (1 - delta) * Q 0 = gamma * cp.nodeX nodeUL + (1 - gamma) * cp.nodeX nodeUR :=
  Iff.rfl

/-- Big-$M$ binary indicator and penalty system testing whether $(\gamma, \delta) \in (0, 1)^2$ and
assigning penalty `mPen = m * M`. -/
def BigMEdgeIndicator (M gamma delta u v w zAux m mPen : ℝ) : Prop :=
  1 - gamma - u * M ≤ 0 ∧ gamma - v * M ≤ 0 ∧ 1 - delta - w * M ≤ 0 ∧ delta - zAux * M ≤ 0 ∧
    u + v + w + zAux ≤ 3 + m ∧ mPen = m * M ∧
    IsBinaryVal u ∧ IsBinaryVal v ∧ IsBinaryVal w ∧ IsBinaryVal zAux ∧ IsBinaryVal m

theorem bigMEdgeIndicator_def (M gamma delta u v w zAux m mPen : ℝ) :
    BigMEdgeIndicator M gamma delta u v w zAux m mPen ↔
      1 - gamma - u * M ≤ 0 ∧ gamma - v * M ≤ 0 ∧ 1 - delta - w * M ≤ 0 ∧ delta - zAux * M ≤ 0 ∧
        u + v + w + zAux ≤ 3 + m ∧ mPen = m * M ∧
        IsBinaryVal u ∧ IsBinaryVal v ∧ IsBinaryVal w ∧ IsBinaryVal zAux ∧ IsBinaryVal m := Iff.rfl
@[simp, grind =] theorem bigMEdgeIndicator_iff {M gamma delta u v w zAux m mPen : ℝ} :
    BigMEdgeIndicator M gamma delta u v w zAux m mPen ↔
      1 - gamma - u * M ≤ 0 ∧ gamma - v * M ≤ 0 ∧ 1 - delta - w * M ≤ 0 ∧ delta - zAux * M ≤ 0 ∧
        u + v + w + zAux ≤ 3 + m ∧ mPen = m * M ∧
        IsBinaryVal u ∧ IsBinaryVal v ∧ IsBinaryVal w ∧ IsBinaryVal zAux ∧ IsBinaryVal m := Iff.rfl

/-- Soundness of `BigMEdgeIndicator`: whenever $(\gamma, \delta) \in (0, 1)^2$, all four auxiliary
binary indicators and the crossing indicator `m` are forced to `1`, yielding `mPen = M`. -/
theorem BigMEdgeIndicator.mPen_eq_M_of_unit_open {M gamma delta u v w zAux m mPen : ℝ}
    (hopen : 0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1)
    (hBM : BigMEdgeIndicator M gamma delta u v w zAux m mPen) :
    u = 1 ∧ v = 1 ∧ w = 1 ∧ zAux = 1 ∧ m = 1 ∧ mPen = M := by
  rcases hBM with ⟨hu, hv, hw, hz, hsum, hmPen, hbu, hbv, hbw, hbz, hbm⟩
  have hu1 : u = 1 := hbu.resolve_left fun h0 ↦ by rw [h0] at hu; linarith
  have hv1 : v = 1 := hbv.resolve_left fun h0 ↦ by rw [h0] at hv; linarith
  have hw1 : w = 1 := hbw.resolve_left fun h0 ↦ by rw [h0] at hw; linarith
  have hz1 : zAux = 1 := hbz.resolve_left fun h0 ↦ by rw [h0] at hz; linarith
  have hm1 : m = 1 := hbm.resolve_left fun h0 ↦ by linarith
  exact ⟨hu1, hv1, hw1, hz1, hm1, by rw [hmPen, hm1, one_mul]⟩

/-- Feasibility of zero penalty outside $(0, 1)^2$: when $M \ge 1$ bounds $\gamma, \delta \in
[1 - M, M]$ and $(\gamma, \delta) \notin (0, 1)^2$, there exist binary indicators realizing
`m = 0` and `mPen = 0`. -/
theorem exists_bigMEdgeIndicator_zero_of_not_unit_open {M gamma delta : ℝ}
    (hM : 1 ≤ M) (hg : 1 - M ≤ gamma ∧ gamma ≤ M) (hd : 1 - M ≤ delta ∧ delta ≤ M)
    (hnot : ¬ (0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1)) :
    ∃ u v w zAux : ℝ, BigMEdgeIndicator M gamma delta u v w zAux 0 0 := by
  refine ⟨if 1 ≤ gamma then 0 else 1, if gamma ≤ 0 then 0 else 1,
    if 1 ≤ delta then 0 else 1, if delta ≤ 0 then 0 else 1, ?_⟩
  rw [bigMEdgeIndicator_iff]; split_ifs <;> first
    | exact absurd ⟨by linarith, by linarith, by linarith, by linarith⟩ hnot
    | refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num, by ring,
        by simp, by simp, by simp, by simp, isBinaryVal_zero⟩

/-- Feasibility of penalty `M` inside $(0, 1)^2$: when $M \ge 1$ and $(\gamma, \delta) \in
(0, 1)^2$, setting all binary indicators to `1` satisfies `BigMEdgeIndicator` with `mPen = M`. -/
theorem exists_bigMEdgeIndicator_M_of_unit_open {M gamma delta : ℝ}
    (hM : 1 ≤ M) (hopen : 0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1) :
    BigMEdgeIndicator M gamma delta 1 1 1 1 1 M :=
  bigMEdgeIndicator_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith, by norm_num,
    by ring, isBinaryVal_one, isBinaryVal_one, isBinaryVal_one, isBinaryVal_one, isBinaryVal_one⟩

private lemma affine_weight_eq_iff {a b y w : ℝ} (hab : a ≠ b) :
    y = w * a + (1 - w) * b ↔ w = (y - b) / (a - b) := by
  have hs := sub_ne_zero.mpr hab
  exact ⟨fun h ↦ by field_simp [hs]; linarith, fun h ↦ by rw [h]; field_simp [hs]; ring⟩
private lemma unit_open_iff_affine_between {lo hi w : ℝ} (hlt : lo < hi) :
    (0 < w ∧ w < 1) ↔ (lo < w * hi + (1 - w) * lo ∧ w * hi + (1 - w) * lo < hi) := by
  have hp := sub_pos.mpr hlt; rw [show w * hi + (1 - w) * lo = lo + w * (hi - lo) by ring]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
private lemma unit_open_iff_affine_between_rev {lo hi w : ℝ} (hlt : lo < hi) :
    (0 < w ∧ w < 1) ↔ (lo < w * lo + (1 - w) * hi ∧ w * lo + (1 - w) * hi < hi) := by
  have hp := sub_pos.mpr hlt; rw [show w * lo + (1 - w) * hi = hi - w * (hi - lo) by ring]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
private lemma exists_perturbation_max {px qx py qy xMin xMax yMin yMax t₀ : ℝ}
    (hxne : px ≠ qx) (hxlt : xMin < xMax) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : (1 - t₀) * px + t₀ * qx = xMax)
    (hy₀ : yMin < (1 - t₀) * py + t₀ * qy ∧ (1 - t₀) * py + t₀ * qy < yMax) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (xMin < (1 - t) * px + t * qx ∧ (1 - t) * px + t * qx < xMax) ∧
      (yMin < (1 - t) * py + t * qy ∧ (1 - t) * py + t * qy < yMax) := by
  set y₀ := (1 - t₀) * py + t₀ * qy; have hDx := abs_pos.mpr (sub_ne_zero.mpr hxne.symm)
  let N := min (min (t₀ / 2) ((1 - t₀) / 2))
    (min ((xMax - xMin) / 2) (min (y₀ - yMin) (yMax - y₀) / 2))
  let D := |qx - px| + |qy - py| + 1
  have hN : 0 < N := lt_min (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    (lt_min (by linarith) (div_pos (lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2]))
      zero_lt_two))
  have hD : 0 < D := by simp only [D]; positivity
  let ε := N / D; have hε_pos := div_pos hN hD; have hεD := div_mul_cancel₀ N hD.ne'
  have hε_le_N : ε ≤ N := by
    nlinarith [show 1 ≤ D by simp only [D]; linarith [abs_nonneg (qx - px), abs_nonneg (qy - py)]]
  have hNt₀ : N ≤ t₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hN1t₀ : N ≤ (1 - t₀) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hNx : ε * |qx - px| < (xMax - xMin) / 2 := by
    have : |qx - px| < D := by simp only [D]; linarith [abs_nonneg (qy - py)]
    linarith [show ε * |qx - px| < ε * D by nlinarith,
      le_trans (min_le_right _ _) (min_le_left _ _) |>.trans' hεD.le]
  have hNy : ε * |qy - py| < min (y₀ - yMin) (yMax - y₀) / 2 := by
    have : |qy - py| < D := by simp only [D]; linarith [abs_nonneg (qx - px)]
    linarith [show ε * |qy - py| < ε * D by nlinarith,
      le_trans (min_le_right _ _) (min_le_right _ _) |>.trans' hεD.le]
  let sgn : ℝ := if px < qx then -1 else 1
  have hsgn : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hmul : sgn * (qx - px) = -|qx - px| := by
    simp only [sgn]; split_ifs with h
    · rw [abs_of_pos (sub_pos.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]; ring
  obtain ⟨hs1, hs2⟩ := abs_le.mp hsgn.le
  have hdiff : |(1 - (t₀ + sgn * ε)) * py + (t₀ + sgn * ε) * qy - y₀| = ε * |qy - py| := by
    rw [show (1 - (t₀ + sgn * ε)) * py + (t₀ + sgn * ε) * qy - y₀ = sgn * ε * (qy - py) by
      simp only [y₀]; ring, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
  obtain ⟨hy1, hy2⟩ := abs_lt.mp (hdiff ▸ hNy)
  refine ⟨t₀ + sgn * ε, ⟨by nlinarith, by nlinarith⟩, ?_,
    ⟨by linarith [min_le_left (y₀ - yMin) (yMax - y₀)],
      by linarith [min_le_right (y₀ - yMin) (yMax - y₀)]⟩⟩
  rw [show (1 - (t₀ + sgn * ε)) * px + (t₀ + sgn * ε) * qx = xMax - ε * |qx - px| by
    linear_combination hx₀ + ε * hmul]; exact ⟨by linarith, by nlinarith⟩
private lemma exists_perturbation_in_open_box {px qx py qy xMin xMax yMin yMax t₀ : ℝ}
    (hxne : px ≠ qx) (hxlt : xMin < xMax) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : (1 - t₀) * px + t₀ * qx = xMax ∨ (1 - t₀) * px + t₀ * qx = xMin)
    (hy₀ : yMin < (1 - t₀) * py + t₀ * qy ∧ (1 - t₀) * py + t₀ * qy < yMax) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (xMin < (1 - t) * px + t * qx ∧ (1 - t) * px + t * qx < xMax) ∧
      (yMin < (1 - t) * py + t * qy ∧ (1 - t) * py + t * qy < yMax) := by
  rcases hx₀ with hmax | hmin
  · exact exists_perturbation_max hxne hxlt ht₀ hmax hy₀
  · obtain ⟨t, ht, hxt, hyt⟩ := exists_perturbation_max (fun h ↦ hxne (neg_inj.mp h))
      (neg_lt_neg hxlt) ht₀ (by linarith : (1 - t₀) * -px + t₀ * -qx = -xMin) hy₀
    exact ⟨t, ht, ⟨by linarith [hxt.2], by linarith [hxt.1]⟩, hyt⟩
private lemma affine_edge_sys {pa qa pb qb bMin bMax aB b1 b2 : ℝ}
    (ha : pa ≠ qa) (hb_lt : bMin < bMax)
    (hb_ends : (b1 = bMax ∧ b2 = bMin) ∨ (b1 = bMin ∧ b2 = bMax)) :
    (∀ w1 w2 : ℝ, (aB = w1 * pa + (1 - w1) * qa ∧
        w1 * pb + (1 - w1) * qb = w2 * b1 + (1 - w2) * b2) ↔
      w1 = (aB - qa) / (pa - qa) ∧ w2 = ((w1 * pb + (1 - w1) * qb) - b2) / (b1 - b2)) ∧
    (∀ w1 w2 : ℝ, (aB = w1 * pa + (1 - w1) * qa ∧
        w1 * pb + (1 - w1) * qb = w2 * b1 + (1 - w2) * b2) →
      ((0 < w1 ∧ w1 < 1 ∧ 0 < w2 ∧ w2 < 1) ↔
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * pa + t * qa = aB ∧
          bMin < (1 - t) * pb + t * qb ∧ (1 - t) * pb + t * qb < bMax)) := by
  have hb_ne : b1 ≠ b2 := by
    rcases hb_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hb_lt.ne', hb_lt.ne]
  have hb_iff : ∀ w : ℝ, (0 < w ∧ w < 1) ↔
      (bMin < w * b1 + (1 - w) * b2 ∧ w * b1 + (1 - w) * b2 < bMax) := fun w ↦ by
    rcases hb_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact unit_open_iff_affine_between hb_lt
    · exact unit_open_iff_affine_between_rev hb_lt
  refine ⟨fun w1 w2 ↦ by rw [affine_weight_eq_iff ha, affine_weight_eq_iff hb_ne],
    fun w1 w2 hw ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hw1_0, hw1_1, hw2_0, hw2_1⟩
    have hb_in := (hb_iff w2).mp ⟨hw2_0, hw2_1⟩; rw [← hw.2] at hb_in
    exact ⟨1 - w1, ⟨by linarith, by linarith⟩, by linarith [hw.1],
      by linarith [hb_in.1], by linarith [hb_in.2]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, hat, hbt1, hbt2⟩
    have hw1 : w1 = 1 - t := by
      linarith [(affine_weight_eq_iff ha).mp hw.1,
        (affine_weight_eq_iff ha).mp (by linarith : aB = (1 - t) * pa + (1 - (1 - t)) * qa)]
    have hw2 := (hb_iff w2).mpr (by rw [← hw.2, hw1]; exact ⟨by linarith, by linarith⟩)
    exact ⟨by linarith, by linarith, hw2.1, hw2.2⟩
private lemma edge_vert_core {P Q : Plane} {cp : PlacedCell} {r : Fin 4} {xB : ℝ}
    (hcp : cp.IsWellFormed) (hx : P 0 ≠ Q 0) (hxB : xB = cp.xMax ∨ xB = cp.xMin)
    (heq_iff : ∀ g d : ℝ, EdgeLineEqs P Q cp r g d ↔
      xB = g * P 0 + (1 - g) * Q 0 ∧ g * P 1 + (1 - g) * Q 1 = d * cp.yMax + (1 - d) * cp.yMin)
    (hedge_iff : ∀ p : Plane, p ∈ cp.openEdge r ↔ p 0 = xB ∧ cp.yMin < p 1 ∧ p 1 < cp.yMax) :
    (∃! gd : ℝ × ℝ, EdgeLineEqs P Q cp r gd.1 gd.2) ∧
      (∀ gamma delta : ℝ, EdgeLineEqs P Q cp r gamma delta →
        ((0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1) ↔
          (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty)) ∧
      ((openSegment ℝ P Q ∩ cp.openEdge r).Nonempty →
        (openSegment ℝ P Q ∩ cp.openRect).Nonempty) := by
  obtain ⟨hsys, hopen⟩ := affine_edge_sys (aB := xB) (pb := P 1) (qb := Q 1) hx
    hcp.yMin_lt_yMax (Or.inl ⟨rfl, rfl⟩)
  have hseg : (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * P 0 + t * Q 0 = xB ∧
        cp.yMin < (1 - t) * P 1 + t * Q 1 ∧ (1 - t) * P 1 + t * Q 1 < cp.yMax := by
    simp only [Set.Nonempty, Set.mem_inter_iff, openSegment_eq_image, Set.mem_image, hedge_iff]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, h⟩⟩
  let g₀ := (xB - Q 0) / (P 0 - Q 0)
  let d₀ := ((g₀ * P 1 + (1 - g₀) * Q 1) - cp.yMin) / (cp.yMax - cp.yMin)
  refine ⟨⟨(g₀, d₀), (heq_iff _ _).mpr ((hsys _ _).mpr ⟨rfl, rfl⟩), fun ⟨g, d⟩ hgd ↦ ?_⟩,
    fun g d hgd ↦ (hopen g d ((heq_iff g d).mp hgd)).trans hseg.symm, fun hne ↦ ?_⟩
  · obtain ⟨hg, hd⟩ := (hsys g d).mp ((heq_iff g d).mp hgd); ext <;> simp [g₀, d₀, hg, hd]
  · obtain ⟨t₀, ht₀, hx₀, hy₀⟩ := hseg.mp hne
    obtain ⟨t, ht, hxt, hyt⟩ := exists_perturbation_in_open_box hx hcp.xMin_lt_xMax ht₀
      (hxB.imp (hx₀.trans ·) (hx₀.trans ·)) hy₀
    exact ⟨(1 - t) • P + t • Q, by rw [openSegment_eq_image]; exact ⟨t, ht, rfl⟩,
      PlacedCell.mem_openRect_iff.mpr ⟨hxt, hyt⟩⟩
private lemma edge_horiz_core {P Q : Plane} {cp : PlacedCell} {r : Fin 4} {yB : ℝ}
    (hcp : cp.IsWellFormed) (hy : P 1 ≠ Q 1) (hyB : yB = cp.yMax ∨ yB = cp.yMin)
    (heq_iff : ∀ g d : ℝ, EdgeLineEqs P Q cp r g d ↔
      yB = d * P 1 + (1 - d) * Q 1 ∧ d * P 0 + (1 - d) * Q 0 = g * cp.xMin + (1 - g) * cp.xMax)
    (hedge_iff : ∀ p : Plane, p ∈ cp.openEdge r ↔ p 1 = yB ∧ cp.xMin < p 0 ∧ p 0 < cp.xMax) :
    (∃! gd : ℝ × ℝ, EdgeLineEqs P Q cp r gd.1 gd.2) ∧
      (∀ gamma delta : ℝ, EdgeLineEqs P Q cp r gamma delta →
        ((0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1) ↔
          (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty)) ∧
      ((openSegment ℝ P Q ∩ cp.openEdge r).Nonempty →
        (openSegment ℝ P Q ∩ cp.openRect).Nonempty) := by
  obtain ⟨hsys, hopen⟩ := affine_edge_sys (aB := yB) (pb := P 0) (qb := Q 0) hy
    hcp.xMin_lt_xMax (Or.inr ⟨rfl, rfl⟩)
  have hseg : (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * P 1 + t * Q 1 = yB ∧
        cp.xMin < (1 - t) * P 0 + t * Q 0 ∧ (1 - t) * P 0 + t * Q 0 < cp.xMax := by
    simp only [Set.Nonempty, Set.mem_inter_iff, openSegment_eq_image, Set.mem_image, hedge_iff]
    exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, h⟩⟩
  let d₀ := (yB - Q 1) / (P 1 - Q 1)
  let g₀ := ((d₀ * P 0 + (1 - d₀) * Q 0) - cp.xMax) / (cp.xMin - cp.xMax)
  refine ⟨⟨(g₀, d₀), (heq_iff _ _).mpr ((hsys _ _).mpr ⟨rfl, rfl⟩), fun ⟨g, d⟩ hgd ↦ ?_⟩,
    fun g d hgd ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨hd, hg⟩ := (hsys d g).mp ((heq_iff g d).mp hgd); ext <;> simp [g₀, d₀, hg, hd]
  · exact (show (0 < g ∧ g < 1 ∧ 0 < d ∧ d < 1) ↔ (0 < d ∧ d < 1 ∧ 0 < g ∧ g < 1) by tauto).trans
      ((hopen d g ((heq_iff g d).mp hgd)).trans hseg.symm)
  · obtain ⟨t₀, ht₀, hy₀, hx₀⟩ := hseg.mp hne
    obtain ⟨t, ht, hyt, hxt⟩ := exists_perturbation_in_open_box hy hcp.yMin_lt_yMax ht₀
      (hyB.imp (hy₀.trans ·) (hy₀.trans ·)) hx₀
    exact ⟨(1 - t) • P + t • Q, by rw [openSegment_eq_image]; exact ⟨t, ht, rfl⟩,
      PlacedCell.mem_openRect_iff.mpr ⟨hxt, hyt⟩⟩

/-- Unique solvability and open-edge crossing characterization for the vertical edges
`r ∈ {edgeRight, edgeLeft}` whenever $P_x \ne Q_x$. -/
theorem existsUnique_edgeLineEqs_vertical {P Q : Plane} {cp : PlacedCell} {r : Fin 4}
    (hcp : cp.IsWellFormed) (hr : r = edgeRight ∨ r = edgeLeft) (hx : P 0 ≠ Q 0) :
    (∃! gd : ℝ × ℝ, EdgeLineEqs P Q cp r gd.1 gd.2) ∧
      (∀ gamma delta : ℝ, EdgeLineEqs P Q cp r gamma delta →
        ((0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1) ↔
          (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty)) ∧
      ((openSegment ℝ P Q ∩ cp.openEdge r).Nonempty →
        (openSegment ℝ P Q ∩ cp.openRect).Nonempty) :=
  hr.elim (fun h ↦ h ▸ edge_vert_core hcp hx (Or.inl rfl)
    (fun g d ↦ by rw [edgeLineEqs_right, nodeX_UR_eq, nodeY_UR_eq, nodeY_LR_eq])
    (fun _ ↦ mem_openEdge_right_iff hcp))
    (fun h ↦ h ▸ edge_vert_core hcp hx (Or.inr rfl)
      (fun g d ↦ by rw [edgeLineEqs_left, nodeX_UL_eq, nodeY_UL_eq, nodeY_LL_eq])
      (fun _ ↦ mem_openEdge_left_iff hcp))

/-- Unique solvability and open-edge crossing characterization for the horizontal edges
`r ∈ {edgeBottom, edgeTop}` whenever $P_y \ne Q_y$. -/
theorem existsUnique_edgeLineEqs_horizontal {P Q : Plane} {cp : PlacedCell} {r : Fin 4}
    (hcp : cp.IsWellFormed) (hr : r = edgeBottom ∨ r = edgeTop) (hy : P 1 ≠ Q 1) :
    (∃! gd : ℝ × ℝ, EdgeLineEqs P Q cp r gd.1 gd.2) ∧
      (∀ gamma delta : ℝ, EdgeLineEqs P Q cp r gamma delta →
        ((0 < gamma ∧ gamma < 1 ∧ 0 < delta ∧ delta < 1) ↔
          (openSegment ℝ P Q ∩ cp.openEdge r).Nonempty)) ∧
      ((openSegment ℝ P Q ∩ cp.openEdge r).Nonempty →
        (openSegment ℝ P Q ∩ cp.openRect).Nonempty) :=
  hr.elim (fun h ↦ h ▸ edge_horiz_core hcp hy (Or.inr rfl)
    (fun g d ↦ by rw [edgeLineEqs_bottom, nodeY_LL_eq, nodeX_LL_eq, nodeX_LR_eq])
    (fun _ ↦ mem_openEdge_bottom_iff hcp))
    (fun h ↦ h ▸ edge_horiz_core hcp hy (Or.inl rfl)
      (fun g d ↦ by rw [edgeLineEqs_top, nodeY_UL_eq, nodeX_UL_eq, nodeX_UR_eq])
      (fun _ ↦ mem_openEdge_top_iff hcp))

/-! ### Source Discrepancy Counterexamples and Polygonal Detour Bounds -/

private lemma vert_flag_qRight : orientVertFlag qRight = 1 := by
  change (if (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3 then (1 : ℝ) else 0) = 1; norm_num
private lemma vert_flag_qLeft : orientVertFlag qLeft = 1 := by
  change (if (3 : Fin 4) = 1 ∨ (3 : Fin 4) = 3 then (1 : ℝ) else 0) = 1; norm_num
private lemma vert_cell_bounds {c : PlacedCell} (hz : c.z = 1) :
    c.xMin = c.a - c.s / 2 ∧ c.xMax = c.a + c.s / 2 ∧
      c.yMin = c.b - c.t / 2 ∧ c.yMax = c.b + c.t / 2 :=
  ⟨by change c.a - ((1 - c.z) * c.t + c.z * c.s) / 2 = c.a - c.s / 2; rw [hz]; ring,
   by change c.a + ((1 - c.z) * c.t + c.z * c.s) / 2 = c.a + c.s / 2; rw [hz]; ring,
   by change c.b - ((1 - c.z) * c.s + c.z * c.t) / 2 = c.b - c.t / 2; rw [hz]; ring,
   by change c.b + ((1 - c.z) * c.s + c.z * c.t) / 2 = c.b + c.t / 2; rw [hz]; ring⟩
private lemma disjoint_closedRect_of_x_sep {c₁ c₂ : PlacedCell}
    (h : c₁.xMax < c₂.xMin ∨ c₂.xMax < c₁.xMin) : Disjoint c₁.closedRect c₂.closedRect := by
  rw [Set.disjoint_left]; intro p hp1 hp2; rw [PlacedCell.mem_closedRect_iff] at hp1 hp2
  rcases h with h12 | h21 <;> linarith [hp1.1.1, hp1.1.2, hp2.1.1, hp2.1.2]
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]
private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ r, P r := by intro r; fin_cases r; exacts [h0, h1, h2, h3]
private lemma pairwise_fin3 {R : Fin 3 → Fin 3 → Prop} (hsym : ∀ {i j}, R i j → R j i)
    (h01 : R 0 1) (h02 : R 0 2) (h12 : R 1 2) : Pairwise R :=
  forall_fin3 (forall_fin3 (fun h ↦ absurd rfl h) (fun _ ↦ h01) (fun _ ↦ h02))
    (forall_fin3 (fun _ ↦ hsym h01) (fun h ↦ absurd rfl h) (fun _ ↦ h12))
    (forall_fin3 (fun _ ↦ hsym h02) (fun _ ↦ hsym h12) (fun h ↦ absurd rfl h))

/-- Three-cell layout `[2, 3] × [0, 3]`, `[4, 5] × [0, 3]`, `[6, 7] × [0, 3]` with horizontal
door line $y = 3 / 2$, witnessing parallel-line infeasibility in `EdgeLineEqs`. -/
noncomputable def fig4Layout : Fin 3 → PlacedCell
  | 0 => ⟨1, 3, 5 / 2, 3 / 2, orientVertFlag qLeft, orientVec qLeft⟩
  | 1 => ⟨1, 3, 9 / 2, 3 / 2, orientVertFlag qRight, orientVec qRight⟩
  | 2 => ⟨1, 3, 13 / 2, 3 / 2, orientVertFlag qLeft, orientVec qLeft⟩

/-- The three-cell layout `fig4Layout` has well-formed cells with pairwise disjoint closed
rectangles, and in particular satisfies `IsFeasibleLayout`. -/
theorem isFeasibleLayout_fig4Layout :
    IsFeasibleLayout fig4Layout ∧
      Pairwise (fun i j ↦ Disjoint (fig4Layout i).closedRect (fig4Layout j).closedRect) := by
  have hwf : ∀ i : Fin 3, (fig4Layout i).IsWellFormed := forall_fin3
    ⟨by norm_num [fig4Layout], by norm_num [fig4Layout], isCellOrientation_orientVec qLeft⟩
    ⟨by norm_num [fig4Layout], by norm_num [fig4Layout], isCellOrientation_orientVec qRight⟩
    ⟨by norm_num [fig4Layout], by norm_num [fig4Layout], isCellOrientation_orientVec qLeft⟩
  have hb0 := vert_cell_bounds (c := fig4Layout 0) vert_flag_qLeft
  have hb1 := vert_cell_bounds (c := fig4Layout 1) vert_flag_qRight
  have hb2 := vert_cell_bounds (c := fig4Layout 2) vert_flag_qLeft
  have hpair_cl := pairwise_fin3 (R := fun i j ↦
      Disjoint (fig4Layout i).closedRect (fig4Layout j).closedRect) (fun h ↦ h.symm)
    (disjoint_closedRect_of_x_sep (Or.inl (by rw [hb0.2.1, hb1.1]; norm_num [fig4Layout])))
    (disjoint_closedRect_of_x_sep (Or.inl (by rw [hb0.2.1, hb2.1]; norm_num [fig4Layout])))
    (disjoint_closedRect_of_x_sep (Or.inl (by rw [hb1.2.1, hb2.1]; norm_num [fig4Layout])))
  exact ⟨⟨hwf, fun i j hij ↦ (hpair_cl hij).mono
    (fig4Layout i).openRect_subset_closedRect (fig4Layout j).openRect_subset_closedRect⟩, hpair_cl⟩

/-- Erratum counterexample (parallel horizontal line vs. horizontal edge): for `fig4Layout`, the
door-to-door line from cell `0` to cell `1` ($y = 3 / 2$) has no real solution $(\gamma, \delta)$
to `EdgeLineEqs` against the bottom edge $y = 0$ of cell `2`. -/
theorem not_exists_edgeLineEqs_fig4Layout :
    ¬ ∃ gamma delta : ℝ, EdgeLineEqs (fig4Layout 0).door (fig4Layout 1).door
      (fig4Layout 2) edgeBottom gamma delta := by
  rintro ⟨gamma, delta, h1, -⟩; have hwf := isFeasibleLayout_fig4Layout.1.1
  have hb0 := vert_cell_bounds (c := fig4Layout 0) vert_flag_qLeft
  have hb1 := vert_cell_bounds (c := fig4Layout 1) vert_flag_qRight
  have hb2 := vert_cell_bounds (c := fig4Layout 2) vert_flag_qLeft
  have hd0 : (fig4Layout 0).door 1 = 3 / 2 := by
    rw [(hwf 0).door_eq_midpoint_qLeft rfl, node_UL_eq, node_LL_eq, pt_midpoint, pt_y,
      hb0.2.2.1, hb0.2.2.2]; norm_num [fig4Layout]
  have hd1 : (fig4Layout 1).door 1 = 3 / 2 := by
    rw [(hwf 1).door_eq_midpoint_qRight rfl, node_UR_eq, node_LR_eq, pt_midpoint, pt_y,
      hb1.2.2.1, hb1.2.2.2]; norm_num [fig4Layout]
  rw [nodeY_LL_eq, hb2.2.2.1, hd0, hd1] at h1; norm_num [fig4Layout] at h1; linarith

/-- Euclidean length of the polygonal path $P \to R_1 \to \dots \to R_m \to Q$. -/
noncomputable def polyPathLength (P : Plane) : List Plane → Plane → ℝ
  | [], Q => dist P Q
  | R :: rs, Q => dist P R + polyPathLength R rs Q

/-- Segmentwise obstacle-free feasibility of a polygonal path in layout `L`. -/
def IsPolyPathFeasible {ι : Type*} (L : ι → PlacedCell) (P : Plane) : List Plane → Plane → Prop
  | [], Q => IsSegmentFeasible L P Q
  | R :: rs, Q => IsSegmentFeasible L P R ∧ IsPolyPathFeasible L R rs Q

/-- Equality holds in the planar Euclidean triangle inequality `dist A B + dist B C = dist A C` if
and only if $B$ lies on the closed segment $[A, C]$. -/
theorem dist_add_dist_eq_iff_mem_segment (A B C : Plane) :
    dist A B + dist B C = dist A C ↔ B ∈ segment ℝ A C := by
  rw [dist_add_dist_eq_iff, mem_segment_iff_wbtw]

private lemma polyPathLength_ge_dist (P : Plane) (mids : List Plane) (Q : Plane) :
    dist P Q ≤ polyPathLength P mids Q := by
  induction mids generalizing P with
  | nil => exact le_rfl
  | cons R rs ih => exact le_trans (dist_triangle P R Q) (add_le_add_right (ih R) _)

/-- Whenever the direct open segment $(P, Q)$ violates `IsSegmentFeasible`, every obstacle-feasible
polygonal path from $P$ to $Q$ has Euclidean length strictly greater than `dist P Q`. -/
theorem dist_lt_polyPathLength_of_not_isSegmentFeasible {ι : Type*} {L : ι → PlacedCell}
    {P Q : Plane} {mids : List Plane} (hinfeas : ¬ IsSegmentFeasible L P Q)
    (hpath : IsPolyPathFeasible L P mids Q) : dist P Q < polyPathLength P mids Q := by
  induction mids generalizing P with
  | nil => exact absurd hpath hinfeas
  | cons R rs ih =>
    rcases hpath with ⟨hPR, hrs⟩
    have htri := le_trans (dist_triangle P R Q) (add_le_add_right (polyPathLength_ge_dist R rs Q) _)
    rcases lt_or_eq_of_le htri with hlt | heq
    · exact hlt
    · exfalso
      have heq_tri : dist P R + dist R Q = dist P Q := le_antisymm
        (by linarith [dist_triangle P R Q, polyPathLength_ge_dist R rs Q]) (dist_triangle P R Q)
      have hRQ_feas : IsSegmentFeasible L R Q := by by_contra hnRQ; linarith [ih hnRQ hrs]
      obtain ⟨c, -, hc⟩ := (segment_eq_image_lineMap ℝ P Q ▸
        (dist_add_dist_eq_iff_mem_segment P R Q).mp heq_tri :
        R ∈ AffineMap.lineMap P Q '' Set.Icc (0 : ℝ) 1)
      apply hinfeas; intro p
      have hR_not : R ∉ (L p).openRect := Set.disjoint_left.mp
        (((hPR p).closure_left (L p).isOpen_openRect).mono_left segment_subset_closure_openSegment)
        (right_mem_segment ℝ P R)
      rw [Set.disjoint_left]; intro X hX hopen
      rcases openSegment_subset_union P Q ⟨c, hc⟩ hX with rfl | hXPR | hXRQ
      · exact hR_not hopen
      · exact Set.disjoint_left.mp (hPR p) hXPR hopen
      · exact Set.disjoint_left.mp (hRQ_feas p) hXRQ hopen

/-- Three-cell layout witnessing diagonal corner-to-corner interior crossing with zero penalty in
`EdgeLineEqs` and `BigMEdgeIndicator`: cell `0 = [-1, 0] × [5.3, 6.7]` (door `(0, 6)`), cell
`1 = [3, 4] × [-3.7, -2.3]` (door `(3, -3)`), and obstacle cell `2 = [1, 2] × [0, 3]` whose
diagonal `(1, 3)`–`(2, 0)` lies on $y = 6 - 3x$. -/
noncomputable def diagCounterexampleLayout : Fin 3 → PlacedCell
  | 0 => ⟨1, 7 / 5, -1 / 2, 6, orientVertFlag qRight, orientVec qRight⟩
  | 1 => ⟨1, 7 / 5, 7 / 2, -3, orientVertFlag qLeft, orientVec qLeft⟩
  | 2 => ⟨1, 3, 3 / 2, 3 / 2, orientVertFlag qRight, orientVec qRight⟩

private lemma diag_witness_step {cp : PlacedCell} {r : Fin 4} {g d : ℝ}
    (heq : EdgeLineEqs (pt 0 6) (pt 3 (-3)) cp r g d)
    (hbd : -99 ≤ g ∧ g ≤ 100 ∧ -99 ≤ d ∧ d ≤ 100) (hn : ¬ (0 < g ∧ g < 1 ∧ 0 < d ∧ d < 1)) :
    ∃ gamma delta u v w zAux : ℝ, EdgeLineEqs (pt 0 6) (pt 3 (-3)) cp r gamma delta ∧
      BigMEdgeIndicator 100 gamma delta u v w zAux 0 0 := by
  obtain ⟨u, v, w, zAux, hBM⟩ := exists_bigMEdgeIndicator_zero_of_not_unit_open (M := 100)
    (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hn
  exact ⟨g, d, u, v, w, zAux, heq, hBM⟩
private lemma node_coords_ne_of_sep {c₁ c₂ : PlacedCell} (h₁ : c₁.IsWellFormed)
    (h₂ : c₂.IsWellFormed) (hx : c₁.xMax < c₂.xMin ∨ c₂.xMax < c₁.xMin)
    (hy : c₁.yMax < c₂.yMin ∨ c₂.yMax < c₁.yMin) (k l : Fin 5) :
    c₁.nodeX k ≠ c₂.nodeX l ∧ c₁.nodeY k ≠ c₂.nodeY l := by
  have hk := PlacedCell.mem_closedRect_iff.mp (h₁.node_mem_closedRect k)
  have hl := PlacedCell.mem_closedRect_iff.mp (h₂.node_mem_closedRect l)
  have hkx : (c₁.node k) 0 = c₁.nodeX k := rfl; have hky : (c₁.node k) 1 = c₁.nodeY k := rfl
  have hlx : (c₂.node l) 0 = c₂.nodeX l := rfl; have hly : (c₂.node l) 1 = c₂.nodeY l := rfl
  rw [hkx, hky] at hk; rw [hlx, hly] at hl
  exact ⟨by rcases hx with h | h <;> linarith [hk.1.1, hk.1.2, hl.1.1, hl.1.2],
    by rcases hy with h | h <;> linarith [hk.2.1, hk.2.2, hl.2.1, hl.2.2]⟩
private lemma diag_all_edges {cp : PlacedCell} {x0 x1 y0 y1 g0 d0 g1 d1 g2 d2 g3 d3 : ℝ}
    (hb : cp.xMin = x0 ∧ cp.xMax = x1 ∧ cp.yMin = y0 ∧ cp.yMax = y1)
    (h0 : x1 = g0 * 0 + (1 - g0) * 3 ∧ g0 * 6 + (1 - g0) * (-3) = d0 * y1 + (1 - d0) * y0 ∧
      (-99 ≤ g0 ∧ g0 ≤ 100 ∧ -99 ≤ d0 ∧ d0 ≤ 100) ∧ ¬ (0 < g0 ∧ g0 < 1 ∧ 0 < d0 ∧ d0 < 1))
    (h1 : y0 = d1 * 6 + (1 - d1) * (-3) ∧ d1 * 0 + (1 - d1) * 3 = g1 * x0 + (1 - g1) * x1 ∧
      (-99 ≤ g1 ∧ g1 ≤ 100 ∧ -99 ≤ d1 ∧ d1 ≤ 100) ∧ ¬ (0 < g1 ∧ g1 < 1 ∧ 0 < d1 ∧ d1 < 1))
    (h2 : x0 = g2 * 0 + (1 - g2) * 3 ∧ g2 * 6 + (1 - g2) * (-3) = d2 * y1 + (1 - d2) * y0 ∧
      (-99 ≤ g2 ∧ g2 ≤ 100 ∧ -99 ≤ d2 ∧ d2 ≤ 100) ∧ ¬ (0 < g2 ∧ g2 < 1 ∧ 0 < d2 ∧ d2 < 1))
    (h3 : y1 = d3 * 6 + (1 - d3) * (-3) ∧ d3 * 0 + (1 - d3) * 3 = g3 * x0 + (1 - g3) * x1 ∧
      (-99 ≤ g3 ∧ g3 ≤ 100 ∧ -99 ≤ d3 ∧ d3 ≤ 100) ∧ ¬ (0 < g3 ∧ g3 < 1 ∧ 0 < d3 ∧ d3 < 1)) :
    ∀ r : Fin 4, ∃ gamma delta u v w zAux : ℝ,
      EdgeLineEqs (pt 0 6) (pt 3 (-3)) cp r gamma delta ∧
        BigMEdgeIndicator 100 gamma delta u v w zAux 0 0 :=
  forall_fin4
    (diag_witness_step (by rw [edgeLineEqs_right, nodeX_UR_eq, nodeY_UR_eq, nodeY_LR_eq,
      hb.2.1, hb.2.2.1, hb.2.2.2]; exact ⟨h0.1, h0.2.1⟩) h0.2.2.1 h0.2.2.2)
    (diag_witness_step (by rw [edgeLineEqs_bottom, nodeY_LL_eq, nodeX_LL_eq, nodeX_LR_eq,
      hb.1, hb.2.1, hb.2.2.1]; exact ⟨h1.1, h1.2.1⟩) h1.2.2.1 h1.2.2.2)
    (diag_witness_step (by rw [edgeLineEqs_left, nodeX_UL_eq, nodeY_UL_eq, nodeY_LL_eq,
      hb.1, hb.2.2.1, hb.2.2.2]; exact ⟨h2.1, h2.2.1⟩) h2.2.2.1 h2.2.2.2)
    (diag_witness_step (by rw [edgeLineEqs_top, nodeY_UL_eq, nodeX_UL_eq, nodeX_UR_eq,
      hb.1, hb.2.1, hb.2.2.2]; exact ⟨h3.1, h3.2.1⟩) h3.2.2.1 h3.2.2.2)

/-- Erratum counterexample (corner-to-corner diagonal interior crossing with zero penalty): in
`diagCounterexampleLayout`, all cells are well-formed with pairwise disjoint closed rectangles and
pairwise non-aligned critical-node coordinates across distinct cells, yet the open door-to-door
segment from cell `0` to cell `1` passes through the center of cell `2` while admitting valid
`EdgeLineEqs` and zero-penalty `BigMEdgeIndicator` solutions (`m = 0`, `mPen = 0`) across all
cells and edges, underestimating every obstacle-feasible polygonal path length. -/
theorem erratum_diagonal_interior_zero_penalty :
    IsFeasibleLayout diagCounterexampleLayout ∧
      Pairwise (fun i j ↦
        Disjoint (diagCounterexampleLayout i).closedRect (diagCounterexampleLayout j).closedRect) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ k l : Fin 5,
        (diagCounterexampleLayout i).nodeX k ≠ (diagCounterexampleLayout j).nodeX l ∧
          (diagCounterexampleLayout i).nodeY k ≠ (diagCounterexampleLayout j).nodeY l) ∧
      (diagCounterexampleLayout 2).center ∈
        openSegment ℝ (diagCounterexampleLayout 0).door (diagCounterexampleLayout 1).door ∩
          (diagCounterexampleLayout 2).openRect ∧
      (∀ (p : Fin 3) (r : Fin 4), ∃ gamma delta u v w zAux : ℝ,
        EdgeLineEqs (diagCounterexampleLayout 0).door (diagCounterexampleLayout 1).door
          (diagCounterexampleLayout p) r gamma delta ∧
          BigMEdgeIndicator 100 gamma delta u v w zAux 0 0) ∧
      dist (diagCounterexampleLayout 0).door (diagCounterexampleLayout 1).door = Real.sqrt 90 ∧
      (∀ mids : List Plane,
        IsPolyPathFeasible diagCounterexampleLayout
          (diagCounterexampleLayout 0).door mids (diagCounterexampleLayout 1).door →
          Real.sqrt 90 < polyPathLength (diagCounterexampleLayout 0).door mids
            (diagCounterexampleLayout 1).door) := by
  let L := diagCounterexampleLayout
  have hwf : ∀ i : Fin 3, (L i).IsWellFormed := forall_fin3
    ⟨by norm_num [L, diagCounterexampleLayout], by norm_num [L, diagCounterexampleLayout],
      isCellOrientation_orientVec qRight⟩
    ⟨by norm_num [L, diagCounterexampleLayout], by norm_num [L, diagCounterexampleLayout],
      isCellOrientation_orientVec qLeft⟩
    ⟨by norm_num [L, diagCounterexampleLayout], by norm_num [L, diagCounterexampleLayout],
      isCellOrientation_orientVec qRight⟩
  have hb0 : (L 0).xMin = -1 ∧ (L 0).xMax = 0 ∧ (L 0).yMin = 53 / 10 ∧ (L 0).yMax = 67 / 10 := by
    have h := vert_cell_bounds (c := L 0) vert_flag_qRight
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [L, diagCounterexampleLayout]
  have hb1 : (L 1).xMin = 3 ∧ (L 1).xMax = 4 ∧ (L 1).yMin = -37 / 10 ∧ (L 1).yMax = -23 / 10 := by
    have h := vert_cell_bounds (c := L 1) vert_flag_qLeft
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [L, diagCounterexampleLayout]
  have hb2 : (L 2).xMin = 1 ∧ (L 2).xMax = 2 ∧ (L 2).yMin = 0 ∧ (L 2).yMax = 3 := by
    have h := vert_cell_bounds (c := L 2) vert_flag_qRight
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; norm_num [L, diagCounterexampleLayout]
  have hd0 : (L 0).door = pt 0 6 := by
    rw [(hwf 0).door_eq_midpoint_qRight rfl, node_UR_eq, node_LR_eq, pt_midpoint,
      hb0.2.1, hb0.2.2.1, hb0.2.2.2]; apply plane_ext <;> norm_num
  have hd1 : (L 1).door = pt 3 (-3) := by
    rw [(hwf 1).door_eq_midpoint_qLeft rfl, node_UL_eq, node_LL_eq, pt_midpoint,
      hb1.1, hb1.2.2.1, hb1.2.2.2]; apply plane_ext <;> norm_num
  have hpair_cl : Pairwise fun i j ↦ Disjoint (L i).closedRect (L j).closedRect :=
    pairwise_fin3 (fun h ↦ h.symm)
      (disjoint_closedRect_of_x_sep (Or.inl (by rw [hb0.2.1, hb1.1]; norm_num)))
      (disjoint_closedRect_of_x_sep (Or.inl (by rw [hb0.2.1, hb2.1]; norm_num)))
      (disjoint_closedRect_of_x_sep (Or.inr (by rw [hb1.1, hb2.2.1]; norm_num)))
  have hnonpar : Pairwise fun i j ↦ ∀ k l : Fin 5,
      (L i).nodeX k ≠ (L j).nodeX l ∧ (L i).nodeY k ≠ (L j).nodeY l :=
    pairwise_fin3 (fun h k l ↦ ⟨(h l k).1.symm, (h l k).2.symm⟩)
      (node_coords_ne_of_sep (hwf 0) (hwf 1) (Or.inl (by linarith [hb0.2.1, hb1.1]))
        (Or.inr (by linarith [hb0.2.2.1, hb1.2.2.2])))
      (node_coords_ne_of_sep (hwf 0) (hwf 2) (Or.inl (by linarith [hb0.2.1, hb2.1]))
        (Or.inr (by linarith [hb0.2.2.1, hb2.2.2.2])))
      (node_coords_ne_of_sep (hwf 1) (hwf 2) (Or.inr (by linarith [hb1.1, hb2.2.1]))
        (Or.inl (by linarith [hb1.2.2.2, hb2.2.2.1])))
  have hcenter_mem : (L 2).center ∈ openSegment ℝ (L 0).door (L 1).door ∩ (L 2).openRect := by
    refine ⟨?_, (hwf 2).center_mem_openRect⟩; rw [hd0, hd1, openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩; dsimp only; rw [pt_smul, pt_smul, pt_add]
    change pt _ _ = pt (L 2).a (L 2).b; apply plane_ext <;> norm_num [L, diagCounterexampleLayout]
  have hinfeas : ¬ IsSegmentFeasible L (L 0).door (L 1).door := fun hf ↦
    Set.disjoint_left.mp (hf 2) hcenter_mem.1 hcenter_mem.2
  have hdist : dist (L 0).door (L 1).door = Real.sqrt 90 := by
    rw [hd0, hd1, dist_pt_eq_sqrt]; congr 1; norm_num
  refine ⟨⟨hwf, fun i j hij ↦ (hpair_cl hij).mono (L i).openRect_subset_closedRect
    (L j).openRect_subset_closedRect⟩, hpair_cl, hnonpar, hcenter_mem, ?_, hdist,
    fun mids hp ↦ hdist ▸ dist_lt_polyPathLength_of_not_isSegmentFeasible hinfeas hp⟩
  have hbm : ∀ (p : Fin 3) (r : Fin 4), ∃ gamma delta u v w zAux : ℝ,
      EdgeLineEqs (pt 0 6) (pt 3 (-3)) (L p) r gamma delta ∧
        BigMEdgeIndicator 100 gamma delta u v w zAux 0 0 := forall_fin3
    (diag_all_edges (g0 := 1) (d0 := 1 / 2) (g1 := -7 / 30) (d1 := 83 / 90) (g2 := 4 / 3)
      (d2 := 37 / 14) (g3 := 7 / 30) (d3 := 97 / 90) hb0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (diag_all_edges (g0 := -1 / 3) (d0 := -23 / 14) (g1 := 23 / 30) (d1 := -7 / 90) (g2 := 0)
      (d2 := 1 / 2) (g3 := 37 / 30) (d3 := 7 / 90) hb1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (diag_all_edges (g0 := 1 / 3) (d0 := 0) (g1 := 0) (d1 := 1 / 3) (g2 := 2 / 3)
      (d2 := 1) (g3 := 1) (d3 := 2 / 3) hb2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  intro p r; rw [hd0, hd1]; exact hbm p r

/-! ### General-Position Edge-Crossing Equivalence and Exact Penalized Distance -/

private lemma not_same_line_of_no_corner {a b lo hi t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmid : lo < (1 - t₀) * a + t₀ * b ∧ (1 - t₀) * a + t₀ * b < hi)
    (ha : ¬ (lo ≤ a ∧ a ≤ hi)) (hb : ¬ (lo ≤ b ∧ b ≤ hi)) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) * a + s * b = lo := by
  have ha' : a < lo ∨ hi < a := by by_contra h; push Not at h; exact ha h
  have hb' : b < lo ∨ hi < b := by by_contra h; push Not at h; exact hb h
  rcases ha' with halo | ahia <;> rcases hb' with hblo | bhib
  · exfalso; nlinarith [ht₀.1, ht₀.2, hmid.1]
  · have hp : 0 < b - a := by linarith
    exact ⟨(lo - a) / (b - a), ⟨div_pos (sub_pos.mpr halo) hp,
      (div_lt_one hp).mpr (by linarith)⟩, by field_simp [hp.ne']; ring⟩
  · have hn : b - a < 0 := by linarith
    exact ⟨(lo - a) / (b - a), ⟨div_pos_of_neg_of_neg (by linarith) hn,
      (div_lt_one_of_neg hn).mpr (by linarith)⟩, by field_simp [hn.ne]; ring⟩
  · exfalso; nlinarith [ht₀.1, ht₀.2, hmid.2]
private lemma vert_collinear_contra {c : PlacedCell} (hc : c.IsWellFormed) {P Q : Plane}
    (hP : P ∉ c.closedRect) (hQ : Q ∉ c.closedRect) {xB : ℝ} (hxB : c.xMin ≤ xB ∧ xB ≤ c.xMax)
    (hx : P 0 = Q 0) (hpt : pt xB c.yMin ∉ openSegment ℝ P Q)
    (hne : ∃ X ∈ openSegment ℝ P Q, X 0 = xB ∧ c.yMin < X 1 ∧ X 1 < c.yMax) : False := by
  rcases hne with ⟨X, hXseg, hXx, hXy⟩
  rw [openSegment_eq_image] at hXseg; rcases hXseg with ⟨t₀, ht₀, rfl⟩; dsimp only at hXx hXy
  have hPx : P 0 = xB := by
    have h : (1 - t₀) * P 0 + t₀ * Q 0 = xB := hXx; rw [← hx] at h; linarith
  have := hc.xMin_lt_xMax; obtain ⟨s, hs, hsy⟩ := not_same_line_of_no_corner ht₀ hXy
    (fun hy ↦ hP <| PlacedCell.mem_closedRect_iff.mpr ⟨⟨by linarith, by linarith⟩, hy⟩)
    (fun hy ↦ hQ <| PlacedCell.mem_closedRect_iff.mpr ⟨⟨by linarith, by linarith⟩, hy⟩)
  refine hpt ?_; rw [openSegment_eq_image]; refine ⟨s, hs, plane_ext ?_ hsy⟩
  change (1 - s) * P 0 + s * Q 0 = xB; rw [← hx, hPx]; ring
private lemma horiz_collinear_contra {c : PlacedCell} (hc : c.IsWellFormed) {P Q : Plane}
    (hP : P ∉ c.closedRect) (hQ : Q ∉ c.closedRect) {yB : ℝ} (hyB : c.yMin ≤ yB ∧ yB ≤ c.yMax)
    (hy : P 1 = Q 1) (hpt : pt c.xMin yB ∉ openSegment ℝ P Q)
    (hne : ∃ X ∈ openSegment ℝ P Q, X 1 = yB ∧ c.xMin < X 0 ∧ X 0 < c.xMax) : False := by
  rcases hne with ⟨X, hXseg, hXy, hXx⟩
  rw [openSegment_eq_image] at hXseg; rcases hXseg with ⟨t₀, ht₀, rfl⟩; dsimp only at hXy hXx
  have hPy : P 1 = yB := by
    have h : (1 - t₀) * P 1 + t₀ * Q 1 = yB := hXy; rw [← hy] at h; linarith
  have := hc.yMin_lt_yMax; obtain ⟨s, hs, hsx⟩ := not_same_line_of_no_corner ht₀ hXx
    (fun hx ↦ hP <| PlacedCell.mem_closedRect_iff.mpr ⟨hx, ⟨by linarith, by linarith⟩⟩)
    (fun hx ↦ hQ <| PlacedCell.mem_closedRect_iff.mpr ⟨hx, ⟨by linarith, by linarith⟩⟩)
  refine hpt ?_; rw [openSegment_eq_image]; refine ⟨s, hs, plane_ext hsx ?_⟩
  change (1 - s) * P 1 + s * Q 1 = yB; rw [← hy, hPy]; ring

/-- General-position equivalence: when $P, Q \notin c.\mathrm{closedRect}$ and no corner of the
well-formed cell `c` lies on the open segment $(P, Q)$, $(P, Q)$ enters `c.openRect` if and only
if it intersects one of the four open boundary edges `c.openEdge r`. -/
theorem generalPosition_openEdge_iff_openRect {c : PlacedCell} (hc : c.IsWellFormed)
    {P Q : Plane} (hP : P ∉ c.closedRect) (hQ : Q ∉ c.closedRect)
    (hcorner : ∀ v : Fin 4, c.node v.castSucc ∉ openSegment ℝ P Q) :
    (openSegment ℝ P Q ∩ c.openRect).Nonempty ↔
      ∃ r : Fin 4, (openSegment ℝ P Q ∩ c.openEdge r).Nonempty := by
  have hPo : P ∉ c.openRect := fun h ↦ hP (c.openRect_subset_closedRect h)
  have hQo : Q ∉ c.openRect := fun h ↦ hQ (c.openRect_subset_closedRect h); constructor
  · intro hne
    obtain ⟨t₁, t₂, ht₁0, ht₁₂, ht₂1, -, hAcl, -, hAb, -⟩ := exists_entry_exit_chord hPo hQo hne
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁0 fun h0 ↦ by
      subst h0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hAcl; exact hP hAcl
    let A := (1 - t₁) • P + t₁ • Q
    have hAseg : A ∈ openSegment ℝ P Q := by
      rw [openSegment_eq_image]; exact ⟨t₁, ⟨ht₁_pos, lt_of_lt_of_le ht₁₂ ht₂1⟩, rfl⟩
    have hAcl' := PlacedCell.mem_closedRect_iff.mp hAcl
    have hUL : A ≠ c.node nodeUL := fun heq ↦ hcorner 0 (heq ▸ hAseg)
    have hUR : A ≠ c.node nodeUR := fun heq ↦ hcorner 1 (heq ▸ hAseg)
    have hLR : A ≠ c.node nodeLR := fun heq ↦ hcorner 2 (heq ▸ hAseg)
    have hLL : A ≠ c.node nodeLL := fun heq ↦ hcorner 3 (heq ▸ hAseg)
    rcases hAb with hAx0 | hAx1 | hAy0 | hAy1
    · exact ⟨edgeLeft, A, hAseg, (mem_openEdge_left_iff hc).mpr ⟨hAx0,
        lt_of_le_of_ne hAcl'.2.1 fun h ↦ hLL (node_LL_eq c ▸ plane_ext hAx0 h.symm),
        lt_of_le_of_ne hAcl'.2.2 fun h ↦ hUL (node_UL_eq c ▸ plane_ext hAx0 h)⟩⟩
    · exact ⟨edgeRight, A, hAseg, (mem_openEdge_right_iff hc).mpr ⟨hAx1,
        lt_of_le_of_ne hAcl'.2.1 fun h ↦ hLR (node_LR_eq c ▸ plane_ext hAx1 h.symm),
        lt_of_le_of_ne hAcl'.2.2 fun h ↦ hUR (node_UR_eq c ▸ plane_ext hAx1 h)⟩⟩
    · exact ⟨edgeBottom, A, hAseg, (mem_openEdge_bottom_iff hc).mpr ⟨hAy0,
        lt_of_le_of_ne hAcl'.1.1 fun h ↦ hLL (node_LL_eq c ▸ plane_ext h.symm hAy0),
        lt_of_le_of_ne hAcl'.1.2 fun h ↦ hLR (node_LR_eq c ▸ plane_ext h hAy0)⟩⟩
    · exact ⟨edgeTop, A, hAseg, (mem_openEdge_top_iff hc).mpr ⟨hAy1,
        lt_of_le_of_ne hAcl'.1.1 fun h ↦ hUL (node_UL_eq c ▸ plane_ext h.symm hAy1),
        lt_of_le_of_ne hAcl'.1.2 fun h ↦ hUR (node_UR_eq c ▸ plane_ext h hAy1)⟩⟩
  · rintro ⟨r, hne⟩; revert r hne; refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro ⟨X, hs, he⟩
    · exact if hx : P 0 ≠ Q 0 then (existsUnique_edgeLineEqs_vertical hc (Or.inl rfl) hx).2.2
          ⟨X, hs, he⟩
        else (vert_collinear_contra hc hP hQ ⟨hc.xMin_lt_xMax.le, le_rfl⟩ (not_not.mp hx)
          (node_LR_eq c ▸ hcorner 2) ⟨X, hs, (mem_openEdge_right_iff hc).mp he⟩).elim
    · exact if hy : P 1 ≠ Q 1 then (existsUnique_edgeLineEqs_horizontal hc (Or.inl rfl) hy).2.2
          ⟨X, hs, he⟩
        else (horiz_collinear_contra hc hP hQ ⟨le_rfl, hc.yMin_lt_yMax.le⟩ (not_not.mp hy)
          (node_LL_eq c ▸ hcorner 3) ⟨X, hs, (mem_openEdge_bottom_iff hc).mp he⟩).elim
    · exact if hx : P 0 ≠ Q 0 then (existsUnique_edgeLineEqs_vertical hc (Or.inr rfl) hx).2.2
          ⟨X, hs, he⟩
        else (vert_collinear_contra hc hP hQ ⟨le_rfl, hc.xMin_lt_xMax.le⟩ (not_not.mp hx)
          (node_LL_eq c ▸ hcorner 3) ⟨X, hs, (mem_openEdge_left_iff hc).mp he⟩).elim
    · exact if hy : P 1 ≠ Q 1 then (existsUnique_edgeLineEqs_horizontal hc (Or.inr rfl) hy).2.2
          ⟨X, hs, he⟩
        else (horiz_collinear_contra hc hP hQ ⟨hc.yMin_lt_yMax.le, le_rfl⟩ (not_not.mp hy)
          (node_UL_eq c ▸ hcorner 0) ⟨X, hs, (mem_openEdge_top_iff hc).mp he⟩).elim

/-- Exact penalized inter-cell critical-node distance in layout `L`, equal to `dist P Q` when the
open segment $(P, Q)$ is obstacle-feasible and `dist P Q + M` otherwise. -/
noncomputable def exactInterCellDist {ι : Type*} (L : ι → PlacedCell) (M : ℝ) (P Q : Plane) : ℝ :=
  by classical exact if IsSegmentFeasible L P Q then dist P Q else dist P Q + M

/-- On an obstacle-feasible segment $(P, Q)$, `exactInterCellDist` equals `dist P Q`. -/
theorem exactInterCellDist_of_feasible {ι : Type*} {L : ι → PlacedCell} {M : ℝ}
    {P Q : Plane} (h : IsSegmentFeasible L P Q) : exactInterCellDist L M P Q = dist P Q := by
  unfold exactInterCellDist; split_ifs; rfl

/-- On an obstructed segment $(P, Q)$, `exactInterCellDist` equals `dist P Q + M`. -/
theorem exactInterCellDist_of_not_feasible {ι : Type*} {L : ι → PlacedCell} {M : ℝ}
    {P Q : Plane} (h : ¬ IsSegmentFeasible L P Q) : exactInterCellDist L M P Q = dist P Q + M := by
  unfold exactInterCellDist; split_ifs; rfl

/-- For $M \ne 0$, `exactInterCellDist L M P Q` equals the unpenalized Euclidean distance `dist P Q`
if and only if $(P, Q)$ is obstacle-feasible. -/
theorem exactInterCellDist_eq_dist_iff {ι : Type*} {L : ι → PlacedCell} {M : ℝ} (hM : M ≠ 0)
    (P Q : Plane) : exactInterCellDist L M P Q = dist P Q ↔ IsSegmentFeasible L P Q := by
  by_cases h : IsSegmentFeasible L P Q
  · rw [exactInterCellDist_of_feasible h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [exactInterCellDist_of_not_feasible h]
    exact ⟨fun heq ↦ absurd (by linarith : M = 0) hM, fun hf ↦ absurd hf h⟩

/-- Whenever $(P, Q)$ violates `IsSegmentFeasible`, `exactInterCellDist L M P Q` is at least `M`. -/
theorem le_exactInterCellDist_of_not_feasible {ι : Type*} {L : ι → PlacedCell} {M : ℝ}
    {P Q : Plane} (h : ¬ IsSegmentFeasible L P Q) : M ≤ exactInterCellDist L M P Q := by
  rw [exactInterCellDist_of_not_feasible h]; linarith [dist_nonneg (x := P) (y := Q)]

end Papers.arxiv_2504_12792
