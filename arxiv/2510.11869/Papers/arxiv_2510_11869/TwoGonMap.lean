module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import Papers.arxiv_2510_11869.Defs
public import Papers.arxiv_2510_11869.FocalEllipses

import Mathlib.Analysis.Convex.Side

/-!
# Outer Length Billiards on a 2-Gon: Domain, Transfocal Map, and Inverse

This module formalizes the basic geometry, non-singularity, exact invertibility, and focal-ellipse
invariance of the outer length billiard map on a 2-gon (line segment) from Section 2.2
(`prop:2-gon`, `fourth_polygons.tex:217-253`) of Lael Edwards-Costa, *Outer length billiards on
polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms:

* **2-gon geometry & non-singularity**: `twoGon_hull_eq_segment`, `isOneStepNonsingular_twoGon`,
  `nonsingularDomain_twoGon_eq_compl_line`.
* **Focal-ellipse invariance**: `outerLengthBilliard_mem_focalEllipseThrough_twoGon`,
  `iterate_outerLengthBilliard_mem_focalEllipseThrough_twoGon`.
* **Transfocal chord map & exact inverse**: `transfocalChordMap`, `transfocalChordMap_involutive`,
  `twoGonInverse`, `bijOn_outerLengthBilliard_twoGon`,
  `iterate_twoGonInverse_mem_focalEllipseThrough`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Filter Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean and Affine Helpers -/

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring

private lemma areaForm_swap_base (a b c : Plane) :
    areaForm (a - b) (c - b) = -areaForm (b - a) (c - a) := by
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring

private lemma areaForm_swap_args (u v : Plane) : areaForm u v = -areaForm v u := by
  simp only [stdPlaneOrientation_areaForm_apply]; ring

private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet

private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q
      (inner ℝ (q - p) (z - p) / ‖q - p‖ ^ 2) = z by
        rw [AffineMap.lineMap_apply_module',
          ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
      AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul, show p - q = -(q - p) by abel,
    map_neg, Orientation.areaForm_apply_self, neg_zero, mul_zero]

private lemma areaForm_eq_zero_of_dist_eq_add {a b c : Plane}
    (h : dist a c = dist a b + dist b c) : areaForm (b - a) (c - b) = 0 := by
  have hnorm : ‖(b - a) + (c - b)‖ ^ 2 = (‖b - a‖ + ‖c - b‖) ^ 2 := by
    rw [show (b - a) + (c - b) = c - a by abel, ← dist_eq_norm', ← dist_eq_norm', ← dist_eq_norm',
      h]
  have h1 := norm_add_sq_real (b - a) (c - b)
  have h2 := inner_sq_add_areaForm_sq (b - a) (c - b)
  nlinarith [sq_nonneg (areaForm (b - a) (c - b))]

private lemma wbtw_dist_add_dist {a b c : Plane} (h : Wbtw ℝ a b c) :
    dist a b + dist b c = dist a c := by
  rcases h with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1)]; ring

private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) ∧
      a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

/-! ### Section 1: 2-Gon Geometry, Non-Singularity, Invertibility, and Focal Ellipses -/

/-- Three planar points `{a, b, c}` are non-collinear iff `areaForm (b - a) (c - a) ≠ 0`. -/
theorem not_collinear_triple_iff_areaForm_ne_zero {a b c : Plane} :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) ↔ areaForm (b - a) (c - a) ≠ 0 := by
  refine ⟨fun hnc h0 ↦ hnc ?_, fun hne hcol ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [Set.insert_eq_of_mem (by simp)] at hnc; exact absurd (collinear_pair ℝ a c) hnc
    · refine (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mpr ⟨b - a, ?_⟩
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨inner ℝ (b - a) (z - a) / ‖b - a‖ ^ 2, by
          rw [vadd_eq_add, ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr (Ne.symm hab)) h0,
            sub_add_cancel]⟩
  · have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hne
    have hsub : Set.range ![a, b, c] = ({a, b, c} : Set Plane) := by
      ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hz ↦ ?_⟩
      · fin_cases i <;> simp_all
      · rcases hz with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hfr := collinear_iff_finrank_le_one.mp hcol
    have hv := hind.finrank_vectorSpan (by decide : Fintype.card (Fin 3) = 2 + 1)
    rw [← hsub, hv] at hfr; omega

/-- Non-collinearity of `{F₁, F₂, x}` is symmetric in the first two points. -/
theorem not_collinear_twoGon_swap {F₁ F₂ x : Plane}
    (hx : ¬ Collinear ℝ ({F₁, F₂, x} : Set Plane)) :
    ¬ Collinear ℝ ({F₂, F₁, x} : Set Plane) := by
  have hset : ({F₂, F₁, x} : Set Plane) = {F₁, F₂, x} := by ext z; simp [or_left_comm]
  rwa [hset]

/-- Distinctness of the first two points follows from non-collinearity of `{F₁, F₂, D}`. -/
theorem ne_of_not_collinear_triple {F₁ F₂ D : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane)) : F₁ ≠ F₂ := by
  have harea := not_collinear_triple_iff_areaForm_ne_zero.mp hD
  intro h; apply harea; rw [h, sub_self, map_zero]; simp

/-- Strict triangle inequality for a non-collinear triple `{F₁, F₂, D}`. -/
theorem dist_lt_dist_add_dist_of_not_collinear {F₁ F₂ D : Plane}
    (hD : ¬ Collinear ℝ ({F₁, F₂, D} : Set Plane)) : dist F₁ F₂ < dist F₁ D + dist F₂ D := by
  have harea := not_collinear_triple_iff_areaForm_ne_zero.mp hD
  refine lt_of_le_of_ne (by linarith [dist_triangle F₁ D F₂, dist_comm D F₂]) fun heq ↦ ?_
  have h0 := areaForm_eq_zero_of_dist_eq_add
    (show dist F₁ F₂ = dist F₁ D + dist D F₂ by rw [dist_comm D F₂]; exact heq)
  have hcalc : areaForm (D - F₁) (F₂ - D) = -areaForm (F₂ - F₁) (D - F₁) := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  exact harea (by linarith)

/-- The polygonal convex hull of any planar 2-gon `Q` is the closed line segment between its two
vertices `Q 0` and `Q 1`. -/
theorem twoGon_hull_eq_segment (Q : Polygon Plane 2) :
    Q.hull ℝ = segment ℝ (Q 0) (Q 1) := by
  rw [Polygon.hull_def, show Q.vertexSet = ({Q 0, Q 1} : Set Plane) by
    ext z; simp [Polygon.mem_vertexSet_iff, Fin.exists_fin_two, eq_comm], convexHull_pair]

/-- Inserting `x` into `Q.hull ℝ` is collinear if and only if `{Q 0, Q 1, x}` is collinear. -/
@[simp] theorem collinear_insert_twoGon_hull_iff (Q : Polygon Plane 2) (x : Plane) :
    Collinear ℝ (insert x (Q.hull ℝ)) ↔ Collinear ℝ ({Q 0, Q 1, x} : Set Plane) := by
  rw [twoGon_hull_eq_segment]
  refine ⟨fun h ↦ h.subset ?_, fun h ↦ ?_⟩
  · intro z hz
    rcases hz with rfl | rfl | rfl
    · exact mem_insert_of_mem x (left_mem_segment ℝ (Q 0) (Q 1))
    · exact mem_insert_of_mem x (right_mem_segment ℝ (Q 0) (Q 1))
    · exact mem_insert z _
  · by_cases h01 : Q 0 = Q 1
    · rw [h01, segment_same]; exact collinear_pair ℝ x (Q 1)
    · have ha0 : areaForm (Q 1 - Q 0) (x - Q 0) = 0 :=
        by_contra fun hne ↦ not_collinear_triple_iff_areaForm_ne_zero.mpr hne h
      refine (collinear_iff_of_mem (mem_insert_of_mem x (left_mem_segment ℝ (Q 0) (Q 1)))).mpr
        ⟨Q 1 - Q 0, ?_⟩
      intro z hz
      rcases mem_insert_iff.mp hz with rfl | hz_seg
      · exact ⟨inner ℝ (Q 1 - Q 0) (z - Q 0) / ‖Q 1 - Q 0‖ ^ 2, by
          rw [vadd_eq_add, ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr (Ne.symm h01)) ha0,
            sub_add_cancel]⟩
      · rcases mem_segment_iff_wbtw.mp hz_seg with ⟨t, -, htz⟩
        exact ⟨t, by rw [← htz, AffineMap.lineMap_apply_module', vadd_eq_add]⟩

/-- For a nondegenerate 2-gon `Q`, `{Q 0, Q 1, x}` is non-collinear iff `x` lies off
`line[ℝ, Q 0, Q 1]`. -/
theorem not_collinear_twoGon_iff_notMem_line {Q : Polygon Plane 2}
    (hQ : Q.HasNondegenerateEdges) {x : Plane} :
    ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane) ↔ x ∉ line[ℝ, Q 0, Q 1] := by
  have h01 : Q 0 ≠ Q 1 := hQ 0
  rw [not_collinear_triple_iff_areaForm_ne_zero, mem_line_iff_areaForm_eq_zero h01]

private lemma isCompact_segment_plane (A B : Plane) : IsCompact (segment ℝ A B) := by
  let P : Polygon Plane 2 := ⟨![A, B]⟩
  have hP : P.hull ℝ = segment ℝ A B := twoGon_hull_eq_segment P
  rw [← hP]; exact P.isCompact_hull

private lemma segment_oneStep_of_areaForm_pos {A B x : Plane}
    (hpos : 0 < areaForm (B - A) (x - A)) :
    let K := segment ℝ A B
    let y := outerLengthBilliard K x
    A ≠ B ∧ x ∉ K ∧ leftSupportLine K x = line[ℝ, x, B] ∧
      rightSupportLine K x = line[ℝ, x, A] ∧ IsOneStepNonsingular K x ∧
      rightTouchPoint K x = A ∧ Sbtw ℝ x A y ∧ areaForm (B - A) (y - A) < 0 ∧
      dist A x + dist B x = dist A y + dist B y := by
  intro K y
  have hAB : A ≠ B := fun h ↦ by rw [h, sub_self, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hxA : x ≠ A := fun h ↦ by rw [h, sub_self, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hxB : x ≠ B := fun h ↦ by
    rw [h, Orientation.areaForm_apply_self] at hpos; exact lt_irrefl 0 hpos
  have hKc : IsCompact K := isCompact_segment_plane A B
  have hKv : Convex ℝ K := convex_segment A B
  have hKne : K.Nonempty := ⟨A, left_mem_segment ℝ A B⟩
  have hxo : x ∉ K := fun hxK ↦ by
    rcases mem_segment_iff_wbtw.mp hxK with ⟨t, -, htx⟩
    rw [← htx, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul,
      Orientation.areaForm_apply_self, smul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hxnc : ¬ Collinear ℝ (insert x K) := by
    have hQ : (⟨![A, B]⟩ : Polygon Plane 2).hull ℝ = K := twoGon_hull_eq_segment ⟨![A, B]⟩
    rw [← hQ, collinear_insert_twoGon_hull_iff]
    exact not_collinear_triple_iff_areaForm_ne_zero.mpr hpos.ne'
  have hinter_A : K ∩ (line[ℝ, x, A] : Set Plane) = {A} := by
    ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases mem_segment_iff_wbtw.mp hzK with ⟨t, -, htz⟩
      rw [← htz] at hzℓ ⊢
      have h0 := (mem_line_iff_areaForm_eq_zero hxA).mp hzℓ
      have hcalc : areaForm (A - x) (AffineMap.lineMap A B t - x) =
          t * areaForm (B - A) (x - A) := by
        rw [AffineMap.lineMap_apply_module']
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcalc, mul_eq_zero] at h0
      rw [h0.resolve_right hpos.ne', AffineMap.lineMap_apply_zero]
    · rw [hz]; exact ⟨left_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ x A⟩
  have hnegB : areaForm (A - B) (x - B) < 0 := by rw [areaForm_swap_base]; linarith
  have hinter_B : K ∩ (line[ℝ, x, B] : Set Plane) = {B} := by
    ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hzBA : z ∈ segment ℝ B A := segment_symm ℝ A B ▸ hzK
      rcases mem_segment_iff_wbtw.mp hzBA with ⟨t, -, htz⟩
      rw [← htz] at hzℓ ⊢
      have h0 := (mem_line_iff_areaForm_eq_zero hxB).mp hzℓ
      have hcalc : areaForm (B - x) (AffineMap.lineMap B A t - x) =
          t * areaForm (A - B) (x - B) := by
        rw [AffineMap.lineMap_apply_module']
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcalc, mul_eq_zero] at h0
      rw [h0.resolve_right hnegB.ne, AffineMap.lineMap_apply_zero]
    · rw [hz]; exact ⟨right_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ x B⟩
  have hright_spec : IsRightSupportLineThrough K x line[ℝ, x, A] := by
    rw [isRightSupportLineThrough_iff]
    refine ⟨finrank_direction_line hxA, left_mem_affineSpan_pair ℝ x A,
      ⟨A, left_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ x A⟩, fun q hq z hzK ↦ ?_⟩
    have hqA : q = A := mem_singleton_iff.mp (by rwa [← hinter_A])
    rw [hqA]
    rcases mem_segment_iff_wbtw.mp hzK with ⟨t, ⟨ht0, _⟩, htz⟩
    rw [← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul,
      areaForm_swap_args (x - A)]
    nlinarith
  have hleft_spec : IsLeftSupportLineThrough K x line[ℝ, x, B] := by
    rw [isLeftSupportLineThrough_iff]
    refine ⟨finrank_direction_line hxB, left_mem_affineSpan_pair ℝ x B,
      ⟨B, right_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ x B⟩, fun q hq z hzK ↦ ?_⟩
    have hqB : q = B := mem_singleton_iff.mp (by rwa [← hinter_B])
    rw [hqB]
    have hzBA : z ∈ segment ℝ B A := segment_symm ℝ A B ▸ hzK
    rcases mem_segment_iff_wbtw.mp hzBA with ⟨t, ⟨ht0, _⟩, htz⟩
    rw [← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul,
      areaForm_swap_args (x - B), areaForm_swap_base, neg_neg]
    exact mul_nonneg ht0 hpos.le
  have hr_eq : rightSupportLine K x = line[ℝ, x, A] :=
    ((eq_rightSupportLine_iff hKc hKv hKne hxo).mpr hright_spec).symm
  have hl_eq : leftSupportLine K x = line[ℝ, x, B] :=
    ((eq_leftSupportLine_iff hKc hKv hKne hxo).mpr hleft_spec).symm
  have hns : IsOneStepNonsingular K x :=
    (isOneStepNonsingular_iff_existsUnique_rightSupportLine hKc hKv hKne).mpr
      ⟨hxo, hxnc, A, hr_eq ▸ (hinter_A.symm ▸ mem_singleton A),
        fun q hq ↦ mem_singleton_iff.mp (hinter_A ▸ (hr_eq ▸ hq))⟩
  have hp_eq : rightTouchPoint K x = A :=
    (eq_rightTouchPoint_of_mem hKc hKv hKne hns
      (hr_eq ▸ (hinter_A.symm ▸ mem_singleton A))).symm
  have hsbtw : Sbtw ℝ x A y := hp_eq ▸ sbtw_outerLengthBilliard hKc hKv hKne hns
  have hy_neg : areaForm (B - A) (y - A) < 0 := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hyA, -⟩ := sbtw_sub_eq_smul hsbtw
    rw [hyA, map_smul, smul_eq_mul]
    nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]
  refine ⟨hAB, hxo, hl_eq, hr_eq, hns, hp_eq, hsbtw, hy_neg, ?_⟩
  have hyB_pos : 0 < areaForm (A - B) (y - B) := by rw [areaForm_swap_base]; linarith
  have hyo : y ∉ K := outerLengthBilliard_notMem hKc hKv hKne hns
  have hyB_ne : y ≠ B := fun h ↦ hyo (h ▸ right_mem_segment ℝ A B)
  have hinter_yB : K ∩ (line[ℝ, y, B] : Set Plane) = {B} := by
    ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hzBA : z ∈ segment ℝ B A := segment_symm ℝ A B ▸ hzK
      rcases mem_segment_iff_wbtw.mp hzBA with ⟨t, -, htz⟩
      rw [← htz] at hzℓ ⊢
      have h0 := (mem_line_iff_areaForm_eq_zero hyB_ne).mp hzℓ
      have hcalc : areaForm (B - y) (AffineMap.lineMap B A t - y) =
          t * areaForm (A - B) (y - B) := by
        rw [AffineMap.lineMap_apply_module']
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcalc, mul_eq_zero] at h0
      rw [h0.resolve_right hyB_pos.ne', AffineMap.lineMap_apply_zero]
    · rw [hz]; exact ⟨right_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ y B⟩
  have hry_spec : IsRightSupportLineThrough K y line[ℝ, y, B] := by
    rw [isRightSupportLineThrough_iff]
    refine ⟨finrank_direction_line hyB_ne, left_mem_affineSpan_pair ℝ y B,
      ⟨B, right_mem_segment ℝ A B, right_mem_affineSpan_pair ℝ y B⟩, fun q hq z hzK ↦ ?_⟩
    have hqB : q = B := mem_singleton_iff.mp (by rwa [← hinter_yB])
    rw [hqB]
    have hzBA : z ∈ segment ℝ B A := segment_symm ℝ A B ▸ hzK
    rcases mem_segment_iff_wbtw.mp hzBA with ⟨t, ⟨ht0, _⟩, htz⟩
    rw [← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul,
      areaForm_swap_args (y - B)]
    nlinarith
  have h3_eq : thirdSupportLine K x = line[ℝ, y, B] := by
    rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hns]
    exact ((eq_rightSupportLine_iff hKc hKv hKne hyo).mpr hry_spec).symm
  have hB_l : B ∈ leftSupportLine K x := hl_eq ▸ right_mem_affineSpan_pair ℝ x B
  have hB_3 : B ∈ thirdSupportLine K x := h3_eq ▸ right_mem_affineSpan_pair ℝ y B
  have hy_r : y ∈ rightSupportLine K x :=
    ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hns) y).mpr
      rfl).1
  have hy_3 : y ∈ thirdSupportLine K x := h3_eq ▸ left_mem_affineSpan_pair ℝ y B
  have ht₂ := hp_eq ▸ isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hxo hxnc
  have ht₁ := hp_eq ▸ isTangentAt_leftSupportLine_auxCircle hKc hKv hKne hxo hxnc
    ⟨right_mem_segment ℝ A B, hB_l⟩
  obtain ⟨t₃, ht₃⟩ := (isCommonSupportLine_iff.mp
    (isCommonSupportLine_thirdSupportLine hKc hKv hKne hns)).2
  set u₁ := (dist x B)⁻¹ • (B - x)
  have hdB : 0 < dist x B := dist_pos.mpr hxB
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm',
      inv_mul_cancel₀ hdB.ne']
  have hBt₁ : dist B (x - dist x A • u₁) = dist A x + dist B x := by
    have hBx : B - x = dist x B • u₁ := by
      dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hdB.ne', one_smul]
    have hsub : B - (x - dist x A • u₁) = (dist x B + dist x A) • u₁ := by
      rw [show B - (x - dist x A • u₁) = (B - x) + dist x A • u₁ by abel, hBx, ← add_smul]
    rw [dist_eq_norm, hsub, norm_smul, hu₁, mul_one,
      Real.norm_of_nonneg (by positivity), dist_comm x B, dist_comm x A]; ring
  have hBt₃ : dist B t₃ = dist A x + dist B x :=
    (ht₃.dist_eq_of_mem_of_mem ht₁ hB_3 hB_l).trans hBt₁
  have hyt₃ : dist y t₃ = dist A y := by
    rw [ht₃.dist_eq_of_mem_of_mem ht₂ hy_3 hy_r, dist_comm]
  have ht₃_line : t₃ ∈ line[ℝ, B, y] := by
    have hm : t₃ ∈ line[ℝ, y, B] := h3_eq ▸ ht₃.mem_space
    rwa [Set.pair_comm y B] at hm
  set τ := inner ℝ (y - B) (t₃ - B) / ‖y - B‖ ^ 2
  have ht₃_vec : t₃ - B = τ • (y - B) :=
    smul_of_areaForm_eq_zero (sub_ne_zero.mpr hyB_ne)
      ((mem_line_iff_areaForm_eq_zero hyB_ne.symm).mp ht₃_line)
  have hdBy : dist B y = ‖y - B‖ := dist_eq_norm' B y
  have hdBt₃_τ : dist B t₃ = |τ| * dist B y := by
    rw [dist_eq_norm', ht₃_vec, norm_smul, Real.norm_eq_abs, hdBy]
  have hdyt₃_τ : dist y t₃ = |τ - 1| * dist B y := by
    have hsub : t₃ - y = (τ - 1) • (y - B) := by
      rw [show t₃ - y = (t₃ - B) - (1 : ℝ) • (y - B) by rw [one_smul]; abel, ht₃_vec, ← sub_smul]
    rw [dist_eq_norm', hsub, norm_smul, Real.norm_eq_abs, hdBy]
  rcases le_total 1 τ with hτ1 | hτ1
  · rw [abs_of_nonneg (by linarith)] at hdBt₃_τ
    rw [abs_of_nonneg (by linarith)] at hdyt₃_τ
    linarith
  · rcases le_total 0 τ with hτ0 | hτ0
    · exfalso
      rw [abs_of_nonneg hτ0] at hdBt₃_τ
      rw [abs_of_nonpos (by linarith)] at hdyt₃_τ
      have hxy : dist x y = dist x A + dist A y := (wbtw_dist_add_dist hsbtw.wbtw).symm
      have hBxy : dist B y = dist B x + dist x y := by
        rw [dist_comm A x] at hBt₃; linarith
      have h0 := areaForm_eq_zero_of_dist_eq_add hBxy
      obtain ⟨θ, ⟨hθ0, _⟩, hyA, -⟩ := sbtw_sub_eq_smul hsbtw
      have hyx : y - x = (1 / θ) • (A - x) := by
        ext i; have hi := congrArg (fun v : Plane ↦ v i) hyA
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        field_simp [hθ0.ne'] at hi ⊢; linear_combination hi
      have hcalc : areaForm (x - B) (A - x) = areaForm (B - A) (x - A) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [hyx, LinearMap.map_smul, smul_eq_mul, hcalc] at h0
      nlinarith [div_pos one_pos hθ0]
    · exfalso
      rw [abs_of_nonpos hτ0] at hdBt₃_τ
      rw [abs_of_nonpos (by linarith)] at hdyt₃_τ
      have hAy_le : dist A y ≤ dist A B + dist B y := dist_triangle A B y
      have hAB_le : dist A B ≤ dist A x + dist x B := dist_triangle A x B
      have hAxB : dist A B = dist A x + dist x B := by rw [dist_comm B x] at hBt₃; linarith
      have h0 := areaForm_eq_zero_of_dist_eq_add hAxB
      have hcalc : areaForm (x - A) (B - x) = -areaForm (B - A) (x - A) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [hcalc] at h0; linarith

/-- Every point `x` not collinear with a 2-gon `Q` is one-step non-singular for `Q.hull ℝ`. -/
theorem isOneStepNonsingular_twoGon (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    IsOneStepNonsingular (Q.hull ℝ) x := by
  rw [twoGon_hull_eq_segment]
  rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hx) with hneg | hpos
  · rw [segment_symm]
    exact (segment_oneStep_of_areaForm_pos (by rw [areaForm_swap_base]; linarith)).2.2.2.2.1
  · exact (segment_oneStep_of_areaForm_pos hpos).2.2.2.2.1

/-- `outerLengthBilliard (Q.hull ℝ)` preserves non-collinearity with `{Q 0, Q 1}`. -/
theorem not_collinear_outerLengthBilliard_twoGon (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    ¬ Collinear ℝ ({Q 0, Q 1, outerLengthBilliard (Q.hull ℝ) x} : Set Plane) := by
  rw [← collinear_insert_twoGon_hull_iff]
  exact not_collinear_insert_outerLengthBilliard Q.isCompact_hull (Q.convex_hull ℝ)
    ⟨Q 0, Q.apply_mem_hull ℝ 0⟩ (isOneStepNonsingular_twoGon Q hx)

/-- Every point `x` not collinear with a 2-gon `Q` belongs to `nonsingularDomain (Q.hull ℝ)`. -/
theorem mem_nonsingularDomain_twoGon (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    x ∈ nonsingularDomain (Q.hull ℝ) := by
  have hiter : ∀ k : ℕ, ¬ Collinear ℝ
      ({Q 0, Q 1, (outerLengthBilliard (Q.hull ℝ))^[k] x} : Set Plane) := by
    intro k; induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact not_collinear_outerLengthBilliard_twoGon Q ih
  exact mem_nonsingularDomain_iff.mpr fun k ↦ isOneStepNonsingular_twoGon Q (hiter k)

/-- For a nondegenerate 2-gon `Q`, the non-singular domain of `outerLengthBilliard (Q.hull ℝ)` is
precisely the complement of `line[ℝ, Q 0, Q 1]`. -/
theorem nonsingularDomain_twoGon_eq_compl_line {Q : Polygon Plane 2}
    (hQ : Q.HasNondegenerateEdges) :
    nonsingularDomain (Q.hull ℝ) = (line[ℝ, Q 0, Q 1] : Set Plane)ᶜ := by
  ext x; rw [mem_compl_iff, SetLike.mem_coe, ← not_collinear_twoGon_iff_notMem_line hQ]
  refine ⟨fun h ↦ ?_, mem_nonsingularDomain_twoGon Q⟩
  have h0 := (mem_nonsingularDomain_iff.mp h 0).not_collinear
  rwa [collinear_insert_twoGon_hull_iff] at h0

/-- Both `x` and `outerLengthBilliard (Q.hull ℝ) x` lie on the ellipse with foci `Q 0, Q 1`
passing through `x`. -/
theorem outerLengthBilliard_mem_focalEllipseThrough_twoGon (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    outerLengthBilliard (Q.hull ℝ) x ∈ focalEllipseThrough (Q 0) (Q 1) x := by
  rw [mem_focalEllipseThrough_iff, twoGon_hull_eq_segment]
  rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hx) with hneg | hpos
  · rw [segment_symm]
    have heq := (segment_oneStep_of_areaForm_pos
      (by rw [areaForm_swap_base]; linarith)).2.2.2.2.2.2.2.2
    linarith
  · exact (segment_oneStep_of_areaForm_pos hpos).2.2.2.2.2.2.2.2.symm

/-- Every forward iterate `(outerLengthBilliard (Q.hull ℝ))^[k] x` lies on
`focalEllipseThrough (Q 0) (Q 1) x`. -/
theorem iterate_outerLengthBilliard_mem_focalEllipseThrough_twoGon (Q : Polygon Plane 2)
    {x : Plane} (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) (k : ℕ) :
    (outerLengthBilliard (Q.hull ℝ))^[k] x ∈ focalEllipseThrough (Q 0) (Q 1) x := by
  induction k with
  | zero => exact self_mem_focalEllipseThrough (Q 0) (Q 1) x
  | succ k ih =>
    have hnc : ¬ Collinear ℝ
        ({Q 0, Q 1, (outerLengthBilliard (Q.hull ℝ))^[k] x} : Set Plane) := by
      have h0 := (mem_nonsingularDomain_iff.mp (mem_nonsingularDomain_twoGon Q hx) k).not_collinear
      rwa [collinear_insert_twoGon_hull_iff] at h0
    rw [Function.iterate_succ_apply', mem_focalEllipseThrough_iff]
    exact (mem_focalEllipseThrough_iff.mp
      (outerLengthBilliard_mem_focalEllipseThrough_twoGon Q hnc)).trans
      (mem_focalEllipseThrough_iff.mp ih)

/-- Transfocal alignment and sign flip for one forward 2-gon step. -/
theorem sbtw_outerLengthBilliard_twoGon_step (Q : Polygon Plane 2) (y : Plane) :
    (0 < areaForm (Q 1 - Q 0) (y - Q 0) →
      Sbtw ℝ y (Q 0) (outerLengthBilliard (Q.hull ℝ) y) ∧
        areaForm (Q 1 - Q 0) (outerLengthBilliard (Q.hull ℝ) y - Q 0) < 0) ∧
    (areaForm (Q 1 - Q 0) (y - Q 0) < 0 →
      Sbtw ℝ y (Q 1) (outerLengthBilliard (Q.hull ℝ) y) ∧
        0 < areaForm (Q 1 - Q 0) (outerLengthBilliard (Q.hull ℝ) y - Q 0)) := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [twoGon_hull_eq_segment]
    obtain ⟨-, -, -, -, -, -, hsbtw, hy_neg, -⟩ := segment_oneStep_of_areaForm_pos hpos
    exact ⟨hsbtw, hy_neg⟩
  · rw [twoGon_hull_eq_segment, segment_symm]
    have hpos' : 0 < areaForm (Q 0 - Q 1) (y - Q 1) := by rw [areaForm_swap_base]; linarith
    obtain ⟨-, -, -, -, -, -, hsbtw, hy_neg, -⟩ := segment_oneStep_of_areaForm_pos hpos'
    exact ⟨hsbtw, by rw [areaForm_swap_base] at hy_neg; linarith⟩

/-- Opposite endpoint on `focalEllipseThrough F₁ F₂ x` of the transfocal chord from `x` through
focus `F₁`. -/
noncomputable def transfocalChordMap (F₁ F₂ x : Plane) : Plane :=
  let a := (dist F₁ x + dist F₂ x) / 2
  let u := (dist x F₁)⁻¹ • (F₁ - x)
  F₁ + ((4 * a ^ 2 - dist F₁ F₂ ^ 2) / (2 * (2 * a + inner ℝ (F₁ - F₂) u))) • u

/-- Definitional expansion of `transfocalChordMap`. -/
theorem transfocalChordMap_def (F₁ F₂ x : Plane) :
    transfocalChordMap F₁ F₂ x =
      (let a := (dist F₁ x + dist F₂ x) / 2
       let u := (dist x F₁)⁻¹ • (F₁ - x)
       F₁ + ((4 * a ^ 2 - dist F₁ F₂ ^ 2) / (2 * (2 * a + inner ℝ (F₁ - F₂) u))) • u) := by rfl

private lemma transfocalChordMap_props {F₁ F₂ x : Plane}
    (hx : ¬ Collinear ℝ ({F₁, F₂, x} : Set Plane)) :
    let y := transfocalChordMap F₁ F₂ x
    Sbtw ℝ x F₁ y ∧ dist F₁ y + dist F₂ y = dist F₁ x + dist F₂ x ∧
      (∀ z : Plane, Sbtw ℝ x F₁ z → dist F₁ z + dist F₂ z = dist F₁ x + dist F₂ x → z = y) := by
  intro y
  have harea_ne := not_collinear_triple_iff_areaForm_ne_zero.mp hx
  have hxF₁ : x ≠ F₁ := fun h ↦ harea_ne (by rw [h, sub_self, map_zero])
  have h2a_gt : dist F₁ F₂ < dist F₁ x + dist F₂ x := dist_lt_dist_add_dist_of_not_collinear hx
  generalize ha_def : (dist F₁ x + dist F₂ x) / 2 = a
  generalize hL_def : dist x F₁ = L
  set u := L⁻¹ • (F₁ - x)
  have hd₁ : 0 < L := hL_def ▸ dist_pos.mpr hxF₁
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le), ← dist_eq_norm', hL_def,
      inv_mul_cancel₀ hd₁.ne']
  have hin_abs : |inner ℝ (F₁ - F₂) u| ≤ dist F₁ F₂ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hu, mul_one, dist_eq_norm])
  have hden : 0 < 2 * (2 * a + inner ℝ (F₁ - F₂) u) := by
    have := neg_le_of_abs_le hin_abs; linarith
  have hnum : 0 < 4 * a ^ 2 - dist F₁ F₂ ^ 2 := by
    have : dist F₁ F₂ < 2 * a := by linarith
    nlinarith [dist_nonneg (x := F₁) (y := F₂)]
  generalize ht_def : (4 * a ^ 2 - dist F₁ F₂ ^ 2) / (2 * (2 * a + inner ℝ (F₁ - F₂) u)) = t
  have ht_pos : 0 < t := ht_def ▸ div_pos hnum hden
  have hrel : 2 * (2 * a + inner ℝ (F₁ - F₂) u) * t = 4 * a ^ 2 - dist F₁ F₂ ^ 2 := by
    rw [← ht_def]; exact mul_div_cancel₀ _ hden.ne'
  have h2at_pos : 0 < 2 * a - t := by
    have hmul : (2 * a - t) * (2 * (2 * a + inner ℝ (F₁ - F₂) u)) =
        4 * a ^ 2 + 4 * a * inner ℝ (F₁ - F₂) u + dist F₁ F₂ ^ 2 := by linear_combination -hrel
    have hge : (2 * a - dist F₁ F₂) ^ 2 ≤
        4 * a ^ 2 + 4 * a * inner ℝ (F₁ - F₂) u + dist F₁ F₂ ^ 2 := by
      have := neg_le_of_abs_le hin_abs; nlinarith
    have hpos_rhs : 0 < 4 * a ^ 2 + 4 * a * inner ℝ (F₁ - F₂) u + dist F₁ F₂ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hge
    nlinarith
  have hy_eq : y = F₁ + t • u := by
    change transfocalChordMap F₁ F₂ x = F₁ + t • u
    rw [transfocalChordMap_def]; dsimp only
    simp only [ha_def, hL_def]
    rw [← ht_def]
  have hxu : x - F₁ = -L • u := by
    dsimp [u]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hd₁.ne', one_smul]; abel
  have hsbtw_y : Sbtw ℝ x F₁ y := by
    have hyx : y - x = (L + t) • u := by
      rw [show y - x = (y - F₁) - (x - F₁) by abel, hy_eq, add_sub_cancel_left, hxu]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul]
      ring
    have hlmap : AffineMap.lineMap x y (L / (L + t)) = F₁ := by
      rw [AffineMap.lineMap_apply_module', hyx, ← sub_add_cancel x F₁, hxu]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(add_pos hd₁ ht_pos).ne']; ring
    rw [← hlmap]
    refine sbtw_lineMap_iff.mpr ⟨fun hxy ↦ ?_, div_pos hd₁ (add_pos hd₁ ht_pos),
      (div_lt_one (add_pos hd₁ ht_pos)).mpr (by linarith)⟩
    have hn := congrArg (fun p ↦ ‖p - x‖) hxy
    rw [sub_self, norm_zero, hyx, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (add_pos hd₁ ht_pos).le] at hn
    linarith
  have hdF₁y : dist F₁ y = t := by
    rw [hy_eq, dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hdF₂y_sq : dist F₂ y ^ 2 = (2 * a - t) ^ 2 := by
    rw [dist_comm, dist_eq_norm, hy_eq, show F₁ + t • u - F₂ = (F₁ - F₂) + t • u by abel,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one,
      real_inner_smul_right, ← dist_eq_norm]
    linear_combination hrel
  have hdF₂y : dist F₂ y = 2 * a - t :=
    (sq_eq_sq₀ dist_nonneg h2at_pos.le).mp hdF₂y_sq
  refine ⟨hsbtw_y, by rw [hdF₁y, hdF₂y, ← ha_def]; ring, fun z hsb_z hsum_z ↦ ?_⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hz_vec, -⟩ := sbtw_sub_eq_smul hsb_z
  set s := (1 - θ) / θ * L with hs_def
  have hs_pos : 0 < s := mul_pos (div_pos (sub_pos.mpr hθ1) hθ0) hd₁
  have hz_eq : z = F₁ + s • u := by
    rw [← sub_add_cancel z F₁, hz_vec, hxu, hs_def]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdF₁z : dist F₁ z = s := by
    rw [hz_eq, dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg hs_pos.le]
  have hdF₂z : dist F₂ z = 2 * a - s := by linarith
  have hdF₂z_sq : dist F₂ z ^ 2 = dist F₁ F₂ ^ 2 + 2 * inner ℝ (F₁ - F₂) u * s + s ^ 2 := by
    rw [dist_comm, dist_eq_norm, hz_eq, show F₁ + s • u - F₂ = (F₁ - F₂) + s • u by abel,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one,
      real_inner_smul_right, ← dist_eq_norm]; ring
  rw [hdF₂z] at hdF₂z_sq
  have hs_eq : s = t := by
    rw [← ht_def, eq_div_iff hden.ne']; linear_combination -hdF₂z_sq
  rw [hz_eq, hs_eq, hy_eq]

/-- `transfocalChordMap F₁ F₂` is an involution on points not collinear with `{F₁, F₂}`. -/
@[simp] theorem transfocalChordMap_involutive {F₁ F₂ x : Plane}
    (hx : ¬ Collinear ℝ ({F₁, F₂, x} : Set Plane)) :
    transfocalChordMap F₁ F₂ (transfocalChordMap F₁ F₂ x) = x := by
  obtain ⟨hsbtw, hsum, -⟩ := transfocalChordMap_props hx
  have hy_nc : ¬ Collinear ℝ ({F₁, F₂, transfocalChordMap F₁ F₂ x} : Set Plane) := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hy_vec, -⟩ := sbtw_sub_eq_smul hsbtw
    refine not_collinear_triple_iff_areaForm_ne_zero.mpr ?_
    rw [hy_vec, map_smul, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (div_pos (sub_pos.mpr hθ1) hθ0).ne')
      (not_collinear_triple_iff_areaForm_ne_zero.mp hx)
  exact ((transfocalChordMap_props hy_nc).2.2 x hsbtw.symm hsum.symm).symm

/-- Exact inverse of `outerLengthBilliard (Q.hull ℝ)` on points not collinear with `Q`. -/
noncomputable def twoGonInverse (Q : Polygon Plane 2) (x : Plane) : Plane :=
  if 0 < areaForm (Q 1 - Q 0) (x - Q 0) then transfocalChordMap (Q 1) (Q 0) x
  else if areaForm (Q 1 - Q 0) (x - Q 0) < 0 then transfocalChordMap (Q 0) (Q 1) x
  else x

/-- Definitional expansion of `twoGonInverse`. -/
theorem twoGonInverse_def (Q : Polygon Plane 2) (x : Plane) :
    twoGonInverse Q x =
      (if 0 < areaForm (Q 1 - Q 0) (x - Q 0) then transfocalChordMap (Q 1) (Q 0) x
       else if areaForm (Q 1 - Q 0) (x - Q 0) < 0 then transfocalChordMap (Q 0) (Q 1) x
       else x) := by rfl

private lemma outerLengthBilliard_twoGon_eq_transfocal (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    (0 < areaForm (Q 1 - Q 0) (x - Q 0) →
      outerLengthBilliard (Q.hull ℝ) x = transfocalChordMap (Q 0) (Q 1) x) ∧
    (areaForm (Q 1 - Q 0) (x - Q 0) < 0 →
      outerLengthBilliard (Q.hull ℝ) x = transfocalChordMap (Q 1) (Q 0) x) := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [twoGon_hull_eq_segment]
    obtain ⟨-, -, -, -, -, -, hsbtw, -, hsum⟩ := segment_oneStep_of_areaForm_pos hpos
    exact (transfocalChordMap_props hx).2.2 _ hsbtw hsum.symm
  · rw [twoGon_hull_eq_segment, segment_symm]
    have hpos' : 0 < areaForm (Q 0 - Q 1) (x - Q 1) := by rw [areaForm_swap_base]; linarith
    obtain ⟨-, -, -, -, -, -, hsbtw, -, hsum⟩ := segment_oneStep_of_areaForm_pos hpos'
    exact (transfocalChordMap_props (not_collinear_twoGon_swap hx)).2.2 _ hsbtw hsum.symm

/-- `twoGonInverse Q` preserves non-collinearity with `{Q 0, Q 1}`. -/
theorem not_collinear_twoGonInverse (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    ¬ Collinear ℝ ({Q 0, Q 1, twoGonInverse Q x} : Set Plane) := by
  have hne := not_collinear_triple_iff_areaForm_ne_zero.mp hx
  rw [twoGonInverse_def]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hneg)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
    obtain ⟨hsbtw, -, -⟩ := transfocalChordMap_props hx
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hz_vec, -⟩ := sbtw_sub_eq_smul hsbtw
    refine not_collinear_triple_iff_areaForm_ne_zero.mpr ?_
    rw [hz_vec, map_smul, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (div_pos (sub_pos.mpr hθ1) hθ0).ne') hne
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hx' := not_collinear_twoGon_swap hx
    have hne' := not_collinear_triple_iff_areaForm_ne_zero.mp hx'
    obtain ⟨hsbtw, -, -⟩ := transfocalChordMap_props hx'
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hz_vec, -⟩ := sbtw_sub_eq_smul hsbtw
    refine not_collinear_triple_iff_areaForm_ne_zero.mpr ?_
    rw [← neg_ne_zero, ← areaForm_swap_base, hz_vec, map_smul, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (div_pos (sub_pos.mpr hθ1) hθ0).ne') hne'

/-- Transfocal alignment and sign flip for one reverse 2-gon step `twoGonInverse Q y`. -/
theorem sbtw_twoGonInverse_step (Q : Polygon Plane 2) {y : Plane}
    (hy : ¬ Collinear ℝ ({Q 0, Q 1, y} : Set Plane)) :
    (0 < areaForm (Q 1 - Q 0) (y - Q 0) →
      Sbtw ℝ y (Q 1) (twoGonInverse Q y) ∧
        areaForm (Q 1 - Q 0) (twoGonInverse Q y - Q 0) < 0) ∧
    (areaForm (Q 1 - Q 0) (y - Q 0) < 0 →
      Sbtw ℝ y (Q 0) (twoGonInverse Q y) ∧
        0 < areaForm (Q 1 - Q 0) (twoGonInverse Q y - Q 0)) := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hinv : twoGonInverse Q y = transfocalChordMap (Q 1) (Q 0) y := by
      rw [twoGonInverse_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    obtain ⟨hs, -, -⟩ := transfocalChordMap_props (not_collinear_twoGon_swap hy)
    rw [← hinv] at hs
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec, -⟩ := sbtw_sub_eq_smul hs
    have hy1_neg : areaForm (Q 0 - Q 1) (y - Q 1) < 0 := by rw [areaForm_swap_base]; linarith
    have hpos' : 0 < areaForm (Q 0 - Q 1) (twoGonInverse Q y - Q 1) := by
      rw [hvec, map_smul, smul_eq_mul]; nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]
    exact ⟨hs, by rw [areaForm_swap_base] at hpos'; linarith⟩
  · have hinv : twoGonInverse Q y = transfocalChordMap (Q 0) (Q 1) y := by
      rw [twoGonInverse_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hneg)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
    obtain ⟨hs, -, -⟩ := transfocalChordMap_props hy
    rw [← hinv] at hs
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec, -⟩ := sbtw_sub_eq_smul hs
    have hpos' : 0 < areaForm (Q 1 - Q 0) (twoGonInverse Q y - Q 0) := by
      rw [hvec, map_smul, smul_eq_mul]; nlinarith [div_pos (sub_pos.mpr hθ1) hθ0]
    exact ⟨hs, hpos'⟩

/-- `twoGonInverse Q` is a right inverse to `outerLengthBilliard (Q.hull ℝ)` off the line of `Q`. -/
theorem outerLengthBilliard_twoGonInverse (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    outerLengthBilliard (Q.hull ℝ) (twoGonInverse Q x) = x := by
  have hnc_inv := not_collinear_twoGonInverse Q hx
  have hne := not_collinear_triple_iff_areaForm_ne_zero.mp hx
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hinv_eq : twoGonInverse Q x = transfocalChordMap (Q 0) (Q 1) x := by
      rw [twoGonInverse_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hneg)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]
    have hz_pos := ((sbtw_twoGonInverse_step Q hx).2 hneg).2
    rw [(outerLengthBilliard_twoGon_eq_transfocal Q hnc_inv).1 hz_pos, hinv_eq,
      transfocalChordMap_involutive hx]
  · have hinv_eq : twoGonInverse Q x = transfocalChordMap (Q 1) (Q 0) x := by
      rw [twoGonInverse_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hx' := not_collinear_twoGon_swap hx
    have hz_neg := ((sbtw_twoGonInverse_step Q hx).1 hpos).2
    rw [(outerLengthBilliard_twoGon_eq_transfocal Q hnc_inv).2 hz_neg, hinv_eq,
      transfocalChordMap_involutive hx']

/-- `twoGonInverse Q` is a left inverse to `outerLengthBilliard (Q.hull ℝ)` off the line of `Q`. -/
theorem twoGonInverse_outerLengthBilliard (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    twoGonInverse Q (outerLengthBilliard (Q.hull ℝ) x) = x := by
  have hne := not_collinear_triple_iff_areaForm_ne_zero.mp hx
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hx' := not_collinear_twoGon_swap hx
    have hy_pos := ((sbtw_outerLengthBilliard_twoGon_step Q x).2 hneg).2
    rw [twoGonInverse_def, ite_eq_left_iff.mpr (fun h ↦ absurd hy_pos h),
      (outerLengthBilliard_twoGon_eq_transfocal Q hx).2 hneg, transfocalChordMap_involutive hx']
  · have hy_neg := ((sbtw_outerLengthBilliard_twoGon_step Q x).1 hpos).2
    rw [twoGonInverse_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hy_neg)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hy_neg h),
      (outerLengthBilliard_twoGon_eq_transfocal Q hx).1 hpos, transfocalChordMap_involutive hx]

/-- `outerLengthBilliard (Q.hull ℝ)` restricts to a bijection on the set of points not collinear
with `Q`. -/
theorem bijOn_outerLengthBilliard_twoGon (Q : Polygon Plane 2) :
    BijOn (outerLengthBilliard (Q.hull ℝ))
      {p | ¬ Collinear ℝ ({Q 0, Q 1, p} : Set Plane)}
      {p | ¬ Collinear ℝ ({Q 0, Q 1, p} : Set Plane)} :=
  ⟨fun _ hx ↦ not_collinear_outerLengthBilliard_twoGon Q hx,
   fun _ hx₁ _ hx₂ heq ↦ by
     have h := congrArg (twoGonInverse Q) heq
     rwa [twoGonInverse_outerLengthBilliard Q hx₁, twoGonInverse_outerLengthBilliard Q hx₂] at h,
   fun p hp ↦ ⟨twoGonInverse Q p, not_collinear_twoGonInverse Q hp,
     outerLengthBilliard_twoGonInverse Q hp⟩⟩

/-- `twoGonInverse Q x` lies on `focalEllipseThrough (Q 0) (Q 1) x`. -/
theorem twoGonInverse_mem_focalEllipseThrough (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    twoGonInverse Q x ∈ focalEllipseThrough (Q 0) (Q 1) x := by
  have hmem := outerLengthBilliard_mem_focalEllipseThrough_twoGon Q
    (not_collinear_twoGonInverse Q hx)
  rw [outerLengthBilliard_twoGonInverse Q hx, mem_focalEllipseThrough_iff] at hmem
  exact mem_focalEllipseThrough_iff.mpr hmem.symm

/-- Every reverse iterate `(twoGonInverse Q)^[k] x` lies on `focalEllipseThrough (Q 0) (Q 1) x`. -/
theorem iterate_twoGonInverse_mem_focalEllipseThrough (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) (k : ℕ) :
    (twoGonInverse Q)^[k] x ∈ focalEllipseThrough (Q 0) (Q 1) x := by
  have hiter_nc : ∀ n : ℕ, ¬ Collinear ℝ ({Q 0, Q 1, (twoGonInverse Q)^[n] x} : Set Plane) := by
    intro n; induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact not_collinear_twoGonInverse Q ih
  induction k with
  | zero => exact self_mem_focalEllipseThrough (Q 0) (Q 1) x
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_focalEllipseThrough_iff]
    exact (mem_focalEllipseThrough_iff.mp
      (twoGonInverse_mem_focalEllipseThrough Q (hiter_nc k))).trans
      (mem_focalEllipseThrough_iff.mp ih)

end Papers.arxiv_2510_11869
