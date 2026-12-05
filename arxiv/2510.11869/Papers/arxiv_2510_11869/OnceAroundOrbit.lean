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

public import Papers.arxiv_2510_11869.OrbitCrossings
public import Papers.arxiv_2510_11869.FocalEllipses
public import Papers.arxiv_2510_11869.TwoGonMap

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Virtual Ellipses, Repaired Unsteady Hausdorff Bound, and Theorem 2 (`thm:circle`)

This module formalizes the virtual ellipse `virtualEllipse Q x`, virtual-table equivalence for
`5 * diam (Q.hull ℝ) ≤ ‖x‖`, the repaired unsteady jump Hausdorff estimate `lem:unsteady`, the
finite-time once-around wrapping bound `exists_wrapsAroundAt_of_norm_ge`, and the full annulus
theorem (`thm:circle`, `fourth_polygons.tex:447-454, 456-481, 696-790`) from Lael Edwards-Costa,
*Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean Helpers -/

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet
private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane}
    (hfr : Module.finrank ℝ ℓ.direction = 1) {p q : Plane} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
  (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le (Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
    ((finrank_direction_line hpq).trans hfr.symm)) ⟨p, left_mem_affineSpan_pair ℝ p q⟩
    (affineSpan_le.mpr (pair_subset hp hq))).symm
private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q (inner ℝ (q - p) (z - p) /
      ‖q - p‖ ^ 2) = z by rw [AffineMap.lineMap_apply_module',
        ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul, show p - q = -(q - p) by abel,
    map_neg, Orientation.areaForm_apply_self, neg_zero, mul_zero]
private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_⟩
  ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [h0.ne']; linear_combination hi

/-! ### Section 1: `virtualEllipse` and Virtual-Table Equivalence (`L456-481`) -/

section VirtualTable
/-- The virtual focal ellipse `E_i` for `Q` at `x`: foci `virtualEndpoint Q x` (`f_i`) and
`Q (rightVertex Q x)` (`r_i`), passing through `outerLengthBilliard (Q.hull ℝ) x` (`x_{i+1}`). -/
noncomputable def virtualEllipse {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) :
    Set Plane :=
  focalEllipseThrough (virtualEndpoint Q x) (Q (rightVertex Q x))
    (outerLengthBilliard (Q.hull ℝ) x)
/-- Definitional expansion of `virtualEllipse`. -/
theorem virtualEllipse_def {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) :
    virtualEllipse Q x = focalEllipseThrough (virtualEndpoint Q x) (Q (rightVertex Q x))
      (outerLengthBilliard (Q.hull ℝ) x) := by rfl
/-- Membership characterization of `virtualEllipse`. -/
@[simp] theorem mem_virtualEllipse_iff {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x P : Plane} :
    P ∈ virtualEllipse Q x ↔ dist (virtualEndpoint Q x) P + dist (Q (rightVertex Q x)) P =
      dist (virtualEndpoint Q x) (outerLengthBilliard (Q.hull ℝ) x) +
        dist (Q (rightVertex Q x)) (outerLengthBilliard (Q.hull ℝ) x) := by
  rw [virtualEllipse_def, mem_focalEllipseThrough_iff]
/-- `outerLengthBilliard (Q.hull ℝ) x` always lies on `virtualEllipse Q x`. -/
theorem outerLengthBilliard_mem_virtualEllipse {n : ℕ} [NeZero n]
    (Q : Polygon Plane n) (x : Plane) :
    outerLengthBilliard (Q.hull ℝ) x ∈ virtualEllipse Q x := by simp

private lemma virtualTable_2gon_core {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    let K := Q.hull ℝ
    let f := virtualEndpoint Q x
    let r := Q (rightVertex Q x)
    let y := outerLengthBilliard K x
    let S := segment ℝ f r
    outerLengthBilliard S x = y ∧
      leftSupportLine S x = leftSupportLine K x ∧
      rightSupportLine S x = rightSupportLine K x ∧
      thirdSupportLine S x = thirdSupportLine K x ∧
      auxCircle S x = auxCircle K x ∧
      x ∈ virtualEllipse Q x := by
  intro K f r y S
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull; have hd_pos := diam_hull_pos hQ
  have hS_hull : (⟨![f, r]⟩ : Polygon Plane 2).hull ℝ = S := twoGon_hull_eq_segment _
  have hSc : IsCompact S := hS_hull ▸ (⟨![f, r]⟩ : Polygon Plane 2).isCompact_hull
  have hSv : Convex ℝ S := convex_segment f r
  have hSne : S.Nonempty := ⟨r, right_mem_segment ℝ f r⟩
  have hl_inter := leftSupportLine_inter_thirdSupportLine_eq_singleton hQ h0 hx hy hx_norm
  have hf_l : f ∈ leftSupportLine K x := ((Set.ext_iff.mp hl_inter f).mpr rfl).1
  have hf_3 : f ∈ thirdSupportLine K x := ((Set.ext_iff.mp hl_inter f).mpr rfl).2
  have hl_mem := apply_leftVertex_mem_leftSupportLine hQ hx.notMem
  have hr_mem := apply_rightVertex_mem_rightSupportLine hQ hx.notMem
  have hr_eq : r = rightTouchPoint K x := apply_rightVertex_eq_rightTouchPoint hQ hx
  have hsbtw_xry : Sbtw ℝ x r y := hr_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hx
  have hl_ne_r : Q (leftVertex Q x) ≠ r :=
    fun h ↦ leftVertex_ne_rightVertex hQ hx.notMem (hQ.injective h)
  have hw_flx := wbtw_virtualEndpoint_leftVertex hQ h0 hx hy hx_norm
  have hw_fr'y := wbtw_virtualEndpoint_rightVertex_outerLengthBilliard hQ h0 hx hy hx_norm
  set l := Q (leftVertex Q x); set r' := Q (rightVertex Q y)
  have hd_xr : 4 * Metric.diam K ≤ dist x r := by
    have h1 : ‖x‖ ≤ dist x r + dist r 0 := by simpa [dist_zero_right] using dist_triangle x r 0
    linarith [Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x)) h0]
  have hd_xl : 4 * Metric.diam K ≤ dist x l := by
    have h1 : ‖x‖ ≤ dist x l + dist l 0 := by simpa [dist_zero_right] using dist_triangle x l 0
    linarith [Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (leftVertex Q x)) h0]
  have hfx_ge : 3 * Metric.diam K ≤ dist x f := by
    have hlf_le : dist f l ≤ Metric.diam K := (dist_virtualEndpoint_leftVertex_le hQ h0 hx hy
      hx_norm).trans (Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _)
      (Q.apply_mem_hull ℝ _))
    linarith [dist_triangle x f l, dist_comm f l]
  have hfx_ne : f ≠ x := (dist_pos.mp (by linarith)).symm
  have hl_spec := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx.notMem)
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem)
  have hr'_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hy.notMem)
  have h3_eq : thirdSupportLine K x = rightSupportLine K y :=
    (rightSupportLine_outerLengthBilliard hKc hKv hKne hx).symm
  have hr'_mem : r' ∈ thirdSupportLine K x := h3_eq ▸ apply_rightVertex_mem_rightSupportLine hQ
    (outerLengthBilliard_notMem hKc hKv hKne hx)
  have hfr_area : 0 < areaForm (r - x) (f - x) := by
    have h1 : 0 ≤ areaForm (r - x) (l - x) := by
      have h0' := hr_spec.2.2.2 r ⟨Q.apply_mem_hull ℝ _, hr_mem⟩ l (Q.apply_mem_hull ℝ _)
      rw [show x - r = -(r - x) by abel, show l - r = (l - x) - (r - x) by abel, map_neg,
        LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero] at h0'
      linarith
    have h1_pos : 0 < areaForm (r - x) (l - x) := h1.lt_of_ne' fun h0' ↦ by
      have hx_lr : l ∈ rightSupportLine K x :=
        eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hr_mem hsbtw_xry.left_ne ▸
          (mem_line_iff_areaForm_eq_zero hsbtw_xry.left_ne).mpr h0'
      have hsing : l ∈ ({x} : Set Plane) :=
        leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hx.notMem
          hx.not_collinear ▸ ⟨hl_mem, hx_lr⟩
      exact hx.notMem (mem_singleton_iff.mp hsing ▸ Q.apply_mem_hull ℝ _)
    rcases hw_flx with ⟨t, ⟨ht0, ht1⟩, htl⟩
    have ht1_pos : 0 < 1 - t := by
      refine lt_of_le_of_ne (sub_nonneg.mpr ht1) fun h1 ↦ ?_
      have hlx : l = x := by rw [← htl, show t = 1 by linarith, AffineMap.lineMap_apply_one]
      exact hx.notMem (hlx ▸ Q.apply_mem_hull ℝ _)
    have hlx_smul : l - x = (1 - t) • (f - x) := by
      rw [← htl, AffineMap.lineMap_apply_module']; module
    rw [hlx_smul, map_smul, smul_eq_mul] at h1_pos
    exact (mul_pos_iff.mp h1_pos).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 ht1_pos.not_gt)
  have hnc_frx : ¬ Collinear ℝ ({f, r, x} : Set Plane) :=
    not_collinear_triple_iff_areaForm_ne_zero.mpr (by
      have h_eq : areaForm (r - f) (x - f) = -areaForm (r - x) (f - x) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [h_eq]; exact neg_ne_zero.mpr hfr_area.ne')
  have hS_ns : IsOneStepNonsingular S x := by
    rw [← hS_hull]; exact isOneStepNonsingular_twoGon ⟨![f, r]⟩ hnc_frx
  have hxS : x ∉ S := hS_ns.notMem
  have hS_nc : ¬ Collinear ℝ (insert x S) := hS_ns.not_collinear
  have hinter_f : S ∩ (line[ℝ, x, f] : Set Plane) = {f} := by
    ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hzS, hzℓ⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := mem_segment_iff_wbtw.mp hzS
      have hcalc : areaForm (f - x) (t • (r - f) + f - x) = t * areaForm (f - x) (r - x) := by
        rw [show t • (r - f) + f - x = (f - x) + t • ((r - x) - (f - x)) by module, map_add,
          Orientation.areaForm_apply_self, zero_add, map_smul, map_sub,
          Orientation.areaForm_apply_self, sub_zero, smul_eq_mul]
      rw [stdPlaneOrientation.areaForm_swap (r - x) (f - x)] at hfr_area
      have h0'' : t * areaForm (f - x) (r - x) = 0 := by
        have hz0 := (mem_line_iff_areaForm_eq_zero hfx_ne.symm).mp hzℓ
        rw [← htz, AffineMap.lineMap_apply_module'] at hz0
        rwa [hcalc] at hz0
      have ht0' : t = 0 := (mul_eq_zero.mp h0'').resolve_right (by linarith)
      rw [← htz, ht0', AffineMap.lineMap_apply_zero]
    · rw [hz]; exact ⟨left_mem_segment ℝ f r, right_mem_affineSpan_pair ℝ x f⟩
  have hinter_r : S ∩ (line[ℝ, x, r] : Set Plane) = {r} := by
    ext z; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hzS, hzℓ⟩ ↦ ?_, fun hz ↦ ?_⟩
    · dsimp [S] at hzS; rw [segment_symm ℝ f r] at hzS
      obtain ⟨t, -, htz⟩ := mem_segment_iff_wbtw.mp hzS
      have hz0 := (mem_line_iff_areaForm_eq_zero hsbtw_xry.left_ne).mp hzℓ
      have hcalc : areaForm (r - x) (AffineMap.lineMap r f t - x) =
          t * areaForm (r - x) (f - x) := by
        rw [AffineMap.lineMap_apply_module',
          show t • (f - r) + r - x = (r - x) + t • ((f - x) - (r - x)) by module, map_add,
          Orientation.areaForm_apply_self, zero_add, map_smul, map_sub,
          Orientation.areaForm_apply_self, sub_zero, smul_eq_mul]
      rw [← htz, hcalc, mul_eq_zero] at hz0
      rw [← htz, hz0.resolve_right hfr_area.ne', AffineMap.lineMap_apply_zero]
    · rw [hz]; exact ⟨right_mem_segment ℝ f r, right_mem_affineSpan_pair ℝ x r⟩
  have hl_eq_S : leftSupportLine S x = leftSupportLine K x := by
    have hl_line : leftSupportLine K x = line[ℝ, x, f] :=
      eq_line_of_finrank_one hl_spec.1 hl_spec.2.1 hf_l hfx_ne.symm
    rw [hl_line]; symm; rw [eq_leftSupportLine_iff hSc hSv hSne hxS, isLeftSupportLineThrough_iff]
    refine ⟨finrank_direction_line hfx_ne.symm, left_mem_affineSpan_pair ℝ x f,
      ⟨f, left_mem_segment ℝ f r, right_mem_affineSpan_pair ℝ x f⟩, fun q hq z hzS ↦ ?_⟩
    rw [hinter_f, mem_singleton_iff] at hq; rw [hq]
    obtain ⟨t, ⟨ht0, _⟩, htz⟩ := mem_segment_iff_wbtw.mp hzS
    rw [← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul]
    have hfx_r : 0 < areaForm (x - f) (r - f) := by
      have h_eq : areaForm (x - f) (r - f) = areaForm (r - x) (f - x) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [h_eq]; exact hfr_area
    exact mul_nonneg ht0 hfx_r.le
  have hr_eq_S : rightSupportLine S x = rightSupportLine K x := by
    have hr_line : rightSupportLine K x = line[ℝ, x, r] :=
      eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hr_mem hsbtw_xry.left_ne
    rw [hr_line]; symm
    rw [eq_rightSupportLine_iff hSc hSv hSne hxS, isRightSupportLineThrough_iff]
    refine ⟨finrank_direction_line hsbtw_xry.left_ne, left_mem_affineSpan_pair ℝ x r,
      ⟨r, right_mem_segment ℝ f r, right_mem_affineSpan_pair ℝ x r⟩, fun q hq z hzS ↦ ?_⟩
    rw [hinter_r, mem_singleton_iff] at hq; rw [hq]
    dsimp [S] at hzS; rw [segment_symm ℝ f r] at hzS
    obtain ⟨t, ⟨ht0, _⟩, htz⟩ := mem_segment_iff_wbtw.mp hzS
    rw [← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul,
      show f - r = (f - x) - (r - x) by abel, show x - r = -(r - x) by abel, map_neg,
      LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero]
    nlinarith
  have hp_eq_S : rightTouchPoint S x = r :=
    (eq_rightTouchPoint_of_mem hSc hSv hSne hS_ns
      ⟨right_mem_segment ℝ f r, hr_eq_S ▸ hr_mem⟩).symm
  have haux_eq : auxCircle S x = auxCircle K x := by
    symm
    rw [eq_auxCircle_iff hSc hSv hSne hxS hS_nc, hl_eq_S, hr_eq_S, hp_eq_S, hr_eq]
    exact (eq_auxCircle_iff hKc hKv hKne hx.notMem hx.not_collinear).mp rfl
  have hf_lt_y : f ≠ y := fun h ↦ by
    have := congrArg (· ∈ leftSupportLine K x) h
    have hy_l : y ∈ leftSupportLine K x := this.mp hf_l
    have hy_r : y ∈ rightSupportLine K x :=
      ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton
        hKc hKv hKne hx) y).mpr rfl).1
    have hyx : y = x := mem_singleton_iff.mp
      (leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hx.notMem
        hx.not_collinear ▸ ⟨hy_l, hy_r⟩)
    exact hsbtw_xry.left_ne_right hyx.symm
  have h3_sup_S : IsSupportLine S (thirdSupportLine K x) := by
    have h3_com := (isCommonSupportLine_iff.mp
      (isCommonSupportLine_thirdSupportLine hKc hKv hKne hx)).1
    obtain ⟨hfr3, -, v, hv_dir, hv_ne, hsup3⟩ := isSupportLine_iff.mp h3_com
    have hsup3_f := hsup3 f hf_3 r (Q.apply_mem_hull ℝ _)
    have hline3 : thirdSupportLine K x = line[ℝ, f, y] :=
      eq_line_of_finrank_one hfr3 hf_3
        ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx)
          y).mpr rfl).2 hf_lt_y
    refine isSupportLine_iff.mpr ⟨hfr3, ⟨f, left_mem_segment ℝ f r, hf_3⟩, v, hv_dir, hv_ne,
      fun p hp z hzS ↦ ?_⟩
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := mem_segment_iff_wbtw.mp hzS
    have hpf : areaForm v (p - f) = 0 := by
      rcases Submodule.mem_span_singleton.mp (by
        have heq : Submodule.span ℝ {v} = (thirdSupportLine K x).direction :=
          Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_dir)
            ((finrank_span_singleton hv_ne).trans hfr3.symm)
        rw [heq]; exact AffineSubspace.vsub_mem_direction hp hf_3) with ⟨s, hs⟩
      change s • v = p - f at hs
      rw [← hs, map_smul, Orientation.areaForm_apply_self, smul_zero]
    rw [show z - p = (z - f) - (p - f) by abel, map_sub, hpf, sub_zero,
      ← htz, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul]
    exact mul_nonneg ht0 hsup3_f
  have h3_com_S : IsCommonSupportLine S (auxCircle S x) (thirdSupportLine K x) :=
    isCommonSupportLine_iff.mpr ⟨h3_sup_S, haux_eq ▸
      (isCommonSupportLine_iff.mp (isCommonSupportLine_thirdSupportLine hKc hKv hKne hx)).2⟩
  have h3_eq_S : thirdSupportLine S x = thirdSupportLine K x := by
    have hmem : thirdSupportLine K x ∈ {ℓ | IsCommonSupportLine S (auxCircle S x) ℓ} := h3_com_S
    rw [commonSupportLines_auxCircle_eq hSc hSv hSne hS_ns, mem_insert_iff, mem_insert_iff,
      mem_singleton_iff, hl_eq_S, hr_eq_S] at hmem
    rcases hmem with h1 | h2 | h3
    · exact absurd h1.symm (leftSupportLine_ne_thirdSupportLine hKc hKv hKne hx)
    · exact absurd h2.symm (rightSupportLine_ne_thirdSupportLine hKc hKv hKne hx)
    · exact h3.symm
  have hT_eq : outerLengthBilliard S x = y := by
    have h1 := ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hSc hSv hSne
      hS_ns) (outerLengthBilliard S x)).mpr rfl)
    rw [hr_eq_S, h3_eq_S, rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx,
      mem_singleton_iff] at h1
    exact h1
  have hx_el : x ∈ virtualEllipse Q x := by
    have hmem := outerLengthBilliard_mem_focalEllipseThrough_twoGon ⟨![f, r]⟩ hnc_frx
    change outerLengthBilliard ((⟨![f, r]⟩ : Polygon Plane 2).hull ℝ) x ∈
      focalEllipseThrough f r x at hmem
    rw [hS_hull, hT_eq, mem_focalEllipseThrough_iff] at hmem
    exact mem_virtualEllipse_iff.mpr hmem.symm
  exact ⟨hT_eq, hl_eq_S, hr_eq_S, h3_eq_S, haux_eq, hx_el⟩

/-- Virtual-table equivalence (`fourth_polygons.tex:456-481`): for `5 * diam (Q.hull ℝ) ≤ ‖x‖`,
the billiard map on `Q.hull ℝ` coincides at `x` with the 2-gon map on
`segment ℝ (virtualEndpoint Q x) (Q (rightVertex Q x))`. -/
theorem outerLengthBilliard_eq_virtualSegment {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    {x : Plane} (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    outerLengthBilliard (Q.hull ℝ) x =
      outerLengthBilliard (segment ℝ (virtualEndpoint Q x) (Q (rightVertex Q x))) x :=
  (virtualTable_2gon_core hQ h0 hx hy hx_norm).1.symm

/-- For `5 * diam (Q.hull ℝ) ≤ ‖x‖`, `x` itself lies on `virtualEllipse Q x`. -/
theorem mem_virtualEllipse_self {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    x ∈ virtualEllipse Q x :=
  (virtualTable_2gon_core hQ h0 hx hy hx_norm).2.2.2.2.2

end VirtualTable

/-! ### Section 2: Repaired Lemma 3.11 (`lem:unsteady`, `fourth_polygons.tex:696-758`) -/

section UnsteadyJump

private lemma focalEllipseThrough_comm (A B D : Plane) :
    focalEllipseThrough A B D = focalEllipseThrough B A D := by
  ext P; simp only [mem_focalEllipseThrough_iff]; constructor <;> intro h <;> linarith

private lemma wbtw_sub_dist_add {B C D : Plane} (h : Wbtw ℝ B C D) :
    dist B D = dist B C + dist C D := by
  rcases h with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1)]; ring

private lemma hausdorffDist_focalEllipseThrough_wbtw_le {A B C D : Plane} {d : ℝ}
    (hBCD : Wbtw ℝ B C D) (hAC_d : dist A C ≤ d) (hAB_2d : dist A B ≤ 2 * d)
    (hCD_le : 3 * d ≤ dist C D) (hd : 0 < d) :
    Metric.hausdorffDist (focalEllipseThrough A B D) (focalEllipseThrough A C D) ≤
      2 * dist B C := by
  have hBC_nn : 0 ≤ dist B C := dist_nonneg
  set a₀ := (dist A D + dist C D) / 2
  set a₁ := (dist A D + dist B D) / 2
  set a₂ := a₀ + dist B C
  have hBD_eq : dist B D = dist B C + dist C D := wbtw_sub_dist_add hBCD
  have ha₁_eq : a₁ = a₀ + dist B C / 2 := by dsimp [a₀, a₁]; linarith
  have hAC_lt : dist A C < 2 * a₀ := by
    have htri : dist C D ≤ dist A D + dist A C := by
      calc dist C D ≤ dist C A + dist A D := dist_triangle C A D
        _ = dist A D + dist A C := by rw [dist_comm C A, add_comm]
    dsimp [a₀]; linarith
  have hAB_lt : dist A B < 2 * a₁ := by
    have htri : dist B D ≤ dist A D + dist A B := by
      calc dist B D ≤ dist B A + dist A D := dist_triangle B A D
        _ = dist A D + dist A B := by rw [dist_comm B A, add_comm]
    dsimp [a₁]; linarith [dist_triangle B C D, show dist B C + dist C D ≤ dist B D by linarith]
  have ha₂_lt : dist A C < 2 * a₂ := by dsimp [a₂]; linarith
  have ha₀_ge : 2 * d ≤ a₀ := by
    have htri : dist C D ≤ dist A D + dist A C := by
      calc dist C D ≤ dist C A + dist A D := dist_triangle C A D
        _ = dist A D + dist A C := by rw [dist_comm C A, add_comm]
    dsimp [a₀]; linarith
  have he₀ : focalEccentricity A C a₀ ≤ 1 / 2 := by
    rw [focalEccentricity_def, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have he₂ : focalEccentricity A C a₂ ≤ 1 / 2 := by
    rw [focalEccentricity_def, div_le_div_iff₀ (by dsimp [a₂]; linarith) zero_lt_two]
    dsimp [a₂]; linarith
  have hsub₁ : focalRegion A C a₀ ⊆ focalRegion A B a₁ :=
    focalRegion_subset_of_wbtw A hBCD
  have hsub₂ : focalRegion A B a₁ ⊆ focalRegion A C a₂ := fun P hP ↦ by
    rw [mem_focalRegion_iff] at hP ⊢
    have htri : dist C P ≤ dist B P + dist B C := by
      calc dist C P ≤ dist C B + dist B P := dist_triangle C B P
        _ = dist B P + dist B C := by rw [dist_comm C B, add_comm]
    dsimp [a₂]; linarith [hBD_eq]
  have hsand :=
    hausdorffDist_focalEllipse_le_of_focalRegion_subset hAC_lt ha₂_lt hAB_lt hsub₁ hsub₂
  have hconf := hausdorffDist_confocal_focalEllipse_le hAC_lt ha₂_lt he₀ he₂
  have heq_abs : |a₂ - a₀| = dist B C := by
    dsimp [a₂]; rw [add_sub_cancel_left, abs_of_nonneg hBC_nn]
  rw [heq_abs] at hconf
  have hle : Metric.hausdorffDist (focalEllipse A C a₂) (focalEllipse A B a₁) ≤ 2 * dist B C :=
    hsand.trans (by rw [Metric.hausdorffDist_comm]; exact hconf)
  have hleft :
      Metric.hausdorffDist (focalEllipse A C a₀) (focalEllipse A B a₁) ≤ 2 * dist B C := by
    have hs₁ : focalRegion A C a₀ ⊆ focalRegion A B a₁ := hsub₁
    have hs₂ : focalRegion A B a₁ ⊆ focalRegion A C a₂ := hsub₂
    have hf1 := hausdorffDist_frontier_left_le_of_subset
      (isCompact_focalRegion A C a₀) (convex_focalRegion A C a₀)
      ((nonempty_focalEllipse hAC_lt).mono (focalEllipse_subset_focalRegion _ _ _))
      (isCompact_focalRegion A B a₁) (convex_focalRegion A B a₁)
      (isCompact_focalRegion A C a₂) hs₁ hs₂
    rw [frontier_focalRegion hAC_lt, frontier_focalRegion hAB_lt, frontier_focalRegion ha₂_lt]
      at hf1
    exact hf1.trans hconf
  rw [focalEllipseThrough_def, focalEllipseThrough_def, Metric.hausdorffDist_comm]
  exact hleft

private lemma dist_rightVertex_outerLengthBilliard_ge {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hx_norm : 6 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    3 * Metric.diam (Q.hull ℝ) ≤
      dist (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)))
        (outerLengthBilliard (Q.hull ℝ) x) := by
  set K := Q.hull ℝ; set d := Metric.diam K; set y := outerLengthBilliard K x
  set r := Q (rightVertex Q x); set r' := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull; have hr_eq := apply_rightVertex_eq_rightTouchPoint hQ hx
  have hr_norm : dist r 0 ≤ d :=
    Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x)) h0
  have hx_r : 5 * d ≤ dist x r := by
    have h1 : ‖x‖ ≤ dist x r + dist r 0 := by simpa [dist_zero_right] using dist_triangle x r 0
    linarith
  have hr_y : 4 * d ≤ dist r y := by
    have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rw [← hr_eq] at hu
    linarith [(abs_sub_le_iff.mp hu).1]
  have hrr' : dist r r' ≤ d :=
    Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x))
      (Q.apply_mem_hull ℝ (rightVertex Q y))
  have hy_r' : 3 * d ≤ dist y r' := by
    have h1 : dist r y ≤ dist y r' + dist r r' := by
      calc dist r y ≤ dist r r' + dist r' y := dist_triangle r r' y
        _ = dist y r' + dist r r' := by rw [dist_comm r' y, add_comm]
    linarith
  rwa [dist_comm]

private lemma norm_outerLengthBilliard_ge {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    {c : ℝ} (hc : c * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    (c - 3) * Metric.diam (Q.hull ℝ) ≤ ‖outerLengthBilliard (Q.hull ℝ) x‖ := by
  set K := Q.hull ℝ; set d := Metric.diam K; set r := Q (rightVertex Q x)
  set y := outerLengthBilliard K x
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull; have hr_eq := apply_rightVertex_eq_rightTouchPoint hQ hx
  have hr_norm : dist r 0 ≤ d :=
    Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x)) h0
  have hx_r : (c - 1) * d ≤ dist x r := by
    have h1 : ‖x‖ ≤ dist x r + dist r 0 := by simpa [dist_zero_right] using dist_triangle x r 0
    linarith
  have hr_y : (c - 2) * d ≤ dist r y := by
    have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rw [← hr_eq] at hu
    linarith [(abs_sub_le_iff.mp hu).1]
  have h1 : dist r y ≤ ‖y‖ + dist r 0 := by
    calc dist r y ≤ dist r 0 + dist 0 y := dist_triangle r 0 y
      _ = ‖y‖ + dist r 0 := by rw [dist_zero_left, add_comm]
  linarith

/-- Base estimate for Lemma 3.11 (`lem:unsteady`): for `‖x‖ ≥ 6d`, the Hausdorff distance
between `virtualEllipse Q x` and
`focalEllipseThrough (Q (rightVertex Q x)) (Q (rightVertex Q (T x))) (T x)` is at most
`2 * dist (Q (leftVertex Q x)) (Q (rightVertex Q (T x)))`. -/
theorem hausdorffDist_virtualEllipse_base {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 6 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    let K := Q.hull ℝ
    let y := outerLengthBilliard K x
    Metric.hausdorffDist (virtualEllipse Q x)
      (focalEllipseThrough (Q (rightVertex Q x)) (Q (rightVertex Q y)) y) ≤
      2 * dist (Q (leftVertex Q x)) (Q (rightVertex Q y)) := by
  intro K y
  set d := Metric.diam K; set f := virtualEndpoint Q x; set l := Q (leftVertex Q x)
  set r := Q (rightVertex Q x); set r' := Q (rightVertex Q y)
  have hd_pos := diam_hull_pos hQ; have hKbdd := Q.isBounded_hull
  have hx5 : 5 * d ≤ ‖x‖ := by linarith
  have hfr'_le : dist f r' ≤ dist l r' :=
    dist_virtualEndpoint_rightVertex_outerLengthBilliard_le hQ h0 hx hy hx5
  have hrr'_le_d : dist r r' ≤ d :=
    Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) (Q.apply_mem_hull ℝ _)
  have hrf_2d : dist r f ≤ 2 * d := by
    rw [dist_comm]; exact dist_virtualEndpoint_rightVertex_le_two_mul_diam hQ h0 hx hy hx5
  have hr'y_3d : 3 * d ≤ dist r' y := dist_rightVertex_outerLengthBilliard_ge hQ h0 hx hx_norm
  have hw := wbtw_virtualEndpoint_rightVertex_outerLengthBilliard hQ h0 hx hy hx5
  have hbase :=
    (hausdorffDist_focalEllipseThrough_wbtw_le hw hrr'_le_d hrf_2d hr'y_3d hd_pos).trans
      (mul_le_mul_of_nonneg_left hfr'_le zero_le_two)
  change Metric.hausdorffDist (virtualEllipse Q x) (focalEllipseThrough r r' y) ≤ 2 * dist l r'
  rw [virtualEllipse_def, focalEllipseThrough_comm f r y]
  exact hbase

private lemma areaForm_sub_vertex_pos_of_mem_leftSupport {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {y : Plane}
    (hy : IsOneStepNonsingular (Q.hull ℝ) y) :
    0 < areaForm (Q (rightVertex Q y) - y) (Q (leftVertex Q y) - y) := by
  set K := Q.hull ℝ; set l := Q (leftVertex Q y); set r := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hy.notMem)
  have hr_mem := apply_rightVertex_mem_rightSupportLine hQ hy.notMem
  have hl_mem := apply_leftVertex_mem_leftSupportLine hQ hy.notMem
  have hne : r ≠ y := fun h ↦ hy.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have h1 : 0 ≤ areaForm (r - y) (l - y) := by
    have h0' := hr_spec.2.2.2 r ⟨Q.apply_mem_hull ℝ _, hr_mem⟩ l (Q.apply_mem_hull ℝ _)
    rw [show y - r = -(r - y) by abel, show l - r = (l - y) - (r - y) by abel, map_neg,
      LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero] at h0'
    linarith
  refine h1.lt_of_ne' fun h0' ↦ ?_
  have hl_r : l ∈ rightSupportLine K y :=
    eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hr_mem hne.symm ▸
      (mem_line_iff_areaForm_eq_zero hne.symm).mpr h0'
  have hsing : l ∈ ({y} : Set Plane) :=
    leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hy.notMem hy.not_collinear ▸
      ⟨hl_mem, hl_r⟩
  exact hy.notMem (mem_singleton_iff.mp hsing ▸ Q.apply_mem_hull ℝ _)

private lemma mem_virtualEllipse_of_isSteady {n : ℕ} [NeZero n] {Q : Polygon Plane n} {y : Plane}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hy : IsOneStepNonsingular (Q.hull ℝ) y) (hst : IsSteady Q y) :
    y ∈ virtualEllipse Q y := by
  set K := Q.hull ℝ; set z := outerLengthBilliard K y
  set l := Q (leftVertex Q y); set r := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hS_hull : (⟨![l, r]⟩ : Polygon Plane 2).hull ℝ = segment ℝ l r := twoGon_hull_eq_segment _
  have hSc : IsCompact (segment ℝ l r) :=
    hS_hull ▸ (⟨![l, r]⟩ : Polygon Plane 2).isCompact_hull
  have hSv : Convex ℝ (segment ℝ l r) := convex_segment l r
  have hSne : (segment ℝ l r).Nonempty := ⟨l, left_mem_segment ℝ l r⟩
  have hl_l : l ∈ leftSupportLine K y := apply_leftVertex_mem_leftSupportLine hQ hy.notMem
  have hr_r : r ∈ rightSupportLine K y := apply_rightVertex_mem_rightSupportLine hQ hy.notMem
  have hl_3 : l ∈ thirdSupportLine K y := by
    rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hy]
    change Q (leftVertex Q y) ∈ _; rw [isSteady_iff.mp hst]
    exact apply_rightVertex_mem_rightSupportLine hQ (outerLengthBilliard_notMem hKc hKv hKne hy)
  have harea : 0 < areaForm (r - y) (l - y) := areaForm_sub_vertex_pos_of_mem_leftSupport hQ hy
  have hnc : ¬ Collinear ℝ ({l, r, y} : Set Plane) :=
    not_collinear_triple_iff_areaForm_ne_zero.mpr (by
      have h_eq : areaForm (r - l) (y - l) = -areaForm (r - y) (l - y) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [h_eq]; exact neg_ne_zero.mpr harea.ne')
  have hS_ns : IsOneStepNonsingular (segment ℝ l r) y := by
    rw [← hS_hull]; exact isOneStepNonsingular_twoGon ⟨![l, r]⟩ hnc
  have hyS : y ∉ segment ℝ l r := hS_ns.notMem
  have hS_nc : ¬ Collinear ℝ (insert y (segment ℝ l r)) := hS_ns.not_collinear
  have hly_ne : l ≠ y := fun h ↦ hy.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have hry_ne : r ≠ y := fun h ↦ hy.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have hl_spec := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hy.notMem)
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hy.notMem)
  have hinter_l : segment ℝ l r ∩ (line[ℝ, y, l] : Set Plane) = {l} := by
    ext w; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hwS, hwℓ⟩ ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨t, -, htw⟩ := mem_segment_iff_wbtw.mp hwS
      have h0 := (mem_line_iff_areaForm_eq_zero hly_ne.symm).mp hwℓ
      have hcalc : areaForm (l - y) (t • (r - l) + l - y) = t * areaForm (l - y) (r - y) := by
        rw [show t • (r - l) + l - y = (l - y) + t • ((r - y) - (l - y)) by module, map_add,
          Orientation.areaForm_apply_self, zero_add, map_smul, map_sub,
          Orientation.areaForm_apply_self, sub_zero, smul_eq_mul]
      rw [← htw, AffineMap.lineMap_apply_module', hcalc, mul_eq_zero,
        stdPlaneOrientation.areaForm_swap (l - y) (r - y)] at h0
      rw [← htw, h0.resolve_right (by linarith), AffineMap.lineMap_apply_zero]
    · rw [hw]; exact ⟨left_mem_segment ℝ l r, right_mem_affineSpan_pair ℝ y l⟩
  have hinter_r : segment ℝ l r ∩ (line[ℝ, y, r] : Set Plane) = {r} := by
    ext w; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨hwS, hwℓ⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [segment_symm ℝ l r] at hwS
      obtain ⟨t, -, htw⟩ := mem_segment_iff_wbtw.mp hwS
      have h0 := (mem_line_iff_areaForm_eq_zero hry_ne.symm).mp hwℓ
      have hcalc : areaForm (r - y) (AffineMap.lineMap r l t - y) =
          t * areaForm (r - y) (l - y) := by
        rw [AffineMap.lineMap_apply_module',
          show t • (l - r) + r - y = (r - y) + t • ((l - y) - (r - y)) by module, map_add,
          Orientation.areaForm_apply_self, zero_add, map_smul, map_sub,
          Orientation.areaForm_apply_self, sub_zero, smul_eq_mul]
      rw [← htw, hcalc, mul_eq_zero] at h0
      rw [← htw, h0.resolve_right harea.ne', AffineMap.lineMap_apply_zero]
    · rw [hw]; exact ⟨right_mem_segment ℝ l r, right_mem_affineSpan_pair ℝ y r⟩
  have hl_eq_S : leftSupportLine (segment ℝ l r) y = leftSupportLine K y := by
    rw [eq_line_of_finrank_one hl_spec.1 hl_spec.2.1 hl_l hly_ne.symm]; symm
    rw [eq_leftSupportLine_iff hSc hSv hSne hyS, isLeftSupportLineThrough_iff]
    refine ⟨finrank_direction_line hly_ne.symm, left_mem_affineSpan_pair ℝ y l,
      ⟨l, left_mem_segment ℝ l r, right_mem_affineSpan_pair ℝ y l⟩, fun q hq w hwS ↦ ?_⟩
    rw [hinter_l, mem_singleton_iff] at hq; rw [hq]
    obtain ⟨t, ⟨ht0, _⟩, htw⟩ := mem_segment_iff_wbtw.mp hwS
    rw [← htw, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul]
    have hyl_r : 0 < areaForm (y - l) (r - l) := by
      have h_eq : areaForm (y - l) (r - l) = areaForm (r - y) (l - y) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [h_eq]; exact harea
    exact mul_nonneg ht0 hyl_r.le
  have hr_eq_S : rightSupportLine (segment ℝ l r) y = rightSupportLine K y := by
    rw [eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hr_r hry_ne.symm]; symm
    rw [eq_rightSupportLine_iff hSc hSv hSne hyS, isRightSupportLineThrough_iff]
    refine ⟨finrank_direction_line hry_ne.symm, left_mem_affineSpan_pair ℝ y r,
      ⟨r, right_mem_segment ℝ l r, right_mem_affineSpan_pair ℝ y r⟩, fun q hq w hwS ↦ ?_⟩
    rw [hinter_r, mem_singleton_iff] at hq; rw [hq]
    rw [segment_symm ℝ l r] at hwS
    obtain ⟨t, ⟨ht0, _⟩, htw⟩ := mem_segment_iff_wbtw.mp hwS
    rw [← htw, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul,
      show l - r = (l - y) - (r - y) by abel, show y - r = -(r - y) by abel, map_neg,
      LinearMap.neg_apply, map_sub, Orientation.areaForm_apply_self, sub_zero]
    nlinarith
  have hp_eq_S : rightTouchPoint (segment ℝ l r) y = r :=
    (eq_rightTouchPoint_of_mem hSc hSv hSne hS_ns
      ⟨right_mem_segment ℝ l r, hr_eq_S ▸ hr_r⟩).symm
  have haux_eq : auxCircle (segment ℝ l r) y = auxCircle K y := by
    symm
    rw [eq_auxCircle_iff hSc hSv hSne hyS hS_nc, hl_eq_S, hr_eq_S, hp_eq_S]
    have hr_y : r = rightTouchPoint K y := apply_rightVertex_eq_rightTouchPoint hQ hy
    rw [hr_y]; exact (eq_auxCircle_iff hKc hKv hKne hy.notMem hy.not_collinear).mp rfl
  have h3_sup_S : IsSupportLine (segment ℝ l r) (thirdSupportLine K y) := by
    obtain ⟨hfr3, -, v, hv_dir, hv_ne, hsup3⟩ := isSupportLine_iff.mp
      (isCommonSupportLine_iff.mp (isCommonSupportLine_thirdSupportLine hKc hKv hKne hy)).1
    have hsup3_l := hsup3 l hl_3 r (Q.apply_mem_hull ℝ _)
    refine isSupportLine_iff.mpr ⟨hfr3, ⟨l, left_mem_segment ℝ l r, hl_3⟩, v, hv_dir, hv_ne,
      fun p hp w hwS ↦ ?_⟩
    obtain ⟨t, ⟨ht0, _⟩, htw⟩ := mem_segment_iff_wbtw.mp hwS
    have hpl : areaForm v (p - l) = 0 := by
      rcases Submodule.mem_span_singleton.mp (by
        have heq : Submodule.span ℝ {v} = (thirdSupportLine K y).direction :=
          Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_dir)
            ((finrank_span_singleton hv_ne).trans hfr3.symm)
        rw [heq]; exact AffineSubspace.vsub_mem_direction hp hl_3) with ⟨s, hs⟩
      change s • v = p - l at hs
      rw [← hs, map_smul, Orientation.areaForm_apply_self, smul_zero]
    rw [show w - p = (w - l) - (p - l) by abel, map_sub, hpl, sub_zero,
      ← htw, AffineMap.lineMap_apply_module', add_sub_cancel_right, map_smul, smul_eq_mul]
    exact mul_nonneg ht0 hsup3_l
  have h3_eq_S : thirdSupportLine (segment ℝ l r) y = thirdSupportLine K y := by
    have hmem : thirdSupportLine K y ∈
        {ℓ | IsCommonSupportLine (segment ℝ l r) (auxCircle (segment ℝ l r) y) ℓ} :=
      isCommonSupportLine_iff.mpr ⟨h3_sup_S, haux_eq ▸
        (isCommonSupportLine_iff.mp (isCommonSupportLine_thirdSupportLine hKc hKv hKne hy)).2⟩
    rw [commonSupportLines_auxCircle_eq hSc hSv hSne hS_ns, mem_insert_iff, mem_insert_iff,
      mem_singleton_iff, hl_eq_S, hr_eq_S] at hmem
    rcases hmem with h1 | h2 | h3
    · exact absurd h1.symm (leftSupportLine_ne_thirdSupportLine hKc hKv hKne hy)
    · exact absurd h2.symm (rightSupportLine_ne_thirdSupportLine hKc hKv hKne hy)
    · exact h3.symm
  have hT_eq : outerLengthBilliard (segment ℝ l r) y = z := by
    have h1 := ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton hSc hSv hSne
      hS_ns) (outerLengthBilliard (segment ℝ l r) y)).mpr rfl)
    rwa [hr_eq_S, h3_eq_S, rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hy,
      mem_singleton_iff] at h1
  have hmem := outerLengthBilliard_mem_focalEllipseThrough_twoGon ⟨![l, r]⟩ hnc
  change outerLengthBilliard ((⟨![l, r]⟩ : Polygon Plane 2).hull ℝ) y ∈
    focalEllipseThrough l r y at hmem
  rw [hS_hull, hT_eq, mem_focalEllipseThrough_iff] at hmem
  rw [mem_virtualEllipse_iff, virtualEndpoint_of_isSteady hst]; exact hmem.symm

private lemma focalEllipse_nonempty_and_compact_of_ge {n : ℕ} [NeZero n] (Q : Polygon Plane n)
    (p : Plane) : (virtualEllipse Q p).Nonempty ∧ IsCompact (virtualEllipse Q p) := by
  refine ⟨⟨outerLengthBilliard (Q.hull ℝ) p, outerLengthBilliard_mem_virtualEllipse Q p⟩, ?_⟩
  rw [virtualEllipse_def, focalEllipseThrough_def]; exact isCompact_focalEllipse _ _ _

/-- Steady-successor specialization of Lemma 3.11 (`lem:unsteady`): if `6 * diam ≤ ‖x‖` and
`IsSteady Q (T x)`, then
`d_H(virtualEllipse Q x, virtualEllipse Q (T x)) ≤ 2 * dist (Q l_0) (Q r_1)`. -/
theorem hausdorffDist_virtualEllipse_le_of_isSteady_succ {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    {x : Plane} (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 6 * Metric.diam (Q.hull ℝ) ≤ ‖x‖)
    (hst : IsSteady Q (outerLengthBilliard (Q.hull ℝ) x)) :
    Metric.hausdorffDist (virtualEllipse Q x)
        (virtualEllipse Q (outerLengthBilliard (Q.hull ℝ) x)) ≤
      2 * dist (Q (leftVertex Q x))
        (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) := by
  set y := outerLengthBilliard (Q.hull ℝ) x; set r := Q (rightVertex Q x)
  set r' := Q (rightVertex Q y)
  have hy_mem : y ∈ virtualEllipse Q y := mem_virtualEllipse_of_isSteady hQ hy hst
  have hE1_eq : virtualEllipse Q y = focalEllipseThrough r r' y := by
    rw [virtualEllipse_def, virtualEndpoint_of_isSteady hst, leftVertex_outerLengthBilliard hQ hx]
    ext P; simp only [mem_focalEllipseThrough_iff]
    have hmem := mem_virtualEllipse_iff.mp hy_mem
    rw [virtualEndpoint_of_isSteady hst, leftVertex_outerLengthBilliard hQ hx] at hmem
    rw [← hmem]
  rw [hE1_eq]; exact hausdorffDist_virtualEllipse_base hQ h0 hx hy hx_norm

/-- **Lemma 3.11 (repaired, `lem:unsteady`, `fourth_polygons.tex:696-701`)**: for
`8 * diam ≤ ‖x‖`, `d_H(E_i, E_{i+1}) ≤ 2 * |l_i r_{i+1}| + 2 * |l_{i+1} r_{i+2}|`. -/
theorem hausdorffDist_virtualEllipse_le {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hz : IsOneStepNonsingular (Q.hull ℝ)
      (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)))
    (hx_norm : 8 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    let K := Q.hull ℝ; let y := outerLengthBilliard K x; let z := outerLengthBilliard K y
    Metric.hausdorffDist (virtualEllipse Q x) (virtualEllipse Q y) ≤
      2 * dist (Q (leftVertex Q x)) (Q (rightVertex Q y)) +
        2 * dist (Q (leftVertex Q y)) (Q (rightVertex Q z)) := by
  intro K y z
  set d := Metric.diam K; set r := Q (rightVertex Q x); set r' := Q (rightVertex Q y)
  set l' := Q (leftVertex Q y); set f' := virtualEndpoint Q y
  have hd_pos := diam_hull_pos hQ; have hKbdd := Q.isBounded_hull
  have hy_norm : 5 * d ≤ ‖y‖ := by
    have h := norm_outerLengthBilliard_ge hQ h0 hx hx_norm; linarith
  have hx_norm6 : 6 * d ≤ ‖x‖ := by linarith
  have hl'_eq : l' = r := congrArg Q (leftVertex_outerLengthBilliard hQ hx)
  set M := focalEllipseThrough r r' y
  have hE₀_M := hausdorffDist_virtualEllipse_base hQ h0 hx hy hx_norm6
  have hy_mem : y ∈ virtualEllipse Q y := mem_virtualEllipse_self hQ h0 hy hz hy_norm
  have hE₁_eq : virtualEllipse Q y = focalEllipseThrough r' f' y := by
    rw [virtualEllipse_def]; ext P; simp only [mem_focalEllipseThrough_iff]
    have hmem := mem_virtualEllipse_iff.mp hy_mem
    change dist f' y + dist r' y = dist f' z + dist r' z at hmem
    rw [add_comm (dist r' P) (dist f' P), add_comm (dist r' y) (dist f' y), ← hmem]
  have hM_eq : M = focalEllipseThrough r' r y := focalEllipseThrough_comm r r' y
  have hw' : Wbtw ℝ f' r y := hl'_eq ▸ wbtw_virtualEndpoint_leftVertex hQ h0 hy hz hy_norm
  have hr'r_d : dist r' r ≤ d :=
    Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) (Q.apply_mem_hull ℝ _)
  have hr'f'_2d : dist r' f' ≤ 2 * d := by
    rw [dist_comm]; exact dist_virtualEndpoint_rightVertex_le_two_mul_diam hQ h0 hy hz hy_norm
  have hry_3d : 3 * d ≤ dist r y := by
    have hr_eq := apply_rightVertex_eq_rightTouchPoint hQ hx
    have hxr : 7 * d ≤ dist x r := by
      have h1 : ‖x‖ ≤ dist x r + dist r 0 := by simpa [dist_zero_right] using dist_triangle x r 0
      linarith [Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x)) h0]
    have hu := abs_dist_sub_dist_le_diam Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hx
    rw [← hr_eq] at hu; linarith [(abs_sub_le_iff.mp hu).1]
  have hE₁_M : Metric.hausdorffDist (virtualEllipse Q y) M ≤ 2 * dist f' r := by
    rw [hE₁_eq, hM_eq]
    exact hausdorffDist_focalEllipseThrough_wbtw_le hw' hr'r_d hr'f'_2d hry_3d hd_pos
  have hf'r_le : dist f' r ≤ dist l' (Q (rightVertex Q z)) := by
    rw [← hl'_eq]; exact dist_virtualEndpoint_leftVertex_le hQ h0 hy hz hy_norm
  have hM_ne : M.Nonempty := ⟨y, self_mem_focalEllipseThrough _ _ _⟩
  have hM_cpt : IsCompact M := by
    dsimp [M]; rw [focalEllipseThrough_def]; exact isCompact_focalEllipse _ _ _
  obtain ⟨hE₀_ne, hE₀_cpt⟩ := focalEllipse_nonempty_and_compact_of_ge Q x
  have hfin : Metric.hausdorffEDist (virtualEllipse Q x) M ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hE₀_ne hM_ne hE₀_cpt.isBounded
      hM_cpt.isBounded
  have htri := Metric.hausdorffDist_triangle hfin (u := virtualEllipse Q y)
  have hM_symm : Metric.hausdorffDist M (virtualEllipse Q y) =
      Metric.hausdorffDist (virtualEllipse Q y) M := Metric.hausdorffDist_comm
  dsimp only [K, y, z, r, r', l'] at htri hE₀_M hE₁_M hf'r_le hM_symm ⊢
  linarith

end UnsteadyJump

/-! ### Section 3: Finite-Time Wrapping and Theorem 2 (`thm:circle`) -/

section OnceAroundAnnulus

private lemma areaForm_rightSupport_lower_bound_of_closedBall {n : ℕ} [NeZero n]
    {Q : Polygon Plane n} (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    {c₀ : Plane} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall c₀ r₀ ⊆ Q.hull ℝ)
    {p : Plane} (hp : IsOneStepNonsingular (Q.hull ℝ) p) :
    r₀ * ‖p - Q (rightVertex Q p)‖ ≤
      areaForm (p - Q (rightVertex Q p)) (Q (rightVertex Q p) - c₀) := by
  set r := Q (rightVertex Q p); set K := Q.hull ℝ
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hr_mem := apply_rightVertex_mem_rightSupportLine hQ hp.notMem
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hp.notMem)
  have hpr_ne : p - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hp.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have hpr_pos : 0 < ‖p - r‖ := norm_pos_iff.mpr hpr_ne
  let nvec : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(p - r) 1, (p - r) 0]
  have hn0 : nvec 0 = -(p - r) 1 := rfl
  have hn1 : nvec 1 = (p - r) 0 := rfl
  let z : Plane := c₀ + (r₀ / ‖p - r‖) • nvec
  have hnv_norm : ‖nvec‖ = ‖p - r‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin2, norm_sq_fin2, hn0, hn1]; ring
  have hz_mem : z ∈ Q.hull ℝ := hball (by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show z - c₀ = (r₀ / ‖p - r‖) • nvec by dsimp [z]; abel,
      norm_smul, Real.norm_of_nonneg (div_nonneg hr₀.le hpr_pos.le), hnv_norm,
      div_mul_cancel₀ _ hpr_pos.ne'])
  have hsup := hr_spec.2.2.2 r ⟨Q.apply_mem_hull ℝ _, hr_mem⟩ z hz_mem
  have hz_area : areaForm (p - r) (z - r) =
      areaForm (p - r) (c₀ - r) + r₀ * ‖p - r‖ := by
    rw [show z - r = (c₀ - r) + (r₀ / ‖p - r‖) • nvec by dsimp [z]; abel, map_add, map_smul,
      smul_eq_mul, stdPlaneOrientation_areaForm_apply (p - r) nvec, hn0, hn1]
    have h1 : (p - r) 0 * (p - r) 0 - (p - r) 1 * -(p - r) 1 = ‖p - r‖ ^ 2 := by
      rw [norm_sq_fin2]; ring
    rw [h1, div_mul_eq_mul_div, show r₀ * ‖p - r‖ ^ 2 / ‖p - r‖ = r₀ * ‖p - r‖ by
      field_simp [hpr_pos.ne']]
  rw [hz_area] at hsup
  rw [show r - c₀ = -(c₀ - r) by abel, map_neg]; linarith

private lemma abs_norm_outerLengthBilliard_sub_le {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {p : Plane} (hp : IsOneStepNonsingular (Q.hull ℝ) p) :
    |‖outerLengthBilliard (Q.hull ℝ) p‖ - ‖p‖| ≤ 3 * Metric.diam (Q.hull ℝ) := by
  set K := Q.hull ℝ; set d := Metric.diam K; set r := Q (rightVertex Q p)
  set y := outerLengthBilliard K p
  have hstep := abs_dist_sub_dist_le_diam Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hp
  rw [← apply_rightVertex_eq_rightTouchPoint hQ hp] at hstep
  have hr_norm : ‖r‖ ≤ d := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem Q.isBounded_hull
      (Q.apply_mem_hull ℝ _) h0
  have hp_tri : |dist p r - ‖p‖| ≤ d := by
    rw [dist_eq_norm]
    exact (abs_norm_sub_norm_le (p - r) p).trans
      (by rw [sub_sub_cancel_left, norm_neg]; exact hr_norm)
  have hy_tri : |dist r y - ‖y‖| ≤ d := by
    rw [dist_comm, dist_eq_norm]
    exact (abs_norm_sub_norm_le (y - r) y).trans
      (by rw [sub_sub_cancel_left, norm_neg]; exact hr_norm)
  rw [abs_le]; constructor <;> linarith [(abs_le.mp hstep).1, (abs_le.mp hstep).2,
    (abs_le.mp hp_tri).1, (abs_le.mp hp_tri).2, (abs_le.mp hy_tri).1, (abs_le.mp hy_tri).2]

private lemma areaForm_two_step_uniform_neg {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {c₀ : Plane} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall c₀ r₀ ⊆ Q.hull ℝ)
    {p : Plane} (hp : IsOneStepNonsingular (Q.hull ℝ) p)
    (hp1 : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) p))
    (hp_lo : 8 * Metric.diam (Q.hull ℝ) ≤ ‖p‖) {R : ℝ} (hp_hi : ‖p‖ ≤ R) :
    r₀ * Metric.diam (Q.hull ℝ) ^ 2 / (R + 4 * Metric.diam (Q.hull ℝ)) ^ 2 *
      (2 * Metric.diam (Q.hull ℝ)) ≤
      -areaForm (p - c₀)
        (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) p) - c₀) := by
  set K := Q.hull ℝ; set d := Metric.diam K; set y := outerLengthBilliard K p
  set z := outerLengthBilliard K y; set r₁ := Q (rightVertex Q p); set r₂ := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull; have hd_pos := diam_hull_pos hQ
  have hc₀_mem : c₀ ∈ K := hball (Metric.mem_closedBall_self hr₀.le)
  have hc₀_norm : ‖c₀‖ ≤ d := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem hKbdd hc₀_mem h0
  have hr₁_eq := apply_rightVertex_eq_rightTouchPoint hQ hp
  have hr₂_eq := apply_rightVertex_eq_rightTouchPoint hQ hp1
  have hsbtw₁ : Sbtw ℝ p r₁ y := by
    change Sbtw ℝ p (Q (rightVertex Q p)) y; rw [hr₁_eq]
    exact sbtw_outerLengthBilliard hKc hKv hKne hp
  have hsbtw₂ : Sbtw ℝ y r₂ z := by
    change Sbtw ℝ y (Q (rightVertex Q y)) z; rw [hr₂_eq]
    exact sbtw_outerLengthBilliard hKc hKv hKne hp1
  have hpr₁_ge : 7 * d ≤ ‖p - r₁‖ := by
    have h1 : ‖p‖ ≤ ‖p - r₁‖ + ‖r₁‖ := by simpa [sub_add_cancel] using norm_add_le (p - r₁) r₁
    linarith [show ‖r₁‖ ≤ d by simpa [dist_zero_right] using
      Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) h0]
  have hr₁y_ge : 6 * d ≤ dist r₁ y := by
    have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hp; rw [← hr₁_eq] at hu
    have : 7 * d ≤ dist p r₁ := by rwa [dist_eq_norm]
    linarith [(abs_sub_le_iff.mp hu).1]
  have hy_ge : 5 * d ≤ ‖y‖ := by
    have h1 : dist r₁ y ≤ ‖r₁‖ + ‖y‖ := by simpa [dist_zero_right] using dist_triangle r₁ 0 y
    linarith [show ‖r₁‖ ≤ d by simpa [dist_zero_right] using
      Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) h0]
  have hy_hi : ‖y‖ ≤ R + 3 * d := by
    have hstep := abs_norm_outerLengthBilliard_sub_le hQ h0 hp
    linarith [(abs_le.mp hstep).2]
  have h_in_ab : -inner ℝ (p - c₀) (y - c₀) ≥ 6 * d ^ 2 := by
    have hr₁c₀ : ‖r₁ - c₀‖ ≤ d := (dist_eq_norm r₁ c₀).symm.trans_le
      (Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) hc₀_mem)
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hsbtw₁).1
    rw [AffineMap.lineMap_apply_module'] at hθ_eq
    have hyr : y - r₁ = ((1 - θ) / θ) • (r₁ - p) := by
      ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ_eq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hθ0.ne']; linear_combination hi
    have hML : |dist r₁ y - dist p r₁| ≤ d := by
      have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hp
      rw [abs_sub_comm]; rwa [← hr₁_eq] at hu
    set L := dist p r₁; set M := dist r₁ y; set u := L⁻¹ • (r₁ - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm p r₁,
        dist_eq_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsbtw₁.left_ne.symm))]
    have hpr_u : r₁ - p = L • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hsbtw₁.left_ne).ne', one_smul]
    have hyr_u : y - r₁ = M • u := by
      have h1 : y - r₁ = ((1 - θ) / θ * L) • u := by rw [hyr, hpr_u, smul_smul]
      have hM : M = (1 - θ) / θ * L := by
        change dist r₁ y = _; rw [dist_comm, dist_eq_norm, h1, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (mul_nonneg (div_pos (sub_pos.mpr hθ1) hθ0).le dist_nonneg)]
      rwa [← hM] at h1
    have hin_id : inner ℝ (p - c₀) (y - c₀) =
        -L * M + (M - L) * inner ℝ u (r₁ - c₀) + ‖r₁ - c₀‖ ^ 2 := by
      rw [show p - c₀ = -(L • u) + (r₁ - c₀) by rw [← hpr_u]; abel,
        show y - c₀ = M • u + (r₁ - c₀) by rw [← hyr_u]; abel]
      simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
        real_inner_comm (r₁ - c₀) u]; ring
    have hcs : |inner ℝ u (r₁ - c₀)| ≤ d :=
      (Real.norm_eq_abs _ ▸ norm_inner_le_norm u (r₁ - c₀)).trans
        (by rw [hu_norm, one_mul]; exact hr₁c₀)
    have hcross : |(M - L) * inner ℝ u (r₁ - c₀)| ≤ d * d := by
      rw [abs_mul]; exact mul_le_mul hML hcs (abs_nonneg _) hd_pos.le
    have hL7 : 7 * d ≤ L := by change 7 * d ≤ dist p r₁; rwa [dist_eq_norm]
    nlinarith [(abs_le.mp hcross).2, show 42 * d ^ 2 ≤ L * M by nlinarith,
      show ‖r₁ - c₀‖ ^ 2 ≤ d ^ 2 by nlinarith [norm_nonneg (r₁ - c₀)]]
  have har_ab : r₀ * (7 * d) ≤ areaForm (p - c₀) (y - c₀) := by
    have hlb := areaForm_rightSupport_lower_bound_of_closedBall hQ hr₀ hball hp
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hsbtw₁).1
    rw [AffineMap.lineMap_apply_module'] at ht
    have hyr : y - r₁ = ((1 - t) / t) • (r₁ - p) := by
      ext i; have hi := congrArg (fun v : Plane ↦ v i) ht
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [ht0.ne']; linear_combination hi
    have hk_pos : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
    have ha_eq : areaForm (p - c₀) (y - c₀) =
        (1 + (1 - t) / t) * areaForm (p - r₁) (r₁ - c₀) := by
      rw [show p - c₀ = (p - r₁) + (r₁ - c₀) by abel,
        show y - c₀ = (-((1 - t) / t)) • (p - r₁) + (r₁ - c₀) by
          rw [show y - c₀ = (y - r₁) + (r₁ - c₀) by abel, hyr,
            show r₁ - p = -(p - r₁) by abel, smul_neg, neg_smul]]
      simp only [map_add, LinearMap.add_apply, map_smul, Orientation.areaForm_apply_self,
        zero_add, add_zero, smul_eq_mul,
        stdPlaneOrientation.areaForm_swap (r₁ - c₀) (p - r₁)]; ring
    have h1 := le_trans (mul_le_mul_of_nonneg_left hpr₁_ge hr₀.le) hlb
    nlinarith [show 0 ≤ areaForm (p - r₁) (r₁ - c₀) by
      linarith [mul_nonneg hr₀.le (norm_nonneg (p - r₁))]]
  have har_bc : 0 ≤ areaForm (y - c₀) (z - c₀) := by
    have hlb := areaForm_rightSupport_lower_bound_of_closedBall hQ hr₀ hball hp1
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hsbtw₂).1
    rw [AffineMap.lineMap_apply_module'] at ht
    have hzr : z - r₂ = ((1 - t) / t) • (r₂ - y) := by
      ext i; have hi := congrArg (fun v : Plane ↦ v i) ht
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [ht0.ne']; linear_combination hi
    have hk_pos : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
    have ha_eq : areaForm (y - c₀) (z - c₀) =
        (1 + (1 - t) / t) * areaForm (y - r₂) (r₂ - c₀) := by
      rw [show y - c₀ = (y - r₂) + (r₂ - c₀) by abel,
        show z - c₀ = (-((1 - t) / t)) • (y - r₂) + (r₂ - c₀) by
          rw [show z - c₀ = (z - r₂) + (r₂ - c₀) by abel, hzr,
            show r₂ - y = -(y - r₂) by abel, smul_neg, neg_smul]]
      simp only [map_add, LinearMap.add_apply, map_smul, Orientation.areaForm_apply_self,
        zero_add, add_zero, smul_eq_mul,
        stdPlaneOrientation.areaForm_swap (r₂ - c₀) (y - r₂)]; ring
    rw [ha_eq]; exact mul_nonneg (by linarith)
      ((mul_nonneg hr₀.le (norm_nonneg (y - r₂))).trans hlb)
  have h_in_ac : 0 < inner ℝ (p - c₀) (z - c₀) :=
    inner_step_two_pos hQ h0 hp hp1 hp_lo hc₀_mem
  have hlag := areaForm_lagrange_identity (p - c₀) (y - c₀) (z - c₀)
  have h_in_ac_ge : 2 * d ^ 2 ≤ inner ℝ (p - c₀) (z - c₀) := by
    have hpz_le : ‖z - p‖ ≤ 4 * d := by
      rw [← dist_eq_norm, dist_comm]
      exact dist_step_two_le_four_mul_diam hQ hp hp1
    have hpa : 7 * d ≤ ‖p - c₀‖ := by
      have h1 : ‖p‖ ≤ ‖p - c₀‖ + ‖c₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (p - c₀) c₀
      linarith
    have hcs : -inner ℝ (p - c₀) (z - p) ≤ ‖p - c₀‖ * (4 * d) :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hpz_le (norm_nonneg _))))
    rw [show z - c₀ = (p - c₀) + (z - p) by abel, inner_add_right, real_inner_self_eq_norm_sq]
    nlinarith [mul_pos hd_pos hd_pos]
  have h_ar_prod :
      14 * r₀ * d ^ 3 ≤ areaForm (p - c₀) (y - c₀) * inner ℝ (p - c₀) (z - c₀) := by
    have ha_nn : 0 ≤ 7 * r₀ * d := by nlinarith [hr₀.le, hd_pos.le]
    have hd2_nn : 0 ≤ 2 * d ^ 2 := by nlinarith [hd_pos.le]
    have h1 :
        7 * r₀ * d * (2 * d ^ 2) ≤ areaForm (p - c₀) (y - c₀) * inner ℝ (p - c₀) (z - c₀) :=
      mul_le_mul (by linarith) h_in_ac_ge hd2_nn (by linarith)
    linarith
  have h_prod : areaForm (p - c₀) (y - c₀) * inner ℝ (p - c₀) (z - c₀) ≤
      (-inner ℝ (p - c₀) (y - c₀)) * (-areaForm (p - c₀) (z - c₀)) := by
    have hbc_nn : 0 ≤ ‖p - c₀‖ ^ 2 * areaForm (y - c₀) (z - c₀) :=
      mul_nonneg (sq_nonneg _) har_bc
    have heq : (-inner ℝ (p - c₀) (y - c₀)) * (-areaForm (p - c₀) (z - c₀)) =
        inner ℝ (p - c₀) (y - c₀) * areaForm (p - c₀) (z - c₀) := by ring
    linarith [hlag, heq]
  have ha_le : ‖p - c₀‖ ≤ R + 4 * d := (norm_sub_le p c₀).trans (by linarith)
  have hb_le : ‖y - c₀‖ ≤ R + 4 * d := (norm_sub_le y c₀).trans (by linarith)
  have h_in_ab_le : -inner ℝ (p - c₀) (y - c₀) ≤ (R + 4 * d) ^ 2 := by
    have hcs : -inner ℝ (p - c₀) (y - c₀) ≤ ‖p - c₀‖ * ‖y - c₀‖ :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
    exact hcs.trans (by nlinarith [norm_nonneg (p - c₀), norm_nonneg (y - c₀)])
  have hden_pos : 0 < (R + 4 * d) ^ 2 := sq_pos_of_pos (by linarith [norm_nonneg p])
  have hac_neg2 : 0 ≤ -areaForm (p - c₀) (z - c₀) :=
    neg_nonneg.mpr (areaForm_step_two_neg hQ h0 hp hp1 hp_lo hc₀_mem).le
  have h1 : (-inner ℝ (p - c₀) (y - c₀)) * (-areaForm (p - c₀) (z - c₀)) ≤
      (R + 4 * d) ^ 2 * (-areaForm (p - c₀) (z - c₀)) :=
    mul_le_mul_of_nonneg_right h_in_ab_le hac_neg2
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hpos_rhs : 2 * r₀ * d ^ 3 ≤ 14 * r₀ * d ^ 3 := by
    have : 0 ≤ r₀ * d ^ 3 := mul_nonneg hr₀.le (pow_nonneg hd_pos.le 3); linarith
  linarith [show r₀ * d ^ 2 * (2 * d) = 2 * r₀ * d ^ 3 by ring]

private lemma sum_step_hausdorffDist_le {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} {k N : ℕ} (hk : 2 ≤ k) (hk2N : k ≤ 2 * N)
    (hns : ∀ j ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[j] x))
    (hnorm : ∀ j ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[j] x‖)
    (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m) :
    Metric.hausdorffDist (virtualEllipse Q x)
        (virtualEllipse Q ((outerLengthBilliard (Q.hull ℝ))^[k - 1] x)) ≤
      16 * Q.perimeter := by
  let K := Q.hull ℝ; let T := outerLengthBilliard K
  let E : ℕ → Set Plane := fun j ↦ virtualEllipse Q (T^[j] x)
  have hE_ne : ∀ j ≤ 2 * N, (E j).Nonempty := fun j _ ↦
    ⟨_, outerLengthBilliard_mem_virtualEllipse Q (T^[j] x)⟩
  have hE_cpt : ∀ j ≤ 2 * N, IsCompact (E j) := fun j _ ↦ by
    dsimp [E]; rw [virtualEllipse_def, focalEllipseThrough_def]
    exact isCompact_focalEllipse _ _ _
  have hchain : ∀ m : ℕ, m ≤ 2 * N → Metric.hausdorffDist (E 0) (E m) ≤
      ∑ j ∈ Finset.range m, Metric.hausdorffDist (E j) (E (j + 1)) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hfin : Metric.hausdorffEDist (E 0) (E m) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hE_ne 0 (Nat.zero_le _))
          (hE_ne m (Nat.le_of_lt hm)) (hE_cpt 0 (Nat.zero_le _)).isBounded
          (hE_cpt m (Nat.le_of_lt hm)).isBounded
      linarith [Metric.hausdorffDist_triangle hfin (u := E (m + 1)), ih (Nat.le_of_lt hm)]
  have h0_eq : virtualEllipse Q x = E 0 := rfl
  have hk_eq : virtualEllipse Q (T^[k - 1] x) = E (k - 1) := rfl
  rw [h0_eq, hk_eq]
  have hstep_le : ∀ j ∈ Finset.range (k - 1), Metric.hausdorffDist (E j) (E (j + 1)) ≤
      2 * dist (Q (leftVertex Q (T^[j] x))) (Q (rightVertex Q (T^[j + 1] x))) +
        2 * dist (Q (leftVertex Q (T^[j + 1] x))) (Q (rightVertex Q (T^[j + 2] x))) :=
    fun j hj ↦ by
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hj2 : j + 2 ≤ 2 * N := by omega
      have hsucc1 : T^[j + 1] x = outerLengthBilliard K (T^[j] x) :=
        Function.iterate_succ_apply' T j x
      have hsucc2 : T^[j + 2] x = outerLengthBilliard K (outerLengthBilliard K (T^[j] x)) := by
        rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply' T (j + 1), hsucc1]
      have h := hausdorffDist_virtualEllipse_le hQ h0 (hns j (by omega))
        (hsucc1 ▸ hns (j + 1) (by omega)) (hsucc2 ▸ hns (j + 2) hj2) (hnorm j (by omega))
      dsimp only [E]
      rwa [hsucc1, hsucc2]
  let g : ℕ → ℝ := fun j ↦ dist (Q (leftVertex Q (T^[j] x))) (Q (rightVertex Q (T^[j + 1] x)))
  have hsum_le : ∑ j ∈ Finset.range (k - 1), Metric.hausdorffDist (E j) (E (j + 1)) ≤
      4 * ∑ j ∈ Finset.range (2 * N), g j := by
    have h1 := Finset.sum_le_sum hstep_le
    have h2 : ∑ j ∈ Finset.range (k - 1), (2 * g j + 2 * g (j + 1)) =
        2 * (∑ j ∈ Finset.range (k - 1), g j) +
          2 * (∑ j ∈ Finset.range (k - 1), g (j + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg_nn : ∀ j, 0 ≤ g j := fun _ ↦ dist_nonneg
    have hs1 : ∑ j ∈ Finset.range (k - 1), g j ≤ ∑ j ∈ Finset.range (2 * N), g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hg_nn _
    have hs2 : ∑ j ∈ Finset.range (k - 1), g (j + 1) ≤ ∑ j ∈ Finset.range (2 * N), g j := by
      calc ∑ j ∈ Finset.range (k - 1), g (j + 1)
          ≤ ∑ j ∈ Finset.range (k - 1 + 1), g j := by
              rw [Finset.sum_range_succ' g (k - 1)]; linarith [hg_nn 0]
        _ ≤ ∑ j ∈ Finset.range (2 * N), g j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ hg_nn _
    linarith
  have hjump : ∑ j ∈ Finset.range (2 * N), g j ≤ 4 * Q.perimeter :=
    sum_range_dist_left_right_le_four_mul_perimeter hQ h0 hns hnorm hwrap
  exact (hchain (k - 1) (by omega)).trans (hsum_le.trans (by linarith))

private lemma radial_variation_of_hausdorffDist_virtualEllipse {n : ℕ} [NeZero n]
    {Q : Polygon Plane n} (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (h0 : (0 : Plane) ∈ Q.hull ℝ) {x y : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hx1 : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
    (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) {y₀ : Plane}
    (hy_mem : y ∈ virtualEllipse Q y₀)
    (hdh : Metric.hausdorffDist (virtualEllipse Q x) (virtualEllipse Q y₀) ≤ 16 * Q.perimeter) :
    |‖y‖ - ‖x‖| ≤ 16 * Q.perimeter + 5 * Metric.diam (Q.hull ℝ) := by
  set K := Q.hull ℝ; set d := Metric.diam K; set f := virtualEndpoint Q x
  set r := Q (rightVertex Q x); set x₁ := outerLengthBilliard K x
  set a := (dist f x₁ + dist r x₁) / 2
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull; have hd_pos := diam_hull_pos hQ
  have hE₀_eq : virtualEllipse Q x = focalEllipse f r a := by
    rw [virtualEllipse_def, focalEllipseThrough_def]
  have hE₀_cpt : IsCompact (virtualEllipse Q x) := hE₀_eq ▸ isCompact_focalEllipse f r a
  have hE₀_ne : (virtualEllipse Q x).Nonempty := ⟨x₁, outerLengthBilliard_mem_virtualEllipse Q x⟩
  have hEy_cpt : IsCompact (virtualEllipse Q y₀) := by
    rw [virtualEllipse_def, focalEllipseThrough_def]; exact isCompact_focalEllipse _ _ _
  have hE₀_nondeg : dist f r < 2 * a := by
    have hfr_le : dist f r ≤ 2 * d :=
      dist_virtualEndpoint_rightVertex_le_two_mul_diam hQ h0 hx hx1 hx_norm
    have hrx₁ : 3 * d ≤ dist r x₁ := by
      have hxr : 4 * d ≤ dist x r := by
        have h1 : ‖x‖ ≤ dist x r + dist r 0 := by
          simpa [dist_zero_right] using dist_triangle x r 0
        linarith [Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ (rightVertex Q x)) h0]
      have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hx
      rw [← apply_rightVertex_eq_rightTouchPoint hQ hx] at hu; linarith [(abs_sub_le_iff.mp hu).1]
    have hfx₁ : 0 ≤ dist f x₁ := dist_nonneg
    dsimp [a]; linarith
  have hF : dist f r ≤ 2 * d :=
    dist_virtualEndpoint_rightVertex_le_two_mul_diam hQ h0 hx hx1 hx_norm
  have hC : ‖midpoint ℝ f r‖ ≤ 2 * d := by
    have hr_norm : ‖r‖ ≤ d := by
      simpa [dist_zero_right] using Metric.dist_le_diam_of_mem hKbdd (Q.apply_mem_hull ℝ _) h0
    have hmid : midpoint ℝ f r = r + (2⁻¹ : ℝ) • (f - r) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; ext i
      simp [PiLp.add_apply, PiLp.smul_apply]; ring
    rw [hmid]
    calc ‖r + (2⁻¹ : ℝ) • (f - r)‖ ≤ ‖r‖ + ‖(2⁻¹ : ℝ) • (f - r)‖ := norm_add_le _ _
      _ = ‖r‖ + 2⁻¹ * dist f r := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm]
      _ ≤ d + 2⁻¹ * (2 * d) := by gcongr
      _ = 2 * d := by ring
  have hvar := focalEllipse_max_norm_sub_min_norm_le hE₀_nondeg hF hC
  rw [← hE₀_eq] at hvar
  obtain ⟨P, hP_mem, hP_eq⟩ := hE₀_cpt.exists_infDist_eq_dist hE₀_ne y
  have hfin : Metric.hausdorffEDist (virtualEllipse Q y₀) (virtualEllipse Q x) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨y, hy_mem⟩ hE₀_ne hEy_cpt.isBounded
      hE₀_cpt.isBounded
  have hyP_le : dist y P ≤ 16 * Q.perimeter := by
    rw [← hP_eq]
    exact (Metric.infDist_le_hausdorffDist_of_mem hy_mem hfin).trans
      (by rw [Metric.hausdorffDist_comm]; exact hdh)
  have hx_mem : x ∈ virtualEllipse Q x := mem_virtualEllipse_self hQ h0 hx hx1 hx_norm
  have hleast := isLeast_norm_focalEllipse hE₀_nondeg
  have hgreat := isGreatest_norm_focalEllipse hE₀_nondeg
  rw [← hE₀_eq] at hleast hgreat
  have hx_lo := hleast.2 ⟨x, hx_mem, rfl⟩
  have hx_hi := hgreat.2 ⟨x, hx_mem, rfl⟩
  have hP_lo := hleast.2 ⟨P, hP_mem, rfl⟩
  have hP_hi := hgreat.2 ⟨P, hP_mem, rfl⟩
  have hPx : |‖P‖ - ‖x‖| ≤ 5 * d := abs_le.mpr ⟨by linarith, by linarith⟩
  have hyP_norm : |‖y‖ - ‖P‖| ≤ 16 * Q.perimeter :=
    (abs_norm_sub_norm_le y P).trans (by rwa [dist_eq_norm] at hyP_le)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hyP_norm).1, (abs_le.mp hPx).1],
    by linarith [(abs_le.mp hyP_norm).2, (abs_le.mp hPx).2]⟩

private lemma annulus_induction_step {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : x ∈ nonsingularDomain (Q.hull ℝ))
    (hx_norm : 16 * Q.perimeter + 19 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    ∀ k : ℕ, (∀ N : ℕ, WrapsAroundAt (Q.hull ℝ) x N → k ≤ 2 * N) →
      |‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖ - ‖x‖| ≤
        16 * Q.perimeter + 8 * Metric.diam (Q.hull ℝ) := by
  let K := Q.hull ℝ; let T := outerLengthBilliard K; set d := Metric.diam K
  set C₁ := 16 * Q.perimeter + 8 * d
  have hd_pos := diam_hull_pos hQ
  have hns : ∀ j : ℕ, IsOneStepNonsingular K (T^[j] x) := mem_nonsingularDomain_iff.mp hx
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_wrap
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa [C₁] using add_nonneg (mul_nonneg (by norm_num) Q.perimeter_nonneg)
        (mul_nonneg (by norm_num) hd_pos.le)
    have hnorm_prev : ∀ j < k, 11 * d ≤ ‖T^[j] x‖ := fun j hj ↦ by
      have hj_wrap : ∀ N : ℕ, WrapsAroundAt K x N → j ≤ 2 * N := fun N hN ↦
        (Nat.le_of_lt hj).trans (hk_wrap N hN)
      linarith [(abs_le.mp (ih j hj hj_wrap)).1]
    have hx0_ns : IsOneStepNonsingular K x := by simpa using hns 0
    have hx1_ns : IsOneStepNonsingular K (outerLengthBilliard K x) := by simpa using hns 1
    rcases Nat.even_or_odd' k with ⟨N, rfl | rfl⟩
    · have hN_pos : 0 < N := by omega
      have hnorm_k : 8 * d ≤ ‖T^[2 * N] x‖ := by
        have hk1 := hnorm_prev (2 * N - 1) (by omega)
        have hk_eq : T^[2 * N] x = T (T^[2 * N - 1] x) := by
          conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, Function.iterate_succ_apply']
        rw [hk_eq]
        linarith [norm_outerLengthBilliard_ge hQ h0 (hns (2 * N - 1)) hk1]
      have hnorm_up : ∀ j ≤ 2 * N, 8 * d ≤ ‖T^[j] x‖ := fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hj_lt
        · exact hnorm_k
        · linarith [hnorm_prev j hj_lt]
      have hwrap_up : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt K x m := fun m hm0 hmN hWm ↦ by
        have := hk_wrap m hWm; omega
      have hk_mem_E : T^[2 * N] x ∈ virtualEllipse Q (T^[2 * N - 1] x) := by
        have hk_eq : T^[2 * N] x = outerLengthBilliard K (T^[2 * N - 1] x) := by
          conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, Function.iterate_succ_apply']
        rw [hk_eq]; exact outerLengthBilliard_mem_virtualEllipse Q _
      have hdh := sum_step_hausdorffDist_le hQ h0 (by omega : 2 ≤ 2 * N) le_rfl
        (fun j _ ↦ hns j) hnorm_up hwrap_up
      have hvar := radial_variation_of_hausdorffDist_virtualEllipse hQ h0 hx0_ns hx1_ns
        (by linarith [Q.perimeter_nonneg]) hk_mem_E hdh
      exact hvar.trans (by linarith)
    · have hk1_bd := ih (2 * N) (by omega) fun M hM ↦ (by omega : 2 * N ≤ 2 * N + 1).trans
        (hk_wrap M hM)
      have hstep := abs_norm_outerLengthBilliard_sub_le hQ h0 (hns (2 * N))
      have hsucc : T^[2 * N + 1] x = outerLengthBilliard K (T^[2 * N] x) :=
        Function.iterate_succ_apply' T (2 * N) x
      rw [hsucc]
      rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hN_pos
      · subst hN0
        simp only [Nat.mul_zero, Function.iterate_zero, id_eq] at hstep ⊢
        exact hstep.trans (by linarith [Q.perimeter_nonneg])
      · have hnorm_2N : 8 * d ≤ ‖T^[2 * N] x‖ := by linarith [hnorm_prev (2 * N) (by omega)]
        have hnorm_up : ∀ j ≤ 2 * N, 8 * d ≤ ‖T^[j] x‖ := fun j hj ↦ by
          linarith [hnorm_prev j (by omega)]
        have hwrap_up : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt K x m := fun m hm0 hmN hWm ↦ by
          have := hk_wrap m hWm; omega
        have h2N_mem : T^[2 * N] x ∈ virtualEllipse Q (T^[2 * N - 1] x) := by
          have hk_eq : T^[2 * N] x = outerLengthBilliard K (T^[2 * N - 1] x) := by
            conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, Function.iterate_succ_apply']
          rw [hk_eq]; exact outerLengthBilliard_mem_virtualEllipse Q _
        have hdh := sum_step_hausdorffDist_le hQ h0 (by omega : 2 ≤ 2 * N) le_rfl
          (fun j _ ↦ hns j) hnorm_up hwrap_up
        have hvar := radial_variation_of_hausdorffDist_virtualEllipse hQ h0 hx0_ns hx1_ns
          (by linarith [Q.perimeter_nonneg]) h2N_mem hdh
        rw [abs_le] at hvar hstep ⊢
        constructor <;> linarith

private lemma exists_closedBall_subset_hull {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ c₀ : Plane, ∃ r₀ > (0 : ℝ), Metric.closedBall c₀ r₀ ⊆ Q.hull ℝ := by
  obtain ⟨c₀, hc₀⟩ := interior_hull_nonempty hQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c₀ hc₀
  exact ⟨c₀, ε / 2, half_pos hε,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)⟩

/-- Finite-time once-around wrap existence for far-field nonsingular orbits
(`‖x‖ ≥ 16 * Q.perimeter + 19 * diam (Q.hull ℝ)`). -/
theorem exists_wrapsAroundAt_of_norm_ge {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : x ∈ nonsingularDomain (Q.hull ℝ))
    (hx_norm : 16 * Q.perimeter + 19 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) :
    ∃ N : ℕ, WrapsAroundAt (Q.hull ℝ) x N := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  by_contra hno
  let K := Q.hull ℝ; let T := outerLengthBilliard K; set d := Metric.diam K
  set C₁ := 16 * Q.perimeter + 8 * d
  have hd_pos := diam_hull_pos hQ; have hKbdd := Q.isBounded_hull
  have hns : ∀ j : ℕ, IsOneStepNonsingular K (T^[j] x) := mem_nonsingularDomain_iff.mp hx
  have hbound : ∀ k : ℕ, |‖T^[k] x‖ - ‖x‖| ≤ C₁ := fun k ↦
    annulus_induction_step hQ h0 hx hx_norm k fun N hN ↦ absurd ⟨N, hN⟩ hno
  have hnorm_lo : ∀ k : ℕ, 8 * d ≤ ‖T^[k] x‖ := fun k ↦ by
    linarith [(abs_le.mp (hbound k)).1]
  have hnorm_hi : ∀ k : ℕ, ‖T^[k] x‖ ≤ ‖x‖ + C₁ := fun k ↦ by
    linarith [(abs_le.mp (hbound k)).2]
  obtain ⟨c₀, r₀, hr₀, hball⟩ := exists_closedBall_subset_hull hQ
  have hc₀_mem : c₀ ∈ K := hball (Metric.mem_closedBall_self hr₀.le)
  have hc₀_norm : ‖c₀‖ ≤ d := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem hKbdd hc₀_mem h0
  set R := ‖x‖ + C₁
  set A₀ := r₀ * d ^ 2 / (R + 4 * d) ^ 2 * (2 * d)
  have hR_pos : 0 < R + 4 * d := by linarith [norm_nonneg x, Q.perimeter_nonneg, hd_pos]
  have hA₀_pos : 0 < A₀ := by positivity
  set δ := A₀ / (R + 4 * d) ^ 2
  have hδ_pos : 0 < δ := div_pos hA₀_pos (sq_pos_of_pos hR_pos)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (3 * Real.pi / δ)
  have hN_pos : 0 < N := by
    by_contra h0'; have hle0 : N = 0 := by omega
    rw [hle0, Nat.cast_zero] at hN_gt
    have : 0 < 3 * Real.pi / δ := div_pos (by linarith [Real.pi_pos]) hδ_pos; linarith
  let p : ℕ → Plane := fun m ↦ T^[2 * m] x
  let q : ℕ → Plane := fun m ↦ p m - c₀
  have hstep_base (m : ℕ) (w : Plane) (hw : w ∈ K) :
      0 < inner ℝ (p m - w) (p (m + 1) - w) ∧ areaForm (p m - w) (p (m + 1) - w) < 0 := by
    have hsucc2 : p (m + 1) = T (T (p m)) := by
      dsimp only [p]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Function.iterate_succ_apply' T (2 * m + 1), Function.iterate_succ_apply' T (2 * m)]
    have hns1 : IsOneStepNonsingular K (T (p m)) := by
      dsimp only [p]; rw [← Function.iterate_succ_apply' T (2 * m)]; exact hns (2 * m + 1)
    rw [hsucc2]
    exact ⟨inner_step_two_pos hQ h0 (hns (2 * m)) hns1 (hnorm_lo (2 * m)) hw,
      areaForm_step_two_neg hQ h0 (hns (2 * m)) hns1 (hnorm_lo (2 * m)) hw⟩
  have hshift := sweep_shift_bound (a := p) (b := q) N
    (fun m _ ↦ by simpa [p] using hstep_base m 0 h0)
    (fun m _ ↦ hstep_base m c₀ hc₀_mem)
    (fun m _ ↦ by
      rw [show q m - p m = -c₀ by dsimp [q]; abel, norm_neg]
      linarith [hnorm_lo (2 * m)])
  have heven := even_sweep_lt_five_pi_div_two hQ h0 hN_pos (fun k _ ↦ hns k)
    (fun k _ ↦ hnorm_lo k) (fun m _ _ hW ↦ hno ⟨m, hW⟩)
  have hsum_lt : ∑ m ∈ Finset.range N, (-relPolarArg (q m) (q (m + 1))) < 3 * Real.pi := by
    have h1 : ∑ m ∈ Finset.range N, (-relPolarArg (p m) (p (m + 1))) < 5 * Real.pi / 2 := heven
    linarith [Real.pi_pos]
  have hterm_ge : ∀ m ∈ Finset.range N, δ ≤ -relPolarArg (q m) (q (m + 1)) := fun m _ ↦ by
    set u := q m; set v := q (m + 1)
    have hstep := hstep_base m c₀ hc₀_mem
    have hin : 0 < inner ℝ u v := hstep.1
    have har : areaForm u v < 0 := hstep.2
    have hsucc2 : p (m + 1) = T (T (p m)) := by
      dsimp only [p]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Function.iterate_succ_apply' T (2 * m + 1), Function.iterate_succ_apply' T (2 * m)]
    have hns1 : IsOneStepNonsingular K (T (p m)) := by
      dsimp only [p]; rw [← Function.iterate_succ_apply' T (2 * m)]; exact hns (2 * m + 1)
    have hneg_ar : A₀ ≤ -areaForm u v := by
      dsimp only [u, v, q]; rw [hsucc2]
      exact areaForm_two_step_uniform_neg hQ h0 hr₀ hball (hns (2 * m)) hns1
        (hnorm_lo (2 * m)) (hnorm_hi (2 * m))
    have hu_le : ‖u‖ ≤ R + 4 * d := by
      have := (norm_sub_le (p m) c₀).trans (add_le_add (hnorm_hi (2 * m)) hc₀_norm); linarith
    have hv_le : ‖v‖ ≤ R + 4 * d := by
      have := (norm_sub_le (p (m + 1)) c₀).trans (add_le_add (hnorm_hi (2 * (m + 1))) hc₀_norm)
      linarith
    have hu_pos : 0 < ‖u‖ := by
      have h1 : ‖p m‖ ≤ ‖u‖ + ‖c₀‖ := by
        simpa [u, q, sub_add_cancel] using norm_add_le (p m - c₀) c₀
      linarith [hnorm_lo (2 * m)]
    have hv_pos : 0 < ‖v‖ := by
      have h1 : ‖p (m + 1)‖ ≤ ‖v‖ + ‖c₀‖ := by
        simpa [v, q, sub_add_cancel] using norm_add_le (p (m + 1) - c₀) c₀
      linarith [hnorm_lo (2 * (m + 1))]
    set w : ℂ := ⟨inner ℝ u v, areaForm u v⟩
    have habs : |w.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [w] using hin))
    have hpi : w.arg ≠ Real.pi := fun h ↦ by
      rw [h, abs_of_pos Real.pi_pos] at habs; linarith [Real.pi_pos]
    have hrpa : relPolarArg u v = w.arg := by
      rw [relPolarArg_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hpi
    set θ := -relPolarArg u v
    have hθ_pos : 0 < θ := neg_pos.mpr (lt_of_le_of_ne ((relPolarArg_nonpos_iff u v).mpr har.le)
      fun h0' ↦ by
        have hw0 : w.arg = 0 := by rw [← hrpa, h0']
        have him := (Complex.arg_eq_zero_iff.mp hw0).2; simp only [w] at him; linarith)
    have hw_norm : ‖w‖ = ‖u‖ * ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_pos hu_pos hv_pos).le, Complex.sq_norm,
        Complex.normSq_apply]; dsimp [w]
      have hlag2 : inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2 u, norm_sq_fin2 v]; ring
      linarith
    have hsin_eq : Real.sin θ = -areaForm u v / (‖u‖ * ‖v‖) := by
      dsimp only [θ]; rw [hrpa, Real.sin_neg, Complex.sin_arg, hw_norm]
      have him : w.im = areaForm u v := rfl
      rw [him]; ring
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have hden_le : ‖u‖ * ‖v‖ ≤ (R + 4 * d) ^ 2 := by
      nlinarith [norm_nonneg u, norm_nonneg v]
    have hdiv : A₀ / (R + 4 * d) ^ 2 ≤ -areaForm u v / (‖u‖ * ‖v‖) :=
      div_le_div₀ (le_trans hA₀_pos.le hneg_ar) hneg_ar (mul_pos hu_pos hv_pos) hden_le
    linarith
  have hsum_ge : (N : ℝ) * δ ≤ ∑ m ∈ Finset.range N, (-relPolarArg (q m) (q (m + 1))) := by
    calc (N : ℝ) * δ = ∑ _m ∈ Finset.range N, δ := by simp
      _ ≤ ∑ m ∈ Finset.range N, (-relPolarArg (q m) (q (m + 1))) := Finset.sum_le_sum hterm_ge
  have hN_mul : 3 * Real.pi < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN_gt
  linarith

/-- **Theorem 2 (`thm:circle`, `fourth_polygons.tex:447-454`)**: for any strictly positively
convex polygon `Q` with `0 ∈ Q.hull ℝ`, there exist constants `C₁, C₂ > 0` such that every forward
non-singular point `x` with `‖x‖ ≥ C₂` stays within radial distance `C₁` of `‖x‖` throughout its
once-around orbit `onceAroundOrbit (Q.hull ℝ) x`. -/
theorem thm_circle {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ x ∈ nonsingularDomain (Q.hull ℝ), C₂ ≤ ‖x‖ →
      ∀ y ∈ onceAroundOrbit (Q.hull ℝ) x, |‖y‖ - ‖x‖| ≤ C₁ := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  set d := Metric.diam (Q.hull ℝ)
  set C₁ := 16 * Q.perimeter + 8 * d
  set C₂ := 16 * Q.perimeter + 19 * d
  have hd_pos := diam_hull_pos hQ
  refine ⟨C₁, by linarith [Q.perimeter_nonneg], C₂, by linarith [Q.perimeter_nonneg],
    fun x hx hx_norm y hy ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_onceAroundOrbit_iff.mp hy
  exact annulus_induction_step hQ h0 hx hx_norm k hk

end OnceAroundAnnulus

end Papers.arxiv_2510_11869
