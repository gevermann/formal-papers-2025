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

public import Papers.arxiv_2510_11869.PolygonalVirtual

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orbit Crossings, Unsteady Count, Jump Sum, and Polygonal Perimeter Bounds

This module formalizes the far-field two-step clockwise orientation, side-extension crossing
equivalences (`lem:crossings`, repaired), crossing-count and steady-run bounds
(`cor:unsteady_count`, repaired), total unsteady focal-jump bound `≤ 4 * Q.perimeter`, and the
convex polygon perimeter bound `Q.perimeter ≤ 4 * diam (Q.hull ℝ)` from Lael Edwards-Costa,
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
private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring
private lemma areaForm_cramer (u v w : Plane) :
    areaForm u v • w = areaForm w v • u + areaForm u w • v := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, stdPlaneOrientation_areaForm_apply] <;> ring
private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet
private lemma lineMap_sub_vertex (p y v : Plane) (t : ℝ) :
    AffineMap.lineMap p y t - v = (1 - t) • (p - v) + t • (y - v) := by
  rw [AffineMap.lineMap_apply_module']; module
private lemma areaForm_lineMap (u p y v : Plane) (t : ℝ) :
    areaForm u (AffineMap.lineMap p y t - v) =
      (1 - t) * areaForm u (p - v) + t * areaForm u (y - v) := by
  rw [lineMap_sub_vertex, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
private lemma lineMap_lineMap (p y : Plane) (t₁ u : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap p y t₁) y u =
      AffineMap.lineMap p y (t₁ + u * (1 - t₁)) := by
  simp only [AffineMap.lineMap_apply_module']; module
private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_⟩
  ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [h0.ne']; linear_combination hi
private lemma sbtw_of_sub_eq_pos_smul {a b c : Plane} (hab : a ≠ b) {t : ℝ} (ht : 0 < t)
    (hc : c - b = t • (b - a)) : Sbtw ℝ a b c := by
  have h1 : 0 < 1 + t := by linarith
  have hca : c - a = (1 + t) • (b - a) := by
    rw [show c - a = (c - b) + (b - a) by abel, hc]; module
  have hl : AffineMap.lineMap a c (1 / (1 + t)) = b := by
    rw [AffineMap.lineMap_apply_module', hca, smul_smul, one_div_mul_cancel h1.ne', one_smul]
    abel
  exact hl ▸ sbtw_lineMap_iff.mpr ⟨fun hac ↦ hab (sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [← hca, hac, sub_self])).resolve_left h1.ne')).symm,
    ⟨div_pos one_pos h1, (div_lt_one h1).mpr (by linarith)⟩⟩
private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane} (hfr : Module.finrank ℝ
    ℓ.direction = 1) {p q : Plane} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
  (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le (Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
    (by rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq),
      hfr])) ⟨p, left_mem_affineSpan_pair ℝ p q⟩ (affineSpan_le.mpr (pair_subset hp hq))).symm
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
private lemma sbtw_ray_decomp {a b c : Plane} (h : Sbtw ℝ a b c) :
    let u := (dist a b)⁻¹ • (b - a)
    ‖u‖ = 1 ∧ b - a = dist a b • u ∧ c - b = dist b c • u := by
  intro u; have hab : a ≠ b := h.left_ne; have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm a b, dist_eq_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
  have hba : b - a = dist a b • u := by
    dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hab).ne', one_smul]
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hcb⟩ := sbtw_sub_eq_smul h
  have hcb' : c - b = ((1 - θ) / θ * dist a b) • u := by
    rw [hcb, show a - b = -(b - a) by abel, hba, smul_neg, neg_smul, neg_neg, smul_smul]
  have hbc : dist b c = (1 - θ) / θ * dist a b := by
    rw [dist_comm, dist_eq_norm, hcb', norm_smul, hu, mul_one,
      Real.norm_of_nonneg (mul_nonneg (div_pos (sub_pos.mpr hθ1) hθ0).le dist_nonneg)]
  exact ⟨hu, hba, hbc ▸ hcb'⟩

/-! ### Part 1: Far-Field Two-Step Clockwise Orientation -/

section TwoStepClockwise
/-- Lagrange identity in the plane:
`‖a‖ ^ 2 * areaForm b c = inner ℝ a b * areaForm a c - areaForm a b * inner ℝ a c`. -/
theorem areaForm_lagrange_identity (a b c : Plane) :
    ‖a‖ ^ 2 * areaForm b c = inner ℝ a b * areaForm a c - areaForm a b * inner ℝ a c := by
  rw [norm_sq_fin2, inner_fin2, inner_fin2, stdPlaneOrientation_areaForm_apply,
    stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]; ring
private lemma step_one_nonneg_and_eq_zero_iff {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x z : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) (hz : z ∈ Q.hull ℝ) :
    0 ≤ areaForm (x - z) (outerLengthBilliard (Q.hull ℝ) x - z) ∧
      (areaForm (x - z) (outerLengthBilliard (Q.hull ℝ) x - z) = 0 ↔
        z = Q (rightVertex Q x)) := by
  set K := Q.hull ℝ; set r := Q (rightVertex Q x); set y := outerLengthBilliard K x
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hsbtw : Sbtw ℝ x r y := by
    simpa [r, K, y, apply_rightVertex_eq_rightTouchPoint hQ hx] using
      sbtw_outerLengthBilliard hKc hKv hKne hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hyr⟩ := sbtw_sub_eq_smul hsbtw; set k := (1 - θ) / θ
  have hk_pos : 0 < k := div_pos (sub_pos.mpr hθ1) hθ0
  have harea_eq : areaForm (x - z) (y - z) = (1 + k) * areaForm (x - r) (r - z) := by
    have hyr' : y - r = k • (r - x) := by rw [hyr, neg_smul, ← smul_neg, neg_sub]
    rw [show x - z = (x - r) + (r - z) by abel, show y - z = (-k) • (x - r) + (r - z) by
      rw [show y - z = (y - r) + (r - z) by abel, hyr', show r - x = -(x - r) by abel,
        smul_neg, neg_smul]]
    simp only [map_add, LinearMap.add_apply, map_smul, Orientation.areaForm_apply_self, zero_add,
      add_zero, smul_eq_mul, stdPlaneOrientation.areaForm_swap (r - z) (x - r)]; ring
  have hr_mem := apply_rightVertex_mem_rightSupportLine hQ hx.notMem
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem)
  have hsup : 0 ≤ areaForm (x - r) (r - z) := by
    have h0 := hr_spec.2.2.2 r ⟨Q.apply_mem_hull ℝ _, hr_mem⟩ z hz
    rw [show z - r = -(r - z) by abel, map_neg] at h0; linarith
  refine ⟨harea_eq ▸ mul_nonneg (by linarith) hsup, ?_⟩
  rw [harea_eq, mul_eq_zero, or_iff_right (by linarith)]
  refine ⟨fun h0 ↦ mem_singleton_iff.mp (hull_inter_rightSupportLine_eq_singleton hQ hx ▸ ⟨hz,
    eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hr_mem hsbtw.left_ne ▸
      (mem_line_iff_areaForm_eq_zero hsbtw.left_ne).mpr ?_⟩),
    fun hzr ↦ by rw [hzr, sub_self, map_zero]⟩
  rw [show z - x = (z - r) + (r - x) by abel, map_add, Orientation.areaForm_apply_self, add_zero,
    show r - x = -(x - r) by abel, show z - r = -(r - z) by abel, map_neg, map_neg,
    LinearMap.neg_apply, neg_neg, h0]
/-- Two-step displacement bound `dist x (T (T x)) ≤ 4 * diam (Q.hull ℝ)`. -/
theorem dist_step_two_le_four_mul_diam {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)) :
    dist x (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)) ≤
      4 * Metric.diam (Q.hull ℝ) := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  set K := Q.hull ℝ; set d := Metric.diam K; set y := outerLengthBilliard K x
  set z := outerLengthBilliard K y; set r₁ := Q (rightVertex Q x); set r₂ := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hr₁_eq := apply_rightVertex_eq_rightTouchPoint hQ hx
  have hr₂_eq := apply_rightVertex_eq_rightTouchPoint hQ hy
  obtain ⟨hu₁, hxr₁, hyr₁⟩ :=
    sbtw_ray_decomp (hr₁_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hx)
  obtain ⟨hu₂, hyr₂, hzr₂⟩ :=
    sbtw_ray_decomp (hr₂_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hy)
  set L₁ := dist x r₁; set M₁ := dist r₁ y; set L₂ := dist y r₂; set M₂ := dist r₂ z
  set u₁ := L₁⁻¹ • (r₁ - x); set u₂ := L₂⁻¹ • (r₂ - y)
  have hdiff_id : z - x = (2 : ℝ) • (r₂ - r₁) + (L₁ - M₁) • u₁ + (M₂ - L₂) • u₂ := by
    have hr₂₁ : r₂ - r₁ = L₂ • u₂ + M₁ • u₁ := by rw [← hyr₂, ← hyr₁]; abel
    rw [show z - x = (z - r₂) + (r₂ - y) + (y - r₁) + (r₁ - x) by abel, hzr₂, hyr₂, hyr₁, hxr₁,
      hr₂₁]; module
  have h1 : |L₁ - M₁| ≤ d := by
    have h := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rwa [← hr₁_eq] at h
  have h2 : |M₂ - L₂| ≤ d := by
    have h := abs_dist_sub_dist_le_diam hKc hKv hKne hy; rw [abs_sub_comm]; rwa [← hr₂_eq] at h
  have hrr : ‖r₂ - r₁‖ ≤ d := (dist_eq_norm r₂ r₁).symm.trans_le
    (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _) (Q.apply_mem_hull ℝ _))
  rw [dist_comm, dist_eq_norm, hdiff_id]
  calc ‖(2 : ℝ) • (r₂ - r₁) + (L₁ - M₁) • u₁ + (M₂ - L₂) • u₂‖
      ≤ ‖(2 : ℝ) • (r₂ - r₁)‖ + ‖(L₁ - M₁) • u₁‖ + ‖(M₂ - L₂) • u₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = 2 * ‖r₂ - r₁‖ + |L₁ - M₁| + |M₂ - L₂| := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs, hu₁,
          mul_one, norm_smul, Real.norm_eq_abs, hu₂, mul_one]
    _ ≤ 2 * d + d + d := by gcongr
    _ = 4 * d := by ring
private lemma step_one_dist_and_inner_bound {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖) {z : Plane} (hz : z ∈ Q.hull ℝ) :
    inner ℝ (x - z) (outerLengthBilliard (Q.hull ℝ) x - z) < 0 := by
  set K := Q.hull ℝ; set d := Metric.diam K; set r := Q (rightVertex Q x)
  set y := outerLengthBilliard K x; have hd_pos : 0 < d := diam_hull_pos hQ
  have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ; have hKne := hull_nonempty hQ
  have hr_eq := apply_rightVertex_eq_rightTouchPoint hQ hx; have hxr_ge : 4 * d ≤ dist x r := by
    have h1 : ‖x‖ ≤ dist x r + ‖r‖ := by simpa [dist_zero_right] using dist_triangle x r 0
    linarith [show ‖r‖ ≤ d by simpa [dist_zero_right] using
      Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _) h0]
  have hry_ge : 3 * d ≤ dist r y := by
    have hu := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rw [← hr_eq] at hu
    linarith [(abs_sub_le_iff.mp hu).1]
  obtain ⟨hu, hxr_u, hyr⟩ :=
    sbtw_ray_decomp (hr_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hx)
  set L := dist x r; set M := dist r y; set u := L⁻¹ • (r - x)
  have hrz_le : ‖r - z‖ ≤ d := (dist_eq_norm r z).symm.trans_le
    (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _) hz)
  have hML : |M - L| ≤ d := by
    have h := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rw [abs_sub_comm]; rwa [← hr_eq] at h
  have h1 : inner ℝ (x - z) (y - z) = -L * M + (M - L) * inner ℝ u (r - z) + ‖r - z‖ ^ 2 := by
    rw [show x - z = -(L • u) + (r - z) by rw [← hxr_u]; abel,
      show y - z = M • u + (r - z) by rw [← hyr]; abel]
    simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      real_inner_comm (r - z) u]; ring
  have h2 : |inner ℝ u (r - z)| ≤ d :=
    (Real.norm_eq_abs _ ▸ norm_inner_le_norm u (r - z)).trans (by rw [hu, one_mul]; exact hrz_le)
  have hcross : |(M - L) * inner ℝ u (r - z)| ≤ d * d := by
    rw [abs_mul]; exact mul_le_mul hML h2 (abs_nonneg _) hd_pos.le
  nlinarith [(abs_le.mp hcross).2, mul_pos hd_pos hd_pos, show 12 * (d * d) ≤ L * M by nlinarith,
    show ‖r - z‖ ^ 2 ≤ d * d by nlinarith [norm_nonneg (r - z)]]
section TwoStepProps
variable {n : ℕ} {Q : Polygon Plane n} {x : Plane}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
  (hx : IsOneStepNonsingular (Q.hull ℝ) x)
  (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
  (hx_norm : 8 * Metric.diam (Q.hull ℝ) ≤ ‖x‖)
include hQ h0 hx hy hx_norm
/-- Far-field two-step positive inner product: `0 < inner ℝ (x - z) (T (T x) - z)`. -/
theorem inner_step_two_pos {z : Plane} (hz : z ∈ Q.hull ℝ) : 0 < inner ℝ (x - z)
    (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z) := by
  have hd_pos := diam_hull_pos hQ; have hz_norm : ‖z‖ ≤ Metric.diam (Q.hull ℝ) := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem Q.isBounded_hull hz h0
  have ha : 7 * Metric.diam (Q.hull ℝ) ≤ ‖x - z‖ := by
    linarith [show ‖x‖ ≤ ‖x - z‖ + ‖z‖ by simpa [sub_add_cancel] using norm_add_le (x - z) z]
  have hba : ‖(outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z) -
      (x - z)‖ ≤ 4 * Metric.diam (Q.hull ℝ) := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm']; exact dist_step_two_le_four_mul_diam hQ hx hy
  have hcs : -inner ℝ (x - z) ((outerLengthBilliard (Q.hull ℝ)
        (outerLengthBilliard (Q.hull ℝ) x) - z) - (x - z)) ≤
      ‖x - z‖ * (4 * Metric.diam (Q.hull ℝ)) :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hba (norm_nonneg _))))
  rw [show (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z) =
    (x - z) + ((outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z) - (x - z))
    by abel, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith [mul_pos hd_pos hd_pos]
/-- Far-field two-step strict clockwise orientation: `areaForm (x - z) (T (T x) - z) < 0`. -/
theorem areaForm_step_two_neg {z : Plane} (hz : z ∈ Q.hull ℝ) :
    areaForm (x - z) (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z) <
      0 := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  set a := x - z; set b := outerLengthBilliard (Q.hull ℝ) x - z
  set c := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x) - z
  have hd_pos := diam_hull_pos hQ; have ha_pos : 0 < ‖a‖ := by
    have hz_norm : ‖z‖ ≤ Metric.diam (Q.hull ℝ) := by
      simpa [dist_zero_right] using Metric.dist_le_diam_of_mem Q.isBounded_hull hz h0
    linarith [show ‖x‖ ≤ ‖a‖ + ‖z‖ by simpa [a, sub_add_cancel] using norm_add_le (x - z) z]
  obtain ⟨hab_nn, hab_zero⟩ := step_one_nonneg_and_eq_zero_iff hQ hx hz
  obtain ⟨hbc_nn, hbc_zero⟩ := step_one_nonneg_and_eq_zero_iff hQ hy hz
  have hab_in : inner ℝ a b < 0 := step_one_dist_and_inner_bound hQ h0 hx (by linarith) hz
  have hac_in : 0 < inner ℝ a c := inner_step_two_pos hQ h0 hx hy hx_norm hz
  have hlag := areaForm_lagrange_identity a b c
  have hne : areaForm a b ≠ 0 ∨ areaForm b c ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact leftVertex_ne_rightVertex hQ hy.notMem ((leftVertex_outerLengthBilliard hQ hx).trans
      (hQ.injective ((hab_zero.mp hboth.1).symm.trans (hbc_zero.mp hboth.2))))
  have hrhs_pos : 0 < ‖a‖ ^ 2 * areaForm b c + areaForm a b * inner ℝ a c := by
    rcases hne with h1 | h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hbc_nn)
        (mul_pos (hab_nn.lt_of_ne' h1) hac_in)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos ha_pos) (hbc_nn.lt_of_ne' h2))
        (mul_nonneg hab_nn hac_in.le)
  nlinarith [show inner ℝ a b * areaForm a c > 0 by linarith]
/-- For `8 * diam ≤ ‖x‖`, `segment ℝ x (T (T x))` is disjoint from `Q.hull ℝ`. -/
theorem segment_step_two_disjoint_hull : Disjoint (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
    (outerLengthBilliard (Q.hull ℝ) x))) (Q.hull ℝ) := by
  rw [Set.disjoint_right]; intro z hz hseg; rcases mem_segment_iff_wbtw.mp hseg with ⟨t, -, rfl⟩
  have hneg := areaForm_step_two_neg hQ h0 hx hy hx_norm hz
  rw [AffineMap.lineMap_apply_module'] at hneg
  set x₂ := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)
  have hcol : x - (t • (x₂ - x) + x) = (-t) • (x₂ - x) ∧
      x₂ - (t • (x₂ - x) + x) = (1 - t) • (x₂ - x) := ⟨by module, by module⟩
  simp only [hcol.1, hcol.2, map_smul, LinearMap.smul_apply, Orientation.areaForm_apply_self,
    smul_zero] at hneg; exact lt_irrefl 0 hneg
end TwoStepProps
end TwoStepClockwise
/-! ### Part 2: Side-Extension Crossings (`lem:crossings`, Repaired) -/
section CrossingEquiv
private lemma cramer_vertex_coord_eq {n : ℕ} (Q : Polygon Plane n) (k : Fin n) (u v : Plane) :
    areaForm (Q k - Q ((finRotate n).symm k)) (Q (finRotate n k) - Q k) * areaForm u v =
      areaForm (Q k - Q ((finRotate n).symm k)) u * areaForm (Q (finRotate n k) - Q k) v -
        areaForm (Q (finRotate n k) - Q k) u * areaForm (Q k - Q ((finRotate n).symm k)) v := by
  have h := areaForm_edgeFrame_cramer Q k (Q k + u) (Q k + v)
  simp only [add_sub_cancel_left] at h; linear_combination h
private lemma lineMap_zero_cross {u v p y q : Plane}
    (hcross : areaForm u (p - q) * areaForm v (y - q) -
      areaForm v (p - q) * areaForm u (y - q) < 0)
    (hp : 0 ≤ areaForm u (p - q)) (hy : areaForm u (y - q) < 0) :
    ∃ t ∈ Ico (0 : ℝ) 1, areaForm u (AffineMap.lineMap p y t - q) = 0 ∧
      areaForm v (AffineMap.lineMap p y t - q) < 0 := by
  set a0 := areaForm u (p - q); set a1 := areaForm u (y - q)
  have hden : 0 < a0 - a1 := by linarith
  set t := a0 / (a0 - a1)
  refine ⟨t, ⟨div_nonneg hp hden.le, (div_lt_one hden).mpr (by linarith)⟩, ?_, ?_⟩
  · rw [areaForm_lineMap]; change (1 - t) * a0 + t * a1 = 0
    dsimp [t]; field_simp [hden.ne']; ring
  · rw [areaForm_lineMap]
    have hmul : (a0 - a1) * ((1 - t) * areaForm v (p - q) + t * areaForm v (y - q)) =
        a0 * areaForm v (y - q) - areaForm v (p - q) * a1 := by
      dsimp [t]; field_simp [hden.ne']; ring
    nlinarith
private lemma ray_crossing_of_wedge_exit {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {p y : Plane} {k : Fin n}
    (hneg : areaForm (p - Q k) (y - Q k) < 0)
    (ha0 : 0 ≤ areaForm (Q k - Q ((finRotate n).symm k)) (p - Q k))
    (hb0 : areaForm (Q (finRotate n k) - Q k) (p - Q k) < 0) (hy_nw : y ∉ leftVertexWedge Q k) :
    ∃ t ∈ Ico (0 : ℝ) 1,
      AffineMap.lineMap p y t ∈ counterclockwiseSideRay Q ((finRotate n).symm k) := by
  set j := (finRotate n).symm k; set u := Q k - Q j; set v := Q (finRotate n k) - Q k
  have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  have huv := areaForm_prev_next_pos hQ k
  have hcross : areaForm u (p - Q k) * areaForm v (y - Q k) -
      areaForm v (p - Q k) * areaForm u (y - Q k) < 0 := by
    have hc := cramer_vertex_coord_eq Q k (p - Q k) (y - Q k)
    change areaForm u v * areaForm (p - Q k) (y - Q k) = _ at hc; nlinarith
  have ha1 : areaForm u (y - Q k) < 0 := by
    rw [mem_leftVertexWedge_iff] at hy_nw; push Not at hy_nw
    by_contra hge; push Not at hge; nlinarith [hy_nw hge]
  obtain ⟨t, ht, hw_u0, hw_v⟩ := lineMap_zero_cross hcross ha0 ha1
  set w := AffineMap.lineMap p y t; have hc := areaForm_cramer u v (w - Q k)
  rw [stdPlaneOrientation.areaForm_swap (w - Q k) v, hw_u0, zero_smul, add_zero] at hc
  have hw_vec : w - Q k = (-areaForm v (w - Q k) / areaForm u v) • u :=
    smul_right_injective Plane huv.ne'
      (by dsimp only; rw [hc, smul_smul, mul_div_cancel₀ _ huv.ne'])
  have hne := hQ.isWeaklyPosConvex.hasNondegenerateEdges j; rw [hj] at hne
  refine ⟨t, ht, mem_counterclockwiseSideRay_iff.mpr ?_⟩
  rw [hj]; exact sbtw_of_sub_eq_pos_smul hne (div_pos (neg_pos.mpr hw_v) huv) hw_vec
private lemma cw_ray_or_hull_of_edge_collinear {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {w : Plane}
    (hwo : w ∉ Q.hull ℝ) (hu0 : areaForm (Q k - Q ((finRotate n).symm k)) (w - Q k) = 0)
    (hv_pos : 0 < areaForm (Q (finRotate n k) - Q k) (w - Q k)) :
    w ∈ clockwiseSideRay Q ((finRotate n).symm k) := by
  set j := (finRotate n).symm k; have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  set u := Q k - Q j; set v := Q (finRotate n k) - Q k; have huv := areaForm_prev_next_pos hQ k
  have hc := areaForm_cramer u v (w - Q k)
  rw [stdPlaneOrientation.areaForm_swap (w - Q k) v, hu0, zero_smul, add_zero] at hc
  set s := areaForm v (w - Q k) / areaForm u v; have hs_nn : 0 ≤ s := div_nonneg hv_pos.le huv.le
  have hw_eq : w - Q k = (-s) • u := smul_right_injective Plane huv.ne'
    (by dsimp only [s]; rw [hc, smul_smul, mul_neg, mul_div_cancel₀ _ huv.ne'])
  have hs_gt : 1 < s := by
    by_contra hs_le; push Not at hs_le; refine hwo (Q.edgeSet_subset_hull ℝ j ?_)
    have hw_edge : Q.edgePath ℝ j (1 - s) = w := by
      rw [Polygon.edgePath, AffineMap.lineMap_apply_module', hj,
        show (1 - s) • (Q k - Q j) + Q j = Q k + (-s) • u by dsimp [u]; module,
        ← hw_eq, add_sub_cancel]
    exact hw_edge ▸ Q.edgePath_mem_edgeSet j ⟨by linarith, by linarith⟩
  have hne := (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  rw [Equiv.apply_symm_apply] at hne; rw [mem_clockwiseSideRay_iff, Equiv.apply_symm_apply]
  refine sbtw_of_sub_eq_pos_smul hne (sub_pos.mpr hs_gt) ?_
  rw [show w - Q j = (w - Q k) + u by dsimp [u]; abel, hw_eq,
    show Q j - Q k = -u by dsimp [u]; abel]; module
section CrossingProps
variable {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
  (hx : IsOneStepNonsingular (Q.hull ℝ) x)
  (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
  (hx_norm : 8 * Metric.diam (Q.hull ℝ) ≤ ‖x‖)
include hQ h0 hx hy hx_norm
/-- Auxiliary Lemma 3.6 (forward CCW): if `8 * diam ≤ ‖x‖` and `IsUnsteady Q x`, then
`segment ℝ x (T (T x))` intersects some `counterclockwiseSideRay Q j`. -/
theorem isUnsteady_imp_segment_inter_ccw (hu : IsUnsteady Q x) :
    ∃ j : Fin n, (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
      (outerLengthBilliard (Q.hull ℝ) x)) ∩ counterclockwiseSideRay Q j).Nonempty := by
  set y := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)
  set k := leftVertex Q x; have hyo : y ∉ Q.hull ℝ := Set.disjoint_left.mp
    (segment_step_two_disjoint_hull hQ h0 hx hy hx_norm) (right_mem_segment ℝ x y)
  have hxk_w := mem_leftVertexWedge_iff.mp
    ((leftVertex_eq_iff_mem_leftVertexWedge hQ hx.notMem).mp rfl)
  have hne : leftVertex Q x ≠ leftVertex Q y := by
    rw [leftVertex_outerLengthBilliard hQ hy]; exact isUnsteady_iff.mp hu
  obtain ⟨t, ⟨ht0, ht1⟩, hccw⟩ := ray_crossing_of_wedge_exit hQ
    (areaForm_step_two_neg hQ h0 hx hy hx_norm (Q.apply_mem_hull ℝ k)) hxk_w.1 hxk_w.2
    (fun hmem ↦ hne ((leftVertex_eq_iff_mem_leftVertexWedge hQ hyo).mpr hmem).symm)
  exact ⟨(finRotate n).symm k, AffineMap.lineMap x y t,
    mem_segment_iff_wbtw.mpr ⟨t, ⟨ht0, ht1.le⟩, rfl⟩, hccw⟩
private lemma segment_inter_ccw_imp_isUnsteady {j : Fin n}
    (hinter : (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
      (outerLengthBilliard (Q.hull ℝ) x)) ∩ counterclockwiseSideRay Q j).Nonempty) :
    IsUnsteady Q x := by
  set y := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)
  obtain ⟨p, hp_seg, hp_ccw⟩ := hinter; rw [← not_isSteady_iff_isUnsteady]; intro hst
  have hly : leftVertex Q y = leftVertex Q x := by
    rw [leftVertex_outerLengthBilliard hQ hy]; exact (isSteady_iff.mp hst).symm
  set k := leftVertex Q x; set z := Q (finRotate n j)
  have hyo : y ∉ Q.hull ℝ := Set.disjoint_left.mp
    (segment_step_two_disjoint_hull hQ h0 hx hy hx_norm) (right_mem_segment ℝ x y)
  have hp_wedge : p ∈ leftVertexWedge Q k := (convex_leftVertexWedge Q k).segment_subset
    ((leftVertex_eq_iff_mem_leftVertexWedge hQ hx.notMem).mp rfl)
    ((leftVertex_eq_iff_mem_leftVertexWedge hQ hyo).mp hly) hp_seg
  have hkj : k = finRotate n j := ((mem_leftVertexWedge_iff_leftVertex_eq hQ).mp hp_wedge).2.symm
    |>.trans (leftVertex_eq_finRotate_of_mem_counterclockwiseSideRay hQ hp_ccw)
  have hpy_ne : p ≠ y := fun h ↦
    notMem_counterclockwiseSideRay_outerLengthBilliard hQ hy j
      (h ▸ hp_ccw : y ∈ counterclockwiseSideRay Q j)
  obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := mem_segment_iff_wbtw.mp hp_seg
  have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦
    hpy_ne (by rw [← htp, h1, AffineMap.lineMap_apply_one])
  have hneg := areaForm_step_two_neg hQ h0 hx hy hx_norm (Q.apply_mem_hull ℝ (finRotate n j))
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hp_vec⟩ := sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hp_ccw)
  have hp_sub : p - z = ((1 - θ) / θ) • (z - Q j) := by
    rw [hp_vec, show Q j - z = -(z - Q j) by abel, smul_neg, neg_smul, neg_neg]
  have hpy_neg : areaForm (p - z) (y - z) < 0 := by
    have hcalc : areaForm (x - z) (y - z) = (1 - t)⁻¹ * areaForm (p - z) (y - z) := by
      have hx_eq : x - z = (1 - t)⁻¹ • ((p - z) - t • (y - z)) := by
        rw [← htp, lineMap_sub_vertex]; ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [(sub_pos.mpr ht1_lt).ne']; ring
      have hbil : areaForm ((p - z) - t • (y - z)) (y - z) = areaForm (p - z) (y - z) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hx_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hbil]
    rw [hcalc] at hneg; exact (mul_neg_iff.mp hneg).resolve_right
      (fun h ↦ not_lt.mpr (inv_nonneg.mpr (sub_pos.mpr ht1_lt).le) h.1) |>.2
  rw [hp_sub, map_smul, LinearMap.smul_apply, smul_eq_mul] at hpy_neg
  have hgy : areaForm (z - Q j) (y - z) < 0 := (mul_neg_iff.mp hpy_neg).resolve_right
    (fun h ↦ not_lt.mpr (div_pos (sub_pos.mpr hθ1) hθ0).le h.1) |>.2
  have hmem_k :=
    (mem_leftVertexWedge_iff.mp ((leftVertex_eq_iff_mem_leftVertexWedge hQ hyo).mp hly)).1
  rw [hkj, Equiv.symm_apply_apply] at hmem_k; linarith
/-- **Lemma 3.6 (repaired, CCW equivalence, `lem:crossings`)**: for `8 * diam ≤ ‖x‖`, `x` is
unsteady iff `segment ℝ x (T (T x))` intersects some `counterclockwiseSideRay Q j`. -/
theorem isUnsteady_iff_segment_inter_ccw :
    IsUnsteady Q x ↔ ∃ j : Fin n, (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
      (outerLengthBilliard (Q.hull ℝ) x)) ∩ counterclockwiseSideRay Q j).Nonempty :=
  ⟨isUnsteady_imp_segment_inter_ccw hQ h0 hx hy hx_norm,
    fun ⟨_, hinter⟩ ↦ segment_inter_ccw_imp_isUnsteady hQ h0 hx hy hx_norm hinter⟩
/-- Open-segment variant of `isUnsteady_iff_segment_inter_ccw`. -/
theorem isUnsteady_iff_mem_ccw_or_openSegment_inter_ccw :
    IsUnsteady Q x ↔ (∃ j : Fin n, x ∈ counterclockwiseSideRay Q j) ∨
      ∃ j : Fin n, (openSegment ℝ x (outerLengthBilliard (Q.hull ℝ)
        (outerLengthBilliard (Q.hull ℝ) x)) ∩ counterclockwiseSideRay Q j).Nonempty := by
  set y := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)
  rw [isUnsteady_iff_segment_inter_ccw hQ h0 hx hy hx_norm]; constructor
  · rintro ⟨j, p, hp_seg, hp_ccw⟩; by_cases hpx : p = x
    · exact Or.inl ⟨j, hpx ▸ hp_ccw⟩
    · have hpy : p ≠ y := fun h ↦
        notMem_counterclockwiseSideRay_outerLengthBilliard hQ hy j
          (h ▸ hp_ccw : y ∈ counterclockwiseSideRay Q j)
      obtain ⟨t, ⟨ht0, ht1⟩, htp⟩ := (segment_eq_image' ℝ x y ▸ hp_seg)
      exact Or.inr ⟨j, p, openSegment_eq_image' ℝ x y ▸ ⟨t, ⟨lt_of_le_of_ne ht0 fun h0' ↦
        hpx (by dsimp only at htp; rw [← htp, ← h0', zero_smul, add_zero]),
        lt_of_le_of_ne ht1 fun h1' ↦
          hpy (by dsimp only at htp; rw [← htp, h1', one_smul, add_sub_cancel])⟩, htp⟩, hp_ccw⟩
  · rintro (⟨j, hj⟩ | ⟨j, p, hp_open, hp_ccw⟩)
    · exact ⟨j, x, left_mem_segment ℝ x y, hj⟩
    · exact ⟨j, p, openSegment_subset_segment ℝ x y hp_open, hp_ccw⟩
/-- **Lemma 3.6 (repaired, CW equivalence for `T x`, `lem:crossings`)**: for `8 * diam ≤ ‖x‖`,
`T x` is unsteady iff `segment ℝ x (T (T x))` intersects some `clockwiseSideRay Q j`. -/
theorem isUnsteady_succ_iff_segment_inter_cw (hz : IsOneStepNonsingular (Q.hull ℝ)
    (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))) :
    IsUnsteady Q (outerLengthBilliard (Q.hull ℝ) x) ↔
      ∃ j : Fin n, (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
        (outerLengthBilliard (Q.hull ℝ) x)) ∩ clockwiseSideRay Q j).Nonempty := by
  set y := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x); constructor
  · intro hu; set k := rightVertex Q x; let j := (finRotate n).symm k
    set u := Q k - Q j; set v := Q (finRotate n k) - Q k; have huv := areaForm_prev_next_pos hQ k
    have hne : rightVertex Q x ≠ rightVertex Q y := by
      rw [← leftVertex_outerLengthBilliard hQ hx]; exact isUnsteady_iff.mp hu
    have hx_wedge : areaForm u (x - Q k) < 0 ∧ 0 < areaForm v (x - Q k) :=
      mem_rightVertexWedge_iff.mp ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mpr ⟨hx, rfl⟩)
    have hy_not_wedge : y ∉ rightVertexWedge Q k := fun hmem ↦
      hne ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hmem).2.symm
    have hneg := areaForm_step_two_neg hQ h0 hx hy hx_norm (Q.apply_mem_hull ℝ k)
    have hcross : areaForm (-u) (x - Q k) * areaForm (-v) (y - Q k) -
        areaForm (-v) (x - Q k) * areaForm (-u) (y - Q k) < 0 := by
      have hc := cramer_vertex_coord_eq Q k (x - Q k) (y - Q k)
      simp only [map_neg, LinearMap.neg_apply, neg_mul_neg]
      change areaForm u v * areaForm (x - Q k) (y - Q k) = _ at hc; nlinarith
    have hc1_nonpos : areaForm (-u) (y - Q k) ≤ 0 := by
      rw [mem_rightVertexWedge_iff] at hy_not_wedge; push Not at hy_not_wedge
      simp only [map_neg, LinearMap.neg_apply, Left.neg_nonpos_iff]
      by_contra hlt; push Not at hlt; have hy_v : areaForm v (y - Q k) ≤ 0 := hy_not_wedge hlt
      have hcr := hcross; simp only [map_neg, LinearMap.neg_apply, neg_mul_neg] at hcr
      nlinarith [hx_wedge.1, hx_wedge.2]
    have hdisj := segment_step_two_disjoint_hull hQ h0 hx hy hx_norm
    have hc1_neg : areaForm (-u) (y - Q k) < 0 := hc1_nonpos.lt_of_ne fun hc1_zero ↦ by
      simp only [map_neg, LinearMap.neg_apply, neg_eq_zero] at hc1_zero
      have hcross' : areaForm u (x - Q k) * areaForm v (y - Q k) < 0 := by
        simpa only [map_neg, LinearMap.neg_apply, hc1_zero, neg_zero, mul_zero, sub_zero,
          neg_mul_neg] using hcross
      have hd1_pos : 0 < areaForm v (y - Q k) :=
        (mul_neg_iff.mp hcross').resolve_left (fun h ↦ not_lt.mpr hx_wedge.1.le h.1) |>.2
      exact ((isOneStepNonsingular_hull_iff hQ).mp hz).2 j (cw_ray_or_hull_of_edge_collinear hQ
        (Set.disjoint_left.mp hdisj (right_mem_segment ℝ x y)) hc1_zero hd1_pos)
    obtain ⟨t, ht, hw_u0, hw_v⟩ := lineMap_zero_cross hcross
      (by simp only [map_neg, LinearMap.neg_apply, Left.nonneg_neg_iff]; exact hx_wedge.1.le)
      hc1_neg
    simp only [map_neg, LinearMap.neg_apply, neg_eq_zero, Left.neg_neg_iff] at hw_u0 hw_v
    set w := AffineMap.lineMap x y t
    have hw_seg : w ∈ segment ℝ x y := mem_segment_iff_wbtw.mpr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    exact ⟨j, w, hw_seg, cw_ray_or_hull_of_edge_collinear hQ
      (Set.disjoint_left.mp hdisj hw_seg) hw_u0 hw_v⟩
  · rintro ⟨j, p, hp_seg, hp_cw⟩; rw [← not_isSteady_iff_isUnsteady]; intro hst
    have hry : rightVertex Q y = rightVertex Q x := by
      rw [← leftVertex_outerLengthBilliard hQ hx]; exact (isSteady_iff.mp hst).symm
    have hp_wedge : p ∈ rightVertexWedge Q (rightVertex Q x) :=
      (convex_rightVertexWedge Q _).segment_subset
        ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mpr ⟨hx, rfl⟩)
        ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mpr ⟨hz, hry⟩) hp_seg
    exact ((isOneStepNonsingular_hull_iff hQ).mp
      ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hp_wedge).1).2 j hp_cw
/-- Combined Lemma 3.6 (`lem:crossings`, repaired): `segment ℝ x (T (T x))` intersects
`allSideExtensions Q` iff `IsUnsteady Q x ∨ IsUnsteady Q (T x)`. -/
theorem segment_inter_allSideExtensions_iff (hz : IsOneStepNonsingular (Q.hull ℝ)
    (outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))) :
    (segment ℝ x (outerLengthBilliard (Q.hull ℝ)
        (outerLengthBilliard (Q.hull ℝ) x)) ∩ allSideExtensions Q).Nonempty ↔
      IsUnsteady Q x ∨ IsUnsteady Q (outerLengthBilliard (Q.hull ℝ) x) := by
  rw [isUnsteady_iff_segment_inter_ccw hQ h0 hx hy hx_norm,
    isUnsteady_succ_iff_segment_inter_cw hQ h0 hx hy hx_norm hz]
  constructor
  · rintro ⟨p, hp_seg, hp_all⟩; rcases mem_allSideExtensions_iff.mp hp_all with ⟨j, hj | hj⟩
    exacts [Or.inr ⟨j, p, hp_seg, hj⟩, Or.inl ⟨j, p, hp_seg, hj⟩]
  · rintro (⟨j, p, hp_seg, hp_ccw⟩ | ⟨j, p, hp_seg, hp_cw⟩)
    exacts [⟨p, hp_seg, mem_allSideExtensions_iff.mpr ⟨j, Or.inr hp_ccw⟩⟩,
      ⟨p, hp_seg, mem_allSideExtensions_iff.mpr ⟨j, Or.inl hp_cw⟩⟩]
end CrossingProps
end CrossingEquiv

/-! ### Part 3: Crossing Counts, Jump Sum, and Polygonal Perimeter Bound -/

section CrossingCountsAndPerimeter
private noncomputable def unitC (u : Plane) : ℂ := ⟨u 0 / ‖u‖, u 1 / ‖u‖⟩
private lemma norm_unitC {u : Plane} (hu : u ≠ 0) : ‖unitC u‖ = 1 := by
  have hnu := norm_ne_zero_iff.mpr hu; have hsq := norm_sq_fin2 u
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
  dsimp [unitC]; field_simp [hnu]; linarith
private lemma unitC_ne_zero {u : Plane} (hu : u ≠ 0) : unitC u ≠ 0 := fun h0 ↦ by
  have hn := norm_unitC hu; rw [h0, norm_zero] at hn; norm_num at hn
private lemma unitC_mul_star {u : Plane} (hu : u ≠ 0) : unitC u * star (unitC u) = 1 := by
  have hnu := norm_ne_zero_iff.mpr hu; have hsq := norm_sq_fin2 u
  apply Complex.ext <;> simp only [unitC, RCLike.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.one_re, Complex.one_im]
  · field_simp [hnu]; linarith
  · ring
private lemma star_unitC_mul_self {u : Plane} (hu : u ≠ 0) : star (unitC u) * unitC u = 1 := by
  rw [mul_comm, unitC_mul_star hu]
private lemma unitC_smul_pos {u : Plane} {c : ℝ} (hc : 0 < c) : unitC (c • u) = unitC u := by
  apply Complex.ext <;> simp only [unitC, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hc.le] <;> field_simp [hc.ne']
private lemma star_unitC_mul {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    star (unitC u) * unitC v = ((‖u‖ * ‖v‖)⁻¹ : ℝ) * ⟨inner ℝ u v, areaForm u v⟩ := by
  have hnu := norm_ne_zero_iff.mpr hu; have hnv := norm_ne_zero_iff.mpr hv; apply Complex.ext
  · simp [unitC, inner_fin2]; field_simp [hnu, hnv]
  · simp [unitC, stdPlaneOrientation_areaForm_apply]; field_simp [hnu, hnv]; ring
private lemma unitC_eq_mul_exp_relPolarArg {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    unitC v = unitC u * Complex.exp (↑(relPolarArg u v) * Complex.I) := by
  set z := star (unitC u) * unitC v; have hz_norm : ‖z‖ = 1 := by
    rw [norm_mul, norm_star, norm_unitC hu, norm_unitC hv, mul_one]
  have hzu : unitC u * z = unitC v := by
    rw [show unitC u * z = (unitC u * star (unitC u)) * unitC v by dsimp [z]; ring,
      unitC_mul_star hu, one_mul]
  have hz_arg : z.arg = (⟨inner ℝ u v, areaForm u v⟩ : ℂ).arg := by
    change (star (unitC u) * unitC v).arg = _; rw [star_unitC_mul hu hv]
    exact Complex.arg_real_mul _ (inv_pos.mpr (mul_pos (norm_pos_iff.mpr hu)
      (norm_pos_iff.mpr hv)))
  have hexp : Complex.exp (↑(relPolarArg u v) * Complex.I) = z := by
    rw [relPolarArg_def]; dsimp only; split_ifs with hpi
    · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← Complex.exp_pi_mul_I, ← hpi, ← hz_arg]
      simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
    · rw [← hz_arg]; simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
  rw [hexp, hzu]
private lemma exists_int_of_exp_neg_eq {a b : ℝ}
    (h : Complex.exp (↑(-a) * Complex.I) = Complex.exp (↑(-b) * Complex.I)) :
    ∃ k : ℤ, a - b = 2 * Real.pi * k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h; have him := congrArg Complex.im hk
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I = ↑(2 * Real.pi) * Complex.I by push_cast; ring] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
    Complex.mul_re] at him; exact ⟨-k, by push_cast; linarith⟩
private lemma unitC_eq_cum {a : ℕ → Plane} {α : ℕ → ℝ} {M : ℕ}
    (ha : ∀ m < M, unitC (a (m + 1)) = unitC (a m) * Complex.exp (↑(-α m) * Complex.I)) :
    ∀ m ≤ M, unitC (a m) =
      unitC (a 0) * Complex.exp (↑(-(∑ r ∈ Finset.range m, α r)) * Complex.I) := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ha m hm, ih (Nat.le_of_lt hm), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
private lemma areaForm_eq_neg_mul_sin_of_unitC {u v : Plane} {θ : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : unitC v = unitC u * Complex.exp (↑(-θ) * Complex.I)) :
    areaForm u v = -(‖u‖ * ‖v‖) * Real.sin θ := by
  have hstar : star (unitC u) * unitC v = Complex.exp (↑(-θ) * Complex.I) := by
    rw [h, ← mul_assoc, star_unitC_mul_self hu, one_mul]
  have him := congrArg Complex.im hstar
  rw [star_unitC_mul hu hv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    at him
  have h1 := congrArg ((‖u‖ * ‖v‖) * ·) him
  rw [← mul_assoc, mul_inv_cancel₀ (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)).ne',
    one_mul] at h1; change areaForm u v = (‖u‖ * ‖v‖) * -Real.sin θ at h1; linarith
private lemma relPolarArg_neg_mem_Ioo {u v : Plane} (hin : 0 < inner ℝ u v)
    (har : areaForm u v < 0) : -relPolarArg u v ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  set w : ℂ := ⟨inner ℝ u v, areaForm u v⟩; have habs : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [w] using hin))
  have hne : w.arg ≠ Real.pi := fun h ↦ by
    rw [h, abs_of_pos Real.pi_pos] at habs; linarith [Real.pi_pos]
  have hrpa : relPolarArg u v = w.arg := by
    rw [relPolarArg_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  have hle : w.arg ≤ 0 := hrpa ▸ (relPolarArg_nonpos_iff u v).mpr har.le
  have hne0 : w.arg ≠ 0 := fun h0 ↦ by
    have him := (Complex.arg_eq_zero_iff.mp h0).2; simp only [w] at him; linarith
  rw [hrpa, mem_Ioo]
  exact ⟨neg_pos.mpr (lt_of_le_of_ne hle hne0), by linarith [(abs_lt.mp habs).1]⟩
private lemma abs_relPolarArg_lt_pi_div_six_of_norm_sub {u v : Plane} (hbd : 2 * ‖v - u‖ < ‖u‖) :
    0 < inner ℝ u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ |relPolarArg u v| < Real.pi / 6 := by
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (mul_nonneg zero_le_two (norm_nonneg _)) hbd
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'; have hv_pos : ‖u‖ / 2 < ‖v‖ := by
    have htri : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by simpa [sub_add_cancel] using norm_add_le (u - v) v
    rw [add_comm, norm_sub_rev] at htri; linarith
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hcs : -inner ℝ u (v - u) ≤ ‖u‖ * ‖v - u‖ :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
  have hin : 0 < inner ℝ u v := by
    rw [show v = u + (v - u) by abel, inner_add_right, real_inner_self_eq_norm_sq]
    nlinarith [mul_lt_mul_of_pos_left hbd hu_pos]
  refine ⟨hin, hu_ne, hv_ne, ?_⟩; set w : ℂ := ⟨inner ℝ u v, areaForm u v⟩
  have hpi : w.arg ≠ Real.pi := fun h ↦ absurd hin (not_lt_of_ge
    (Complex.arg_eq_pi_iff.mp h).1.le)
  have hrpa : relPolarArg u v = w.arg := by
    rw [relPolarArg_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hpi
  have habs_lt_half : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [w] using hin))
  have harea_sq : areaForm u v ^ 2 ≤ ‖v - u‖ ^ 2 * ‖v‖ ^ 2 := by
    have ha : areaForm u v = areaForm (u - v) v := by
      conv_lhs => rw [show u = (u - v) + v by abel]
      rw [map_add, LinearMap.add_apply, Orientation.areaForm_apply_self, add_zero]
    rw [ha, norm_sub_rev]
    linarith [inner_sq_add_areaForm_sq (u - v) v, sq_nonneg (inner ℝ (u - v) v)]
  have hsin_lt : |Real.sin w.arg| < 1 / 2 := by
    have hn : ‖w‖ = ‖u‖ * ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hu_pos.le (by linarith)), Complex.sq_norm,
        Complex.normSq_apply]; dsimp [w]; linarith [inner_sq_add_areaForm_sq u v]
    rw [Complex.sin_arg, hn, abs_div, abs_of_pos (mul_pos hu_pos (by linarith))]
    have ha_le : |areaForm u v| ≤ ‖v - u‖ * ‖v‖ :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
        (by rw [sq_abs, mul_pow]; exact harea_sq)
    have hdiv : |areaForm u v| / (‖u‖ * ‖v‖) ≤ ‖v - u‖ / ‖u‖ := by
      rw [div_le_div_iff₀ (mul_pos hu_pos (by linarith)) hu_pos]; nlinarith
    exact lt_of_le_of_lt hdiv (by rw [div_lt_div_iff₀ hu_pos zero_lt_two]; linarith)
  have hsin_abs : Real.sin |w.arg| < Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]; rcases le_or_gt 0 w.arg with h0 | h0
    · rw [abs_of_nonneg h0]; exact (le_abs_self _).trans_lt hsin_lt
    · rw [abs_of_neg h0, Real.sin_neg]; exact (neg_le_abs _).trans_lt hsin_lt
  rw [hrpa]; exact (Real.strictMonoOn_sin.lt_iff_lt
    ⟨by linarith [abs_nonneg w.arg, Real.pi_pos], habs_lt_half.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hsin_abs
private lemma two_step_antipodal_bound {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} (hx : IsOneStepNonsingular (Q.hull ℝ) x) :
    ‖x + outerLengthBilliard (Q.hull ℝ) x‖ ≤ 3 * Metric.diam (Q.hull ℝ) := by
  set K := Q.hull ℝ; set d := Metric.diam K; set r := Q (rightVertex Q x)
  set y := outerLengthBilliard K x; have hKc := Q.isCompact_hull; have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ; have hr_eq := apply_rightVertex_eq_rightTouchPoint hQ hx
  obtain ⟨hu, hxr, hyr⟩ :=
    sbtw_ray_decomp (hr_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hx)
  set L := dist x r; set M := dist r y; set u := L⁻¹ • (r - x)
  have hxy : x + y = (2 : ℝ) • r + (M - L) • u := by
    rw [show x + y = (2 : ℝ) • r + (y - r) - (r - x) by module, hyr, hxr]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hr_norm : ‖r‖ ≤ d := by
    simpa [dist_zero_right] using
      Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _) h0
  have hML : |M - L| ≤ d := by
    have h := abs_dist_sub_dist_le_diam hKc hKv hKne hx; rw [abs_sub_comm]; rwa [← hr_eq] at h
  rw [hxy]; calc ‖(2 : ℝ) • r + (M - L) • u‖ ≤ ‖(2 : ℝ) • r‖ + ‖(M - L) • u‖ := norm_add_le _ _
    _ = 2 * ‖r‖ + |M - L| := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul,
        Real.norm_eq_abs, hu, mul_one]
    _ ≤ 2 * d + d := by gcongr
    _ = 3 * d := by ring
/-- Unwrapped polar sweep difference between two close clockwise sequences (`< + π / 3`). -/
theorem sweep_shift_bound (M : ℕ) {a b : ℕ → Plane}
    (ha_step : ∀ m < M, 0 < inner ℝ (a m) (a (m + 1)) ∧ areaForm (a m) (a (m + 1)) < 0)
    (hb_step : ∀ m < M, 0 < inner ℝ (b m) (b (m + 1)) ∧ areaForm (b m) (b (m + 1)) < 0)
    (hbd : ∀ m ≤ M, 2 * ‖b m - a m‖ < ‖a m‖) :
    (∑ m ∈ Finset.range M, (-relPolarArg (b m) (b (m + 1)))) <
      (∑ m ∈ Finset.range M, (-relPolarArg (a m) (a (m + 1)))) + Real.pi / 3 := by
  let α : ℕ → ℝ := fun m ↦ -relPolarArg (a m) (a (m + 1))
  let β : ℕ → ℝ := fun m ↦ -relPolarArg (b m) (b (m + 1))
  let η : ℕ → ℝ := fun m ↦ relPolarArg (a m) (b m)
  have hη : ∀ m ≤ M, a m ≠ 0 ∧ b m ≠ 0 ∧ |η m| < Real.pi / 6 := fun m hm ↦
    (abs_relPolarArg_lt_pi_div_six_of_norm_sub (hbd m hm)).2
  have ha_cum := unitC_eq_cum (a := a) (α := α) (M := M) fun m hm ↦ by
    rw [unitC_eq_mul_exp_relPolarArg (hη m hm.le).1 (hη (m + 1) hm).1]; congr 2; dsimp [α]
    push_cast; ring
  have hb_cum := unitC_eq_cum (a := b) (α := β) (M := M) fun m hm ↦ by
    rw [unitC_eq_mul_exp_relPolarArg (hη m hm.le).2.1 (hη (m + 1) hm).2.1]; congr 2; dsimp [β]
    push_cast; ring
  have h_eta : ∀ m ≤ M, unitC (b m) = unitC (a m) * Complex.exp (↑(η m) * Complex.I) :=
    fun m hm ↦ unitC_eq_mul_exp_relPolarArg (hη m hm).1 (hη m hm).2.1
  have heq_sums : ∀ m ≤ M,
      ∑ r ∈ Finset.range m, β r = (∑ r ∈ Finset.range m, α r) + η 0 - η m := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have ih' := ih (Nat.le_of_lt hm)
      have hmod : Complex.exp (↑(-(∑ r ∈ Finset.range (m + 1), β r)) * Complex.I) = Complex.exp
          (↑(-((∑ r ∈ Finset.range (m + 1), α r) + η 0 - η (m + 1))) * Complex.I) := by
        have h1 := (hb_cum (m + 1) hm).symm.trans (h_eta (m + 1) hm)
        rw [ha_cum (m + 1) hm, h_eta 0 (Nat.zero_le M), mul_assoc, mul_assoc] at h1
        have h3 := congrArg (Complex.exp (↑(-η 0) * Complex.I) * ·)
          (mul_left_cancel₀ (unitC_ne_zero (hη 0 (Nat.zero_le M)).1) h1)
        rw [← mul_assoc, ← Complex.exp_add,
          show ↑(-η 0) * Complex.I + ↑(η 0) * Complex.I = (0 : ℂ) by push_cast; ring,
          Complex.exp_zero, one_mul, ← Complex.exp_add, ← Complex.exp_add] at h3
        rw [h3]; congr 1; push_cast; ring
      obtain ⟨k, hk⟩ := exists_int_of_exp_neg_eq hmod
      have hα := relPolarArg_neg_mem_Ioo (ha_step m hm).1 (ha_step m hm).2
      have hβ := relPolarArg_neg_mem_Ioo (hb_step m hm).1 (hb_step m hm).2
      have h3 := abs_lt.mp (hη m (Nat.le_of_lt hm)).2.2; have h4 := abs_lt.mp (hη (m + 1) hm).2.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hk ⊢
      have hdiff : |(∑ r ∈ Finset.range m, β r + β m) -
          ((∑ r ∈ Finset.range m, α r + α m) + η 0 - η (m + 1))| < 2 * Real.pi := by
        rw [show (∑ r ∈ Finset.range m, β r + β m) -
            ((∑ r ∈ Finset.range m, α r + α m) + η 0 - η (m + 1)) =
            (β m - α m) + (η (m + 1) - η m) by linarith, abs_lt]
        constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hdiff; have hk0 : k = 0 := by
        by_contra hne; have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        nlinarith [Real.pi_pos]
      subst hk0; simp only [Int.cast_zero, mul_zero] at hk; linarith
  have h0a := abs_lt.mp (hη 0 (Nat.zero_le M)).2.2; have hMa := abs_lt.mp (hη M le_rfl).2.2
  linarith [heq_sums M le_rfl]
/-- Before a once-around wrap, the total unwrapped even-step polar sweep is `< 5 * π / 2`. -/
theorem even_sweep_lt_five_pi_div_two {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} {N : ℕ} (hN : 0 < N)
    (hns : ∀ k ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x))
    (hnorm : ∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖)
    (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m) :
    ∑ m ∈ Finset.range N, (-relPolarArg ((outerLengthBilliard (Q.hull ℝ))^[2 * m] x)
      ((outerLengthBilliard (Q.hull ℝ))^[2 * (m + 1)] x)) < 5 * Real.pi / 2 := by
  let T := outerLengthBilliard (Q.hull ℝ); let p : ℕ → Plane := fun m ↦ T^[2 * m] x
  let θ : ℕ → ℝ := fun m ↦ -relPolarArg (p m) (p (m + 1)); have hd_pos := diam_hull_pos hQ
  have hp_ne : ∀ m ≤ N, p m ≠ 0 := fun m hm ↦
    norm_ne_zero_iff.mp (by linarith [hnorm (2 * m) (by omega)])
  have hθ_mem : ∀ m < N, θ m ∈ Ioo 0 (Real.pi / 2) := fun m hm ↦ by
    have hns1 : IsOneStepNonsingular (Q.hull ℝ) (T (T^[2 * m] x)) := by
      dsimp only [T]; rw [← Function.iterate_succ_apply' (outerLengthBilliard (Q.hull ℝ)) (2 * m)]
      exact hns (2 * m + 1) (by omega)
    have hp_succ : p (m + 1) =
        outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) (T^[2 * m] x)) := by
      dsimp only [p, T]; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Function.iterate_succ_apply' _ (2 * m + 1), Function.iterate_succ_apply' _ (2 * m)]
    have hin := inner_step_two_pos hQ h0 (hns (2 * m) (by omega)) hns1
      (hnorm (2 * m) (by omega)) h0
    have har := areaForm_step_two_neg hQ h0 (hns (2 * m) (by omega)) hns1
      (hnorm (2 * m) (by omega)) h0
    rw [sub_zero, sub_zero, ← hp_succ] at hin har; exact relPolarArg_neg_mem_Ioo hin har
  have hp_cum := unitC_eq_cum (a := p) (α := θ) (M := N) fun m hm ↦ by
    rw [unitC_eq_mul_exp_relPolarArg (hp_ne m hm.le) (hp_ne (m + 1) hm)]; congr 2; dsimp [θ]
    push_cast; ring
  have hlt_2pi : ∀ m < N, ∑ r ∈ Finset.range m, θ r < 2 * Real.pi := by
    by_contra hex; push Not at hex; classical
    obtain ⟨m₀, hm₀, hm₀_ge⟩ := hex
    have hex' : ∃ k, 2 * Real.pi ≤ ∑ r ∈ Finset.range k, θ r := ⟨m₀, hm₀_ge⟩
    let k := Nat.find hex'; have hk_le : k ≤ m₀ := Nat.find_min' hex' hm₀_ge
    have hk_ge : 2 * Real.pi ≤ ∑ r ∈ Finset.range k, θ r := Nat.find_spec hex'
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      rw [hk0, Finset.range_zero, Finset.sum_empty] at hk_ge; linarith [Real.pi_pos]
    have hk_prev : ∑ r ∈ Finset.range (k - 1), θ r < 2 * Real.pi :=
      lt_of_not_ge (Nat.find_min hex' (Nat.sub_lt hk_pos zero_lt_one))
    have hθ_prev := hθ_mem (k - 1) (by omega)
    have hsum_k : ∑ r ∈ Finset.range k, θ r = ∑ r ∈ Finset.range (k - 1), θ r + θ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    have h_sin_prev : Real.sin (∑ r ∈ Finset.range (k - 1), θ r) < 0 := by
      have h1 := Real.sin_pos_of_pos_of_lt_pi
        (by linarith : 0 < 2 * Real.pi - ∑ r ∈ Finset.range (k - 1), θ r)
        (by linarith [hθ_prev.2])
      rw [Real.sin_two_pi_sub] at h1; linarith
    have h_sin_k : 0 ≤ Real.sin (∑ r ∈ Finset.range k, θ r) := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith : 0 ≤ ∑ r ∈ Finset.range k, θ r - 2 * Real.pi) (by linarith [hθ_prev.2])
      rwa [Real.sin_sub_two_pi] at h1
    have har_prev : 0 < areaForm x (p (k - 1)) := by
      have ha := areaForm_eq_neg_mul_sin_of_unitC (hp_ne 0 (Nat.zero_le N))
        (hp_ne (k - 1) (by omega)) (hp_cum (k - 1) (by omega))
      change areaForm x (p (k - 1)) = -(‖x‖ * ‖p (k - 1)‖) * Real.sin _ at ha
      rw [ha]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos
        (norm_pos_iff.mpr (hp_ne 0 (Nat.zero_le N)))
        (norm_pos_iff.mpr (hp_ne (k - 1) (by omega))))) h_sin_prev
    have har_k : areaForm x (p k) ≤ 0 := by
      have ha := areaForm_eq_neg_mul_sin_of_unitC (hp_ne 0 (Nat.zero_le N))
        (hp_ne k (by omega)) (hp_cum k (by omega))
      change areaForm x (p k) = -(‖x‖ * ‖p k‖) * Real.sin _ at ha
      rw [ha]; exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))) h_sin_k
    exact hwrap k hk_pos (by omega) (wrapsAroundAt_iff.mpr ⟨hk_pos,
      (relPolarArg_pos_iff _ _).mpr har_prev, (relPolarArg_nonpos_iff _ _).mpr har_k⟩)
  rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ]
  linarith [hlt_2pi (N - 1) (by omega), (hθ_mem (N - 1) (by omega)).2]
private lemma card_segment_inter_ccw_le_two {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (j : Fin n) {M : ℕ} {p : ℕ → Plane}
    (hp_ne_z : ∀ m ≤ M, p m ≠ Q (finRotate n j))
    (hp_not_end : ∀ m < M, p (m + 1) ∉ counterclockwiseSideRay Q j)
    (hin : ∀ m < M, 0 < inner ℝ (p m - Q (finRotate n j)) (p (m + 1) - Q (finRotate n j)))
    (har : ∀ m < M, areaForm (p m - Q (finRotate n j)) (p (m + 1) - Q (finRotate n j)) < 0)
    (hsweep : ∑ m ∈ Finset.range M, (-relPolarArg (p m - Q (finRotate n j))
      (p (m + 1) - Q (finRotate n j))) < 4 * Real.pi) :
    ∀ S : Finset ℕ, S ⊆ Finset.range M →
      (∀ m ∈ S, (segment ℝ (p m) (p (m + 1)) ∩ counterclockwiseSideRay Q j).Nonempty) →
      S.card ≤ 2 := by
  intro S hSM hS; set z := Q (finRotate n j); set u := Q (finRotate n j) - Q j
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  let θ : ℕ → ℝ := fun m ↦ -relPolarArg (p m - z) (p (m + 1) - z)
  let Θ : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range m, θ r
  have hθ_mem : ∀ m < M, θ m ∈ Ioo 0 (Real.pi / 2) := fun m hm ↦
    relPolarArg_neg_mem_Ioo (hin m hm) (har m hm)
  have hp_cum := unitC_eq_cum (a := fun m ↦ p m - z) (α := θ) (M := M) fun m hm ↦ by
    rw [unitC_eq_mul_exp_relPolarArg (sub_ne_zero.mpr (hp_ne_z m hm.le))
      (sub_ne_zero.mpr (hp_ne_z (m + 1) hm))]
    congr 2; dsimp [θ]; push_cast; ring
  let γ := -relPolarArg (p 0 - z) u; let φ : ℝ := if 0 ≤ γ then γ else γ + 2 * Real.pi
  have hγ_mem : γ ∈ Ioc (-Real.pi) Real.pi := by
    have h := relPolarArg_mem_Ico (p 0 - z) u; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hφ_mem : φ ∈ Ico 0 (2 * Real.pi) := by
    dsimp [φ]; split_ifs with h0
    exacts [⟨h0, by linarith [hγ_mem.2, Real.pi_pos]⟩, ⟨by linarith [hγ_mem.1], by linarith⟩]
  have hu_exp : unitC u = unitC (p 0 - z) * Complex.exp (↑(-φ) * Complex.I) := by
    rw [unitC_eq_mul_exp_relPolarArg (sub_ne_zero.mpr (hp_ne_z 0 (Nat.zero_le M))) hu_ne]
    congr 1; dsimp [φ]; split_ifs with h0
    · congr 1; dsimp [γ]; push_cast; ring
    · have hexp2 : Complex.exp (↑(-(2 * Real.pi)) * Complex.I) = 1 := by
        rw [show ↑(-(2 * Real.pi)) * Complex.I = -(2 * ↑Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      rw [neg_add, Complex.ofReal_add, add_mul, Complex.exp_add, hexp2, mul_one]
      congr 1; dsimp [γ]; push_cast; ring
  have hhit : ∀ m < M, (segment ℝ (p m) (p (m + 1)) ∩ counterclockwiseSideRay Q j).Nonempty →
      ∃ k : ℤ, k ∈ ({0, 1} : Finset ℤ) ∧
        Θ m ≤ φ + 2 * Real.pi * k ∧ φ + 2 * Real.pi * k < Θ (m + 1) := by
    intro m hm ⟨w, hw_seg, hw_ccw⟩
    obtain ⟨η, ⟨hη0, hη1⟩, hw_vec⟩ := sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hw_ccw)
    have hw_u : w - z = ((1 - η) / η) • u := by
      rw [hw_vec, show Q j - z = -u by dsimp [u, z]; abel, smul_neg, neg_smul, neg_neg]
    have hw_ne_z : w - z ≠ 0 := by
      rw [hw_u]; exact smul_ne_zero (div_pos (sub_pos.mpr hη1) hη0).ne' hu_ne
    have hunit_w : unitC (w - z) = unitC u :=
      hw_u ▸ unitC_smul_pos (div_pos (sub_pos.mpr hη1) hη0)
    have hwn : w ≠ p (m + 1) := fun h ↦ hp_not_end m hm (h ▸ hw_ccw)
    obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := segment_eq_image' ℝ (p m) (p (m + 1)) ▸ hw_seg
    have ht1_lt : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦
      hwn (by dsimp only at htw; rw [← htw, h1, one_smul, add_sub_cancel])
    have hw_sub : w - z = (1 - t) • (p m - z) + t • (p (m + 1) - z) := by
      rw [← htw]; dsimp only; module
    obtain ⟨δ, hδ_lo, hδ_hi, hunit_δ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < θ m ∧
        unitC (w - z) = unitC (p m - z) * Complex.exp (↑(-δ) * Complex.I) := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
      · have hwm : w = p m := by dsimp only at htw; rw [← htw, zero_smul, add_zero]
        exact ⟨0, le_rfl, (hθ_mem m hm).1, by simp [hwm]⟩
      · have a_ne : p m - z ≠ 0 := sub_ne_zero.mpr (hp_ne_z m hm.le)
        have c_ne : p (m + 1) - z ≠ 0 := sub_ne_zero.mpr (hp_ne_z (m + 1) hm)
        have hin1 : 0 < inner ℝ (p m - z) (w - z) := by
          rw [hw_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          exact add_pos (mul_pos (sub_pos.mpr ht1_lt) (sq_pos_of_pos (norm_pos_iff.mpr a_ne)))
            (mul_pos ht0_pos (hin m hm))
        have har1 : areaForm (p m - z) (w - z) < 0 := by
          rw [hw_sub, map_add, map_smul, map_smul, Orientation.areaForm_apply_self, smul_zero,
            zero_add, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht0_pos (har m hm)
        have hin2 : 0 < inner ℝ (w - z) (p (m + 1) - z) := by
          rw [hw_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq]
          exact add_pos (mul_pos (sub_pos.mpr ht1_lt) (hin m hm))
            (mul_pos ht0_pos (sq_pos_of_pos (norm_pos_iff.mpr c_ne)))
        have har2 : areaForm (w - z) (p (m + 1) - z) < 0 := by
          rw [hw_sub, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
            LinearMap.smul_apply, Orientation.areaForm_apply_self, smul_zero, add_zero,
            smul_eq_mul]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ht1_lt) (har m hm)
        have h1 := relPolarArg_neg_mem_Ioo hin1 har1; have h2 := relPolarArg_neg_mem_Ioo hin2 har2
        set δ₁ := -relPolarArg (p m - z) (w - z); set δ₂ := -relPolarArg (w - z) (p (m + 1) - z)
        have heq_exp : Complex.exp (↑(-(δ₁ + δ₂)) * Complex.I) =
            Complex.exp (↑(-θ m) * Complex.I) := by
          have hc := (unitC_eq_mul_exp_relPolarArg hw_ne_z c_ne).trans
            (by rw [unitC_eq_mul_exp_relPolarArg a_ne hw_ne_z, mul_assoc, ← Complex.exp_add])
          simpa only [δ₁, δ₂, θ, neg_add, neg_neg, Complex.ofReal_add, add_mul] using
            (mul_left_cancel₀ (unitC_ne_zero a_ne)
              (hc.symm.trans (unitC_eq_mul_exp_relPolarArg a_ne c_ne)))
        obtain ⟨r, hr⟩ := exists_int_of_exp_neg_eq heq_exp; have hr0 : r = 0 := by
          by_contra hne; have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have hlt : |(δ₁ + δ₂) - θ m| < Real.pi := by
            rw [abs_lt]; constructor <;>
              linarith [h1.1, h1.2, h2.1, h2.2, (hθ_mem m hm).1, (hθ_mem m hm).2]
          rw [hr, abs_mul, abs_of_pos Real.two_pi_pos] at hlt; nlinarith [Real.pi_pos]
        subst hr0; simp only [Int.cast_zero, mul_zero] at hr
        refine ⟨δ₁, h1.1.le, by linarith [h2.1], ?_⟩
        rw [unitC_eq_mul_exp_relPolarArg a_ne hw_ne_z]; congr 2; dsimp [δ₁]; push_cast; ring
    have heq_p0 : Complex.exp (↑(-(Θ m + δ)) * Complex.I) = Complex.exp (↑(-φ) * Complex.I) := by
      have hc := (hp_cum m hm.le ▸ hunit_δ).symm.trans (hunit_w.trans hu_exp)
      rw [mul_assoc, ← Complex.exp_add] at hc; have hcanc :=
        mul_left_cancel₀ (unitC_ne_zero (sub_ne_zero.mpr (hp_ne_z 0 (Nat.zero_le M)))) hc
      rw [← hcanc]; congr 1; dsimp [Θ]; push_cast; ring
    obtain ⟨k, hk⟩ := exists_int_of_exp_neg_eq heq_p0
    have hsum_pos : 0 ≤ Θ m := Finset.sum_nonneg fun s hs ↦
      (hθ_mem s (lt_of_lt_of_le (Finset.mem_range.mp hs) hm.le)).1.le
    have hsum_mono : Θ (m + 1) ≤ Θ M := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hm) fun s hs _ ↦ (hθ_mem s (Finset.mem_range.mp hs)).1.le
    have hsucc : Θ (m + 1) = Θ m + θ m := Finset.sum_range_succ _ m
    have hk_range : k ∈ ({0, 1} : Finset ℤ) := by
      have h1 : (-1 : ℤ) < k := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hφ_mem.2] : (-1 : ℝ) < k)
      have h2 : k < (2 : ℤ) := by
        exact_mod_cast (by nlinarith [Real.pi_pos, hφ_mem.1] : (k : ℝ) < 2)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact ⟨k, hk_range, by linarith, by linarith⟩
  classical
  let kFn : ℕ → ℤ := fun m ↦
    if hm : m ∈ S then (hhit m (Finset.mem_range.mp (hSM hm)) (hS m hm)).choose else 0
  have hΘ_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ M → Θ m₁ ≤ Θ m₂ := fun m₁ m₂ h12 h2 ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12)
      fun s hs _ ↦ (hθ_mem s (lt_of_lt_of_le (Finset.mem_range.mp hs) h2)).1.le
  have hk_spec : ∀ m ∈ S, kFn m ∈ ({0, 1} : Finset ℤ) ∧
      Θ m ≤ φ + 2 * Real.pi * kFn m ∧ φ + 2 * Real.pi * kFn m < Θ (m + 1) := fun m hm ↦ by
    simpa [kFn, hm] using (hhit m (Finset.mem_range.mp (hSM hm)) (hS m hm)).choose_spec
  calc S.card ≤ ({0, 1} : Finset ℤ).card := Finset.card_le_card_of_injOn kFn
        (fun m hm ↦ Finset.mem_coe.mpr (hk_spec m hm).1) fun m₁ hm₁ m₂ hm₂ heq ↦ by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
          · have h1 := (hk_spec m₁ hm₁).2.2; have h2 := (hk_spec m₂ hm₂).2.1; rw [heq] at h1
            linarith [hΘ_mono (m₁ + 1) m₂ hlt (Finset.mem_range.mp (hSM hm₂)).le]
          · have h1 := (hk_spec m₂ hm₂).2.2; have h2 := (hk_spec m₁ hm₁).2.1; rw [← heq] at h1
            linarith [hΘ_mono (m₂ + 1) m₁ hlt (Finset.mem_range.mp (hSM hm₁)).le]
    _ = 2 := by decide
private lemma card_parity_ray_crossings_le_two {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {x : Plane} {N : ℕ} (hN : 0 < N)
    (hns : ∀ k ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x))
    (hnorm : ∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖)
    (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m)
    (b : Bool) (j : Fin n) (S : Finset ℕ) (hSN : S ⊆ Finset.range N)
    (hS : ∀ m ∈ S, (segment ℝ ((outerLengthBilliard (Q.hull ℝ))^[2 * m + if b then 1 else 0] x)
      ((outerLengthBilliard (Q.hull ℝ))^[2 * (m + 1) + if b then 1 else 0] x) ∩
      counterclockwiseSideRay Q j).Nonempty) : S.card ≤ 2 := by
  let T := outerLengthBilliard (Q.hull ℝ); let off := if b then 1 else 0
  let p0 : ℕ → Plane := fun m ↦ T^[2 * m] x; let pb : ℕ → Plane := fun m ↦ T^[2 * m + off] x
  let a : ℕ → Plane := fun m ↦ if b then -pb m else p0 m
  let z := Q (finRotate n j); have hz : z ∈ Q.hull ℝ := Q.apply_mem_hull ℝ _
  have hd_pos := diam_hull_pos hQ; have hz_norm : ‖z‖ ≤ Metric.diam (Q.hull ℝ) := by
    simpa [dist_zero_right] using Metric.dist_le_diam_of_mem Q.isBounded_hull hz h0
  have hstep_base (q : ℕ) (hq : q + 1 ≤ 2 * N) (w : Plane) (hw : w ∈ Q.hull ℝ) :
      0 < inner ℝ (T^[q] x - w) (T^[q + 2] x - w) ∧
        areaForm (T^[q] x - w) (T^[q + 2] x - w) < 0 := by
    have hq2 : T^[q + 2] x = T (T (T^[q] x)) := by
      rw [show q + 2 = (q + 1) + 1 by omega, Function.iterate_succ_apply' T (q + 1),
        Function.iterate_succ_apply' T q]
    have hns1 : IsOneStepNonsingular (Q.hull ℝ) (T (T^[q] x)) := by
      dsimp only [T]; rw [← Function.iterate_succ_apply' (outerLengthBilliard (Q.hull ℝ)) q]
      exact hns (q + 1) hq
    rw [hq2]; exact ⟨inner_step_two_pos hQ h0 (hns q (by omega)) hns1 (hnorm q (by omega)) hw,
      areaForm_step_two_neg hQ h0 (hns q (by omega)) hns1 (hnorm q (by omega)) hw⟩
  have hstep_neg (q : ℕ) (hq : q + 1 ≤ 2 * N) (w : Plane) (hw : w ∈ Q.hull ℝ) :
      0 < inner ℝ (-(T^[q] x - w)) (-(T^[q + 2] x - w)) ∧
        areaForm (-(T^[q] x - w)) (-(T^[q + 2] x - w)) < 0 := by
    rw [inner_neg_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]; exact hstep_base q hq w hw
  have ha_step : ∀ m < N, 0 < inner ℝ (a m) (a (m + 1)) ∧ areaForm (a m) (a (m + 1)) < 0 := by
    intro m hm; cases b
    · simpa [a, p0, mul_add] using hstep_base (2 * m) (by omega) 0 h0
    · simpa [a, pb, off, mul_add, add_assoc] using hstep_neg (2 * m + 1) (by omega) 0 h0
  have ha_sweep : ∑ m ∈ Finset.range N, (-relPolarArg (a m) (a (m + 1))) < 17 * Real.pi / 6 := by
    have heven := even_sweep_lt_five_pi_div_two hQ h0 hN hns hnorm hwrap; cases b
    · simpa [a, p0] using heven.trans (by linarith [Real.pi_pos])
    · have h1 := sweep_shift_bound (a := p0) (b := a) N
        (fun m hm ↦ by simpa [p0, mul_add] using hstep_base (2 * m) (by omega) 0 h0) ha_step
        fun m hm ↦ by
          change 2 * ‖-T^[2 * m + 1] x - T^[2 * m] x‖ < ‖T^[2 * m] x‖
          rw [show -T^[2 * m + 1] x - T^[2 * m] x = -(T^[2 * m] x + T (T^[2 * m] x)) by
            rw [Function.iterate_succ_apply' T (2 * m)]; abel, norm_neg]
          linarith [two_step_antipodal_bound hQ h0 (hns (2 * m) (by omega)),
            hnorm (2 * m) (by omega)]
      simpa [a, p0] using h1.trans (by linarith [Real.pi_pos])
  have ha_norm : ∀ m ≤ N, 5 * Metric.diam (Q.hull ℝ) ≤ ‖a m‖ := fun m hm ↦ by
    cases b
    · simpa [a, p0] using (hnorm (2 * m) (by omega)).trans' (by linarith)
    · have hanti : ‖p0 m + pb m‖ ≤ 3 * Metric.diam (Q.hull ℝ) := by
        change ‖T^[2 * m] x + T^[2 * m + 1] x‖ ≤ 3 * Metric.diam (Q.hull ℝ)
        rw [Function.iterate_succ_apply' T (2 * m)]
        exact two_step_antipodal_bound hQ h0 (hns (2 * m) (by omega))
      have h1 : ‖p0 m‖ ≤ ‖pb m‖ + ‖p0 m + pb m‖ := by
        simpa [add_sub_cancel_right, add_comm] using norm_sub_le (p0 m + pb m) (pb m)
      simpa [a, norm_neg] using
        show 5 * Metric.diam (Q.hull ℝ) ≤ ‖pb m‖ by linarith [hnorm (2 * m) (by omega)]
  let bseq : ℕ → Plane := fun m ↦ if b then -(pb m - z) else pb m - z
  have hbz_sweep : ∑ m ∈ Finset.range N, (-relPolarArg (bseq m) (bseq (m + 1))) <
      ∑ m ∈ Finset.range N, (-relPolarArg (a m) (a (m + 1))) + Real.pi / 3 := by
    refine sweep_shift_bound N ha_step (fun m hm ↦ ?_) fun m hm ↦ ?_
    · cases b
      · simpa [bseq, pb, off, mul_add] using hstep_base (2 * m) (by omega) z hz
      · simpa [bseq, pb, off, mul_add, add_assoc] using hstep_neg (2 * m + 1) (by omega) z hz
    · cases b <;> [rw [show bseq m - a m = -z by dsimp [bseq, a, pb, p0, off]; abel];
        rw [show bseq m - a m = z by dsimp [bseq, a]; abel]] <;>
        [rw [norm_neg]; skip] <;> linarith [ha_norm m hm]
  have hsweep_z :
      ∑ m ∈ Finset.range N, (-relPolarArg (pb m - z) (pb (m + 1) - z)) < 4 * Real.pi := by
    have hsum : ∑ m ∈ Finset.range N, (-relPolarArg (pb m - z) (pb (m + 1) - z)) =
        ∑ m ∈ Finset.range N, (-relPolarArg (bseq m) (bseq (m + 1))) :=
      Finset.sum_congr rfl fun m _ ↦ by
        cases b
        · rfl
        · simp only [bseq, ↓reduceIte, relPolarArg_def, inner_neg_neg, map_neg,
            LinearMap.neg_apply, neg_neg]
    linarith [Real.pi_pos]
  have hoff : off ≤ 1 := by cases b <;> simp [off]
  exact card_segment_inter_ccw_le_two hQ j
    (fun m hm h0' ↦ by
      have hnm : ‖pb m‖ = ‖a m‖ := by cases b <;> simp [a, pb, p0, off, norm_neg]
      rw [h0'] at hnm; linarith [ha_norm m hm])
    (fun m hm ↦ by
      have hsucc : pb (m + 1) = T (T^[2 * m + off + 1] x) := by
        change T^[2 * (m + 1) + off] x = T (T^[2 * m + off + 1] x)
        rw [show 2 * (m + 1) + off = (2 * m + off + 1) + 1 by omega, Function.iterate_succ_apply']
      rw [hsucc]; exact notMem_counterclockwiseSideRay_outerLengthBilliard hQ
        (hns (2 * m + off + 1) (by omega)) j)
    (fun m hm ↦ by
      dsimp [pb]; rw [show 2 * (m + 1) + off = (2 * m + off) + 2 by omega]
      exact (hstep_base (2 * m + off) (by omega) z hz).1)
    (fun m hm ↦ by
      dsimp [pb]; rw [show 2 * (m + 1) + off = (2 * m + off) + 2 by omega]
      exact (hstep_base (2 * m + off) (by omega) z hz).2)
    hsweep_z S hSN hS

section CountBounds
variable {n : ℕ} [NeZero n] {Q : Polygon Plane n}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
  {x : Plane} {N : ℕ}
  (hns : ∀ k ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x))
  (hnorm : ∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖)
  (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m)
include hQ h0 hns hnorm hwrap
private lemma card_isUnsteady_parity_le_two_mul (b : Bool) : {m : ℕ | m < N ∧
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m + if b then 1 else 0] x)}.ncard ≤
    2 * n := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  let off := if b then 1 else 0; have hoff : off ≤ 1 := by cases b <;> simp [off]
  let S := (Finset.range N).filter fun m ↦
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m + off] x)
  rw [show {m : ℕ | m < N ∧
      IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m + if b then 1 else 0] x)} = S by
    ext m; simp [S, off], Set.ncard_coe_finset]
  let F : Fin n → Finset ℕ := fun j ↦ S.filter fun m ↦
    (segment ℝ ((outerLengthBilliard (Q.hull ℝ))^[2 * m + off] x)
      ((outerLengthBilliard (Q.hull ℝ))^[2 * (m + 1) + off] x) ∩
      counterclockwiseSideRay Q j).Nonempty
  have hsub : S ⊆ Finset.univ.biUnion F := fun m hm ↦ by
    obtain ⟨hmr, hmu⟩ := Finset.mem_filter.mp hm; have hmN := Finset.mem_range.mp hmr
    have hns1 : IsOneStepNonsingular (Q.hull ℝ)
        (outerLengthBilliard (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[2 * m + off] x)) := by
      rw [← Function.iterate_succ_apply' (outerLengthBilliard (Q.hull ℝ))]
      exact hns (2 * m + off + 1) (by omega)
    obtain ⟨j, hj⟩ := isUnsteady_imp_segment_inter_ccw hQ h0 (hns (2 * m + off) (by omega)) hns1
      (hnorm (2 * m + off) (by omega)) hmu
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    rwa [show 2 * (m + 1) + off = ((2 * m + off) + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
  calc S.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin n, (F j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, 2 := Finset.sum_le_sum fun j _ ↦
        card_parity_ray_crossings_le_two hQ h0 hN hns hnorm hwrap b j (F j)
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          fun m hm ↦ by simpa [F, off] using (Finset.mem_filter.mp hm).2
    _ = 2 * n := by simp [mul_comm]
/-- Repaired Corollary 3.7 (even unsteady count, `cor:unsteady_count`). -/
theorem card_isUnsteady_even_le_two_mul : {m : ℕ | m < N ∧
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m] x)}.ncard ≤ 2 * n := by
  simpa using card_isUnsteady_parity_le_two_mul hQ h0 hns hnorm hwrap false
/-- Repaired Corollary 3.7 (odd unsteady count, `cor:unsteady_count`). -/
theorem card_isUnsteady_odd_le_two_mul : {m : ℕ | m < N ∧
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m + 1] x)}.ncard ≤ 2 * n :=
  card_isUnsteady_parity_le_two_mul hQ h0 hns hnorm hwrap true
/-- Repaired Corollary 3.7 (`cor:unsteady_count`): ≤ `4 * n` unsteady indices in `0..2N-1`. -/
theorem card_isUnsteady_le_four_mul : {i : ℕ | i < 2 * N ∧
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)}.ncard ≤ 4 * n := by
  let E := {m : ℕ | m < N ∧ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m] x)}
  let O := {m : ℕ | m < N ∧ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[2 * m + 1] x)}
  have hE_fin : E.Finite := (Set.finite_lt_nat N).subset fun _ h ↦ h.1
  have hO_fin : O.Finite := (Set.finite_lt_nat N).subset fun _ h ↦ h.1
  have hsub : {i : ℕ | i < 2 * N ∧ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)} ⊆
      (2 * ·) '' E ∪ (fun m ↦ 2 * m + 1) '' O := fun i ⟨hiN, hiu⟩ ↦ by
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    exacts [Or.inl ⟨m, ⟨by omega, hiu⟩, rfl⟩, Or.inr ⟨m, ⟨by omega, hiu⟩, rfl⟩]
  calc _ ≤ ((2 * ·) '' E ∪ (fun m ↦ 2 * m + 1) '' O).ncard :=
        Set.ncard_le_ncard hsub ((hE_fin.image _).union (hO_fin.image _))
    _ ≤ ((2 * ·) '' E).ncard + ((fun m ↦ 2 * m + 1) '' O).ncard := Set.ncard_union_le _ _
    _ ≤ E.ncard + O.ncard := add_le_add (Set.ncard_image_le hE_fin) (Set.ncard_image_le hO_fin)
    _ ≤ 2 * n + 2 * n := add_le_add (card_isUnsteady_even_le_two_mul hQ h0 hns hnorm hwrap)
        (card_isUnsteady_odd_le_two_mul hQ h0 hns hnorm hwrap)
    _ = 4 * n := by omega
end CountBounds
/-- Starting indices of maximal contiguous steady runs in `[0, L)`. -/
def steadyRunStarts {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) (L : ℕ) : Set ℕ :=
  {i : ℕ | i < L ∧ IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x) ∧
    (i = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i - 1] x))}
/-- Definitional expansion of `steadyRunStarts`. -/
theorem steadyRunStarts_def {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) (L : ℕ) :
    steadyRunStarts Q x L = {i : ℕ | i < L ∧ IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x) ∧
      (i = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i - 1] x))} := by rfl
/-- Membership characterization of `steadyRunStarts`. -/
@[simp] theorem mem_steadyRunStarts_iff {n : ℕ} [NeZero n]
    {Q : Polygon Plane n} {x : Plane} {L i : ℕ} :
    i ∈ steadyRunStarts Q x L ↔ i < L ∧ IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x) ∧
      (i = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i - 1] x)) := by
  rw [steadyRunStarts_def]; rfl
/-- Predicate that `[a, b)` is a maximal contiguous steady run in `[0, L)`. -/
def IsMaximalSteadyRun {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) (L a b : ℕ) : Prop :=
  a < b ∧ b ≤ L ∧ (∀ i ∈ Ico a b, IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)) ∧
    (a = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[a - 1] x)) ∧
    (b = L ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[b] x))
/-- Definitional expansion of `IsMaximalSteadyRun`. -/
theorem isMaximalSteadyRun_def {n : ℕ} [NeZero n] (Q : Polygon Plane n) (x : Plane) (L a b : ℕ) :
    IsMaximalSteadyRun Q x L a b = (a < b ∧ b ≤ L ∧
      (∀ i ∈ Ico a b, IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)) ∧
      (a = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[a - 1] x)) ∧
      (b = L ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[b] x))) := by rfl
/-- Characterization of `IsMaximalSteadyRun`. -/
@[simp] theorem isMaximalSteadyRun_iff {n : ℕ} [NeZero n]
    {Q : Polygon Plane n} {x : Plane} {L a b : ℕ} :
    IsMaximalSteadyRun Q x L a b ↔ (a < b ∧ b ≤ L ∧
      (∀ i ∈ Ico a b, IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)) ∧
      (a = 0 ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[a - 1] x)) ∧
      (b = L ∨ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[b] x))) := by
  rw [isMaximalSteadyRun_def]
section RunAndJumpBounds
variable {n : ℕ} [NeZero n] {Q : Polygon Plane n}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
  {x : Plane} {N : ℕ}
  (hns : ∀ k ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x))
  (hnorm : ∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖)
  (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m)
include hQ h0 hns hnorm hwrap
/-- Repaired Corollary 3.7 (steady runs, `cor:unsteady_count`): at most `4 * n + 1` run starts. -/
theorem card_steadyRunStarts_le_four_mul_add_one :
    (steadyRunStarts Q x (2 * N)).ncard ≤ 4 * n + 1 := by
  let U := {j : ℕ | j < 2 * N ∧ IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[j] x)}
  have hU_fin : U.Finite := (Set.finite_lt_nat (2 * N)).subset fun _ h ↦ h.1
  have hsub : steadyRunStarts Q x (2 * N) ⊆ insert 0 ((· + 1) '' U) := by
    intro i hi; rcases mem_steadyRunStarts_iff.mp hi with ⟨hiN, his, rfl | hprev⟩
    · exact Set.mem_insert 0 _
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero fun hi0 ↦ by
        subst hi0; exact absurd his (not_isSteady_iff_isUnsteady.mpr (by simpa using hprev))
      exact Set.mem_insert_of_mem _ ⟨i - 1, ⟨by omega, hprev⟩, Nat.sub_add_cancel hi_pos⟩
  calc (steadyRunStarts Q x (2 * N)).ncard
      ≤ (insert 0 ((· + 1) '' U)).ncard := Set.ncard_le_ncard hsub ((hU_fin.image _).insert 0)
    _ ≤ ((· + 1) '' U).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ U.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le hU_fin) 1
    _ ≤ 4 * n + 1 := Nat.add_le_add_right (card_isUnsteady_le_four_mul hQ h0 hns hnorm hwrap) 1
/-- Any finite set of distinct maximal steady runs in `[0, 2 * N)` has card `≤ 4 * n + 1`. -/
theorem card_maximalSteadyRuns_le_four_mul_add_one
    {R : Finset (ℕ × ℕ)} (hR : ∀ r ∈ R, IsMaximalSteadyRun Q x (2 * N) r.1 r.2) :
    R.card ≤ 4 * n + 1 := by
  have hinj : ∀ r₁ ∈ (R : Set (ℕ × ℕ)), ∀ r₂ ∈ (R : Set (ℕ × ℕ)), r₁.1 = r₂.1 → r₁ = r₂ := by
    rintro ⟨a₁, b₁⟩ hr₁ ⟨a₂, b₂⟩ hr₂ ha; dsimp only at ha; subst ha
    obtain ⟨h1a, _, h1s, -, h1e⟩ := hR (a₁, b₁) hr₁
    obtain ⟨h2a, _, h2s, -, h2e⟩ := hR (a₁, b₂) hr₂
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exfalso; rcases h1e with rfl | hu; · omega
      · exact absurd (h2s b₁ ⟨h1a.le, hlt⟩) (not_isSteady_iff_isUnsteady.mpr hu)
    · rfl
    · exfalso; rcases h2e with rfl | hu; · omega
      · exact absurd (h1s b₂ ⟨h2a.le, hgt⟩) (not_isSteady_iff_isUnsteady.mpr hu)
  have hS_fin : (steadyRunStarts Q x (2 * N)).Finite :=
    (Set.finite_lt_nat (2 * N)).subset fun _ h ↦ h.1
  rw [← Set.ncard_coe_finset R]; exact (Set.ncard_le_ncard_of_injOn Prod.fst (fun r hr ↦ by
    obtain ⟨ha, hb, hs, hpre, -⟩ := hR r hr
    exact mem_steadyRunStarts_iff.mpr ⟨lt_of_lt_of_le ha hb, hs r.1 ⟨le_rfl, ha⟩, hpre⟩)
    hinj hS_fin).trans (card_steadyRunStarts_le_four_mul_add_one hQ h0 hns hnorm hwrap)
end RunAndJumpBounds
private lemma single_step_dist_le_sum_crossed_edges {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
    {p : Plane} (hp : IsOneStepNonsingular (Q.hull ℝ) p)
    (hp1 : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) p))
    (hp_norm : 8 * Metric.diam (Q.hull ℝ) ≤ ‖p‖) :
    let y := outerLengthBilliard (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) p)
    dist (Q (leftVertex Q p)) (Q (leftVertex Q y)) ≤
      ∑ j : Fin n, @ite _ ((segment ℝ p y ∩ counterclockwiseSideRay Q j).Nonempty)
        (Classical.propDecidable _) (Q.edgeLength j) 0 := by classical
  intro y; have hdisj := segment_step_two_disjoint_hull hQ h0 hp hp1 hp_norm
  have hy_not_ccw := notMem_counterclockwiseSideRay_outerLengthBilliard hQ hp1
  let s : ℝ → Plane := AffineMap.lineMap p y; let crossed : ℝ → Finset (Fin n) := fun t₀ ↦
    Finset.univ.filter fun r : Fin n ↦ ∃ t ∈ Ico t₀ 1, s t ∈ counterclockwiseSideRay Q r
  have hs_out : ∀ t ∈ Icc (0 : ℝ) 1, s t ∉ Q.hull ℝ := fun t ht ↦
    Set.disjoint_left.mp hdisj (mem_segment_iff_wbtw.mpr ⟨t, ht, rfl⟩)
  have hs1 : s 1 = y := AffineMap.lineMap_apply_one p y
  have hstep : ∀ m : ℕ, ∀ t₀ ∈ Ico (0 : ℝ) 1, (crossed t₀).card ≤ m →
      dist (Q (leftVertex Q (s t₀))) (Q (leftVertex Q y)) ≤ ∑ r ∈ crossed t₀, Q.edgeLength r := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t₀ ht₀ hm; by_cases heq : leftVertex Q (s t₀) = leftVertex Q y
      · rw [heq, dist_self]; exact Finset.sum_nonneg fun r _ ↦ Q.edgeLength_nonneg r
      · set k := leftVertex Q (s t₀); set j := (finRotate n).symm k
        have hj_rot : finRotate n j = k := Equiv.apply_symm_apply _ k
        have hk_w := mem_leftVertexWedge_iff.mp
          ((leftVertex_eq_iff_mem_leftVertexWedge hQ (hs_out t₀ ⟨ht₀.1, ht₀.2.le⟩)).mp rfl)
        have hy_nw : y ∉ leftVertexWedge Q k := fun hmem ↦ by
          have h := (leftVertex_eq_iff_mem_leftVertexWedge hQ
            (hs_out 1 ⟨zero_le_one, le_rfl⟩)).mpr (hs1.symm ▸ hmem)
          rw [hs1] at h; exact heq h.symm
        have hneg : areaForm (s t₀ - Q k) (y - Q k) < 0 := by
          have h0_neg := areaForm_step_two_neg hQ h0 hp hp1 hp_norm (Q.apply_mem_hull ℝ k)
          rw [lineMap_sub_vertex, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
            map_smul, LinearMap.smul_apply, Orientation.areaForm_apply_self, smul_zero, add_zero,
            smul_eq_mul]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ht₀.2) h0_neg
        obtain ⟨u, ⟨hu0, hu1⟩, hccw⟩ := ray_crossing_of_wedge_exit hQ hneg hk_w.1 hk_w.2 hy_nw
        let t₁ := t₀ + u * (1 - t₀); have ht₁_mem : t₁ ∈ Ico t₀ 1 :=
          ⟨by nlinarith [sub_nonneg.mpr ht₀.2.le], by dsimp [t₁]; nlinarith [ht₀.2]⟩
        have hst₁_ccw : s t₁ ∈ counterclockwiseSideRay Q j := by
          dsimp only [s, t₁]; rw [← lineMap_lineMap p y t₀ u]; exact hccw
        have hj_mem : j ∈ crossed t₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₁, ht₁_mem, hst₁_ccw⟩
        have hAk_y : areaForm (Q k - Q j) (y - Q k) < 0 := by
          by_contra hge; push Not at hge; rw [mem_leftVertexWedge_iff] at hy_nw; push Not at hy_nw
          have hc := cramer_vertex_coord_eq Q k (s t₀ - Q k) (y - Q k)
          have huv := areaForm_prev_next_pos hQ k; have hb1 := hy_nw hge
          nlinarith [hk_w.1, hk_w.2]
        have hBj_y : areaForm (Q k - Q j) (y - Q j) < 0 := by
          rwa [show y - Q j = (y - Q k) + (Q k - Q j) by abel, map_add,
            Orientation.areaForm_apply_self, add_zero]
        by_cases hAj_y : 0 ≤ areaForm (Q j - Q ((finRotate n).symm j)) (y - Q j)
        · have hly_j : leftVertex Q y = j := by
            have h := (leftVertex_eq_iff_mem_leftVertexWedge hQ
              (hs_out 1 ⟨zero_le_one, le_rfl⟩)).mpr
              (hs1.symm ▸ mem_leftVertexWedge_iff.mpr ⟨hAj_y, hj_rot ▸ hBj_y⟩)
            rwa [hs1] at h
          rw [hly_j, dist_comm, ← hj_rot, ← Polygon.edgeLength_def]
          exact Finset.single_le_sum (fun r _ ↦ Q.edgeLength_nonneg r) hj_mem
        · push Not at hAj_y; obtain ⟨θ, ⟨hθ0, _⟩, hvec⟩ :=
            sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hst₁_ccw)
          rw [hj_rot] at hvec; have hst₁_sub : s t₁ - Q j = (1 / θ) • (Q k - Q j) := by
            rw [← sub_add_cancel (s t₁) (Q k), add_sub_assoc, hvec,
              show Q j - Q k = -(Q k - Q j) by abel, smul_neg, neg_smul, neg_neg]
            ext i; simp [smul_eq_mul]; field_simp [hθ0.ne']; ring
          have ha_t1 : 0 < areaForm (Q j - Q ((finRotate n).symm j)) (s t₁ - Q j) := by
            rw [hst₁_sub, map_smul, smul_eq_mul]
            exact mul_pos (div_pos one_pos hθ0) (hj_rot ▸ areaForm_prev_next_pos hQ j)
          set a₀ := areaForm (Q j - Q ((finRotate n).symm j)) (s t₁ - Q j)
          set a₁ := areaForm (Q j - Q ((finRotate n).symm j)) (y - Q j)
          have hden : 0 < a₀ - a₁ := by linarith
          set v := a₀ / (a₀ - a₁)
          have hv_mem : v ∈ Ioo 0 1 := ⟨div_pos ha_t1 hden, (div_lt_one hden).mpr (by linarith)⟩
          let t₂ := t₁ + v * (1 - t₁)
          have ht₂_lt1 : t₂ < 1 := by dsimp [t₂]; nlinarith [ht₁_mem.2, hv_mem.2]
          have ht₁_lt_t₂ : t₁ < t₂ := by dsimp [t₂]; nlinarith [ht₁_mem.2, hv_mem.1]
          have hs₂_eq : AffineMap.lineMap (s t₁) y v = s t₂ := lineMap_lineMap p y t₁ v
          have hAj_2 : areaForm (Q j - Q ((finRotate n).symm j)) (s t₂ - Q j) = 0 := by
            rw [← hs₂_eq, areaForm_lineMap]; change (1 - v) * a₀ + v * a₁ = 0
            dsimp [v]; field_simp [hden.ne']; ring
          have hBj_2 : areaForm (Q (finRotate n j) - Q j) (s t₂ - Q j) < 0 := by
            rw [hj_rot, ← hs₂_eq, areaForm_lineMap, hst₁_sub, map_smul,
              Orientation.areaForm_apply_self, smul_zero, mul_zero, zero_add]
            exact mul_neg_of_pos_of_neg hv_mem.1 hBj_y
          have hl2 : leftVertex Q (s t₂) = j := (leftVertex_eq_iff_mem_leftVertexWedge hQ
            (hs_out t₂ ⟨by linarith [ht₀.1, ht₁_mem.1], ht₂_lt1.le⟩)).mpr
            (mem_leftVertexWedge_iff.mpr ⟨hAj_2.symm.le, hBj_2⟩)
          have hsub_cr : crossed t₂ ⊆ (crossed t₀).erase j := fun r hr ↦ by
            obtain ⟨-, t', ht', hccw'⟩ := Finset.mem_filter.mp hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              t', ⟨by linarith [ht₁_mem.1, ht₁_lt_t₂, ht'.1], ht'.2⟩, hccw'⟩⟩
            intro hrj; subst hrj
            obtain ⟨θ', -, hvec'⟩ := sbtw_sub_eq_smul (mem_counterclockwiseSideRay_iff.mp hccw')
            rw [hj_rot] at hvec'; have hcol : areaForm (s t₁ - Q k) (s t' - Q k) = 0 := by
              have h1 : s t₁ - Q k = ((1 - θ) / θ) • (Q k - Q j) := by
                rw [hvec, show Q j - Q k = -(Q k - Q j) by abel, smul_neg, neg_smul, neg_neg]
              have h2 : s t' - Q k = ((1 - θ') / θ') • (Q k - Q j) := by
                rw [hvec', show Q j - Q k = -(Q k - Q j) by abel, smul_neg, neg_smul, neg_neg]
              simp only [h1, h2, map_smul, LinearMap.smul_apply, Orientation.areaForm_apply_self,
                smul_zero]
            have hneg' : areaForm (s t₁ - Q k) (s t' - Q k) < 0 := by
              have h0_neg := areaForm_step_two_neg hQ h0 hp hp1 hp_norm (Q.apply_mem_hull ℝ k)
              rw [lineMap_sub_vertex p y (Q k) t₁, lineMap_sub_vertex p y (Q k) t']
              simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
                Orientation.areaForm_apply_self, smul_eq_mul,
                stdPlaneOrientation.areaForm_swap (y - Q k) (p - Q k)]
              nlinarith [show t₁ < t' by linarith [ht₁_lt_t₂, ht'.1]]
            linarith
          have hcard_lt : (crossed t₂).card < m := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub_cr.trans (Finset.erase_subset _ _),
                fun heq' ↦ (Finset.mem_erase.mp (hsub_cr (heq' ▸ hj_mem))).1 rfl⟩); omega
          have hih := ih (crossed t₂).card hcard_lt t₂
            ⟨by linarith [ht₀.1, ht₁_mem.1], ht₂_lt1⟩ le_rfl; rw [hl2] at hih
          have hkj_len : dist (Q k) (Q j) = Q.edgeLength j := by
            rw [dist_comm, ← hj_rot, Polygon.edgeLength_def]
          linarith [dist_triangle (Q k) (Q j) (Q (leftVertex Q y)),
            Finset.sum_le_sum_of_subset_of_nonneg hsub_cr (fun r _ _ ↦ Q.edgeLength_nonneg r),
            Finset.add_sum_erase (crossed t₀) Q.edgeLength hj_mem]
  have h0_cr := hstep (crossed 0).card 0 ⟨le_rfl, zero_lt_one⟩ le_rfl
  rw [show s 0 = p from AffineMap.lineMap_apply_zero p y] at h0_cr
  have hfilt : crossed 0 = Finset.univ.filter fun r : Fin n ↦
      (segment ℝ p y ∩ counterclockwiseSideRay Q r).Nonempty := by
    ext r; simp only [crossed, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨t, ht, hccw⟩ ↦ ⟨s t, mem_segment_iff_wbtw.mpr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, hccw⟩,
      fun ⟨w, hw_seg, hccw⟩ ↦ ?_⟩
    obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := mem_segment_iff_wbtw.mp hw_seg
    exact ⟨t, ⟨ht0, lt_of_le_of_ne ht1 fun h1 ↦ hy_not_ccw r
      (by rwa [← htw, h1, AffineMap.lineMap_apply_one] at hccw)⟩, by dsimp [s]; rwa [htw]⟩
  rwa [hfilt, Finset.sum_filter] at h0_cr
section JumpBounds
variable {n : ℕ} [NeZero n] {Q : Polygon Plane n}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (h0 : (0 : Plane) ∈ Q.hull ℝ)
  {x : Plane} {N : ℕ}
  (hns : ∀ k ≤ 2 * N, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x))
  (hnorm : ∀ k ≤ 2 * N, 8 * Metric.diam (Q.hull ℝ) ≤ ‖(outerLengthBilliard (Q.hull ℝ))^[k] x‖)
  (hwrap : ∀ m : ℕ, 0 < m → m < N → ¬ WrapsAroundAt (Q.hull ℝ) x m)
include hQ h0 hns hnorm hwrap
/-- Repaired Theorem 2 jump bound over `0..2N-1`:
`∑ i ∈ Finset.range (2 * N), dist (Q l_i) (Q r_{i+1}) ≤ 4 * Q.perimeter`. -/
theorem sum_range_dist_left_right_le_four_mul_perimeter :
    (∑ i ∈ Finset.range (2 * N),
      dist (Q (leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)))
        (Q (rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[i + 1] x)))) ≤ 4 * Q.perimeter := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp [Polygon.perimeter_nonneg]
  let T := outerLengthBilliard (Q.hull ℝ); have hstep_bound : ∀ i < 2 * N,
      dist (Q (leftVertex Q (T^[i] x))) (Q (rightVertex Q (T^[i + 1] x))) ≤
        ∑ j : Fin n, if (segment ℝ (T^[i] x) (T^[i + 2] x) ∩ counterclockwiseSideRay Q j).Nonempty
          then Q.edgeLength j else 0 := fun i hi ↦ by
    have hr_eq : rightVertex Q (T^[i + 1] x) = leftVertex Q (T^[i + 2] x) := by
      rw [show i + 2 = (i + 1) + 1 by omega, Function.iterate_succ_apply' T (i + 1)]
      exact (leftVertex_outerLengthBilliard hQ (hns (i + 1) (by omega))).symm
    have hi2 : T^[i + 2] x = T (T (T^[i] x)) := by
      rw [show i + 2 = (i + 1) + 1 by omega, Function.iterate_succ_apply' T (i + 1),
        Function.iterate_succ_apply' T i]
    have hns1 : IsOneStepNonsingular (Q.hull ℝ) (T (T^[i] x)) := by
      dsimp only [T]; rw [← Function.iterate_succ_apply' (outerLengthBilliard (Q.hull ℝ)) i]
      exact hns (i + 1) (by omega)
    rw [hr_eq, hi2]; simpa only [Function.iterate_succ_apply' T i] using
      single_step_dist_le_sum_crossed_edges hQ h0 (hns i (by omega)) hns1 (hnorm i (by omega))
  have hsplit : ∀ (M : ℕ) (f : ℕ → ℝ), ∑ i ∈ Finset.range (2 * M), f i =
      (∑ m ∈ Finset.range M, f (2 * m)) + ∑ m ∈ Finset.range M, f (2 * m + 1) := fun M f ↦ by
    induction M with | zero => simp | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hpar (b : Bool) : (∑ m ∈ Finset.range N,
      dist (Q (leftVertex Q (T^[2 * m + if b then 1 else 0] x)))
        (Q (rightVertex Q (T^[2 * m + (if b then 1 else 0) + 1] x)))) ≤ 2 * Q.perimeter := by
    let off := if b then 1 else 0; have h2 : ∀ m, 2 * (m + 1) + off = (2 * m + off) + 2 :=
      fun m ↦ by omega
    calc _ ≤ ∑ m ∈ Finset.range N, ∑ j : Fin n,
            if (segment ℝ (T^[2 * m + off] x) (T^[2 * (m + 1) + off] x) ∩
              counterclockwiseSideRay Q j).Nonempty then Q.edgeLength j else 0 :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [h2 m]; exact hstep_bound (2 * m + off)
                (by have := Finset.mem_range.mp hm; cases b <;> dsimp [off] <;> omega)
      _ = ∑ j : Fin n, (((Finset.range N).filter fun m ↦
            (segment ℝ (T^[2 * m + off] x) (T^[2 * (m + 1) + off] x) ∩
              counterclockwiseSideRay Q j).Nonempty).card : ℝ) * Q.edgeLength j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite]
      _ ≤ ∑ j : Fin n, (2 : ℝ) * Q.edgeLength j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (by
            exact_mod_cast card_parity_ray_crossings_le_two hQ h0 hN hns hnorm hwrap b j _
              (Finset.filter_subset _ _) fun m hm ↦ (Finset.mem_filter.mp hm).2)
            (Q.edgeLength_nonneg j)
      _ = 2 * Q.perimeter := by rw [← Finset.mul_sum, Polygon.perimeter_def]
  have h0_par := hpar false; have h1_par := hpar true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0_par h1_par
  have hsum_all := hsplit N fun i ↦
    dist (Q (leftVertex Q (T^[i] x))) (Q (rightVertex Q (T^[i + 1] x)))
  dsimp only [T] at h0_par h1_par hsum_all; linarith
/-- Repaired Theorem 2 jump bound over any subset `S ⊆ Finset.range (2 * N)`. -/
theorem sum_dist_unsteady_le_four_mul_perimeter {S : Finset ℕ} (hS : S ⊆ Finset.range (2 * N)) :
    (∑ i ∈ S, dist (Q (leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[i] x)))
      (Q (rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[i + 1] x)))) ≤ 4 * Q.perimeter :=
  (Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ dist_nonneg).trans
    (sum_range_dist_left_right_le_four_mul_perimeter hQ h0 hns hnorm hwrap)
end JumpBounds
private lemma coord_variation_le_two_mul_diam {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (c : Fin 2) :
    ∑ i : Fin n, |Q (finRotate n i) c - Q i c| ≤ 2 * Metric.diam (Q.hull ℝ) := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  let d : Fin n → ℝ := fun i ↦ Q (finRotate n i) c - Q i c
  have hsum0 : ∑ i : Fin n, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, sub_eq_zero]; exact Fintype.sum_equiv (finRotate n) _ _
      fun _ ↦ rfl
  let P := Finset.univ.filter fun i : Fin n ↦ 0 < d i
  have hsum_abs : ∑ i : Fin n, |d i| = 2 * ∑ i ∈ P, d i := by
    have h1 := (Finset.sum_add_sum_compl P (fun i ↦ |d i|)).symm
    have h2 := (Finset.sum_add_sum_compl P d).symm; have hpos : ∑ i ∈ P, |d i| = ∑ i ∈ P, d i :=
      Finset.sum_congr rfl fun i hi ↦ abs_of_pos (Finset.mem_filter.mp hi).2
    have hneg : ∑ i ∈ Pᶜ, |d i| = -∑ i ∈ Pᶜ, d i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ abs_of_nonpos (by simpa [P] using hi)
    linarith
  have huniq : ∀ k₁ k₂ : Fin n, (d ((finRotate n).symm k₁) ≤ 0 ∧ 0 < d k₁) →
      (d ((finRotate n).symm k₂) ≤ 0 ∧ 0 < d k₂) → k₁ = k₂ := by
    have hmin : ∀ k : Fin n, d ((finRotate n).symm k) ≤ 0 → 0 < d k → ∀ m : Fin n, m ≠ k →
        m ≠ (finRotate n).symm k → Q k c < Q m c := fun k hj hk m hmk hmj ↦ by
      let j := (finRotate n).symm k; have hj_rot : finRotate n j = k := Equiv.apply_symm_apply _ k
      set u := Q k - Q j; set v := Q (finRotate n k) - Q k
      have huv := areaForm_prev_next_pos hQ k; have hu_pos : 0 < areaForm u (Q m - Q k) := by
        have h := Polygon.mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane j m hmj (hj_rot.symm ▸ hmk))
        rwa [Polygon.edgeVec_def, hj_rot, vsub_eq_sub, vsub_eq_sub,
          show Q m - Q j = (Q m - Q k) + (Q k - Q j) by abel, map_add,
          Orientation.areaForm_apply_self, add_zero] at h
      have hv_nn := areaForm_edge_nonneg_of_mem_hull hQ k (Q.apply_mem_hull ℝ m)
      have hc := congrArg (fun p : Plane ↦ p c) (areaForm_cramer u v (Q m - Q k))
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        stdPlaneOrientation.areaForm_swap (Q m - Q k) v] at hc
      have huc : u c = d j := by dsimp [u, d, j]; rw [hj_rot]
      have hpos : 0 < -areaForm v (Q m - Q k) * u c + areaForm u (Q m - Q k) * v c := by
        nlinarith [show u c ≤ 0 by linarith, show 0 < v c from hk]
      have hpos' : 0 < areaForm u v * (Q m c - Q k c) := hc ▸ hpos; nlinarith
    intro k₁ k₂ h1 h2; by_contra hne
    by_cases hk2j1 : k₂ = (finRotate n).symm k₁; · rw [hk2j1] at h2; linarith [h1.1, h2.2]
    by_cases hk1j2 : k₁ = (finRotate n).symm k₂; · rw [hk1j2] at h1; linarith [h2.1, h1.2]
    linarith [hmin k₁ h1.1 h1.2 k₂ (Ne.symm hne) hk2j1, hmin k₂ h2.1 h2.2 k₁ hne hk1j2]
  let R := P.image (finRotate n); have hcard_eq : (R \ P).card = (P \ R).card := by
    have h1 := Finset.card_sdiff_add_card_inter R P
    have h2 := Finset.card_sdiff_add_card_inter P R
    rw [Finset.card_image_of_injective P (finRotate n).injective, Finset.inter_comm R P] at h1
    omega
  have hPR_le : (P \ R).card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    have hspec : ∀ k ∈ P \ R, d ((finRotate n).symm k) ≤ 0 ∧ 0 < d k := fun k hk ↦ by
      rcases Finset.mem_sdiff.mp hk with ⟨hkP, hkR⟩; refine ⟨?_, (Finset.mem_filter.mp hkP).2⟩
      by_contra hgt; push Not at hgt; exact hkR (Finset.mem_image.mpr ⟨(finRotate n).symm k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Equiv.apply_symm_apply _ k⟩)
    exact huniq k₁ k₂ (hspec k₁ hk₁) (hspec k₂ hk₂)
  have hsum_P : ∑ i ∈ P, d i = (∑ j ∈ R \ P, Q j c) - ∑ i ∈ P \ R, Q i c := by
    have hR_sum : ∑ j ∈ R, Q j c = ∑ i ∈ P, Q (finRotate n i) c :=
      Finset.sum_image fun _ _ _ _ h ↦ (finRotate n).injective h
    have hR_split : ∑ j ∈ R, Q j c = (∑ j ∈ R \ P, Q j c) + ∑ j ∈ R ∩ P, Q j c := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R P), Finset.sdiff_union_inter]
    have hP_split : ∑ i ∈ P, Q i c = (∑ i ∈ P \ R, Q i c) + ∑ i ∈ R ∩ P, Q i c := by
      rw [Finset.inter_comm R P, ← Finset.sum_union (Finset.disjoint_sdiff_inter P R),
        Finset.sdiff_union_inter]
    have h_diff := Finset.sum_sub_distrib (s := P) (f := fun i ↦ Q (finRotate n i) c)
      (g := fun i ↦ Q i c); linarith
  have hP_le : ∑ i ∈ P, d i ≤ Metric.diam (Q.hull ℝ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hPR_le with h0' | h1'
    · rw [hsum_P, Finset.card_eq_zero.mp h0', Finset.card_eq_zero.mp (hcard_eq.trans h0'),
        Finset.sum_empty, sub_self]; exact Metric.diam_nonneg
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1'
      obtain ⟨k₁, hk₁⟩ := Finset.card_eq_one.mp (hcard_eq.trans h1')
      rw [hsum_P, hk₀, hk₁, Finset.sum_singleton, Finset.sum_singleton]
      have h1 : Q k₁ c - Q k₀ c ≤ |Q k₁ c - Q k₀ c| := le_abs_self _
      have h2 : |Q k₁ c - Q k₀ c| ≤ ‖Q k₁ - Q k₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Q k₁ - Q k₀) c
      have h3 : ‖Q k₁ - Q k₀‖ ≤ Metric.diam (Q.hull ℝ) := (dist_eq_norm _ _).symm.trans_le
        (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _)
          (Q.apply_mem_hull ℝ _)); linarith
  linarith
/-- Convex polygon perimeter bound: `Q.perimeter ≤ 4 * Metric.diam (Q.hull ℝ)`. -/
theorem perimeter_le_four_mul_diam {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) : Q.perimeter ≤ 4 * Metric.diam (Q.hull ℝ)
    := by
  have hedge : ∀ i : Fin n, Q.edgeLength i ≤
      |Q (finRotate n i) 0 - Q i 0| + |Q (finRotate n i) 1 - Q i 1| := fun i ↦ by
    rw [Polygon.edgeLength_def, dist_comm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    nlinarith [sq_abs (Q (finRotate n i) 0 - Q i 0), sq_abs (Q (finRotate n i) 1 - Q i 1),
      abs_nonneg (Q (finRotate n i) 0 - Q i 0), abs_nonneg (Q (finRotate n i) 1 - Q i 1)]
  calc Q.perimeter = ∑ i : Fin n, Q.edgeLength i := Polygon.perimeter_def Q
    _ ≤ ∑ i : Fin n, (|Q (finRotate n i) 0 - Q i 0| + |Q (finRotate n i) 1 - Q i 1|) :=
        Finset.sum_le_sum fun i _ ↦ hedge i
    _ = (∑ i : Fin n, |Q (finRotate n i) 0 - Q i 0|) +
        (∑ i : Fin n, |Q (finRotate n i) 1 - Q i 1|) := Finset.sum_add_distrib
    _ ≤ 2 * Metric.diam (Q.hull ℝ) + 2 * Metric.diam (Q.hull ℝ) :=
        add_le_add (coord_variation_le_two_mul_diam hQ 0) (coord_variation_le_two_mul_diam hQ 1)
    _ = 4 * Metric.diam (Q.hull ℝ) := by ring
end CrossingCountsAndPerimeter
end Papers.arxiv_2510_11869
