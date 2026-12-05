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

public import Papers.arxiv_2510_11869.PolygonalVertices

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Steady vs. Unsteady Points, Virtual Endpoints, and Obtuse Apex Bounds

This module formalizes steady vs. unsteady points, the virtual-table endpoint $f_i$, and the
$2\pi / 3$ obtuse apex bound (`lem:obtuse`, `eq:focal_move`, `fourth_polygons.tex:500-528,712-717`)
from Lael Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under
standard Lean axioms:

* **Steady/unsteady predicates & virtual endpoint**: `IsSteady`, `IsUnsteady`, `virtualEndpoint`,
  `virtualEndpoint_of_isSteady`, `virtualEndpoint_eq_of_inter_eq_singleton`.
* **Far-field obtuse virtual-apex & focal-shift bounds (`lem:obtuse`, `eq:focal_move`)**:
  `leftSupportLine_inter_thirdSupportLine_eq_singleton`,
  `two_mul_pi_div_three_le_angle_virtualEndpoint`, `wbtw_virtualEndpoint_leftVertex`,
  `wbtw_virtualEndpoint_rightVertex_outerLengthBilliard`, `dist_virtualEndpoint_leftVertex_le`,
  `dist_virtualEndpoint_rightVertex_outerLengthBilliard_le`,
  `dist_virtualEndpoint_rightVertex_le_two_mul_diam`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean, Unit-Vector, and Area-Form Helpers -/

private noncomputable def perpVec (u : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]

private lemma perpVec_zero (u : Plane) : perpVec u 0 = -u 1 := rfl
private lemma perpVec_one (u : Plane) : perpVec u 1 = u 0 := rfl

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma inner_perpVec_left (u v : Plane) : inner ℝ (perpVec u) v = areaForm u v := by
  rw [inner_fin2, perpVec_zero, perpVec_one, stdPlaneOrientation_areaForm_apply]; ring

private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u, show ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec_zero, perpVec_one]; ring]

private lemma areaForm_cramer (u v w : Plane) :
    areaForm u v • w = areaForm w v • u + areaForm u w • v := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply] <;> ring

private lemma orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (w : Plane) :
    inner ℝ u w • u + inner ℝ (perpVec u) w • perpVec u = w := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, inner_fin2, perpVec_zero, perpVec_one] <;>
    first | linear_combination w 0 * hu2 | linear_combination w 1 * hu2

private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring

private lemma unit_smul_sub_norm {a b : Plane} (hab : a ≠ b) : ‖(dist a b)⁻¹ • (b - a)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm a b, dist_eq_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]

private lemma sub_eq_dist_smul {a b : Plane} (hd : 0 < dist a b) :
    b - a = dist a b • ((dist a b)⁻¹ • (b - a)) := by
  rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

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

private lemma inter_eq_singleton_of_ne {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {x : Plane}
    (hfr₁ : Module.finrank ℝ ℓ₁.direction = 1) (hfr₂ : Module.finrank ℝ ℓ₂.direction = 1)
    (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    (ℓ₁ : Set Plane) ∩ (ℓ₂ : Set Plane) = {x} := by
  ext y; simp only [mem_inter_iff, SetLike.mem_coe, mem_singleton_iff]
  exact ⟨fun ⟨hy₁, hy₂⟩ ↦ by_contra fun hyx ↦ hne ((eq_line_of_finrank_one hfr₁ hx₁ hy₁
    (Ne.symm hyx)).trans (eq_line_of_finrank_one hfr₂ hx₂ hy₂ (Ne.symm hyx)).symm),
    fun hy ↦ hy ▸ ⟨hx₁, hx₂⟩⟩

private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) ∧
      a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

private lemma areaForm_smul_pair (a b : ℝ) (u v : Plane) :
    areaForm (a • u) (b • v) = (a * b) * areaForm u v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

private lemma areaForm_neg_smul_sub_smul (a b c : ℝ) (u v : Plane) :
    areaForm ((-a) • u) (b • v - c • u) = (-a * b) * areaForm u v := by
  rw [map_smul, LinearMap.smul_apply, map_sub, map_smul, map_smul,
    Orientation.areaForm_apply_self, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma dist_le_of_inner_sub_nonpos {f a b : Plane}
    (hinner : inner ℝ (a - f) (b - f) ≤ 0) : dist f a ≤ dist a b := by
  have hsq : dist a b ^ 2 = dist f a ^ 2 + dist f b ^ 2 - 2 * inner ℝ (a - f) (b - f) := by
    rw [dist_eq_norm, dist_comm f a, dist_eq_norm, dist_comm f b, dist_eq_norm,
      show a - b = (a - f) - (b - f) by abel, norm_sub_sq_real]; ring
  nlinarith [sq_nonneg (dist f a), sq_nonneg (dist f b), dist_nonneg (x := f) (y := a),
    dist_nonneg (x := a) (y := b)]

private lemma inner_orthonormal_pair {v₁ v₂ : Plane} (h1 : inner ℝ v₁ v₁ = 1)
    (h2 : inner ℝ v₂ v₂ = 1) (h12 : inner ℝ v₁ v₂ = 0) (a b c d : ℝ) :
    inner ℝ (a • v₁ + b • v₂) (c • v₁ + d • v₂) = a * c + b * d := by
  have h21 : inner ℝ v₂ v₁ = 0 := (real_inner_comm v₁ v₂).trans h12
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, h1, h2, h12, h21]; ring

/-! ### Steady vs. Unsteady Points, `virtualEndpoint`, and Virtual-Apex Bounds -/

section VirtualEndpointAndObtuse

variable {n : ℕ} [NeZero n]

/-- A point `x` is steady for `Q` if `leftVertex Q x = rightVertex Q (T x)` (`l_i = r_{i+1}`). -/
def IsSteady (Q : Polygon Plane n) (x : Plane) : Prop :=
  leftVertex Q x = rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)

/-- Definitional expansion of `IsSteady`. -/
theorem isSteady_def (Q : Polygon Plane n) (x : Plane) :
    IsSteady Q x = (leftVertex Q x = rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)) := by rfl

/-- Characterization of `IsSteady`. -/
@[simp] theorem isSteady_iff {Q : Polygon Plane n} {x : Plane} :
    IsSteady Q x ↔ leftVertex Q x = rightVertex Q (outerLengthBilliard (Q.hull ℝ) x) := by
  exact Iff.rfl

/-- A point `x` is unsteady for `Q` if `leftVertex Q x ≠ rightVertex Q (T x)`
(`l_i ≠ r_{i+1}`). -/
def IsUnsteady (Q : Polygon Plane n) (x : Plane) : Prop :=
  leftVertex Q x ≠ rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)

/-- Definitional expansion of `IsUnsteady`. -/
theorem isUnsteady_def (Q : Polygon Plane n) (x : Plane) :
    IsUnsteady Q x = (leftVertex Q x ≠ rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)) := by rfl

/-- Characterization of `IsUnsteady`. -/
@[simp] theorem isUnsteady_iff {Q : Polygon Plane n} {x : Plane} :
    IsUnsteady Q x ↔ leftVertex Q x ≠ rightVertex Q (outerLengthBilliard (Q.hull ℝ) x) := by
  exact Iff.rfl

/-- Negation of `IsSteady` is `IsUnsteady`. -/
theorem not_isSteady_iff_isUnsteady {Q : Polygon Plane n} {x : Plane} :
    ¬ IsSteady Q x ↔ IsUnsteady Q x := not_congr isSteady_iff

/-- Negation of `IsUnsteady` is `IsSteady`. -/
theorem not_isUnsteady_iff_isSteady {Q : Polygon Plane n} {x : Plane} :
    ¬ IsUnsteady Q x ↔ IsSteady Q x := not_not

/-- Virtual-table endpoint $f_i$: equal to `Q (leftVertex Q x)` when `IsSteady Q x`, and otherwise
the unique intersection of `leftSupportLine (Q.hull ℝ) x` and `thirdSupportLine (Q.hull ℝ) x`. -/
noncomputable def virtualEndpoint (Q : Polygon Plane n) (x : Plane) : Plane :=
  @dite _ (IsSteady Q x) (Classical.propDecidable _)
    (fun _ ↦ Q (leftVertex Q x))
    (fun _ ↦ @dite _ (∃! f : Plane, f ∈ (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
        (thirdSupportLine (Q.hull ℝ) x : Set Plane))
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ Q (leftVertex Q x)))

/-- Definitional expansion of `virtualEndpoint`. -/
theorem virtualEndpoint_def (Q : Polygon Plane n) (x : Plane) :
    virtualEndpoint Q x = @dite _ (IsSteady Q x) (Classical.propDecidable _)
      (fun _ ↦ Q (leftVertex Q x))
      (fun _ ↦ @dite _ (∃! f : Plane, f ∈ (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
          (thirdSupportLine (Q.hull ℝ) x : Set Plane))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists)
        (fun _ ↦ Q (leftVertex Q x))) := by rfl

/-- At any steady point `x`, `virtualEndpoint Q x = Q (leftVertex Q x)`. -/
theorem virtualEndpoint_of_isSteady {Q : Polygon Plane n} {x : Plane} (h : IsSteady Q x) :
    virtualEndpoint Q x = Q (leftVertex Q x) := by
  rw [virtualEndpoint_def]; simp only [h, ↓reduceDIte]

/-- At an unsteady point `x`, if `leftSupportLine` and `thirdSupportLine` meet at `{f}`, then
`virtualEndpoint Q x = f`. -/
theorem virtualEndpoint_eq_of_inter_eq_singleton {Q : Polygon Plane n} {x f : Plane}
    (hu : IsUnsteady Q x)
    (hf : (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
      (thirdSupportLine (Q.hull ℝ) x : Set Plane) = {f}) :
    virtualEndpoint Q x = f := by
  have hns : ¬ IsSteady Q x := not_isSteady_iff_isUnsteady.mpr hu
  have hex : ∃! p : Plane, p ∈ (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
      (thirdSupportLine (Q.hull ℝ) x : Set Plane) :=
    ⟨f, hf ▸ mem_singleton f, fun p hp ↦ mem_singleton_iff.mp (hf ▸ hp)⟩
  rw [virtualEndpoint_def]; simp only [hns, hex, ↓reduceDIte]
  exact mem_singleton_iff.mp (hf ▸ Classical.choose_spec hex.exists)

section ObtuseBounds

variable {Q : Polygon Plane n} {x : Plane}
  (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
  (h0 : (0 : Plane) ∈ Q.hull ℝ)
  (hx : IsOneStepNonsingular (Q.hull ℝ) x)
  (hy : IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x))
  (hx_norm : 5 * Metric.diam (Q.hull ℝ) ≤ ‖x‖)

include hQ h0 hx hy hx_norm

omit [NeZero n] hQ h0 hx hy hx_norm in
private lemma small_support_angle_le_pi_div_six {a p q : Plane} {d : ℝ} (hd : 0 < d)
    (hpq : dist p q ≤ d) (hap : 3 * d ≤ dist a p) (haq : 2 * d ≤ dist a q) :
    EuclideanGeometry.angle p a q ≤ Real.pi / 6 := by
  set α := EuclideanGeometry.angle p a q
  have hap_pos : 0 < dist a p := by linarith
  have haq_pos : 0 < dist a q := by linarith
  have hcos_law :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p a q
  rw [dist_comm p a, dist_comm q a] at hcos_law
  have hcos_pos : 0 < Real.cos α := by
    have hprod : 0 < 2 * dist a p * dist a q := by positivity
    have hnum : 0 < dist a p * dist a p + dist a q * dist a q - dist p q * dist p q := by
      nlinarith [dist_nonneg (x := p) (y := q)]
    nlinarith
  have hα_lt : α < Real.pi / 2 := by
    by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (le_trans (EuclideanGeometry.angle_le_pi p a q) (by linarith [Real.pi_pos]))]
  have hsin_law := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist p a q
  rw [dist_comm q p] at hsin_law
  have hsin_le : Real.sin α ≤ 1 / 2 := by
    have h1 : Real.sin α * dist a q ≤ 1 * d := by
      calc Real.sin α * dist a q = Real.sin (EuclideanGeometry.angle q p a) * dist p q := hsin_law
        _ ≤ 1 * d := mul_le_mul (Real.sin_le_one _) hpq dist_nonneg zero_le_one
    have h2 : Real.sin α * (2 * d) ≤ 1 * d :=
      le_trans (mul_le_mul_of_nonneg_left haq (Real.sin_nonneg_of_mem_Icc
        ⟨EuclideanGeometry.angle_nonneg p a q, EuclideanGeometry.angle_le_pi p a q⟩)) h1
    nlinarith
  by_contra hgt; push Not at hgt
  have hsin_gt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hα_lt.le hgt
  rw [Real.sin_pi_div_six] at hsin_gt
  linarith

omit [NeZero n] hQ h0 hx hy hx_norm in
private lemma obtuse_triangle_geom {x y l r r' u₁ u₂ u₃ : Plane}
    {ℓ₁ ℓ₃ : AffineSubspace ℝ Plane}
    (hl1_fr : Module.finrank ℝ ℓ₁.direction = 1)
    (hl3_fr : Module.finrank ℝ ℓ₃.direction = 1)
    (hl1_eq : ℓ₁ = line[ℝ, x, l]) (hl3_eq : ℓ₃ = line[ℝ, y, r'])
    (hℓ_ne : ℓ₁ ≠ ℓ₃)
    (hdxr_pos : 0 < dist x r) (hdxl_pos : 0 < dist x l)
    (hdry_pos : 0 < dist r y) (hdyr'_pos : 0 < dist y r')
    (hu₁_norm : ‖u₁‖ = 1) (hu₂_norm : ‖u₂‖ = 1) (hu₃_norm : ‖u₃‖ = 1)
    (hrx_eq : r - x = dist x r • u₂) (hlx_eq : l - x = dist x l • u₁)
    (hr'y_eq : r' - y = dist y r' • u₃) (hyr_eq : y - r = dist r y • u₂)
    (hyx_eq : y - x = (dist x r + dist r y) • u₂)
    (harea₂₁_pos : 0 < areaForm u₂ u₁) (harea₂₃_pos : 0 < areaForm u₂ u₃)
    (hα_le : EuclideanGeometry.angle l x r ≤ Real.pi / 6)
    (hβ_le : EuclideanGeometry.angle r y r' ≤ Real.pi / 6)
    (hr'_sup_l : areaForm (y - r') (l - r') ≤ 0)
    (hl_sup_r' : 0 ≤ areaForm (x - l) (r' - l)) :
    ∃ f : Plane, (ℓ₁ : Set Plane) ∩ (ℓ₃ : Set Plane) = {f} ∧
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle x f y ∧
      Wbtw ℝ f l x ∧ Wbtw ℝ f r' y := by
  have hx_l_ne : x ≠ l := dist_pos.mp hdxl_pos
  have hy_r'_ne : y ≠ r' := dist_pos.mp hdyr'_pos
  set α := EuclideanGeometry.angle l x r
  set β := EuclideanGeometry.angle r y r'
  have hα_eq : α = InnerProductGeometry.angle u₁ u₂ := by
    dsimp [α]; rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hlx_eq, hrx_eq,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hdxl_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hdxr_pos]
  have hβ_eq : β = InnerProductGeometry.angle (-u₂) u₃ := by
    dsimp [β]; rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      show r - y = dist r y • (-u₂) by rw [← neg_sub, hyr_eq, ← smul_neg],
      hr'y_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hdry_pos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hdyr'_pos]
  have hcos_α : Real.cos α = inner ℝ u₂ u₁ := by
    rw [hα_eq, InnerProductGeometry.cos_angle, hu₁_norm, hu₂_norm, mul_one, div_one,
      real_inner_comm]
  have hcos_β : Real.cos β = -inner ℝ u₂ u₃ := by
    rw [hβ_eq, InnerProductGeometry.cos_angle, norm_neg, hu₂_norm, hu₃_norm, mul_one, div_one,
      inner_neg_left]
  have hsin_α_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc
    ⟨EuclideanGeometry.angle_nonneg l x r, EuclideanGeometry.angle_le_pi l x r⟩
  have hsin_β_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc
    ⟨EuclideanGeometry.angle_nonneg r y r', EuclideanGeometry.angle_le_pi r y r'⟩
  have hsin_α : Real.sin α = areaForm u₂ u₁ := by
    have hsq := inner_sq_add_areaForm_sq u₂ u₁
    rw [hu₂_norm, hu₁_norm, one_pow, mul_one, ← hcos_α] at hsq
    have hsin2 : Real.sin α ^ 2 = areaForm u₂ u₁ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    nlinarith
  have hsin_β : Real.sin β = areaForm u₂ u₃ := by
    have hsq := inner_sq_add_areaForm_sq u₂ u₃
    rw [hu₂_norm, hu₃_norm, one_pow, mul_one, show inner ℝ u₂ u₃ = -Real.cos β by linarith,
      neg_sq] at hsq
    have hsin2 : Real.sin β ^ 2 = areaForm u₂ u₃ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq β]
    nlinarith
  have hα_pos : 0 < α := by
    by_contra h0; push Not at h0
    have hle := le_antisymm h0 (EuclideanGeometry.angle_nonneg l x r)
    rw [hle, Real.sin_zero] at hsin_α; linarith
  have hβ_pos : 0 < β := by
    by_contra h0; push Not at h0
    have hle := le_antisymm h0 (EuclideanGeometry.angle_nonneg r y r')
    rw [hle, Real.sin_zero] at hsin_β; linarith
  have hu₁_dec : u₁ = Real.cos α • u₂ + Real.sin α • perpVec u₂ := by
    have h := orthonormal_decomp hu₂_norm u₁
    rw [← hcos_α, inner_perpVec_left, ← hsin_α] at h
    exact h.symm
  have hu₃_dec : u₃ = (-Real.cos β) • u₂ + Real.sin β • perpVec u₂ := by
    have h := orthonormal_decomp hu₂_norm u₃
    rw [show inner ℝ u₂ u₃ = -Real.cos β by linarith, inner_perpVec_left, ← hsin_β] at h
    exact h.symm
  have harea_up : areaForm u₂ (perpVec u₂) = 1 := by
    rw [← inner_perpVec_left, real_inner_self_eq_norm_sq, norm_perpVec, hu₂_norm, one_pow]
  have harea₁₃ : areaForm u₁ u₃ = Real.sin (α + β) := by
    rw [hu₁_dec, hu₃_dec]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      Orientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap (perpVec u₂) u₂,
      harea_up, Real.sin_add, smul_eq_mul]
    ring
  have hinner₁₃ : inner ℝ u₁ u₃ = -Real.cos (α + β) := by
    have hu₂₂ : inner ℝ u₂ u₂ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow]
    have hpp : inner ℝ (perpVec u₂) (perpVec u₂) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_perpVec, hu₂_norm, one_pow]
    have hup : inner ℝ u₂ (perpVec u₂) = 0 := by
      rw [real_inner_comm, inner_perpVec_left, Orientation.areaForm_apply_self]
    rw [hu₁_dec, hu₃_dec, inner_orthonormal_pair hu₂₂ hpp hup, Real.cos_add]
    ring
  have hsum_pos : 0 < α + β := add_pos hα_pos hβ_pos
  have hsum_le : α + β ≤ Real.pi / 3 := by linarith
  have hsin_sum_pos : 0 < Real.sin (α + β) :=
    Real.sin_pos_of_pos_of_lt_pi hsum_pos (by linarith [Real.pi_pos])
  have harea₁₃_pos : 0 < areaForm u₁ u₃ := harea₁₃.symm ▸ hsin_sum_pos
  let L : ℝ := dist x r + dist r y
  have hL_pos : 0 < L := add_pos hdxr_pos hdry_pos
  let s : ℝ := L * Real.sin β / Real.sin (α + β)
  let t : ℝ := L * Real.sin α / Real.sin (α + β)
  have hs_pos : 0 < s := div_pos (mul_pos hL_pos (hsin_β.symm ▸ harea₂₃_pos)) hsin_sum_pos
  have ht_pos : 0 < t := div_pos (mul_pos hL_pos (hsin_α.symm ▸ harea₂₁_pos)) hsin_sum_pos
  have hst_eq : s • u₁ - t • u₃ = y - x := by
    rw [hyx_eq]
    refine smul_right_injective Plane harea₁₃_pos.ne' ?_
    have hc := areaForm_cramer u₁ u₃ u₂
    rw [← hsin_β, stdPlaneOrientation.areaForm_swap u₁ u₂, ← hsin_α, harea₁₃] at hc
    have hs_eq : Real.sin (α + β) * s = L * Real.sin β :=
      mul_div_cancel₀ _ hsin_sum_pos.ne'
    have ht_eq : Real.sin (α + β) * t = L * Real.sin α :=
      mul_div_cancel₀ _ hsin_sum_pos.ne'
    calc areaForm u₁ u₃ • (s • u₁ - t • u₃)
        = (Real.sin (α + β) * s) • u₁ - (Real.sin (α + β) * t) • u₃ := by
          rw [harea₁₃, smul_sub, smul_smul, smul_smul]
      _ = (L * Real.sin β) • u₁ - (L * Real.sin α) • u₃ := by rw [hs_eq, ht_eq]
      _ = L • (Real.sin β • u₁ + -Real.sin α • u₃) := by
          rw [smul_add, smul_smul, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg]
      _ = areaForm u₁ u₃ • (L • u₂) := by
          rw [← hc, harea₁₃, smul_comm]
  let f : Plane := x + s • u₁
  have hf_y : f = y + t • u₃ := by
    dsimp only [f]
    rw [show x + s • u₁ = (s • u₁ - t • u₃) + x + t • u₃ by abel, hst_eq]
    abel
  have hf_ℓ₁ : f ∈ ℓ₁ := by
    rw [hl1_eq, mem_line_iff_areaForm_eq_zero hx_l_ne, hlx_eq,
      show f - x = s • u₁ from add_sub_cancel_left x (s • u₁),
      areaForm_smul_pair, Orientation.areaForm_apply_self, mul_zero]
  have hf_ℓ₃ : f ∈ ℓ₃ := by
    rw [hl3_eq, mem_line_iff_areaForm_eq_zero hy_r'_ne, hr'y_eq,
      show f - y = t • u₃ by rw [hf_y, add_sub_cancel_left],
      areaForm_smul_pair, Orientation.areaForm_apply_self, mul_zero]
  have hf_inter : (ℓ₁ : Set Plane) ∩ (ℓ₃ : Set Plane) = {f} :=
    inter_eq_singleton_of_ne hl1_fr hl3_fr hf_ℓ₁ hf_ℓ₃ hℓ_ne
  have hlr'_diff : l - r' = (dist x l - s) • u₁ - (dist y r' - t) • u₃ := by
    have hxy_diff : x - y = t • u₃ - s • u₁ := by
      rw [show x - y = -(y - x) by abel, ← hst_eq]; abel
    rw [show l - r' = (x - y) + (l - x) - (r' - y) by abel, hxy_diff, hlx_eq, hr'y_eq]
    ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hxl_le_s : dist x l ≤ s := by
    have h0 := hr'_sup_l
    rw [show y - r' = (-dist y r') • u₃ by rw [← neg_sub, hr'y_eq, neg_smul],
      hlr'_diff, areaForm_neg_smul_sub_smul, stdPlaneOrientation.areaForm_swap u₃ u₁,
      show -dist y r' * (dist x l - s) * -areaForm u₁ u₃ =
        (dist y r' * areaForm u₁ u₃) * (dist x l - s) by ring] at h0
    have hpos : 0 < dist y r' * areaForm u₁ u₃ := mul_pos hdyr'_pos harea₁₃_pos
    by_contra hlt; push Not at hlt
    linarith [mul_pos hpos (sub_pos.mpr hlt)]
  have hyr'_le_t : dist y r' ≤ t := by
    have h0 := hl_sup_r'
    rw [show x - l = (-dist x l) • u₁ by rw [← neg_sub, hlx_eq, neg_smul],
      show r' - l = (dist y r' - t) • u₃ - (dist x l - s) • u₁ by rw [← neg_sub, hlr'_diff]; abel,
      areaForm_neg_smul_sub_smul,
      show -dist x l * (dist y r' - t) * areaForm u₁ u₃ =
        -(dist x l * areaForm u₁ u₃) * (dist y r' - t) by ring] at h0
    have hpos : 0 < dist x l * areaForm u₁ u₃ := mul_pos hdxl_pos harea₁₃_pos
    by_contra hlt; push Not at hlt
    linarith [mul_pos hpos (sub_pos.mpr hlt)]
  have hw_flx : Wbtw ℝ f l x := by
    refine ⟨1 - dist x l / s, ⟨sub_nonneg.mpr ((div_le_one hs_pos).mpr hxl_le_s), by
      linarith [div_pos hdxl_pos hs_pos]⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module',
      show x - f = (-s) • u₁ from by dsimp [f]; rw [sub_add_cancel_left, neg_smul],
      show f = x + s • u₁ from rfl, smul_smul, show (1 - dist x l / s) * -s = dist x l - s by
        field_simp [hs_pos.ne']; ring,
      sub_smul, ← hlx_eq]; abel
  have hw_fr'y : Wbtw ℝ f r' y := by
    refine ⟨1 - dist y r' / t, ⟨sub_nonneg.mpr ((div_le_one ht_pos).mpr hyr'_le_t), by
      linarith [div_pos hdyr'_pos ht_pos]⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module',
      show y - f = (-t) • u₃ from by rw [hf_y, sub_add_cancel_left, neg_smul],
      show f = y + t • u₃ from hf_y, smul_smul, show (1 - dist y r' / t) * -t = dist y r' - t by
        field_simp [ht_pos.ne']; ring,
      sub_smul, ← hr'y_eq]; abel
  have hang_f : EuclideanGeometry.angle x f y = Real.pi - (α + β) := by
    have h1 : EuclideanGeometry.angle x f y = InnerProductGeometry.angle u₁ u₃ := by
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        show x - f = s • (-u₁) from by dsimp [f]; rw [smul_neg]; abel,
        show y - f = t • (-u₃) from by rw [hf_y, smul_neg]; abel,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hs_pos,
        InnerProductGeometry.angle_smul_right_of_pos _ _ ht_pos,
        InnerProductGeometry.angle_neg_neg]
    have hcos_eq : Real.cos (InnerProductGeometry.angle u₁ u₃) = Real.cos (Real.pi - (α + β)) := by
      rw [InnerProductGeometry.cos_angle, hu₁_norm, hu₃_norm, mul_one, div_one, hinner₁₃,
        Real.cos_pi_sub]
    rw [h1]
    exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg u₁ u₃,
      InnerProductGeometry.angle_le_pi u₁ u₃⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hcos_eq
  exact ⟨f, hf_inter, by rw [hang_f]; linarith, hw_flx, hw_fr'y⟩

private lemma obtuse_core :
    (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
        (thirdSupportLine (Q.hull ℝ) x : Set Plane) = {virtualEndpoint Q x} ∧
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle x (virtualEndpoint Q x)
        (outerLengthBilliard (Q.hull ℝ) x) ∧
      Wbtw ℝ (virtualEndpoint Q x) (Q (leftVertex Q x)) x ∧
      Wbtw ℝ (virtualEndpoint Q x)
        (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)))
        (outerLengthBilliard (Q.hull ℝ) x) := by
  set K := Q.hull ℝ
  set d := Metric.diam K
  set y := outerLengthBilliard K x
  set l := Q (leftVertex Q x)
  set r := Q (rightVertex Q x)
  set r' := Q (rightVertex Q y)
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  have hKbdd := Q.isBounded_hull
  have hd_pos : 0 < d := diam_hull_pos hQ
  have hr_eq : r = rightTouchPoint K x := apply_rightVertex_eq_rightTouchPoint hQ hx
  have hr'_eq : r' = rightTouchPoint K y := apply_rightVertex_eq_rightTouchPoint hQ hy
  have hlK : l ∈ K := Q.apply_mem_hull ℝ _
  have hrK : r ∈ K := Q.apply_mem_hull ℝ _
  have hr'K : r' ∈ K := Q.apply_mem_hull ℝ _
  have hd_xr : 4 * d ≤ dist x r := by
    have h1 : ‖x‖ ≤ dist x r + dist r 0 := by simpa [dist_zero_right] using dist_triangle x r 0
    linarith [Metric.dist_le_diam_of_mem hKbdd hrK h0]
  have hd_xl : 4 * d ≤ dist x l := by
    have h1 : ‖x‖ ≤ dist x l + dist l 0 := by simpa [dist_zero_right] using dist_triangle x l 0
    linarith [Metric.dist_le_diam_of_mem hKbdd hlK h0]
  have hd_ry : 3 * d ≤ dist r y := by
    have hunif := abs_dist_sub_dist_le_diam hKc hKv hKne hx
    rw [← hr_eq] at hunif
    linarith [(abs_sub_le_iff.mp hunif).1]
  have hd_yr' : 2 * d ≤ dist y r' := by
    have h1 : dist r y ≤ dist y r' + dist r r' := by
      calc dist r y ≤ dist r r' + dist r' y := dist_triangle r r' y
        _ = dist y r' + dist r r' := by rw [dist_comm r' y, add_comm]
    linarith [Metric.dist_le_diam_of_mem hKbdd hrK hr'K]
  have hα_le : EuclideanGeometry.angle l x r ≤ Real.pi / 6 :=
    small_support_angle_le_pi_div_six hd_pos (Metric.dist_le_diam_of_mem hKbdd hlK hrK)
      (by linarith) (by linarith)
  have hβ_le : EuclideanGeometry.angle r y r' ≤ Real.pi / 6 :=
    small_support_angle_le_pi_div_six hd_pos (Metric.dist_le_diam_of_mem hKbdd hrK hr'K)
      (by rw [dist_comm]; exact hd_ry) hd_yr'
  have hsbtw_xry : Sbtw ℝ x r y := hr_eq.symm ▸ sbtw_outerLengthBilliard hKc hKv hKne hx
  have hdxr_pos : 0 < dist x r := by linarith
  have hdxl_pos : 0 < dist x l := by linarith
  have hdry_pos : 0 < dist r y := by linarith
  have hdyr'_pos : 0 < dist y r' := by linarith
  set u₂ := (dist x r)⁻¹ • (r - x)
  set u₁ := (dist x l)⁻¹ • (l - x)
  set u₃ := (dist y r')⁻¹ • (r' - y)
  have hu₂_norm : ‖u₂‖ = 1 := unit_smul_sub_norm hsbtw_xry.left_ne
  have hu₁_norm : ‖u₁‖ = 1 := unit_smul_sub_norm (dist_pos.mp hdxl_pos)
  have hu₃_norm : ‖u₃‖ = 1 := unit_smul_sub_norm (dist_pos.mp hdyr'_pos)
  have hrx_eq : r - x = dist x r • u₂ := sub_eq_dist_smul hdxr_pos
  have hlx_eq : l - x = dist x l • u₁ := sub_eq_dist_smul hdxl_pos
  have hr'y_eq : r' - y = dist y r' • u₃ := sub_eq_dist_smul hdyr'_pos
  have hyr_eq : y - r = dist r y • u₂ := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hyr, -⟩ := sbtw_sub_eq_smul hsbtw_xry
    have hpos : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ1) hθ0
    have hyr' : y - r = ((1 - θ) / θ * dist x r) • u₂ := by
      rw [hyr, show x - r = -(r - x) by abel, hrx_eq, smul_neg, neg_smul, neg_neg, smul_smul]
    have hnorm : dist r y = (1 - θ) / θ * dist x r := by
      rw [dist_comm, dist_eq_norm, hyr', norm_smul, hu₂_norm, mul_one,
        Real.norm_of_nonneg (mul_nonneg hpos.le hdxr_pos.le)]
    rw [hnorm, ← hyr']
  have hyx_eq : y - x = (dist x r + dist r y) • u₂ := by
    rw [show y - x = (y - r) + (r - x) by abel, hyr_eq, hrx_eq, add_smul]; abel
  have hl_mem : l ∈ leftSupportLine K x := apply_leftVertex_mem_leftSupportLine hQ hx.notMem
  have hr_mem : r ∈ rightSupportLine K x := apply_rightVertex_mem_rightSupportLine hQ hx.notMem
  have hr'_mem : r' ∈ rightSupportLine K y := apply_rightVertex_mem_rightSupportLine hQ hy.notMem
  have hl_sup := (isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec hKc hKv hKne hx.notMem)).2.2.2 l ⟨hlK, hl_mem⟩
  have hr_sup := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hx.notMem)).2.2.2 r ⟨hrK, hr_mem⟩
  have hr'_sup := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hy.notMem)).2.2.2 r' ⟨hr'K, hr'_mem⟩
  have hl_line := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx.notMem)
  have hr'_line := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hy.notMem)
  have hx_l_ne : x ≠ l := fun h ↦ hx.notMem (h ▸ hlK)
  have hy_r'_ne : y ≠ r' := fun h ↦ hy.notMem (h ▸ hr'K)
  have hℓ₁_eq : leftSupportLine K x = line[ℝ, x, l] :=
    eq_line_of_finrank_one hl_line.1 hl_line.2.1 hl_mem hx_l_ne
  have hℓ₃_eq : thirdSupportLine K x = line[ℝ, y, r'] := by
    rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hx]
    exact eq_line_of_finrank_one hr'_line.1 hr'_line.2.1 hr'_mem hy_r'_ne
  have harea₂₁_pos : 0 < areaForm u₂ u₁ := by
    have hnn : 0 ≤ areaForm u₂ u₁ := by
      have h0 := hr_sup l hlK
      rw [show x - r = (-dist x r) • u₂ by rw [← neg_sub, hrx_eq, neg_smul],
        show l - r = dist x l • u₁ - dist x r • u₂ by rw [← hlx_eq, ← hrx_eq]; abel,
        areaForm_neg_smul_sub_smul] at h0
      nlinarith [mul_pos hdxr_pos hdxl_pos]
    refine hnn.lt_of_ne' fun h0 ↦ hx.notMem ?_
    have hl_in : l ∈ rightSupportLine K x := by
      have hr_line := isRightSupportLineThrough_iff.mp
        (rightSupportLine_spec hKc hKv hKne hx.notMem)
      rw [eq_line_of_finrank_one hr_line.1 hr_line.2.1 hr_mem hsbtw_xry.left_ne,
        mem_line_iff_areaForm_eq_zero hsbtw_xry.left_ne, hrx_eq, hlx_eq,
        areaForm_smul_pair, h0, mul_zero]
    have hxl : l = x := mem_singleton_iff.mp (by
      rw [← leftSupportLine_inter_rightSupportLine_eq_singleton
        hKc hKv hKne hx.notMem hx.not_collinear]
      exact ⟨hl_mem, hl_in⟩)
    exact hxl ▸ hlK
  have harea₂₃_pos : 0 < areaForm u₂ u₃ := by
    have hry_eq : r - y = (-dist r y) • u₂ := by
      rw [← neg_sub, hyr_eq, neg_smul]
    have hnn : 0 ≤ areaForm u₂ u₃ := by
      have h0 := hr'_sup r hrK
      rw [show y - r' = (-dist y r') • u₃ by rw [← neg_sub, hr'y_eq, neg_smul],
        show r - r' = (-dist r y) • u₂ - dist y r' • u₃ by rw [← hry_eq, ← hr'y_eq]; abel,
        areaForm_neg_smul_sub_smul, stdPlaneOrientation.areaForm_swap u₃ u₂] at h0
      nlinarith [mul_pos hdyr'_pos hdry_pos]
    refine hnn.lt_of_ne' fun h0 ↦ hy.notMem ?_
    have hr'_in : r' ∈ leftSupportLine K y := by
      have hl_y := isLeftSupportLineThrough_iff.mp
        (leftSupportLine_spec hKc hKv hKne hy.notMem)
      have hr_in_ly : r ∈ leftSupportLine K y := by
        rw [leftSupportLine_outerLengthBilliard hKc hKv hKne hx]; exact hr_mem
      rw [eq_line_of_finrank_one hl_y.1 hl_y.2.1 hr_in_ly hsbtw_xry.right_ne,
        mem_line_iff_areaForm_eq_zero hsbtw_xry.right_ne, hry_eq, hr'y_eq,
        areaForm_smul_pair, h0, mul_zero]
    have hyr' : r' = y := mem_singleton_iff.mp (by
      rw [← leftSupportLine_inter_rightSupportLine_eq_singleton
        hKc hKv hKne hy.notMem hy.not_collinear]
      exact ⟨hr'_in, hr'_mem⟩)
    exact hyr' ▸ hr'K
  have hl3_fr : Module.finrank ℝ (thirdSupportLine K x).direction = 1 := by
    rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hx]; exact hr'_line.1
  obtain ⟨f, hf_inter, hang_f, hw_flx, hw_fr'y⟩ := obtuse_triangle_geom hl_line.1 hl3_fr
    hℓ₁_eq hℓ₃_eq (leftSupportLine_ne_thirdSupportLine hKc hKv hKne hx)
    hdxr_pos hdxl_pos hdry_pos hdyr'_pos hu₁_norm hu₂_norm hu₃_norm
    hrx_eq hlx_eq hr'y_eq hyr_eq hyx_eq harea₂₁_pos harea₂₃_pos hα_le hβ_le
    (hr'_sup l hlK) (hl_sup r' hr'K)
  have hf_virt : virtualEndpoint Q x = f := by
    by_cases hst : IsSteady Q x
    · have hl_r' : l = r' := congrArg Q hst
      have hl_mem3 : l ∈ thirdSupportLine K x := by
        rw [hl_r', ← rightSupportLine_outerLengthBilliard hKc hKv hKne hx]; exact hr'_mem
      have hlf : l = f := mem_singleton_iff.mp (hf_inter ▸ ⟨hl_mem, hl_mem3⟩)
      exact (virtualEndpoint_of_isSteady hst).trans hlf
    · exact virtualEndpoint_eq_of_inter_eq_singleton
        (not_isSteady_iff_isUnsteady.mp hst) hf_inter
  exact ⟨hf_virt ▸ hf_inter, hf_virt ▸ hang_f, hf_virt ▸ hw_flx, hf_virt ▸ hw_fr'y⟩

/-- At any far-field point (`5 * diam ≤ ‖x‖`), `leftSupportLine` and `thirdSupportLine` intersect
uniquely at `virtualEndpoint Q x`. -/
theorem leftSupportLine_inter_thirdSupportLine_eq_singleton :
    (leftSupportLine (Q.hull ℝ) x : Set Plane) ∩
      (thirdSupportLine (Q.hull ℝ) x : Set Plane) = {virtualEndpoint Q x} :=
  (obtuse_core hQ h0 hx hy hx_norm).1

/-- **Lemma 3.5** (`lem:obtuse`, `fourth_polygons.tex:512-516`): if `‖x‖ ≥ 5d`, then
`∠ x f_i T(x) ≥ 2π / 3`. -/
theorem two_mul_pi_div_three_le_angle_virtualEndpoint :
    2 * Real.pi / 3 ≤ EuclideanGeometry.angle x (virtualEndpoint Q x)
      (outerLengthBilliard (Q.hull ℝ) x) :=
  (obtuse_core hQ h0 hx hy hx_norm).2.1

/-- `Q (leftVertex Q x)` lies weakly between `virtualEndpoint Q x` and `x`. -/
theorem wbtw_virtualEndpoint_leftVertex :
    Wbtw ℝ (virtualEndpoint Q x) (Q (leftVertex Q x)) x :=
  (obtuse_core hQ h0 hx hy hx_norm).2.2.1

/-- `Q (rightVertex Q (T x))` lies weakly between `virtualEndpoint Q x` and `T x`. -/
theorem wbtw_virtualEndpoint_rightVertex_outerLengthBilliard :
    Wbtw ℝ (virtualEndpoint Q x)
      (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)))
      (outerLengthBilliard (Q.hull ℝ) x) :=
  (obtuse_core hQ h0 hx hy hx_norm).2.2.2

private lemma inner_virtualEndpoint_nonpos :
    inner ℝ (Q (leftVertex Q x) - virtualEndpoint Q x)
      (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)) - virtualEndpoint Q x) ≤ 0 := by
  set f := virtualEndpoint Q x
  set l := Q (leftVertex Q x)
  set r' := Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))
  set y := outerLengthBilliard (Q.hull ℝ) x
  obtain ⟨a, ⟨ha0, -⟩, hal⟩ := wbtw_virtualEndpoint_leftVertex hQ h0 hx hy hx_norm
  obtain ⟨b, ⟨hb0, -⟩, hbr'⟩ :=
    wbtw_virtualEndpoint_rightVertex_outerLengthBilliard hQ h0 hx hy hx_norm
  have hlf : l - f = a • (x - f) := by
    dsimp [l, f]
    rw [← hal, AffineMap.lineMap_apply_module', add_sub_cancel_right]
  have hr'f : r' - f = b • (y - f) := by
    dsimp [r', f]
    rw [← hbr', AffineMap.lineMap_apply_module', add_sub_cancel_right]
  have hang := two_mul_pi_div_three_le_angle_virtualEndpoint hQ h0 hx hy hx_norm
  have hcos_nonpos : Real.cos (EuclideanGeometry.angle x f y) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos])
      (le_trans (EuclideanGeometry.angle_le_pi x f y) (by linarith [Real.pi_pos]))
  have hinner_xy : inner ℝ (x - f) (y - f) ≤ 0 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hcos_nonpos
    have hmul := mul_nonpos_of_nonpos_of_nonneg hcos_nonpos
      (mul_nonneg (norm_nonneg (x - f)) (norm_nonneg (y - f)))
    rwa [InnerProductGeometry.cos_angle_mul_norm_mul_norm] at hmul
  rw [hlf, hr'f, real_inner_smul_left, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos ha0 (mul_nonpos_of_nonneg_of_nonpos hb0 hinner_xy)

/-- Focal-shift bound `|f_i l_i| ≤ |l_i r_{i+1}|`. -/
theorem dist_virtualEndpoint_leftVertex_le :
    dist (virtualEndpoint Q x) (Q (leftVertex Q x)) ≤
      dist (Q (leftVertex Q x)) (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) :=
  dist_le_of_inner_sub_nonpos (inner_virtualEndpoint_nonpos hQ h0 hx hy hx_norm)

/-- Focal-shift bound `|f_i r_{i+1}| ≤ |l_i r_{i+1}|` (`eq:focal_move`). -/
theorem dist_virtualEndpoint_rightVertex_outerLengthBilliard_le :
    dist (virtualEndpoint Q x) (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) ≤
      dist (Q (leftVertex Q x)) (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) := by
  rw [dist_comm (Q (leftVertex Q x))]
  exact dist_le_of_inner_sub_nonpos
    ((real_inner_comm _ _).trans_le (inner_virtualEndpoint_nonpos hQ h0 hx hy hx_norm))

/-- Bound `|f_i r_i| ≤ 2d` (`fourth_polygons.tex:720`). -/
theorem dist_virtualEndpoint_rightVertex_le_two_mul_diam :
    dist (virtualEndpoint Q x) (Q (rightVertex Q x)) ≤ 2 * Metric.diam (Q.hull ℝ) := by
  calc dist (virtualEndpoint Q x) (Q (rightVertex Q x))
      ≤ dist (virtualEndpoint Q x) (Q (leftVertex Q x)) +
          dist (Q (leftVertex Q x)) (Q (rightVertex Q x)) := dist_triangle _ _ _
    _ ≤ dist (Q (leftVertex Q x)) (Q (rightVertex Q (outerLengthBilliard (Q.hull ℝ) x))) +
          dist (Q (leftVertex Q x)) (Q (rightVertex Q x)) := by
        gcongr; exact dist_virtualEndpoint_leftVertex_le hQ h0 hx hy hx_norm
    _ ≤ Metric.diam (Q.hull ℝ) + Metric.diam (Q.hull ℝ) :=
        add_le_add (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _)
          (Q.apply_mem_hull ℝ _))
          (Metric.dist_le_diam_of_mem Q.isBounded_hull (Q.apply_mem_hull ℝ _)
            (Q.apply_mem_hull ℝ _))
    _ = 2 * Metric.diam (Q.hull ℝ) := by ring

end ObtuseBounds

end VirtualEndpointAndObtuse

end Papers.arxiv_2510_11869
