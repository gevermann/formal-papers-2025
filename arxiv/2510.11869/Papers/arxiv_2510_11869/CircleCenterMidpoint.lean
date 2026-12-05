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

public import Mathlib.Geometry.Euclidean.PerpBisector
public import Papers.arxiv_2510_11869.PolygonalVertices

/-!
# Reverse Non-Singularity, Preimage Injectivity, and Circle-Center Midpoints

This module formalizes preimage injectivity of the polygonal outer length billiard map and the
perpendicular-bisector midpoint theorem for forward and reverse auxiliary circle centers
(`prop:mid`, Section 4 `sec:centers`, `fourth_polygons.tex:823-871`) from Lael Edwards-Costa,
*Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms:

* **Reverse non-singularity & injectivity**: `IsReverseNonsingular`,
  `rightVertex_preimage_eq_leftVertex`, `outerLengthBilliard_hull_injOn`,
  `existsUnique_preimage_of_isReverseNonsingular`.
* **Circle-center midpoints (`prop:mid`)**: `midpoint_circleCenter_mem_perpBisector`,
  `exists_ne_midpoint_circleCenter_mem_perpBisector`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean, Projection, and Perpendicular-Bisector Helpers -/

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

private lemma areaForm_perpVec_left (u v : Plane) : areaForm (perpVec u) v = -inner ℝ u v := by
  rw [stdPlaneOrientation_areaForm_apply, perpVec_zero, perpVec_one, inner_fin2]; ring

private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u, show ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 by
    rw [norm_sq_fin2, norm_sq_fin2, perpVec_zero, perpVec_one]; ring]

private lemma areaForm_cramer (u v w : Plane) :
    areaForm u v • w = areaForm w v • u + areaForm u w • v := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stdPlaneOrientation_areaForm_apply] <;> ring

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

private lemma inner_midpoint_perpBisector_calc {cp cm x vp vm up um : Plane} {lp lm : ℝ}
    (hum : ‖um‖ = 1) (hup : ‖up‖ = 1) (hvp : vp - x = lp • up) (hvm : vm - x = lm • um)
    (hcp_p : inner ℝ (cp - x) up = lp) (hcp_m : inner ℝ (cp - x) um = -lp)
    (hcm_m : inner ℝ (cm - x) um = lm) (hcm_p : inner ℝ (cm - x) up = -lm) :
    inner ℝ ((cp + cm) - (vm + vp)) (vp - vm) = 0 := by
  have hvp' : inner ℝ (vp - x) up = lp ∧ inner ℝ (vp - x) um = lp * inner ℝ um up := by
    rw [hvp, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hup,
      one_pow, mul_one, real_inner_comm up um]; exact ⟨rfl, rfl⟩
  have hvm' : inner ℝ (vm - x) um = lm ∧ inner ℝ (vm - x) up = lm * inner ℝ um up := by
    rw [hvm, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hum,
      one_pow, mul_one]; exact ⟨rfl, rfl⟩
  have expand (w : Plane) : inner ℝ ((cp + cm) - (vm + vp)) w =
      inner ℝ (cp - x) w + inner ℝ (cm - x) w - inner ℝ (vp - x) w - inner ℝ (vm - x) w := by
    rw [show (cp + cm) - (vm + vp) = (cp - x) + (cm - x) - (vp - x) - (vm - x) by abel,
      inner_sub_left, inner_sub_left, inner_add_left]
  rw [show vp - vm = lp • up - lm • um by rw [← hvp, ← hvm]; abel, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, expand up, expand um,
    hcp_p, hcm_p, hvp'.1, hvm'.2, hcp_m, hcm_m, hvp'.2, hvm'.1]
  ring

/-! ### Forward and Reverse Circle Centers and Perpendicular Bisectors (`prop:mid`) -/

section CircleCenterMidpoint

variable {n : ℕ}

/-- Both forward and reverse outer length billiard maps are defined at `x` for polygon `Q`. -/
def IsReverseNonsingular (Q : Polygon Plane n) (x : Plane) : Prop :=
  IsOneStepNonsingular (Q.hull ℝ) x ∧
    ∃ x_prev, IsOneStepNonsingular (Q.hull ℝ) x_prev ∧
      outerLengthBilliard (Q.hull ℝ) x_prev = x

/-- Definitional expansion of `IsReverseNonsingular`. -/
theorem isReverseNonsingular_def (Q : Polygon Plane n) (x : Plane) :
    IsReverseNonsingular Q x = (IsOneStepNonsingular (Q.hull ℝ) x ∧
      ∃ x_prev, IsOneStepNonsingular (Q.hull ℝ) x_prev ∧
        outerLengthBilliard (Q.hull ℝ) x_prev = x) := by
  rfl

/-- Characterization of `IsReverseNonsingular`. -/
@[simp] theorem isReverseNonsingular_iff {Q : Polygon Plane n} {x : Plane} :
    IsReverseNonsingular Q x ↔ IsOneStepNonsingular (Q.hull ℝ) x ∧
      ∃ x_prev, IsOneStepNonsingular (Q.hull ℝ) x_prev ∧
        outerLengthBilliard (Q.hull ℝ) x_prev = x := by
  exact Iff.rfl

/-- Preimage transition identity: if `T(x_prev) = x`, then
`rightVertex Q x_prev = leftVertex Q x`. -/
theorem rightVertex_preimage_eq_leftVertex [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev : Plane}
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x) :
    rightVertex Q x_prev = leftVertex Q x :=
  hprev ▸ (leftVertex_outerLengthBilliard hQ hx_prev).symm

/-- Preimage distinctness: if `T(x_prev) = x`, then `rightVertex Q x_prev ≠ rightVertex Q x`. -/
theorem rightVertex_preimage_ne_rightVertex [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev : Plane}
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x) :
    rightVertex Q x_prev ≠ rightVertex Q x := by
  rw [rightVertex_preimage_eq_leftVertex hQ hx_prev hprev]
  exact leftVertex_ne_rightVertex hQ (hprev ▸ outerLengthBilliard_notMem Q.isCompact_hull
    (Q.convex_hull ℝ) (hull_nonempty hQ) hx_prev)

private lemma preimage_circleCenter_projections [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev q₂ : Plane}
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x)
    (hq₂ : q₂ ∈ Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane)) :
    let v_m := Q (leftVertex Q x)
    let u_m := (dist x v_m)⁻¹ • (v_m - x)
    let u_p := (dist x q₂)⁻¹ • (q₂ - x)
    inner ℝ (circleCenter (Q.hull ℝ) x_prev - x) u_m = dist x v_m ∧
      inner ℝ (circleCenter (Q.hull ℝ) x_prev - x) u_p = -dist x v_m := by
  dsimp only
  set K := Q.hull ℝ
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  set v_m := Q (leftVertex Q x)
  set u_m := (dist x v_m)⁻¹ • (v_m - x)
  set u_p := (dist x q₂)⁻¹ • (q₂ - x)
  have hxo : x ∉ K := hprev ▸ outerLengthBilliard_notMem hKc hKv hKne hx_prev
  have hxnc : ¬ Collinear ℝ (insert x K) :=
    not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x
  have hp_prev : rightTouchPoint K x_prev = v_m := by
    rw [← apply_rightVertex_eq_rightTouchPoint hQ hx_prev,
      rightVertex_preimage_eq_leftVertex hQ hx_prev hprev]
  have hsbtw : Sbtw ℝ x_prev v_m x := by
    have h0 := sbtw_outerLengthBilliard hKc hKv hKne hx_prev
    dsimp only [K] at hp_prev hprev
    rwa [hp_prev, hprev] at h0
  have hlm_pos : 0 < dist x v_m := dist_pos.mpr hsbtw.right_ne
  have hxq₂_pos : 0 < dist x q₂ := dist_pos.mpr fun h ↦ hxo (h ▸ hq₂.1)
  have hu_m : ‖u_m‖ = 1 := unit_smul_sub_norm hsbtw.right_ne
  have hu_p : ‖u_p‖ = 1 := unit_smul_sub_norm (dist_pos.mp hxq₂_pos)
  have hu_prev : (dist x_prev v_m)⁻¹ • (v_m - x_prev) = -u_m := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hxv, -⟩ := sbtw_sub_eq_smul hsbtw
    have hc_pos : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ1) hθ0
    have hsub : x - v_m = ((1 - θ) / θ) • (v_m - x_prev) := by
      rw [hxv, neg_smul, ← smul_neg, neg_sub]
    have hnorm : dist x v_m = (1 - θ) / θ * dist x_prev v_m := by
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hc_pos.le, dist_comm, dist_eq_norm]
    have hsm : ((1 - θ) / θ * dist x_prev v_m)⁻¹ • (((1 - θ) / θ) • (v_m - x_prev)) =
        (dist x_prev v_m)⁻¹ • (v_m - x_prev) := by
      rw [smul_smul, mul_inv, mul_comm ((1 - θ) / θ)⁻¹, mul_assoc, inv_mul_cancel₀ hc_pos.ne',
        mul_one]
    dsimp only [u_m]
    rw [show v_m - x = -(x - v_m) by abel, hsub, hnorm, smul_neg, hsm, neg_neg]
  set ρ := auxRadius K x_prev
  have hρ_pos : 0 < ρ :=
    auxRadius_pos hKc hKv hKne hx_prev.notMem hx_prev.not_collinear
  have hC_sub : circleCenter K x_prev - x = dist x v_m • u_m + ρ • perpVec u_m := by
    rw [circleCenter_def]; dsimp only
    rw [hp_prev, hu_prev]
    have hperp : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(-u_m) 1, (-u_m) 0] = -perpVec u_m := by
      ext i; fin_cases i <;> simp [perpVec]
    rw [hperp, smul_neg, sub_neg_eq_add, add_sub_right_comm, ← sub_eq_dist_smul hlm_pos]
  have him : inner ℝ (circleCenter K x_prev - x) u_m = dist x v_m := by
    have hu_sq : inner ℝ u_m u_m = 1 := by rw [real_inner_self_eq_norm_sq, hu_m, one_pow]
    rw [hC_sub, inner_add_left, real_inner_smul_left, hu_sq, mul_one, real_inner_smul_left,
      inner_perpVec_left, Orientation.areaForm_apply_self, mul_zero, add_zero]
  refine ⟨him, ?_⟩
  have hr_eq : rightSupportLine K x = thirdSupportLine K x_prev := by
    dsimp only [K] at hprev ⊢
    rw [← hprev]
    exact rightSupportLine_outerLengthBilliard hKc hKv hKne hx_prev
  obtain ⟨t₃, ht₃⟩ := (isCommonSupportLine_iff.mp
    (isCommonSupportLine_thirdSupportLine hKc hKv hKne hx_prev)).2
  rw [← hr_eq] at ht₃
  have ht₂ := isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hx_prev.notMem
    hx_prev.not_collinear
  rw [hp_prev] at ht₂
  have hx_rprev : x ∈ rightSupportLine K x_prev := by
    rw [← leftSupportLine_outerLengthBilliard hKc hKv hKne hx_prev, hprev]
    exact (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)).2.1
  have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hxo)
  have hdist_t₃ : dist x t₃ = dist x v_m := by
    simpa [dist_comm] using ht₃.dist_eq_of_mem_of_mem ht₂ hr_spec.2.1 hx_rprev
  have ht₃_line : t₃ ∈ line[ℝ, x, q₂] :=
    (eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hq₂.2 (dist_pos.mp hxq₂_pos)) ▸ ht₃.mem_space
  have ht₃_area : areaForm u_p (t₃ - x) = 0 := by
    have h0 := (mem_line_iff_areaForm_eq_zero (dist_pos.mp hxq₂_pos)).mp ht₃_line
    rw [sub_eq_dist_smul hxq₂_pos, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hxq₂_pos.ne'
  set α := inner ℝ u_p (t₃ - x)
  have ht₃_eq : t₃ - x = α • u_p := by
    have hs := smul_of_areaForm_eq_zero (fun h0 ↦ by rw [h0, norm_zero] at hu_p; norm_num at hu_p)
      ht₃_area
    rwa [hu_p, one_pow, div_one] at hs
  have hα_abs : |α| = dist x v_m := by
    rw [← hdist_t₃, dist_comm, dist_eq_norm, ht₃_eq, norm_smul, hu_p, mul_one, Real.norm_eq_abs]
  have hα_ne : α ≠ 0 := fun h0 ↦ hlm_pos.ne' (by simpa [h0] using hα_abs.symm)
  have horth : inner ℝ u_p (t₃ - circleCenter K x_prev) = 0 := by
    have h1 := ht₃.inner_left_eq_zero_of_mem hr_spec.2.1
    rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center, show x - t₃ = (-α) • u_p by
        rw [← neg_sub, ht₃_eq, neg_smul],
      real_inner_smul_left, mul_eq_zero] at h1
    exact h1.resolve_left (neg_ne_zero.mpr hα_ne)
  have hip_eq_α : inner ℝ (circleCenter K x_prev - x) u_p = α := by
    rw [show t₃ - circleCenter K x_prev = α • u_p - (circleCenter K x_prev - x) by
        rw [← ht₃_eq]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_p, one_pow, mul_one,
      sub_eq_zero, real_inner_comm] at horth
    exact horth.symm
  have harea_mp_neg : areaForm u_m u_p < 0 := by
    have hl_sup := (isLeftSupportLineThrough_iff.mp
      (leftSupportLine_spec hKc hKv hKne hxo)).2.2.2 v_m
        ⟨Q.apply_mem_hull ℝ _, apply_leftVertex_mem_leftSupportLine hQ hxo⟩ q₂ hq₂.1
    have hle : areaForm u_m u_p ≤ 0 := by
      rw [show x - v_m = (-dist x v_m) • u_m by rw [← neg_sub, sub_eq_dist_smul hlm_pos, neg_smul],
        show q₂ - v_m = dist x q₂ • u_p - dist x v_m • u_m by
          rw [← sub_eq_dist_smul hxq₂_pos, ← sub_eq_dist_smul hlm_pos]; abel,
        areaForm_neg_smul_sub_smul] at hl_sup
      have hprod : 0 < dist x v_m * dist x q₂ := mul_pos hlm_pos hxq₂_pos
      by_contra hpos; push Not at hpos
      linarith [mul_pos hprod hpos]
    refine hle.lt_of_ne fun h0 ↦ hxo ?_
    have hl_line := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
    have hq₂_left : q₂ ∈ leftSupportLine K x := by
      rw [eq_line_of_finrank_one hl_line.1 hl_line.2.1 (apply_leftVertex_mem_leftSupportLine hQ hxo)
          hsbtw.right_ne,
        mem_line_iff_areaForm_eq_zero hsbtw.right_ne, sub_eq_dist_smul hlm_pos,
        sub_eq_dist_smul hxq₂_pos, areaForm_smul_pair, h0, mul_zero]
    have hq₂x : q₂ = x := mem_singleton_iff.mp (by
      rw [← leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc]
      exact ⟨hq₂_left, hq₂.2⟩)
    exact hq₂x ▸ hq₂.1
  have hinner_mp_le : inner ℝ u_m u_p ≤ 1 := by
    have := inner_sq_add_areaForm_sq u_m u_p
    rw [hu_m, hu_p, one_pow, mul_one] at this
    nlinarith [sq_nonneg (inner ℝ u_m u_p - 1)]
  have hip_lt : inner ℝ (circleCenter K x_prev - x) u_p < dist x v_m := by
    rw [hC_sub, inner_add_left,
      show inner ℝ (dist x v_m • u_m) u_p = dist x v_m * inner ℝ u_m u_p from
        real_inner_smul_left ..,
      show inner ℝ (ρ • perpVec u_m) u_p = ρ * inner ℝ (perpVec u_m) u_p from
        real_inner_smul_left ..,
      inner_perpVec_left]
    linarith [mul_le_of_le_one_right hlm_pos.le hinner_mp_le,
      mul_neg_of_pos_of_neg hρ_pos harea_mp_neg]
  rcases abs_cases α with ⟨h1, _⟩ | ⟨h1, _⟩
  · exfalso; linarith
  · linarith

/-- Injectivity of `outerLengthBilliard (Q.hull ℝ)` on the one-step non-singular set. -/
theorem outerLengthBilliard_hull_injOn {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    Set.InjOn (outerLengthBilliard (Q.hull ℝ)) {z | IsOneStepNonsingular (Q.hull ℝ) z} := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  set K := Q.hull ℝ
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  intro z₁ hz₁ z₂ hz₂ heq
  set x := outerLengthBilliard K z₁
  have heq₂ : outerLengthBilliard K z₂ = x := heq.symm
  have hxo : x ∉ K := outerLengthBilliard_notMem hKc hKv hKne hz₁
  have hxnc : ¬ Collinear ℝ (insert x K) :=
    not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x
  have hr₁₂ : rightSupportLine K z₁ = rightSupportLine K z₂ := by
    dsimp only [K, x] at heq ⊢
    rw [← leftSupportLine_outerLengthBilliard hKc hKv hKne hz₁,
      ← leftSupportLine_outerLengthBilliard hKc hKv hKne hz₂, heq]
  set p := rightTouchPoint K z₁
  have hp_mem₂ : p ∈ K ∩ (rightSupportLine K z₂ : Set Plane) :=
    ⟨rightTouchPoint_mem_K hKc hKv hKne hz₁.notMem,
      hr₁₂ ▸ rightTouchPoint_mem_rightSupportLine hKc hKv hKne hz₁.notMem⟩
  have hp_eq₂ : p = rightTouchPoint K z₂ := eq_rightTouchPoint_of_mem hKc hKv hKne hz₂ hp_mem₂
  have hp_eq_vm : p = Q (leftVertex Q x) := by
    dsimp only [p, K, x]
    rw [← apply_rightVertex_eq_rightTouchPoint hQ hz₁,
      rightVertex_preimage_eq_leftVertex hQ hz₁ rfl]
  set q₂ := Q (rightVertex Q x)
  have hq₂ : q₂ ∈ K ∩ (rightSupportLine K x : Set Plane) :=
    ⟨Q.apply_mem_hull ℝ _, apply_rightVertex_mem_rightSupportLine hQ hxo⟩
  set u_m := (dist x p)⁻¹ • (p - x)
  set u_p := (dist x q₂)⁻¹ • (q₂ - x)
  have hp_ne : x ≠ p := fun h ↦ hxo (h ▸ rightTouchPoint_mem_K hKc hKv hKne hz₁.notMem)
  have hq₂_ne : x ≠ q₂ := fun h ↦ hxo (h ▸ hq₂.1)
  have harea_ne : areaForm u_m u_p ≠ 0 := fun h0 ↦ hxo (by
    have hl := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
    have hq₂_l : q₂ ∈ leftSupportLine K x := by
      rw [eq_line_of_finrank_one hl.1 hl.2.1 (hp_eq_vm ▸
          apply_leftVertex_mem_leftSupportLine hQ hxo) hp_ne,
        mem_line_iff_areaForm_eq_zero hp_ne, sub_eq_dist_smul (dist_pos.mpr hp_ne),
        sub_eq_dist_smul (dist_pos.mpr hq₂_ne), areaForm_smul_pair, h0, mul_zero]
    have hxq₂ : q₂ = x := mem_singleton_iff.mp (by
      rw [← leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc]
      exact ⟨hq₂_l, hq₂.2⟩)
    exact hxq₂ ▸ hq₂.1)
  have hproj₁ := preimage_circleCenter_projections hQ hz₁ rfl hq₂
  have hproj₂ := preimage_circleCenter_projections hQ hz₂ heq₂ hq₂
  rw [← hp_eq_vm] at hproj₁ hproj₂
  set dC := circleCenter K z₁ - circleCenter K z₂
  have hdC_sub : dC = (circleCenter K z₁ - x) - (circleCenter K z₂ - x) := by
    dsimp only [dC]; abel
  have hdC_m : inner ℝ u_m dC = 0 := by
    rw [real_inner_comm, hdC_sub, inner_sub_left, hproj₁.1, hproj₂.1, sub_self]
  have hdC_p : inner ℝ u_p dC = 0 := by
    rw [real_inner_comm, hdC_sub, inner_sub_left, hproj₁.2, hproj₂.2, sub_self]
  have hC_eq : circleCenter K z₁ = circleCenter K z₂ := sub_eq_zero.mp <| by
    have hc := areaForm_cramer (perpVec u_m) (perpVec u_p) dC
    have harea_perp : areaForm (perpVec u_m) (perpVec u_p) = areaForm u_m u_p := by
      simp only [stdPlaneOrientation_areaForm_apply, perpVec_zero, perpVec_one]; ring
    rw [harea_perp, areaForm_perpVec_left,
      stdPlaneOrientation.areaForm_swap dC (perpVec u_p), areaForm_perpVec_left,
      hdC_m, hdC_p] at hc
    simp only [neg_zero, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_left harea_ne
  have hρ_eq : auxRadius K z₁ = auxRadius K z₂ := by
    have hm₁ := (isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hz₁.notMem
      hz₁.not_collinear).mem_sphere
    have hm₂ := (isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hz₂.notMem
      hz₂.not_collinear).mem_sphere
    rw [mem_sphere, auxCircle_center, auxCircle_radius] at hm₁ hm₂
    rw [← hm₁, ← hm₂, ← hp_eq₂, hC_eq]
  have hcirc_eq : auxCircle K z₁ = auxCircle K z₂ :=
    Sphere.ext (by rw [auxCircle_center, auxCircle_center, hC_eq])
      (by rw [auxCircle_radius, auxCircle_radius, hρ_eq])
  have hmem_common : leftSupportLine K z₁ ∈
      ({leftSupportLine K z₂, rightSupportLine K z₂, thirdSupportLine K z₂} :
        Set (AffineSubspace ℝ Plane)) := by
    rw [← commonSupportLines_auxCircle_eq hKc hKv hKne hz₂, mem_ofPred, ← hcirc_eq]
    exact isCommonSupportLine_leftSupportLine hKc hKv hKne hz₁.notMem hz₁.not_collinear
  rcases hmem_common with hl_eq | hr_eq | h3_eq
  · have hz₁_in₂ : z₁ ∈ (leftSupportLine K z₂ : Set Plane) ∩ (rightSupportLine K z₂ : Set Plane) :=
      ⟨hl_eq ▸ (isLeftSupportLineThrough_iff.mp
          (leftSupportLine_spec hKc hKv hKne hz₁.notMem)).2.1,
        hr₁₂ ▸ (isRightSupportLineThrough_iff.mp
          (rightSupportLine_spec hKc hKv hKne hz₁.notMem)).2.1⟩
    rw [leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hz₂.notMem
      hz₂.not_collinear] at hz₁_in₂
    exact hz₁_in₂
  · exact absurd (hr_eq.trans hr₁₂.symm)
      (leftSupportLine_ne_rightSupportLine hKc hKv hKne hz₁.notMem hz₁.not_collinear)
  · exfalso
    have h3_eq' : leftSupportLine K z₁ = rightSupportLine K x := by
      rw [h3_eq, ← rightSupportLine_outerLengthBilliard hKc hKv hKne hz₂, heq₂]
    have hz₁_in_x : z₁ ∈ (leftSupportLine K x : Set Plane) ∩ (rightSupportLine K x : Set Plane) :=
      ⟨by rw [leftSupportLine_outerLengthBilliard hKc hKv hKne hz₁]
          exact (isRightSupportLineThrough_iff.mp
            (rightSupportLine_spec hKc hKv hKne hz₁.notMem)).2.1,
        h3_eq' ▸ (isLeftSupportLineThrough_iff.mp
          (leftSupportLine_spec hKc hKv hKne hz₁.notMem)).2.1⟩
    rw [leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc,
      mem_singleton_iff] at hz₁_in_x
    exact (sbtw_outerLengthBilliard hKc hKv hKne hz₁).left_ne_right hz₁_in_x

/-- Unique preimage existence under `IsReverseNonsingular Q x`. -/
theorem existsUnique_preimage_of_isReverseNonsingular {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane}
    (h : IsReverseNonsingular Q x) :
    ∃! x_prev, IsOneStepNonsingular (Q.hull ℝ) x_prev ∧
      outerLengthBilliard (Q.hull ℝ) x_prev = x := by
  rcases h.2 with ⟨x₀, hx₀, heq₀⟩
  exact ⟨x₀, ⟨hx₀, heq₀⟩, fun x₁ ⟨hx₁, heq₁⟩ ↦
    outerLengthBilliard_hull_injOn hQ hx₁ hx₀ (heq₁.trans heq₀.symm)⟩

/-- Midpoint between forward and reverse auxiliary circle centers lies on the perpendicular
bisector of `Q (rightVertex Q x_prev)` and `Q (rightVertex Q x)` (`prop:mid`). -/
theorem midpoint_circleCenter_mem_perpBisector [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x) :
    midpoint ℝ (circleCenter (Q.hull ℝ) x) (circleCenter (Q.hull ℝ) x_prev) ∈
      AffineSubspace.perpBisector (Q (rightVertex Q x_prev)) (Q (rightVertex Q x)) := by
  set K := Q.hull ℝ
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  set v_m := Q (rightVertex Q x_prev)
  set v_p := Q (rightVertex Q x)
  have hvm_left : v_m = Q (leftVertex Q x) :=
    congrArg Q (rightVertex_preimage_eq_leftVertex hQ hx_prev hprev)
  have hvp_touch : v_p = rightTouchPoint K x := apply_rightVertex_eq_rightTouchPoint hQ hx
  set l_m := dist x v_m
  set l_p := dist x v_p
  have hlm_pos : 0 < l_m := dist_pos.mpr fun h ↦ hx.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have hlp_pos : 0 < l_p := dist_pos.mpr fun h ↦ hx.notMem (h ▸ Q.apply_mem_hull ℝ _)
  set u_m := l_m⁻¹ • (v_m - x)
  set u_p := l_p⁻¹ • (v_p - x)
  have hum_norm : ‖u_m‖ = 1 := unit_smul_sub_norm (dist_pos.mp hlm_pos)
  have hup_norm : ‖u_p‖ = 1 := unit_smul_sub_norm (dist_pos.mp hlp_pos)
  have hvm_sub : v_m - x = l_m • u_m := sub_eq_dist_smul hlm_pos
  have hvp_sub : v_p - x = l_p • u_p := sub_eq_dist_smul hlp_pos
  have hCp_p : inner ℝ (circleCenter K x - x) u_p = l_p := by
    rw [circleCenter_def]; dsimp only
    rw [← hvp_touch]
    have hperp : inner ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u_p 1, u_p 0]) u_p = 0 := by
      change inner ℝ (perpVec u_p) u_p = 0
      rw [inner_perpVec_left, Orientation.areaForm_apply_self]
    rw [show v_p - auxRadius K x • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u_p 1, u_p 0] - x =
        (v_p - x) - auxRadius K x • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u_p 1, u_p 0] by
        abel,
      inner_sub_left, hvp_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, hup_norm,
      one_pow, mul_one, real_inner_smul_left, hperp, mul_zero, sub_zero]
  have hCp_m : inner ℝ (circleCenter K x - x) u_m = -l_p := by
    have hvm_inter : v_m ∈ K ∩ (leftSupportLine K x : Set Plane) :=
      hvm_left ▸ apply_leftVertex_mem_inter hQ hx.notMem
    have ht₁ := isTangentAt_leftSupportLine_auxCircle hKc hKv hKne hx.notMem
      hx.not_collinear hvm_inter
    rw [← hvp_touch] at ht₁
    have hx_l := (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx.notMem)).2.1
    have horth := ht₁.inner_left_eq_zero_of_mem hx_l
    rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center, sub_sub_cancel] at horth
    have hmul : l_p * inner ℝ u_m ((x - l_p • u_m) - circleCenter K x) = 0 := by
      change inner ℝ (l_p • u_m) ((x - l_p • u_m) - circleCenter K x) = 0 at horth
      rwa [real_inner_smul_left] at horth
    have h0 := (mul_eq_zero.mp hmul).resolve_left hlp_pos.ne'
    have h1 : -inner ℝ (circleCenter K x - x) u_m - l_p = 0 := by
      have hvec : (x - l_p • u_m) - circleCenter K x =
          -(circleCenter K x - x) - l_p • u_m := by abel
      rw [hvec, inner_sub_right, inner_neg_right, real_inner_comm (circleCenter K x - x) u_m]
        at h0
      have h2 : inner ℝ u_m (l_p • u_m) = l_p := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hum_norm, one_pow, mul_one]
      rwa [h2] at h0
    linarith
  have hq₂ : v_p ∈ K ∩ (rightSupportLine K x : Set Plane) :=
    ⟨Q.apply_mem_hull ℝ _, apply_rightVertex_mem_rightSupportLine hQ hx.notMem⟩
  have hCm := preimage_circleCenter_projections hQ hx_prev hprev hq₂
  rw [← hvm_left] at hCm
  rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero, vsub_eq_sub, vsub_eq_sub,
    midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, ← smul_sub,
    real_inner_smul_left, mul_eq_zero]
  right
  exact inner_midpoint_perpBisector_calc hum_norm hup_norm hvp_sub hvm_sub
    hCp_p hCp_m hCm.1 hCm.2

/-- Existential side-or-diagonal form (`prop:mid`): the midpoint between forward and reverse
auxiliary circle centers lies on the perpendicular bisector of two distinct vertices of `Q`. -/
theorem exists_ne_midpoint_circleCenter_mem_perpBisector {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x)
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x) :
    ∃ i j : Fin n, i ≠ j ∧
      midpoint ℝ (circleCenter (Q.hull ℝ) x) (circleCenter (Q.hull ℝ) x_prev) ∈
        AffineSubspace.perpBisector (Q i) (Q j) := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  exact ⟨rightVertex Q x_prev, rightVertex Q x,
    rightVertex_preimage_ne_rightVertex hQ hx_prev hprev,
    midpoint_circleCenter_mem_perpBisector hQ hx hx_prev hprev⟩

end CircleCenterMidpoint

end Papers.arxiv_2510_11869
