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

public import Papers.arxiv_2510_11869.PolygonalRegularity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Measure Zero of the Polygonal Singularity Set

Formalization of the Section 2.1 measure-zero claim (`fourth_polygons.tex:190-194`) from
`arXiv:2510.11869v1` under standard Lean axioms: for every strictly positively convex $n$-gon $Q$
in $\mathbb{R}^2$, the forward-singular exterior set `(Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ)`
has Lebesgue measure zero (`volume_compl_sdiff_nonsingularDomain_eq_zero`), proved by stratifying
the singular set by hitting time `singStep Q k`, showing `singStep Q 0` lies in a finite union of
lines, and transporting null sets backward across each visible-vertex branch via an explicit
differentiable inverse map.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Filter MeasureTheory MeasureTheory.Measure Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Frame, Preimage Geometry, and Differentiability Helpers -/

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

private lemma orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (w : Plane) :
    inner ℝ u w • u + inner ℝ (perpVec u) w • perpVec u = w := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, inner_fin2, perpVec_zero, perpVec_one] <;>
    first | linear_combination w 0 * hu2 | linear_combination w 1 * hu2

private lemma inner_linComb_perp {u : Plane} (hu : ‖u‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (a₁ • u + b₁ • perpVec u) (a₂ • u + b₂ • perpVec u) = a₁ * a₂ + b₁ * b₂ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  rw [inner_fin2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec_zero,
    perpVec_one]
  linear_combination (a₁ * a₂ + b₁ * b₂) * hu2

private lemma areaForm_linComb_perp {u : Plane} (hu : ‖u‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) :
    areaForm (a₁ • u + b₁ • perpVec u) (a₂ • u + b₂ • perpVec u) = a₁ * b₂ - b₁ * a₂ := by
  rw [← inner_perpVec_left]
  have hp : perpVec (a₁ • u + b₁ • perpVec u) = (-b₁) • u + a₁ • perpVec u := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        perpVec_zero, perpVec_one] <;> ring
  rw [hp, inner_linComb_perp hu]; ring

private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring

private noncomputable def unitRay (x z : Plane) : Plane := (dist x z)⁻¹ • (z - x)

private lemma norm_unitRay {x z : Plane} (hxz : x ≠ z) : ‖unitRay x z‖ = 1 := by
  rw [unitRay, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm x z,
    dist_eq_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz.symm))]

private lemma sub_eq_dist_smul_unitRay {x z : Plane} (hxz : x ≠ z) :
    z - x = dist x z • unitRay x z := by
  rw [unitRay, smul_smul, mul_inv_cancel₀ (dist_pos.mpr hxz).ne', one_smul]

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

private lemma supportHalfTanScale_eq_of_orthRadius_zero {ρ X Y s : ℝ} (hρ : 0 < ρ)
    (hY : 0 ≤ Y) (hs : 0 < s) (hq : (2 * ρ + Y) * s ^ 2 - 2 * ρ * X * s - ρ ^ 2 * Y = 0) :
    supportHalfTanScale ρ X Y = s := by
  have hden : 0 < 2 * ρ + Y := by linarith
  set D := 2 * ρ * Y + X ^ 2 + Y ^ 2; have hD : X ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hsq_id : ((2 * ρ + Y) * s - ρ * X) ^ 2 - (ρ * √D) ^ 2 = 0 := by
    rw [mul_pow, Real.sq_sqrt (le_trans (sq_nonneg X) hD)]; linear_combination (2 * ρ + Y) * hq
  have hpos : 0 ≤ (2 * ρ + Y) * s - ρ * X := by
    by_contra hneg; push Not at hneg
    have hX_le := le_trans (le_abs_self X) ((Real.sqrt_sq_eq_abs X).symm ▸ Real.sqrt_le_sqrt hD)
    nlinarith [mul_pos hden hs, mul_nonneg hρ.le (Real.sqrt_nonneg D)]
  rw [supportHalfTanScale_def, div_eq_iff hden.ne']
  linarith [(sq_eq_sq₀ hpos (mul_nonneg hρ.le (Real.sqrt_nonneg D))).mp (sub_eq_zero.mp hsq_id)]

private lemma preimage_circleCenter_props {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x x_prev q₂ : Plane}
    (hx_prev : IsOneStepNonsingular (Q.hull ℝ) x_prev)
    (hprev : outerLengthBilliard (Q.hull ℝ) x_prev = x)
    (hq₂ : q₂ ∈ Q.hull ℝ ∩ (rightSupportLine (Q.hull ℝ) x : Set Plane)) :
    let v_m := Q (leftVertex Q x)
    let u_m := unitRay x v_m
    let u_p := unitRay x q₂
    0 < dist x v_m ∧ 0 < dist x q₂ ∧ ‖u_m‖ = 1 ∧ ‖u_p‖ = 1 ∧
      0 < areaForm u_p u_m ∧ 0 < 1 + inner ℝ u_m u_p ∧
      circleCenter (Q.hull ℝ) x_prev - x =
        dist x v_m • u_m + auxRadius (Q.hull ℝ) x_prev • perpVec u_m ∧
      auxRadius (Q.hull ℝ) x_prev =
        dist x v_m * (1 + inner ℝ u_m u_p) / areaForm u_p u_m := by
  dsimp only
  set K := Q.hull ℝ
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  set v_m := Q (leftVertex Q x)
  set u_m := unitRay x v_m
  set u_p := unitRay x q₂
  have hxo : x ∉ K := hprev ▸ outerLengthBilliard_notMem hKc hKv hKne hx_prev
  have hxnc : ¬ Collinear ℝ (insert x K) :=
    not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x
  have hp_prev : rightTouchPoint K x_prev = v_m := by
    rw [← apply_rightVertex_eq_rightTouchPoint hQ hx_prev,
      ← leftVertex_outerLengthBilliard hQ hx_prev, hprev]
  have hsbtw : Sbtw ℝ x_prev v_m x := by
    have h0 := sbtw_outerLengthBilliard hKc hKv hKne hx_prev
    dsimp only [K] at hp_prev hprev
    rwa [hp_prev, hprev] at h0
  have hlm_pos : 0 < dist x v_m := dist_pos.mpr hsbtw.right_ne
  have hxq₂_pos : 0 < dist x q₂ := dist_pos.mpr fun h ↦ hxo (h ▸ hq₂.1)
  have hu_m : ‖u_m‖ = 1 := norm_unitRay hsbtw.right_ne
  have hu_p : ‖u_p‖ = 1 := norm_unitRay (dist_pos.mp hxq₂_pos)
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
    dsimp only [u_m, unitRay]
    rw [show v_m - x = -(x - v_m) by abel, hsub, hnorm, smul_neg, hsm, neg_neg]
  set ρ := auxRadius K x_prev
  have hρ_pos : 0 < ρ :=
    auxRadius_pos hKc hKv hKne hx_prev.notMem hx_prev.not_collinear
  have hC_sub : circleCenter K x_prev - x = dist x v_m • u_m + ρ • perpVec u_m := by
    rw [circleCenter_def]; dsimp only
    rw [hp_prev, hu_prev]
    have hperp : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(-u_m) 1, (-u_m) 0] = -perpVec u_m := by
      ext i; fin_cases i <;> simp [perpVec]
    rw [hperp, smul_neg, sub_neg_eq_add, add_sub_right_comm, ← sub_eq_dist_smul_unitRay
      hsbtw.right_ne]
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
    rw [sub_eq_dist_smul_unitRay (dist_pos.mp hxq₂_pos), map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h0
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
      rw [show x - v_m = (-dist x v_m) • u_m by
          rw [← neg_sub, sub_eq_dist_smul_unitRay hsbtw.right_ne, neg_smul],
        show q₂ - v_m = dist x q₂ • u_p - dist x v_m • u_m by
          rw [← sub_eq_dist_smul_unitRay (dist_pos.mp hxq₂_pos),
            ← sub_eq_dist_smul_unitRay hsbtw.right_ne]; abel,
        areaForm_neg_smul_sub_smul] at hl_sup
      have hprod : 0 < dist x v_m * dist x q₂ := mul_pos hlm_pos hxq₂_pos
      by_contra hpos; push Not at hpos
      linarith [mul_pos hprod hpos]
    refine hle.lt_of_ne fun h0 ↦ hxo ?_
    have hl_line := isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hxo)
    have hq₂_left : q₂ ∈ leftSupportLine K x := by
      rw [eq_line_of_finrank_one hl_line.1 hl_line.2.1
          (apply_leftVertex_mem_leftSupportLine hQ hxo) hsbtw.right_ne,
        mem_line_iff_areaForm_eq_zero hsbtw.right_ne,
        sub_eq_dist_smul_unitRay hsbtw.right_ne,
        sub_eq_dist_smul_unitRay (dist_pos.mp hxq₂_pos), areaForm_smul_pair, h0, mul_zero]
    have hq₂_inter : q₂ ∈ (leftSupportLine K x : Set Plane) ∩ (rightSupportLine K x : Set Plane) :=
      ⟨hq₂_left, hq₂.2⟩
    rw [leftSupportLine_inter_rightSupportLine_eq_singleton hKc hKv hKne hxo hxnc,
      mem_singleton_iff] at hq₂_inter
    exact hq₂_inter ▸ hq₂.1
  have harea_pm_pos : 0 < areaForm u_p u_m := by
    rw [stdPlaneOrientation.areaForm_swap]; linarith
  have hsq_mp := inner_sq_add_areaForm_sq u_m u_p
  rw [hu_m, hu_p, one_pow, mul_one] at hsq_mp
  have hinner_mp_le : inner ℝ u_m u_p ≤ 1 := by nlinarith [sq_nonneg (inner ℝ u_m u_p - 1)]
  have h1C_pos : 0 < 1 + inner ℝ u_m u_p := by
    nlinarith [sq_nonneg (inner ℝ u_m u_p + 1), sq_pos_of_neg harea_mp_neg]
  have hdot : inner ℝ (circleCenter K x_prev - x) u_p =
      dist x v_m * inner ℝ u_m u_p - ρ * areaForm u_p u_m := by
    rw [hC_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_perpVec_left,
      stdPlaneOrientation.areaForm_swap u_m u_p]
    ring
  have hip_lt : inner ℝ (circleCenter K x_prev - x) u_p < dist x v_m := by
    rw [hdot]
    linarith [mul_le_of_le_one_right hlm_pos.le hinner_mp_le, mul_pos hρ_pos harea_pm_pos]
  have hip_eq : inner ℝ (circleCenter K x_prev - x) u_p = -dist x v_m := by
    rcases abs_cases α with ⟨h1, _⟩ | ⟨h1, _⟩
    · exfalso; linarith
    · linarith
  refine ⟨hlm_pos, hxq₂_pos, hu_m, hu_p, harea_pm_pos, h1C_pos, hC_sub, ?_⟩
  rw [eq_div_iff harea_pm_pos.ne']
  linarith

private noncomputable def revUm {n : ℕ} (Q : Polygon Plane n) (r : Fin n) (y : Plane) : Plane :=
  unitRay y (Q r)

private noncomputable def revUp {n : ℕ} (Q : Polygon Plane n) (v : Fin n) (y : Plane) : Plane :=
  unitRay y (Q v)

private noncomputable def revRho {n : ℕ} (Q : Polygon Plane n) (r v : Fin n) (y : Plane) : ℝ :=
  dist y (Q r) * (1 + inner ℝ (revUm Q r y) (revUp Q v y)) /
    areaForm (revUp Q v y) (revUm Q r y)

private noncomputable def revX' {n : ℕ} (Q : Polygon Plane n) (l r : Fin n) (y : Plane) : ℝ :=
  inner ℝ (revUm Q r y) (Q l - Q r)

private noncomputable def revY' {n : ℕ} (Q : Polygon Plane n) (l r : Fin n) (y : Plane) : ℝ :=
  -areaForm (revUm Q r y) (Q l - Q r)

private noncomputable def revStepFun {n : ℕ} (Q : Polygon Plane n) (l r v : Fin n)
    (y : Plane) : Plane :=
  Q r + supportHalfTanScale (revRho Q r v y) (revX' Q l r y) (revY' Q l r y) • revUm Q r y

private lemma revStepFun_apply_outerLengthBilliard {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {l r v : Fin n} {x : Plane}
    (hx_ns : IsOneStepNonsingular (Q.hull ℝ) x) (hl : leftVertex Q x = l)
    (hr : rightVertex Q x = r) (hv : rightVertex Q (outerLengthBilliard (Q.hull ℝ) x) = v) :
    let y := outerLengthBilliard (Q.hull ℝ) x
    y ≠ Q r ∧ y ≠ Q v ∧ 0 < areaForm (revUp Q v y) (revUm Q r y) ∧
      0 < revRho Q r v y ∧ 0 < revY' Q l r y ∧ revStepFun Q l r v y = x := by
  dsimp only
  set K := Q.hull ℝ
  have hKc := Q.isCompact_hull
  have hKv := Q.convex_hull ℝ
  have hKne := hull_nonempty hQ
  set y := outerLengthBilliard K x
  have hx_out : x ∉ K := hx_ns.notMem
  have hx_nc : ¬ Collinear ℝ (insert x K) := hx_ns.not_collinear
  have hy_out : y ∉ K := outerLengthBilliard_notMem hKc hKv hKne hx_ns
  have hy_left : leftVertex Q y = r := (leftVertex_outerLengthBilliard hQ hx_ns).trans hr
  have hq₂ : Q v ∈ K ∩ (rightSupportLine K y : Set Plane) :=
    ⟨Q.apply_mem_hull ℝ v, hv ▸ apply_rightVertex_mem_rightSupportLine hQ hy_out⟩
  have hproj := preimage_circleCenter_props hQ hx_ns rfl hq₂
  rw [hy_left] at hproj
  obtain ⟨hyr_pos, hyv_pos, hum, -, harea_pm, -, hC_sub, hρ_rev⟩ := hproj
  have hyr : y ≠ Q r := dist_pos.mp hyr_pos
  have hyv : y ≠ Q v := dist_pos.mp hyv_pos
  have hρ_pos : 0 < auxRadius K x := auxRadius_pos hKc hKv hKne hx_out hx_nc
  have hp_eq : rightTouchPoint K x = Q r :=
    (apply_rightVertex_eq_rightTouchPoint hQ hx_ns).symm.trans (congrArg Q hr)
  have hsbtw : Sbtw ℝ x (Q r) y := hp_eq ▸ sbtw_outerLengthBilliard hKc hKv hKne hx_ns
  set s := dist (Q r) x
  have hs_pos : 0 < s := dist_pos.mpr hsbtw.left_ne.symm
  have hx_qr : x - Q r = s • revUm Q r y := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, -, hvec⟩ := sbtw_sub_eq_smul hsbtw
    have hc_pos : 0 < θ / (1 - θ) := div_pos hθ0 (sub_pos.mpr hθ1)
    have hsub : x - Q r = (θ / (1 - θ) * dist y (Q r)) • revUm Q r y := by
      rw [hvec, sub_eq_dist_smul_unitRay hyr, smul_smul]; rfl
    have hs_eq : s = θ / (1 - θ) * dist y (Q r) := by
      dsimp only [s]
      rw [dist_comm, dist_eq_norm, hsub, norm_smul,
        show ‖revUm Q r y‖ = 1 from norm_unitRay hyr, mul_one,
        Real.norm_of_nonneg (mul_nonneg hc_pos.le (dist_pos.mpr hyr).le)]
    rw [hsub, hs_eq]
  have hY'_pos : 0 < revY' Q l r y := by
    have hr_spec := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx_out)
    have hqr_mem : Q r ∈ K ∩ (rightSupportLine K x : Set Plane) :=
      ⟨Q.apply_mem_hull ℝ r, hr ▸ apply_rightVertex_mem_rightSupportLine hQ hx_out⟩
    have hle : areaForm (x - Q r) (Q l - Q r) ≤ 0 :=
      hr_spec.2.2.2 (Q r) hqr_mem (Q l) (Q.apply_mem_hull ℝ l)
    have hne : areaForm (x - Q r) (Q l - Q r) ≠ 0 := fun h0 ↦ by
      have hql_mem : Q l ∈ rightSupportLine K x := by
        rw [eq_line_of_finrank_one hr_spec.1 hr_spec.2.1 hqr_mem.2 hsbtw.left_ne,
          mem_line_iff_areaForm_eq_zero hsbtw.left_ne]
        rwa [show Q l - x = (Q l - Q r) - (x - Q r) by abel,
          show Q r - x = -(x - Q r) by abel, map_neg, LinearMap.neg_apply, map_sub,
          Orientation.areaForm_apply_self, sub_zero, neg_eq_zero]
      have hlr : l = r := hr ▸ ((mem_rightSupportLine_iff_eq_rightVertex hQ hx_ns).mp hql_mem)
      exact (hl ▸ hr ▸ leftVertex_ne_rightVertex hQ hx_out) hlr
    have hlt : areaForm (x - Q r) (Q l - Q r) < 0 := hle.lt_of_ne hne
    rw [hx_qr, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
    have hneg : areaForm (revUm Q r y) (Q l - Q r) < 0 := neg_of_mul_neg_right hlt hs_pos.le
    change 0 < -areaForm (revUm Q r y) (Q l - Q r)
    linarith
  have hq₁ : Q l ∈ K ∩ (leftSupportLine K x : Set Plane) :=
    hl ▸ apply_leftVertex_mem_inter hQ hx_out
  set u₁ := unitRay x (Q l)
  set t₁ := x - dist x (rightTouchPoint K x) • u₁
  have ht₁ := isTangentAt_leftSupportLine_auxCircle hKc hKv hKne hx_out hx_nc hq₁
  set C := circleCenter K x
  set ρ := auxRadius K x
  have hxl : x ≠ Q l := fun h ↦ hx_out (h ▸ Q.apply_mem_hull ℝ l)
  have hx_l : x ∈ leftSupportLine K x :=
    (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec hKc hKv hKne hx_out)).2.1
  have horth : inner ℝ (Q l - x) (C - t₁) = 0 := by
    have h1 := ht₁.inner_left_eq_zero_of_mem hq₁.2
    have h2 := ht₁.inner_left_eq_zero_of_mem hx_l
    rw [vsub_eq_sub, vsub_eq_sub, auxCircle_center] at h1 h2
    change inner ℝ (Q l - t₁) (t₁ - C) = 0 at h1
    change inner ℝ (x - t₁) (t₁ - C) = 0 at h2
    rw [show Q l - x = (Q l - t₁) - (x - t₁) by abel, show C - t₁ = -(t₁ - C) by abel,
      inner_neg_right, inner_sub_left, h1, h2, sub_zero, neg_zero]
  have hcol : areaForm (Q l - x) (t₁ - x) = 0 := by
    have hqlx : Q l - x = dist x (Q l) • u₁ := sub_eq_dist_smul_unitRay hxl
    have ht₁x : t₁ - x = (-dist x (rightTouchPoint K x)) • u₁ := by
      dsimp only [t₁]; rw [neg_smul]; abel
    rw [hqlx, ht₁x, areaForm_smul_pair, Orientation.areaForm_apply_self, mul_zero]
  have harea_eq : areaForm (Q l - x) (C - x) = areaForm (Q l - x) (C - t₁) := by
    rw [show C - x = (C - t₁) + (t₁ - x) by abel, map_add, hcol, add_zero]
  have hCt₁_norm : ‖C - t₁‖ = ρ := by
    have hm := mem_sphere.mp ht₁.mem_sphere
    rwa [auxCircle_center, auxCircle_radius, dist_comm, dist_eq_norm] at hm
  have htan_sq : areaForm (Q l - x) (C - x) ^ 2 = ‖Q l - x‖ ^ 2 * ρ ^ 2 := by
    have hsq := inner_sq_add_areaForm_sq (Q l - x) (C - t₁)
    rw [horth, zero_pow two_ne_zero, zero_add, ← harea_eq, hCt₁_norm] at hsq
    exact hsq
  set u_m := revUm Q r y
  set X' := revX' Q l r y
  set Y' := revY' Q l r y
  have hum' : ‖u_m‖ = 1 := hum
  have hρ_eq : revRho Q r v y = ρ := hρ_rev.symm
  have hqlr_dec : Q l - Q r = X' • u_m + (-Y') • perpVec u_m := by
    have hd := (orthonormal_decomp hum' (Q l - Q r)).symm
    rw [inner_perpVec_left] at hd
    change Q l - Q r = X' • u_m + (-(-areaForm u_m (Q l - Q r))) • perpVec u_m
    rw [neg_neg]
    exact hd
  have hqlx_dec : Q l - x = (X' - s) • u_m + (-Y') • perpVec u_m := by
    rw [show Q l - x = (Q l - Q r) - (x - Q r) by abel, hqlr_dec, hx_qr]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hCqr_dec : C - Q r = ρ • perpVec u_m := by
    rw [show C - Q r = (C - y) - (Q r - y) by abel, hC_sub,
      sub_eq_dist_smul_unitRay hyr]
    change (dist y (Q r) • u_m + ρ • perpVec u_m) - dist y (Q r) • u_m = _
    abel
  have hCx_dec : C - x = (-s) • u_m + ρ • perpVec u_m := by
    rw [show C - x = (C - Q r) - (x - Q r) by abel, hCqr_dec, hx_qr]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hqlx_norm_sq : ‖Q l - x‖ ^ 2 = (X' - s) ^ 2 + (-Y') ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hqlx_dec, inner_linComb_perp hum']; ring
  have harea_val : areaForm (Q l - x) (C - x) = (X' - s) * ρ - (-Y') * (-s) := by
    rw [hqlx_dec, hCx_dec, areaForm_linComb_perp hum']
  rw [harea_val, hqlx_norm_sq] at htan_sq
  have hquad_mul : Y' * ((2 * ρ + Y') * s ^ 2 - 2 * ρ * X' * s - ρ ^ 2 * Y') = 0 := by
    linear_combination htan_sq
  have hquad : (2 * ρ + Y') * s ^ 2 - 2 * ρ * X' * s - ρ ^ 2 * Y' = 0 :=
    (mul_eq_zero.mp hquad_mul).resolve_left hY'_pos.ne'
  have hs_scale : supportHalfTanScale ρ X' Y' = s :=
    supportHalfTanScale_eq_of_orthRadius_zero hρ_pos hY'_pos.le hs_pos hquad
  have hrev_eq : revStepFun Q l r v y = x := by
    change Q r + supportHalfTanScale (revRho Q r v y) X' Y' • u_m = x
    rw [hρ_eq, hs_scale, ← hx_qr, add_sub_cancel]
  exact ⟨hyr, hyv, harea_pm, hρ_eq.symm ▸ hρ_pos, hY'_pos, hrev_eq⟩

private lemma differentiableAt_areaForm {f g : Plane → Plane} {y : Plane}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (fun z ↦ areaForm (f z) (g z)) y := by
  simp_rw [stdPlaneOrientation_areaForm_apply]
  have coord (h : Plane → Plane) (hh : DifferentiableAt ℝ h y) (i : Fin 2) :
      DifferentiableAt ℝ (fun z ↦ h z i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y hh
  exact ((coord f hf 0).mul (coord g hg 1)).sub ((coord f hf 1).mul (coord g hg 0))

private lemma differentiableAt_unitRay {q y : Plane} (hyq : y ≠ q) :
    DifferentiableAt ℝ (fun z ↦ unitRay z q) y := by
  have hd : DifferentiableAt ℝ (fun z ↦ dist z q) y :=
    differentiableAt_id.dist ℝ (differentiableAt_const q) hyq
  exact (hd.inv (dist_pos.mpr hyq).ne').smul ((differentiableAt_const q).sub differentiableAt_id)

private lemma differentiableAt_div {f g : Plane → ℝ} {y : Plane}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (hg0 : g y ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ f z / g z) y := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)

private lemma differentiableAt_revStepFun {n : ℕ} {Q : Polygon Plane n} {l r v : Fin n}
    {y : Plane} (hyr : y ≠ Q r) (hyv : y ≠ Q v)
    (harea : 0 < areaForm (revUp Q v y) (revUm Q r y))
    (hρ_pos : 0 < revRho Q r v y) (hY_pos : 0 < revY' Q l r y) :
    DifferentiableAt ℝ (revStepFun Q l r v) y := by
  have hum : DifferentiableAt ℝ (revUm Q r) y := differentiableAt_unitRay hyr
  have hup : DifferentiableAt ℝ (revUp Q v) y := differentiableAt_unitRay hyv
  have hdist_r : DifferentiableAt ℝ (fun z ↦ dist z (Q r)) y :=
    differentiableAt_id.dist ℝ (differentiableAt_const (Q r)) hyr
  have hρ : DifferentiableAt ℝ (revRho Q r v) y :=
    differentiableAt_div
      (hdist_r.mul ((differentiableAt_const 1).add (hum.inner ℝ hup)))
      (differentiableAt_areaForm hup hum) harea.ne'
  have hX : DifferentiableAt ℝ (revX' Q l r) y :=
    hum.inner ℝ (differentiableAt_const (Q l - Q r))
  have hY : DifferentiableAt ℝ (revY' Q l r) y :=
    (differentiableAt_areaForm hum (differentiableAt_const (Q l - Q r))).neg
  have hdisc_ne : 2 * revRho Q r v y * revY' Q l r y +
      revX' Q l r y ^ 2 + revY' Q l r y ^ 2 ≠ 0 := by positivity
  have hden_ne : 2 * revRho Q r v y + revY' Q l r y ≠ 0 := by linarith
  have hrad : DifferentiableAt ℝ
      (fun z ↦ √(2 * revRho Q r v z * revY' Q l r z + revX' Q l r z ^ 2 + revY' Q l r z ^ 2)) y :=
    (((((differentiableAt_const 2).mul hρ).mul hY).add (hX.pow 2)).add (hY.pow 2)).sqrt
      hdisc_ne
  have hs : DifferentiableAt ℝ
      (fun z ↦ supportHalfTanScale (revRho Q r v z) (revX' Q l r z) (revY' Q l r z)) y := by
    simp_rw [supportHalfTanScale_def]
    exact differentiableAt_div (hρ.mul (hX.add hrad))
      (((differentiableAt_const 2).mul hρ).add hY) hden_ne
  exact (differentiableAt_const (Q r)).add (hs.smul hum)

private lemma volume_preimage_oneStepNonsingular_eq_zero {n : ℕ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {N : Set Plane} (hN : volume N = 0) :
    volume {x | IsOneStepNonsingular (Q.hull ℝ) x ∧ outerLengthBilliard (Q.hull ℝ) x ∈ N} = 0 := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  set K := Q.hull ℝ
  set T := outerLengthBilliard K
  let S : Fin n → Fin n → Fin n → Set Plane := fun l r v ↦
    {x | IsOneStepNonsingular K x ∧ leftVertex Q x = l ∧ rightVertex Q x = r ∧
      rightVertex Q (T x) = v ∧ T x ∈ N}
  have hcov : {x | IsOneStepNonsingular K x ∧ T x ∈ N} ⊆
      ⋃ p : Fin n × Fin n × Fin n, S p.1 p.2.1 p.2.2 := fun x hx ↦
    mem_iUnion.mpr ⟨(leftVertex Q x, rightVertex Q x, rightVertex Q (T x)),
      hx.1, rfl, rfl, rfl, hx.2⟩
  refine measure_mono_null hcov (measure_iUnion_null fun p ↦ ?_)
  rcases p with ⟨l, r, v⟩
  have himg_null : volume (T '' S l r v) = 0 :=
    measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2.2.2) hN
  have hdiff : DifferentiableOn ℝ (revStepFun Q l r v) (T '' S l r v) := by
    rintro y ⟨x, ⟨hx_ns, hl, hr, hv, -⟩, rfl⟩
    obtain ⟨hyr, hyv, harea, hρ_pos, hY_pos, -⟩ :=
      revStepFun_apply_outerLengthBilliard hQ hx_ns hl hr hv
    exact (differentiableAt_revStepFun hyr hyv harea hρ_pos hY_pos).differentiableWithinAt
  have hsub : S l r v ⊆ revStepFun Q l r v '' (T '' S l r v) := by
    intro x hx
    refine ⟨T x, ⟨x, hx, rfl⟩, ?_⟩
    exact (revStepFun_apply_outerLengthBilliard hQ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1).2.2.2.2.2
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff himg_null)

/-! ### Singular Hitting-Time Stratification and Lebesgue Measure Zero -/

section MeasureZero

variable {n : ℕ}

/-- Exterior points whose forward outer length billiard orbit first becomes singular at step `k`. -/
def singStep (Q : Polygon Plane n) (k : ℕ) : Set Plane :=
  {x | x ∉ Q.hull ℝ ∧
    (∀ j < k, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[j] x)) ∧
    ¬ IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x)}

/-- Definitional expansion of `singStep`. -/
theorem singStep_def (Q : Polygon Plane n) (k : ℕ) :
    singStep Q k = {x | x ∉ Q.hull ℝ ∧
      (∀ j < k, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[j] x)) ∧
      ¬ IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x)} := by
  rfl

/-- Membership characterization of `singStep`. -/
@[simp] theorem mem_singStep_iff {Q : Polygon Plane n} {k : ℕ} {x : Plane} :
    x ∈ singStep Q k ↔ x ∉ Q.hull ℝ ∧
      (∀ j < k, IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[j] x)) ∧
      ¬ IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x) := by
  exact Iff.rfl

/-- For a strictly positively convex polygon `Q`, every singular hitting-time stratum
`singStep Q k` has Lebesgue measure zero. -/
theorem volume_singStep_eq_zero {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : ℕ) :
    volume (singStep Q k) = 0 := by
  induction k with
  | zero =>
    have hsub : singStep Q 0 ⊆ ⋃ i : Fin n, (line[ℝ, Q (finRotate n i), Q i] : Set Plane) := by
      intro x hx
      rw [mem_singStep_iff, Function.iterate_zero, id_eq] at hx
      have hcw : ¬ ∀ i : Fin n, x ∉ clockwiseSideRay Q i :=
        (isOneStepNonsingular_hull_iff_of_notMem hQ hx.1).not.mp hx.2.2
      push Not at hcw
      rcases hcw with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, (mem_clockwiseSideRay_iff.mp hi).right_mem_affineSpan⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    refine Measure.addHaar_affineSubspace volume (line[ℝ, Q (finRotate n i), Q i]) fun htop ↦ ?_
    have hdir : (line[ℝ, Q (finRotate n i), Q i]).direction = ⊤ := by
      rw [htop, AffineSubspace.direction_top]
    have hfr1 : Module.finrank ℝ (line[ℝ, Q (finRotate n i), Q i]).direction = 1 :=
      finrank_direction_line (hQ.isWeaklyPosConvex.hasNondegenerateEdges i).symm
    have hfr2 : Module.finrank ℝ (⊤ : Submodule ℝ Plane) = 2 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    rw [hdir, hfr2] at hfr1
    omega
  | succ k ih =>
    have hsub : singStep Q (k + 1) ⊆
        {x | IsOneStepNonsingular (Q.hull ℝ) x ∧
          outerLengthBilliard (Q.hull ℝ) x ∈ singStep Q k} := by
      intro x hx
      rw [mem_singStep_iff] at hx
      have hx0 : IsOneStepNonsingular (Q.hull ℝ) x := by
        simpa using hx.2.1 0 (Nat.zero_lt_succ k)
      refine ⟨hx0, mem_singStep_iff.mpr ⟨outerLengthBilliard_notMem Q.isCompact_hull
        (Q.convex_hull ℝ) (hull_nonempty hQ) hx0, fun j hj ↦ ?_, ?_⟩⟩
      · simpa [Function.iterate_succ_apply] using hx.2.1 (j + 1) (Nat.succ_lt_succ hj)
      · simpa [Function.iterate_succ_apply] using hx.2.2
    exact measure_mono_null hsub (volume_preimage_oneStepNonsingular_eq_zero hQ ih)

/-- For every strictly positively convex polygon `Q`, the set of exterior points that become
singular after finitely many forward steps has Lebesgue measure zero. -/
theorem volume_compl_sdiff_nonsingularDomain_eq_zero {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    volume ((Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ)) = 0 := by
  classical
  have hsub : (Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ) ⊆ ⋃ k : ℕ, singStep Q k := by
    intro x ⟨hx_out, hx_sing⟩
    rw [mem_compl_iff] at hx_out
    rw [mem_nonsingularDomain_iff] at hx_sing
    push Not at hx_sing
    exact mem_iUnion.mpr ⟨Nat.find hx_sing, mem_singStep_iff.mpr ⟨hx_out,
      fun j hj ↦ not_not.mp (Nat.find_min hx_sing hj), Nat.find_spec hx_sing⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null (volume_singStep_eq_zero hQ))

end MeasureZero

end Papers.arxiv_2510_11869
