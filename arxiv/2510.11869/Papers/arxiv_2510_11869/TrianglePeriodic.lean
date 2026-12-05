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

public import PaperLib.Geometry.Polygon.Convex.Basic
public import Papers.arxiv_2510_11869.Defs
public import Papers.arxiv_2510_11869.ExtouchTriangle

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Side
import Mathlib.Geometry.Polygon.Basic

/-!
# Three-Periodic Orbits About Triangular Tables (`arXiv:2510.11869`, Section 2.3)

This module formalizes the geometric correspondence and corollaries of Section 2.3
(`\label{sec:triangle}`) of Lael Edwards-Costa, *"Outer length billiards on polygons"*
(`arXiv:2510.11869v1`), proved under standard Lean axioms:

* **Extouch-orbit equivalence** (`threePeriodicOrbit_of_extouchTriangle_eq`,
  `exists_reindex_eq_extouchTriangle_of_threePeriodicOrbit`,
  `extouchTriangle_iff_threePeriodicOrbit`, `extouchTriangle_eq_iff_threePeriodicOrbit`): a
  positively oriented triangle `R` is a 3-periodic orbit of the outer length billiard about a
  triangle `T` if and only if `extouchTriangle R` equals `T` up to vertex permutation (and
  literally when touchpoints match `T.points ((finRotate 3).symm i)`).
* **Existence of 3-periodic orbits** (`exists_threePeriodicOrbit_triangle`,
  `exists_threePeriodicOrbit_polygon_three`, Corollary of `\label{thm:extouch}`): every triangular
  billiard table admits a minimal 3-periodic orbit inside `nonsingularDomain`.
* **Disproof of literal Equations (2)–(3)** (`not_eq_sl_literal`, `not_eq_Ryzxa_literal`,
  `exists_triangle_not_eq_sl_literal`): explicit right-triangle counterexample showing the
  printed relations `\label{eq:sl}` and `\label{eq:Ryzxa}` fail without the factor of `4` on
  `R.volume ^ 2`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal 2D Euclidean, Affine Line, and Convex-Hull Helpers -/

private noncomputable def perpVec (u : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]

private lemma perpVec_zero (u : Plane) : perpVec u 0 = -u 1 := rfl
private lemma perpVec_one (u : Plane) : perpVec u 1 = u 0 := rfl

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma inner_perpVec_left (u v : Plane) : inner ℝ (perpVec u) v = areaForm u v := by
  rw [inner_fin2, perpVec_zero, perpVec_one, stdPlaneOrientation_areaForm_apply]; ring

private lemma orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (w : Plane) :
    inner ℝ u w • u + inner ℝ (perpVec u) w • perpVec u = w := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_fin2, perpVec_zero, perpVec_one] <;>
    first | linear_combination w 0 * hu2 | linear_combination w 1 * hu2

private lemma hull_isCompact (T : Affine.Triangle ℝ Plane) :
    IsCompact (convexHull ℝ (Set.range T.points)) := by
  rw [T.convexHull_eq_closedInterior]
  exact T.isCompact_closedInterior

private lemma hull_convex (T : Affine.Triangle ℝ Plane) :
    Convex ℝ (convexHull ℝ (Set.range T.points)) :=
  convex_convexHull ℝ (Set.range T.points)

private lemma hull_nonempty (T : Affine.Triangle ℝ Plane) :
    (convexHull ℝ (Set.range T.points)).Nonempty :=
  ⟨T.points 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩

private lemma areaForm_triangle_pos {R : Affine.Triangle ℝ Plane}
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    0 < areaForm (R.points 1 - R.points 0) (R.points 2 - R.points 0) := by
  rw [Polygon.signedArea_three] at hR
  change 0 < 2⁻¹ * areaForm (R.points 1 - R.points 0) (R.points 2 - R.points 0) at hR
  linarith

private lemma areaForm_triangle_ne_zero (T : Affine.Triangle ℝ Plane) :
    areaForm (T.points 1 - T.points 0) (T.points 2 - T.points 0) ≠ 0 := by
  have hpts : T.points = ![T.points 0, T.points 1, T.points 2] := List.ofFn_inj.mp rfl
  exact (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (T.points 0) (T.points 1) (T.points 2)).mpr (hpts ▸ T.independent)

private lemma not_collinear_insert_hull (T : Affine.Triangle ℝ Plane) (x : Plane) :
    ¬ Collinear ℝ (insert x (convexHull ℝ (Set.range T.points))) := fun hcol ↦ by
  have hsub : Set.range T.points ⊆ insert x (convexHull ℝ (Set.range T.points)) :=
    (subset_convexHull ℝ (Set.range T.points)).trans (subset_insert _ _)
  have hcol' : Collinear ℝ (Set.range T.points) := hcol.subset hsub
  rcases (collinear_iff_of_mem (Set.mem_range_self 0)).mp hcol' with ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv (T.points 1) (Set.mem_range_self 1)
  obtain ⟨r₂, hr₂⟩ := hv (T.points 2) (Set.mem_range_self 2)
  have h1 : T.points 1 - T.points 0 = r₁ • v := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
  have h2 : T.points 2 - T.points 0 = r₂ • v := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
  apply areaForm_triangle_ne_zero T
  rw [h1, h2]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, mul_zero]

private lemma finrank_direction_line {p q : Plane} (hpq : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma eq_line_of_finrank_one {ℓ : AffineSubspace ℝ Plane}
    (hfr : Module.finrank ℝ ℓ.direction = 1) {p q : Plane}
    (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : p ≠ q) : ℓ = line[ℝ, p, q] :=
  (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_le.mpr (pair_subset hp hq)))
      ((finrank_direction_line hpq).trans hfr.symm))
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩
    (affineSpan_le.mpr (pair_subset hp hq))).symm

private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div] <;>
    rw [eq_div_iff hn, inner_fin2, norm_sq_fin2]
  · linear_combination -u 1 * hdet
  · linear_combination u 0 * hdet

private lemma mem_line_iff_areaForm_eq_zero {p q z : Plane} (hpq : p ≠ q) :
    z ∈ line[ℝ, p, q] ↔ areaForm (q - p) (z - p) = 0 := by
  refine ⟨fun hz ↦ ?_, fun h0 ↦ (show AffineMap.lineMap p q (inner ℝ (q - p) (z - p) /
      ‖q - p‖ ^ 2) = z by rw [AffineMap.lineMap_apply_module',
        ← smul_of_areaForm_eq_zero (sub_ne_zero.mpr hpq.symm) h0, sub_add_cancel]) ▸
    AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)⟩
  rcases Submodule.mem_span_singleton.mp (by
    simpa [direction_affineSpan, vectorSpan_pair] using
      AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)) with ⟨t, ht⟩
  rw [← show t • (p - q) = z - p from ht, map_smul, smul_eq_mul,
    show p - q = -(q - p) by abel, map_neg, stdPlaneOrientation.areaForm_apply_self,
    neg_zero, mul_zero]

private lemma sbtw_exists_Ioo {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, b - a = t • (c - a) := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hq⟩, hne_l, hne_r⟩ := h
  refine ⟨t, ⟨ht0.lt_of_ne' fun e ↦ hne_l (by rw [← hq, e]; simp),
    ht1.lt_of_ne fun e ↦ hne_r (by rw [← hq, e]; simp)⟩, ?_⟩
  rw [← hq, AffineMap.lineMap_apply_module']; abel

private lemma mem_convexHull_triangle_iff {T : Affine.Triangle ℝ Plane} {z : Plane} :
    z ∈ convexHull ℝ (Set.range T.points) ↔
      ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ p : Plane, z - p = ∑ i : Fin 3, w i • (T.points i - p) := by
  rw [T.convexHull_eq_closedInterior]
  refine ⟨fun ⟨w, hw_sum, hw_mem, hw_eq⟩ ↦
      ⟨w, fun i ↦ (hw_mem i).1, hw_sum, fun p ↦ ?_⟩, ?_⟩
  · change z -ᵥ p = ∑ i : Fin 3, w i • (T.points i -ᵥ p)
    rw [← hw_eq, Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w T.points p hw_sum]
  · rintro ⟨w, hw_nonneg, hw_sum, hw_eq⟩
    refine ⟨w, hw_sum, fun i ↦ ⟨hw_nonneg i, ?_⟩, ?_⟩
    · have hle : w i ≤ ∑ j : Fin 3, w j :=
        Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)
      linarith
    · have hv := hw_eq (T.points 0)
      have hv' : Finset.univ.affineCombination ℝ T.points w - T.points 0 =
          ∑ i : Fin 3, w i • (T.points i - T.points 0) :=
        (Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w T.points
          (T.points 0) hw_sum).symm
      exact (sub_left_inj.mp (hv.trans hv'.symm)).symm

private lemma affineSpan_faceOpposite_eq_line (R : Affine.Triangle ℝ Plane)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    affineSpan ℝ (Set.range (R.faceOpposite i₁).points) = line[ℝ, R.points i₂, R.points i₃] := by
  have hc : ({i₁}ᶜ : Set (Fin 3)) = {i₂, i₃} := by
    ext j; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases j <;> simp_all
  rw [Affine.Simplex.range_faceOpposite_points, hc, Set.image_pair]

private lemma mem_affineSpan_range_triangle (R : Affine.Triangle ℝ Plane) (p : Plane) :
    p ∈ affineSpan ℝ (Set.range R.points) := by
  have htop : vectorSpan ℝ (Set.range R.points) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [R.independent.finrank_vectorSpan (Fintype.card_fin 3), finrank_euclideanSpace_fin]
  have hmem : p -ᵥ R.points 0 ∈ (affineSpan ℝ (Set.range R.points)).direction := by
    rw [direction_affineSpan, htop]; trivial
  have h0 : R.points 0 ∈ affineSpan ℝ (Set.range R.points) :=
    subset_affineSpan ℝ _ (Set.mem_range_self 0)
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem h0

private lemma areaForm_oppSide_of_sOppSide_line {p₀ q₀ a b : Plane} (hpq : p₀ ≠ q₀)
    (hsopp : line[ℝ, p₀, q₀].SOppSide a b) :
    ∃ c : ℝ, 0 < c ∧ areaForm (q₀ - p₀) (a - p₀) = -c * areaForm (q₀ - p₀) (b - p₀) := by
  obtain ⟨m, hm, hsbtw⟩ := hsopp.exists_sbtw
  obtain ⟨t, ⟨ht0, ht1⟩, hma⟩ := sbtw_exists_Ioo hsbtw
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hm0 : areaForm (q₀ - p₀) (m - p₀) = 0 := (mem_line_iff_areaForm_eq_zero hpq).mp hm
  have hba : b - m = (1 - t) • (b - a) := by
    rw [show b - m = (b - a) - (m - a) by abel, hma]; module
  have ham : a - m = -(t / (1 - t)) • (b - m) := by
    rw [hba, smul_smul]; field_simp [h1t.ne']
    rw [show a - m = -(m - a) by abel, hma]; module
  refine ⟨t / (1 - t), div_pos ht0 h1t, ?_⟩
  calc areaForm (q₀ - p₀) (a - p₀)
      = areaForm (q₀ - p₀) ((a - m) + (m - p₀)) := by abel_nf
    _ = areaForm (q₀ - p₀) (a - m) := by rw [map_add, hm0, add_zero]
    _ = -(t / (1 - t)) * areaForm (q₀ - p₀) (b - m) := by
        rw [ham, map_smul, smul_eq_mul]
    _ = -(t / (1 - t)) * areaForm (q₀ - p₀) (b - p₀) := by
        rw [show b - m = (b - p₀) - (m - p₀) by abel, map_sub, hm0, sub_zero]

private lemma sOppSide_of_areaForm_opp {p q a b : Plane} (hpq : p ≠ q)
    (ha : areaForm (q - p) (a - p) < 0) (hb : 0 < areaForm (q - p) (b - p)) :
    line[ℝ, p, q].SOppSide a b := by
  have hd : 0 < dist p q := dist_pos.mpr hpq
  set u := (dist p q)⁻¹ • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm, dist_eq_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))]
  have hua : areaForm u (a - p) < 0 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd) ha
  have hub : 0 < areaForm u (b - p) := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hd) hb
  set p₁ := p + inner ℝ u (a - p) • u
  set p₂ := p + inner ℝ u (b - p) • u
  have hp_mem (r : ℝ) : p + r • u ∈ line[ℝ, p, q] :=
    (mem_line_iff_areaForm_eq_zero hpq).mpr (by
      rw [add_sub_cancel_left, smul_smul, map_smul, smul_eq_mul,
        stdPlaneOrientation.areaForm_apply_self, mul_zero])
  have hv₁ : a -ᵥ p₁ = areaForm u (a - p) • perpVec u := by
    have hdec := orthonormal_decomp hu_norm (a - p)
    rw [inner_perpVec_left] at hdec
    have h1 : a - p - inner ℝ u (a - p) • u = areaForm u (a - p) • perpVec u :=
      sub_eq_of_eq_add' hdec.symm
    change a - (p + inner ℝ u (a - p) • u) = areaForm u (a - p) • perpVec u
    rw [← h1]; abel
  have hv₂ : b -ᵥ p₂ = areaForm u (b - p) • perpVec u := by
    have hdec := orthonormal_decomp hu_norm (b - p)
    rw [inner_perpVec_left] at hdec
    have h1 : b - p - inner ℝ u (b - p) • u = areaForm u (b - p) • perpVec u :=
      sub_eq_of_eq_add' hdec.symm
    change b - (p + inner ℝ u (b - p) • u) = areaForm u (b - p) • perpVec u
    rw [← h1]; abel
  have ha_not : a ∉ line[ℝ, p, q] := fun hm ↦
    ha.ne ((mem_line_iff_areaForm_eq_zero hpq).mp hm)
  have hb_not : b ∉ line[ℝ, p, q] := fun hm ↦
    hb.ne' ((mem_line_iff_areaForm_eq_zero hpq).mp hm)
  exact AffineSubspace.sOppSide_of_vsub_eq_smul (hp_mem _) (hp_mem _) hv₁ hv₂
    (mul_neg_of_neg_of_pos hua hub).le ha_not hb_not

private lemma signedArea_reindex_finRotate_symm (R : Affine.Triangle ℝ Plane) :
    (Affine.Triangle.toPolygon (R.reindex (finRotate 3).symm)).signedArea
        stdPlaneOrientation =
      R.toPolygon.signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_three, Polygon.signedArea_three]
  change 2⁻¹ * areaForm
      (R.points (((finRotate 3).symm).symm 1) - R.points (((finRotate 3).symm).symm 0))
      (R.points (((finRotate 3).symm).symm 2) - R.points (((finRotate 3).symm).symm 0)) =
    2⁻¹ * areaForm (R.points 1 - R.points 0) (R.points 2 - R.points 0)
  rw [Equiv.symm_symm]
  have h1 : finRotate 3 0 = 1 := rfl
  have h2 : finRotate 3 1 = 2 := rfl
  have h3 : finRotate 3 2 = 0 := rfl
  rw [h1, h2, h3]
  have hsub : R.points 2 - R.points 1 =
      (R.points 2 - R.points 0) - (R.points 1 - R.points 0) := by abel
  have hneg : R.points 0 - R.points 1 = -(R.points 1 - R.points 0) := by abel
  rw [hsub, hneg, map_sub, LinearMap.sub_apply, map_neg, map_neg,
    stdPlaneOrientation.areaForm_apply_self, neg_zero, sub_zero,
    stdPlaneOrientation.areaForm_swap (R.points 2 - R.points 0), neg_neg]

private lemma signedArea_reindex_swap12 (T : Affine.Triangle ℝ Plane) :
    (Affine.Triangle.toPolygon (T.reindex (Equiv.swap 1 2))).signedArea stdPlaneOrientation =
      -T.toPolygon.signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_three, Polygon.signedArea_three]
  change 2⁻¹ * areaForm
      (T.points ((Equiv.swap 1 2).symm 1) - T.points ((Equiv.swap 1 2).symm 0))
      (T.points ((Equiv.swap 1 2).symm 2) - T.points ((Equiv.swap 1 2).symm 0)) =
    -(2⁻¹ * areaForm (T.points 1 - T.points 0) (T.points 2 - T.points 0))
  have e0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := rfl
  have e1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := rfl
  have e2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := rfl
  rw [e0, e1, e2, stdPlaneOrientation.areaForm_swap (T.points 2 - T.points 0)]
  ring

private lemma range_points_reindex {T : Affine.Triangle ℝ Plane} (e : Fin 3 ≃ Fin 3) :
    Set.range (T.reindex e).points = Set.range T.points := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ?_⟩⟩
  rw [← hi]
  change T.points (e.symm (e i)) = T.points i
  rw [e.symm_apply_apply]

/-! ### Section 1: Forward Direction (`extouchTriangle R = T` Implies 3-Periodic Orbit) -/

private lemma extouch_sbtw_coeffs (R : Affine.Triangle ℝ Plane) :
    ∃ t₀ t₁ t₂ : ℝ, t₀ ∈ Set.Ioo 0 1 ∧ t₁ ∈ Set.Ioo 0 1 ∧ t₂ ∈ Set.Ioo 0 1 ∧
      extouchPoint R 0 - R.points 0 =
        (1 - t₀) • (R.points 1 - R.points 0) + t₀ • (R.points 2 - R.points 0) ∧
      extouchPoint R 1 - R.points 0 = t₁ • (R.points 2 - R.points 0) ∧
      extouchPoint R 2 - R.points 0 = t₂ • (R.points 1 - R.points 0) := by
  obtain ⟨t₂, ht₂, hp₂⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide))
  obtain ⟨t₁, ht₁, hp₁⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide))
  obtain ⟨t₀, ht₀, hp₀⟩ := sbtw_exists_Ioo
    (sbtw_extouchPoint R (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide))
  refine ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, ?_, hp₁, hp₂⟩
  rw [show extouchPoint R 0 - R.points 0 =
      (R.points 1 - R.points 0) + (extouchPoint R 0 - R.points 1) by abel, hp₀,
    show R.points 2 - R.points 1 =
      (R.points 2 - R.points 0) - (R.points 1 - R.points 0) by abel]
  module

private lemma areaForm_linComb (u v : Plane) (a b c d : ℝ) :
    areaForm (a • u + b • v) (c • u + d • v) = (a * d - b * c) * areaForm u v := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_add, add_zero,
    stdPlaneOrientation.areaForm_swap v u]
  ring

private lemma forward_notMem_zero (R : Affine.Triangle ℝ Plane)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    R.points 0 ∉ convexHull ℝ (Set.range (extouchTriangle R).points) := by
  obtain ⟨_, t₁, t₂, _, ht₁, ht₂, _, hp₁_vec, hp₂_vec⟩ := extouch_sbtw_coeffs R
  set u := R.points 1 - R.points 0
  set v := R.points 2 - R.points 0
  have harea : 0 < areaForm u v := areaForm_triangle_pos hR
  have hr₀p₁ : R.points 0 - extouchPoint R 1 = (0 : ℝ) • u + (-t₁) • v := by
    rw [show R.points 0 - extouchPoint R 1 = -(extouchPoint R 1 - R.points 0) by abel, hp₁_vec]
    module
  have hK_strict : (extouchTriangle R).toPolygon.IsStrictlyPosConvex stdPlaneOrientation :=
    ((extouchTriangle R).toPolygon_isStrictlyPosConvex_iff stdPlaneOrientation).mpr
      ((signedArea_extouchTriangle_pos_iff R stdPlaneOrientation).mpr hR)
  have hp₀_edge1 :
      0 < areaForm (extouchPoint R 2 - extouchPoint R 1)
        (extouchPoint R 0 - extouchPoint R 1) := by
    have hmem := hK_strict.vertex_mem_openEdgeHalfPlane 1 0 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem
    change 0 < areaForm ((extouchTriangle R).points (finRotate 3 1) -ᵥ
        (extouchTriangle R).points 1)
        ((extouchTriangle R).points 0 -ᵥ (extouchTriangle R).points 1) at hmem
    simpa only [show finRotate 3 1 = 2 from rfl, extouchTriangle_points, vsub_eq_sub] using hmem
  have hr₀_edge1 : areaForm (extouchPoint R 2 - extouchPoint R 1)
      (R.points 0 - extouchPoint R 1) < 0 := by
    have hp₂₁ : extouchPoint R 2 - extouchPoint R 1 = t₂ • u + (-t₁) • v := by
      rw [show extouchPoint R 2 - extouchPoint R 1 =
          (extouchPoint R 2 - R.points 0) - (extouchPoint R 1 - R.points 0) by abel,
        hp₂_vec, hp₁_vec]
      module
    rw [hp₂₁, hr₀p₁, areaForm_linComb]
    have hprod : 0 < t₂ * t₁ := mul_pos ht₂.1 ht₁.1
    nlinarith
  intro hr₀K
  obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_triangle_iff.mp hr₀K
  have h0 : areaForm (extouchPoint R 2 - extouchPoint R 1) (R.points 0 - extouchPoint R 1) =
      w 0 * areaForm (extouchPoint R 2 - extouchPoint R 1)
        (extouchPoint R 0 - extouchPoint R 1) := by
    rw [hw_eq (extouchPoint R 1), Fin.sum_univ_three, map_add, map_add, map_smul, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points,
      extouchTriangle_points, extouchTriangle_points, sub_self, map_zero, mul_zero, add_zero,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, add_zero]
  have hnonneg :
      0 ≤ w 0 * areaForm (extouchPoint R 2 - extouchPoint R 1)
        (extouchPoint R 0 - extouchPoint R 1) :=
    mul_nonneg (hw_nn 0) hp₀_edge1.le
  linarith

private lemma forward_rightSupport_zero (R : Affine.Triangle ℝ Plane)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    let K := convexHull ℝ (Set.range (extouchTriangle R).points)
    rightSupportLine K (R.points 0) = line[ℝ, R.points 0, R.points 1] ∧
      IsOneStepNonsingular K (R.points 0) ∧
      rightTouchPoint K (R.points 0) = extouchPoint R 2 := by
  obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hp₀_uv, hp₁_vec, hp₂_vec⟩ := extouch_sbtw_coeffs R
  set T := extouchTriangle R
  set K := convexHull ℝ (Set.range T.points)
  set p₂ := extouchPoint R 2
  set u := R.points 1 - R.points 0
  set v := R.points 2 - R.points 0
  have harea : 0 < areaForm u v := areaForm_triangle_pos hR
  have hr₀p₂ : R.points 0 - p₂ = (-t₂) • u := by
    rw [show R.points 0 - p₂ = -(p₂ - R.points 0) by abel, hp₂_vec]; module
  have hr₀_notMem : R.points 0 ∉ K := forward_notMem_zero R hR
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  have hr01 : R.points 0 ≠ R.points 1 := R.independent.injective.ne (by decide)
  have hp₂K : p₂ ∈ K := subset_convexHull ℝ _ ⟨2, extouchTriangle_points R 2⟩
  have hp₂_mem_ℓ₂ : p₂ ∈ line[ℝ, R.points 0, R.points 1] :=
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 2) (i₃ := 1)
      (by decide) (by decide) (by decide)).wbtw.mem_affineSpan
  have hright_p₀ : areaForm (R.points 0 - p₂) (extouchPoint R 0 - p₂) < 0 := by
    have h : extouchPoint R 0 - p₂ = (1 - t₀ - t₂) • u + t₀ • v := by
      rw [show extouchPoint R 0 - p₂ = (extouchPoint R 0 - R.points 0) - (p₂ - R.points 0) by abel,
        hp₀_uv, hp₂_vec]
      module
    rw [hr₀p₂, h]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_add]
    have hprod : 0 < t₂ * t₀ := mul_pos ht₂.1 ht₀.1
    nlinarith
  have hright_p₁ : areaForm (R.points 0 - p₂) (extouchPoint R 1 - p₂) < 0 := by
    have h : extouchPoint R 1 - p₂ = (-t₂) • u + t₁ • v := by
      rw [show extouchPoint R 1 - p₂ = (extouchPoint R 1 - R.points 0) - (p₂ - R.points 0) by abel,
        hp₁_vec, hp₂_vec]
      module
    rw [hr₀p₂, h]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, zero_add]
    have hprod : 0 < t₂ * t₁ := mul_pos ht₂.1 ht₁.1
    nlinarith
  have hK_inter_ℓ₂ : K ∩ (line[ℝ, R.points 0, R.points 1] : Set Plane) = {p₂} := by
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ hz ▸ ⟨hp₂K, hp₂_mem_ℓ₂⟩⟩
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_triangle_iff.mp hzK
    have hz_zero : areaForm (R.points 0 - p₂) (z - p₂) = 0 := by
      have hz0 := (mem_line_iff_areaForm_eq_zero hr01).mp hzℓ
      have hp₂0 := (mem_line_iff_areaForm_eq_zero hr01).mp hp₂_mem_ℓ₂
      have hzp₂ : areaForm u (z - p₂) = 0 := by
        rw [show z - p₂ = (z - R.points 0) - (p₂ - R.points 0) by abel, map_sub, hz0, hp₂0,
          sub_zero]
      rw [hr₀p₂, map_smul, LinearMap.smul_apply, smul_eq_mul, hzp₂, mul_zero]
    rw [hw_eq p₂, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points, extouchTriangle_points,
      extouchTriangle_points, sub_self, map_zero, mul_zero, add_zero] at hz_zero
    have hw0_le : w 0 * areaForm (R.points 0 - p₂) (extouchPoint R 0 - p₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw_nn 0) hright_p₀.le
    have hw1_le : w 1 * areaForm (R.points 0 - p₂) (extouchPoint R 1 - p₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw_nn 1) hright_p₁.le
    have hw0_zero : w 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hright_p₀.ne
    have hw1_zero : w 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hright_p₁.ne
    have hw2_one : w 2 = 1 := by rw [Fin.sum_univ_three] at hw_sum; linarith
    have hz_sub := hw_eq p₂
    rw [Fin.sum_univ_three, extouchTriangle_points, extouchTriangle_points, extouchTriangle_points,
      hw0_zero, hw1_zero, hw2_one, zero_smul, zero_smul, one_smul, sub_self, zero_add,
      zero_add] at hz_sub
    exact sub_eq_zero.mp hz_sub
  have hℓ₂_right : rightSupportLine K (R.points 0) = line[ℝ, R.points 0, R.points 1] := by
    refine ((eq_rightSupportLine_iff hKc hKv hKne hr₀_notMem).mpr
      (isRightSupportLineThrough_iff.mpr ⟨finrank_direction_line hr01,
        left_mem_affineSpan_pair ℝ _ _, ⟨p₂, hp₂K, hp₂_mem_ℓ₂⟩, fun q hq z hzK ↦ ?_⟩)).symm
    have hqp₂ : q = p₂ := by rw [← Set.mem_singleton_iff, ← hK_inter_ℓ₂]; exact hq
    subst hqp₂
    obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_triangle_iff.mp hzK
    rw [hw_eq p₂, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points, extouchTriangle_points,
      extouchTriangle_points, sub_self, map_zero, mul_zero, add_zero]
    linarith [mul_nonpos_of_nonneg_of_nonpos (hw_nn 0) hright_p₀.le,
      mul_nonpos_of_nonneg_of_nonpos (hw_nn 1) hright_p₁.le]
  have hns : IsOneStepNonsingular K (R.points 0) :=
    (isOneStepNonsingular_iff_existsUnique_rightSupportLine hKc hKv hKne).mpr
      ⟨hr₀_notMem, not_collinear_insert_hull T (R.points 0), p₂,
        by rw [hℓ₂_right]; exact ⟨hp₂K, hp₂_mem_ℓ₂⟩, fun q hq ↦ by
          rw [hℓ₂_right] at hq
          rw [← Set.mem_singleton_iff, ← hK_inter_ℓ₂]; exact hq⟩
  have hrp : rightTouchPoint K (R.points 0) = p₂ :=
    (eq_rightTouchPoint_of_mem hKc hKv hKne hns ⟨hp₂K, hℓ₂_right ▸ hp₂_mem_ℓ₂⟩).symm
  exact ⟨hℓ₂_right, hns, hrp⟩

private lemma forward_leftSupport_zero (R : Affine.Triangle ℝ Plane)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    leftSupportLine (convexHull ℝ (Set.range (extouchTriangle R).points)) (R.points 0) =
      line[ℝ, R.points 0, R.points 2] := by
  obtain ⟨t₀, t₁, t₂, ht₀, ht₁, ht₂, hp₀_uv, hp₁_vec, hp₂_vec⟩ := extouch_sbtw_coeffs R
  set K := convexHull ℝ (Set.range (extouchTriangle R).points)
  set p₁ := extouchPoint R 1
  set u := R.points 1 - R.points 0
  set v := R.points 2 - R.points 0
  have harea : 0 < areaForm u v := areaForm_triangle_pos hR
  have hswap : areaForm v u = -areaForm u v := stdPlaneOrientation.areaForm_swap v u
  have hr₀p₁ : R.points 0 - p₁ = (-t₁) • v := by
    rw [show R.points 0 - p₁ = -(p₁ - R.points 0) by abel, hp₁_vec]; module
  have hr₀_notMem : R.points 0 ∉ K := forward_notMem_zero R hR
  have hKc := hull_isCompact (extouchTriangle R)
  have hKv := hull_convex (extouchTriangle R)
  have hKne := hull_nonempty (extouchTriangle R)
  have hr02 : R.points 0 ≠ R.points 2 := R.independent.injective.ne (by decide)
  have hp₁K : p₁ ∈ K := subset_convexHull ℝ _ ⟨1, extouchTriangle_points R 1⟩
  have hp₁_mem_ℓ₁ : p₁ ∈ line[ℝ, R.points 0, R.points 2] :=
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)).wbtw.mem_affineSpan
  have hleft_p₀ : 0 < areaForm (R.points 0 - p₁) (extouchPoint R 0 - p₁) := by
    have h : extouchPoint R 0 - p₁ = (1 - t₀) • u + (t₀ - t₁) • v := by
      rw [show extouchPoint R 0 - p₁ = (extouchPoint R 0 - R.points 0) - (p₁ - R.points 0) by abel,
        hp₀_uv, hp₁_vec]
      module
    rw [hr₀p₁, h]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, add_zero, hswap]
    have hprod : 0 < t₁ * (1 - t₀) := mul_pos ht₁.1 (sub_pos.mpr ht₀.2)
    nlinarith
  have hleft_p₂ : 0 < areaForm (R.points 0 - p₁) (extouchPoint R 2 - p₁) := by
    have h : extouchPoint R 2 - p₁ = t₂ • u + (-t₁) • v := by
      rw [show extouchPoint R 2 - p₁ = (extouchPoint R 2 - R.points 0) - (p₁ - R.points 0) by abel,
        hp₂_vec, hp₁_vec]
      module
    rw [hr₀p₁, h]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, add_zero, hswap]
    have hprod : 0 < t₁ * t₂ := mul_pos ht₁.1 ht₂.1
    nlinarith
  have hK_inter_ℓ₁ : K ∩ (line[ℝ, R.points 0, R.points 2] : Set Plane) = {p₁} := by
    ext z; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzK, hzℓ⟩ ↦ ?_, fun hz ↦ hz ▸ ⟨hp₁K, hp₁_mem_ℓ₁⟩⟩
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := mem_convexHull_triangle_iff.mp hzK
    have hz_zero : areaForm (R.points 0 - p₁) (z - p₁) = 0 := by
      have hz0 := (mem_line_iff_areaForm_eq_zero hr02).mp hzℓ
      have hp₁0 := (mem_line_iff_areaForm_eq_zero hr02).mp hp₁_mem_ℓ₁
      have hzp₁ : areaForm v (z - p₁) = 0 := by
        rw [show z - p₁ = (z - R.points 0) - (p₁ - R.points 0) by abel, map_sub, hz0, hp₁0,
          sub_zero]
      rw [hr₀p₁, map_smul, LinearMap.smul_apply, smul_eq_mul, hzp₁, mul_zero]
    rw [hw_eq p₁, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points, extouchTriangle_points,
      extouchTriangle_points, sub_self, map_zero, mul_zero, add_zero] at hz_zero
    have hw0_ge : 0 ≤ w 0 * areaForm (R.points 0 - p₁) (extouchPoint R 0 - p₁) :=
      mul_nonneg (hw_nn 0) hleft_p₀.le
    have hw2_ge : 0 ≤ w 2 * areaForm (R.points 0 - p₁) (extouchPoint R 2 - p₁) :=
      mul_nonneg (hw_nn 2) hleft_p₂.le
    have hw0_zero : w 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hleft_p₀.ne'
    have hw2_zero : w 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hleft_p₂.ne'
    have hw1_one : w 1 = 1 := by rw [Fin.sum_univ_three] at hw_sum; linarith
    have hz_sub := hw_eq p₁
    rw [Fin.sum_univ_three, extouchTriangle_points, extouchTriangle_points, extouchTriangle_points,
      hw0_zero, hw1_one, hw2_zero, zero_smul, zero_smul, one_smul, sub_self, zero_add,
      add_zero] at hz_sub
    exact sub_eq_zero.mp hz_sub
  refine ((eq_leftSupportLine_iff hKc hKv hKne hr₀_notMem).mpr
    (isLeftSupportLineThrough_iff.mpr ⟨finrank_direction_line hr02,
      left_mem_affineSpan_pair ℝ _ _, ⟨p₁, hp₁K, hp₁_mem_ℓ₁⟩, fun q hq z hzK ↦ ?_⟩)).symm
  have hqp₁ : q = p₁ := by rw [← Set.mem_singleton_iff, ← hK_inter_ℓ₁]; exact hq
  subst hqp₁
  obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_triangle_iff.mp hzK
  rw [hw_eq p₁, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points, extouchTriangle_points,
    extouchTriangle_points, sub_self, map_zero, mul_zero, add_zero]
  linarith [mul_nonneg (hw_nn 0) hleft_p₀.le, mul_nonneg (hw_nn 2) hleft_p₂.le]

private lemma forward_thirdSupport_zero (R : Affine.Triangle ℝ Plane)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    IsSupportLine (convexHull ℝ (Set.range (extouchTriangle R).points))
      (line[ℝ, R.points 1, R.points 2]) := by
  obtain ⟨t₀, t₁, t₂, _, ht₁, ht₂, hp₀_uv, hp₁_vec, hp₂_vec⟩ := extouch_sbtw_coeffs R
  set p₀ := extouchPoint R 0
  set u := R.points 1 - R.points 0
  set v := R.points 2 - R.points 0
  have harea : 0 < areaForm u v := areaForm_triangle_pos hR
  have hswap : areaForm v u = -areaForm u v := stdPlaneOrientation.areaForm_swap v u
  have hr12 : R.points 1 ≠ R.points 2 := R.independent.injective.ne (by decide)
  have hp₀K : p₀ ∈ convexHull ℝ (Set.range (extouchTriangle R).points) :=
    subset_convexHull ℝ _ ⟨0, extouchTriangle_points R 0⟩
  have hp₀_mem_ℓ₃ : p₀ ∈ line[ℝ, R.points 1, R.points 2] :=
    (sbtw_extouchPoint R (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)).wbtw.mem_affineSpan
  have hdir : R.points 2 - R.points 1 ∈ (line[ℝ, R.points 1, R.points 2]).direction := by
    rw [direction_affineSpan, vectorSpan_pair,
      show R.points 2 - R.points 1 = -(R.points 1 -ᵥ R.points 2) by
        change R.points 2 - R.points 1 = -(R.points 1 - R.points 2); abel]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  have hp₁_pos : 0 < areaForm (R.points 2 - R.points 1) (extouchPoint R 1 - p₀) := by
    have h : extouchPoint R 1 - p₀ = (-(1 - t₀)) • u + (t₁ - t₀) • v := by
      rw [show extouchPoint R 1 - p₀ = (extouchPoint R 1 - R.points 0) - (p₀ - R.points 0) by abel,
        hp₁_vec, hp₀_uv]
      module
    rw [show R.points 2 - R.points 1 = v - u by dsimp [u, v]; abel, h]
    simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, hswap]
    have h1t : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
    nlinarith
  have hp₂_pos : 0 < areaForm (R.points 2 - R.points 1) (extouchPoint R 2 - p₀) := by
    have h : extouchPoint R 2 - p₀ = (t₂ - 1 + t₀) • u + (-t₀) • v := by
      rw [show extouchPoint R 2 - p₀ = (extouchPoint R 2 - R.points 0) - (p₀ - R.points 0) by abel,
        hp₂_vec, hp₀_uv]
      module
    rw [show R.points 2 - R.points 1 = v - u by dsimp [u, v]; abel, h]
    simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, hswap]
    have h1t : 0 < 1 - t₂ := sub_pos.mpr ht₂.2
    nlinarith
  refine isSupportLine_iff.mpr ⟨finrank_direction_line hr12, ⟨p₀, hp₀K, hp₀_mem_ℓ₃⟩,
    R.points 2 - R.points 1, hdir, sub_ne_zero.mpr hr12.symm, fun p hpℓ z hzK ↦ ?_⟩
  have hpp₀ : areaForm (R.points 2 - R.points 1) (p - p₀) = 0 := by
    rw [show p - p₀ = (p - R.points 1) - (p₀ - R.points 1) by abel, map_sub,
      (mem_line_iff_areaForm_eq_zero hr12).mp hpℓ,
      (mem_line_iff_areaForm_eq_zero hr12).mp hp₀_mem_ℓ₃, sub_zero]
  rw [show z - p = (z - p₀) - (p - p₀) by abel, map_sub, hpp₀, sub_zero]
  obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_triangle_iff.mp hzK
  rw [hw_eq p₀, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, extouchTriangle_points, extouchTriangle_points,
    extouchTriangle_points, sub_self, map_zero, mul_zero, zero_add]
  linarith [mul_nonneg (hw_nn 1) hp₁_pos.le, mul_nonneg (hw_nn 2) hp₂_pos.le]

private lemma forward_zero (R : Affine.Triangle ℝ Plane)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    let K := convexHull ℝ (Set.range (extouchTriangle R).points)
    IsOneStepNonsingular K (R.points 0) ∧
      outerLengthBilliard K (R.points 0) = R.points 1 ∧
      rightTouchPoint K (R.points 0) = extouchPoint R 2 := by
  set T := extouchTriangle R
  set K := convexHull ℝ (Set.range T.points)
  set p₂ := extouchPoint R 2
  set u := R.points 1 - R.points 0
  set v := R.points 2 - R.points 0
  have harea : 0 < areaForm u v := areaForm_triangle_pos hR
  obtain ⟨_, _, t₂, _, _, ht₂, _, _, hp₂_vec⟩ := extouch_sbtw_coeffs R
  have hr₀p₂ : R.points 0 - p₂ = (-t₂) • u := by
    rw [show R.points 0 - p₂ = -(p₂ - R.points 0) by abel, hp₂_vec]; module
  have hr₀_notMem : R.points 0 ∉ K := forward_notMem_zero R hR
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  have hnc := not_collinear_insert_hull T (R.points 0)
  have hr01 : R.points 0 ≠ R.points 1 := R.independent.injective.ne (by decide)
  have hr02 : R.points 0 ≠ R.points 2 := R.independent.injective.ne (by decide)
  obtain ⟨hℓ₂_right, hns, hrp⟩ := forward_rightSupport_zero R hR
  have hℓ₁_left : leftSupportLine K (R.points 0) = line[ℝ, R.points 0, R.points 2] :=
    forward_leftSupport_zero R hR
  have hℓ₃_sup : IsSupportLine K (line[ℝ, R.points 1, R.points 2]) :=
    forward_thirdSupport_zero R hR
  have hp₂_mem_ℓ₂ : p₂ ∈ line[ℝ, R.points 0, R.points 1] :=
    (sbtw_extouchPoint R (i₁ := 0) (i₂ := 2) (i₃ := 1)
      (by decide) (by decide) (by decide)).wbtw.mem_affineSpan
  have haux_eq : extouchCircle R 2 = auxCircle K (R.points 0) := by
    refine (eq_auxCircle_iff hKc hKv hKne hr₀_notMem hnc).mpr ⟨extouchCircle_radius_pos R 2,
      ?_, ?_, ?_⟩
    · rw [hℓ₁_left, ← affineSpan_faceOpposite_eq_line R (i₁ := 1) (i₂ := 0) (i₃ := 2)
        (by decide) (by decide) (by decide)]
      exact (isTangentAt_extouchCircle_touchpoint R 2 1).isTangent
    · rw [hrp, hℓ₂_right, ← affineSpan_faceOpposite_eq_line R (i₁ := 2) (i₂ := 0) (i₃ := 1)
        (by decide) (by decide) (by decide)]
      exact isTangentAt_extouchCircle_extouchPoint R 2
    · rw [hrp]
      have hsopp : line[ℝ, R.points 0, R.points 1].SOppSide
          (extouchCircle R 2).center (R.points 2) := by
        simpa only [affineSpan_faceOpposite_eq_line R (i₁ := 2) (i₂ := 0) (i₃ := 1)
          (by decide) (by decide) (by decide)] using sOppSide_extouchCircle_center R 2
      obtain ⟨c, hc_pos, hc_eq⟩ := areaForm_oppSide_of_sOppSide_line hr01 hsopp
      have hp₂_mem : areaForm u (p₂ - R.points 0) = 0 :=
        (mem_line_iff_areaForm_eq_zero hr01).mp hp₂_mem_ℓ₂
      have hc_p₂ : areaForm u ((extouchCircle R 2).center - p₂) = -c * areaForm u v := by
        rw [show (extouchCircle R 2).center - p₂ =
            ((extouchCircle R 2).center - R.points 0) - (p₂ - R.points 0) by abel,
          map_sub, hp₂_mem, sub_zero, hc_eq]
      rw [hr₀p₂, map_smul, LinearMap.smul_apply, smul_eq_mul, hc_p₂]
      have hprod : 0 < t₂ * c := mul_pos ht₂.1 hc_pos
      nlinarith
  have hℓ₃_com : IsCommonSupportLine K (auxCircle K (R.points 0))
      (line[ℝ, R.points 1, R.points 2]) := by
    refine isCommonSupportLine_iff.mpr ⟨hℓ₃_sup, ?_⟩
    rw [← haux_eq]
    rw [← affineSpan_faceOpposite_eq_line R (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)]
    exact (isTangentAt_extouchCircle_touchpoint R 2 0).isTangent
  have hℓ₃_eq : thirdSupportLine K (R.points 0) = line[ℝ, R.points 1, R.points 2] := by
    have hmem : line[ℝ, R.points 1, R.points 2] ∈
        ({leftSupportLine K (R.points 0), rightSupportLine K (R.points 0),
          thirdSupportLine K (R.points 0)} : Set (AffineSubspace ℝ Plane)) := by
      rw [← commonSupportLines_auxCircle_eq hKc hKv hKne hns]; exact hℓ₃_com
    rcases hmem with h1 | h2 | h3
    · exfalso
      have hr1 : R.points 1 ∈ line[ℝ, R.points 0, R.points 2] := by
        rw [← hℓ₁_left, ← h1]; exact left_mem_affineSpan_pair ℝ _ _
      have h0 : areaForm (R.points 2 - R.points 0) (R.points 1 - R.points 0) = 0 :=
        (mem_line_iff_areaForm_eq_zero hr02).mp hr1
      exact areaForm_triangle_ne_zero R
        (by rw [stdPlaneOrientation.areaForm_swap (R.points 1 - R.points 0), h0, neg_zero])
    · exfalso
      have hr2 : R.points 2 ∈ line[ℝ, R.points 0, R.points 1] := by
        rw [← hℓ₂_right, ← h2]; exact right_mem_affineSpan_pair ℝ _ _
      exact areaForm_triangle_ne_zero R ((mem_line_iff_areaForm_eq_zero hr01).mp hr2)
    · exact h3.symm
  have hT_eq : outerLengthBilliard K (R.points 0) = R.points 1 := by
    have hmem : R.points 1 ∈ (rightSupportLine K (R.points 0) : Set Plane) ∩
        (thirdSupportLine K (R.points 0) : Set Plane) := by
      rw [hℓ₂_right, hℓ₃_eq]
      exact ⟨right_mem_affineSpan_pair ℝ _ _, left_mem_affineSpan_pair ℝ _ _⟩
    rw [rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hns] at hmem
    exact (Set.mem_singleton_iff.mp hmem).symm
  exact ⟨hns, hT_eq, hrp⟩

/-- **Forward characterization**: if `extouchTriangle R = T` and `R` has strictly positive signed
area, then `R` forms a 3-periodic orbit of `outerLengthBilliard (convexHull ℝ (Set.range T.points))`
with `rightTouchPoint K (R.points i) = T.points ((finRotate 3).symm i)`. -/
theorem threePeriodicOrbit_of_extouchTriangle_eq {R T : Affine.Triangle ℝ Plane}
    (hRT : extouchTriangle R = T)
    (hR : 0 < R.toPolygon.signedArea stdPlaneOrientation) :
    ∀ i : Fin 3,
      IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
        R.points (finRotate 3 i) ∧
      rightTouchPoint (convexHull ℝ (Set.range T.points)) (R.points i) =
        T.points ((finRotate 3).symm i) := by
  subst hRT
  intro i
  fin_cases i
  · change IsOneStepNonsingular _ (R.points 0) ∧
        outerLengthBilliard _ (R.points 0) = R.points 1 ∧
        rightTouchPoint _ (R.points 0) = (extouchTriangle R).points 2
    rw [extouchTriangle_points]
    exact forward_zero R hR
  · let R₁ : Affine.Triangle ℝ Plane := R.reindex (finRotate 3).symm
    have hR₁ : 0 < R₁.toPolygon.signedArea stdPlaneOrientation := by
      simpa only [R₁, signedArea_reindex_finRotate_symm] using hR
    have hK₁ : convexHull ℝ (Set.range (extouchTriangle R₁).points) =
        convexHull ℝ (Set.range (extouchTriangle R).points) := by
      rw [extouchTriangle_reindex]; congr 1
      exact range_points_reindex (finRotate 3).symm
    have h := forward_zero R₁ hR₁
    rw [hK₁] at h
    have hp0 : R₁.points 0 = R.points 1 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm]; rfl
    have hp1 : R₁.points 1 = R.points 2 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm]; rfl
    have he2 : extouchPoint R₁ 2 = extouchPoint R 0 := by
      rw [← extouchTriangle_points R₁ 2, extouchTriangle_reindex, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm, extouchTriangle_points]; rfl
    change IsOneStepNonsingular _ (R.points 1) ∧
      outerLengthBilliard _ (R.points 1) = R.points 2 ∧
      rightTouchPoint _ (R.points 1) = (extouchTriangle R).points 0
    rw [extouchTriangle_points, ← hp0, ← hp1, ← he2]
    exact h
  · let R₁ : Affine.Triangle ℝ Plane := R.reindex (finRotate 3).symm
    let R₂ : Affine.Triangle ℝ Plane := R₁.reindex (finRotate 3).symm
    have hR₂ : 0 < R₂.toPolygon.signedArea stdPlaneOrientation := by
      simpa only [R₂, R₁, signedArea_reindex_finRotate_symm] using hR
    have hK₂ : convexHull ℝ (Set.range (extouchTriangle R₂).points) =
        convexHull ℝ (Set.range (extouchTriangle R).points) := by
      rw [extouchTriangle_reindex, extouchTriangle_reindex]; congr 1
      rw [range_points_reindex, range_points_reindex]
    have h := forward_zero R₂ hR₂
    rw [hK₂] at h
    have hp0 : R₂.points 0 = R.points 2 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm]; rfl
    have hp1 : R₂.points 1 = R.points 0 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm]; rfl
    have he2 : extouchPoint R₂ 2 = extouchPoint R 1 := by
      rw [← extouchTriangle_points R₂ 2, extouchTriangle_reindex, extouchTriangle_reindex,
        Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm, extouchTriangle_points]; rfl
    change IsOneStepNonsingular _ (R.points 2) ∧
      outerLengthBilliard _ (R.points 2) = R.points 0 ∧
      rightTouchPoint _ (R.points 2) = (extouchTriangle R).points 1
    rw [extouchTriangle_points, ← hp0, ← hp1, ← he2]
    exact h

/-- Any triangle `R` tracing a 3-cycle of `outerLengthBilliard K` lies inside
`nonsingularDomain K` and has minimal period 3 with pairwise distinct orbit points. -/
theorem mem_nonsingularDomain_and_period_three_of_orbit {R : Affine.Triangle ℝ Plane}
    {K : Set Plane}
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular K (R.points i) ∧
      outerLengthBilliard K (R.points i) = R.points (finRotate 3 i)) (i : Fin 3) :
    R.points i ∈ nonsingularDomain K ∧
      (outerLengthBilliard K)^[3] (R.points i) = R.points i ∧
      R.points i ≠ outerLengthBilliard K (R.points i) ∧
      outerLengthBilliard K (R.points i) ≠ (outerLengthBilliard K)^[2] (R.points i) ∧
      R.points i ≠ (outerLengthBilliard K)^[2] (R.points i) := by
  have hiter : ∀ k : ℕ, (outerLengthBilliard K)^[k] (R.points i) =
      R.points ((finRotate 3)^[k] i) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, (h_orbit _).2,
        ← Function.iterate_succ_apply' (finRotate 3) k i]
  have h3 : (finRotate 3)^[3] i = i := by fin_cases i <;> decide
  have hne01 : i ≠ finRotate 3 i := by fin_cases i <;> decide
  have hne12 : finRotate 3 i ≠ (finRotate 3)^[2] i := by fin_cases i <;> decide
  have hne02 : i ≠ (finRotate 3)^[2] i := by fin_cases i <;> decide
  have h1 : outerLengthBilliard K (R.points i) = R.points (finRotate 3 i) := (h_orbit i).2
  refine ⟨mem_nonsingularDomain_iff.mpr fun k ↦ ?_, by rw [hiter 3, h3], ?_, ?_, ?_⟩
  · rw [hiter k]; exact (h_orbit _).1
  · rw [h1]; exact R.independent.injective.ne hne01
  · rw [h1, hiter 2]; exact R.independent.injective.ne hne12
  · rw [hiter 2]; exact R.independent.injective.ne hne02

/-! ### Section 2: Converse Direction and Full Equivalence -/

private lemma rightSupportLine_eq_of_orbit {R : Affine.Triangle ℝ Plane} {K : Set Plane}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular K (R.points i) ∧
      outerLengthBilliard K (R.points i) = R.points (finRotate 3 i)) (i : Fin 3) :
    rightSupportLine K (R.points i) = line[ℝ, R.points i, R.points (finRotate 3 i)] := by
  have hx := (h_orbit i).1
  have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem)
  have hmem : R.points (finRotate 3 i) ∈ rightSupportLine K (R.points i) := by
    rw [← (h_orbit i).2]
    exact ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton
      hKc hKv hKne hx) _).mpr rfl).1
  have hne : R.points i ≠ R.points (finRotate 3 i) :=
    R.independent.injective.ne (by fin_cases i <;> decide)
  exact eq_line_of_finrank_one hr.1 hr.2.1 hmem hne

/-- Any triangle `R` forming a 3-periodic orbit of `outerLengthBilliard K` has strictly positive
signed area. -/
theorem signedArea_pos_of_threePeriodicOrbit {R : Affine.Triangle ℝ Plane} {K : Set Plane}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKne : K.Nonempty)
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular K (R.points i) ∧
      outerLengthBilliard K (R.points i) = R.points (finRotate 3 i)) :
    0 < R.toPolygon.signedArea stdPlaneOrientation := by
  have hx₀ := (h_orbit 0).1
  have hx₁ := (h_orbit 1).1
  set p₀ := rightTouchPoint K (R.points 0)
  set p₁ := rightTouchPoint K (R.points 1)
  have hs₀ : Sbtw ℝ (R.points 0) p₀ (R.points 1) := by
    have h := sbtw_outerLengthBilliard hKc hKv hKne hx₀
    rwa [(h_orbit 0).2] at h
  have hs₁ : Sbtw ℝ (R.points 1) p₁ (R.points 2) := by
    have h := sbtw_outerLengthBilliard hKc hKv hKne hx₁
    rwa [(h_orbit 1).2] at h
  obtain ⟨t₀, ht₀, hp₀_vec⟩ := sbtw_exists_Ioo hs₀
  obtain ⟨t₁, ht₁, hp₁_vec⟩ := sbtw_exists_Ioo hs₁
  have hp₁K : p₁ ∈ K := rightTouchPoint_mem_K hKc hKv hKne hx₁.notMem
  have hp₀_mem_ℓ₀ : p₀ ∈ line[ℝ, R.points 0, R.points 1] := hs₀.wbtw.mem_affineSpan
  have hr_spec := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hx₀.notMem)).2.2.2
  have hp₀_inter : p₀ ∈ K ∩ (rightSupportLine K (R.points 0) : Set Plane) :=
    ⟨rightTouchPoint_mem_K hKc hKv hKne hx₀.notMem,
      rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx₀.notMem⟩
  have hle := hr_spec p₀ hp₀_inter p₁ hp₁K
  have h0p₀ : R.points 0 - p₀ = (-t₀) • (R.points 1 - R.points 0) := by
    rw [show R.points 0 - p₀ = -(p₀ - R.points 0) by abel, hp₀_vec]; module
  have hr01 : R.points 0 ≠ R.points 1 := R.independent.injective.ne (by decide)
  have hp₀_area : areaForm (R.points 1 - R.points 0) (p₀ - R.points 0) = 0 :=
    (mem_line_iff_areaForm_eq_zero hr01).mp hp₀_mem_ℓ₀
  have harea_nn : 0 ≤ areaForm (R.points 1 - R.points 0) (p₁ - R.points 0) := by
    rw [h0p₀, map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
    have h1 : areaForm (R.points 1 - R.points 0) (p₁ - p₀) =
        areaForm (R.points 1 - R.points 0) (p₁ - R.points 0) := by
      rw [show p₁ - p₀ = (p₁ - R.points 0) - (p₀ - R.points 0) by abel, map_sub, hp₀_area,
        sub_zero]
    nlinarith [ht₀.1]
  have harea_ne : areaForm (R.points 1 - R.points 0) (p₁ - R.points 0) ≠ 0 := fun h0 ↦ by
    have hp₁_r₀ : p₁ ∈ rightSupportLine K (R.points 0) := by
      rw [rightSupportLine_eq_of_orbit hKc hKv hKne h_orbit 0]
      exact (mem_line_iff_areaForm_eq_zero hr01).mpr h0
    have hp₁_t₀ : p₁ ∈ thirdSupportLine K (R.points 0) := by
      rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hx₀, (h_orbit 0).2]
      exact rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx₁.notMem
    have hp₁_eq : p₁ = R.points 1 := by
      have hmem : p₁ ∈ (rightSupportLine K (R.points 0) : Set Plane) ∩
          (thirdSupportLine K (R.points 0) : Set Plane) := ⟨hp₁_r₀, hp₁_t₀⟩
      rw [rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx₀,
        (h_orbit 0).2] at hmem
      exact Set.mem_singleton_iff.mp hmem
    exact rightTouchPoint_ne_self hKc hKv hKne hx₁.notMem hp₁_eq
  have harea_pos : 0 < areaForm (R.points 1 - R.points 0) (p₁ - R.points 0) :=
    lt_of_le_of_ne harea_nn harea_ne.symm
  have hr21 : R.points 2 - R.points 1 = t₁⁻¹ • (p₁ - R.points 1) := by
    rw [hp₁_vec, smul_smul, inv_mul_cancel₀ ht₁.1.ne', one_smul]
  have hR_area : 0 < areaForm (R.points 1 - R.points 0) (R.points 2 - R.points 0) := by
    rw [show R.points 2 - R.points 0 = (R.points 2 - R.points 1) + (R.points 1 - R.points 0) by
      abel, map_add, stdPlaneOrientation.areaForm_apply_self, add_zero, hr21, map_smul,
      smul_eq_mul, show p₁ - R.points 1 = (p₁ - R.points 0) - (R.points 1 - R.points 0) by abel,
      map_sub, stdPlaneOrientation.areaForm_apply_self, sub_zero]
    exact mul_pos (inv_pos.mpr ht₁.1) harea_pos
  rw [Polygon.signedArea_three]
  change 0 < 2⁻¹ * areaForm (R.points 1 - R.points 0) (R.points 2 - R.points 0)
  positivity

private lemma converse_zero {R T : Affine.Triangle ℝ Plane}
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
        R.points (finRotate 3 i)) :
    rightTouchPoint (convexHull ℝ (Set.range T.points)) (R.points 0) = extouchPoint R 2 := by
  set K := convexHull ℝ (Set.range T.points)
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  have hx₀ := (h_orbit 0).1
  have hR := signedArea_pos_of_threePeriodicOrbit hKc hKv hKne h_orbit
  have hR_area := areaForm_triangle_pos hR
  have hr₂_eq : rightSupportLine K (R.points 0) = line[ℝ, R.points 0, R.points 1] :=
    rightSupportLine_eq_of_orbit hKc hKv hKne h_orbit 0
  have hr₁_eq : leftSupportLine K (R.points 0) = line[ℝ, R.points 2, R.points 0] := by
    have h2 : outerLengthBilliard K (R.points 2) = R.points 0 := (h_orbit 2).2
    have hleft := leftSupportLine_outerLengthBilliard hKc hKv hKne (h_orbit 2).1
    rw [h2] at hleft
    rw [hleft]
    have hline := rightSupportLine_eq_of_orbit hKc hKv hKne h_orbit 2
    rwa [show finRotate 3 2 = 0 from rfl] at hline
  have hr₃_eq : thirdSupportLine K (R.points 0) = line[ℝ, R.points 1, R.points 2] := by
    rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hx₀, (h_orbit 0).2]
    exact rightSupportLine_eq_of_orbit hKc hKv hKne h_orbit 1
  set C := auxCircle K (R.points 0)
  have htan : ∀ j : Fin 3,
      C.IsTangent (affineSpan ℝ (Set.range (R.faceOpposite j).points)) := by
    intro j; fin_cases j
    · change C.IsTangent (affineSpan ℝ (Set.range (R.faceOpposite 0).points))
      rw [affineSpan_faceOpposite_eq_line R (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by decide), ← hr₃_eq]
      exact (isCommonSupportLine_iff.mp
        (isCommonSupportLine_thirdSupportLine hKc hKv hKne hx₀)).2
    · change C.IsTangent (affineSpan ℝ (Set.range (R.faceOpposite 1).points))
      rw [affineSpan_faceOpposite_eq_line R (i₁ := 1) (i₂ := 2) (i₃ := 0)
        (by decide) (by decide) (by decide), ← hr₁_eq]
      exact (isCommonSupportLine_iff.mp
        (isCommonSupportLine_leftSupportLine hKc hKv hKne hx₀.notMem hx₀.not_collinear)).2
    · change C.IsTangent (affineSpan ℝ (Set.range (R.faceOpposite 2).points))
      rw [affineSpan_faceOpposite_eq_line R (i₁ := 2) (i₂ := 0) (i₃ := 1)
        (by decide) (by decide) (by decide), ← hr₂_eq]
      exact (isCommonSupportLine_iff.mp
        (isCommonSupportLine_rightSupportLine hKc hKv hKne hx₀.notMem hx₀.not_collinear)).2
  have hdist : ∀ j : Fin 3,
      dist C.center ((R.faceOpposite j).orthogonalProjectionSpan C.center) = C.radius :=
    fun j ↦ (Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent).mpr (htan j)
  obtain ⟨signs, -, hC_ex⟩ := (R.exists_forall_dist_eq_iff_exists_excenterExists_and_eq_excenter
    (mem_affineSpan_range_triangle R C.center)).mp ⟨C.radius, hdist⟩
  have hr01 : R.points 0 ≠ R.points 1 := R.independent.injective.ne (by decide)
  have hsopp : line[ℝ, R.points 0, R.points 1].SOppSide C.center (R.points 2) := by
    set p₀ := rightTouchPoint K (R.points 0)
    have hs₀ : Sbtw ℝ (R.points 0) p₀ (R.points 1) := by
      have h := sbtw_outerLengthBilliard hKc hKv hKne hx₀
      rwa [(h_orbit 0).2] at h
    obtain ⟨t₀, ht₀, hp₀_vec⟩ := sbtw_exists_Ioo hs₀
    have h0p₀ : R.points 0 - p₀ = (-t₀) • (R.points 1 - R.points 0) := by
      rw [show R.points 0 - p₀ = -(p₀ - R.points 0) by abel, hp₀_vec]; module
    have hp₀_area : areaForm (R.points 1 - R.points 0) (p₀ - R.points 0) = 0 :=
      (mem_line_iff_areaForm_eq_zero hr01).mp hs₀.wbtw.mem_affineSpan
    have hC_pos := areaForm_circleCenter_pos hKc hKv hKne hx₀.notMem hx₀.not_collinear
    rw [← auxCircle_center K (R.points 0)] at hC_pos
    change 0 < areaForm (R.points 0 - p₀) (C.center - p₀) at hC_pos
    rw [h0p₀, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show C.center - p₀ = (C.center - R.points 0) - (p₀ - R.points 0) by abel,
      map_sub, hp₀_area, sub_zero] at hC_pos
    have hC_neg : areaForm (R.points 1 - R.points 0) (C.center - R.points 0) < 0 := by
      nlinarith [ht₀.1]
    exact sOppSide_of_areaForm_opp hr01 hC_neg hR_area
  have hC_center : C.center = (extouchCircle R 2).center := by
    rw [extouchCircle_center]
    rcases R.excenter_eq_incenter_or_excenter_singleton_of_ne signs
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide) with
        h | h | h | h
    · exfalso
      have hs := R.sSameSide_affineSpan_pair_incenter_point (i₁ := 2) (i₂ := 0) (i₃ := 1)
        (by decide) (by decide) (by decide)
      rw [hC_ex, h] at hsopp
      exact hs.not_sOppSide hsopp
    · exfalso
      have hs := R.sSameSide_affineSpan_pair_excenter_singleton_point
        (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
      rw [hC_ex, h] at hsopp
      exact hs.not_sOppSide hsopp
    · exfalso
      have hs := R.sSameSide_affineSpan_pair_excenter_singleton_point
        (i₁ := 2) (i₂ := 1) (i₃ := 0) (by decide) (by decide) (by decide)
      rw [Set.pair_comm (R.points 1) (R.points 0)] at hs
      rw [hC_ex, h] at hsopp
      exact hs.not_sOppSide hsopp
    · exact hC_ex.trans h
  have hC_rad : C.radius = (extouchCircle R 2).radius := by
    have hinfC := (htan 2).infDist_eq_radius
    have hinfE := (isTangentAt_extouchCircle_extouchPoint R 2).isTangent.infDist_eq_radius
    rw [← hinfC, hC_center, hinfE]
  have hC_eq : C = extouchCircle R 2 := Sphere.ext hC_center hC_rad
  have htanC := isTangentAt_rightSupportLine_auxCircle hKc hKv hKne hx₀.notMem hx₀.not_collinear
  have htanE := isTangentAt_extouchCircle_extouchPoint R 2
  rw [affineSpan_faceOpposite_eq_line R (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide), ← hr₂_eq] at htanE
  change C.IsTangentAt (rightTouchPoint K (R.points 0)) (rightSupportLine K (R.points 0)) at htanC
  rw [hC_eq] at htanC
  exact htanC.eq_of_isTangentAt htanE

private lemma rightTouchPoint_mem_range_vertices {T : Affine.Triangle ℝ Plane} {x : Plane}
    (hx : IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) x) :
    rightTouchPoint (convexHull ℝ (Set.range T.points)) x ∈ Set.range T.points := by
  set K := convexHull ℝ (Set.range T.points)
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  set p := rightTouchPoint K x
  have hpK : p ∈ K := rightTouchPoint_mem_K hKc hKv hKne hx.notMem
  have hpℓ : p ∈ rightSupportLine K x :=
    rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx.notMem
  have hxp_ne : x ≠ p := (rightTouchPoint_ne_self hKc hKv hKne hx.notMem).symm
  have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx.notMem)
  have hℓ_eq : rightSupportLine K x = line[ℝ, x, p] :=
    eq_line_of_finrank_one hr.1 hr.2.1 hpℓ hxp_ne
  obtain ⟨w, hw_nn, _, hw_eq⟩ := mem_convexHull_triangle_iff.mp hpK
  have hle (k : Fin 3) : areaForm (x - p) (T.points k - p) ≤ 0 :=
    hr.2.2.2 p ⟨hpK, hpℓ⟩ (T.points k) (subset_convexHull ℝ _ (Set.mem_range_self k))
  have hsum_zero : ∑ k : Fin 3, w k * areaForm (x - p) (T.points k - p) = 0 := by
    have h0 : areaForm (x - p) (p - p) = 0 := by rw [sub_self, map_zero]
    rw [hw_eq p, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    exact h0
  have hterm_zero : ∀ k ∈ Finset.univ, w k * areaForm (x - p) (T.points k - p) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hw_nn k) (hle k)).mp hsum_zero
  obtain ⟨k, _, hwk_ne⟩ : ∃ k ∈ (Finset.univ : Finset (Fin 3)), w k ≠ 0 := by
    by_contra! hall
    have : ∑ k : Fin 3, w k = 0 := Finset.sum_eq_zero hall
    linarith
  have hk_area : areaForm (x - p) (T.points k - p) = 0 :=
    (mul_eq_zero.mp (hterm_zero k (Finset.mem_univ k))).resolve_left hwk_ne
  have hk_line : T.points k ∈ rightSupportLine K x := by
    rw [hℓ_eq]
    have h0 : areaForm (p - x) (T.points k - x) = 0 := by
      rw [show T.points k - x = (T.points k - p) - (x - p) by abel,
        show p - x = -(x - p) by abel, map_neg, LinearMap.neg_apply, map_sub,
        stdPlaneOrientation.areaForm_apply_self, sub_zero, hk_area, neg_zero]
    exact (mem_line_iff_areaForm_eq_zero hxp_ne).mpr h0
  exact ⟨k, eq_rightTouchPoint_of_mem hKc hKv hKne hx
    ⟨subset_convexHull ℝ _ (Set.mem_range_self k), hk_line⟩⟩

private lemma rightTouchPoint_rotate_eq_extouchPoint {R T : Affine.Triangle ℝ Plane}
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
        R.points (finRotate 3 i)) (j : Fin 3) :
    rightTouchPoint (convexHull ℝ (Set.range T.points)) (R.points (finRotate 3 j)) =
      extouchPoint R j := by
  fin_cases j
  · let R₁ : Affine.Triangle ℝ Plane := R.reindex (finRotate 3).symm
    have h_orb₁ : ∀ i : Fin 3,
        IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R₁.points i) ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R₁.points i) =
          R₁.points (finRotate 3 i) := by
      intro i
      change IsOneStepNonsingular _ (R.points (finRotate 3 i)) ∧
        outerLengthBilliard _ (R.points (finRotate 3 i)) = R.points (finRotate 3 (finRotate 3 i))
      exact h_orbit (finRotate 3 i)
    have h := converse_zero h_orb₁
    have hp0 : R₁.points 0 = R.points 1 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm]; rfl
    have he2 : extouchPoint R₁ 2 = extouchPoint R 0 := by
      rw [← extouchTriangle_points R₁ 2, extouchTriangle_reindex, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm, extouchTriangle_points]; rfl
    rw [hp0, he2] at h
    exact h
  · let R₁ : Affine.Triangle ℝ Plane := R.reindex (finRotate 3).symm
    let R₂ : Affine.Triangle ℝ Plane := R₁.reindex (finRotate 3).symm
    have h_orb₂ : ∀ i : Fin 3,
        IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R₂.points i) ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R₂.points i) =
          R₂.points (finRotate 3 i) := by
      intro i
      change IsOneStepNonsingular _ (R.points (finRotate 3 (finRotate 3 i))) ∧
        outerLengthBilliard _ (R.points (finRotate 3 (finRotate 3 i))) =
          R.points (finRotate 3 (finRotate 3 (finRotate 3 i)))
      exact h_orbit (finRotate 3 (finRotate 3 i))
    have h := converse_zero h_orb₂
    have hp0 : R₂.points 0 = R.points 2 := by
      rw [Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm]; rfl
    have he2 : extouchPoint R₂ 2 = extouchPoint R 1 := by
      rw [← extouchTriangle_points R₂ 2, extouchTriangle_reindex, extouchTriangle_reindex,
        Affine.Simplex.reindex_points, Function.comp_apply, Affine.Simplex.reindex_points,
        Function.comp_apply, Equiv.symm_symm, extouchTriangle_points]; rfl
    rw [hp0, he2] at h
    exact h
  · exact converse_zero h_orbit

/-- **Converse characterization**: if `R` forms a 3-periodic orbit of
`outerLengthBilliard (convexHull ℝ (Set.range T.points))`, then `R` has strictly positive signed
area and `T.reindex e = extouchTriangle R` for some vertex permutation `e : Fin 3 ≃ Fin 3`. -/
theorem exists_reindex_eq_extouchTriangle_of_threePeriodicOrbit
    {R T : Affine.Triangle ℝ Plane}
    (h_orbit : ∀ i : Fin 3,
      IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
        R.points (finRotate 3 i)) :
    0 < R.toPolygon.signedArea stdPlaneOrientation ∧
      ∃ e : Fin 3 ≃ Fin 3, T.reindex e = extouchTriangle R := by
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  refine ⟨signedArea_pos_of_threePeriodicOrbit hKc hKv hKne h_orbit, ?_⟩
  have hmem : ∀ j : Fin 3, ∃ k : Fin 3, T.points k = extouchPoint R j := fun j ↦ by
    rw [← rightTouchPoint_rotate_eq_extouchPoint h_orbit j]
    exact rightTouchPoint_mem_range_vertices (h_orbit (finRotate 3 j)).1
  let f : Fin 3 → Fin 3 := fun j ↦ Classical.choose (hmem j)
  have hf_eq : ∀ j : Fin 3, T.points (f j) = extouchPoint R j :=
    fun j ↦ Classical.choose_spec (hmem j)
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    have hE : (extouchTriangle R).points j₁ = (extouchTriangle R).points j₂ := by
      rw [extouchTriangle_points, extouchTriangle_points, ← hf_eq j₁, ← hf_eq j₂, heq]
    exact (extouchTriangle R).independent.injective hE
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  refine ⟨(Equiv.ofBijective f hf_bij).symm, Affine.Simplex.ext fun j ↦ ?_⟩
  rw [Affine.Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm, extouchTriangle_points]
  exact hf_eq j

/-- **Biconditional extouch-orbit equivalence**: a triangle `R` is positively oriented and
satisfies `T.reindex e = extouchTriangle R` for some `e : Fin 3 ≃ Fin 3` if and only if `R`
forms a 3-periodic orbit of `outerLengthBilliard (convexHull ℝ (Set.range T.points))`. -/
theorem extouchTriangle_iff_threePeriodicOrbit (R T : Affine.Triangle ℝ Plane) :
    (0 < R.toPolygon.signedArea stdPlaneOrientation ∧
      ∃ e : Fin 3 ≃ Fin 3, T.reindex e = extouchTriangle R) ↔
      ∀ i : Fin 3,
        IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
          R.points (finRotate 3 i) := by
  refine ⟨?_, exists_reindex_eq_extouchTriangle_of_threePeriodicOrbit⟩
  rintro ⟨hR, e, he⟩
  have hK : convexHull ℝ (Set.range (T.reindex e).points) =
      convexHull ℝ (Set.range T.points) := by
    congr 1; exact range_points_reindex e
  intro i
  have h := threePeriodicOrbit_of_extouchTriangle_eq he.symm hR i
  rw [hK] at h
  exact ⟨h.1, h.2.1⟩

/-- **Exact-labeling extouch-orbit equivalence**: for any triangles `R, T`, `R` is positively
oriented with `extouchTriangle R = T` if and only if `R` forms a 3-periodic orbit of
`outerLengthBilliard (convexHull ℝ (Set.range T.points))` with
`rightTouchPoint K (R.points i) = T.points ((finRotate 3).symm i)`. -/
theorem extouchTriangle_eq_iff_threePeriodicOrbit (R T : Affine.Triangle ℝ Plane) :
    (0 < R.toPolygon.signedArea stdPlaneOrientation ∧ extouchTriangle R = T) ↔
      ∀ i : Fin 3,
        IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
          R.points (finRotate 3 i) ∧
        rightTouchPoint (convexHull ℝ (Set.range T.points)) (R.points i) =
          T.points ((finRotate 3).symm i) := by
  refine ⟨fun ⟨hR, hRT⟩ ↦ threePeriodicOrbit_of_extouchTriangle_eq hRT hR, fun h ↦ ?_⟩
  have h_orb : ∀ i : Fin 3,
      IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
        R.points (finRotate 3 i) := fun i ↦ ⟨(h i).1, (h i).2.1⟩
  refine ⟨(exists_reindex_eq_extouchTriangle_of_threePeriodicOrbit h_orb).1,
    Affine.Simplex.ext fun j ↦ ?_⟩
  rw [extouchTriangle_points]
  have htouch := (h (finRotate 3 j)).2.2
  rw [(finRotate 3).symm_apply_apply j] at htouch
  exact (rightTouchPoint_rotate_eq_extouchPoint h_orb j).symm.trans htouch

/-- **Point-orbit converse**: any 3-periodic point `x ∈ nonsingularDomain K` about a triangular
table `K = convexHull ℝ (Set.range T.points)` spans a positively oriented triangle `R` whose
extouch triangle equals `T.reindex e` for some `e : Fin 3 ≃ Fin 3`. -/
theorem exists_reindex_eq_extouchTriangle_of_threePeriodicPoint (T : Affine.Triangle ℝ Plane)
    {x : Plane} (hx_dom : x ∈ nonsingularDomain (convexHull ℝ (Set.range T.points)))
    (hx_per : (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[3] x = x) :
    ∃ (R : Affine.Triangle ℝ Plane) (e : Fin 3 ≃ Fin 3),
      R.points 0 = x ∧
      R.points 1 = outerLengthBilliard (convexHull ℝ (Set.range T.points)) x ∧
      R.points 2 = (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[2] x ∧
      0 < R.toPolygon.signedArea stdPlaneOrientation ∧
      T.reindex e = extouchTriangle R := by
  set K := convexHull ℝ (Set.range T.points)
  set f := outerLengthBilliard K
  set x₀ := x; set x₁ := f x; set x₂ := f x₁
  have hx₀ : IsOneStepNonsingular K x₀ := mem_nonsingularDomain_iff.mp hx_dom 0
  have hx₁ : IsOneStepNonsingular K x₁ := mem_nonsingularDomain_iff.mp hx_dom 1
  have hx₂ : IsOneStepNonsingular K x₂ := mem_nonsingularDomain_iff.mp hx_dom 2
  have hKc := hull_isCompact T
  have hKv := hull_convex T
  have hKne := hull_nonempty T
  set p₀ := rightTouchPoint K x₀
  set p₁ := rightTouchPoint K x₁
  have hs₀ : Sbtw ℝ x₀ p₀ x₁ := sbtw_outerLengthBilliard hKc hKv hKne hx₀
  have hs₁ : Sbtw ℝ x₁ p₁ x₂ := sbtw_outerLengthBilliard hKc hKv hKne hx₁
  obtain ⟨t₀, ht₀, hp₀_vec⟩ := sbtw_exists_Ioo hs₀
  obtain ⟨t₁, ht₁, hp₁_vec⟩ := sbtw_exists_Ioo hs₁
  have hx01 : x₀ ≠ x₁ := fun h ↦ by
    have h0 : p₀ - x₀ = 0 := by rw [hp₀_vec, h, sub_self, smul_zero]
    exact hs₀.left_ne (sub_eq_zero.mp h0).symm
  have hp₀_mem_ℓ₀ : p₀ ∈ line[ℝ, x₀, x₁] := hs₀.wbtw.mem_affineSpan
  have hℓ₀_eq : rightSupportLine K x₀ = line[ℝ, x₀, x₁] := by
    have hr := isRightSupportLineThrough_iff.mp (rightSupportLine_spec hKc hKv hKne hx₀.notMem)
    have hmem : x₁ ∈ rightSupportLine K x₀ :=
      ((Set.ext_iff.mp (rightSupportLine_inter_thirdSupportLine_eq_singleton
        hKc hKv hKne hx₀) x₁).mpr rfl).1
    exact eq_line_of_finrank_one hr.1 hr.2.1 hmem hx01
  have hr_spec := (isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec hKc hKv hKne hx₀.notMem)).2.2.2
  have hle := hr_spec p₀ ⟨rightTouchPoint_mem_K hKc hKv hKne hx₀.notMem,
    rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx₀.notMem⟩
    p₁ (rightTouchPoint_mem_K hKc hKv hKne hx₁.notMem)
  have h0p₀ : x₀ - p₀ = (-t₀) • (x₁ - x₀) := by
    rw [show x₀ - p₀ = -(p₀ - x₀) by abel, hp₀_vec]; module
  have hp₀_area : areaForm (x₁ - x₀) (p₀ - x₀) = 0 :=
    (mem_line_iff_areaForm_eq_zero hx01).mp hp₀_mem_ℓ₀
  have harea_nn : 0 ≤ areaForm (x₁ - x₀) (p₁ - x₀) := by
    rw [h0p₀, map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
    have h1 : areaForm (x₁ - x₀) (p₁ - p₀) = areaForm (x₁ - x₀) (p₁ - x₀) := by
      rw [show p₁ - p₀ = (p₁ - x₀) - (p₀ - x₀) by abel, map_sub, hp₀_area, sub_zero]
    nlinarith [ht₀.1]
  have harea_ne : areaForm (x₁ - x₀) (p₁ - x₀) ≠ 0 := fun h0 ↦ by
    have hp₁_r₀ : p₁ ∈ rightSupportLine K x₀ := by
      rw [hℓ₀_eq]; exact (mem_line_iff_areaForm_eq_zero hx01).mpr h0
    have hp₁_t₀ : p₁ ∈ thirdSupportLine K x₀ := by
      rw [← rightSupportLine_outerLengthBilliard hKc hKv hKne hx₀]
      exact rightTouchPoint_mem_rightSupportLine hKc hKv hKne hx₁.notMem
    have hp₁_eq : p₁ = x₁ := by
      have hmem : p₁ ∈ (rightSupportLine K x₀ : Set Plane) ∩
          (thirdSupportLine K x₀ : Set Plane) := ⟨hp₁_r₀, hp₁_t₀⟩
      rw [rightSupportLine_inter_thirdSupportLine_eq_singleton hKc hKv hKne hx₀] at hmem
      exact Set.mem_singleton_iff.mp hmem
    exact rightTouchPoint_ne_self hKc hKv hKne hx₁.notMem hp₁_eq
  have hR_area_pos : 0 < areaForm (x₁ - x₀) (x₂ - x₀) := by
    have hx21 : x₂ - x₁ = t₁⁻¹ • (p₁ - x₁) := by
      rw [hp₁_vec, smul_smul, inv_mul_cancel₀ ht₁.1.ne', one_smul]
    rw [show x₂ - x₀ = (x₂ - x₁) + (x₁ - x₀) by abel, map_add,
      stdPlaneOrientation.areaForm_apply_self, add_zero, hx21, map_smul, smul_eq_mul,
      show p₁ - x₁ = (p₁ - x₀) - (x₁ - x₀) by abel, map_sub,
      stdPlaneOrientation.areaForm_apply_self, sub_zero]
    exact mul_pos (inv_pos.mpr ht₁.1) (lt_of_le_of_ne harea_nn harea_ne.symm)
  have hind : AffineIndependent ℝ ![x₀, x₁, x₂] :=
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x₀ x₁ x₂).mp hR_area_pos.ne'
  let R : Affine.Triangle ℝ Plane := ⟨![x₀, x₁, x₂], hind⟩
  have h_orbit : ∀ i : Fin 3, IsOneStepNonsingular K (R.points i) ∧
      outerLengthBilliard K (R.points i) = R.points (finRotate 3 i) := by
    intro i; fin_cases i
    · exact ⟨hx₀, rfl⟩
    · exact ⟨hx₁, rfl⟩
    · exact ⟨hx₂, hx_per⟩
  obtain ⟨hR_pos, e, he⟩ := exists_reindex_eq_extouchTriangle_of_threePeriodicOrbit h_orbit
  exact ⟨R, e, rfl, rfl, rfl, hR_pos, he⟩

/-! ### Section 3: Existence of 3-Periodic Orbits for Every Triangular Table -/

/-- The polygon hull `T.toPolygon.hull ℝ` coincides with `convexHull ℝ (Set.range T.points)`. -/
theorem toPolygon_hull_eq_convexHull_range (T : Affine.Triangle ℝ Plane) :
    T.toPolygon.hull ℝ = convexHull ℝ (Set.range T.points) := by
  rw [Polygon.hull_def, Polygon.vertexSet_def]
  rfl

/-- Every planar triangle `T : Affine.Triangle ℝ Plane` admits a minimal 3-periodic orbit inside
`nonsingularDomain (convexHull ℝ (Set.range T.points))`. -/
theorem exists_threePeriodicOrbit_triangle (T : Affine.Triangle ℝ Plane) :
    ∃ x ∈ nonsingularDomain (convexHull ℝ (Set.range T.points)),
      (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[3] x = x ∧
      x ≠ outerLengthBilliard (convexHull ℝ (Set.range T.points)) x ∧
      outerLengthBilliard (convexHull ℝ (Set.range T.points)) x ≠
        (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[2] x ∧
      x ≠ (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[2] x := by
  have aux (T' : Affine.Triangle ℝ Plane)
      (hT' : 0 < T'.toPolygon.signedArea stdPlaneOrientation)
      (hK : convexHull ℝ (Set.range T'.points) = convexHull ℝ (Set.range T.points)) :
      ∃ x ∈ nonsingularDomain (convexHull ℝ (Set.range T.points)),
        (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[3] x = x ∧
        x ≠ outerLengthBilliard (convexHull ℝ (Set.range T.points)) x ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) x ≠
          (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[2] x ∧
        x ≠ (outerLengthBilliard (convexHull ℝ (Set.range T.points)))^[2] x := by
    obtain ⟨R, hRT⟩ := exists_extouchTriangle_eq T'
    have hR : 0 < R.toPolygon.signedArea stdPlaneOrientation :=
      (signedArea_extouchTriangle_pos_iff R stdPlaneOrientation).mp (hRT ▸ hT')
    have h_orb : ∀ i : Fin 3,
        IsOneStepNonsingular (convexHull ℝ (Set.range T.points)) (R.points i) ∧
        outerLengthBilliard (convexHull ℝ (Set.range T.points)) (R.points i) =
          R.points (finRotate 3 i) := fun i ↦ by
      have hi := threePeriodicOrbit_of_extouchTriangle_eq hRT hR i
      rw [hK] at hi
      exact ⟨hi.1, hi.2.1⟩
    exact ⟨R.points 0, mem_nonsingularDomain_and_period_three_of_orbit h_orb 0⟩
  rcases lt_or_gt_of_ne (T.signedArea_toPolygon_ne_zero stdPlaneOrientation) with hneg | hpos
  · let T' : Affine.Triangle ℝ Plane := T.reindex (Equiv.swap 1 2)
    have hT' : 0 < T'.toPolygon.signedArea stdPlaneOrientation := by
      rw [signedArea_reindex_swap12]; linarith
    have hK : convexHull ℝ (Set.range T'.points) = convexHull ℝ (Set.range T.points) := by
      congr 1; exact range_points_reindex (Equiv.swap 1 2)
    exact aux T' hT' hK
  · exact aux T hpos rfl

/-- Every strictly positively convex 3-gon `Q : Polygon Plane 3` admits a minimal 3-periodic orbit
inside `nonsingularDomain (Q.hull ℝ)`. -/
theorem exists_threePeriodicOrbit_polygon_three {Q : Polygon Plane 3}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ x ∈ nonsingularDomain (Q.hull ℝ),
      (outerLengthBilliard (Q.hull ℝ))^[3] x = x ∧
      x ≠ outerLengthBilliard (Q.hull ℝ) x ∧
      outerLengthBilliard (Q.hull ℝ) x ≠ (outerLengthBilliard (Q.hull ℝ))^[2] x ∧
      x ≠ (outerLengthBilliard (Q.hull ℝ))^[2] x := by
  let T := Q.toTriangle ℝ hQ.hasNondegenerateVertices
  have hK : convexHull ℝ (Set.range T.points) = Q.hull ℝ := by
    rw [← toPolygon_hull_eq_convexHull_range T,
      Q.toTriangle_toPolygon hQ.hasNondegenerateVertices]
  simpa only [hK] using exists_threePeriodicOrbit_triangle T

/-! ### Section 4: Counterexample to Literal Equations (2)–(3) -/

private noncomputable def unitRightTriangle : Affine.Triangle ℝ Plane :=
  ⟨![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
      !₂[(0 : ℝ), 0] !₂[1, 0] !₂[0, 1]).mp (by simp)⟩

/-- Genuine-triangle counterexample refuting the literal printed relation for `triSide _ 0`, which
omits the factor of `4` on `R.volume ^ 2`. -/
theorem not_eq_sl_literal :
    ¬ ∀ R : Affine.Triangle ℝ Plane,
      (triSide (extouchTriangle R) 0) ^ 2 =
        (triSide R 0) ^ 2 - R.volume ^ 2 / (triSide R 1 * triSide R 2) := by
  intro hall
  let R := unitRightTriangle
  have htrue := triSide_extouchTriangle_zero_sq R
  have hlit := hall R
  have hvol_pos : 0 < R.volume := volume_pos R
  have hs1 : 0 < triSide R 1 := triSide_pos R 1
  have hs2 : 0 < triSide R 2 := triSide_pos R 2
  have hfrac_pos : 0 < R.volume ^ 2 / (triSide R 1 * triSide R 2) := by positivity
  have hdiff : 4 * R.volume ^ 2 / (triSide R 1 * triSide R 2) =
      R.volume ^ 2 / (triSide R 1 * triSide R 2) := by linarith
  have h4 : 4 * (R.volume ^ 2 / (triSide R 1 * triSide R 2)) =
      1 * (R.volume ^ 2 / (triSide R 1 * triSide R 2)) := by
    calc 4 * (R.volume ^ 2 / (triSide R 1 * triSide R 2))
        = 4 * R.volume ^ 2 / (triSide R 1 * triSide R 2) := by ring
      _ = R.volume ^ 2 / (triSide R 1 * triSide R 2) := hdiff
      _ = 1 * (R.volume ^ 2 / (triSide R 1 * triSide R 2)) := by ring
  linarith [mul_right_cancel₀ hfrac_pos.ne' h4]

/-- Genuine-triangle counterexample refuting the literal printed product relation for
`R.volume ^ 2`, which likewise omits the factor of `4` on `R.volume ^ 2`. -/
theorem not_eq_Ryzxa_literal :
    ¬ ∀ R : Affine.Triangle ℝ Plane,
      R.volume ^ 2 =
        triSide R 1 * triSide R 2 *
          ((triSide R 0) ^ 2 - (triSide (extouchTriangle R) 0) ^ 2) := by
  intro hall
  let R := unitRightTriangle
  have htrue := four_mul_volume_sq_eq_extouch_zero R
  have hlit := hall R
  have hvol_pos : 0 < R.volume := volume_pos R
  nlinarith

/-- Explicit right-triangle witness `R` satisfying none of the literal unscaled extouch side and
area relations. -/
theorem exists_triangle_not_eq_sl_literal :
    ∃ R : Affine.Triangle ℝ Plane,
      (triSide (extouchTriangle R) 0) ^ 2 ≠
        (triSide R 0) ^ 2 - R.volume ^ 2 / (triSide R 1 * triSide R 2) ∧
      (triSide (extouchTriangle R) 1) ^ 2 ≠
        (triSide R 1) ^ 2 - R.volume ^ 2 / (triSide R 2 * triSide R 0) ∧
      (triSide (extouchTriangle R) 2) ^ 2 ≠
        (triSide R 2) ^ 2 - R.volume ^ 2 / (triSide R 0 * triSide R 1) ∧
      R.volume ^ 2 ≠
        triSide R 1 * triSide R 2 *
          ((triSide R 0) ^ 2 - (triSide (extouchTriangle R) 0) ^ 2) := by
  let R := unitRightTriangle
  have hvol := volume_pos R
  have hs0 := triSide_pos R 0
  have hs1 := triSide_pos R 1
  have hs2 := triSide_pos R 2
  have side_ne {a x y z : ℝ} (ha : a ^ 2 = x ^ 2 - 4 * R.volume ^ 2 / (y * z))
      (hy : 0 < y) (hz : 0 < z) : a ^ 2 ≠ x ^ 2 - R.volume ^ 2 / (y * z) := by
    intro heq
    have hp : 0 < R.volume ^ 2 / (y * z) := by positivity
    have hsplit : 4 * R.volume ^ 2 / (y * z) =
        3 * (R.volume ^ 2 / (y * z)) + R.volume ^ 2 / (y * z) := by ring
    linarith
  refine ⟨R, side_ne (triSide_extouchTriangle_zero_sq R) hs1 hs2,
    side_ne (triSide_extouchTriangle_one_sq R) hs2 hs0,
    side_ne (triSide_extouchTriangle_two_sq R) hs0 hs1, ?_⟩
  have htrue := four_mul_volume_sq_eq_extouch_zero R
  intro heq; nlinarith

end Papers.arxiv_2510_11869
