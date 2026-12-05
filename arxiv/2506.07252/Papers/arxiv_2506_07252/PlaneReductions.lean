module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2506_07252.HigherDimDefs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Planar 2D Reductions and Lifting for Higher-Dimensional Chord Extrema

This module bridges higher-dimensional chord extrema in `E n` to the planar theory in `E2` via
`PlaneIso2D`, providing the shared pullback and lifting infrastructure for Section 3 and Section 4
of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`):

- Unconditional boundary image `PlaneIso2D.toFun_mem_frontier_of_mem_frontier`, segment images, and
  angle preservation `PlaneIso2D.angle_toFun`.
- Ray-endpoint and domain continuity (`zero_mem_interior_exteriorChordDomain`), plus local minimizer
  and maximizer pullbacks (`PlaneIso2D.isInteriorChordLocalMin_transfer`,
  `PlaneIso2D.isInteriorChordLocalMax_transfer`, `PlaneIso2D.isExteriorChordLocalMin_transfer`,
  `PlaneIso2D.isExteriorChordLocalMax_transfer`).
- Supporting-hyperplane pullback (`PlaneIso2D.isSupportingLine2D_of_hyperplane`), equivalence with
  `IsPlaneSupportingLine` / uniqueness of tangent lines (`isPlaneTangentLine_eq_supportingLine`),
  and lifting 2D `ConcurrentPerpendiculars` back to `E n`
  (`PlaneIso2D.exists_normal_inter_of_concurrentPerpendiculars`).
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Basic `PlaneIso2D` geometry and segment helpers -/

section PlaneHelpers

private lemma smul_unitDir_zero (r : ℝ) : r • unitDir 0 = !₂[r, 0] := by
  ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]

private lemma direction_rayLine_pr (O : E2) (φ : ℝ) :
    (rayLine O φ).direction = Submodule.span ℝ {unitDir φ} := by
  ext v
  rw [Submodule.mem_span_singleton, ← AffineSubspace.vadd_mem_iff_mem_direction _
    (self_mem_rayLine O φ), vadd_eq_add, add_comm, mem_rayLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, add_left_cancel ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]⟩⟩

lemma planeIso_map_rayLine {n : ℕ} {O : E n} (p : PlaneIso2D O) (φ : ℝ) :
    (rayLine (0 : E2) φ).map p.toAffineMap =
      AffineSubspace.mk' O (Submodule.span ℝ {p.toFun (unitDir φ) - O}) := by
  have hO_map : O ∈ (rayLine (0 : E2) φ).map p.toAffineMap :=
    ⟨0, self_mem_rayLine 0 φ, p.toFun_zero⟩
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨O, hO_map, AffineSubspace.self_mem_mk' _ _⟩
  rw [AffineSubspace.map_direction, direction_rayLine_pr, AffineSubspace.direction_mk']
  have hlin : p.toAffineMap.linear (unitDir φ) = p.toFun (unitDir φ) - O := by
    change (unitDir φ) 0 • p.e₁ + (unitDir φ) 1 • p.e₂ =
      (O + (unitDir φ) 0 • p.e₁ + (unitDir φ) 1 • p.e₂) - O
    module
  ext w; simp only [Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [map_smul, hlin]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t • unitDir φ, ⟨t, rfl⟩, by rw [map_smul, hlin]⟩

lemma PlaneIso2D.toFun_mem_frontier_of_mem_frontier {n : ℕ} {O : E n} (p : PlaneIso2D O)
    {C : Set (E n)} (hC_closed : IsClosed C) {x : E2} (hx : x ∈ frontier (p.toFun ⁻¹' C)) :
    p.toFun x ∈ frontier C := by
  have hx' := (p.preimage_isClosed hC_closed).frontier_eq ▸ hx
  refine hC_closed.frontier_eq ▸ ⟨hx'.1, fun hint ↦ hx'.2 ?_⟩
  exact interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage p.continuous_toFun) hint

lemma PlaneIso2D.image_segment {n : ℕ} {O : E n} (p : PlaneIso2D O) (x y : E2) :
    p.toFun '' segment ℝ x y = segment ℝ (p.toFun x) (p.toFun y) := by
  have haff : ∀ {a b : ℝ}, a + b = 1 →
      p.toFun (a • x + b • y) = a • p.toFun x + b • p.toFun y := fun {a b} hab ↦ by
    simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc O + (a * x 0 + b * y 0) • p.e₁ + (a * x 1 + b * y 1) • p.e₂
        = (a + b) • O + (a * x 0 + b * y 0) • p.e₁ + (a * x 1 + b * y 1) • p.e₂ := by
            rw [hab, one_smul]
      _ = a • (O + x 0 • p.e₁ + x 1 • p.e₂) + b • (O + y 0 • p.e₁ + y 1 • p.e₂) := by module
  ext Z; constructor
  · rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab, (haff hab).symm⟩
  · rintro ⟨a, b, ha, hb, hab, hZ⟩
    exact ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, (haff hab).trans hZ⟩

lemma PlaneIso2D.preimage_segment {n : ℕ} {O : E n} (p : PlaneIso2D O) (x y : E2) :
    p.toFun ⁻¹' segment ℝ (p.toFun x) (p.toFun y) = segment ℝ x y := by
  ext z
  rw [Set.mem_preimage, ← p.image_segment x y, Set.mem_image]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ p.injective_toFun hweq ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

lemma PlaneIso2D.segment_subset_plane {n : ℕ} {O : E n} (p : PlaneIso2D O) {x y : E2} :
    segment ℝ (p.toFun x) (p.toFun y) ⊆ (p.plane : Set (E n)) := by
  rw [← p.image_segment]
  rintro _ ⟨z, _, rfl⟩
  exact p.mem_plane_of_toFun z

lemma PlaneIso2D.angle_toFun {n : ℕ} {O : E n} (p : PlaneIso2D O) (x y z : E2) :
    InnerProductGeometry.angle (p.toFun x - p.toFun z) (p.toFun y - p.toFun z) =
      InnerProductGeometry.angle (x - z) (y - z) := by
  have hin : ⟪p.toFun x - p.toFun z, p.toFun y - p.toFun z⟫_ℝ = ⟪x - z, y - z⟫_ℝ := by
    have h1 : p.toFun x - p.toFun z = p.toFun (x - z) - O := by
      simp only [PlaneIso2D.toFun_def, PiLp.sub_apply]; module
    have h2 : p.toFun y - p.toFun z = p.toFun (y - z) - O := by
      simp only [PlaneIso2D.toFun_def, PiLp.sub_apply]; module
    rw [h1, h2, p.inner_toFun_sub]
  have hn1 : ‖p.toFun x - p.toFun z‖ = ‖x - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, p.dist_toFun]
  have hn2 : ‖p.toFun y - p.toFun z‖ = ‖y - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, p.dist_toFun]
  simp only [InnerProductGeometry.angle, hin, hn1, hn2]

private lemma planeIso_coord_of_ray_pos {n : ℕ} {O A : E n} (p : PlaneIso2D O)
    (hAO : A ≠ O) (he₁ : p.e₁ = ‖A - O‖⁻¹ • (A - O)) :
    p.toFun (dist O A • unitDir 0) = A ∧
    A ∈ p.plane ∧
    p.coord A = dist O A • unitDir 0 ∧
    p.toFun (p.coord A) = A := by
  have hA_eq : A = O + dist O A • p.e₁ := by
    rw [he₁, smul_smul, show dist O A = ‖A - O‖ by rw [dist_eq_norm, norm_sub_rev],
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)), one_smul, add_sub_cancel]
  have hpA : p.toFun (dist O A • unitDir 0) = A := by
    rw [PlaneIso2D.toFun_def, smul_unitDir_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    exact hA_eq.symm
  have hAmem : A ∈ p.plane := hpA ▸ p.mem_plane_of_toFun _
  have hxA : p.coord A = dist O A • unitDir 0 := by
    conv_lhs => rw [← hpA]
    exact p.coord_toFun _
  exact ⟨hpA, hAmem, hxA, (p.mem_plane_iff.mp hAmem).symm⟩

private lemma planeIso_coord_of_ray_opp {n : ℕ} {O A B : E n} (p : PlaneIso2D O)
    (hAO : A ≠ O) (hBO : B ≠ O) (hO_seg : O ∈ segment ℝ A B)
    (he₁ : p.e₁ = ‖A - O‖⁻¹ • (A - O)) :
    p.toFun (-(dist O B • unitDir 0)) = B ∧
    B ∈ p.plane ∧
    p.coord B = -(dist O B • unitDir 0) ∧
    p.toFun (p.coord B) = B := by
  obtain ⟨a, b, ha, hb, hab, hO_eq⟩ := hO_seg
  have hb0 : b ≠ 0 := by
    rintro rfl
    have ha1 : a = 1 := by linarith
    simp only [ha1, one_smul, zero_smul, add_zero] at hO_eq
    exact hAO hO_eq
  have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
  have hA_eq : A - O = dist O A • p.e₁ := by
    rw [he₁, smul_smul, show dist O A = ‖A - O‖ by rw [dist_eq_norm, norm_sub_rev],
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)), one_smul]
  have h2 : b • (B - O) = -(a • (A - O)) := by
    calc b • (B - O) = (a • A + b • B) - a • A - b • O := by module
      _ = (a + b) • O - a • A - b • O := by rw [hO_eq, hab, one_smul]
      _ = -(a • (A - O)) := by module
  have h3 := congr_arg (b⁻¹ • ·) h2
  rw [inv_smul_smul₀ hb_pos.ne', smul_neg, smul_smul, hA_eq, smul_smul] at h3
  have hBO_vec : B - O = -(((a / b) * dist O A) • p.e₁) := by rw [h3]; module
  have hrB_eq : dist O B = (a / b) * dist O A := by
    have hrA_pos : 0 < dist O A := dist_pos.mpr hAO.symm
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ by
      have hb1 : b = 1 := by linarith
      rw [← h, zero_smul, zero_add, hb1, one_smul] at hO_eq
      exact hBO hO_eq
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_neg, norm_smul, p.norm_e₁, mul_one,
      Real.norm_eq_abs, abs_of_pos (mul_pos (div_pos ha_pos hb_pos) hrA_pos)]
  have hB_eq : B = O - dist O B • p.e₁ := by
    rw [hrB_eq, sub_eq_add_neg]; exact eq_add_of_sub_eq' hBO_vec
  have hpB : p.toFun (-(dist O B • unitDir 0)) = B := by
    rw [PlaneIso2D.toFun_def, smul_unitDir_zero]
    simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_smul,
      add_zero, neg_smul, ← sub_eq_add_neg]
    exact hB_eq.symm
  have hBmem : B ∈ p.plane := hpB ▸ p.mem_plane_of_toFun _
  have hxB : p.coord B = -(dist O B • unitDir 0) := by
    conv_lhs => rw [← hpB]
    exact p.coord_toFun _
  exact ⟨hpB, hBmem, hxB, (p.mem_plane_iff.mp hBmem).symm⟩

private lemma planeIso_coord_of_ray_same {n : ℕ} {O A B : E n} (p : PlaneIso2D O)
    (hBO : B ≠ O) (hAB : A ≠ B) (hB_seg : B ∈ segment ℝ O A)
    (he₁ : p.e₁ = ‖A - O‖⁻¹ • (A - O)) :
    0 < dist O B ∧ dist O B < dist O A ∧
    p.toFun (dist O B • unitDir 0) = B ∧
    B ∈ p.plane ∧
    p.coord B = dist O B • unitDir 0 ∧
    p.toFun (p.coord B) = B := by
  rw [segment_eq_image] at hB_seg
  rcases hB_seg with ⟨t, ht, hB_eq⟩
  dsimp only at hB_eq
  have ht0 : t ≠ 0 := by rintro rfl; apply hBO; simpa using hB_eq.symm
  have ht1 : t ≠ 1 := by rintro rfl; apply hAB; simpa using hB_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hAO : A ≠ O := fun h ↦ hBO (by rw [← hB_eq, h, ← add_smul, sub_add_cancel, one_smul])
  have hrA_pos : 0 < dist O A := dist_pos.mpr hAO.symm
  have hBO_vec : B - O = t • (A - O) := by rw [← hB_eq]; module
  have hrB_eq : dist O B = t * dist O A := by
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg ht_pos.le,
      dist_eq_norm, norm_sub_rev]
  have hA_eq : A - O = dist O A • p.e₁ := by
    rw [he₁, smul_smul, show dist O A = ‖A - O‖ by rw [dist_eq_norm, norm_sub_rev],
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)), one_smul]
  have hpB : p.toFun (dist O B • unitDir 0) = B := by
    rw [PlaneIso2D.toFun_def, smul_unitDir_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    rw [hrB_eq, mul_smul, ← hA_eq, ← hBO_vec, add_sub_cancel]
  have hBmem : B ∈ p.plane := hpB ▸ p.mem_plane_of_toFun _
  have hxB : p.coord B = dist O B • unitDir 0 := by
    conv_lhs => rw [← hpB]
    exact p.coord_toFun _
  exact ⟨dist_pos.mpr hBO.symm, by rw [hrB_eq]; nlinarith, hpB, hBmem, hxB,
    (p.mem_plane_iff.mp hBmem).symm⟩

end PlaneHelpers

/-! ### Exterior chord domain continuity and local extremum pullbacks -/

section DomainAndPullbacks

private lemma rayLine_s_bddAbove {C₂ : Set E2} (hC₂_conv : Convex ℝ C₂) {φ R rM : ℝ}
    (hrM_lt : rM < R) (hM_int : rM • unitDir φ ∈ interior C₂) (hR_out : R • unitDir φ ∉ C₂) :
    BddAbove {t : ℝ | 0 ≤ t ∧ t • unitDir φ ∈ C₂} := by
  refine ⟨R, fun t ⟨_, htC⟩ ↦ by_contra fun hgt ↦ ?_⟩
  push Not at hgt
  have hden : t - rM ≠ 0 := by linarith
  have hs : R = ((t - R) / (t - rM)) * rM + ((R - rM) / (t - rM)) * t := by
    field_simp [hden]; ring
  have hR_mem : R • unitDir φ =
      ((t - R) / (t - rM)) • (rM • unitDir φ) + ((R - rM) / (t - rM)) • (t • unitDir φ) := by
    conv_lhs => rw [hs]
    rw [add_smul, smul_smul, smul_smul]
  exact hR_out (hR_mem ▸ hC₂_conv (interior_subset hM_int) htC
    (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    (by field_simp [hden]; ring))

private lemma rayLine_inter_exterior_param {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (h0 : (0 : E2) ∉ C₂) {φ R rM : ℝ} (hrM_pos : 0 < rM)
    (hrM_lt : rM < R) (hM_int : rM • unitDir φ ∈ interior C₂)
    (hR_out : R • unitDir φ ∉ C₂) :
    let S := {t : ℝ | 0 ≤ t ∧ t • unitDir φ ∈ C₂}
    0 < sInf S ∧ sInf S < rM ∧ rM < sSup S ∧ sSup S < R ∧
    (rayLine (0 : E2) φ : Set E2) ∩ C₂ =
      segment ℝ (sSup S • unitDir φ) (sInf S • unitDir φ) ∧
    sSup S • unitDir φ ≠ sInf S • unitDir φ ∧
    sInf S • unitDir φ ∈ segment ℝ (0 : E2) (sSup S • unitDir φ) := by
  intro S
  have hS_ne : S.Nonempty := ⟨rM, hrM_pos.le, interior_subset hM_int⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hC₂_closed.preimage (continuous_id.smul continuous_const))
  have hS_bdd : BddAbove S := rayLine_s_bddAbove hC₂_conv hrM_lt hM_int hR_out
  have hS_bdd_below : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have hmax_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hmin_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd_below
  have hmin_pos : 0 < sInf S := lt_of_le_of_ne hmin_mem.1 fun h ↦
    h0 (by simpa [← h] using hmin_mem.2)
  have hmin_lt_M : sInf S < rM := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hM_int)
    set δ := min (ε / 2) (rM / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hm : (rM - δ) • unitDir φ ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rM - δ) • unitDir φ - rM • unitDir φ =
        (-δ) • unitDir φ by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (rM / 2)])
    linarith [csInf_le hS_bdd_below ⟨by linarith [min_le_right (ε / 2) (rM / 2)], hm⟩]
  have hM_lt_max : rM < sSup S := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hM_int)
    have hm : (rM + ε / 2) • unitDir φ ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rM + ε / 2) • unitDir φ - rM • unitDir φ =
        (ε / 2) • unitDir φ by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith)
    linarith [le_csSup hS_bdd ⟨by linarith, hm⟩]
  have hmax_lt_R : sSup S < R := by
    have hle : sSup S ≤ R := csSup_le hS_ne fun t ⟨_, htC⟩ ↦ by_contra fun hgt ↦ by
      push Not at hgt
      have hden : t - rM ≠ 0 := by linarith
      have hs : R = ((t - R) / (t - rM)) * rM + ((R - rM) / (t - rM)) * t := by
        field_simp [hden]; ring
      have hR_mem : R • unitDir φ =
          ((t - R) / (t - rM)) • (rM • unitDir φ) + ((R - rM) / (t - rM)) • (t • unitDir φ) := by
        conv_lhs => rw [hs]
        rw [add_smul, smul_smul, smul_smul]
      exact hR_out (hR_mem ▸ hC₂_conv (interior_subset hM_int) htC
        (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
        (by field_simp [hden]; ring))
    exact lt_of_le_of_ne hle fun h ↦ hR_out (h ▸ hmax_mem.2)
  have hseg_eq : (rayLine (0 : E2) φ : Set E2) ∩ C₂ =
      segment ℝ (sSup S • unitDir φ) (sInf S • unitDir φ) := by
    ext X; constructor
    · rintro ⟨hXl, hXC⟩
      rcases mem_rayLine_iff.mp hXl with ⟨t, rfl⟩
      rw [zero_add] at hXC ⊢
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        have hden : rM - t ≠ 0 := by linarith
        have hzero : (0 : E2) = (rM / (rM - t)) • (t • unitDir φ) +
            ((-t) / (rM - t)) • (rM • unitDir φ) := by
          ext i; simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hden]; ring
        exact h0 (hzero ▸ hC₂_conv hXC (interior_subset hM_int)
          (div_nonneg hrM_pos.le (by linarith)) (div_nonneg (by linarith) (by linarith))
          (by field_simp [hden]; ring))
      have ht_ge : sInf S ≤ t := csInf_le hS_bdd_below ⟨ht_pos.le, hXC⟩
      have ht_le : t ≤ sSup S := le_csSup hS_bdd ⟨ht_pos.le, hXC⟩
      have hden : 0 < sSup S - sInf S := by linarith
      set lam : ℝ := (sSup S - t) / (sSup S - sInf S)
      refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
        div_nonneg (by linarith) hden.le, by ring, ?_⟩
      rw [show (1 - lam) • (sSup S • unitDir φ) + lam • (sInf S • unitDir φ) =
        ((1 - lam) * sSup S + lam * sInf S) • unitDir φ by module]
      congr 1; dsimp [lam]; field_simp [hden.ne']; ring
    · intro hX
      refine ⟨?_, hC₂_conv.segment_subset hmax_mem.2 hmin_mem.2 hX⟩
      rcases hX with ⟨a, b, _, _, hab, rfl⟩
      refine mem_rayLine_iff.mpr ⟨a * sSup S + b * sInf S, ?_⟩
      rw [zero_add]; module
  have hne : sSup S • unitDir φ ≠ sInf S • unitDir φ := fun h ↦ by
    have hd := congr_arg (⟪unitDir φ, ·⟫_ℝ) h
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one] at hd
    linarith
  have hB_seg : sInf S • unitDir φ ∈ segment ℝ (0 : E2) (sSup S • unitDir φ) := by
    have hden : 0 < sSup S := by linarith
    refine ⟨1 - sInf S / sSup S, sInf S / sSup S,
      sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
      div_nonneg hmin_pos.le hden.le, by ring, ?_⟩
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hden.ne']
  exact ⟨hmin_pos, hmin_lt_M, hM_lt_max, hmax_lt_R, hseg_eq, hne, hB_seg⟩

lemma zero_mem_interior_exteriorChordDomain {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (h0 : (0 : E2) ∉ C₂) {rA rB : ℝ} (hrB : 0 < rB) (hrBA : rB < rA)
    (hseg : (rayLine (0 : E2) 0 : Set E2) ∩ C₂ = segment ℝ (rA • unitDir 0) (rB • unitDir 0))
    (hmeet : (segment ℝ (rA • unitDir 0) (rB • unitDir 0) ∩ interior C₂).Nonempty) :
    (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) ∧
    exteriorFarEndpoint C₂ 0 0 = rA • unitDir 0 ∧
    exteriorNearEndpoint C₂ 0 0 = rB • unitDir 0 ∧
    ContinuousAt (exteriorFarEndpoint C₂ 0) 0 ∧
    ContinuousAt (exteriorNearEndpoint C₂ 0) 0 := by
  rcases hmeet with ⟨M, hM_seg, hM_int⟩
  rw [segment_eq_image] at hM_seg
  obtain ⟨t, ht, hM_eq⟩ := hM_seg
  dsimp only at hM_eq
  set rM : ℝ := (1 - t) * rA + t * rB
  have hM_vec : M = rM • unitDir 0 := by rw [← hM_eq]; dsimp [rM]; module
  have hray_out : ∀ {s : ℝ}, (s < rB ∨ rA < s) → s • unitDir 0 ∉ C₂ := fun {s} hs hmem ↦ by
    have hm := (Set.ext_iff.mp hseg (s • unitDir 0)).mp
      ⟨mem_rayLine_iff.mpr ⟨s, (zero_add _).symm⟩, hmem⟩
    rcases hm with ⟨a, b, ha, hb, hab, heq⟩
    have hd := congr_arg (⟪unitDir 0, ·⟫_ℝ) heq
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir,
      one_pow, mul_one] at hd
    rcases hs with hlt | hgt <;> nlinarith
  have hrM_ltA : rM < rA := by
    by_contra hge; push Not at hge
    have h1 : t = 0 := by nlinarith [ht.1, ht.2, hrBA]
    have hMA : M = rA • unitDir 0 := by rw [hM_vec]; dsimp [rM]; rw [h1]; ring_nf
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hMA ▸ hM_int))
    exact hray_out (s := rA + ε / 2) (Or.inr (lt_add_of_pos_right rA (half_pos hε))) (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rA + ε / 2) • unitDir 0 - rA • unitDir 0 =
        (ε / 2) • unitDir 0 by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]; linarith))
  have hrB_ltM : rB < rM := by
    by_contra hle; push Not at hle
    have h1 : t = 1 := by nlinarith [ht.1, ht.2, hrBA]
    have hMB : M = rB • unitDir 0 := by rw [hM_vec]; dsimp [rM]; rw [h1]; ring_nf
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hMB ▸ hM_int))
    set δ := min (ε / 2) (rB / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    exact hray_out (s := rB - δ) (Or.inl (by linarith)) (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rB - δ) • unitDir 0 - rB • unitDir 0 =
        (-δ) • unitDir 0 by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ]; linarith [min_le_left (ε / 2) (rB / 2)]))
  have hrM_pos : 0 < rM := by linarith
  have hM_int' : rM • unitDir 0 ∈ interior C₂ := hM_vec ▸ hM_int
  set R : ℝ := rA + 1
  have hR_lt : rM < R := by dsimp [R]; linarith
  have hR_out : R • unitDir 0 ∉ C₂ := hray_out (s := R) (Or.inr (by dsimp [R]; linarith))
  have hcont_ray : ∀ r : ℝ, Continuous (fun φ : ℝ ↦ r • unitDir φ) := fun r ↦ by
    have hcu : unitDir = fun φ ↦ Real.cos φ • unitDir 0 + Real.sin φ • rot90 (unitDir 0) := by
      funext φ; ext i; fin_cases i <;>
        simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero]
    rw [hcu]; fun_prop
  have hev_dom : ∀ᶠ φ in 𝓝 (0 : ℝ), φ ∈ exteriorChordDomain C₂ 0 ∧
      rM • unitDir φ ∈ interior C₂ ∧ R • unitDir φ ∉ C₂ := by
    filter_upwards
      [(hcont_ray rM).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hM_int'),
       (hcont_ray R).continuousAt.preimage_mem_nhds (hC₂_closed.isOpen_compl.mem_nhds hR_out)]
      with φ hMφ hRφ
    have hpar := rayLine_inter_exterior_param hC₂_closed hC₂_conv h0 hrM_pos hR_lt hMφ hRφ
    exact ⟨mem_exteriorChordDomain_iff.mpr
      ⟨_, _, hpar.2.2.2.2.2.1, hpar.2.2.2.2.1, hpar.2.2.2.2.2.2⟩, hMφ, hRφ⟩
  have h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) :=
    mem_interior_iff_mem_nhds.mpr (hev_dom.mono fun _ h ↦ h.1)
  have h0_eq : exteriorFarEndpoint C₂ 0 0 = rA • unitDir 0 ∧
      exteriorNearEndpoint C₂ 0 0 = rB • unitDir 0 :=
    exteriorEndpoints_unique h0
      (fun h ↦ by
        have hd := congr_arg (⟪unitDir 0, ·⟫_ℝ) h
        simp only [inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow,
          mul_one] at hd
        linarith)
      hseg ⟨1 - rB / rA, rB / rA, sub_nonneg.mpr ((div_le_one (by linarith)).mpr hrBA.le),
        div_nonneg hrB.le (by linarith), by ring, by
          rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (by linarith)]⟩
  have hS_endpoints : ∀ {φ : ℝ}, rM • unitDir φ ∈ interior C₂ → R • unitDir φ ∉ C₂ →
      let S := {t : ℝ | 0 ≤ t ∧ t • unitDir φ ∈ C₂}
      exteriorFarEndpoint C₂ 0 φ = sSup S • unitDir φ ∧
      exteriorNearEndpoint C₂ 0 φ = sInf S • unitDir φ := by
    intro φ hMφ hRφ S
    have hpar := rayLine_inter_exterior_param hC₂_closed hC₂_conv h0 hrM_pos hR_lt hMφ hRφ
    exact exteriorEndpoints_unique h0 hpar.2.2.2.2.2.1 hpar.2.2.2.2.1 hpar.2.2.2.2.2.2
  have hA_C : rA • unitDir 0 ∈ C₂ := (hseg ▸ left_mem_segment ℝ _ _).2
  have hB_C : rB • unitDir 0 ∈ C₂ := (hseg ▸ right_mem_segment ℝ _ _).2
  have hcontA : ContinuousAt (exteriorFarEndpoint C₂ 0) 0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    set δ := min (ε / 2) ((rA - rM) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hA_out : (rA + δ) • unitDir 0 ∉ C₂ := hray_out (s := rA + δ) (Or.inr (by linarith))
    have hA_in : (rA - δ) • unitDir 0 ∈ interior C₂ := by
      have hden : rA - rM ≠ 0 := by linarith
      have hcomb : (rA - δ) • unitDir 0 = (δ / (rA - rM)) • (rM • unitDir 0) +
          (1 - δ / (rA - rM)) • (rA • unitDir 0) := by
        rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hden]; ring
      have hle1 : δ / (rA - rM) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith [min_le_right (ε / 2) ((rA - rM) / 2)])
      rw [hcomb]
      exact hC₂_conv.combo_interior_self_mem_interior hM_int' hA_C
        (div_pos hδ (by linarith)) (sub_nonneg.mpr hle1) (by ring)
    have hdir_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (rA • unitDir φ) (rA • unitDir 0) < ε / 2 :=
      (hcont_ray rA).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hev_dom,
      (hcont_ray (rA + δ)).continuousAt.preimage_mem_nhds (hC₂_closed.isOpen_compl.mem_nhds hA_out),
      (hcont_ray (rA - δ)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hA_in),
      hdir_ev] with φ ⟨_, hMφ, hRφ⟩ h_out h_in hdir
    obtain ⟨hfar, _⟩ := hS_endpoints hMφ hRφ
    have hpar := rayLine_inter_exterior_param hC₂_closed hC₂_conv h0 hrM_pos hR_lt hMφ hRφ
    set S := {t : ℝ | 0 ≤ t ∧ t • unitDir φ ∈ C₂}
    have hS_bdd : BddAbove S := rayLine_s_bddAbove hC₂_conv hR_lt hMφ hRφ
    have hge : rA - δ ≤ sSup S := le_csSup hS_bdd
      ⟨by linarith [min_le_right (ε / 2) ((rA - rM) / 2)], interior_subset h_in⟩
    have hle : sSup S ≤ rA + δ := by
      by_contra hgt; push Not at hgt
      have hmax_mem : sSup S • unitDir φ ∈ C₂ := (hpar.2.2.2.2.1 ▸ left_mem_segment ℝ _ _).2
      have hden : sSup S - rM ≠ 0 := by linarith [hpar.2.2.1]
      have hcomb : (rA + δ) • unitDir φ =
          ((sSup S - (rA + δ)) / (sSup S - rM)) • (rM • unitDir φ) +
          (((rA + δ) - rM) / (sSup S - rM)) • (sSup S • unitDir φ) := by
        rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hden]; ring
      exact h_out (by
        dsimp only; rw [hcomb]
        exact hC₂_conv (interior_subset hMφ) hmax_mem
          (div_nonneg (by linarith) (by linarith [hpar.2.2.1]))
          (div_nonneg (by linarith) (by linarith [hpar.2.2.1])) (by field_simp [hden]; ring))
    rw [h0_eq.1, hfar]
    have htri := dist_triangle (sSup S • unitDir φ) (rA • unitDir φ) (rA • unitDir 0)
    have h1 : dist (sSup S • unitDir φ) (rA • unitDir φ) ≤ δ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    linarith [min_le_left (ε / 2) ((rA - rM) / 2)]
  have hcontB : ContinuousAt (exteriorNearEndpoint C₂ 0) 0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    set δ := min (ε / 2) (min ((rM - rB) / 2) (rB / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by positivity))
    have hB_out : (rB - δ) • unitDir 0 ∉ C₂ := hray_out (s := rB - δ) (Or.inl (by linarith))
    have hB_in : (rB + δ) • unitDir 0 ∈ interior C₂ := by
      have hden : rM - rB ≠ 0 := by linarith
      have hcomb : (rB + δ) • unitDir 0 = (δ / (rM - rB)) • (rM • unitDir 0) +
          (1 - δ / (rM - rB)) • (rB • unitDir 0) := by
        rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hden]; ring
      have hle1 : δ / (rM - rB) ≤ 1 := (div_le_one (by linarith)).mpr (by
        linarith [min_le_right (ε / 2) (min ((rM - rB) / 2) (rB / 2)),
          min_le_left ((rM - rB) / 2) (rB / 2)])
      rw [hcomb]
      exact hC₂_conv.combo_interior_self_mem_interior hM_int' hB_C
        (div_pos hδ (by linarith)) (sub_nonneg.mpr hle1) (by ring)
    have hdir_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), dist (rB • unitDir φ) (rB • unitDir 0) < ε / 2 :=
      (hcont_ray rB).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hev_dom,
      (hcont_ray (rB - δ)).continuousAt.preimage_mem_nhds (hC₂_closed.isOpen_compl.mem_nhds hB_out),
      (hcont_ray (rB + δ)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hB_in),
      hdir_ev] with φ ⟨_, hMφ, hRφ⟩ h_out h_in hdir
    obtain ⟨_, hnear⟩ := hS_endpoints hMφ hRφ
    have hpar := rayLine_inter_exterior_param hC₂_closed hC₂_conv h0 hrM_pos hR_lt hMφ hRφ
    set S := {t : ℝ | 0 ≤ t ∧ t • unitDir φ ∈ C₂}
    have hS_bdd_below : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    have hle : sInf S ≤ rB + δ := csInf_le hS_bdd_below
      ⟨by linarith [min_le_right (ε / 2) (min ((rM - rB) / 2) (rB / 2)),
          min_le_right ((rM - rB) / 2) (rB / 2)], interior_subset h_in⟩
    have hge : rB - δ ≤ sInf S := by
      by_contra hlt; push Not at hlt
      have hmin_mem : sInf S • unitDir φ ∈ C₂ := (hpar.2.2.2.2.1 ▸ right_mem_segment ℝ _ _).2
      have hden : rM - sInf S ≠ 0 := by linarith [hpar.2.1]
      have hcomb : (rB - δ) • unitDir φ =
          ((rM - (rB - δ)) / (rM - sInf S)) • (sInf S • unitDir φ) +
          (((rB - δ) - sInf S) / (rM - sInf S)) • (rM • unitDir φ) := by
        rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hden]; ring
      exact h_out (by
        dsimp only; rw [hcomb]
        exact hC₂_conv hmin_mem (interior_subset hMφ)
          (div_nonneg (by linarith) (by linarith [hpar.2.1]))
          (div_nonneg (by linarith) (by linarith [hpar.2.1])) (by field_simp [hden]; ring))
    rw [h0_eq.2, hnear]
    have htri := dist_triangle (sInf S • unitDir φ) (rB • unitDir φ) (rB • unitDir 0)
    have h1 : dist (sInf S • unitDir φ) (rB • unitDir φ) ≤ δ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    linarith [min_le_left (ε / 2) (min ((rM - rB) / 2) (rB / 2))]
  exact ⟨h0_dom, h0_eq.1, h0_eq.2, hcontA, hcontB⟩

private lemma ray_radius_le_of_frontier {C₂ : Set E2} (hC₂_conv : Convex ℝ C₂)
    (h0 : (0 : E2) ∈ interior C₂) {r t : ℝ} {v : E2} (hr : 0 < r) (hrt : r < t)
    (hfr : r • v ∉ interior C₂) (ht : t • v ∈ C₂) : False := by
  have ht0 : 0 < t := lt_trans hr hrt
  have hcomb : r • v = (r / t) • (t • v) + (1 - r / t) • (0 : E2) := by
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ ht0.ne']
  exact hfr (hcomb ▸ hC₂_conv.combo_self_interior_mem_interior ht h0 (div_nonneg hr.le ht0.le)
    (sub_pos.mpr ((div_lt_one ht0).mpr hrt)) (by ring))

private lemma planeIso_coord_ray_endpoints_interior {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    (hchord : IsInteriorChord C O A_star B_star)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    let rA := dist O A_star
    let rB := dist O B_star
    0 < rA ∧ 0 < rB ∧ p.coord A_star = rA • unitDir 0 ∧ p.coord B_star = -(rB • unitDir 0) ∧
    p.toFun (p.coord A_star) = A_star ∧ p.toFun (p.coord B_star) = B_star ∧
    (0 : E2) ∈ interior C₂ ∧ (0 : ℝ) ∈ finiteChordSet C₂ 0 ∧
    chordForwardEndpoint C₂ 0 0 = p.coord A_star ∧
    chordBackwardEndpoint C₂ 0 0 = p.coord B_star := by
  intro C₂ rA rB
  obtain ⟨_, hAO, hBO⟩ := hchord.ne_endpoints hO
  obtain ⟨hA_fr0, hB_fr0, hO_seg⟩ := isInteriorChord_iff.mp hchord
  have hrA : 0 < rA := dist_pos.mpr hAO.symm
  have hrB : 0 < rB := dist_pos.mpr hBO.symm
  obtain ⟨hpA, _, hxA, htoA⟩ := planeIso_coord_of_ray_pos p hAO he₁
  obtain ⟨hpB, _, hxB, htoB⟩ := planeIso_coord_of_ray_opp p hAO hBO hO_seg he₁
  have hmeet : ((p.plane : Set (E n)) ∩ interior C).Nonempty :=
    ⟨p.toFun 0, SetLike.mem_coe.mpr (p.mem_plane_of_toFun 0), by rwa [p.toFun_zero]⟩
  have h0_int : (0 : E2) ∈ interior C₂ :=
    (p.interior_preimage_eq hC_conv hmeet).symm ▸ (by simpa [p.toFun_zero] using hO)
  have hA_fr : p.coord A_star ∈ frontier C₂ :=
    (p.frontier_preimage_eq hC_closed hC_conv hmeet).symm ▸ (by simpa [htoA] using hA_fr0)
  have hB_fr : p.coord B_star ∈ frontier C₂ :=
    (p.frontier_preimage_eq hC_closed hC_conv hmeet).symm ▸ (by simpa [htoB] using hB_fr0)
  have hA_not_int : rA • unitDir 0 ∉ interior C₂ := hxA ▸ hA_fr.2
  have hB_not_int : rB • (-unitDir 0) ∉ interior C₂ := by
    rw [smul_neg, ← hxB]; exact hB_fr.2
  have hC₂_closed := p.preimage_isClosed hC_closed
  have hC₂_conv := p.preimage_convex hC_conv
  have hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0 := by
    refine mem_finiteChordSet_iff.mpr
      (Metric.isBounded_iff_subset_closedBall (0 : E2) |>.mpr ⟨max rA rB, ?_⟩)
    rintro X ⟨hXl, hXC⟩
    obtain ⟨t, rfl⟩ := mem_rayLine_iff.mp hXl
    rw [zero_add] at hXC ⊢
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_unitDir, mul_one,
      Real.norm_eq_abs, abs_le]
    refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩ <;> push Not at *
    · exact ray_radius_le_of_frontier (C₂ := C₂) hC₂_conv h0_int (r := rB) (t := -t)
        (v := -unitDir 0) hrB (by linarith [le_max_right rA rB]) hB_not_int
        (by simpa [smul_neg, neg_smul] using hXC)
    · exact ray_radius_le_of_frontier (C₂ := C₂) hC₂_conv h0_int (r := rA) (t := t)
        (v := unitDir 0) hrA (by linarith [le_max_left rA rB]) hA_not_int hXC
  have hfwd_eq : chordForwardEndpoint C₂ 0 0 = p.coord A_star := by
    have hle : chordForwardRadius C₂ 0 0 ≤ rA := by
      refine csSup_le ⟨0, le_rfl, by simpa using interior_subset h0_int⟩ fun t ⟨_, htC⟩ ↦
        by_contra fun hgt ↦ ?_
      rw [zero_add] at htC
      exact ray_radius_le_of_frontier hC₂_conv h0_int hrA (not_le.mp hgt) hA_not_int htC
    have hge : rA ≤ chordForwardRadius C₂ 0 0 :=
      le_csSup (chordForwardRadius_bddAbove hfin)
        ⟨hrA.le, by rw [zero_add, ← hxA]; exact (hC₂_closed.frontier_eq ▸ hA_fr).1⟩
    have hfwd_def : chordForwardEndpoint C₂ 0 0 = 0 + chordForwardRadius C₂ 0 0 • unitDir 0 := rfl
    rw [hfwd_def, zero_add, le_antisymm hle hge, hxA]
  have hbwd_eq : chordBackwardEndpoint C₂ 0 0 = p.coord B_star := by
    have hle : chordBackwardRadius C₂ 0 0 ≤ rB := by
      refine csSup_le ⟨0, le_rfl, by simpa using interior_subset h0_int⟩ fun t ⟨_, htC⟩ ↦
        by_contra fun hgt ↦ ?_
      rw [zero_sub, ← smul_neg] at htC
      exact ray_radius_le_of_frontier hC₂_conv h0_int hrB (not_le.mp hgt) hB_not_int htC
    have hge : rB ≤ chordBackwardRadius C₂ 0 0 :=
      le_csSup (chordBackwardRadius_bddAbove hfin)
        ⟨hrB.le, by
          rw [zero_sub]
          change -(dist O B_star • unitDir 0) ∈ C₂
          rw [← hxB]; exact (hC₂_closed.frontier_eq ▸ hB_fr).1⟩
    have hbwd_def :
        chordBackwardEndpoint C₂ 0 0 = 0 - chordBackwardRadius C₂ 0 0 • unitDir 0 := rfl
    rw [hbwd_def, zero_sub, le_antisymm hle hge, hxB]
  exact ⟨hrA, hrB, hxA, hxB, htoA, htoB, h0_int, hfin, hfwd_eq, hbwd_eq⟩

private lemma isInteriorChord_pullback_nhds {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    (hchord : IsInteriorChord C O A_star B_star)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O))
    {U V : Set (E n)} (hU : IsOpen U) (hV : IsOpen V) (hAU : A_star ∈ U) (hBV : B_star ∈ V) :
    ∀ᶠ φ in 𝓝 (0 : ℝ),
      let C₂ := p.toFun ⁻¹' C
      let Aφ := chordForwardEndpoint C₂ 0 φ
      let Bφ := chordBackwardEndpoint C₂ 0 φ
      IsInteriorChord C O (p.toFun Aφ) (p.toFun Bφ) ∧
      p.toFun Aφ ∈ U ∧ p.toFun Bφ ∈ V ∧
      convexChordLength C₂ 0 φ = dist (p.toFun Aφ) (p.toFun Bφ) := by
  have hprep := planeIso_coord_ray_endpoints_interior hC_closed hC_conv hO hchord p he₁
  set C₂ := p.toFun ⁻¹' C
  have hC₂_closed := p.preimage_isClosed hC_closed
  have hC₂_conv := p.preimage_convex hC_conv
  have htoA := hprep.2.2.2.2.1
  have htoB := hprep.2.2.2.2.2.1
  have h0_int := hprep.2.2.2.2.2.2.1
  have hfin0 := hprep.2.2.2.2.2.2.2.1
  have hfwd0 := hprep.2.2.2.2.2.2.2.2.1
  have hbwd0 := hprep.2.2.2.2.2.2.2.2.2
  have hcA : ContinuousAt (fun φ ↦ p.toFun (chordForwardEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp
      (continuousAt_chordForwardEndpoint hC₂_closed hC₂_conv h0_int hfin0)
  have hcB : ContinuousAt (fun φ ↦ p.toFun (chordBackwardEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp
      (continuousAt_chordBackwardEndpoint hC₂_closed hC₂_conv h0_int hfin0)
  filter_upwards [(isOpen_finiteChordSet hC₂_closed hC₂_conv h0_int).mem_nhds hfin0,
    hcA.preimage_mem_nhds (by simpa [hfwd0, htoA] using hU.mem_nhds hAU),
    hcB.preimage_mem_nhds (by simpa [hbwd0, htoB] using hV.mem_nhds hBV)] with φ hφ hUφ hVφ
  have hseg := rayLine_inter_eq_segment hC₂_closed hC₂_conv h0_int hφ
  have h0_seg : (0 : E2) ∈ segment ℝ (chordForwardEndpoint C₂ 0 φ) (chordBackwardEndpoint C₂ 0 φ) :=
    hseg ▸ ⟨self_mem_rayLine 0 φ, interior_subset h0_int⟩
  have hO_seg : O ∈ segment ℝ (p.toFun (chordForwardEndpoint C₂ 0 φ))
      (p.toFun (chordBackwardEndpoint C₂ 0 φ)) := by
    rw [← p.image_segment]
    exact ⟨0, h0_seg, p.toFun_zero⟩
  refine ⟨isInteriorChord_iff.mpr
    ⟨p.toFun_mem_frontier_of_mem_frontier hC_closed
        (chordForwardEndpoint_mem_frontier hC₂_closed h0_int hφ),
      p.toFun_mem_frontier_of_mem_frontier hC_closed
        (chordBackwardEndpoint_mem_frontier hC₂_closed h0_int hφ),
      hO_seg⟩, hUφ, hVφ, ?_⟩
  change dist (chordForwardEndpoint C₂ 0 φ) (chordBackwardEndpoint C₂ 0 φ) =
    dist (p.toFun (chordForwardEndpoint C₂ 0 φ)) (p.toFun (chordBackwardEndpoint C₂ 0 φ))
  exact (p.dist_toFun _ _).symm

lemma PlaneIso2D.isInteriorChordLocalMin_transfer {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    (hmin : IsInteriorChordLocalMin C O A_star B_star)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    (0 : E2) ∈ interior C₂ ∧ (0 : ℝ) ∈ finiteChordSet C₂ 0 ∧
    chordForwardEndpoint C₂ 0 0 = p.coord A_star ∧
    chordBackwardEndpoint C₂ 0 0 = p.coord B_star ∧
    IsLocalMin (convexChordLength C₂ 0) 0 := by
  intro C₂
  obtain ⟨hchord_star, U, V, hU, hV, hAU, hBV, hle⟩ := isInteriorChordLocalMin_iff.mp hmin
  have hprep := planeIso_coord_ray_endpoints_interior hC_closed hC_conv hO hchord_star p he₁
  refine ⟨hprep.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.1,
    hprep.2.2.2.2.2.2.2.2.2, ?_⟩
  have h0 : convexChordLength C₂ 0 0 = dist A_star B_star := by
    change dist (chordForwardEndpoint C₂ 0 0) (chordBackwardEndpoint C₂ 0 0) = dist A_star B_star
    rw [hprep.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2, ← p.dist_toFun,
      hprep.2.2.2.2.1, hprep.2.2.2.2.2.1]
  filter_upwards
    [isInteriorChord_pullback_nhds hC_closed hC_conv hO hchord_star p he₁ hU hV hAU hBV]
    with φ ⟨hchord, hUφ, hVφ, hdist⟩
  linarith [hle _ _ hchord hUφ hVφ]

lemma PlaneIso2D.isInteriorChordLocalMax_transfer {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    (hmax : IsInteriorChordLocalMax C O A_star B_star)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    (0 : E2) ∈ interior C₂ ∧ (0 : ℝ) ∈ finiteChordSet C₂ 0 ∧
    chordForwardEndpoint C₂ 0 0 = p.coord A_star ∧
    chordBackwardEndpoint C₂ 0 0 = p.coord B_star ∧
    IsLocalMax (convexChordLength C₂ 0) 0 := by
  intro C₂
  obtain ⟨hchord_star, U, V, hU, hV, hAU, hBV, hge⟩ := isInteriorChordLocalMax_iff.mp hmax
  have hprep := planeIso_coord_ray_endpoints_interior hC_closed hC_conv hO hchord_star p he₁
  refine ⟨hprep.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.1,
    hprep.2.2.2.2.2.2.2.2.2, ?_⟩
  have h0 : convexChordLength C₂ 0 0 = dist A_star B_star := by
    change dist (chordForwardEndpoint C₂ 0 0) (chordBackwardEndpoint C₂ 0 0) = dist A_star B_star
    rw [hprep.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2, ← p.dist_toFun,
      hprep.2.2.2.2.1, hprep.2.2.2.2.2.1]
  filter_upwards
    [isInteriorChord_pullback_nhds hC_closed hC_conv hO hchord_star p he₁ hU hV hAU hBV]
    with φ ⟨hchord, hUφ, hVφ, hdist⟩
  linarith [hge _ _ hchord hUφ hVφ]

private lemma exteriorEndpoints_mem_frontier_e2 {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (h0 : (0 : E2) ∉ C₂) {φ : ℝ} (hφ : φ ∈ exteriorChordDomain C₂ 0) :
    exteriorFarEndpoint C₂ 0 φ ∈ frontier C₂ ∧
      exteriorNearEndpoint C₂ 0 φ ∈ frontier C₂ := by
  obtain ⟨hAB, hseg, hB_seg⟩ := exteriorEndpoints_spec hφ
  set A := exteriorFarEndpoint C₂ 0 φ
  set B := exteriorNearEndpoint C₂ 0 φ
  have hA_C : A ∈ C₂ := (hseg ▸ left_mem_segment ℝ A B).2
  have hB_C : B ∈ C₂ := (hseg ▸ right_mem_segment ℝ A B).2
  have hAO : A ≠ 0 := fun h ↦ h0 (h ▸ hA_C)
  have hBO : B ≠ 0 := fun h ↦ h0 (h ▸ hB_C)
  have hA_ray : A ∈ rayLine (0 : E2) φ := (hseg ▸ left_mem_segment ℝ A B).1
  rw [segment_eq_image] at hB_seg
  obtain ⟨tB, htB, hB_eq⟩ := hB_seg
  dsimp only at hB_eq
  have htB_pos : 0 < tB :=
    lt_of_le_of_ne htB.1 (by rintro rfl; exact hBO (by simpa using hB_eq.symm))
  have htB_lt1 : tB < 1 := lt_of_le_of_ne htB.2 (by rintro rfl; exact hAB (by simpa using hB_eq))
  have hB_smul : B = tB • A := by simpa using hB_eq.symm
  refine ⟨hC₂_closed.frontier_eq ▸ ⟨hA_C, fun hA_int ↦ ?_⟩,
    hC₂_closed.frontier_eq ▸ ⟨hB_C, fun hB_int ↦ ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
    set δ := ε / (2 * ‖A‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hAO))
    have hmem : (1 + δ) • A ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • A - A = δ • A by module,
        norm_smul, Real.norm_of_nonneg hδ.le, show δ * ‖A‖ = ε / 2 by
          dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hAO]]; linarith)
    have hray' : (1 + δ) • A ∈ rayLine (0 : E2) φ := by
      rcases mem_rayLine_iff.mp hA_ray with ⟨s, hs⟩
      refine mem_rayLine_iff.mpr ⟨(1 + δ) * s, ?_⟩
      rw [zero_add, mul_smul, ← zero_add (s • unitDir φ), ← hs]
    have hseg_mem := (Set.ext_iff.mp hseg ((1 + δ) • A)).mp ⟨hray', hmem⟩
    rw [segment_eq_image] at hseg_mem
    obtain ⟨u, hu, hu_eq⟩ := hseg_mem
    dsimp only at hu_eq
    have hcoeff : ((1 - u) + u * tB) • A = (1 + δ) • A := by
      simpa [hB_smul, add_smul, smul_smul] using hu_eq
    have h1 := sub_eq_zero.mpr hcoeff
    rw [← sub_smul] at h1
    rcases smul_eq_zero.mp h1 with hnum | hzero
    · nlinarith [hu.1, hu.2]
    · exact hAO hzero
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hB_int)
    set δ := min (tB / 2) (ε / (2 * ‖A‖))
    have hδ : 0 < δ := lt_min (half_pos htB_pos)
      (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hAO)))
    have hmem : (tB - δ) • A ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (tB - δ) • A - B = (-δ) • A by
          rw [hB_smul]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      have hle : δ ≤ ε / (2 * ‖A‖) := min_le_right _ _
      have hmul := (le_div_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hAO))).mp hle
      linarith)
    have hray' : (tB - δ) • A ∈ rayLine (0 : E2) φ := by
      rcases mem_rayLine_iff.mp hA_ray with ⟨s, hs⟩
      refine mem_rayLine_iff.mpr ⟨(tB - δ) * s, ?_⟩
      rw [zero_add, mul_smul, ← zero_add (s • unitDir φ), ← hs]
    have hseg_mem := (Set.ext_iff.mp hseg ((tB - δ) • A)).mp ⟨hray', hmem⟩
    rw [segment_eq_image] at hseg_mem
    obtain ⟨u, hu, hu_eq⟩ := hseg_mem
    dsimp only at hu_eq
    have hcoeff : ((1 - u) + u * tB) • A = (tB - δ) • A := by
      simpa [hB_smul, add_smul, smul_smul] using hu_eq
    have h1 := sub_eq_zero.mpr hcoeff
    rw [← sub_smul] at h1
    rcases smul_eq_zero.mp h1 with hnum | hzero
    · nlinarith [hu.1, hu.2]
    · exact hAO hzero

private lemma planeIso_coord_ray_endpoints_exterior {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∉ C)
    (hchord : IsExteriorChord C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    let rA := dist O A_star
    let rB := dist O B_star
    0 < rB ∧ rB < rA ∧ p.coord A_star = rA • unitDir 0 ∧ p.coord B_star = rB • unitDir 0 ∧
    p.toFun (p.coord A_star) = A_star ∧ p.toFun (p.coord B_star) = B_star ∧
    (0 : E2) ∉ C₂ ∧ (interior C₂).Nonempty ∧
    (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) ∧
    exteriorFarEndpoint C₂ 0 0 = p.coord A_star ∧
    exteriorNearEndpoint C₂ 0 0 = p.coord B_star ∧
    ContinuousAt (exteriorFarEndpoint C₂ 0) 0 ∧
    ContinuousAt (exteriorNearEndpoint C₂ 0) 0 := by
  intro C₂ rA rB
  obtain ⟨hA_fr, hB_fr, hB_seg, hseg_chord⟩ := isExteriorChord_iff.mp hchord
  have hAB : A_star ≠ B_star := fun heq ↦ by
    rcases hmeet with ⟨M, hM_seg, hM_int⟩
    rw [heq, segment_same, mem_singleton_iff] at hM_seg
    exact hB_fr.2 (hM_seg ▸ hM_int)
  obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC_closed hO
  obtain ⟨hpA, _, hxA, htoA⟩ := planeIso_coord_of_ray_pos p hAO he₁
  obtain ⟨hrB, hrBA, hpB, _, hxB, htoB⟩ := planeIso_coord_of_ray_same p hBO hAB hB_seg he₁
  have hC₂_closed := p.preimage_isClosed hC_closed
  have hC₂_conv := p.preimage_convex hC_conv
  have h0_not : (0 : E2) ∉ C₂ := by simpa [C₂, p.toFun_zero] using hO
  have hmeet_plane : ((p.plane : Set (E n)) ∩ interior C).Nonempty := by
    rcases hmeet with ⟨M, hM_seg, hM_int⟩
    refine ⟨M, ?_, hM_int⟩
    rw [← htoA, ← htoB] at hM_seg
    exact p.segment_subset_plane hM_seg
  have hmap0 : (rayLine (0 : E2) 0).map p.toAffineMap =
      AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) := by
    rw [planeIso_map_rayLine]
    have hunit : p.toFun (unitDir 0) - O = p.e₁ := by
      rw [PlaneIso2D.toFun_def]
      simp only [unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero,
        one_smul, zero_smul, add_zero, add_sub_cancel_left]
    have hA_eq : A_star - O = rA • p.e₁ := by
      have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
      rw [he₁, smul_smul, hrA_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
        one_smul]
    congr 1; rw [hunit, hA_eq]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 rA (by linarith)) p.e₁).symm
  have hseg0 : (rayLine (0 : E2) 0 : Set E2) ∩ C₂ =
      segment ℝ (rA • unitDir 0) (rB • unitDir 0) := by
    ext x
    have h1 : x ∈ (rayLine (0 : E2) 0 : Set E2) ↔
        p.toFun x ∈ (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) := by
      rw [← hmap0]; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ p.injective_toFun hyx ▸ hy⟩
    have h2 : p.toFun x ∈ (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) ∩ C ↔
        p.toFun x ∈ segment ℝ A_star B_star := Set.ext_iff.mp hseg_chord (p.toFun x)
    have h3 : p.toFun x ∈ segment ℝ A_star B_star ↔
        x ∈ segment ℝ (rA • unitDir 0) (rB • unitDir 0) := by
      rw [← hpA, ← hpB, ← p.preimage_segment]; rfl
    exact (and_congr_left fun _ ↦ h1).trans (h2.trans h3)
  rcases hmeet with ⟨M₀, hM₀_seg, hM₀_int⟩
  have hMp : M₀ ∈ p.plane := by
    rw [← htoA, ← htoB] at hM₀_seg; exact p.segment_subset_plane hM₀_seg
  have hM₂_int : p.coord M₀ ∈ interior C₂ := by
    rw [p.interior_preimage_eq hC_conv hmeet_plane, mem_preimage, (p.mem_plane_iff.mp hMp).symm]
    exact hM₀_int
  have hM₂_seg : p.coord M₀ ∈ segment ℝ (rA • unitDir 0) (rB • unitDir 0) := by
    rwa [← p.preimage_segment, mem_preimage, hpA, hpB, (p.mem_plane_iff.mp hMp).symm]
  have hmeet₂ : (segment ℝ (rA • unitDir 0) (rB • unitDir 0) ∩ interior C₂).Nonempty :=
    ⟨p.coord M₀, hM₂_seg, hM₂_int⟩
  have hz := zero_mem_interior_exteriorChordDomain hC₂_closed hC₂_conv h0_not hrB hrBA hseg0 hmeet₂
  exact ⟨hrB, hrBA, hxA, hxB, htoA, htoB, h0_not, ⟨p.coord M₀, hM₂_int⟩,
    hz.1, by rw [hz.2.1, hxA], by rw [hz.2.2.1, hxB], hz.2.2.2.1, hz.2.2.2.2⟩

private lemma isExteriorChord_pullback_nhds {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∉ C)
    (hchord : IsExteriorChord C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O))
    {U V : Set (E n)} (hU : IsOpen U) (hV : IsOpen V) (hAU : A_star ∈ U) (hBV : B_star ∈ V) :
    ∀ᶠ φ in 𝓝 (0 : ℝ),
      let C₂ := p.toFun ⁻¹' C
      let Aφ := exteriorFarEndpoint C₂ 0 φ
      let Bφ := exteriorNearEndpoint C₂ 0 φ
      IsExteriorChord C O (p.toFun Aφ) (p.toFun Bφ) ∧
      p.toFun Aφ ∈ U ∧ p.toFun Bφ ∈ V ∧
      exteriorChordLength C₂ 0 φ = dist (p.toFun Aφ) (p.toFun Bφ) := by
  have hprep := planeIso_coord_ray_endpoints_exterior hC_closed hC_conv hO hchord hmeet p he₁
  set C₂ := p.toFun ⁻¹' C
  have hC₂_closed := p.preimage_isClosed hC_closed
  have htoA := hprep.2.2.2.2.1
  have htoB := hprep.2.2.2.2.2.1
  have h0_not := hprep.2.2.2.2.2.2.1
  have h0_int := hprep.2.2.2.2.2.2.2.2.1
  have hfar0 := hprep.2.2.2.2.2.2.2.2.2.1
  have hnear0 := hprep.2.2.2.2.2.2.2.2.2.2.1
  have hcA : ContinuousAt (fun φ ↦ p.toFun (exteriorFarEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp hprep.2.2.2.2.2.2.2.2.2.2.2.1
  have hcB : ContinuousAt (fun φ ↦ p.toFun (exteriorNearEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp hprep.2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [mem_interior_iff_mem_nhds.mp h0_int,
    hcA.preimage_mem_nhds (by simpa [hfar0, htoA] using hU.mem_nhds hAU),
    hcB.preimage_mem_nhds (by simpa [hnear0, htoB] using hV.mem_nhds hBV)] with φ hφ hUφ hVφ
  obtain ⟨_, hseg, hB_seg⟩ := exteriorEndpoints_spec hφ
  obtain ⟨hA_fr, hB_fr⟩ := exteriorEndpoints_mem_frontier_e2 hC₂_closed h0_not hφ
  set Aφ := exteriorFarEndpoint C₂ 0 φ
  set Bφ := exteriorNearEndpoint C₂ 0 φ
  have hAφ_C : p.toFun Aφ ∈ C := (hC_closed.frontier_eq ▸
    p.toFun_mem_frontier_of_mem_frontier hC_closed hA_fr).1
  have hAO_ne : p.toFun Aφ ≠ O := fun h ↦ hO (h ▸ hAφ_C)
  have hAφ_ne0 : Aφ ≠ 0 := fun h ↦ hAO_ne (by rw [h, p.toFun_zero])
  have hAφ_ray : Aφ ∈ rayLine (0 : E2) φ := (hseg ▸ left_mem_segment ℝ Aφ Bφ).1
  have hray_eq : rayLine (0 : E2) φ = AffineSubspace.mk' 0 (Submodule.span ℝ {Aφ}) := by
    obtain ⟨t, ht⟩ := mem_rayLine_iff.mp hAφ_ray
    have ht0 : t ≠ 0 := by rintro rfl; exact hAφ_ne0 (by simpa using ht)
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨0, self_mem_rayLine 0 φ, AffineSubspace.self_mem_mk' _ _⟩
    rw [direction_rayLine_pr, AffineSubspace.direction_mk', ht, zero_add]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht0) (unitDir φ)).symm
  have hmap_eq : (rayLine (0 : E2) φ).map p.toAffineMap =
      AffineSubspace.mk' O (Submodule.span ℝ {p.toFun Aφ - O}) := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨O, ⟨0, self_mem_rayLine 0 φ, p.toFun_zero⟩, AffineSubspace.self_mem_mk' _ _⟩
    rw [AffineSubspace.map_direction, hray_eq, AffineSubspace.direction_mk',
      AffineSubspace.direction_mk', Submodule.map_span, Set.image_singleton]
    congr 1; congr 1
    change Aφ 0 • p.e₁ + Aφ 1 • p.e₂ = (O + Aφ 0 • p.e₁ + Aφ 1 • p.e₂) - O
    module
  have hseg_n : (AffineSubspace.mk' O (Submodule.span ℝ {p.toFun Aφ - O}) : Set (E n)) ∩ C =
      segment ℝ (p.toFun Aφ) (p.toFun Bφ) := by
    rw [← hmap_eq, ← p.image_segment Aφ Bφ, ← hseg]
    ext Z; constructor
    · rintro ⟨⟨x, hx_ray, rfl⟩, hxC⟩
      exact ⟨x, ⟨hx_ray, hxC⟩, rfl⟩
    · rintro ⟨x, ⟨hx_ray, hxC⟩, rfl⟩
      exact ⟨⟨x, hx_ray, rfl⟩, hxC⟩
  have hB_seg_n : p.toFun Bφ ∈ segment ℝ O (p.toFun Aφ) := by
    have hmem : p.toFun Bφ ∈ p.toFun '' segment ℝ 0 Aφ := ⟨Bφ, hB_seg, rfl⟩
    rw [p.image_segment, p.toFun_zero] at hmem
    exact hmem
  exact ⟨isExteriorChord_iff.mpr
      ⟨p.toFun_mem_frontier_of_mem_frontier hC_closed hA_fr,
        p.toFun_mem_frontier_of_mem_frontier hC_closed hB_fr, hB_seg_n, hseg_n⟩,
    hUφ, hVφ, by rw [exteriorChordLength_eq_dist h0_not hφ, p.dist_toFun]⟩

lemma PlaneIso2D.isExteriorChordLocalMin_transfer {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∉ C)
    (hmin : IsExteriorChordLocalMin C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    (0 : E2) ∉ C₂ ∧ (interior C₂).Nonempty ∧
    (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) ∧
    exteriorFarEndpoint C₂ 0 0 = p.coord A_star ∧
    exteriorNearEndpoint C₂ 0 0 = p.coord B_star ∧
    IsLocalMin (exteriorChordLength C₂ 0) 0 := by
  intro C₂
  obtain ⟨hchord_star, U, V, hU, hV, hAU, hBV, hle⟩ := isExteriorChordLocalMin_iff.mp hmin
  have hprep := planeIso_coord_ray_endpoints_exterior hC_closed hC_conv hO hchord_star hmeet p he₁
  refine ⟨hprep.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.1,
    hprep.2.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have h0 : exteriorChordLength C₂ 0 0 = dist A_star B_star := by
    rw [exteriorChordLength_eq_dist hprep.2.2.2.2.2.2.1
        (interior_subset hprep.2.2.2.2.2.2.2.2.1),
      hprep.2.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2.2.1,
      ← p.dist_toFun, hprep.2.2.2.2.1, hprep.2.2.2.2.2.1]
  filter_upwards
    [isExteriorChord_pullback_nhds hC_closed hC_conv hO hchord_star hmeet p he₁ hU hV hAU hBV]
    with φ ⟨hchord, hUφ, hVφ, hdist⟩
  linarith [hle _ _ hchord hUφ hVφ]

lemma PlaneIso2D.isExteriorChordLocalMax_transfer {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∉ C)
    (hmax : IsExteriorChordLocalMax C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O)) :
    let C₂ := p.toFun ⁻¹' C
    (0 : E2) ∉ C₂ ∧ (interior C₂).Nonempty ∧
    (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) ∧
    exteriorFarEndpoint C₂ 0 0 = p.coord A_star ∧
    exteriorNearEndpoint C₂ 0 0 = p.coord B_star ∧
    IsLocalMax (exteriorChordLength C₂ 0) 0 := by
  intro C₂
  obtain ⟨hchord_star, U, V, hU, hV, hAU, hBV, hge⟩ := isExteriorChordLocalMax_iff.mp hmax
  have hprep := planeIso_coord_ray_endpoints_exterior hC_closed hC_conv hO hchord_star hmeet p he₁
  refine ⟨hprep.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.1,
    hprep.2.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have h0 : exteriorChordLength C₂ 0 0 = dist A_star B_star := by
    rw [exteriorChordLength_eq_dist hprep.2.2.2.2.2.2.1
        (interior_subset hprep.2.2.2.2.2.2.2.2.1),
      hprep.2.2.2.2.2.2.2.2.2.1, hprep.2.2.2.2.2.2.2.2.2.2.1,
      ← p.dist_toFun, hprep.2.2.2.2.1, hprep.2.2.2.2.2.1]
  filter_upwards
    [isExteriorChord_pullback_nhds hC_closed hC_conv hO hchord_star hmeet p he₁ hU hV hAU hBV]
    with φ ⟨hchord, hUφ, hVφ, hdist⟩
  linarith [hge _ _ hchord hUφ hVφ]

end DomainAndPullbacks

/-! ### Supporting hyperplanes, tangent uniqueness, and concurrency lifting -/

section SupportingAndLifting

lemma isPlaneSupportingLine_iff_isSupportingLine2D {C : Set E2} {P : E2}
    {l : AffineSubspace ℝ E2} :
    IsPlaneSupportingLine C P l ↔ IsSupportingLine2D C P l := by
  rw [isPlaneSupportingLine_iff, isSupportingLine2D_iff]
  constructor
  · rintro ⟨hPC, n, hn, rfl, hle⟩
    refine ⟨hPC, AffineSubspace.self_mem_mk' _ _, ?_, n, hn, fun v hv ↦ ?_, hle⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton]
      exact fun h0 ↦ hn (by simpa using congr_arg rot90 h0)
    · rw [AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
      rcases hv with ⟨t, rfl⟩
      rw [inner_smul_right, inner_self_rot90, mul_zero]
  · intro hl
    have hl' : IsSupportingLine2D C P l := isSupportingLine2D_iff.mpr hl
    rcases hl'.exists_unit_normal with ⟨n, hn, hl_eq, hle⟩
    exact ⟨hl'.mem_set, n, fun h0 ↦ by simp [h0] at hn, hl_eq, hle⟩

lemma PlaneIso2D.isSupportingLine2D_of_hyperplane {n : ℕ} {O : E n} (p : PlaneIso2D O)
    {C : Set (E n)} {H : AffineSubspace ℝ (E n)} {x : E2}
    (hmeet : ((p.plane : Set (E n)) ∩ interior C).Nonempty)
    (hH : IsSupportingHyperplane C (p.toFun x) H) :
    ∃ l : AffineSubspace ℝ E2,
      IsSupportingLine2D (p.toFun ⁻¹' C) x l ∧
      IsPlaneSupportingLine (p.toFun ⁻¹' C) x l ∧
      l.map p.toAffineMap = H ⊓ p.plane := by
  rcases isSupportingHyperplane_iff.mp hH with ⟨hxC, hxH, u, hu_ne, rfl, hu_le⟩
  set u₂ : E2 := !₂[⟪u, p.e₁⟫_ℝ, ⟪u, p.e₂⟫_ℝ]
  have hinner_eq : ∀ y : E2, ⟪u, p.toFun y - p.toFun x⟫_ℝ = ⟪u₂, y - x⟫_ℝ := fun y ↦ by
    have hsub : p.toFun y - p.toFun x = (y 0 - x 0) • p.e₁ + (y 1 - x 1) • p.e₂ := by
      simp only [PlaneIso2D.toFun_def]; module
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
    conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by
    rcases hmeet with ⟨Z, hZp, hZint⟩
    have hZ_H : Z ∈ AffineSubspace.mk' (p.toFun x) (Submodule.span ℝ {u})ᗮ := by
      obtain ⟨z, rfl⟩ := p.range_toFun.symm.subset hZp
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
      intro v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
      rw [inner_smul_left, conj_trivial, hinner_eq z, h0, inner_zero_left, mul_zero]
    exact (IsSupportingHyperplane.not_mem_interior
      (isSupportingHyperplane_iff.mpr ⟨hxC, hxH, u, hu_ne, rfl, hu_le⟩) hZ_H) hZint
  set l : AffineSubspace ℝ E2 := AffineSubspace.mk' x (Submodule.span ℝ {rot90 u₂})
  have hl_plane : IsPlaneSupportingLine (p.toFun ⁻¹' C) x l :=
    isPlaneSupportingLine_iff.mpr
      ⟨hxC, u₂, hu₂_ne, rfl, fun y hy ↦ (hinner_eq y) ▸ hu_le (p.toFun y) hy⟩
  have hl_2d : IsSupportingLine2D (p.toFun ⁻¹' C) x l :=
    isPlaneSupportingLine_iff_isSupportingLine2D.mp hl_plane
  refine ⟨l, hl_2d, hl_plane, ?_⟩
  ext Z; constructor
  · rintro ⟨y, hy_l, rfl⟩
    refine ⟨?_, p.mem_plane_of_toFun y⟩
    change p.toFun y ∈ (AffineSubspace.mk' (p.toFun x) (Submodule.span ℝ {u})ᗮ : Set (E n))
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    rw [inner_smul_left, conj_trivial, hinner_eq y]
    dsimp only [l] at hy_l
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub] at hy_l
    rcases hy_l with ⟨s, hs⟩
    rw [← hs, inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
  · rintro ⟨hZH, hZp⟩
    obtain ⟨y, rfl⟩ := p.range_toFun.symm.subset hZp
    refine ⟨y, ?_, rfl⟩
    dsimp only [l]
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub] at hZH
    have h0 : ⟪u₂, y - x⟫_ℝ = 0 := by
      rw [← hinner_eq y]
      exact hZH u (Submodule.subset_span (Set.mem_singleton u))
    rcases (inner_eq_zero_iff_rot90 hu₂_ne).mp h0 with ⟨t, ht⟩
    exact ⟨t, ht.symm⟩

lemma isPlaneTangentLine_eq_supportingLine {C : Set E2} (hC_closed : IsClosed C) {P : E2}
    {t l : AffineSubspace ℝ E2} (ht : IsPlaneTangentLine C P t)
    (hl : IsPlaneSupportingLine C P l) : t = l := by
  rcases isPlaneTangentLine_iff.mp ht with
    ⟨_, n, r, δ, h, hn_norm, hr_pos, hδ_pos, ht_eq, hh_cont, hh0, hderiv_h, hgraph⟩
  rcases isPlaneSupportingLine_iff.mp hl with ⟨_, u, hu_ne, hl_eq, hu_le⟩
  have hn_ne : n ≠ 0 := fun h0 ↦ by simp [h0] at hn_norm
  have hIoo_nhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ_pos
  let X_curve : ℝ → E2 := fun s ↦ P + s • rot90 n + h s • (-n)
  have hX_cont : ContinuousAt X_curve 0 :=
    (continuousAt_const.add (continuous_id.continuousAt.smul continuousAt_const)).add
      ((hh_cont.continuousAt hIoo_nhds).smul continuousAt_const)
  have hineq_ev : ∀ᶠ s in 𝓝 (0 : ℝ), s * ⟪u, rot90 n⟫_ℝ + h s * ⟪u, -n⟫_ℝ ≤ 0 := by
    filter_upwards [hX_cont (by simpa [X_curve, hh0] using Metric.ball_mem_nhds P hr_pos),
      hIoo_nhds] with s hball hs_mem
    have hsub : X_curve s - P = s • rot90 n + h s • (-n) := by dsimp [X_curve]; module
    have hc1 : ⟪rot90 n, X_curve s - P⟫_ℝ = s := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_rot90,
        inner_neg_right, inner_rot90_self, real_inner_self_eq_norm_sq, hn_norm]; ring
    have hc2 : ⟪-n, X_curve s - P⟫_ℝ = h s := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_left,
        inner_neg_left, inner_neg_right, neg_neg, inner_self_rot90,
        real_inner_self_eq_norm_sq, hn_norm]; ring
    have hle := hu_le (X_curve s) (hC_closed.closure_eq ▸ frontier_subset_closure
      ((hgraph (X_curve s) hball).mpr ⟨by rw [hc1]; exact hs_mem, by rw [hc1, hc2]⟩))
    rwa [hsub, inner_add_right, inner_smul_right, inner_smul_right] at hle
  have htend : Tendsto (fun s : ℝ ↦ ⟪u, rot90 n⟫_ℝ + (s⁻¹ * h s) * ⟪u, -n⟫_ℝ) (𝓝[≠] 0)
      (𝓝 ⟪u, rot90 n⟫_ℝ) := by
    have hs : Tendsto (fun s : ℝ ↦ s⁻¹ * h s) (𝓝[≠] 0) (𝓝 0) := by
      simpa [smul_eq_mul, hh0] using hderiv_h.tendsto_slope_zero
    simpa using (tendsto_const_nhds (x := ⟪u, rot90 n⟫_ℝ)).add
      (hs.mul (tendsto_const_nhds (x := ⟪u, -n⟫_ℝ)))
  have hle_zero : ⟪u, rot90 n⟫_ℝ ≤ 0 := by
    refine le_of_tendsto
      (htend.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne')) ?_
    filter_upwards [nhdsWithin_le_nhds hineq_ev, self_mem_nhdsWithin] with s hle (hs : 0 < s)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le)
    rwa [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, ← mul_assoc] at hmul
  have hge_zero : 0 ≤ ⟪u, rot90 n⟫_ℝ := by
    refine ge_of_tendsto
      (htend.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Iio (0 : ℝ)) ↦ hx.ne)) ?_
    filter_upwards [nhdsWithin_le_nhds hineq_ev, self_mem_nhdsWithin] with s hle (hs : s < 0)
    have hmul := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hs.le)
    rwa [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hs.ne, one_mul, ← mul_assoc] at hmul
  have horth : ⟪rot90 n, u⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
  obtain ⟨c, hc⟩ := (inner_rot90_eq_zero_iff hn_ne).mp horth
  have hc_ne : c ≠ 0 := fun h0 ↦ hu_ne (by simp [hc, h0])
  rw [ht_eq, hl_eq, hc, rot90_smul]
  congr 1; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc_ne) (rot90 n)).symm

lemma PlaneIso2D.exists_normal_inter_of_concurrentPerpendiculars {n : ℕ}
    {O A_star B_star : E n} {H₁ H₂ : AffineSubspace ℝ (E n)} {L : Submodule ℝ (E n)}
    (p : PlaneIso2D O) {l₁ l₂ : AffineSubspace ℝ E2}
    (hL_dim : Module.finrank ℝ L + 2 = n)
    (hp_orth : p.plane.direction = Lᗮ)
    (hL₁ : L ≤ H₁.direction) (hL₂ : L ≤ H₂.direction)
    (hH₁_dim : Module.finrank ℝ H₁.direction + 1 = n)
    (hH₂_dim : Module.finrank ℝ H₂.direction + 1 = n)
    (hA_p : A_star ∈ p.plane) (hB_p : B_star ∈ p.plane)
    (hl₁_dim : Module.finrank ℝ l₁.direction = 1)
    (hl₂_dim : Module.finrank ℝ l₂.direction = 1)
    (hl₁_map : l₁.map p.toAffineMap = H₁ ⊓ p.plane)
    (hl₂_map : l₂.map p.toAffineMap = H₂ ⊓ p.plane)
    (hBA_dir : B_star - A_star ∈ Submodule.span ℝ {p.toFun (unitDir 0) - O})
    {C₂ : Set E2} (hl₁_sup : IsSupportingLine2D C₂ (p.coord A_star) l₁)
    (hl₂_sup : IsSupportingLine2D C₂ (p.coord B_star) l₂)
    (h0_l₁ : (0 : E2) ∉ l₁) (h0_l₂ : (0 : E2) ∉ l₂)
    (hA_ray0 : p.coord A_star ∈ rayLine (0 : E2) 0)
    (hB_ray0 : p.coord B_star ∈ rayLine (0 : E2) 0)
    (hcpp : ConcurrentPerpendiculars l₁ l₂ (rayLine 0 0) (p.coord A_star) (p.coord B_star) 0) :
    ∃ Q : E n, Q ∈ normalLine H₁ A_star ∧ Q ∈ normalLine H₂ B_star ∧
      Q ∈ orthogonalHyperplane O A_star B_star := by
  have hlin_inj : Function.Injective p.toAffineMap.linear := fun x y hxy ↦
    p.injective_toFun (by
      have hfx : p.toFun x = O + p.toAffineMap.linear x := by
        change O + x 0 • p.e₁ + x 1 • p.e₂ = O + (x 0 • p.e₁ + x 1 • p.e₂); rw [add_assoc]
      have hfy : p.toFun y = O + p.toAffineMap.linear y := by
        change O + y 0 • p.e₁ + y 1 • p.e₂ = O + (y 0 • p.e₁ + y 1 • p.e₂); rw [add_assoc]
      rw [hfx, hfy, hxy])
  have hspan_dir : ∀ {H : AffineSubspace ℝ (E n)} {l : AffineSubspace ℝ E2},
      L ≤ H.direction → Module.finrank ℝ H.direction + 1 = n →
      Module.finrank ℝ l.direction = 1 → l.map p.toAffineMap = H ⊓ p.plane →
      H.direction = L ⊔ (l.map p.toAffineMap).direction := by
    intro H l hLH hHdim hldim hlmap
    have hmap_le : (l.map p.toAffineMap).direction ≤ (H ⊓ p.plane).direction :=
      AffineSubspace.direction_le hlmap.le
    have hsup_le : L ⊔ (l.map p.toAffineMap).direction ≤ H.direction :=
      sup_le hLH (hmap_le.trans ((AffineSubspace.direction_inf H p.plane).trans inf_le_left))
    have hinf_bot : L ⊓ (l.map p.toAffineMap).direction = ⊥ := by
      rw [eq_bot_iff]; rintro v ⟨hvL, hvm⟩
      have hvp : v ∈ Lᗮ := hp_orth ▸ ((AffineSubspace.direction_inf H p.plane).trans inf_le_right)
        (hmap_le hvm)
      exact inner_self_eq_zero.mp (hvp v hvL)
    have hmap_dim : Module.finrank ℝ (l.map p.toAffineMap).direction = 1 := by
      rw [AffineSubspace.map_direction]
      exact (Submodule.equivMapOfInjective _ hlin_inj l.direction).finrank_eq.symm.trans hldim
    refine (Submodule.eq_of_le_of_finrank_eq hsup_le ?_).symm
    have hs := Submodule.finrank_sup_add_finrank_inf_eq L (l.map p.toAffineMap).direction
    rw [hinf_bot, finrank_bot, add_zero, hmap_dim] at hs
    omega
  have hdir₁ := hspan_dir hL₁ hH₁_dim hl₁_dim hl₁_map
  have hdir₂ := hspan_dir hL₂ hH₂_dim hl₂_dim hl₂_map
  rcases hl₁_sup.exists_unit_normal with ⟨n₁, hn₁, hl₁_eq, _⟩
  rcases hl₂_sup.exists_unit_normal with ⟨n₂, hn₂, hl₂_eq, _⟩
  have hrot_ne : ∀ {P n_vec : E2} {l : AffineSubspace ℝ E2},
      ‖n_vec‖ = 1 → (0 : E2) ∉ l → P ∈ rayLine (0 : E2) 0 →
      l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n_vec}) →
      ⟪rot90 n_vec, rot90 (unitDir 0)⟫_ℝ ≠ 0 := by
    intro P nv l hnv h0l hP hl_eq h0
    rw [inner_rot90_rot90] at h0
    have hnv_ne : nv ≠ 0 := fun h ↦ by simp [h] at hnv
    obtain ⟨c, hc⟩ := (inner_eq_zero_iff_rot90 hnv_ne).mp h0
    obtain ⟨t, ht⟩ := mem_rayLine_iff.mp hP
    apply h0l
    rw [hl_eq, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    exact ⟨-t * c, by rw [ht, zero_add, hc]; module⟩
  have h1_rot := hrot_ne hn₁ h0_l₁ hA_ray0 hl₁_eq
  have h2_rot := hrot_ne hn₂ h0_l₂ hB_ray0 hl₂_eq
  have heq := ((concurrentPerpendiculars_iff_perp_points_eq
    (P₁ := p.coord A_star) (P₂ := p.coord B_star) (A₀ := p.coord A_star)
    (B₀ := p.coord B_star) (O := 0) (φ := 0) h1_rot h2_rot).mp
    (hl₁_eq ▸ hl₂_eq ▸ hcpp))
  set s : ℝ := ⟪rot90 n₁, p.coord A_star - 0⟫_ℝ / ⟪rot90 n₁, rot90 (unitDir 0)⟫_ℝ
  set P : E2 := s • rot90 (unitDir 0)
  have hPO : P ∈ perpLine (rayLine 0 0) 0 := by
    rw [mem_perpLine_rayLine_iff, sub_zero, inner_smul_right, inner_self_rot90, mul_zero]
  have hPA : P ∈ perpLine l₁ (p.coord A_star) := by
    rw [hl₁_eq, mem_perpLine_mk'_singleton_iff, inner_sub_right, sub_eq_zero]
    dsimp only [P]
    rw [inner_smul_right]
    dsimp only [s]
    rw [div_mul_cancel₀ _ h1_rot, sub_zero]
  have hPB : P ∈ perpLine l₂ (p.coord B_star) := by
    rw [hl₂_eq, mem_perpLine_mk'_singleton_iff, inner_sub_right, sub_eq_zero]
    dsimp only [P]
    rw [inner_smul_right,
      show s = ⟪rot90 n₂, p.coord B_star - 0⟫_ℝ / ⟪rot90 n₂, rot90 (unitDir 0)⟫_ℝ from heq,
      div_mul_cancel₀ _ h2_rot, sub_zero]
  set Q := p.toFun P
  have hQ_mem_normal : ∀ {A : E n} {H : AffineSubspace ℝ (E n)} {l : AffineSubspace ℝ E2},
      A ∈ p.plane → H.direction = L ⊔ (l.map p.toAffineMap).direction →
      P ∈ perpLine l (p.coord A) → Q ∈ normalLine H A := by
    intro A H l hAp hHdir hP_l
    rw [mem_normalLine_iff, hHdir]
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨w, hwL, z, hz_map, rfl⟩
    rw [inner_add_left]
    have hQA_orth : ⟪w, Q - A⟫_ℝ = 0 := by
      have hQA_dir : Q - A ∈ p.plane.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (p.mem_plane_of_toFun P) hAp
      rw [hp_orth, Submodule.mem_orthogonal] at hQA_dir
      exact hQA_dir w hwL
    have hz_orth : ⟪z, Q - A⟫_ℝ = 0 := by
      rw [AffineSubspace.map_direction, Submodule.mem_map] at hz_map
      rcases hz_map with ⟨z₂, hz₂, rfl⟩
      have hz_eq : p.toAffineMap.linear z₂ = p.toFun z₂ - O := by
        change z₂ 0 • p.e₁ + z₂ 1 • p.e₂ = (O + z₂ 0 • p.e₁ + z₂ 1 • p.e₂) - O; module
      have hQA_eq : Q - A = p.toFun (P - p.coord A) - O := by
        conv_lhs => rw [p.mem_plane_iff.mp hAp]
        simp only [Q, PlaneIso2D.toFun_def, PiLp.sub_apply]; module
      rw [hz_eq, hQA_eq, p.inner_toFun_sub]
      exact (mem_perpLine_iff.mp hP_l) z₂ hz₂
    rw [hQA_orth, hz_orth, add_zero]
  refine ⟨Q, hQ_mem_normal hA_p hdir₁ hPA, hQ_mem_normal hB_p hdir₂ hPB, ?_⟩
  rw [mem_orthogonalHyperplane_iff]
  rcases Submodule.mem_span_singleton.mp hBA_dir with ⟨c, hc⟩
  have h1 : ⟪p.toFun (unitDir 0) - O, Q - O⟫_ℝ = 0 := by
    change ⟪p.toFun (unitDir 0) - O, p.toFun P - O⟫_ℝ = 0
    rw [p.inner_toFun_sub]
    simpa [sub_zero] using (mem_perpLine_rayLine_iff.mp hPO)
  rw [← hc, inner_smul_left, conj_trivial, h1, mul_zero]

lemma supportingHyperplane_unique_of_all_cpp {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hAB : A_star ≠ B_star) (hBO : B_star ≠ O)
    (hcol : ∃ t : ℝ, B_star - O = t • (B_star - A_star))
    {H₁ H₂ : AffineSubspace ℝ (E n)} (hH₁ : ∃ u₁ ≠ 0,
      H₁ = AffineSubspace.mk' A_star (Submodule.span ℝ {u₁})ᗮ)
    (hH₁_not_B : B_star ∉ H₁)
    (hH₂_dim : Module.finrank ℝ H₂.direction + 1 = n) (hB_H₂ : B_star ∈ H₂)
    (hcpp : ∀ H : AffineSubspace ℝ (E n), IsSupportingHyperplane C B_star H →
      ∃ Q : E n, Q ∈ normalLine H₁ A_star ∧ Q ∈ normalLine H B_star ∧
        Q ∈ orthogonalHyperplane O A_star B_star)
    (hH₂ : IsSupportingHyperplane C B_star H₂)
    {H₂' : AffineSubspace ℝ (E n)} (hH₂' : IsSupportingHyperplane C B_star H₂') :
    H₂' = H₂ := by
  have hBO_inner : ⟪B_star - A_star, B_star - O⟫_ℝ ≠ 0 := by
    rcases hcol with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by rintro rfl; exact hBO (sub_eq_zero.mp (by simpa using ht))
    rw [ht, inner_smul_right, mul_ne_zero_iff]
    exact ⟨ht0, (real_inner_self_pos.mpr (sub_ne_zero.mpr hAB.symm)).ne'⟩
  have hB_not_orth : B_star ∉ orthogonalHyperplane O A_star B_star := by
    rw [mem_orthogonalHyperplane_iff]; exact hBO_inner
  rcases hH₁ with ⟨u₁, hu₁, rfl⟩
  have hu₁_BA : ⟪B_star - A_star, u₁⟫_ℝ ≠ 0 := fun h0 ↦ hH₁_not_B (by
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]
    intro v hv; rcases Submodule.mem_span_singleton.mp hv with ⟨s, rfl⟩
    rw [inner_smul_left, conj_trivial, real_inner_comm, h0, mul_zero])
  obtain ⟨Q₀, hQ₀_1, hQ₀_2, hQ₀_orth⟩ := hcpp H₂ hH₂
  obtain ⟨Q', hQ'_1, hQ'_2, hQ'_orth⟩ := hcpp H₂' hH₂'
  have hQ_eq : Q' = Q₀ := by
    obtain ⟨t₀, ht₀⟩ := mem_normalLine_mk'_orth_iff.mp hQ₀_1
    obtain ⟨t', ht'⟩ := mem_normalLine_mk'_orth_iff.mp hQ'_1
    have hdiff : Q' - Q₀ = (t' - t₀) • u₁ := by rw [ht', ht₀]; module
    have horth : ⟪B_star - A_star, Q' - Q₀⟫_ℝ = 0 := by
      have h1 := mem_orthogonalHyperplane_iff.mp hQ₀_orth
      have h2 := mem_orthogonalHyperplane_iff.mp hQ'_orth
      rw [show Q' - Q₀ = (Q' - O) - (Q₀ - O) by abel, inner_sub_right, h2, h1, sub_zero]
    rw [hdiff, inner_smul_right, mul_eq_zero] at horth
    have htt : t' = t₀ := sub_eq_zero.mp (horth.resolve_right hu₁_BA)
    rw [ht', ht₀, htt]
  have hQ₀_ne_B : Q₀ ≠ B_star := fun h ↦ hB_not_orth (h ▸ hQ₀_orth)
  have hdir_eq : ∀ {H : AffineSubspace ℝ (E n)},
      Module.finrank ℝ H.direction + 1 = n → Q₀ ∈ normalLine H B_star →
      H.direction = (Submodule.span ℝ {Q₀ - B_star})ᗮ := by
    intro H hdim hQ_H
    have hle : H.direction ≤ (Submodule.span ℝ {Q₀ - B_star})ᗮ := fun v hv ↦ by
      rw [Submodule.mem_orthogonal]
      intro w hw; rcases Submodule.mem_span_singleton.mp hw with ⟨s, rfl⟩
      rw [inner_smul_left, conj_trivial, real_inner_comm, mem_normalLine_iff.mp hQ_H v hv, mul_zero]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {Q₀ - B_star})
    rw [finrank_span_singleton (sub_ne_zero.mpr hQ₀_ne_B), finrank_euclideanSpace_fin] at h1
    omega
  exact AffineSubspace.ext_of_direction_eq
    ((hdir_eq hH₂'.finrank_direction (hQ_eq ▸ hQ'_2)).trans
      (hdir_eq hH₂_dim hQ₀_2).symm)
    ⟨B_star, hH₂'.mem_hyperplane, hB_H₂⟩

end SupportingAndLifting

end Papers.arxiv_2506_07252
