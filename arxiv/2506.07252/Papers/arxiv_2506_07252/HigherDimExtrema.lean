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
public import Papers.arxiv_2506_07252.HigherDimDefs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Papers.arxiv_2506_07252.PlanarExterior
import Papers.arxiv_2506_07252.PlanarInteriorConvex
import Papers.arxiv_2506_07252.PlaneReductions
import Papers.arxiv_2506_07252.StripAndAngleReductions

/-!
# Higher-Dimensional Concurrent Perpendiculars Property for Chord Extrema

This module formalizes the higher-dimensional Section 3 theorems of Kenderov, Mushkarov, and
Nikolov (`arXiv:2506.07252`, lines 887–1007) for convex sets `C, D ⊂ ℝⁿ` (`n ≥ 2`) under
standard Lean axioms:

- **Theorem 20** (`\label{thmmin}`, lines 887–947): `thm_interior_localMin_cpp` — for an interior
  point `O ∈ interior C` of a closed convex set `C ⊂ E n`, every local minimizer `[A*, B*]` has
  unique supporting hyperplanes `Π₁, Π₂` at `A*, B*`, and the normal lines to `Π₁` at `A*` and
  to `Π₂` at `B*` meet on the hyperplane through `O` orthogonal to `A*B*`.
- **Theorem 21** (lines 951–957): `thm_interior_smooth_localMax_cpp` — for a smooth closed convex
  set `D ⊂ E n` with `O ∈ interior D`, CPP holds at every local maximizer `[A*, B*]`.
- **Theorem 23** (`\label{Ooutsidemin}`, lines 978–990): `thm_exterior_localMin_cpp` — exterior
  point `O ∉ C` analog of Theorem 20 when `[A*, B*]` meets `interior C`.
- **Theorem 24** (lines 992–1007): `thm_exterior_smooth_localMax_cpp` — exterior point `O ∉ D`
  analog of Theorem 21 when `[A*, B*]` meets `interior D`.

## Main declarations

- `thm_interior_localMin_cpp`
- `thm_interior_smooth_localMax_cpp`
- `thm_exterior_localMin_cpp`
- `thm_exterior_smooth_localMax_cpp`

## Source correspondence

`kmn.tex`:
- Theorem 20 (`\label{thmmin}`, lines 887–947): `thm_interior_localMin_cpp`.
- Theorem 21 (lines 951–957): `thm_interior_smooth_localMax_cpp`.
- Theorem 23 (`\label{Ooutsidemin}`, lines 978–990): `thm_exterior_localMin_cpp`.
- Theorem 24 (lines 992–1007): `thm_exterior_smooth_localMax_cpp`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Shared plane-coordinate, subspace, and chord-line helpers -/

section Helpers

private lemma coord_of_sub_eq_smul_e1 {n : ℕ} {O P : E n} (p : PlaneIso2D O) {r : ℝ}
    (hP : P - O = r • p.e₁) : p.coord P = !₂[r, 0] := by
  have hp : p.toFun !₂[r, 0] = P := by
    rw [PlaneIso2D.toFun_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
    exact (eq_add_of_sub_eq' hP).symm
  rw [← hp, p.coord_toFun]

private lemma zero_mem_plane {n : ℕ} {O : E n} (p : PlaneIso2D O) : O ∈ p.plane := by
  have h := p.mem_plane_of_toFun 0
  rwa [p.toFun_zero] at h

private lemma toFun_unitDir_zero_sub {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    p.toFun (unitDir 0) - O = p.e₁ := by
  rw [PlaneIso2D.toFun_def, unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero,
    one_smul, zero_smul, add_zero, add_sub_cancel_left]

private lemma e1_mem_plane_direction {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    p.e₁ ∈ p.plane.direction := by
  have h1 : O + p.e₁ ∈ p.plane := by
    rw [← eq_add_of_sub_eq' (toFun_unitDir_zero_sub p)]
    exact p.mem_plane_of_toFun (unitDir 0)
  simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 (zero_mem_plane p)

private lemma mem_plane_of_sub_mem_span_e1 {n : ℕ} {O P : E n} (p : PlaneIso2D O)
    (hP : P - O ∈ Submodule.span ℝ {p.e₁}) : P ∈ p.plane := by
  rcases Submodule.mem_span_singleton.mp hP with ⟨c, hc⟩
  have hdir : P - O ∈ p.plane.direction := by
    rw [← hc]; exact p.plane.direction.smul_mem c (e1_mem_plane_direction p)
  simpa [vsub_eq_sub] using AffineSubspace.vadd_mem_of_mem_direction hdir (zero_mem_plane p)

private lemma toAffineMap_linear_apply {n : ℕ} {O : E n} (p : PlaneIso2D O) (x : E2) :
    p.toAffineMap.linear x = p.toFun x - O := by
  have h := p.toAffineMap.map_vadd 0 x
  rw [vadd_eq_add, add_zero, p.coe_toAffineMap, p.toFun_zero, vadd_eq_add] at h
  exact eq_sub_of_add_eq h.symm

private lemma linear_toAffineMap_injective {n : ℕ} {O : E n} (p : PlaneIso2D O) :
    Function.Injective p.toAffineMap.linear := fun x y hxy ↦
  p.injective_toFun (by
    have hx := toAffineMap_linear_apply p x
    have hy := toAffineMap_linear_apply p y
    rw [← hxy, hx] at hy
    exact sub_left_inj.mp hy)

private lemma ofUnitAndVec_direction_eq {n : ℕ} {O e₁ w : E n} (he₁ : ‖e₁‖ = 1)
    (hw_not : w ∉ Submodule.span ℝ {e₁}) {L_orth : Submodule ℝ (E n)}
    (hdim : Module.finrank ℝ L_orth = 2) (he₁_mem : e₁ ∈ L_orth) (hw_mem : w ∈ L_orth) :
    (PlaneIso2D.ofUnitAndVec O e₁ w he₁ hw_not).plane.direction = L_orth := by
  set p := PlaneIso2D.ofUnitAndVec O e₁ w he₁ hw_not
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ Submodule.zero_mem _)
  have he₁_p : e₁ ∈ p.plane.direction := by
    rw [← PlaneIso2D.ofUnitAndVec_e₁ O e₁ w he₁ hw_not]; exact e1_mem_plane_direction p
  have hw_p : w ∈ p.plane.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ w he₁ hw_not) (zero_mem_plane p)
  have hsp_le_p : Submodule.span ℝ {e₁} ⊔ Submodule.span ℝ {w} ≤ p.plane.direction :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁_p)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_p)
  have hsp_le_L : Submodule.span ℝ {e₁} ⊔ Submodule.span ℝ {w} ≤ L_orth :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he₁_mem)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)
  have hinf_bot : Submodule.span ℝ {e₁} ⊓ Submodule.span ℝ {w} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₁, hx₂⟩
    rcases Submodule.mem_span_singleton.mp hx₂ with ⟨b, rfl⟩
    by_cases hb : b = 0
    · simp [hb]
    · exfalso; apply hw_not
      rw [← inv_smul_smul₀ hb w]
      exact (Submodule.span ℝ {e₁}).smul_mem b⁻¹ hx₁
  have hsp_dim :
      Module.finrank ℝ (↥(Submodule.span ℝ {e₁} ⊔ Submodule.span ℝ {w})) = 2 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {e₁}) (Submodule.span ℝ {w})
    rw [hinf_bot, finrank_bot, add_zero, finrank_span_singleton he₁_ne,
      finrank_span_singleton hw_ne] at hs
    exact hs
  have hp_eq := Submodule.eq_of_le_of_finrank_eq hsp_le_p (by rw [hsp_dim, p.finrank_plane])
  have hL_eq := Submodule.eq_of_le_of_finrank_eq hsp_le_L (by rw [hsp_dim, hdim])
  exact hp_eq.symm.trans hL_eq

private lemma orthogonalHyperplane_comm {n : ℕ} (O A B : E n) :
    orthogonalHyperplane O A B = orthogonalHyperplane O B A := by
  ext X
  simp only [mem_orthogonalHyperplane_iff]
  rw [← neg_sub A B, inner_neg_left, neg_eq_zero]

private lemma mem_direction_of_map_eq {n : ℕ} {O A h : E n} {p : PlaneIso2D O}
    {H : AffineSubspace ℝ (E n)} {l : AffineSubspace ℝ E2} {v : E2}
    (hA_H : A ∈ H) (hA_p : A ∈ p.plane) (hh_H : h ∈ H.direction) (hh_p : h ∈ p.plane.direction)
    (hl_map : l.map p.toAffineMap = H ⊓ p.plane) (hv_lin : p.toAffineMap.linear v = h) :
    v ∈ l.direction := by
  have hmem : h +ᵥ A ∈ (l.map p.toAffineMap : Set (E n)) := by
    rw [hl_map]
    exact ⟨AffineSubspace.vadd_mem_of_mem_direction hh_H hA_H,
      AffineSubspace.vadd_mem_of_mem_direction hh_p hA_p⟩
  rcases hmem with ⟨y, hy_l, hy_eq⟩
  have hy_fun : p.toFun y = h +ᵥ A := p.coe_toAffineMap ▸ hy_eq
  have hx_fun : p.toFun (p.coord A) = A := (p.mem_plane_iff.mp hA_p).symm
  have hlin_y : p.toAffineMap.linear (y - p.coord A) = h := by
    rw [map_sub, toAffineMap_linear_apply, toAffineMap_linear_apply, hy_fun, hx_fun, vadd_eq_add]
    abel
  have hvy : y - p.coord A = v := linear_toAffineMap_injective p (hlin_y.trans hv_lin.symm)
  have hA_l : p.coord A ∈ l := by
    by_contra hnot
    have h0 : A ∈ (l.map p.toAffineMap : Set (E n)) := hl_map.symm ▸ ⟨hA_H, hA_p⟩
    rcases h0 with ⟨z, hz_l, hz_eq⟩
    have hzx : z = p.coord A := p.injective_toFun ((p.coe_toAffineMap ▸ hz_eq).trans hx_fun.symm)
    exact hnot (hzx ▸ hz_l)
  simpa [hvy, vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy_l hA_l

private lemma unit_vec_facts {n : ℕ} {O A : E n} (hAO : A ≠ O) :
    let e₁ : E n := ‖A - O‖⁻¹ • (A - O)
    ‖e₁‖ = 1 ∧ 0 < dist O A ∧ dist O A = ‖A - O‖ ∧ A - O = dist O A • e₁ := by
  intro e₁
  have hrA_pos : 0 < dist O A := dist_pos.mpr hAO.symm
  have hrA_norm : dist O A = ‖A - O‖ := by rw [dist_eq_norm, norm_sub_rev]
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
  have hA_eq : A - O = dist O A • e₁ := by
    rw [hrA_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
      one_smul]
  exact ⟨he₁, hrA_pos, hrA_norm, hA_eq⟩

private lemma interiorChord_line_facts {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hO : O ∈ interior C) (hchord : IsInteriorChord C O A_star B_star) :
    let e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
    A_star ∈ frontier C ∧ B_star ∈ frontier C ∧
    A_star ≠ B_star ∧ A_star ≠ O ∧ B_star ≠ O ∧
    ‖e₁‖ = 1 ∧ 0 < dist O A_star ∧ 0 < dist O B_star ∧
    A_star - O = dist O A_star • e₁ ∧ B_star - O = (-dist O B_star) • e₁ ∧
    (∃ t : ℝ, B_star - O = t • (B_star - A_star)) ∧
    (∃ t : ℝ, A_star - O = t • (A_star - B_star)) ∧
    O ∈ segment ℝ A_star B_star := by
  intro e₁
  obtain ⟨hA_fr, hB_fr, hO_seg⟩ := isInteriorChord_iff.mp hchord
  obtain ⟨hAB, hAO, hBO⟩ := hchord.ne_endpoints hO
  obtain ⟨he₁, hrA_pos, hrA_norm, hA_eq⟩ := unit_vec_facts hAO
  have hrB_pos : 0 < dist O B_star := dist_pos.mpr hBO.symm
  rcases hO_seg with ⟨a, b, ha, hb, hab, hO_eq⟩
  have ha0 : a ≠ 0 := by
    rintro rfl; have hb1 : b = 1 := by linarith
    simp only [zero_smul, zero_add, hb1, one_smul] at hO_eq
    exact hBO hO_eq
  have hb0 : b ≠ 0 := by
    rintro rfl; have ha1 : a = 1 := by linarith
    simp only [ha1, one_smul, zero_smul, add_zero] at hO_eq
    exact hAO hO_eq
  have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
  have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
  have hb_sub : b • (B_star - O) = -(a • (A_star - O)) := by
    calc b • (B_star - O) = (a • A_star + b • B_star) - a • A_star - b • O := by module
      _ = (a + b) • O - a • A_star - b • O := by rw [hO_eq, hab, one_smul]
      _ = -(a • (A_star - O)) := by module
  have hBO_vec : B_star - O = -(a / b) • (A_star - O) := by
    have h1 := congr_arg (b⁻¹ • ·) hb_sub
    rw [inv_smul_smul₀ hb_pos.ne', smul_neg, smul_smul] at h1
    rw [h1, div_eq_mul_inv, mul_comm a b⁻¹, neg_smul]
  have hrB_eq : dist O B_star = (a / b) * dist O A_star := by
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ha_pos hb_pos), hrA_norm]
  have hB_eq : B_star - O = (-dist O B_star) • e₁ := by
    rw [hBO_vec, hA_eq, hrB_eq, smul_smul]
    congr 1; ring
  have hcol_B : B_star - O = a • (B_star - A_star) := by
    calc B_star - O = B_star - (a • A_star + b • B_star) := by rw [hO_eq]
      _ = (1 - b) • B_star - a • A_star := by module
      _ = a • (B_star - A_star) := by rw [show 1 - b = a by linarith]; module
  have hcol_A : A_star - O = b • (A_star - B_star) := by
    calc A_star - O = A_star - (a • A_star + b • B_star) := by rw [hO_eq]
      _ = (1 - a) • A_star - b • B_star := by module
      _ = b • (A_star - B_star) := by rw [show 1 - a = b by linarith]; module
  exact ⟨hA_fr, hB_fr, hAB, hAO, hBO, he₁, hrA_pos, hrB_pos, hA_eq, hB_eq,
    ⟨a, hcol_B⟩, ⟨b, hcol_A⟩, ⟨a, b, ha, hb, hab, hO_eq⟩⟩

private lemma exteriorChord_line_facts {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    (hC_closed : IsClosed C) (hO : O ∉ C) (hchord : IsExteriorChord C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty) :
    let e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
    A_star ∈ frontier C ∧ B_star ∈ frontier C ∧
    A_star ≠ B_star ∧ A_star ≠ O ∧ B_star ≠ O ∧
    ‖e₁‖ = 1 ∧ 0 < dist O B_star ∧ dist O B_star < dist O A_star ∧
    A_star - O = dist O A_star • e₁ ∧ B_star - O = dist O B_star • e₁ ∧
    (∃ t : ℝ, B_star - O = t • (B_star - A_star)) ∧
    (∃ t : ℝ, A_star - O = t • (A_star - B_star)) := by
  intro e₁
  obtain ⟨hA_fr, hB_fr, hB_seg, _⟩ := isExteriorChord_iff.mp hchord
  obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC_closed hO
  have hAB : A_star ≠ B_star := fun heq ↦ by
    rcases hmeet with ⟨M, hM_seg, hM_int⟩
    rw [heq, segment_same, mem_singleton_iff] at hM_seg
    exact hB_fr.2 (hM_seg ▸ hM_int)
  obtain ⟨he₁, _, hrA_norm, hA_eq⟩ := unit_vec_facts hAO
  have hrB_pos : 0 < dist O B_star := dist_pos.mpr hBO.symm
  rcases hB_seg with ⟨a, b, ha, hb, hab, hB_comb⟩
  have hb0 : b ≠ 0 := by
    rintro rfl; have ha1 : a = 1 := by linarith
    simp only [ha1, one_smul, zero_smul, add_zero] at hB_comb
    exact hBO hB_comb.symm
  have ha0 : a ≠ 0 := by
    rintro rfl; have hb1 : b = 1 := by linarith
    simp only [zero_smul, zero_add, hb1, one_smul] at hB_comb
    exact hAB hB_comb
  have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
  have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
  have hb_lt1 : b < 1 := by linarith
  have hBO_vec : B_star - O = b • (A_star - O) := by
    calc B_star - O = (a • O + b • A_star) - O := by rw [hB_comb]
      _ = (a + b - 1) • O + b • (A_star - O) := by module
      _ = b • (A_star - O) := by rw [hab, sub_self, zero_smul, zero_add]
  have hrB_eq : dist O B_star = b * dist O A_star := by
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg hb_pos.le, hrA_norm]
  have hB_eq : B_star - O = dist O B_star • e₁ := by
    rw [hBO_vec, hA_eq, hrB_eq, smul_smul]
  have hBA_vec : B_star - A_star = (-a) • (A_star - O) := by
    calc B_star - A_star = (B_star - O) - (A_star - O) := by abel
      _ = (b - 1) • (A_star - O) := by rw [hBO_vec]; module
      _ = (-a) • (A_star - O) := by rw [show b - 1 = -a by linarith]
  have hcol_B : B_star - O = (-b / a) • (B_star - A_star) := by
    rw [hBO_vec, hBA_vec, smul_smul]
    congr 1; field_simp [ha_pos.ne']
  have hcol_A : A_star - O = a⁻¹ • (A_star - B_star) := by
    rw [show A_star - B_star = -(B_star - A_star) by abel, hBA_vec, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ ha_pos.ne', one_smul]
  exact ⟨hA_fr, hB_fr, hAB, hAO, hBO, he₁, hrB_pos, by rw [hrB_eq]; nlinarith, hA_eq, hB_eq,
    ⟨-b / a, hcol_B⟩, ⟨a⁻¹, hcol_A⟩⟩

private lemma sub_mem_span_of_mem_segment {n : ℕ} {O A B M e₁ : E n}
    (hA_e₁ : A - O ∈ Submodule.span ℝ {e₁}) (hB_e₁ : B - O ∈ Submodule.span ℝ {e₁})
    (hM_seg : M ∈ segment ℝ A B) : M - O ∈ Submodule.span ℝ {e₁} := by
  rcases hM_seg with ⟨a, b, _, _, hab, rfl⟩
  have hO_eq : O = a • O + b • O := by rw [← add_smul, hab, one_smul]
  have hsub : a • A + b • B - O = a • (A - O) + b • (B - O) := by
    calc a • A + b • B - O = a • A + b • B - (a • O + b • O) := by rw [← hO_eq]
      _ = a • (A - O) + b • (B - O) := by module
  rw [hsub]
  exact (Submodule.span ℝ {e₁}).add_mem
    ((Submodule.span ℝ {e₁}).smul_mem a hA_e₁)
    ((Submodule.span ℝ {e₁}).smul_mem b hB_e₁)

private lemma supportingHyperplane_not_mem_facts {n : ℕ} {C : Set (E n)}
    {O A_star B_star M e₁ : E n} {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hA_fr : A_star ∈ frontier C) (hB_fr : B_star ∈ frontier C)
    (hAO : A_star ≠ O) (hBO : B_star ≠ O)
    (hA_e₁ : A_star - O ∈ Submodule.span ℝ {e₁})
    (hB_e₁ : B_star - O ∈ Submodule.span ℝ {e₁})
    (hM_seg : M ∈ segment ℝ A_star B_star) (hM_int : M ∈ interior C)
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂) :
    e₁ ∉ H₁.direction ∧ e₁ ∉ H₂.direction ∧
    O ∉ H₁ ∧ O ∉ H₂ ∧ B_star ∉ H₁ ∧ A_star ∉ H₂ := by
  have hM_not₁ : M ∉ H₁ := fun hM ↦ hH₁.not_mem_interior hM hM_int
  have hM_not₂ : M ∉ H₂ := fun hM ↦ hH₂.not_mem_interior hM hM_int
  have hB_not₁ : B_star ∉ H₁ := fun hB ↦
    hM_not₁ (H₁.convex.segment_subset hH₁.mem_hyperplane hB hM_seg)
  have hA_not₂ : A_star ∉ H₂ := fun hA ↦
    hM_not₂ (H₂.convex.segment_subset hA hH₂.mem_hyperplane hM_seg)
  have hM_ne_A : M ≠ A_star := fun h0 ↦ hA_fr.2 (h0 ▸ hM_int)
  have hM_ne_B : M ≠ B_star := fun h0 ↦ hB_fr.2 (h0 ▸ hM_int)
  rcases hM_seg with ⟨a, b, _, _, hab, hM_eq⟩
  have ha0 : a ≠ 0 := by
    rintro rfl; have hb1 : b = 1 := by linarith
    simp only [zero_smul, zero_add, hb1, one_smul] at hM_eq
    exact hM_ne_B hM_eq.symm
  have hb0 : b ≠ 0 := by
    rintro rfl; have ha1 : a = 1 := by linarith
    simp only [ha1, one_smul, zero_smul, add_zero] at hM_eq
    exact hM_ne_A hM_eq.symm
  have hBA_e₁ : B_star - A_star ∈ Submodule.span ℝ {e₁} := by
    rw [show B_star - A_star = (B_star - O) - (A_star - O) by abel]
    exact (Submodule.span ℝ {e₁}).sub_mem hB_e₁ hA_e₁
  rcases Submodule.mem_span_singleton.mp hBA_e₁ with ⟨cBA, hcBA⟩
  have he₁_not₁ : e₁ ∉ H₁.direction := fun he₁_dir ↦ by
    have hMA : M - A_star = (b * cBA) • e₁ := by
      calc M - A_star = (a • A_star + b • B_star) - A_star := by rw [hM_eq]
        _ = (a - 1) • A_star + b • B_star := by module
        _ = b • (B_star - A_star) := by rw [show a - 1 = -b by linarith]; module
        _ = (b * cBA) • e₁ := by rw [← hcBA, smul_smul]
    have hdir : M - A_star ∈ H₁.direction := by
      rw [hMA]; exact H₁.direction.smul_mem _ he₁_dir
    exact hM_not₁ (by simpa [vsub_eq_sub] using
      AffineSubspace.vadd_mem_of_mem_direction hdir hH₁.mem_hyperplane)
  have he₁_not₂ : e₁ ∉ H₂.direction := fun he₁_dir ↦ by
    have hMB : M - B_star = (-(a * cBA)) • e₁ := by
      calc M - B_star = (a • A_star + b • B_star) - B_star := by rw [hM_eq]
        _ = a • A_star + (b - 1) • B_star := by module
        _ = -(a • (B_star - A_star)) := by rw [show b - 1 = -a by linarith]; module
        _ = (-(a * cBA)) • e₁ := by rw [← hcBA, smul_smul, neg_smul]
    have hdir : M - B_star ∈ H₂.direction := by
      rw [hMB]; exact H₂.direction.smul_mem _ he₁_dir
    exact hM_not₂ (by simpa [vsub_eq_sub] using
      AffineSubspace.vadd_mem_of_mem_direction hdir hH₂.mem_hyperplane)
  have hO_not : ∀ {P : E n} {H : AffineSubspace ℝ (E n)}, P ≠ O → P ∈ H →
      P - O ∈ Submodule.span ℝ {e₁} → e₁ ∉ H.direction → O ∉ H := by
    intro P H hPO hP_H hP_e₁ he₁_not hO_H
    rcases Submodule.mem_span_singleton.mp hP_e₁ with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ hPO (sub_eq_zero.mp (by rw [← hc, h0, zero_smul]))
    apply he₁_not
    rw [← inv_smul_smul₀ hc_ne e₁, hc]
    simpa [vsub_eq_sub] using
      H.direction.smul_mem c⁻¹ (AffineSubspace.vsub_mem_direction hP_H hO_H)
  exact ⟨he₁_not₁, he₁_not₂, hO_not hAO hH₁.mem_hyperplane hA_e₁ he₁_not₁,
    hO_not hBO hH₂.mem_hyperplane hB_e₁ he₁_not₂, hB_not₁, hA_not₂⟩

private lemma uniqueness_of_all_cpp {n : ℕ} {C : Set (E n)} {O A_star B_star M : E n}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hA_fr : A_star ∈ frontier C) (hB_fr : B_star ∈ frontier C)
    (hAB : A_star ≠ B_star) (hAO : A_star ≠ O) (hBO : B_star ≠ O)
    (hcol_B : ∃ t : ℝ, B_star - O = t • (B_star - A_star))
    (hcol_A : ∃ t : ℝ, A_star - O = t • (A_star - B_star))
    (hM_seg : M ∈ segment ℝ A_star B_star) (hM_int : M ∈ interior C)
    (hcpp_all : ∀ H₁ H₂ : AffineSubspace ℝ (E n),
      IsSupportingHyperplane C A_star H₁ → IsSupportingHyperplane C B_star H₂ →
      ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
        P ∈ orthogonalHyperplane O A_star B_star) :
    (∃! H₁ : AffineSubspace ℝ (E n), IsSupportingHyperplane C A_star H₁) ∧
    (∃! H₂ : AffineSubspace ℝ (E n), IsSupportingHyperplane C B_star H₂) := by
  obtain ⟨H₁₀, hH₁₀⟩ :=
    exists_isSupportingHyperplane_of_mem_frontier hC_closed hC_conv hC_int hA_fr
  obtain ⟨H₂₀, hH₂₀⟩ :=
    exists_isSupportingHyperplane_of_mem_frontier hC_closed hC_conv hC_int hB_fr
  obtain ⟨_, _, u₁₀, hu₁₀, hH₁₀_eq, _⟩ := isSupportingHyperplane_iff.mp hH₁₀
  obtain ⟨_, _, u₂₀, hu₂₀, hH₂₀_eq, _⟩ := isSupportingHyperplane_iff.mp hH₂₀
  have hB_not₁ : B_star ∉ H₁₀ := fun hB ↦ hH₁₀.not_mem_interior
    (H₁₀.convex.segment_subset hH₁₀.mem_hyperplane hB hM_seg) hM_int
  have hA_not₂ : A_star ∉ H₂₀ := fun hA ↦ hH₂₀.not_mem_interior
    (H₂₀.convex.segment_subset hA hH₂₀.mem_hyperplane hM_seg) hM_int
  refine ⟨⟨H₁₀, hH₁₀, fun H₁ hH₁ ↦ ?_⟩, ⟨H₂₀, hH₂₀, fun H₂ hH₂ ↦ ?_⟩⟩
  · refine supportingHyperplane_unique_of_all_cpp hAB.symm hAO hcol_A ⟨u₂₀, hu₂₀, hH₂₀_eq⟩
      hA_not₂ hH₁₀.finrank_direction hH₁₀.mem_hyperplane ?_ hH₁₀ hH₁
    intro H hH
    obtain ⟨P, hP1, hP2, hPorth⟩ := hcpp_all H H₂₀ hH hH₂₀
    exact ⟨P, hP2, hP1, orthogonalHyperplane_comm O A_star B_star ▸ hPorth⟩
  · exact supportingHyperplane_unique_of_all_cpp hAB hBO hcol_B ⟨u₁₀, hu₁₀, hH₁₀_eq⟩
      hB_not₁ hH₂₀.finrank_direction hH₂₀.mem_hyperplane
      (fun H hH ↦ hcpp_all H₁₀ H hH₁₀ hH) hH₂₀ hH₂

private abbrev StripPerpProp {n : ℕ} (C : Set (E n)) (O A_star B_star e₁ : E n) : Prop :=
  ∀ (p : PlaneIso2D O), p.e₁ = e₁ →
    ((p.plane : Set (E n)) ∩ interior C).Nonempty →
    ∀ {l₁ l₂ : AffineSubspace ℝ E2},
      IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord A_star) l₁ →
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord A_star) l₁ →
      IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord B_star) l₂ →
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord B_star) l₂ →
      l₁.direction = l₂.direction →
      ∀ v ∈ l₁.direction, v ≠ 0 → ⟪unitDir 0, v⟫_ℝ = 0

private abbrev PlanarCppProp {n : ℕ} (C : Set (E n)) (O A_star B_star e₁ : E n) : Prop :=
  ∀ (p : PlaneIso2D O), p.e₁ = e₁ →
    ((p.plane : Set (E n)) ∩ interior C).Nonempty →
    ∀ {l₁ l₂ : AffineSubspace ℝ E2},
      IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord A_star) l₁ →
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord A_star) l₁ →
      IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord B_star) l₂ →
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord B_star) l₂ →
      ConcurrentPerpendiculars l₁ l₂ (rayLine 0 0) (p.coord A_star) (p.coord B_star) 0

private lemma plane_supporting_lines {n : ℕ} {C : Set (E n)} {O A_star B_star e₁ : E n}
    {H₁ H₂ : AffineSubspace ℝ (E n)} (p : PlaneIso2D O) (he₁_p : p.e₁ = e₁)
    (hA_e₁ : A_star - O ∈ Submodule.span ℝ {e₁}) (hB_e₁ : B_star - O ∈ Submodule.span ℝ {e₁})
    (hmeet_e₁ : ∃ M ∈ interior C, M - O ∈ Submodule.span ℝ {e₁})
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂) :
    A_star ∈ p.plane ∧ B_star ∈ p.plane ∧ ((p.plane : Set (E n)) ∩ interior C).Nonempty ∧
    (∃ l₁, IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord A_star) l₁ ∧
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord A_star) l₁ ∧
      l₁.map p.toAffineMap = H₁ ⊓ p.plane) ∧
    (∃ l₂, IsSupportingLine2D (p.toFun ⁻¹' C) (p.coord B_star) l₂ ∧
      IsPlaneSupportingLine (p.toFun ⁻¹' C) (p.coord B_star) l₂ ∧
      l₂.map p.toAffineMap = H₂ ⊓ p.plane) := by
  have hA_p : A_star ∈ p.plane := mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hA_e₁)
  have hB_p : B_star ∈ p.plane := mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hB_e₁)
  have hmeet_plane : ((p.plane : Set (E n)) ∩ interior C).Nonempty := by
    rcases hmeet_e₁ with ⟨M, hM_int, hM_e₁⟩
    exact ⟨M, mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hM_e₁), hM_int⟩
  obtain ⟨l₁, hl₁⟩ := p.isSupportingLine2D_of_hyperplane hmeet_plane
    ((p.mem_plane_iff.mp hA_p).symm ▸ hH₁)
  obtain ⟨l₂, hl₂⟩ := p.isSupportingLine2D_of_hyperplane hmeet_plane
    ((p.mem_plane_iff.mp hB_p).symm ▸ hH₂)
  exact ⟨hA_p, hB_p, hmeet_plane, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩

private lemma inner_eq_zero_of_strip_perp {n : ℕ} {C : Set (E n)} {O A_star B_star : E n}
    {H₁ H₂ : AffineSubspace ℝ (E n)} {e₁ : E n} (he₁ : ‖e₁‖ = 1)
    (hA_e₁ : A_star - O ∈ Submodule.span ℝ {e₁})
    (hB_e₁ : B_star - O ∈ Submodule.span ℝ {e₁})
    (hmeet_e₁ : ∃ M ∈ interior C, M - O ∈ Submodule.span ℝ {e₁})
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂)
    (he₁_not₁ : e₁ ∉ H₁.direction)
    {h : E n} (hh_ne : h ≠ 0) (hh₁ : h ∈ H₁.direction) (hh₂ : h ∈ H₂.direction)
    (hperp : StripPerpProp C O A_star B_star e₁) :
    ⟪e₁, h⟫_ℝ = 0 := by
  have hh_not : h ∉ Submodule.span ℝ {e₁} := fun hh_sp ↦ by
    rcases Submodule.mem_span_singleton.mp hh_sp with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hh_ne (by simp [h0])
    apply he₁_not₁
    rw [← inv_smul_smul₀ hc0 e₁]
    exact H₁.direction.smul_mem c⁻¹ hh₁
  set p : PlaneIso2D O := PlaneIso2D.ofUnitAndVec O e₁ h he₁ hh_not
  have he₁_p : p.e₁ = e₁ := PlaneIso2D.ofUnitAndVec_e₁ O e₁ h he₁ hh_not
  have hOh_p : O + h ∈ p.plane := PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ h he₁ hh_not
  have hh_p : h ∈ p.plane.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hOh_p (zero_mem_plane p)
  obtain ⟨hA_p, hB_p, hmeet_plane, ⟨l₁, hl₁_2d, hl₁_pl, hl₁_map⟩,
      ⟨l₂, hl₂_2d, hl₂_pl, hl₂_map⟩⟩ :=
    plane_supporting_lines p he₁_p hA_e₁ hB_e₁ hmeet_e₁ hH₁ hH₂
  set v : E2 := p.coord (O + h)
  have hv_toFun : p.toFun v = O + h := (p.mem_plane_iff.mp hOh_p).symm
  have hv_lin : p.toAffineMap.linear v = h := by
    rw [toAffineMap_linear_apply, hv_toFun, add_sub_cancel_left]
  have hv_ne : v ≠ 0 := fun h0 ↦ hh_ne (by rw [← hv_lin, h0, map_zero])
  have hv₁ : v ∈ l₁.direction :=
    mem_direction_of_map_eq hH₁.mem_hyperplane hA_p hh₁ hh_p hl₁_map hv_lin
  have hv₂ : v ∈ l₂.direction :=
    mem_direction_of_map_eq hH₂.mem_hyperplane hB_p hh₂ hh_p hl₂_map hv_lin
  have hpar : l₁.direction = l₂.direction := by
    have hs₁ : Submodule.span ℝ {v} = l₁.direction := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁)
      (by rw [finrank_span_singleton hv_ne, hl₁_2d.finrank_direction])
    have hs₂ : Submodule.span ℝ {v} = l₂.direction := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₂)
      (by rw [finrank_span_singleton hv_ne, hl₂_2d.finrank_direction])
    exact hs₁.symm.trans hs₂
  have h0 := hperp p he₁_p hmeet_plane hl₁_2d hl₁_pl hl₂_2d hl₂_pl hpar v hv₁ hv_ne
  rw [← he₁_p, ← toFun_unitDir_zero_sub p]
  rw [← p.inner_toFun_sub (unitDir 0) v, hv_toFun, add_sub_cancel_left] at h0
  exact h0

private lemma higherDim_cpp_of_strip_and_planar {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    {O A_star B_star e₁ : E n} {H₁ H₂ : AffineSubspace ℝ (E n)}
    (he₁ : ‖e₁‖ = 1) (hA_e₁ : A_star - O ∈ Submodule.span ℝ {e₁})
    (hB_e₁ : B_star - O ∈ Submodule.span ℝ {e₁})
    (hmeet_e₁ : ∃ M ∈ interior C, M - O ∈ Submodule.span ℝ {e₁})
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂)
    (he₁_not₁ : e₁ ∉ H₁.direction) (hO₁ : O ∉ H₁) (hO₂ : O ∉ H₂)
    (hstrip : StripPerpProp C O A_star B_star e₁)
    (h2d : PlanarCppProp C O A_star B_star e₁) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  by_cases hpar_case : 2 < n ∧ H₁.direction = H₂.direction
  · obtain ⟨_, hpar⟩ := hpar_case
    have he₁_orth : ∀ h ∈ H₁.direction, ⟪e₁, h⟫_ℝ = 0 := fun h hh ↦ by
      by_cases hh0 : h = 0
      · simp [hh0]
      · exact inner_eq_zero_of_strip_perp he₁ hA_e₁ hB_e₁ hmeet_e₁ hH₁ hH₂ he₁_not₁
          hh0 hh (hpar ▸ hh) hstrip
    have hP_orth : ∀ {P : E n}, P - O ∈ Submodule.span ℝ {e₁} →
        ∀ h ∈ H₁.direction, ⟪h, O - P⟫_ℝ = 0 := fun {P} hP_e₁ h hh ↦ by
      rcases Submodule.mem_span_singleton.mp hP_e₁ with ⟨c, hc⟩
      rw [show O - P = -(P - O) by abel, ← hc, inner_neg_right, inner_smul_right,
        real_inner_comm, he₁_orth h hh, mul_zero, neg_zero]
    refine ⟨O, mem_normalLine_iff.mpr (hP_orth hA_e₁),
      mem_normalLine_iff.mpr fun h hh ↦ hP_orth hB_e₁ h (hpar.symm ▸ hh),
      self_mem_orthogonalHyperplane O A_star B_star⟩
  · have hL_data : ∃ L : Submodule ℝ (E n), Module.finrank ℝ L + 2 = n ∧
        L ≤ H₁.direction ∧ L ≤ H₂.direction ∧ e₁ ∈ Lᗮ := by
      rcases lt_or_eq_of_le hn with hn_gt | rfl
      · have hne : H₁.direction ≠ H₂.direction := fun h ↦ hpar_case ⟨hn_gt, h⟩
        refine ⟨H₁.direction ⊓ H₂.direction, ?_, inf_le_left, inf_le_right, fun h hh ↦ ?_⟩
        · have hsup_eq : H₁.direction ⊔ H₂.direction = ⊤ := by
            by_contra hnot
            have hlt : Module.finrank ℝ (↥(H₁.direction ⊔ H₂.direction)) < n := by
              calc Module.finrank ℝ (↥(H₁.direction ⊔ H₂.direction))
                  < Module.finrank ℝ (⊤ : Submodule ℝ (E n)) :=
                    Submodule.finrank_strictMono (lt_top_iff_ne_top.mpr hnot)
                _ = n := by rw [finrank_top, finrank_euclideanSpace_fin]
            have hle1 : H₁.direction ≤ H₁.direction ⊔ H₂.direction := le_sup_left
            have hdim1 := Submodule.finrank_mono hle1
            have h1 := hH₁.finrank_direction
            have h2 := hH₂.finrank_direction
            have hsup1 : H₁.direction ⊔ H₂.direction = H₁.direction :=
              (Submodule.eq_of_le_of_finrank_eq hle1 (by omega)).symm
            have h2_le_1 : H₂.direction ≤ H₁.direction := le_sup_right.trans hsup1.le
            exact hne (Submodule.eq_of_le_of_finrank_eq h2_le_1 (by omega)).symm
          have hs := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
          rw [hsup_eq, finrank_top, finrank_euclideanSpace_fin] at hs
          have h1 := hH₁.finrank_direction
          have h2 := hH₂.finrank_direction
          omega
        · by_cases hh0 : h = 0
          · simp [hh0]
          · rw [real_inner_comm]
            exact inner_eq_zero_of_strip_perp he₁ hA_e₁ hB_e₁ hmeet_e₁ hH₁ hH₂ he₁_not₁
              hh0 hh.1 hh.2 hstrip
      · refine ⟨⊥, by simp, bot_le, bot_le, fun x hx ↦ ?_⟩
        simp only [Submodule.mem_bot] at hx
        simp [hx]
    rcases hL_data with ⟨L, hL_dim, hL₁, hL₂, he₁_orth⟩
    have hLorth_dim : Module.finrank ℝ Lᗮ = 2 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal L
      rw [finrank_euclideanSpace_fin] at h1
      omega
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
    have hnot_le : ¬ Lᗮ ≤ Submodule.span ℝ {e₁} := fun hle ↦ by
      have hmono := Submodule.finrank_mono hle
      rw [hLorth_dim, finrank_span_singleton he₁_ne] at hmono
      omega
    obtain ⟨w, hw_orth, hw_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    set p : PlaneIso2D O := PlaneIso2D.ofUnitAndVec O e₁ w he₁ hw_not
    have he₁_p : p.e₁ = e₁ := PlaneIso2D.ofUnitAndVec_e₁ O e₁ w he₁ hw_not
    have hp_orth : p.plane.direction = Lᗮ :=
      ofUnitAndVec_direction_eq he₁ hw_not hLorth_dim he₁_orth hw_orth
    obtain ⟨hA_p, hB_p, hmeet_plane, ⟨l₁, hl₁_2d, hl₁_pl, hl₁_map⟩,
        ⟨l₂, hl₂_2d, hl₂_pl, hl₂_map⟩⟩ :=
      plane_supporting_lines p he₁_p hA_e₁ hB_e₁ hmeet_e₁ hH₁ hH₂
    have h0_not_l : ∀ {H : AffineSubspace ℝ (E n)} {l : AffineSubspace ℝ E2},
        O ∉ H → l.map p.toAffineMap = H ⊓ p.plane → (0 : E2) ∉ l :=
      fun {H l} hOH hl h0 ↦ hOH (by
        have hmem : O ∈ (l.map p.toAffineMap : Set (E n)) :=
          ⟨0, h0, by rw [p.coe_toAffineMap, p.toFun_zero]⟩
        rw [hl] at hmem
        exact hmem.1)
    have h0_not_l₁ : (0 : E2) ∉ l₁ := h0_not_l hO₁ hl₁_map
    have h0_not_l₂ : (0 : E2) ∉ l₂ := h0_not_l hO₂ hl₂_map
    have hray_of_e₁ : ∀ {P : E n}, P - O ∈ Submodule.span ℝ {e₁} →
        p.coord P ∈ rayLine (0 : E2) 0 := fun {P} hP_e₁ ↦ by
      rcases Submodule.mem_span_singleton.mp hP_e₁ with ⟨r, hr⟩
      rw [coord_of_sub_eq_smul_e1 p (by rw [← hr, he₁_p])]
      refine mem_rayLine_iff.mpr ⟨r, ?_⟩
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    have hBA_dir : B_star - A_star ∈ Submodule.span ℝ {p.toFun (unitDir 0) - O} := by
      rw [toFun_unitDir_zero_sub, he₁_p,
        show B_star - A_star = (B_star - O) - (A_star - O) by abel]
      exact (Submodule.span ℝ {e₁}).sub_mem hB_e₁ hA_e₁
    have hcpp := h2d p he₁_p hmeet_plane hl₁_2d hl₁_pl hl₂_2d hl₂_pl
    exact p.exists_normal_inter_of_concurrentPerpendiculars hL_dim hp_orth hL₁ hL₂
      hH₁.finrank_direction hH₂.finrank_direction hA_p hB_p
      hl₁_2d.finrank_direction hl₂_2d.finrank_direction hl₁_map hl₂_map hBA_dir
      hl₁_2d hl₂_2d h0_not_l₁ h0_not_l₂ (hray_of_e₁ hA_e₁) (hray_of_e₁ hB_e₁) hcpp

end Helpers

/-! ### Section 3 main theorems (Theorems 20, 21, 23, 24) -/

section MainTheorems

private lemma higherDim_cpp_interior {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    {O A_star B_star : E n} {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hO : O ∈ interior C) (hchord : IsInteriorChord C O A_star B_star)
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂)
    (hstrip : 0 < dist O A_star → 0 < dist O B_star →
      A_star - O = dist O A_star • (‖A_star - O‖⁻¹ • (A_star - O)) →
      B_star - O = (-dist O B_star) • (‖A_star - O‖⁻¹ • (A_star - O)) →
      StripPerpProp C O A_star B_star (‖A_star - O‖⁻¹ • (A_star - O)))
    (h2d : PlanarCppProp C O A_star B_star (‖A_star - O‖⁻¹ • (A_star - O))) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  obtain ⟨hA_fr, hB_fr, _, hAO, hBO, he₁, hrA, hrB, hA_eq, hB_eq, _, _, hO_seg⟩ :=
    interiorChord_line_facts hO hchord
  have hA_e₁ : A_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} :=
    Submodule.mem_span_singleton.mpr ⟨dist O A_star, hA_eq.symm⟩
  have hB_e₁ : B_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} :=
    Submodule.mem_span_singleton.mpr ⟨-dist O B_star, hB_eq.symm⟩
  obtain ⟨he₁_not₁, _, hO₁, hO₂, _, _⟩ := supportingHyperplane_not_mem_facts
    hA_fr hB_fr hAO hBO hA_e₁ hB_e₁ hO_seg hO hH₁ hH₂
  exact higherDim_cpp_of_strip_and_planar hn he₁ hA_e₁ hB_e₁
    ⟨O, hO, by rw [sub_self]; exact Submodule.zero_mem _⟩ hH₁ hH₂ he₁_not₁ hO₁ hO₂
    (hstrip hrA hrB hA_eq hB_eq) h2d

private lemma higherDim_cpp_exterior {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    (hC_closed : IsClosed C) {O A_star B_star M : E n} {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hO : O ∉ C) (hchord : IsExteriorChord C O A_star B_star)
    (hM_seg : M ∈ segment ℝ A_star B_star) (hM_int : M ∈ interior C)
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂)
    (hstrip : dist O B_star < dist O A_star →
      A_star - O = dist O A_star • (‖A_star - O‖⁻¹ • (A_star - O)) →
      B_star - O = dist O B_star • (‖A_star - O‖⁻¹ • (A_star - O)) →
      A_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} →
      B_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} →
      M - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} →
      StripPerpProp C O A_star B_star (‖A_star - O‖⁻¹ • (A_star - O)))
    (h2d : PlanarCppProp C O A_star B_star (‖A_star - O‖⁻¹ • (A_star - O))) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  obtain ⟨hA_fr, hB_fr, _, hAO, hBO, he₁, _, hrBA, hA_eq, hB_eq, _, _⟩ :=
    exteriorChord_line_facts hC_closed hO hchord ⟨M, hM_seg, hM_int⟩
  have hA_e₁ : A_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} :=
    Submodule.mem_span_singleton.mpr ⟨dist O A_star, hA_eq.symm⟩
  have hB_e₁ : B_star - O ∈ Submodule.span ℝ {‖A_star - O‖⁻¹ • (A_star - O)} :=
    Submodule.mem_span_singleton.mpr ⟨dist O B_star, hB_eq.symm⟩
  have hM_e₁ := sub_mem_span_of_mem_segment hA_e₁ hB_e₁ hM_seg
  obtain ⟨he₁_not₁, _, hO₁, hO₂, _, _⟩ := supportingHyperplane_not_mem_facts
    hA_fr hB_fr hAO hBO hA_e₁ hB_e₁ hM_seg hM_int hH₁ hH₂
  exact higherDim_cpp_of_strip_and_planar hn he₁ hA_e₁ hB_e₁
    ⟨M, hM_int, hM_e₁⟩ hH₁ hH₂ he₁_not₁ hO₁ hO₂
    (hstrip hrBA hA_eq hB_eq hA_e₁ hB_e₁ hM_e₁) h2d

private lemma interior_localMin_cpp_pair {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {O A_star B_star : E n}
    (hO : O ∈ interior C) (hmin : IsInteriorChordLocalMin C O A_star B_star)
    {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  refine higherDim_cpp_interior hn hO (isInteriorChordLocalMin_iff.mp hmin).1 hH₁ hH₂ ?_ ?_
  · intro hrA hrB hA_eq hB_eq p he₁_p _ l₁ l₂ hl₁_2d _ hl₂_2d _ hpar v hv₁ hv_ne
    obtain ⟨h0_int, hfin0, hfwd, hbwd, hmin₂⟩ :=
      p.isInteriorChordLocalMin_transfer hC_closed hC_conv hO hmin he₁_p
    have hcoordA : p.coord A_star = !₂[dist O A_star, 0] :=
      coord_of_sub_eq_smul_e1 p (hA_eq.trans (congr_arg (dist O A_star • ·) he₁_p.symm))
    have hcoordB : p.coord B_star = !₂[-dist O B_star, 0] :=
      coord_of_sub_eq_smul_e1 p (by rw [he₁_p, hB_eq])
    rcases isSupportingLine2D_iff.mp (hcoordA ▸ hl₁_2d) with
      ⟨_, _, _, n₁, hn₁_ne, hn₁_orth, hn₁_le⟩
    rcases isSupportingLine2D_iff.mp (hcoordB ▸ hl₂_2d) with
      ⟨_, _, _, n₂, hn₂_ne, hn₂_orth, hn₂_le⟩
    exact strip_localMin_interior_perp (p.preimage_isClosed hC_closed) (p.preimage_convex hC_conv)
      h0_int hrA (neg_lt_zero.mpr hrB) hfin0 (hfwd.trans hcoordA) (hbwd.trans hcoordB) hmin₂
      hv_ne ⟨n₁, hn₁_ne, hn₁_orth v hv₁, hn₁_le⟩ ⟨n₂, hn₂_ne, hn₂_orth v (hpar ▸ hv₁), hn₂_le⟩
  · intro p he₁_p _ l₁ l₂ hl₁_2d _ hl₂_2d _
    obtain ⟨h0_int, hfin0, hfwd, hbwd, hmin₂⟩ :=
      p.isInteriorChordLocalMin_transfer hC_closed hC_conv hO hmin he₁_p
    have hcpp := (cor_closed_convex_localMin_chord (p.preimage_isClosed hC_closed)
      (p.preimage_convex hC_conv) h0_int hfin0 hmin₂).1 l₁ l₂ (hfwd ▸ hl₁_2d) (hbwd ▸ hl₂_2d)
    rwa [hfwd, hbwd] at hcpp

/-- **Theorem 20** (`\label{thmmin}`, `kmn.tex` lines 887–947):
for an interior point `O ∈ interior C` of a closed convex set `C ⊂ E n` (`n ≥ 2`), at any
local minimizer `[A*, B*]` of chord length through `O`:
1. there is a unique supporting hyperplane `Π₁` at `A*` and a unique supporting hyperplane `Π₂`
   at `B*`; and
2. the normal line to `Π₁` at `A*`, the normal line to `Π₂` at `B*`, and the hyperplane through
   `O` orthogonal to `A*B*` have a common point. -/
theorem thm_interior_localMin_cpp {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {O A_star B_star : E n}
    (hO : O ∈ interior C) (hmin : IsInteriorChordLocalMin C O A_star B_star) :
    (∃! H₁ : AffineSubspace ℝ (E n), IsSupportingHyperplane C A_star H₁) ∧
    (∃! H₂ : AffineSubspace ℝ (E n), IsSupportingHyperplane C B_star H₂) ∧
    ∀ H₁ H₂ : AffineSubspace ℝ (E n),
      IsSupportingHyperplane C A_star H₁ → IsSupportingHyperplane C B_star H₂ →
      ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
        P ∈ orthogonalHyperplane O A_star B_star := by
  have hchord := (isInteriorChordLocalMin_iff.mp hmin).1
  obtain ⟨hA_fr, hB_fr, hAB, hAO, hBO, _, _, _, _, _, hcol_B, hcol_A, hO_seg⟩ :=
    interiorChord_line_facts hO hchord
  have hcpp_all : ∀ H₁ H₂ : AffineSubspace ℝ (E n),
      IsSupportingHyperplane C A_star H₁ → IsSupportingHyperplane C B_star H₂ →
      ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
        P ∈ orthogonalHyperplane O A_star B_star := fun H₁ H₂ hH₁ hH₂ ↦
    interior_localMin_cpp_pair hn hC_closed hC_conv hO hmin hH₁ hH₂
  obtain ⟨hu₁, hu₂⟩ := uniqueness_of_all_cpp hC_closed hC_conv ⟨O, hO⟩ hA_fr hB_fr
    hAB hAO hBO hcol_B hcol_A hO_seg hO hcpp_all
  exact ⟨hu₁, hu₂, hcpp_all⟩

/-- **Theorem 21** (`kmn.tex` lines 951–957):
for an interior point `O ∈ interior D` of a smooth closed convex set `D ⊂ E n` (`n ≥ 2`), at
any local maximizer `[A*, B*]` of chord length through `O` with supporting hyperplanes `Π₁, Π₂`
at `A*, B*`, the normal lines to `Π₁` at `A*` and `Π₂` at `B*` meet on the hyperplane through
`O` orthogonal to `A*B*`. -/
theorem thm_interior_smooth_localMax_cpp {n : ℕ} (hn : 2 ≤ n) {D : Set (E n)}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex D) {O A_star B_star : E n}
    (hO : O ∈ interior D) (hmax : IsInteriorChordLocalMax D O A_star B_star)
    {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hH₁ : IsSupportingHyperplane D A_star H₁) (hH₂ : IsSupportingHyperplane D B_star H₂) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  have hD_conv := (isSmoothConvex_iff.mp hD_smooth).1
  refine higherDim_cpp_interior hn hO (isInteriorChordLocalMax_iff.mp hmax).1 hH₁ hH₂ ?_ ?_
  · intro _ _ _ _ p he₁_p hmeet_plane l₁ l₂ hl₁_2d _ hl₂_2d _ hpar v hv₁ _
    obtain ⟨h0_int, hfin0, hfwd, hbwd, hmax₂⟩ :=
      p.isInteriorChordLocalMax_transfer hD_closed hD_conv hO hmax he₁_p
    obtain ⟨hD₂_closed, _, hD₂_smooth2d, _⟩ :=
      lemma_smooth_convex_inter_plane p hD_closed hD_smooth hmeet_plane
    exact strip_smooth_localMax_interior_perp hD₂_closed hD₂_smooth2d h0_int hfin0 hmax₂
      (hfwd ▸ hl₁_2d) (hbwd ▸ hl₂_2d) hpar v hv₁
  · intro p he₁_p hmeet_plane l₁ l₂ hl₁_2d _ hl₂_2d _
    obtain ⟨h0_int, hfin0, hfwd, hbwd, hmax₂⟩ :=
      p.isInteriorChordLocalMax_transfer hD_closed hD_conv hO hmax he₁_p
    obtain ⟨hD₂_closed, _, hD₂_smooth2d, _⟩ :=
      lemma_smooth_convex_inter_plane p hD_closed hD_smooth hmeet_plane
    have hD₂_conv := (isSmoothConvex2D_iff.mp hD₂_smooth2d).1
    have hA₂_fr := chordForwardEndpoint_mem_frontier hD₂_closed h0_int hfin0
    have hB₂_fr := chordBackwardEndpoint_mem_frontier hD₂_closed h0_int hfin0
    obtain ⟨t₁, ht₁⟩ := isSmoothCurve2D_iff.mp (isSmoothConvex2D_iff.mp hD₂_smooth2d).2 _ hA₂_fr
    obtain ⟨t₂, ht₂⟩ := isSmoothCurve2D_iff.mp (isSmoothConvex2D_iff.mp hD₂_smooth2d).2 _ hB₂_fr
    have ht₁_eq : l₁ = t₁ := ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D
      hD₂_closed hD₂_conv ⟨0, h0_int⟩ hA₂_fr).mp ht₁).2 l₁ (hfwd ▸ hl₁_2d)
    have ht₂_eq : l₂ = t₂ := ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D
      hD₂_closed hD₂_conv ⟨0, h0_int⟩ hB₂_fr).mp ht₂).2 l₂ (hbwd ▸ hl₂_2d)
    have hcpp := cor_smooth_convex_extremum_cpp hD₂_closed hD₂_smooth2d h0_int hfin0
      (Or.inr hmax₂) (ht₁_eq ▸ ht₁) (ht₂_eq ▸ ht₂)
    rwa [hfwd, hbwd] at hcpp

private lemma exterior_localMin_cpp_pair {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {O A_star B_star : E n}
    (hO : O ∉ C) (hmin : IsExteriorChordLocalMin C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty)
    {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hH₁ : IsSupportingHyperplane C A_star H₁) (hH₂ : IsSupportingHyperplane C B_star H₂) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  rcases hmeet with ⟨M, hM_seg, hM_int⟩
  refine higherDim_cpp_exterior hn hC_closed hO (isExteriorChordLocalMin_iff.mp hmin).1
    hM_seg hM_int hH₁ hH₂ ?_ ?_
  · intro hrBA hA_eq hB_eq hA_e₁ hB_e₁ hM_e₁ p he₁_p hmeet_plane l₁ l₂ hl₁_2d _ hl₂_2d _
      hpar v hv₁ hv_ne
    obtain ⟨h0_not, _, h0_dom, hfar, hnear, hmin₂⟩ := p.isExteriorChordLocalMin_transfer
      hC_closed hC_conv hO hmin ⟨M, hM_seg, hM_int⟩ he₁_p
    have hcoordA : p.coord A_star = !₂[dist O A_star, 0] :=
      coord_of_sub_eq_smul_e1 p (hA_eq.trans (congr_arg (dist O A_star • ·) he₁_p.symm))
    have hcoordB : p.coord B_star = !₂[dist O B_star, 0] :=
      coord_of_sub_eq_smul_e1 p (by rw [he₁_p, hB_eq])
    have hM_p : M ∈ p.plane := mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hM_e₁)
    have hM₂_int : p.coord M ∈ interior (p.toFun ⁻¹' C) := by
      rw [p.interior_preimage_eq hC_conv hmeet_plane, mem_preimage,
        (p.mem_plane_iff.mp hM_p).symm]
      exact hM_int
    have hM₂_seg : p.coord M ∈ segment ℝ !₂[dist O A_star, 0] !₂[dist O B_star, 0] := by
      rw [← hcoordA, ← hcoordB, ← p.preimage_segment, mem_preimage,
        (p.mem_plane_iff.mp (mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hA_e₁))).symm,
        (p.mem_plane_iff.mp (mem_plane_of_sub_mem_span_e1 p (he₁_p ▸ hB_e₁))).symm,
        (p.mem_plane_iff.mp hM_p).symm]
      exact hM_seg
    rcases isSupportingLine2D_iff.mp (hcoordA ▸ hl₁_2d) with
      ⟨_, _, _, n₁, hn₁_ne, hn₁_orth, hn₁_le⟩
    rcases isSupportingLine2D_iff.mp (hcoordB ▸ hl₂_2d) with
      ⟨_, _, _, n₂, hn₂_ne, hn₂_orth, hn₂_le⟩
    exact strip_localMin_exterior_perp h0_not hrBA h0_dom (hfar.trans hcoordA)
      (hnear.trans hcoordB) ⟨p.coord M, hM₂_seg, hM₂_int⟩ hmin₂ hv_ne
      ⟨n₁, hn₁_ne, hn₁_orth v hv₁, hn₁_le⟩ ⟨n₂, hn₂_ne, hn₂_orth v (hpar ▸ hv₁), hn₂_le⟩
  · intro p he₁_p _ l₁ l₂ _ hl₁_pl _ hl₂_pl
    obtain ⟨h0_not, hC₂_int, h0_dom, hfar, hnear, hmin₂⟩ := p.isExteriorChordLocalMin_transfer
      hC_closed hC_conv hO hmin ⟨M, hM_seg, hM_int⟩ he₁_p
    have hcpp := (prop_cpp_exterior_min (p.preimage_isClosed hC_closed)
      (p.preimage_convex hC_conv) hC₂_int h0_not h0_dom hmin₂).2.2 l₁ l₂
      (hfar ▸ hl₁_pl) (hnear ▸ hl₂_pl)
    rwa [hfar, hnear] at hcpp

/-- **Theorem 23** (`\label{Ooutsidemin}`, `kmn.tex` lines 978–990):
for an exterior point `O ∉ C` of a closed convex set `C ⊂ E n` (`n ≥ 2`) with nonempty interior,
at any local minimizer `[A*, B*]` for exterior chord length that meets `interior C`:
1. there is a unique supporting hyperplane `Π₁` at `A*` and a unique supporting hyperplane `Π₂`
   at `B*`; and
2. the normal line to `Π₁` at `A*`, the normal line to `Π₂` at `B*`, and the hyperplane through
   `O` orthogonal to `A*B*` have a common point. -/
theorem thm_exterior_localMin_cpp {n : ℕ} (hn : 2 ≤ n) {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    {O A_star B_star : E n} (hO : O ∉ C)
    (hmin : IsExteriorChordLocalMin C O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior C).Nonempty) :
    (∃! H₁ : AffineSubspace ℝ (E n), IsSupportingHyperplane C A_star H₁) ∧
    (∃! H₂ : AffineSubspace ℝ (E n), IsSupportingHyperplane C B_star H₂) ∧
    ∀ H₁ H₂ : AffineSubspace ℝ (E n),
      IsSupportingHyperplane C A_star H₁ → IsSupportingHyperplane C B_star H₂ →
      ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
        P ∈ orthogonalHyperplane O A_star B_star := by
  have hchord := (isExteriorChordLocalMin_iff.mp hmin).1
  obtain ⟨hA_fr, hB_fr, hAB, hAO, hBO, _, _, _, _, _, hcol_B, hcol_A⟩ :=
    exteriorChord_line_facts hC_closed hO hchord hmeet
  rcases hmeet with ⟨M, hM_seg, hM_int⟩
  have hcpp_all : ∀ H₁ H₂ : AffineSubspace ℝ (E n),
      IsSupportingHyperplane C A_star H₁ → IsSupportingHyperplane C B_star H₂ →
      ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
        P ∈ orthogonalHyperplane O A_star B_star := fun H₁ H₂ hH₁ hH₂ ↦
    exterior_localMin_cpp_pair hn hC_closed hC_conv hO hmin ⟨M, hM_seg, hM_int⟩ hH₁ hH₂
  obtain ⟨hu₁, hu₂⟩ := uniqueness_of_all_cpp hC_closed hC_conv hC_int hA_fr hB_fr
    hAB hAO hBO hcol_B hcol_A hM_seg hM_int hcpp_all
  exact ⟨hu₁, hu₂, hcpp_all⟩

/-- **Theorem 24** (`kmn.tex` lines 992–1007):
for an exterior point `O ∉ D` of a smooth closed convex set `D ⊂ E n` (`n ≥ 2`), at any local
maximizer `[A*, B*]` for exterior chord length that meets `interior D` with supporting
hyperplanes `Π₁, Π₂` at `A*, B*`, the normal lines to `Π₁` at `A*` and `Π₂` at `B*` meet on
the hyperplane through `O` orthogonal to `A*B*`. -/
theorem thm_exterior_smooth_localMax_cpp {n : ℕ} (hn : 2 ≤ n) {D : Set (E n)}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex D)
    {O A_star B_star : E n} (hO : O ∉ D)
    (hmax : IsExteriorChordLocalMax D O A_star B_star)
    (hmeet : (segment ℝ A_star B_star ∩ interior D).Nonempty)
    {H₁ H₂ : AffineSubspace ℝ (E n)}
    (hH₁ : IsSupportingHyperplane D A_star H₁) (hH₂ : IsSupportingHyperplane D B_star H₂) :
    ∃ P : E n, P ∈ normalLine H₁ A_star ∧ P ∈ normalLine H₂ B_star ∧
      P ∈ orthogonalHyperplane O A_star B_star := by
  have hD_conv := (isSmoothConvex_iff.mp hD_smooth).1
  rcases hmeet with ⟨M, hM_seg, hM_int⟩
  refine higherDim_cpp_exterior hn hD_closed hO (isExteriorChordLocalMax_iff.mp hmax).1
    hM_seg hM_int hH₁ hH₂ ?_ ?_
  · intro _ _ _ _ _ _ p he₁_p hmeet_plane l₁ l₂ _ hl₁_pl _ hl₂_pl hpar v hv₁ _
    obtain ⟨h0_not, hD₂_int, h0_dom, hfar, hnear, hmax₂⟩ := p.isExteriorChordLocalMax_transfer
      hD_closed hD_conv hO hmax ⟨M, hM_seg, hM_int⟩ he₁_p
    obtain ⟨hD₂_closed, _, _, hD₂_smoothPl⟩ :=
      lemma_smooth_convex_inter_plane p hD_closed hD_smooth hmeet_plane
    exact strip_smooth_localMax_exterior_perp hD₂_closed hD₂_smoothPl hD₂_int h0_not h0_dom hmax₂
      (hfar ▸ hl₁_pl) (hnear ▸ hl₂_pl) hpar v hv₁
  · intro p he₁_p hmeet_plane l₁ l₂ hl₁_2d hl₁_pl hl₂_2d hl₂_pl
    obtain ⟨h0_not, hD₂_int, h0_dom, hfar, hnear, hmax₂⟩ := p.isExteriorChordLocalMax_transfer
      hD_closed hD_conv hO hmax ⟨M, hM_seg, hM_int⟩ he₁_p
    obtain ⟨hD₂_closed, _, _, hD₂_smoothPl⟩ :=
      lemma_smooth_convex_inter_plane p hD_closed hD_smooth hmeet_plane
    have hA₂_fr : p.coord A_star ∈ frontier (p.toFun ⁻¹' D) := hD₂_closed.frontier_eq ▸
      ⟨hl₁_2d.mem_set, fun h ↦ hl₁_2d.not_mem_interior hl₁_2d.mem_line h⟩
    have hB₂_fr : p.coord B_star ∈ frontier (p.toFun ⁻¹' D) := hD₂_closed.frontier_eq ▸
      ⟨hl₂_2d.mem_set, fun h ↦ hl₂_2d.not_mem_interior hl₂_2d.mem_line h⟩
    obtain ⟨t₁, ht₁⟩ := (isSmoothPlaneConvex_iff.mp hD₂_smoothPl).2 _ hA₂_fr
    obtain ⟨t₂, ht₂⟩ := (isSmoothPlaneConvex_iff.mp hD₂_smoothPl).2 _ hB₂_fr
    have ht₁_eq : t₁ = l₁ := isPlaneTangentLine_eq_supportingLine hD₂_closed ht₁ hl₁_pl
    have ht₂_eq : t₂ = l₂ := isPlaneTangentLine_eq_supportingLine hD₂_closed ht₂ hl₂_pl
    have hcpp := (prop_cpp_exterior_smooth hD₂_closed hD₂_smoothPl hD₂_int h0_not).2.2
      0 h0_dom (Or.inr hmax₂) l₁ l₂ (hfar ▸ ht₁_eq ▸ ht₁) (hnear ▸ ht₂_eq ▸ ht₂)
    rwa [hfar, hnear] at hcpp

end MainTheorems

end Papers.arxiv_2506_07252
