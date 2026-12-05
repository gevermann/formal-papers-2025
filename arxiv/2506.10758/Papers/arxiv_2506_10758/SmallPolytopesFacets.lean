module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.SmallPolytopesPolyhedral

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Soundness of Double Description Steps and Certified Facet Counting

This module finishes the soundness proof for the combinatorial Double Description method
(`ddStepOpt_sound`, `ddRun_sound`) and proves the certified vertex- and facet-counting theorem
`ncard_facets_of_doubleDesc_and_rank` used to establish exact `EL(n)` descriptions for `n ≤ 14`.
-/

public section

open Finset Convexity

namespace Papers.arxiv_2506_10758

section DoubleDescriptionSoundness

private lemma ddHalfspaceAffine_eq_zero_iff_natDot {d : ℕ} (h : DDHalfspace) {v : DDVert}
    (hv : 0 < v.den) :
    ddHalfspaceAffine d h (ddVertToReal d v) = 0 ↔ natDot d h.w v.nums = h.b * v.den := by
  have hd0 : (v.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [ddHalfspaceAffine_ddVertToReal h hv, div_eq_zero_iff, or_iff_left hd0, sub_eq_zero]
  norm_cast
  exact eq_comm

private lemma ddHalfspaceAffine_lt_zero_iff_natDot {d : ℕ} (h : DDHalfspace) {v : DDVert}
    (hv : 0 < v.den) :
    ddHalfspaceAffine d h (ddVertToReal d v) < 0 ↔ h.b * v.den < natDot d h.w v.nums := by
  have hd_pos : (0 : ℝ) < v.den := Nat.cast_pos.mpr hv
  rw [ddHalfspaceAffine_ddVertToReal h hv, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact absurd hd_pos hneg.not_gt
    · rw [sub_lt_zero] at hneg
      exact_mod_cast hneg
  · intro hlt
    right
    refine ⟨sub_lt_zero.mpr ?_, hd_pos⟩
    exact_mod_cast hlt

private lemma ddHalfspaceAffine_gt_zero_iff_natDot {d : ℕ} (h : DDHalfspace) {v : DDVert}
    (hv : 0 < v.den) :
    0 < ddHalfspaceAffine d h (ddVertToReal d v) ↔ natDot d h.w v.nums < h.b * v.den := by
  have hd_pos : (0 : ℝ) < v.den := Nat.cast_pos.mpr hv
  rw [ddHalfspaceAffine_ddVertToReal h hv, div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · rw [sub_pos] at h1
      exact_mod_cast h1
    · exact absurd hd_pos h2.not_gt
  · intro hlt
    left
    refine ⟨sub_pos.mpr ?_, hd_pos⟩
    exact_mod_cast hlt

private lemma extremePoints_mono_of_subset {d n : ℕ} {ineqs : List DDHalfspace} {h : DDHalfspace}
    {x : Fin d → ℝ}
    (hx_ext : x ∈ (polyOf d n ineqs).extremePoints ℝ)
    (hx_mem : x ∈ polyOf d n (ineqs ++ [h])) :
    x ∈ (polyOf d n (ineqs ++ [h])).extremePoints ℝ :=
  ⟨hx_mem, fun _ hy _ hz hyz ↦ hx_ext.2
    (mem_polyOf_append_singleton.mp hy).1 (mem_polyOf_append_singleton.mp hz).1 hyz⟩

private lemma ddCombineVert_den_pos (d idx : ℕ) {vp vn : DDVert} {sp sn : ℕ}
    (hvp : 0 < vp.den) (hsn : 0 < sn) :
    0 < (ddCombineVert d idx vp vn sp sn).den := by
  rw [ddCombineVert_def]
  dsimp only
  have hnd : 0 < sn * vp.den + sp * vn.den := by
    have : 0 < sn * vp.den := Nat.mul_pos hsn hvp
    omega
  split_ifs
  · exact one_pos
  · exact hnd

private lemma ddCombineVert_eq_convex_combo (d idx : ℕ) {vp vn : DDVert} {sp sn : ℕ}
    (hvp : 0 < vp.den) (hvn : 0 < vn.den) (hsn : 0 < sn) :
    let den : ℝ := (sn * vp.den + sp * vn.den : ℕ)
    let a : ℝ := (sn * vp.den : ℝ) / den
    let b : ℝ := (sp * vn.den : ℝ) / den
    ddVertToReal d (ddCombineVert d idx vp vn sp sn) =
      a • ddVertToReal d vp + b • ddVertToReal d vn := by
  intro den a b
  have hnd_pos : 0 < sn * vp.den + sp * vn.den := by
    have : 0 < sn * vp.den := Nat.mul_pos hsn hvp
    omega
  have hden_ne : den ≠ 0 := Nat.cast_ne_zero.mpr hnd_pos.ne'
  have hvp_ne : (vp.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvp.ne'
  have hvn_ne : (vn.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvn.ne'
  ext i
  have hcoord : ((sn * vp.nums.getD i.val 0 + sp * vn.nums.getD i.val 0 : ℕ) : ℝ) / den =
      a * ((vp.nums.getD i.val 0 : ℝ) / (vp.den : ℝ)) +
        b * ((vn.nums.getD i.val 0 : ℝ) / (vn.den : ℝ)) := by
    dsimp [a, b, den]
    push_cast
    field_simp [hden_ne, hvp_ne, hvn_ne]
  rw [ddCombineVert_def]
  dsimp only
  have hden_eq : (↑sn * ↑vp.den + ↑sp * ↑vn.den : ℝ) = den := by
    dsimp [den]; push_cast; rfl
  split_ifs with hall
  · rw [ddVertToReal_apply, Nat.cast_one, div_one, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.map_some,
      Option.getD_some]
    have hdvd : (sn * vp.den + sp * vn.den) ∣
        (sn * vp.nums.getD i.val 0 + sp * vn.nums.getD i.val 0) := by
      rw [List.all_eq_true] at hall
      have hmem : sn * vp.nums.getD i.val 0 + sp * vn.nums.getD i.val 0 ∈
          (List.range d).map fun j ↦ sn * vp.nums.getD j 0 + sp * vn.nums.getD j 0 :=
        List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
      have hbeq := hall _ hmem
      simp only [beq_iff_eq] at hbeq
      exact Nat.dvd_of_mod_eq_zero hbeq
    rw [Nat.cast_div hdvd hden_ne]
    simpa [ddVertToReal_apply, hden_eq] using hcoord
  · rw [ddVertToReal_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    simpa [ddVertToReal_apply, hden_eq] using hcoord

private lemma ddCombineVert_eval_h {d idx : ℕ} (h : DDHalfspace) {vp vn : DDVert}
    (hvp : 0 < vp.den) (hvn : 0 < vn.den)
    (hsp : natDot d h.w vp.nums > h.b * vp.den)
    (hsn : natDot d h.w vn.nums < h.b * vn.den) :
    ddHalfspaceAffine d h
      (ddVertToReal d (ddCombineVert d idx vp vn
        (natDot d h.w vp.nums - h.b * vp.den) (h.b * vn.den - natDot d h.w vn.nums))) = 0 := by
  set sp := natDot d h.w vp.nums - h.b * vp.den
  set sn := h.b * vn.den - natDot d h.w vn.nums
  have hsn_pos : 0 < sn := Nat.sub_pos_of_lt hsn
  have heq := ddCombineVert_eq_convex_combo d idx hvp hvn hsn_pos (sp := sp)
  have hab : ((sn * vp.den : ℝ) / ((sn * vp.den + sp * vn.den : ℕ) : ℝ)) +
      ((sp * vn.den : ℝ) / ((sn * vp.den + sp * vn.den : ℕ) : ℝ)) = 1 := by
    have hnd : (((sn * vp.den + sp * vn.den : ℕ) : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by nlinarith)
    push_cast
    field_simp [hnd]
  rw [heq, ddHalfspaceAffine_convex_combo h hab,
    ddHalfspaceAffine_ddVertToReal h hvp, ddHalfspaceAffine_ddVertToReal h hvn]
  have hvp0 : (vp.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvp.ne'
  have hvn0 : (vn.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvn.ne'
  have hnd : (((sn * vp.den + sp * vn.den : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by nlinarith)
  have hsp_cast : (sp : ℝ) = (natDot d h.w vp.nums : ℝ) - (h.b * vp.den : ℝ) := by
    have hle : h.b * vp.den ≤ natDot d h.w vp.nums := hsp.le
    dsimp [sp]; rw [Nat.cast_sub hle]; push_cast; ring
  have hsn_cast : (sn : ℝ) = (h.b * vn.den : ℝ) - (natDot d h.w vn.nums : ℝ) := by
    have hle : natDot d h.w vn.nums ≤ h.b * vn.den := hsn.le
    dsimp [sn]; rw [Nat.cast_sub hle]; push_cast; ring
  field_simp [hnd, hvp0, hvn0]
  rw [hsp_cast, hsn_cast]
  ring

private lemma ddHalfspaceAffine_openSegment_zero_iff {d : ℕ} (f : DDHalfspace)
    {x y z : Fin d → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hxyz : z = a • x + b • y) (hx : ddHalfspaceAffine d f x ≤ 0)
    (hy : ddHalfspaceAffine d f y ≤ 0) :
    ddHalfspaceAffine d f z = 0 ↔ ddHalfspaceAffine d f x = 0 ∧ ddHalfspaceAffine d f y = 0 := by
  rw [hxyz, ddHalfspaceAffine_convex_combo f hab]
  constructor
  · intro hz0
    have ha_le : a * ddHalfspaceAffine d f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hx
    have hb_le : b * ddHalfspaceAffine d f y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hy
    have hax0 : a * ddHalfspaceAffine d f x = 0 := by linarith
    have hby0 : b * ddHalfspaceAffine d f y = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hax0).resolve_left ha.ne', (mul_eq_zero.mp hby0).resolve_left hb.ne'⟩
  · rintro ⟨hx0, hy0⟩
    rw [hx0, hy0, mul_zero, mul_zero, add_zero]

private lemma extremePoints_convexHull_two {d : ℕ} {x y : Fin d → ℝ} :
    (convexHull ℝ ({x, y} : Set (Fin d → ℝ))).extremePoints ℝ ⊆ {x, y} := by
  intro z hz
  have hmem : z ∈ convexHull ℝ ({x, y} : Set (Fin d → ℝ)) := hz.1
  rw [convexHull_pair (𝕜 := ℝ) x y, segment_eq_image ℝ x y] at hmem
  obtain ⟨t, ht, hcomb⟩ := hmem
  by_cases ht0 : t = 0
  · subst ht0; simp only [sub_zero, one_smul, zero_smul, add_zero] at hcomb
    rw [← hcomb]; simp
  · by_cases ht1 : t = 1
    · subst ht1; simp only [sub_self, zero_smul, one_smul, zero_add] at hcomb
      rw [← hcomb]; simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      have hseg : z ∈ openSegment ℝ x y := ⟨1 - t, t, h1mt_pos, ht_pos, sub_add_cancel 1 t, hcomb⟩
      have hx_hull : x ∈ convexHull ℝ ({x, y} : Set (Fin d → ℝ)) :=
        subset_convexHull ℝ {x, y} (by simp)
      have hy_hull : y ∈ convexHull ℝ ({x, y} : Set (Fin d → ℝ)) :=
        subset_convexHull ℝ {x, y} (by simp)
      have heq := (mem_extremePoints.mp hz).2 x hx_hull y hy_hull hseg
      rw [← heq.1]
      simp

private lemma unique_hyperplane_hit_on_segment {d : ℕ} {h : DDHalfspace}
    {vp vn x y : Fin d → ℝ}
    (hvp : ddHalfspaceAffine d h vp < 0) (hvn : 0 < ddHalfspaceAffine d h vn)
    (hx : x ∈ convexHull ℝ ({vp, vn} : Set (Fin d → ℝ)))
    (hy : y ∈ convexHull ℝ ({vp, vn} : Set (Fin d → ℝ)))
    (hx0 : ddHalfspaceAffine d h x = 0) (hy0 : ddHalfspaceAffine d h y = 0) :
    x = y := by
  rw [convexHull_pair (𝕜 := ℝ) vp vn, segment_eq_image ℝ vp vn] at hx hy
  obtain ⟨tx, _, hcomx⟩ := hx
  obtain ⟨ty, _, hcomy⟩ := hy
  rw [← hcomx, ddHalfspaceAffine_convex_combo h (sub_add_cancel 1 tx)] at hx0
  rw [← hcomy, ddHalfspaceAffine_convex_combo h (sub_add_cancel 1 ty)] at hy0
  have hdiff_ne : ddHalfspaceAffine d h vn - ddHalfspaceAffine d h vp ≠ 0 := by linarith
  have htx_eq : tx = (-ddHalfspaceAffine d h vp) /
      (ddHalfspaceAffine d h vn - ddHalfspaceAffine d h vp) := by
    field_simp [hdiff_ne]; linarith
  have hty_eq : ty = (-ddHalfspaceAffine d h vp) /
      (ddHalfspaceAffine d h vn - ddHalfspaceAffine d h vp) := by
    field_simp [hdiff_ne]; linarith
  rw [← hcomx, ← hcomy, htx_eq, hty_eq]

private lemma extreme_of_convexHull_two_inter_hyperplane {d n : ℕ} {ineqs : List DDHalfspace}
    {h : DDHalfspace} {vp vn x : Fin d → ℝ}
    (hvp : ddHalfspaceAffine d h vp < 0) (hvn : 0 < ddHalfspaceAffine d h vn)
    (hx_mem : x ∈ convexHull ℝ ({vp, vn} : Set (Fin d → ℝ)))
    (hx_h0 : ddHalfspaceAffine d h x = 0)
    (hF : Convex.IsFace (polyOf d n ineqs) (convexHull ℝ ({vp, vn} : Set (Fin d → ℝ)))) :
    x ∈ (polyOf d n (ineqs ++ [h])).extremePoints ℝ := by
  have hxP' : x ∈ polyOf d n (ineqs ++ [h]) :=
    mem_polyOf_append_singleton.mpr ⟨hF.subset hx_mem, hx_h0.le⟩
  refine ⟨hxP', fun y hy z hz hyz ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hyz_eq⟩ := hyz
  have hyP := (mem_polyOf_append_singleton.mp hy).1
  have hzP := (mem_polyOf_append_singleton.mp hz).1
  have hy_h := (mem_polyOf_append_singleton.mp hy).2
  have hz_h := (mem_polyOf_append_singleton.mp hz).2
  have h1 : (1 - b) • y + b • z ∈ convexHull ℝ ({vp, vn} : Set (Fin d → ℝ)) := by
    have h1mb : 1 - b = a := by linarith
    rw [h1mb, hyz_eq]; exact hx_mem
  have hb_mem : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hy_hull := hF.mem_left_of_open_combo hyP hzP hb_mem h1
  have hy_h0 : ddHalfspaceAffine d h y = 0 := by
    rw [← hyz_eq, ddHalfspaceAffine_convex_combo h hab] at hx_h0
    have hay : a * ddHalfspaceAffine d h y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hy_h
    have hbz : b * ddHalfspaceAffine d h z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hz_h
    have hay0 : a * ddHalfspaceAffine d h y = 0 := by linarith
    exact (mul_eq_zero.mp hay0).resolve_left ha.ne'
  exact unique_hyperplane_hit_on_segment hvp hvn hy_hull hx_mem hy_h0 hx_h0

private lemma isFace_hull_vp_vn {d n : ℕ} {ineqs : List DDHalfspace} {verts : List DDVert}
    (hinv : DDInv d n ineqs verts)
    {vp vn : DDVert} (hvp_mem : vp ∈ verts) (hvn_mem : vn ∈ verts)
    (hno_other : ¬ ∃ w ∈ verts, w.active ≠ vp.active ∧ w.active ≠ vn.active ∧
      (vp.active.filter fun k ↦ vn.active.contains k).all (fun k ↦ w.active.contains k)) :
    let common := vp.active.filter fun k ↦ vn.active.contains k
    let S : Finset DDHalfspace :=
      (common.filterMap fun k ↦ (ddAllIneqs d ineqs)[k]?).toFinset
    Convex.IsFace (polyOf d n ineqs)
      (convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ))) ∧
    convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) =
      {x ∈ polyOf d n ineqs | ∀ f ∈ S, ddHalfspaceAffine d f x = 0} := by
  intro common S
  have hS_sub : ∀ f ∈ S, f ∈ ddAllIneqs d ineqs := by
    intro f hf
    rw [List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨k, _, hget⟩ := hf
    obtain ⟨hk_lt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    exact List.getElem_mem hk_lt
  let F := {x ∈ polyOf d n ineqs | ∀ f ∈ S, ddHalfspaceAffine d f x = 0}
  have hFface : Convex.IsFace (polyOf d n ineqs) F := isFace_polyOf_tight_set S hS_sub
  have hvp_in : ddVertToReal d vp ∈ F := by
    refine ⟨(hinv.1 vp hvp_mem).2.1, fun f hf ↦ ?_⟩
    rw [List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨k, hk_com, hget⟩ := hf
    have hk_vp : k ∈ vp.active := (List.mem_filter.mp hk_com).1
    obtain ⟨hk_lt, htight⟩ := (hinv.2.2.2.1 vp hvp_mem).2 k hk_vp
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    exact htight
  have hvn_in : ddVertToReal d vn ∈ F := by
    refine ⟨(hinv.1 vn hvn_mem).2.1, fun f hf ↦ ?_⟩
    rw [List.mem_toFinset, List.mem_filterMap] at hf
    obtain ⟨k, hk_com, hget⟩ := hf
    have hk_vn : k ∈ vn.active := by
      simpa using (List.mem_filter.mp hk_com).2
    obtain ⟨hk_lt, htight⟩ := (hinv.2.2.2.1 vn hvn_mem).2 k hk_vn
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hget
    exact htight
  have hFeq : F = convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) := by
    rw [hFface.eq_convexHull_extremePoints (polyOf_isPolytope d n ineqs)]
    apply le_antisymm
    · refine convexHull_mono fun x hx ↦ ?_
      obtain ⟨w, hw_mem, rfl⟩ := hinv.2.1 hx.1
      have hw_com : ∀ k ∈ common, w.active.contains k = true := by
        intro k hk_com
        have hk_vp : k ∈ vp.active := (List.mem_filter.mp hk_com).1
        obtain ⟨hk_lt, _⟩ := (hinv.2.2.2.1 vp hvp_mem).2 k hk_vp
        have hf_in : (ddAllIneqs d ineqs)[k]'hk_lt ∈ S := by
          rw [List.mem_toFinset, List.mem_filterMap]
          exact ⟨k, hk_com, by simp [hk_lt]⟩
        have hw_tight : ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k]'hk_lt)
            (ddVertToReal d w) = 0 := hx.2.2 _ hf_in
        simp only [List.contains_iff_mem]
        exact hinv.2.2.2.2 w hw_mem k hk_lt hw_tight
      by_cases hact : w.active = vp.active ∨ w.active = vn.active
      · rcases hact with hwvp | hwvn
        · left
          refine active_subset_imp_eq (hinv.1 w hw_mem).2 (hinv.1 vp hvp_mem).2.1
            fun f hf hfw0 ↦ ?_
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          have hk_w : k ∈ w.active := hinv.2.2.2.2 w hw_mem k hk hfw0
          have hk_vp : k ∈ vp.active := hwvp ▸ hk_w
          obtain ⟨hk_lt, htight⟩ := (hinv.2.2.2.1 vp hvp_mem).2 k hk_vp
          exact htight
        · right
          refine active_subset_imp_eq (hinv.1 w hw_mem).2 (hinv.1 vn hvn_mem).2.1
            fun f hf hfw0 ↦ ?_
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
          have hk_w : k ∈ w.active := hinv.2.2.2.2 w hw_mem k hk hfw0
          have hk_vn : k ∈ vn.active := hwvn ▸ hk_w
          obtain ⟨hk_lt, htight⟩ := (hinv.2.2.2.1 vn hvn_mem).2 k hk_vn
          exact htight
      · exfalso
        push Not at hact
        apply hno_other
        exact ⟨w, hw_mem, hact.1, hact.2, List.all_eq_true.mpr hw_com⟩
    · refine convexHull_min (fun x hx ↦ ?_)
        (convex_convexHull ℝ (Set.extremePoints ℝ (polyOf d n ineqs) ∩ F))
      rcases hx with rfl | rfl
      · exact subset_convexHull ℝ _ ⟨(hinv.1 vp hvp_mem).2, hvp_in⟩
      · exact subset_convexHull ℝ _ ⟨(hinv.1 vn hvn_mem).2, hvn_in⟩
  exact ⟨hFeq ▸ hFface, hFeq.symm⟩

private lemma common_card_ge_of_edge {d n : ℕ} {ineqs : List DDHalfspace} {verts : List DDVert}
    (hinv : DDInv d n ineqs verts) {vp vn : DDVert} (hvp : vp ∈ verts) (hvn : vn ∈ verts)
    {x : Fin d → ℝ}
    (hQ : Convex.minimalFace (polyOf d n ineqs) x =
      convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)))
    (hx_dim : Convex.affineDim (Convex.minimalFace (polyOf d n ineqs) x) = 1)
    (hx_P : x ∈ polyOf d n ineqs) :
    d - 2 ≤ (vp.active.filter fun k ↦ vn.active.contains k).length := by
  classical
  let Q := Convex.minimalFace (polyOf d n ineqs) x
  have hQface : Convex.IsFace (polyOf d n ineqs) Q :=
    Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) hx_P
  have hQtight := Convex.isFace_eq_inter_tight_defining (polyOfSystem d n ineqs)
    (polyOf_eq_polyOfSystem d n ineqs) hQface ⟨x, Convex.mem_minimalFace _ _⟩
  let common := vp.active.filter fun k ↦ vn.active.contains k
  let T : Finset (Fin ((ddAllIneqs d ineqs).length)) :=
    Finset.univ.filter fun k ↦
      ∀ y ∈ Q, ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y = 0
  have hT_sub : ∀ k ∈ T, k.val ∈ common := by
    intro k hk
    have hkQ := (Finset.mem_filter.mp hk).2
    have hvp_inQ : ddVertToReal d vp ∈ Q := by
      change ddVertToReal d vp ∈ Convex.minimalFace (polyOf d n ineqs) x
      rw [hQ]; exact subset_convexHull ℝ _ (by simp)
    have hvn_inQ : ddVertToReal d vn ∈ Q := by
      change ddVertToReal d vn ∈ Convex.minimalFace (polyOf d n ineqs) x
      rw [hQ]; exact subset_convexHull ℝ _ (by simp)
    have hvp0 := hkQ _ hvp_inQ
    have hvn0 := hkQ _ hvn_inQ
    rw [List.mem_filter]
    refine ⟨hinv.2.2.2.2 vp hvp k.val k.isLt hvp0, ?_⟩
    simp only [List.contains_iff_mem]
    exact hinv.2.2.2.2 vn hvn k.val k.isLt hvn0
  have hcard_le : T.card ≤ common.length := by
    have himg : (T.image Fin.val).card = T.card := Finset.card_image_of_injOn
      fun k₁ _ k₂ _ heq ↦ Fin.ext heq
    have hsub_list : ∀ m ∈ T.image Fin.val, m ∈ common := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      exact hT_sub k hk
    calc T.card = (T.image Fin.val).card := himg.symm
      _ ≤ common.toFinset.card :=
          Finset.card_le_card fun m hm ↦ List.mem_toFinset.mpr (hsub_list m hm)
      _ ≤ common.length := List.toFinset_card_le common
  let sumLin : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ i : Fin d, u i
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ × (T → ℝ) :=
    LinearMap.prod sumLin
      (LinearMap.pi fun k : T ↦ ddHalfspaceLin d ((ddAllIneqs d ineqs)[k.1.val]'k.1.isLt))
  have hker_sub : LinearMap.ker L ≤ vectorSpan ℝ Q := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu_sum : ∑ i : Fin d, u i = 0 := by simpa [L, sumLin] using congrArg Prod.fst hu
    have hu_tight : ∀ k ∈ T,
        ddHalfspaceLin d ((ddAllIneqs d ineqs)[k.val]'k.isLt) u = 0 := by
      intro k hk
      have := congrFun (congrArg Prod.snd hu) ⟨k, hk⟩
      simpa [L] using this
    have hxint : x ∈ intrinsicInterior ℝ Q :=
      Convex.mem_intrinsicInterior_minimalFace (polyOf_isPolytope d n ineqs) hx_P
    have hnon_tight : ∀ k : Fin ((ddAllIneqs d ineqs).length), k ∉ T →
        ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x < 0 := by
      intro k hk
      rw [Finset.mem_filter, not_and] at hk
      have hnot_all : ¬ ∀ y ∈ Q,
          ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y = 0 :=
        hk (Finset.mem_univ k)
      push Not at hnot_all
      obtain ⟨y, hyQ, hy_ne⟩ := hnot_all
      have hy_lt : ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y < 0 :=
        lt_of_le_of_ne ((mem_polyOf_iff_allIneqs.mp (hQface.subset hyQ)).2 _
          (List.getElem_mem k.isLt)) hy_ne
      by_contra hge
      have hx_le := (mem_polyOf_iff_allIneqs.mp hx_P).2 _ (List.getElem_mem k.isLt)
      have hx0 : ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x = 0 :=
        le_antisymm hx_le (not_lt.mp hge)
      have hdir : y - x ∈ (affineSpan ℝ Q).direction :=
        direction_affineSpan ℝ Q ▸ vsub_mem_vectorSpan ℝ hyQ (Convex.mem_minimalFace _ _)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxint
        ((affineSpan ℝ Q).direction.neg_mem hdir)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      let ε : ℝ := min 1 (δ / 2)
      have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
      have hzQ : x + ε • -(y - x) ∈ Q := by
        apply hδ
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_right 1 (δ / 2)).trans_lt (by linarith)
      have hz_le := (mem_polyOf_iff_allIneqs.mp (hQface.subset hzQ)).2 _ (List.getElem_mem k.isLt)
      have hadj : ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) (x + ε • -(y - x)) =
          ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x -
            ε * (ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y -
              ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x) := by
        rw [ddHalfspaceAffine_add_smul, map_neg, ddHalfspaceAffine_sub]; ring
      rw [hadj, hx0, sub_zero, zero_sub] at hz_le
      have hpos_prod : 0 < -(ε * ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y) := by
        nlinarith
      linarith
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ x + ε • u ∈ Q := by
      have hex_t : ∃ ε : ℝ, 0 < ε ∧ x + ε • u ∈ polyOf d n ineqs := by
        let Snt : Finset (Fin ((ddAllIneqs d ineqs).length)) := Finset.univ \ T
        by_cases hSne : Snt.Nonempty
        · let vals : Finset ℝ := Snt.image fun k ↦
            -ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x /
              (|ddHalfspaceLin d ((ddAllIneqs d ineqs)[k.val]'k.isLt) u| + 1)
          let ε := vals.min' (hSne.image _)
          have hε_pos : 0 < ε := by
            rw [Finset.lt_min'_iff]
            intro r hr
            rw [Finset.mem_image] at hr
            obtain ⟨k, hk, rfl⟩ := hr
            exact div_pos (neg_pos.mpr (hnon_tight k (Finset.mem_sdiff.mp hk).2)) (by positivity)
          refine ⟨ε, hε_pos, mem_polyOf_iff_allIneqs.mpr ⟨?_, fun f hf ↦ ?_⟩⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hu_sum, mul_zero, add_zero, (mem_polyOf_iff_allIneqs.mp hx_P).1]
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
            rw [ddHalfspaceAffine_add_smul]
            by_cases hkT : (⟨k, hk⟩ : Fin ((ddAllIneqs d ineqs).length)) ∈ T
            · have hkQ := (Finset.mem_filter.mp hkT).2
              rw [hkQ x (Convex.mem_minimalFace _ _), hu_tight ⟨k, hk⟩ hkT, mul_zero, add_zero]
            · have hkS : (⟨k, hk⟩ : Fin ((ddAllIneqs d ineqs).length)) ∈ Snt :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkT⟩
              have hle_e : ε ≤ -ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k]'hk) x /
                  (|ddHalfspaceLin d ((ddAllIneqs d ineqs)[k]'hk) u| + 1) :=
                Finset.min'_le vals _ (Finset.mem_image.mpr ⟨⟨k, hk⟩, hkS, rfl⟩)
              have hden : 0 < |ddHalfspaceLin d ((ddAllIneqs d ineqs)[k]'hk) u| + 1 := by
                positivity
              have hmul := (le_div_iff₀ hden).mp hle_e
              have habs : ddHalfspaceLin d ((ddAllIneqs d ineqs)[k]'hk) u ≤
                  |ddHalfspaceLin d ((ddAllIneqs d ineqs)[k]'hk) u| + 1 :=
                (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
              nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          refine ⟨1, zero_lt_one, mem_polyOf_iff_allIneqs.mpr ⟨?_, fun f hf ↦ ?_⟩⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hu_sum, mul_zero, add_zero, (mem_polyOf_iff_allIneqs.mp hx_P).1]
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
            have hkT : (⟨k, hk⟩ : Fin ((ddAllIneqs d ineqs).length)) ∈ T := by
              by_contra hnt
              have hkS : (⟨k, hk⟩ : Fin ((ddAllIneqs d ineqs).length)) ∈ Snt :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnt⟩
              rw [hSne] at hkS; exact Finset.notMem_empty _ hkS
            rw [ddHalfspaceAffine_add_smul, (Finset.mem_filter.mp hkT).2 x
              (Convex.mem_minimalFace _ _), hu_tight ⟨k, hk⟩ hkT, mul_zero, add_zero]
      obtain ⟨ε, hε_pos, hxP_eps⟩ := hex_t
      have hxQ : x + ε • u ∈ Q := by
        rw [hQtight]
        refine ⟨hxP_eps, fun j hj ↦ ?_⟩
        rcases j with k | b
        · have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy ↦ hj y hy⟩
          change ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) (x + ε • u) = 0
          have hkx : ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x = 0 :=
            hj x (Convex.mem_minimalFace _ _)
          rw [ddHalfspaceAffine_add_smul, hkx, hu_tight k hkT, mul_zero, add_zero]
        · have hsum_eps : ∑ i : Fin d, (x + ε • u) i = (n : ℝ) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hu_sum, mul_zero, add_zero, (mem_polyOf_iff_allIneqs.mp hx_P).1]
          cases b
          · change (n : ℝ) - ∑ i : Fin d, (x + ε • u) i = 0
            rw [hsum_eps, sub_self]
          · change (∑ i : Fin d, (x + ε • u) i) - n = 0
            rw [hsum_eps, sub_self]
      exact ⟨ε, hε_pos, hxQ⟩
    obtain ⟨ε, hε_pos, hxεQ⟩ := hex_eps
    have hsub_mem : ε • u ∈ vectorSpan ℝ Q := by
      have := vsub_mem_vectorSpan ℝ hxεQ (Convex.mem_minimalFace (polyOf d n ineqs) x)
      simpa [vsub_eq_sub, add_sub_cancel_left] using this
    simpa [smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul] using
      (vectorSpan ℝ Q).smul_mem ε⁻¹ hsub_mem
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.ker L) ≤ Module.finrank ℝ (vectorSpan ℝ Q) :=
        Submodule.finrank_mono hker_sub
      _ = Convex.affineDim Q := (Convex.affineDim_def Q).symm
      _ = 1 := hx_dim
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ 1 + T.card := by
    calc Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × (T → ℝ)) :=
        Submodule.finrank_le _
      _ = Module.finrank ℝ ℝ + Module.finrank ℝ (T → ℝ) := Module.finrank_prod
      _ = 1 + Fintype.card T := by simp [Module.finrank_self, Module.finrank_fintype_fun_eq_card]
      _ = 1 + T.card := by rw [Fintype.card_coe]
  change d - 2 ≤ common.length
  omega

/-- Preservation of `DDInv` across one step `ddStepOpt`. -/
theorem ddStepOpt_sound {d n : ℕ} {ineqs : List DDHalfspace} {verts : List DDVert}
    (hinv : DDInv d n ineqs verts) (h : DDHalfspace) :
    DDInv d n (ineqs ++ [h]) (ddStepOpt d (d + ineqs.length) h verts) := by
  classical
  set idx := d + ineqs.length
  set eval := fun v : DDVert ↦ natDot d h.w v.nums
  set rhs := fun v : DDVert ↦ h.b * v.den
  set pos := verts.filterMap fun v ↦
    if eval v > rhs v then some (v, eval v - rhs v) else none
  set zero := verts.filterMap fun v ↦
    if eval v == rhs v then some { v with active := idx :: v.active } else none
  set neg := verts.filterMap fun v ↦
    if eval v < rhs v then some (v, rhs v - eval v) else none
  set newVerts := pos.flatMap fun (vp, sp) ↦
    neg.filterMap fun (vn, sn) ↦
      let common := vp.active.filter fun k ↦ vn.active.contains k
      if common.length < d - 2 then none
      else if verts.any fun w ↦
          w.active != vp.active && w.active != vn.active &&
            common.all fun k ↦ w.active.contains k then none
      else some (ddCombineVert d idx vp vn sp sn)
  have hout_eq : ddStepOpt d idx h verts = pos.map Prod.fst ++ zero ++ newVerts := rfl
  have hpos_mem : ∀ {vp sp},
      (vp, sp) ∈ pos ↔ vp ∈ verts ∧ eval vp > rhs vp ∧ sp = eval vp - rhs vp := by
    intro vp sp
    simp only [pos, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨v, hv, hgt, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hv, hgt, rfl⟩
    · rintro ⟨hv, hgt, rfl⟩
      exact ⟨vp, hv, hgt, rfl⟩
  have hzero_mem : ∀ {w},
      w ∈ zero ↔ ∃ v ∈ verts, eval v = rhs v ∧ w = { v with active := idx :: v.active } := by
    intro w
    simp only [zero, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
      beq_iff_eq]
    constructor
    · rintro ⟨v, hv, heq, rfl⟩
      exact ⟨v, hv, heq, rfl⟩
    · rintro ⟨v, hv, heq, rfl⟩
      exact ⟨v, hv, heq, rfl⟩
  have hneg_mem : ∀ {vn sn},
      (vn, sn) ∈ neg ↔ vn ∈ verts ∧ eval vn < rhs vn ∧ sn = rhs vn - eval vn := by
    intro vn sn
    simp only [neg, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨v, hv, hlt, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hv, hlt, rfl⟩
    · rintro ⟨hv, hlt, rfl⟩
      exact ⟨vn, hv, hlt, rfl⟩
  have hnew_mem : ∀ {w}, w ∈ newVerts ↔
      ∃ vp sp vn sn, (vp, sp) ∈ pos ∧ (vn, sn) ∈ neg ∧
        d - 2 ≤ (vp.active.filter fun k ↦ vn.active.contains k).length ∧
        (¬ ∃ u ∈ verts, u.active ≠ vp.active ∧ u.active ≠ vn.active ∧
          (vp.active.filter fun k ↦ vn.active.contains k).all (fun k ↦ u.active.contains k)) ∧
        w = ddCombineVert d idx vp vn sp sn := by
    intro w
    simp only [newVerts, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨⟨vp, sp⟩, hvp, ⟨vn, sn⟩, hvn, hite⟩
      dsimp only at hite
      by_cases hlen : (vp.active.filter fun k ↦ vn.active.contains k).length < d - 2
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlen h'] at hite
        cases hite
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlen] at hite
        by_cases hany : (verts.any fun u ↦ u.active != vp.active && u.active != vn.active &&
            (vp.active.filter fun k ↦ vn.active.contains k).all fun k ↦ u.active.contains k) = true
        · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hany h'] at hite
          cases hite
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hany] at hite
          cases hite
          refine ⟨vp, sp, vn, sn, hvp, hvn, Nat.le_of_not_lt hlen, fun hex ↦ ?_, rfl⟩
          apply hany
          rw [List.any_eq_true]
          obtain ⟨u, hu, hu1, hu2, hall⟩ := hex
          refine ⟨u, hu, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨⟨hu1, hu2⟩, hall⟩
    · rintro ⟨vp, sp, vn, sn, hvp, hvn, hlen, hno, rfl⟩
      refine ⟨(vp, sp), hvp, (vn, sn), hvn, ?_⟩
      dsimp only
      have hlen' : ¬ (vp.active.filter fun k ↦ vn.active.contains k).length < d - 2 :=
        Nat.not_lt.mpr hlen
      have hany' : ¬ (verts.any fun u ↦ u.active != vp.active && u.active != vn.active &&
          (vp.active.filter fun k ↦ vn.active.contains k).all
            fun k ↦ u.active.contains k) = true := by
        intro hany
        apply hno
        rw [List.any_eq_true] at hany
        obtain ⟨u, hu, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        exact ⟨u, hu, hcond.1.1, hcond.1.2, hcond.2⟩
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlen',
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hany']
  have hpart1 : ∀ v ∈ ddStepOpt d idx h verts,
      0 < v.den ∧ ddVertToReal d v ∈ (polyOf d n (ineqs ++ [h])).extremePoints ℝ := by
    intro v hv
    rw [hout_eq, List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rw [List.mem_map] at hv
      obtain ⟨⟨vp, sp⟩, hvp, rfl⟩ := hv
      obtain ⟨hvp_mem, hvp_gt, _⟩ := hpos_mem.mp hvp
      obtain ⟨hden, hext⟩ := hinv.1 vp hvp_mem
      have hlt0 : ddHalfspaceAffine d h (ddVertToReal d vp) < 0 :=
        (ddHalfspaceAffine_lt_zero_iff_natDot h hden).mpr hvp_gt
      exact ⟨hden, extremePoints_mono_of_subset hext
        (mem_polyOf_append_singleton.mpr ⟨hext.1, hlt0.le⟩)⟩
    · obtain ⟨v0, hv0_mem, hv0_eq, rfl⟩ := hzero_mem.mp hv
      obtain ⟨hden, hext⟩ := hinv.1 v0 hv0_mem
      have hreal_eq :
          ddVertToReal d { v0 with active := idx :: v0.active } = ddVertToReal d v0 := rfl
      have h0 : ddHalfspaceAffine d h (ddVertToReal d v0) = 0 :=
        (ddHalfspaceAffine_eq_zero_iff_natDot h hden).mpr hv0_eq
      exact ⟨hden, hreal_eq ▸ extremePoints_mono_of_subset hext
        (mem_polyOf_append_singleton.mpr ⟨hext.1, h0.le⟩)⟩
    · obtain ⟨vp, sp, vn, sn, hvp, hvn, _, hno, rfl⟩ := hnew_mem.mp hv
      obtain ⟨hvp_mem, hvp_gt, rfl⟩ := hpos_mem.mp hvp
      obtain ⟨hvn_mem, hvn_lt, rfl⟩ := hneg_mem.mp hvn
      obtain ⟨hvp_den, hvp_ext⟩ := hinv.1 vp hvp_mem
      obtain ⟨hvn_den, hvn_ext⟩ := hinv.1 vn hvn_mem
      have hsn_pos : 0 < rhs vn - eval vn := Nat.sub_pos_of_lt hvn_lt
      have hvp_neg : ddHalfspaceAffine d h (ddVertToReal d vp) < 0 :=
        (ddHalfspaceAffine_lt_zero_iff_natDot h hvp_den).mpr hvp_gt
      have hvn_pos : 0 < ddHalfspaceAffine d h (ddVertToReal d vn) :=
        (ddHalfspaceAffine_gt_zero_iff_natDot h hvn_den).mpr hvn_lt
      have ⟨hFface, _⟩ := isFace_hull_vp_vn hinv hvp_mem hvn_mem hno
      have hcomb_hull : ddVertToReal d (ddCombineVert d idx vp vn
          (eval vp - rhs vp) (rhs vn - eval vn)) ∈
          convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) := by
        rw [ddCombineVert_eq_convex_combo d idx hvp_den hvn_den hsn_pos]
        have hden_pos : (0 : ℝ) <
            (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by
            have : 0 < (rhs vn - eval vn) * vp.den := Nat.mul_pos hsn_pos hvp_den
            omega)
        have ha0 : 0 ≤ (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
            (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by positivity
        have hb0 : 0 ≤ (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
            (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by positivity
        have hab : (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
            (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) +
            (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
            (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) = 1 := by
          push_cast
          have hne0 : (↑(rhs vn - eval vn) * ↑vp.den + ↑(eval vp - rhs vp) * ↑vn.den : ℝ) ≠ 0 := by
            have := hden_pos.ne'
            push_cast at this
            exact this
          field_simp [hne0]
        push_cast at ha0 hb0 hab ⊢
        exact convex_convexHull ℝ {ddVertToReal d vp, ddVertToReal d vn}
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha0 hb0 hab
      have hcomb_h0 := ddCombineVert_eval_h (idx := idx) h hvp_den hvn_den hvp_gt hvn_lt
      exact ⟨ddCombineVert_den_pos d idx hvp_den hsn_pos,
        extreme_of_convexHull_two_inter_hyperplane hvp_neg hvn_pos hcomb_hull hcomb_h0 hFface⟩
  have hverts_nodup : verts.Nodup := hinv.2.2.1.of_map (ddVertToReal d)
  have hverts_inj : ∀ u ∈ verts, ∀ w ∈ verts, ddVertToReal d u = ddVertToReal d w → u = w :=
    (List.nodup_map_iff_inj_on hverts_nodup).mp hinv.2.2.1
  have hpart2 : (polyOf d n (ineqs ++ [h])).extremePoints ℝ ⊆
      ddVertToReal d '' {v | v ∈ ddStepOpt d idx h verts} := by
    intro x hx_ext
    by_cases hx_old : x ∈ (polyOf d n ineqs).extremePoints ℝ
    · obtain ⟨v, hv_mem, rfl⟩ := hinv.2.1 hx_old
      have hv_den := (hinv.1 v hv_mem).1
      have hle0 : ddHalfspaceAffine d h (ddVertToReal d v) ≤ 0 :=
        (mem_polyOf_append_singleton.mp hx_ext.1).2
      rcases lt_or_eq_of_le hle0 with hlt | heq
      · have hgt : rhs v < eval v := (ddHalfspaceAffine_lt_zero_iff_natDot h hv_den).mp hlt
        refine ⟨v, ?_, rfl⟩
        change v ∈ ddStepOpt d idx h verts
        rw [hout_eq, List.mem_append, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨(v, eval v - rhs v),
          hpos_mem.mpr ⟨hv_mem, hgt, rfl⟩, rfl⟩))
      · have heq' : eval v = rhs v := (ddHalfspaceAffine_eq_zero_iff_natDot h hv_den).mp heq
        refine ⟨{ v with active := idx :: v.active }, ?_, rfl⟩
        change _ ∈ ddStepOpt d idx h verts
        rw [hout_eq, List.mem_append, List.mem_append]
        exact Or.inl (Or.inr (hzero_mem.mpr ⟨v, hv_mem, heq', rfl⟩))
    · obtain ⟨hx_h0, hQdim, vp_r, vn_r, hvp_ext, hvn_ext, hvp_lt, hvn_gt, hQeq⟩ :=
        extreme_edge_of_new_point hx_ext hx_old
      obtain ⟨vp, hvp_mem, rfl⟩ := hinv.2.1 hvp_ext
      obtain ⟨vn, hvn_mem, rfl⟩ := hinv.2.1 hvn_ext
      have hvp_den := (hinv.1 vp hvp_mem).1
      have hvn_den := (hinv.1 vn hvn_mem).1
      have hvp_gt' : rhs vp < eval vp := (ddHalfspaceAffine_lt_zero_iff_natDot h hvp_den).mp hvp_lt
      have hvn_lt' : eval vn < rhs vn := (ddHalfspaceAffine_gt_zero_iff_natDot h hvn_den).mp hvn_gt
      have hxP := (mem_polyOf_append_singleton.mp hx_ext.1).1
      have hcommon_len : d - 2 ≤ (vp.active.filter fun k ↦ vn.active.contains k).length :=
        common_card_ge_of_edge hinv hvp_mem hvn_mem hQeq hQdim hxP
      have hno_other : ¬ ∃ u ∈ verts, u.active ≠ vp.active ∧ u.active ≠ vn.active ∧
          (vp.active.filter fun k ↦ vn.active.contains k).all (fun k ↦ u.active.contains k) := by
        rintro ⟨u, hu_mem, hu_ne1, hu_ne2, hall⟩
        rw [List.all_eq_true] at hall
        have huQ : ddVertToReal d u ∈ Convex.minimalFace (polyOf d n ineqs) x := by
          have hQface : Convex.IsFace (polyOf d n ineqs)
              (Convex.minimalFace (polyOf d n ineqs) x) :=
            Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) hxP
          rw [Convex.isFace_eq_inter_tight_defining (polyOfSystem d n ineqs)
            (polyOf_eq_polyOfSystem d n ineqs) hQface ⟨x, Convex.mem_minimalFace _ _⟩]
          refine ⟨(hinv.1 u hu_mem).2.1, fun j hj ↦ ?_⟩
          rcases j with k | b
          · have hvp_in : ddVertToReal d vp ∈ Convex.minimalFace (polyOf d n ineqs) x := by
              rw [hQeq]; exact subset_convexHull ℝ _ (by simp)
            have hvn_in : ddVertToReal d vn ∈ Convex.minimalFace (polyOf d n ineqs) x := by
              rw [hQeq]; exact subset_convexHull ℝ _ (by simp)
            have hk_vp : k.val ∈ vp.active :=
              hinv.2.2.2.2 vp hvp_mem k.val k.isLt (hj _ hvp_in)
            have hk_vn : k.val ∈ vn.active :=
              hinv.2.2.2.2 vn hvn_mem k.val k.isLt (hj _ hvn_in)
            have hk_com : k.val ∈ vp.active.filter fun m ↦ vn.active.contains m := by
              rw [List.mem_filter]; refine ⟨hk_vp, ?_⟩
              simp only [List.contains_iff_mem]
              exact hk_vn
            have hk_u : k.val ∈ u.active := by
              have hc := hall k.val hk_com
              simpa [List.contains_iff_mem] using hc
            obtain ⟨_, htight⟩ := (hinv.2.2.2.1 u hu_mem).2 k.val hk_u
            exact htight
          · cases b
            · change (n : ℝ) - ∑ i : Fin d, ddVertToReal d u i = 0
              rw [(mem_polyOf_iff.mp (hinv.1 u hu_mem).2.1).2.1, sub_self]
            · change (∑ i : Fin d, ddVertToReal d u i) - n = 0
              rw [(mem_polyOf_iff.mp (hinv.1 u hu_mem).2.1).2.1, sub_self]
        have hu_extQ : ddVertToReal d u ∈
            (Convex.minimalFace (polyOf d n ineqs) x).extremePoints ℝ :=
          ⟨huQ, fun _ hy _ hz hyz ↦ (hinv.1 u hu_mem).2.2
            ((Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) hxP).subset hy)
            ((Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) hxP).subset hz) hyz⟩
        rw [hQeq] at hu_extQ
        rcases extremePoints_convexHull_two hu_extQ with hu_vp | hu_vn
        · exact hu_ne1 (congrArg DDVert.active (hverts_inj u hu_mem vp hvp_mem hu_vp))
        · exact hu_ne2 (congrArg DDVert.active (hverts_inj u hu_mem vn hvn_mem hu_vn))
      let w := ddCombineVert d idx vp vn (eval vp - rhs vp) (rhs vn - eval vn)
      refine ⟨w, ?_, ?_⟩
      · change w ∈ ddStepOpt d idx h verts
        rw [hout_eq, List.mem_append, List.mem_append]
        refine Or.inr (hnew_mem.mpr ⟨vp, eval vp - rhs vp, vn, rhs vn - eval vn,
          hpos_mem.mpr ⟨hvp_mem, hvp_gt', rfl⟩, hneg_mem.mpr ⟨hvn_mem, hvn_lt', rfl⟩,
          hcommon_len, hno_other, rfl⟩)
      · have hw_h0 := ddCombineVert_eval_h (idx := idx) h hvp_den hvn_den hvp_gt' hvn_lt'
        have hx_hull : x ∈
            convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) :=
          hQeq ▸ Convex.mem_minimalFace _ _
        have hw_hull : ddVertToReal d w ∈
            convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) := by
          have hsn_pos : 0 < rhs vn - eval vn := Nat.sub_pos_of_lt hvn_lt'
          rw [ddCombineVert_eq_convex_combo d idx hvp_den hvn_den hsn_pos]
          have hden_pos : (0 : ℝ) <
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by
              have : 0 < (rhs vn - eval vn) * vp.den := Nat.mul_pos hsn_pos hvp_den
              omega)
          have ha0 : 0 ≤ (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by
            positivity
          have hb0 : 0 ≤ (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by
            positivity
          have hab : (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) +
              (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) = 1 := by
            push_cast
            have hne0 :
                (↑(rhs vn - eval vn) * ↑vp.den + ↑(eval vp - rhs vp) * ↑vn.den : ℝ) ≠ 0 := by
              have := hden_pos.ne'
              push_cast at this
              exact this
            field_simp [hne0]
          push_cast at ha0 hb0 hab ⊢
          exact convex_convexHull ℝ {ddVertToReal d vp, ddVertToReal d vn}
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha0 hb0 hab
        exact unique_hyperplane_hit_on_segment hvp_lt hvn_gt hw_hull hx_hull hw_h0 hx_h0
  -- Part 3: `(out.map (ddVertToReal d)).Nodup`
  have hpos_nodup_raw : pos.Nodup := by
    refine hverts_nodup.filterMap fun a a' b ha hb ↦ ?_
    split_ifs at ha <;> cases ha
    split_ifs at hb <;> cases hb
    rfl
  have hpos_nodup : ((pos.map Prod.fst).map (ddVertToReal d)).Nodup := by
    rw [List.map_map]
    exact (List.nodup_map_iff_inj_on hpos_nodup_raw).mpr fun p1 hp1 p2 hp2 heq ↦ by
      obtain ⟨hp1_mem, _, hsp1⟩ := hpos_mem.mp hp1
      obtain ⟨hp2_mem, _, hsp2⟩ := hpos_mem.mp hp2
      have h12 : p1.1 = p2.1 := hverts_inj p1.1 hp1_mem p2.1 hp2_mem heq
      ext
      · exact h12
      · rw [hsp1, hsp2, h12]
  have hzero_nodup : (zero.map (ddVertToReal d)).Nodup := by
    have hzero_raw : zero.Nodup := by
      refine hverts_nodup.filterMap fun a a' b ha hb ↦ ?_
      split_ifs at ha with ha_eq
      · replace ha := Option.some.inj ha
        split_ifs at hb with hb_eq
        · replace hb := Option.some.inj hb
          have h := ha.trans hb.symm
          rcases a with ⟨nums1, den1, act1⟩
          rcases a' with ⟨nums2, den2, act2⟩
          simp only [DDVert.mk.injEq, List.cons.injEq, true_and] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl
        · cases hb
      · cases ha
    exact (List.nodup_map_iff_inj_on hzero_raw).mpr fun w1 hw1 w2 hw2 heq ↦ by
      obtain ⟨v1, hv1_mem, _, rfl⟩ := hzero_mem.mp hw1
      obtain ⟨v2, hv2_mem, _, rfl⟩ := hzero_mem.mp hw2
      have h12 : v1 = v2 := hverts_inj v1 hv1_mem v2 hv2_mem heq
      rw [h12]
  have hneg_nodup_raw : neg.Nodup := by
    refine hverts_nodup.filterMap fun a a' b ha hb ↦ ?_
    split_ifs at ha <;> cases ha
    split_ifs at hb <;> cases hb
    rfl
  have hnew_nodup : (newVerts.map (ddVertToReal d)).Nodup := by
    have hpair_eq : ∀ {vp1 sp1 vn1 sn1 vp2 sp2 vn2 sn2},
        (vp1, sp1) ∈ pos → (vn1, sn1) ∈ neg →
        d - 2 ≤ (vp1.active.filter fun k ↦ vn1.active.contains k).length →
        (¬ ∃ u ∈ verts, u.active ≠ vp1.active ∧ u.active ≠ vn1.active ∧
          (vp1.active.filter fun k ↦ vn1.active.contains k).all (fun k ↦ u.active.contains k)) →
        (vp2, sp2) ∈ pos → (vn2, sn2) ∈ neg →
        d - 2 ≤ (vp2.active.filter fun k ↦ vn2.active.contains k).length →
        (¬ ∃ u ∈ verts, u.active ≠ vp2.active ∧ u.active ≠ vn2.active ∧
          (vp2.active.filter fun k ↦ vn2.active.contains k).all (fun k ↦ u.active.contains k)) →
        ddVertToReal d (ddCombineVert d idx vp1 vn1 sp1 sn1) =
          ddVertToReal d (ddCombineVert d idx vp2 vn2 sp2 sn2) →
        vp1 = vp2 ∧ sp1 = sp2 ∧ vn1 = vn2 ∧ sn1 = sn2 := by
      intro vp1 sp1 vn1 sn1 vp2 sp2 vn2 sn2 hvp1 hvn1 hlen1 hno1 hvp2 hvn2 hlen2 hno2 heq
      obtain ⟨hvp1_mem, hvp1_gt, hsp1⟩ := hpos_mem.mp hvp1
      obtain ⟨hvn1_mem, hvn1_lt, hsn1⟩ := hneg_mem.mp hvn1
      obtain ⟨hvp2_mem, hvp2_gt, hsp2⟩ := hpos_mem.mp hvp2
      obtain ⟨hvn2_mem, hvn2_lt, hsn2⟩ := hneg_mem.mp hvn2
      obtain ⟨hF1_face, _⟩ := isFace_hull_vp_vn hinv hvp1_mem hvn1_mem hno1
      obtain ⟨hF2_face, _⟩ := isFace_hull_vp_vn hinv hvp2_mem hvn2_mem hno2
      have hvp1_den := (hinv.1 vp1 hvp1_mem).1
      have hvn1_den := (hinv.1 vn1 hvn1_mem).1
      have hvp2_den := (hinv.1 vp2 hvp2_mem).1
      have hvn2_den := (hinv.1 vn2 hvn2_mem).1
      have hsn1_pos : 0 < sn1 := by omega
      have hsn2_pos : 0 < sn2 := by omega
      have hcb1 : ddVertToReal d (ddCombineVert d idx vp1 vn1 sp1 sn1) ∈
          convexHull ℝ ({ddVertToReal d vp1, ddVertToReal d vn1} : Set (Fin d → ℝ)) := by
        rw [ddCombineVert_eq_convex_combo d idx hvp1_den hvn1_den hsn1_pos]
        have ha0 : 0 ≤ (sn1 * vp1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) := by
          positivity
        have hb0 : 0 ≤ (sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) := by
          positivity
        have hab : (sn1 * vp1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) +
            (sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) = 1 := by
          have hnd : (((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by
              have : 0 < sn1 * vp1.den := Nat.mul_pos hsn1_pos hvp1_den
              omega)
          push_cast at hnd ⊢
          field_simp [hnd]
        push_cast at ha0 hb0 hab ⊢
        exact convex_convexHull ℝ {ddVertToReal d vp1, ddVertToReal d vn1}
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha0 hb0 hab
      have hcb2 : ddVertToReal d (ddCombineVert d idx vp2 vn2 sp2 sn2) ∈
          convexHull ℝ ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ)) := by
        rw [ddCombineVert_eq_convex_combo d idx hvp2_den hvn2_den hsn2_pos]
        have ha0 : 0 ≤ (sn2 * vp2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) := by
          positivity
        have hb0 : 0 ≤ (sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) := by
          positivity
        have hab : (sn2 * vp2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) +
            (sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) = 1 := by
          have hnd : (((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by
              have : 0 < sn2 * vp2.den := Nat.mul_pos hsn2_pos hvp2_den
              omega)
          push_cast at hnd ⊢
          field_simp [hnd]
        push_cast at ha0 hb0 hab ⊢
        exact convex_convexHull ℝ {ddVertToReal d vp2, ddVertToReal d vn2}
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha0 hb0 hab
      have hF1_eq_F2 :
          convexHull ℝ ({ddVertToReal d vp1, ddVertToReal d vn1} : Set (Fin d → ℝ)) =
          convexHull ℝ ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ)) := by
        let x := ddVertToReal d (ddCombineVert d idx vp1 vn1 sp1 sn1)
        have hF1_eq_min :
            convexHull ℝ ({ddVertToReal d vp1, ddVertToReal d vn1} : Set (Fin d → ℝ)) =
            Convex.minimalFace (polyOf d n ineqs) x := by
          refine Set.Subset.antisymm ?_ (Convex.minimalFace_subset hF1_face hcb1)
          have hmin :=
            Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) (hF1_face.subset hcb1)
          have hx_eq : x = ((sn1 * vp1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ)) •
              ddVertToReal d vp1 +
              ((sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ)) •
              ddVertToReal d vn1 := ddCombineVert_eq_convex_combo d idx hvp1_den hvn1_den hsn1_pos
          have hsp1_pos : 0 < sp1 := by omega
          have hden_pos : (0 : ℝ) < ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by
              have : 0 < sn1 * vp1.den := Nat.mul_pos hsn1_pos hvp1_den
              omega)
          have ht : ((sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ)) ∈
              Set.Ioo (0 : ℝ) 1 := by
            refine ⟨div_pos (by positivity) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
            push_cast
            have : (0 : ℝ) < sn1 * vp1.den := by positivity
            linarith
          have hcombo : (1 - ((sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ))) •
              ddVertToReal d vp1 +
              ((sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ)) •
              ddVertToReal d vn1 ∈ Convex.minimalFace (polyOf d n ineqs) x := by
            have h1mt : 1 - (sp1 * vn1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) =
                (sn1 * vp1.den : ℝ) / ((sn1 * vp1.den + sp1 * vn1.den : ℕ) : ℝ) := by
              push_cast; field_simp [hden_pos.ne']; ring
            rw [h1mt, ← hx_eq]
            exact Convex.mem_minimalFace _ _
          have hvp1_min := hmin.mem_left_of_open_combo (hinv.1 vp1 hvp1_mem).2.1
            (hinv.1 vn1 hvn1_mem).2.1 ht hcombo
          have hvn1_min := hmin.mem_right_of_open_combo (hinv.1 vp1 hvp1_mem).2.1
            (hinv.1 vn1 hvn1_mem).2.1 ht hcombo
          exact convexHull_min (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
            (hmin.convex (polyOf_convex d n ineqs))
        have hF2_eq_min :
            convexHull ℝ ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ)) =
            Convex.minimalFace (polyOf d n ineqs) x := by
          have hx_in2 : x ∈
              convexHull ℝ ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ)) := by
            change ddVertToReal d (ddCombineVert d idx vp1 vn1 sp1 sn1) ∈ _
            rw [heq]
            exact hcb2
          refine Set.Subset.antisymm ?_ (Convex.minimalFace_subset hF2_face hx_in2)
          have hmin := Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs)
            (hF2_face.subset hx_in2)
          have hx_eq : x = ((sn2 * vp2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ)) •
              ddVertToReal d vp2 +
              ((sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ)) •
              ddVertToReal d vn2 :=
            heq.trans (ddCombineVert_eq_convex_combo d idx hvp2_den hvn2_den hsn2_pos)
          have hsp2_pos : 0 < sp2 := by omega
          have hden_pos : (0 : ℝ) < ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by
              have : 0 < sn2 * vp2.den := Nat.mul_pos hsn2_pos hvp2_den
              omega)
          have ht : ((sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ)) ∈
              Set.Ioo (0 : ℝ) 1 := by
            refine ⟨div_pos (by positivity) hden_pos, (div_lt_one hden_pos).mpr ?_⟩
            push_cast
            have : (0 : ℝ) < sn2 * vp2.den := by positivity
            linarith
          have hcombo : (1 - ((sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ))) •
              ddVertToReal d vp2 +
              ((sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ)) •
              ddVertToReal d vn2 ∈ Convex.minimalFace (polyOf d n ineqs) x := by
            have h1mt : 1 - (sp2 * vn2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) =
                (sn2 * vp2.den : ℝ) / ((sn2 * vp2.den + sp2 * vn2.den : ℕ) : ℝ) := by
              push_cast; field_simp [hden_pos.ne']; ring
            rw [h1mt, ← hx_eq]
            exact Convex.mem_minimalFace _ _
          have hvp2_min := hmin.mem_left_of_open_combo (hinv.1 vp2 hvp2_mem).2.1
            (hinv.1 vn2 hvn2_mem).2.1 ht hcombo
          have hvn2_min := hmin.mem_right_of_open_combo (hinv.1 vp2 hvp2_mem).2.1
            (hinv.1 vn2 hvn2_mem).2.1 ht hcombo
          exact convexHull_min (fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
            (hmin.convex (polyOf_convex d n ineqs))
        rw [hF1_eq_min, hF2_eq_min]
      have hvp1_extF2 : ddVertToReal d vp1 ∈ (convexHull ℝ
          ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ))).extremePoints ℝ := by
        rw [← hF1_eq_F2]
        exact ⟨subset_convexHull ℝ _ (by simp), fun _ hy _ hz hyz ↦
          (hinv.1 vp1 hvp1_mem).2.2 (hF1_face.subset hy) (hF1_face.subset hz) hyz⟩
      have hvn1_extF2 : ddVertToReal d vn1 ∈ (convexHull ℝ
          ({ddVertToReal d vp2, ddVertToReal d vn2} : Set (Fin d → ℝ))).extremePoints ℝ := by
        rw [← hF1_eq_F2]
        exact ⟨subset_convexHull ℝ _ (by simp), fun _ hy _ hz hyz ↦
          (hinv.1 vn1 hvn1_mem).2.2 (hF1_face.subset hy) (hF1_face.subset hz) hyz⟩
      have hvp1_lt' : ddHalfspaceAffine d h (ddVertToReal d vp1) < 0 :=
        (ddHalfspaceAffine_lt_zero_iff_natDot h hvp1_den).mpr hvp1_gt
      have hvn1_pos' : 0 < ddHalfspaceAffine d h (ddVertToReal d vn1) :=
        (ddHalfspaceAffine_gt_zero_iff_natDot h hvn1_den).mpr hvn1_lt
      have hvp1_eq : vp1 = vp2 := by
        rcases extremePoints_convexHull_two hvp1_extF2 with h1 | h1
        · exact hverts_inj vp1 hvp1_mem vp2 hvp2_mem h1
        · exfalso
          have h2 : 0 < ddHalfspaceAffine d h (ddVertToReal d vn2) :=
            (ddHalfspaceAffine_gt_zero_iff_natDot h hvn2_den).mpr hvn2_lt
          have h1eq : ddVertToReal d vp1 = ddVertToReal d vn2 := by simpa using h1
          rw [h1eq] at hvp1_lt'
          linarith
      have hvn1_eq : vn1 = vn2 := by
        rcases extremePoints_convexHull_two hvn1_extF2 with h1 | h1
        · exfalso
          have h2 : ddHalfspaceAffine d h (ddVertToReal d vp2) < 0 :=
            (ddHalfspaceAffine_lt_zero_iff_natDot h hvp2_den).mpr hvp2_gt
          rw [h1] at hvn1_pos'
          linarith
        · exact hverts_inj vn1 hvn1_mem vn2 hvn2_mem h1
      refine ⟨hvp1_eq, ?_, hvn1_eq, ?_⟩
      · rw [hsp1, hsp2, hvp1_eq]
      · rw [hsn1, hsn2, hvn1_eq]
    have hnodup_fm : ∀ {α β : Type} {l : List α}, l.Nodup → ∀ {f : α → Option β},
        (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') →
        (l.filterMap f).Nodup := by
      intro α β l hl f hinj
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x ∉ xs := (List.nodup_cons.mp hl).1
        have hxs : xs.Nodup := (List.nodup_cons.mp hl).2
        have ih' := ih hxs fun a ha a' ha' b hfa hfa' ↦
          hinj a (List.mem_cons_of_mem x ha) a' (List.mem_cons_of_mem x ha') b hfa hfa'
        dsimp [List.filterMap]
        cases hfx : f x with
        | none => exact ih'
        | some b =>
          refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, ih'⟩
          rw [List.mem_filterMap] at hb
          obtain ⟨y, hy_mem, hy_eq⟩ := hb
          have hxy := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy_mem) b hfx hy_eq
          exact hx (hxy ▸ hy_mem)
    have hnodup_flat : ∀ {α β : Type} {l : List α}, l.Nodup → ∀ {f : α → List β},
        (∀ a ∈ l, (f a).Nodup) →
        (∀ a ∈ l, ∀ b ∈ l, ∀ y, y ∈ f a → y ∈ f b → a = b) →
        (l.flatMap f).Nodup := by
      intro α β l hl f hsub hdisj
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x ∉ xs := (List.nodup_cons.mp hl).1
        have hxs : xs.Nodup := (List.nodup_cons.mp hl).2
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hsub x List.mem_cons_self, ih hxs
          (fun a ha ↦ hsub a (List.mem_cons_of_mem x ha))
          (fun a ha b hb y hya hyb ↦ hdisj a (List.mem_cons_of_mem x ha)
            b (List.mem_cons_of_mem x hb) y hya hyb), ?_⟩
        intro y hyx z hyxs heq
        subst heq
        rw [List.mem_flatMap] at hyxs
        obtain ⟨b, hb, hyb⟩ := hyxs
        exact hx (hdisj x List.mem_cons_self b (List.mem_cons_of_mem x hb) y hyx hyb ▸ hb)
    have hstep_decode : ∀ vp sp vn sn w,
        (if (vp.active.filter fun k ↦ vn.active.contains k).length < d - 2 then none
          else if (verts.any fun u ↦ u.active != vp.active && u.active != vn.active &&
            (vp.active.filter fun k ↦ vn.active.contains k).all fun k ↦ u.active.contains k)
          then none else some (ddCombineVert d idx vp vn sp sn)) = some w →
        d - 2 ≤ (vp.active.filter fun k ↦ vn.active.contains k).length ∧
        (¬ ∃ u ∈ verts, u.active ≠ vp.active ∧ u.active ≠ vn.active ∧
          (vp.active.filter fun k ↦ vn.active.contains k).all (fun k ↦ u.active.contains k)) ∧
        w = ddCombineVert d idx vp vn sp sn := by
      intro vp sp vn sn w hite
      by_cases hlen : (vp.active.filter fun k ↦ vn.active.contains k).length < d - 2
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlen h'] at hite; cases hite
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlen] at hite
        by_cases hany : (verts.any fun u ↦ u.active != vp.active && u.active != vn.active &&
            (vp.active.filter fun k ↦ vn.active.contains k).all fun k ↦ u.active.contains k) =
            true
        · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hany h'] at hite; cases hite
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hany] at hite
          cases hite
          refine ⟨Nat.le_of_not_lt hlen, fun hex ↦ hany ?_, rfl⟩
          rw [List.any_eq_true]
          obtain ⟨u, hu, hu1, hu2, hall⟩ := hex
          refine ⟨u, hu, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨⟨hu1, hu2⟩, hall⟩
    have hnew_raw_nodup : newVerts.Nodup := by
      dsimp only [newVerts]
      refine hnodup_flat hpos_nodup_raw ?_ ?_
      · rintro ⟨vp, sp⟩ hvp
        refine hnodup_fm hneg_nodup_raw ?_
        rintro ⟨vn1, sn1⟩ hvn1 ⟨vn2, sn2⟩ hvn2 b hb1 hb2
        obtain ⟨hlen1, hno1, rfl⟩ := hstep_decode vp sp vn1 sn1 b hb1
        obtain ⟨hlen2, hno2, hbeq⟩ := hstep_decode vp sp vn2 sn2 _ hb2
        obtain ⟨_, _, rfl, rfl⟩ := hpair_eq hvp hvn1 hlen1 hno1 hvp hvn2 hlen2 hno2
          (congrArg (ddVertToReal d) hbeq)
        rfl
      · rintro ⟨vp1, sp1⟩ hvp1 ⟨vp2, sp2⟩ hvp2 b hb1 hb2
        rw [List.mem_filterMap] at hb1 hb2
        obtain ⟨⟨vn1, sn1⟩, hvn1, he1⟩ := hb1
        obtain ⟨⟨vn2, sn2⟩, hvn2, he2⟩ := hb2
        obtain ⟨hlen1, hno1, rfl⟩ := hstep_decode vp1 sp1 vn1 sn1 b he1
        obtain ⟨hlen2, hno2, hbeq⟩ := hstep_decode vp2 sp2 vn2 sn2 _ he2
        obtain ⟨rfl, rfl, _, _⟩ := hpair_eq hvp1 hvn1 hlen1 hno1 hvp2 hvn2 hlen2 hno2
          (congrArg (ddVertToReal d) hbeq)
        rfl
    refine (List.nodup_map_iff_inj_on hnew_raw_nodup).mpr fun w1 hw1 w2 hw2 heq ↦ ?_
    obtain ⟨vp1, sp1, vn1, sn1, hvp1, hvn1, hlen1, hno1, rfl⟩ := hnew_mem.mp hw1
    obtain ⟨vp2, sp2, vn2, sn2, hvp2, hvn2, hlen2, hno2, rfl⟩ := hnew_mem.mp hw2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair_eq hvp1 hvn1 hlen1 hno1 hvp2 hvn2 hlen2 hno2 heq
    rfl
  have hpart3 : ((ddStepOpt d idx h verts).map (ddVertToReal d)).Nodup := by
    rw [hout_eq, List.map_append, List.map_append]
    refine (hpos_nodup.append hzero_nodup ?_).append hnew_nodup ?_
    · intro x hx_pos hx_zero
      rw [List.mem_map] at hx_pos hx_zero
      obtain ⟨vp, hvp, rfl⟩ := hx_pos
      obtain ⟨v0, hv0, heq⟩ := hx_zero
      rw [List.mem_map] at hvp
      obtain ⟨⟨vp', sp'⟩, hvp', rfl⟩ := hvp
      obtain ⟨hvp'_mem, hvp'_gt, _⟩ := hpos_mem.mp hvp'
      obtain ⟨v0', hv0'_mem, hv0'_eq, rfl⟩ := hzero_mem.mp hv0
      have hv0'_den := (hinv.1 v0' hv0'_mem).1
      have hvp'_den := (hinv.1 vp' hvp'_mem).1
      have hlt : ddHalfspaceAffine d h (ddVertToReal d vp') < 0 :=
        (ddHalfspaceAffine_lt_zero_iff_natDot h hvp'_den).mpr hvp'_gt
      have h0 : ddHalfspaceAffine d h (ddVertToReal d v0') = 0 :=
        (ddHalfspaceAffine_eq_zero_iff_natDot h hv0'_den).mpr hv0'_eq
      change ddVertToReal d v0' = ddVertToReal d vp' at heq
      rw [heq] at h0; linarith
    · intro x hx_pz hx_new
      rw [List.mem_map] at hx_new
      obtain ⟨w, hw, heq⟩ := hx_new
      obtain ⟨vp, sp, vn, sn, hvp, hvn, _, hno, rfl⟩ := hnew_mem.mp hw
      obtain ⟨hvp_mem, hvp_gt, rfl⟩ := hpos_mem.mp hvp
      obtain ⟨hvn_mem, hvn_lt, rfl⟩ := hneg_mem.mp hvn
      have hw_h0 : ddHalfspaceAffine d h x = 0 := by
        rw [← heq]
        exact ddCombineVert_eval_h (idx := idx) h (hinv.1 vp hvp_mem).1
          (hinv.1 vn hvn_mem).1 hvp_gt hvn_lt
      rw [List.mem_append, List.mem_map, List.mem_map] at hx_pz
      rcases hx_pz with ⟨u, hu, hequ⟩ | ⟨u, hu, hequ⟩
      · rw [List.mem_map] at hu
        obtain ⟨⟨vp', sp'⟩, hvp', rfl⟩ := hu
        obtain ⟨hvp'_mem, hvp'_gt, _⟩ := hpos_mem.mp hvp'
        have hlt : ddHalfspaceAffine d h (ddVertToReal d vp') < 0 :=
          (ddHalfspaceAffine_lt_zero_iff_natDot h (hinv.1 vp' hvp'_mem).1).mpr hvp'_gt
        rw [← hequ] at hw_h0; linarith
      · obtain ⟨v0, hv0_mem, hv0_eq, rfl⟩ := hzero_mem.mp hu
        have hsn_pos : 0 < rhs vn - eval vn := Nat.sub_pos_of_lt hvn_lt
        have ⟨hFface, _⟩ := isFace_hull_vp_vn hinv hvp_mem hvn_mem hno
        have hcomb_hull : ddVertToReal d v0 ∈
            convexHull ℝ ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ)) := by
          change ddVertToReal d { v0 with active := idx :: v0.active } = x at hequ
          have hv0_eq_w : ddVertToReal d v0 =
              ddVertToReal d (ddCombineVert d idx vp vn (eval vp - rhs vp) (rhs vn - eval vn)) :=
            hequ.trans heq.symm
          rw [hv0_eq_w, ddCombineVert_eq_convex_combo d idx (hinv.1 vp hvp_mem).1
            (hinv.1 vn hvn_mem).1 hsn_pos]
          have hden_pos : (0 : ℝ) <
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by
              have : 0 < (rhs vn - eval vn) * vp.den := Nat.mul_pos hsn_pos (hinv.1 vp hvp_mem).1
              omega)
          have ha0 : 0 ≤ (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by
            positivity
          have hb0 : 0 ≤ (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) := by
            positivity
          have hab : (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) +
              (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) = 1 := by
            push_cast
            have hne0 :
                (↑(rhs vn - eval vn) * ↑vp.den + ↑(eval vp - rhs vp) * ↑vn.den : ℝ) ≠ 0 := by
              have := hden_pos.ne'
              push_cast at this
              exact this
            field_simp [hne0]
          push_cast at ha0 hb0 hab ⊢
          exact convex_convexHull ℝ {ddVertToReal d vp, ddVertToReal d vn}
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha0 hb0 hab
        have hv0_extF : ddVertToReal d v0 ∈ (convexHull ℝ
            ({ddVertToReal d vp, ddVertToReal d vn} : Set (Fin d → ℝ))).extremePoints ℝ :=
          ⟨hcomb_hull, fun _ hy _ hz hyz ↦
            (hinv.1 v0 hv0_mem).2.2 (hFface.subset hy) (hFface.subset hz) hyz⟩
        have hv0_h0 : ddHalfspaceAffine d h (ddVertToReal d v0) = 0 :=
          (ddHalfspaceAffine_eq_zero_iff_natDot h (hinv.1 v0 hv0_mem).1).mpr hv0_eq
        rcases extremePoints_convexHull_two hv0_extF with hv0_vp | hv0_vn
        · have : ddHalfspaceAffine d h (ddVertToReal d vp) < 0 :=
            (ddHalfspaceAffine_lt_zero_iff_natDot h (hinv.1 vp hvp_mem).1).mpr hvp_gt
          rw [hv0_vp] at hv0_h0; linarith
        · have : 0 < ddHalfspaceAffine d h (ddVertToReal d vn) :=
            (ddHalfspaceAffine_gt_zero_iff_natDot h (hinv.1 vn hvn_mem).1).mpr hvn_lt
          rw [hv0_vn] at hv0_h0; linarith
  -- Part 4 & Part 5: active sets are Nodup, valid, and complete
  have hlen_old : (ddAllIneqs d ineqs).length = idx := length_ddAllIneqs d ineqs
  have hlen_new : (ddAllIneqs d (ineqs ++ [h])).length = idx + 1 := by
    rw [ddAllIneqs_append_singleton, List.length_append, hlen_old]; simp
  have hpart4 : ∀ v ∈ ddStepOpt d idx h verts, v.active.Nodup ∧ ∀ k ∈ v.active,
      ∃ hk : k < (ddAllIneqs d (ineqs ++ [h])).length,
        ddHalfspaceAffine d ((ddAllIneqs d (ineqs ++ [h]))[k]'hk) (ddVertToReal d v) = 0 := by
    intro v hv
    rw [hout_eq, List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rw [List.mem_map] at hv
      obtain ⟨⟨vp, sp⟩, hvp, rfl⟩ := hv
      obtain ⟨hvp_mem, _, _⟩ := hpos_mem.mp hvp
      obtain ⟨hnd, hact⟩ := hinv.2.2.2.1 vp hvp_mem
      refine ⟨hnd, fun k hk ↦ ?_⟩
      obtain ⟨hk_lt, htight⟩ := hact k hk
      refine ⟨by rw [hlen_new]; rw [hlen_old] at hk_lt; omega, ?_⟩
      rw [ddAllIneqs_getElem_cast hk_lt]
      exact htight
    · obtain ⟨v0, hv0_mem, hv0_eq, rfl⟩ := hzero_mem.mp hv
      obtain ⟨hnd, hact⟩ := hinv.2.2.2.1 v0 hv0_mem
      have hv0_den := (hinv.1 v0 hv0_mem).1
      have hnot_idx : idx ∉ v0.active := fun hmem ↦ by
        obtain ⟨hk_lt, _⟩ := hact idx hmem
        rw [hlen_old] at hk_lt
        omega
      refine ⟨List.nodup_cons.mpr ⟨hnot_idx, hnd⟩, fun k hk ↦ ?_⟩
      rw [List.mem_cons] at hk
      rcases hk with rfl | hk_v0
      · refine ⟨by rw [hlen_new]; omega, ?_⟩
        rw [ddAllIneqs_getElem_last]
        exact (ddHalfspaceAffine_eq_zero_iff_natDot h hv0_den).mpr hv0_eq
      · obtain ⟨hk_lt, htight⟩ := hact k hk_v0
        refine ⟨by rw [hlen_new]; rw [hlen_old] at hk_lt; omega, ?_⟩
        rw [ddAllIneqs_getElem_cast hk_lt]
        exact htight
    · obtain ⟨vp, sp, vn, sn, hvp, hvn, _, _, rfl⟩ := hnew_mem.mp hv
      obtain ⟨hvp_mem, hvp_gt, rfl⟩ := hpos_mem.mp hvp
      obtain ⟨hvn_mem, hvn_lt, rfl⟩ := hneg_mem.mp hvn
      have hvp_den := (hinv.1 vp hvp_mem).1
      have hvn_den := (hinv.1 vn hvn_mem).1
      obtain ⟨hvp_nd, hvp_act⟩ := hinv.2.2.2.1 vp hvp_mem
      obtain ⟨hvn_nd, hvn_act⟩ := hinv.2.2.2.1 vn hvn_mem
      let common := vp.active.filter fun k ↦ vn.active.contains k
      have hact_eq : (ddCombineVert d idx vp vn (eval vp - rhs vp) (rhs vn - eval vn)).active =
          idx :: common := by
        rw [ddCombineVert_def]
        dsimp only
        split_ifs <;> rfl
      rw [hact_eq]
      have hnot_idx : idx ∉ common := fun hmem ↦ by
        have hk_vp := (List.mem_filter.mp hmem).1
        obtain ⟨hk_lt, _⟩ := hvp_act idx hk_vp
        rw [hlen_old] at hk_lt
        omega
      refine ⟨List.nodup_cons.mpr ⟨hnot_idx, hvp_nd.filter _⟩, fun k hk ↦ ?_⟩
      rw [List.mem_cons] at hk
      rcases hk with rfl | hk_com
      · refine ⟨by rw [hlen_new]; omega, ?_⟩
        rw [ddAllIneqs_getElem_last]
        exact ddCombineVert_eval_h (idx := idx) h hvp_den hvn_den hvp_gt hvn_lt
      · have hk_vp : k ∈ vp.active := (List.mem_filter.mp hk_com).1
        have hk_vn : k ∈ vn.active := by simpa using (List.mem_filter.mp hk_com).2
        obtain ⟨hk_lt, htight_vp⟩ := hvp_act k hk_vp
        obtain ⟨_, htight_vn⟩ := hvn_act k hk_vn
        refine ⟨by rw [hlen_new]; rw [hlen_old] at hk_lt; omega, ?_⟩
        rw [ddAllIneqs_getElem_cast hk_lt]
        have hsn_pos : 0 < rhs vn - eval vn := Nat.sub_pos_of_lt hvn_lt
        rw [ddCombineVert_eq_convex_combo d idx hvp_den hvn_den hsn_pos]
        have hab : (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) +
            (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) /
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) = 1 := by
          have hnd :
              (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by
              have : 0 < (rhs vn - eval vn) * vp.den := Nat.mul_pos hsn_pos hvp_den
              omega)
          push_cast at hnd ⊢
          field_simp [hnd]
        push_cast at hab ⊢
        rw [ddHalfspaceAffine_convex_combo _ hab, htight_vp, htight_vn, mul_zero, mul_zero,
          add_zero]
  have hpart5 : ∀ v ∈ ddStepOpt d idx h verts, ∀ (k : ℕ)
      (hk : k < (ddAllIneqs d (ineqs ++ [h])).length),
      ddHalfspaceAffine d ((ddAllIneqs d (ineqs ++ [h]))[k]'hk) (ddVertToReal d v) = 0 →
        k ∈ v.active := by
    intro v hv k hk htight
    have hk_le : k ≤ idx := by rw [hlen_new] at hk; omega
    rw [hout_eq, List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rw [List.mem_map] at hv
      obtain ⟨⟨vp, sp⟩, hvp, rfl⟩ := hv
      obtain ⟨hvp_mem, hvp_gt, _⟩ := hpos_mem.mp hvp
      rcases lt_or_eq_of_le hk_le with hk_lt | rfl
      · have hk_old : k < (ddAllIneqs d ineqs).length := by rw [hlen_old]; exact hk_lt
        rw [ddAllIneqs_getElem_cast hk_old] at htight
        exact hinv.2.2.2.2 vp hvp_mem k hk_old htight
      · rw [ddAllIneqs_getElem_last] at htight
        have hlt := (ddHalfspaceAffine_lt_zero_iff_natDot h (hinv.1 vp hvp_mem).1).mpr hvp_gt
        linarith
    · obtain ⟨v0, hv0_mem, _, rfl⟩ := hzero_mem.mp hv
      rcases lt_or_eq_of_le hk_le with hk_lt | rfl
      · have hk_old : k < (ddAllIneqs d ineqs).length := by rw [hlen_old]; exact hk_lt
        rw [ddAllIneqs_getElem_cast hk_old] at htight
        exact List.mem_cons_of_mem idx (hinv.2.2.2.2 v0 hv0_mem k hk_old htight)
      · exact List.mem_cons_self
    · obtain ⟨vp, sp, vn, sn, hvp, hvn, _, _, rfl⟩ := hnew_mem.mp hv
      obtain ⟨hvp_mem, hvp_gt, rfl⟩ := hpos_mem.mp hvp
      obtain ⟨hvn_mem, hvn_lt, rfl⟩ := hneg_mem.mp hvn
      have hact_eq : (ddCombineVert d idx vp vn (eval vp - rhs vp) (rhs vn - eval vn)).active =
          idx :: (vp.active.filter fun m ↦ vn.active.contains m) := by
        rw [ddCombineVert_def]
        dsimp only
        split_ifs <;> rfl
      rw [hact_eq]
      rcases lt_or_eq_of_le hk_le with hk_lt | rfl
      · have hk_old : k < (ddAllIneqs d ineqs).length := by rw [hlen_old]; exact hk_lt
        rw [ddAllIneqs_getElem_cast hk_old] at htight
        let f := (ddAllIneqs d ineqs)[k]'hk_old
        have hvp_den := (hinv.1 vp hvp_mem).1
        have hvn_den := (hinv.1 vn hvn_mem).1
        have hsn_pos : 0 < rhs vn - eval vn := Nat.sub_pos_of_lt hvn_lt
        have hsp_pos : 0 < eval vp - rhs vp := Nat.sub_pos_of_lt hvp_gt
        let den : ℝ := ((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ)
        let a : ℝ := (((rhs vn - eval vn) * vp.den : ℕ) : ℝ) / den
        let b : ℝ := (((eval vp - rhs vp) * vn.den : ℕ) : ℝ) / den
        have hden_pos : 0 < den := Nat.cast_pos.mpr (by
          have : 0 < (rhs vn - eval vn) * vp.den := Nat.mul_pos hsn_pos hvp_den
          omega)
        have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hsn_pos hvp_den)) hden_pos
        have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hsp_pos hvn_den)) hden_pos
        have hab : a + b = 1 := by
          dsimp [a, b, den]
          have hne : (((rhs vn - eval vn) * vp.den + (eval vp - rhs vp) * vn.den : ℕ) : ℝ) ≠ 0 :=
            hden_pos.ne'
          push_cast at hne ⊢
          field_simp [hne]
        have hcomb : ddVertToReal d (ddCombineVert d idx vp vn (eval vp - rhs vp)
            (rhs vn - eval vn)) = a • ddVertToReal d vp + b • ddVertToReal d vn := by
          simpa [a, b, den] using ddCombineVert_eq_convex_combo d idx hvp_den hvn_den hsn_pos
        have hvp_le : ddHalfspaceAffine d f (ddVertToReal d vp) ≤ 0 :=
          (mem_polyOf_iff_allIneqs.mp (hinv.1 vp hvp_mem).2.1).2 f (List.getElem_mem hk_old)
        have hvn_le : ddHalfspaceAffine d f (ddVertToReal d vn) ≤ 0 :=
          (mem_polyOf_iff_allIneqs.mp (hinv.1 vn hvn_mem).2.1).2 f (List.getElem_mem hk_old)
        have ⟨ht_vp, ht_vn⟩ := (ddHalfspaceAffine_openSegment_zero_iff f ha_pos hb_pos hab
          hcomb hvp_le hvn_le).mp htight
        have hk_vp : k ∈ vp.active := hinv.2.2.2.2 vp hvp_mem k hk_old ht_vp
        have hk_vn : k ∈ vn.active := hinv.2.2.2.2 vn hvn_mem k hk_old ht_vn
        refine List.mem_cons_of_mem idx (List.mem_filter.mpr ⟨hk_vp, ?_⟩)
        simp only [List.contains_iff_mem]
        exact hk_vn
      · exact List.mem_cons_self
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- Soundness of `ddRunAux`: starting from any invariant state `verts` on `ineqs`,
processing `more` yields a valid `DDInv` state for `ineqs ++ more`. -/
theorem ddRunAux_sound {d n : ℕ} :
    ∀ (more ineqs : List DDHalfspace) (verts : List DDVert),
      DDInv d n ineqs verts →
      DDInv d n (ineqs ++ more) (ddRunAux d (d + ineqs.length) verts more) := by
  intro more
  induction more with
  | nil =>
    intro ineqs verts hinv
    rw [ddRunAux_nil, List.append_nil]
    exact hinv
  | cons h hs ih =>
    intro ineqs verts hinv
    have hstep := ddStepOpt_sound hinv h
    have hrec := ih (ineqs ++ [h]) (ddStepOpt d (d + ineqs.length) h verts) hstep
    rw [ddRunAux_cons]
    simpa [List.append_assoc, List.length_append, Nat.add_assoc] using hrec

/-- Exact extreme-point characterization of `ddRun d n ineqs` for `1 ≤ n`:
every computed `DDVert` has positive denominator, `ddVertToReal d` bijects `ddRun d n ineqs`
(without duplicates) onto `(polyOf d n ineqs).extremePoints ℝ`, and active constraint indices
are valid, duplicate-free, and complete. -/
theorem ddRun_sound {d n : ℕ} (hn : 1 ≤ n) (ineqs : List DDHalfspace) :
    DDInv d n ineqs (ddRun d n ineqs) := by
  have h := ddRunAux_sound ineqs [] (ddInit d n) (ddInit_sound d n hn)
  rw [ddRun_def]
  simpa using h

end DoubleDescriptionSoundness

end Papers.arxiv_2506_10758
