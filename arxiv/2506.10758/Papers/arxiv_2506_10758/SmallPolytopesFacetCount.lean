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

public import Papers.arxiv_2506_10758.CirculantPaths
public import Papers.arxiv_2506_10758.SmallPolytopesFacets

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Certified Vertex and Facet Counting from Double Description and Rank

This module proves `ncard_facets_of_doubleDesc_and_rank`, turning certified Double Description
output (`verts := ddRun d n ineqs`), integer rank checks (`greedyRankGe`), and exact tightness
signatures (`tightMask`) into exact `(edgeLengthPolytope n).extremePoints ℝ` descriptions,
vertex counts, and facet counts (`Convex.IsFacet`). It also formalizes the paper's Figure 3
(`C⟨{6, 3}⟩` on `n = 12`) and Figure 6 (`n = 32, φ(1)=8, φ(2)=10, φ(3)=7`) examples.

## Source correspondence

`main.tex` (`arXiv:2506.10758v1`): Section 2.2 Figure 3
(`\label{fig:CKNotation}`, lines 395–443), Section 3.1 Table 1 (`\label{tab:PolyCounts}`,
lines 478–502), and Section 5 Figure 6 (`\label{fig:BLGEx1}`, lines 770–882).
-/

public section

open Finset Convexity SimpleGraph

namespace Papers.arxiv_2506_10758

section FacetCounting

private lemma ddHalfspaceAffine_eq_zero_iff_natDot' {d : ℕ} (h : DDHalfspace) {v : DDVert}
    (hv : 0 < v.den) :
    ddHalfspaceAffine d h (ddVertToReal d v) = 0 ↔ natDot d h.w v.nums = h.b * v.den := by
  have hd0 : (v.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [ddHalfspaceAffine_ddVertToReal h hv, div_eq_zero_iff, or_iff_left hd0, sub_eq_zero]
  norm_cast
  exact eq_comm

private lemma allDiffRows_sub_span {d : ℕ} (verts : List DDVert)
    (hden : ∀ v ∈ verts, v.den = 1) :
    Submodule.span ℝ (intListToReal d '' {r | r ∈ allDiffRows d verts}) ≤
      vectorSpan ℝ (ddVertToReal d '' {v | v ∈ verts}) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨r, hr, rfl⟩
  cases verts with
  | nil => rw [allDiffRows_nil] at hr; cases hr
  | cons v0 vs =>
    change r ∈ vs.map _ at hr
    rw [List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    have hv0_den : v0.den = 1 := hden v0 List.mem_cons_self
    have hv_den : v.den = 1 := hden v (List.mem_cons_of_mem _ hv)
    have hdiff : intListToReal d ((List.range d).map fun j ↦
          (v.nums.getD j 0 : ℤ) - (v0.nums.getD j 0 : ℤ)) =
        ddVertToReal d v - ddVertToReal d v0 := by
      ext i
      rw [intListToReal_apply, Pi.sub_apply, ddVertToReal_apply, ddVertToReal_apply,
        hv_den, hv0_den, Nat.cast_one, div_one, div_one, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      push_cast; ring
    rw [hdiff]
    exact vsub_mem_vectorSpan ℝ ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
      ⟨v0, List.mem_cons_self, rfl⟩

private lemma tightVerts_subset_of_pos {d : ℕ} (h : DDHalfspace) (verts : List DDVert)
    (hden : ∀ v ∈ verts, 0 < v.den) :
    ddVertToReal d '' {v | v ∈ tightVerts d h verts} ⊆
      (ddVertToReal d '' {v | v ∈ verts}) ∩ {x | ddHalfspaceAffine d h x = 0} := by
  intro x hx
  rcases hx with ⟨v, hv, rfl⟩
  change v ∈ tightVerts d h verts at hv
  rw [tightVerts_def, List.mem_filter, beq_iff_eq] at hv
  exact ⟨⟨v, hv.1, rfl⟩, (ddHalfspaceAffine_eq_zero_iff_natDot' h (hden v hv.1)).mpr hv.2⟩

private lemma vectorSpan_tightVerts_le {d n : ℕ} {ineqs : List DDHalfspace}
    {verts : List DDVert} (hinv : DDInv d n ineqs verts) (hden : ∀ v ∈ verts, v.den = 1)
    (h : DDHalfspace) :
    vectorSpan ℝ (ddVertToReal d '' {v | v ∈ tightVerts d h verts}) ≤
      vectorSpan ℝ ({x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0}) := by
  refine vectorSpan_mono ℝ ?_
  intro x hx
  have hsub := tightVerts_subset_of_pos h verts (fun v hv ↦ by rw [hden v hv]; exact one_pos) hx
  rcases hsub with ⟨⟨v, hv, rfl⟩, htight⟩
  exact ⟨(hinv.1 v hv).2.1, htight⟩

private lemma tightVerts_mem_of_mem {d : ℕ} {h : DDHalfspace} {verts : List DDVert}
    {v : DDVert} (hv : v ∈ tightVerts d h verts) : v ∈ verts := by
  change v ∈ tightVerts d h verts at hv
  exact (List.mem_filter.mp hv).1

private lemma tightMask_eq_iff {d n : ℕ} {ineqs : List DDHalfspace}
    {verts : List DDVert} (hinv : DDInv d n ineqs verts)
    {h₁ h₂ : DDHalfspace} (hh1 : h₁ ∈ ddAllIneqs d ineqs)
    (hh2 : h₂ ∈ ddAllIneqs d ineqs) :
    tightMask d h₁ verts = tightMask d h₂ verts ↔
      {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h₁ x = 0} =
        {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h₂ x = 0} := by
  have hvert_iff : ∀ h (v : DDVert), v ∈ verts →
      ((natDot d h.w v.nums == h.b * v.den) = true ↔
        ddHalfspaceAffine d h (ddVertToReal d v) = 0) := by
    intro h v hv
    rw [beq_iff_eq, ddHalfspaceAffine_eq_zero_iff_natDot' h (hinv.1 v hv).1]
  constructor
  · intro hmask
    have hiff : ∀ v ∈ verts, ddHalfspaceAffine d h₁ (ddVertToReal d v) = 0 ↔
        ddHalfspaceAffine d h₂ (ddVertToReal d v) = 0 := by
      intro v hv
      rw [tightMask_def, tightMask_def] at hmask
      have hmap := List.map_inj_left.mp hmask v hv
      rw [← hvert_iff h₁ v hv, ← hvert_iff h₂ v hv, hmap]
    have hsub : ∀ f₁ f₂ : DDHalfspace, f₁ ∈ ddAllIneqs d ineqs → f₂ ∈ ddAllIneqs d ineqs →
        (∀ v ∈ verts, ddHalfspaceAffine d f₁ (ddVertToReal d v) = 0 →
          ddHalfspaceAffine d f₂ (ddVertToReal d v) = 0) →
        {x ∈ polyOf d n ineqs | ddHalfspaceAffine d f₁ x = 0} ⊆
          {x ∈ polyOf d n ineqs | ddHalfspaceAffine d f₂ x = 0} := by
      intro f₁ f₂ hf1 _ hfv x ⟨hxP, hxf1⟩
      refine ⟨hxP, ?_⟩
      have hf1_face : Convex.IsFace (polyOf d n ineqs)
          {z ∈ polyOf d n ineqs | ddHalfspaceAffine d f₁ z = 0} := by
        simpa [Set.mem_ofPred_eq] using
          isFace_polyOf_tight_set (d := d) (n := n) (ineqs := ineqs) {f₁}
            (fun _ hmem ↦ by rwa [Finset.mem_singleton.mp hmem])
      have heq_conv : {z ∈ polyOf d n ineqs | ddHalfspaceAffine d f₁ z = 0} =
          convexHull ℝ ((polyOf d n ineqs).extremePoints ℝ ∩
            {z ∈ polyOf d n ineqs | ddHalfspaceAffine d f₁ z = 0}) :=
        hf1_face.eq_convexHull_extremePoints (polyOf_isPolytope d n ineqs)
      have hconv : Convex ℝ {z : Fin d → ℝ | ddHalfspaceAffine d f₂ z = 0} := by
        intro u hu w hw a b _ _ hab
        change ddHalfspaceAffine d f₂ (a • u + b • w) = 0
        rw [ddHalfspaceAffine_convex_combo f₂ hab, hu, hw, mul_zero, mul_zero, add_zero]
      have hx_hull : x ∈ convexHull ℝ ((polyOf d n ineqs).extremePoints ℝ ∩
          {z ∈ polyOf d n ineqs | ddHalfspaceAffine d f₁ z = 0}) := by
        rw [← heq_conv]; exact ⟨hxP, hxf1⟩
      refine convexHull_min ?_ hconv hx_hull
      intro z ⟨hz_ext, _, hzf1⟩
      obtain ⟨v, hv, hv_eq⟩ := hinv.2.1 hz_ext
      rw [← hv_eq] at hzf1 ⊢
      exact hfv v hv hzf1
    exact Set.Subset.antisymm
      (hsub h₁ h₂ hh1 hh2 fun v hv h ↦ (hiff v hv).mp h)
      (hsub h₂ h₁ hh2 hh1 fun v hv h ↦ (hiff v hv).mpr h)
  · intro heq
    rw [tightMask_def, tightMask_def, List.map_inj_left]
    intro v hv
    refine Bool.eq_iff_iff.mpr ?_
    rw [hvert_iff h₁ v hv, hvert_iff h₂ v hv]
    have hvP := (hinv.1 v hv).2.1
    constructor
    · intro h1
      have hmem : ddVertToReal d v ∈ {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h₁ x = 0} :=
        ⟨hvP, h1⟩
      rw [heq] at hmem
      exact hmem.2
    · intro h2
      have hmem : ddVertToReal d v ∈ {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h₂ x = 0} :=
        ⟨hvP, h2⟩
      rw [← heq] at hmem
      exact hmem.2

private lemma polyOf_affineDim_eq_sub_one {d n : ℕ} {ineqs : List DDHalfspace}
    {verts : List DDVert} (hinv : DDInv d n ineqs verts)
    (hden : ∀ v ∈ verts, v.den = 1)
    (hrank : greedyRankGe d (allDiffRows d verts) (d - 1) = true) :
    Convex.affineDim (polyOf d n ineqs) = d - 1 := by
  have hpoly : polyOf d n ineqs = convexHull ℝ (ddVertToReal d '' {v | v ∈ verts}) := by
    rw [polyOf_convexHull_extremePoints]
    congr 1
    exact Set.Subset.antisymm hinv.2.1 fun _ ⟨v, hv, hv_eq⟩ ↦ hv_eq ▸ (hinv.1 v hv).2
  have hge : d - 1 ≤ Convex.affineDim (polyOf d n ineqs) := by
    rw [Convex.affineDim_def, hpoly, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact (greedyRankGe_sound hrank).trans
      (Submodule.finrank_mono (allDiffRows_sub_span verts hden))
  let H : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {u | ∑ i : Fin d, u i = 0}
      zero_mem' := by simp [Set.mem_ofPred_eq]
      add_mem' := fun hu hv ↦ by simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib,
        Set.mem_ofPred_eq.mp hu, Set.mem_ofPred_eq.mp hv, add_zero]
      smul_mem' := fun r _ hu ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          Set.mem_ofPred_eq.mp hu, mul_zero] }
  have hle_H : vectorSpan ℝ (polyOf d n ineqs) ≤ H := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    change ∑ i : Fin d, (y - z) i = 0
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, (mem_polyOf_iff.mp hy).2.1,
      (mem_polyOf_iff.mp hz).2.1, sub_self]
  have hfin_H : Module.finrank ℝ H ≤ d - 1 := by
    by_cases hd0 : d = 0
    · subst hd0
      have : Module.finrank ℝ (Fin 0 → ℝ) = 0 := Module.finrank_fin_fun ℝ
      have hle := Submodule.finrank_le H
      omega
    · let sumLin : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ ∑ i : Fin d, u i
          map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
      have hker : H = LinearMap.ker sumLin := rfl
      have hsurj : LinearMap.range sumLin = ⊤ := by
        rw [eq_top_iff]
        intro r _
        refine ⟨Pi.single ⟨0, by omega⟩ r, ?_⟩
        simp [sumLin, Pi.single_apply]
      have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun ℝ] at hrn
      rw [hker]; omega
  have hle : Convex.affineDim (polyOf d n ineqs) ≤ d - 1 := by
    rw [Convex.affineDim_def]
    exact (Submodule.finrank_mono hle_H).trans hfin_H
  exact le_antisymm hle hge

private lemma isFacet_of_dd_halfspace {d n : ℕ} {ineqs : List DDHalfspace}
    {verts : List DDVert} (hinv : DDInv d n ineqs verts)
    (hden : ∀ v ∈ verts, v.den = 1)
    (hdimP : Convex.affineDim (polyOf d n ineqs) = d - 1) (hd2 : 2 ≤ d)
    {h : DDHalfspace} (hh : h ∈ ddAllIneqs d ineqs)
    (hlt_len : (tightVerts d h verts).length < verts.length)
    (hne_tv : tightVerts d h verts ≠ [])
    (hrank : greedyRankGe d (tightDiffRows d h verts) (d - 2) = true) :
    Convex.IsFacet (polyOf d n ineqs)
      {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0} := by
  let F := {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0}
  have hFface : Convex.IsFace (polyOf d n ineqs) F := by
    simpa [F, Set.mem_ofPred_eq] using
      isFace_polyOf_tight_set (d := d) (n := n) (ineqs := ineqs) {h}
        (fun _ hm ↦ by rw [Finset.mem_singleton.mp hm]; exact hh)
  have hFne : F.Nonempty := by
    obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hne_tv
    have hv0_mem : v0 ∈ verts := tightVerts_mem_of_mem hv0
    have hsub := tightVerts_subset_of_pos h verts (fun v hv ↦ by rw [hden v hv]; exact one_pos)
      ⟨v0, hv0, rfl⟩
    exact ⟨ddVertToReal d v0, (hinv.1 v0 hv0_mem).2.1, hsub.2⟩
  have hFneP : F ≠ polyOf d n ineqs := by
    intro heq
    have hperm : ∀ v ∈ verts, natDot d h.w v.nums = h.b * v.den := by
      intro v hv
      have hvF : ddVertToReal d v ∈ F := by rw [heq]; exact (hinv.1 v hv).2.1
      exact (ddHalfspaceAffine_eq_zero_iff_natDot' h (hinv.1 v hv).1).mp hvF.2
    have hfilt : tightVerts d h verts = verts := List.filter_eq_self.mpr fun v hv ↦
      beq_iff_eq.mpr (hperm v hv)
    rw [hfilt] at hlt_len
    omega
  have hlt_dim : Convex.affineDim F < Convex.affineDim (polyOf d n ineqs) :=
    Convex.affineDim_lt_of_isFace_ne (polyOf_convex d n ineqs) hFface hFne hFneP
  have hge_dim : d - 2 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
    calc d - 2 ≤ Module.finrank ℝ
          (Submodule.span ℝ (intListToReal d '' {r | r ∈ tightDiffRows d h verts})) :=
        greedyRankGe_sound hrank
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (ddVertToReal d '' {v | v ∈ tightVerts d h verts})) :=
        Submodule.finrank_mono (allDiffRows_sub_span (tightVerts d h verts)
          fun v hv ↦ hden v (tightVerts_mem_of_mem hv))
      _ ≤ Module.finrank ℝ (vectorSpan ℝ F) :=
        Submodule.finrank_mono (vectorSpan_tightVerts_le hinv hden h)
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  refine ⟨hFface, hFne, ?_⟩
  have hlt_fin : Module.finrank ℝ (vectorSpan ℝ F) < d - 1 := by
    rw [hdimP, Convex.affineDim_def] at hlt_dim
    exact hlt_dim
  have heq_fin : Module.finrank ℝ (vectorSpan ℝ F) = d - 2 := by omega
  have heq_P : Module.finrank ℝ (vectorSpan ℝ (polyOf d n ineqs)) = d - 1 := by
    rwa [← Convex.affineDim_def]
  change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ (polyOf d n ineqs))
  omega

private lemma isFacet_subset_tight_ineqs {d n : ℕ} {ineqs : List DDHalfspace}
    (hdimP : Convex.affineDim (polyOf d n ineqs) = d - 1) (hd2 : 2 ≤ d)
    {F : Set (Fin d → ℝ)} (hF : Convex.IsFacet (polyOf d n ineqs) F) :
    ∃ h ∈ ddAllIneqs d ineqs,
      F = {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0} := by
  classical
  have hPconv := polyOf_convex d n ineqs
  rw [Convex.isFacet_iff] at hF
  obtain ⟨hFface, hFne, hFneP, hFdim⟩ := hF
  have hdimF : Convex.affineDim F = d - 2 := by omega
  have hF_tight := Convex.isFace_eq_inter_tight_defining (polyOfSystem d n ineqs)
    (polyOf_eq_polyOfSystem d n ineqs) hFface hFne
  have hex_k : ∃ k : Fin (ddAllIneqs d ineqs).length,
      (∀ y ∈ F, ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) y = 0) ∧
        {x ∈ polyOf d n ineqs |
          ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) x = 0} ≠
            polyOf d n ineqs := by
    by_contra hnone
    push Not at hnone
    have hFP : F = polyOf d n ineqs := by
      ext x
      refine ⟨fun hx ↦ hFface.subset hx, fun hxP ↦ ?_⟩
      rw [hF_tight]
      refine ⟨hxP, fun j hj ↦ ?_⟩
      rcases j with k | b
      · have heqP := hnone k (fun y hy ↦ hj y hy)
        have hmem : x ∈ {z ∈ polyOf d n ineqs |
            ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt) z = 0} := by
          rw [heqP]; exact hxP
        exact hmem.2
      · have hxsum := (mem_polyOf_iff.mp hxP).2.1
        cases b
        · change (n : ℝ) - ∑ i : Fin d, x i = 0; rw [hxsum, sub_self]
        · change (∑ i : Fin d, x i) - n = 0; rw [hxsum, sub_self]
    exact hFneP hFP
  obtain ⟨k, hk_tight, hk_neP⟩ := hex_k
  let h := (ddAllIneqs d ineqs)[k.val]'k.isLt
  have hh : h ∈ ddAllIneqs d ineqs := List.getElem_mem k.isLt
  let G := {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0}
  have hGface : Convex.IsFace (polyOf d n ineqs) G := by
    simpa [G, Set.mem_ofPred_eq] using
      isFace_polyOf_tight_set (d := d) (n := n) (ineqs := ineqs) {h}
        (fun _ hm ↦ by rw [Finset.mem_singleton.mp hm]; exact hh)
  have hFG : F ⊆ G := fun x hx ↦ ⟨hFface.subset hx, hk_tight x hx⟩
  have hGne : G.Nonempty := hFne.mono hFG
  have hdimG_lt : Convex.affineDim G < Convex.affineDim (polyOf d n ineqs) :=
    Convex.affineDim_lt_of_isFace_ne hPconv hGface hGne hk_neP
  have hdimF_le : Convex.affineDim F ≤ Convex.affineDim G :=
    Convex.affineDim_mono hFG
  refine ⟨h, hh, ?_⟩
  by_contra hne_FG
  have hFneG : F ≠ G := hne_FG
  have hFGface : Convex.IsFace G F := by
    have hPpoly := polyOf_isPolytope d n ineqs
    have hFext := hPpoly.isFace_iff_convex_and_isExtreme.mp hFface
    exact (hPpoly.of_isFace hGface).isFace_iff_convex_and_isExtreme.mpr
      ⟨hFext.1, hFext.2.mono (fun _ hz ↦ hGface.subset hz) hFG⟩
  have hlt_FG : Convex.affineDim F < Convex.affineDim G :=
    Convex.affineDim_lt_of_isFace_ne (hGface.convex hPconv) hFGface hFne hFneG
  omega

/-- Certified vertex and facet characterization for `edgeLengthPolytope n`:
given `ineqs : List DDHalfspace` such that `edgeLengthPolytope n = polyOf (n / 2) n ineqs`
(`3 ≤ n`, `2 ≤ n / 2`), and the Double Description output `verts := ddRun (n / 2) n ineqs`
passes decidable integrality, full-rank, non-degeneracy, `(d - 2)` tight-rank, and distinct
`tightMask` checks across `ddAllIneqs (n / 2) ineqs`, we deduce the exact extreme-point set,
vertex count `verts.length`, and facet count `n / 2 + ineqs.length`. -/
theorem ncard_facets_of_doubleDesc_and_rank {n : ℕ} (_hn : 3 ≤ n) (hd2 : 2 ≤ n / 2)
    (ineqs : List DDHalfspace) (hEL : edgeLengthPolytope n = polyOf (n / 2) n ineqs)
    (hden : (ddRun (n / 2) n ineqs).all (fun v ↦ v.den == 1) = true)
    (hfull : greedyRankGe (n / 2) (allDiffRows (n / 2) (ddRun (n / 2) n ineqs))
      (n / 2 - 1) = true)
    (hall : (ddAllIneqs (n / 2) ineqs).all (fun h ↦
      let verts := ddRun (n / 2) n ineqs
      let tv := tightVerts (n / 2) h verts
      !tv.isEmpty && tv.length < verts.length &&
        greedyRankGe (n / 2) (tightDiffRows (n / 2) h verts) (n / 2 - 2)) = true)
    (hnodup : ((ddAllIneqs (n / 2) ineqs).map
      (fun h ↦ tightMask (n / 2) h (ddRun (n / 2) n ineqs))).Nodup) :
    (edgeLengthPolytope n).extremePoints ℝ =
        natListToRealVec (n / 2) '' {x | ∃ v ∈ ddRun (n / 2) n ineqs, x = v.nums} ∧
      ((edgeLengthPolytope n).extremePoints ℝ).ncard = (ddRun (n / 2) n ineqs).length ∧
      {F : Set (Fin (n / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F}.ncard =
        n / 2 + ineqs.length := by
  let d := n / 2
  let verts := ddRun d n ineqs
  have hinv : DDInv d n ineqs verts := ddRun_sound (by omega : 1 ≤ n) ineqs
  have hden_eq : ∀ v ∈ verts, v.den = 1 := by
    intro v hv
    rw [List.all_eq_true] at hden
    exact beq_iff_eq.mp (hden v hv)
  have hext : (polyOf d n ineqs).extremePoints ℝ = ddVertToReal d '' {v | v ∈ verts} :=
    Set.Subset.antisymm hinv.2.1 fun _ ⟨v, hv, hv_eq⟩ ↦ hv_eq ▸ (hinv.1 v hv).2
  have hext_nat : ddVertToReal d '' {v | v ∈ verts} =
      natListToRealVec d '' {x | ∃ v ∈ verts, x = v.nums} := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.nums, ⟨v, hv, rfl⟩, (ddVertToReal_eq_natListToRealVec (hden_eq v hv)).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, ddVertToReal_eq_natListToRealVec (hden_eq v hv)⟩
  have hext_EL : (edgeLengthPolytope n).extremePoints ℝ =
      natListToRealVec d '' {x | ∃ v ∈ verts, x = v.nums} := by
    rw [hEL, hext, hext_nat]
  have hv_card : ((edgeLengthPolytope n).extremePoints ℝ).ncard = verts.length := by
    rw [hEL, hext]
    have hset : ddVertToReal d '' {v | v ∈ verts} =
        ((verts.map (ddVertToReal d)).toFinset : Set (Fin d → ℝ)) := by
      ext x; simp [Set.mem_image]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hinv.2.2.1, List.length_map]
  have hdimP : Convex.affineDim (polyOf d n ineqs) = d - 1 :=
    polyOf_affineDim_eq_sub_one hinv hden_eq hfull
  let facetOf : DDHalfspace → Set (Fin d → ℝ) :=
    fun h ↦ {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0}
  have hall_facets : ∀ h ∈ ddAllIneqs d ineqs, Convex.IsFacet (polyOf d n ineqs) (facetOf h) := by
    intro h hh
    rw [List.all_eq_true] at hall
    have hok := hall h hh
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hne_b, hlt_len⟩, hrank⟩
    have hne_tv : tightVerts d h verts ≠ [] := fun hemp ↦ by
      rw [hemp, List.isEmpty_nil, Bool.not_true] at hne_b
      cases hne_b
    exact isFacet_of_dd_halfspace hinv hden_eq hdimP hd2 hh hlt_len hne_tv hrank
  have hfacet_set : {F : Set (Fin d → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F} =
      ((ddAllIneqs d ineqs).map facetOf).toFinset := by
    ext F
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map, hEL]
    constructor
    · intro hF
      obtain ⟨h, hh, hFeq⟩ := isFacet_subset_tight_ineqs hdimP hd2 hF
      exact ⟨h, hh, hFeq.symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact hall_facets h hh
  have hnodup_facets : ((ddAllIneqs d ineqs).map facetOf).Nodup := by
    have hnodup_map : ∀ (l : List DDHalfspace)
        (hsub : ∀ h ∈ l, h ∈ ddAllIneqs d ineqs),
        (l.map fun h ↦ tightMask d h verts).Nodup → (l.map facetOf).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hsub hxnd
        rw [List.map_cons, List.nodup_cons] at hxnd ⊢
        refine ⟨fun hmem ↦ ?_, ih (fun y hy ↦ hsub y (List.mem_cons_of_mem _ hy)) hxnd.2⟩
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hy_eq⟩ := hmem
        have hx_mask := (tightMask_eq_iff hinv (hsub x List.mem_cons_self)
          (hsub y (List.mem_cons_of_mem _ hy))).mpr hy_eq.symm
        exact hxnd.1 (List.mem_map.mpr ⟨y, hy, hx_mask.symm⟩)
    exact hnodup_map (ddAllIneqs d ineqs) (fun _ h ↦ h) hnodup
  have hf_card : {F : Set (Fin d → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F}.ncard =
      d + ineqs.length := by
    rw [hfacet_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_facets,
      List.length_map, length_ddAllIneqs]
  exact ⟨hext_EL, hv_card, hf_card⟩

/-- Filtered Double Description vertex and facet counting theorem supporting cases such as `EL(6)`
where an initial nonnegativity inequality touches at most one vertex (hence defines a vertex or
empty face rather than a facet when `3 ≤ n / 2`). -/
theorem ncard_facets_of_doubleDesc_filtered {n : ℕ} (hd3 : 3 ≤ n / 2)
    (ineqs : List DDHalfspace) (hEL : edgeLengthPolytope n = polyOf (n / 2) n ineqs)
    (hden : (ddRun (n / 2) n ineqs).all (fun v ↦ v.den == 1) = true)
    (hfull : greedyRankGe (n / 2) (allDiffRows (n / 2) (ddRun (n / 2) n ineqs))
      (n / 2 - 1) = true)
    (hall : ((ddAllIneqs (n / 2) ineqs).filter (fun h ↦
        1 < (tightVerts (n / 2) h (ddRun (n / 2) n ineqs)).length)).all (fun h ↦
      let verts := ddRun (n / 2) n ineqs
      let tv := tightVerts (n / 2) h verts
      tv.length < verts.length &&
        greedyRankGe (n / 2) (tightDiffRows (n / 2) h verts) (n / 2 - 2)) = true)
    (hnodup : (((ddAllIneqs (n / 2) ineqs).filter (fun h ↦
        1 < (tightVerts (n / 2) h (ddRun (n / 2) n ineqs)).length)).map
      (fun h ↦ tightMask (n / 2) h (ddRun (n / 2) n ineqs))).Nodup) :
    (edgeLengthPolytope n).extremePoints ℝ =
        natListToRealVec (n / 2) '' {x | ∃ v ∈ ddRun (n / 2) n ineqs, x = v.nums} ∧
      ((edgeLengthPolytope n).extremePoints ℝ).ncard = (ddRun (n / 2) n ineqs).length ∧
      {F : Set (Fin (n / 2) → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F}.ncard =
        ((ddAllIneqs (n / 2) ineqs).filter (fun h ↦
          1 < (tightVerts (n / 2) h (ddRun (n / 2) n ineqs)).length)).length := by
  let d := n / 2
  let verts := ddRun d n ineqs
  let facets := (ddAllIneqs d ineqs).filter fun h ↦ 1 < (tightVerts d h verts).length
  have hinv : DDInv d n ineqs verts := ddRun_sound (by omega : 1 ≤ n) ineqs
  have hden_eq : ∀ v ∈ verts, v.den = 1 := by
    intro v hv
    rw [List.all_eq_true] at hden
    exact beq_iff_eq.mp (hden v hv)
  have hext : (polyOf d n ineqs).extremePoints ℝ = ddVertToReal d '' {v | v ∈ verts} :=
    Set.Subset.antisymm hinv.2.1 fun _ ⟨v, hv, hv_eq⟩ ↦ hv_eq ▸ (hinv.1 v hv).2
  have hext_nat : ddVertToReal d '' {v | v ∈ verts} =
      natListToRealVec d '' {x | ∃ v ∈ verts, x = v.nums} := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.nums, ⟨v, hv, rfl⟩, (ddVertToReal_eq_natListToRealVec (hden_eq v hv)).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, ddVertToReal_eq_natListToRealVec (hden_eq v hv)⟩
  have hext_EL : (edgeLengthPolytope n).extremePoints ℝ =
      natListToRealVec d '' {x | ∃ v ∈ verts, x = v.nums} := by
    rw [hEL, hext, hext_nat]
  have hv_card : ((edgeLengthPolytope n).extremePoints ℝ).ncard = verts.length := by
    rw [hEL, hext]
    have hset : ddVertToReal d '' {v | v ∈ verts} =
        ((verts.map (ddVertToReal d)).toFinset : Set (Fin d → ℝ)) := by
      ext x; simp [Set.mem_image]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hinv.2.2.1, List.length_map]
  have hdimP : Convex.affineDim (polyOf d n ineqs) = d - 1 :=
    polyOf_affineDim_eq_sub_one hinv hden_eq hfull
  let facetOf : DDHalfspace → Set (Fin d → ℝ) :=
    fun h ↦ {x ∈ polyOf d n ineqs | ddHalfspaceAffine d h x = 0}
  have hall_facets : ∀ h ∈ facets, Convex.IsFacet (polyOf d n ineqs) (facetOf h) := by
    intro h hh
    have hh_mem : h ∈ ddAllIneqs d ineqs := (List.mem_filter.mp hh).1
    have hgt1 : 1 < (tightVerts d h verts).length := decide_eq_true_eq.mp (List.mem_filter.mp hh).2
    have hne_tv : tightVerts d h verts ≠ [] := fun hemp ↦ by simp [hemp] at hgt1
    rw [List.all_eq_true] at hall
    have hok := hall h hh
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact isFacet_of_dd_halfspace hinv hden_eq hdimP (by omega) hh_mem hok.1 hne_tv hok.2
  have hfacet_set : {F : Set (Fin d → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F} =
      (facets.map facetOf).toFinset := by
    ext F
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map, hEL]
    constructor
    · intro hF
      obtain ⟨h, hh, hFeq⟩ := isFacet_subset_tight_ineqs hdimP (by omega) hF
      refine ⟨h, List.mem_filter.mpr ⟨hh, decide_eq_true ?_⟩, hFeq.symm⟩
      by_contra hle1
      have hsub_len : (tightVerts d h verts).length ≤ 1 := by omega
      have hsub_tv : (polyOf d n ineqs).extremePoints ℝ ∩ F ⊆
          ddVertToReal d '' {v | v ∈ tightVerts d h verts} := by
        intro x ⟨hx_ext, hxF⟩
        obtain ⟨v, hv, rfl⟩ := hinv.2.1 hx_ext
        have hxt : ddHalfspaceAffine d h (ddVertToReal d v) = 0 := by
          rw [hFeq] at hxF; exact hxF.2
        refine ⟨v, ?_, rfl⟩
        change v ∈ tightVerts d h verts
        rw [tightVerts_def, List.mem_filter, beq_iff_eq]
        exact ⟨hv, (ddHalfspaceAffine_eq_zero_iff_natDot' h (hinv.1 v hv).1).mp hxt⟩
      have hsubsing_tv : (ddVertToReal d '' {v | v ∈ tightVerts d h verts}).Subsingleton := by
        intro x ⟨vx, hvx, hrx⟩ y ⟨vy, hvy, hry⟩
        cases htv : tightVerts d h verts with
        | nil => rw [htv] at hvx; cases hvx
        | cons v0 vs =>
          cases vs with
          | nil =>
            rw [Set.mem_ofPred_eq, htv, List.mem_singleton] at hvx hvy
            rw [← hrx, ← hry, hvx, hvy]
          | cons v1 vs' =>
            rw [htv, List.length_cons, List.length_cons] at hsub_len
            omega
      have hsubsing_ext : ((polyOf d n ineqs).extremePoints ℝ ∩ F).Subsingleton :=
        hsubsing_tv.anti hsub_tv
      have hFface : Convex.IsFace (polyOf d n ineqs) F := hF.isFace
      have hFhull : F = convexHull ℝ ((polyOf d n ineqs).extremePoints ℝ ∩ F) :=
        hFface.eq_convexHull_extremePoints (polyOf_isPolytope d n ineqs)
      have hsubsing_F : F.Subsingleton := by
        rw [hFhull]
        intro x hx y hy
        rcases hsubsing_ext.eq_empty_or_singleton with hem | ⟨p, hp⟩
        · rw [hem, convexHull_empty] at hx; cases hx
        · rw [hp, convexHull_singleton, Set.mem_singleton_iff] at hx hy; rw [hx, hy]
      have hdim0 : Convex.affineDim F = 0 :=
        (Convex.affineDim_eq_zero_iff_subsingleton (P := F)).mpr hsubsing_F
      have hdimF : Convex.affineDim F + 1 = Convex.affineDim (polyOf d n ineqs) :=
        (Convex.isFacet_iff.mp hF).2.2.2
      rw [hdim0, hdimP] at hdimF
      change 3 ≤ d at hd3
      omega
    · rintro ⟨h, hh, rfl⟩
      exact hall_facets h hh
  have hnodup_facets : (facets.map facetOf).Nodup := by
    have hnodup_map : ∀ (l : List DDHalfspace)
        (hsub : ∀ h ∈ l, h ∈ ddAllIneqs d ineqs),
        (l.map fun h ↦ tightMask d h verts).Nodup → (l.map facetOf).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons x xs ih =>
        intro hsub hxnd
        rw [List.map_cons, List.nodup_cons] at hxnd ⊢
        refine ⟨fun hmem ↦ ?_, ih (fun y hy ↦ hsub y (List.mem_cons_of_mem _ hy)) hxnd.2⟩
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hy_eq⟩ := hmem
        have hx_mask := (tightMask_eq_iff hinv (hsub x List.mem_cons_self)
          (hsub y (List.mem_cons_of_mem _ hy))).mpr hy_eq.symm
        exact hxnd.1 (List.mem_map.mpr ⟨y, hy, hx_mask.symm⟩)
    exact hnodup_map facets (fun _ h ↦ (List.mem_filter.mp h).1) hnodup
  have hf_card : {F : Set (Fin d → ℝ) | Convex.IsFacet (edgeLengthPolytope n) F}.ncard =
      facets.length := by
    rw [hfacet_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_facets,
      List.length_map]
  exact ⟨hext_EL, hv_card, hf_card⟩

end FacetCounting

section PaperFigures

/-- **Figure 3** (`\label{fig:CKNotation}`, `main.tex` lines 395–443):
For `n = 12` (`d = 6`) with `φ(1) = 6` (`idx 5`) and `φ(2) = 3` (`idx 2`), the associated
`g`-sequence begins `g_0 = 12, g_1 = 6, g_2 = 3`, and `C⟨{6, 3}⟩` has `3` connected components
of cardinality `4` each. -/
theorem figure3_circulant_12_example (φ : Equiv.Perm (Fin (12 / 2)))
    (h1 : φ ⟨0, by decide⟩ = ⟨5, by decide⟩) (h2 : φ ⟨1, by decide⟩ = ⟨2, by decide⟩) :
    gSeq 12 φ 0 = 12 ∧ gSeq 12 φ 1 = 6 ∧ gSeq 12 φ 2 = 3 ∧
      Nat.card (circulantLengthGraph 12 (prefixLengthSet 12 φ 2)).ConnectedComponent = 3 ∧
      ∀ C : (circulantLengthGraph 12 (prefixLengthSet 12 φ 2)).ConnectedComponent,
        C.supp.ncard = 4 := by
  have hg0 : gSeq 12 φ 0 = 12 := gSeq_zero 12 φ
  have hg1 : gSeq 12 φ 1 = 6 := by
    rw [gSeq_succ_of_lt φ (by decide : 0 < 12 / 2), h1, hg0]
    decide
  have hg2 : gSeq 12 φ 2 = 3 := by
    rw [gSeq_succ_of_lt φ (by decide : 1 < 12 / 2), h2, hg1]
    decide
  have hcomp :=
    card_connectedComponent_circulantLengthGraph_prefix (by decide : 1 ≤ 12) φ (k := 2)
  rw [hg2] at hcomp
  exact ⟨hg0, hg1, hg2, hcomp.1, fun C ↦ by simpa using hcomp.2 C⟩

/-- **Figure 6** (`\label{fig:BLGEx1}`, `main.tex` lines 770–882):
For `n = 32` (`d = 16`) with `φ(1) = 8` (`idx 7`), `φ(2) = 10` (`idx 9`), and `φ(3) = 7` (`idx 6`),
the associated `g`-sequence satisfies `g_0 = 32, g_1 = 8, g_2 = 2, g_3 = 1`, so
`blgStopIndex 32 φ = 3`, and the greedy BLG path uses `24` edges of length `8`, `6` edges of
length `10`, and `1` edge of length `7`. -/
theorem figure6_blg_32_example (φ : Equiv.Perm (Fin (32 / 2)))
    (h1 : φ ⟨0, by decide⟩ = ⟨7, by decide⟩) (h2 : φ ⟨1, by decide⟩ = ⟨9, by decide⟩)
    (h3 : φ ⟨2, by decide⟩ = ⟨6, by decide⟩) :
    gSeq 32 φ 0 = 32 ∧ gSeq 32 φ 1 = 8 ∧ gSeq 32 φ 2 = 2 ∧ gSeq 32 φ 3 = 1 ∧
      blgStopIndex 32 φ = 3 ∧
      blgEdgeVec 32 φ ⟨7, by decide⟩ = 24 ∧
      blgEdgeVec 32 φ ⟨9, by decide⟩ = 6 ∧
      blgEdgeVec 32 φ ⟨6, by decide⟩ = 1 := by
  have hg0 : gSeq 32 φ 0 = 32 := gSeq_zero 32 φ
  have hg1 : gSeq 32 φ 1 = 8 := by
    rw [gSeq_succ_of_lt φ (by decide : 0 < 32 / 2), h1, hg0]; decide
  have hg2 : gSeq 32 φ 2 = 2 := by
    rw [gSeq_succ_of_lt φ (by decide : 1 < 32 / 2), h2, hg1]; decide
  have hg3 : gSeq 32 φ 3 = 1 := by
    rw [gSeq_succ_of_lt φ (by decide : 2 < 32 / 2), h3, hg2]; decide
  have hstop : blgStopIndex 32 φ = 3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : blgStopIndex 32 φ ≤ 2 := by omega
      have h2eq1 : gSeq 32 φ 2 = 1 := gSeq_eq_one_of_blgStopIndex_le (by decide : 2 ≤ 32) φ h2le
      omega
    · have hg2_gt : 1 < gSeq 32 φ 3 := one_lt_gSeq_of_lt_blgStopIndex (by decide : 2 ≤ 32) φ hgt
      omega
  have he8 : blgEdgeVec 32 φ ⟨7, by decide⟩ = 24 := by
    rw [← h1, blgEdgeVec_apply_perm, hg0, hg1]
  have he10 : blgEdgeVec 32 φ ⟨9, by decide⟩ = 6 := by
    rw [← h2, blgEdgeVec_apply_perm, hg1, hg2]
  have he7 : blgEdgeVec 32 φ ⟨6, by decide⟩ = 1 := by
    rw [← h3, blgEdgeVec_apply_perm, hg2, hg3]
  exact ⟨hg0, hg1, hg2, hg3, hstop, he8, he10, he7⟩

end PaperFigures

end Papers.arxiv_2506_10758

