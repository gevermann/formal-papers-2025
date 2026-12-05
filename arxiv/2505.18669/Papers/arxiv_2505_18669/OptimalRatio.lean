module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18669.Basic
public import Papers.arxiv_2505_18669.PolytopeInvariants
public import PaperLib.Geometry.Convex.Polytope.Flags
public import PaperLib.Geometry.Euclidean.ReflectionGroup

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Exposed

/-!
# Optimal Ratio Formula and Separation Criteria for Regular Polytopes

Proof of the optimal ratio formula $r_{\mathrm{opt}} = \delta_\parallel / (\delta_\parallel + \ell)$
for full-dimensional regular polytopes, together with flag-extension reflection symmetry, edge
equilaterality, directional-width characterization of $\delta_\parallel$, global separation
criteria (closed-ball and hyperplane separation) lifting adjacent-edge non-overlap to global
`NoInteriorOverlap` and Open Set Condition / attractor properties, and a concrete 1D verification
on $[-1, 1] \subset \mathbb{R}$.

## Main declarations

- **Flag extension, edge reflection symmetry, and equilaterality**:
  `exists_gradedFlag_extending_isEdge`, `isRegularPolytope_affineReflection_mem`,
  `isRegularPolytope_exists_affineIsometryEquiv_edge`, `isRegularPolytope_equilateral`,
  `dist_eq_edgeLength_of_isRegularPolytope`.
- **Directional width characterization**:
  `deltaParallel_eq_directionalWidth_of_isRegularPolytope`, `sSup_inner_unit_edge_eq`,
  `sInf_inner_unit_edge_eq`, `exists_extremePoints_sub_eq_deltaParallel_smul_edge`.
- **Global separation criteria**:
  `disjoint_interior_gcgStep_of_subset_closedBall`, `disjoint_gcgStep_of_subset_closedBall_of_lt`,
  `disjoint_interior_gcgStep_of_hyperplane_separation`,
  `disjoint_gcgStep_of_hyperplane_separation_of_lt`.
- **Adjacent and global optimal-ratio characterizations**:
  `disjoint_interior_gcgStep_of_isEdge_ge`, `disjoint_gcgStep_of_isEdge_gt`,
  `gcgStep_touch_of_isEdge_optimalRatioFormula`,
  `gcgStep_gcgAttractor_touch_of_isEdge_optimalRatioFormula`,
  `exists_mem_inter_interior_gcgStep_of_lt`, `adjacentNoInteriorOverlap_iff_ge`,
  `adjacentRegionsTouch_iff_le`, `isAdjacentOptimalRatio_iff_eq_optimalRatioFormula`,
  `optimalRatioFormula_le_of_isOptimalRatio`,
  `isOptimalRatio_of_noInteriorOverlap_optimalRatioFormula`,
  `isOptimalRatio_iff_eq_of_noInteriorOverlap_optimalRatioFormula`,
  `satisfiesOSC_optimalRatioFormula_of_noInteriorOverlap`,
  `disjoint_interior_gcgAttractor_optimalRatioFormula`,
  `disjoint_interior_iterate_optimalRatioFormula`,
  `touch_iterate_of_isEdge_optimalRatioFormula`,
  `isOptimalRatio_optimalRatioFormula_of_ball_separation`.
- **1D verification**: `edgeLength_Icc_neg_one_one`, `deltaParallel_Icc_neg_one_one`,
  `optimalRatioFormula_Icc_neg_one_one`, `isOptimalRatio_Icc_neg_one_one`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (Definition 8, Cases 1–2,
Equation (2), and Section 4.1).
-/

public section

open Set TopologicalSpace Metric
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_18669

/-! ### 1. Flag extension, edge reflection symmetry, and equilaterality -/

section RegularSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isKFace_image_affineIsometryEquiv {P Q : Set E} (g : E ≃ᵃⁱ[ℝ] E)
    (hgP : g '' P = P) {i : ℕ} (hQ : Convex.IsKFace P i Q) : Convex.IsKFace P i (g '' Q) := by
  rw [Convex.isKFace_iff] at hQ ⊢
  refine ⟨?_, hQ.2.1.image _, ?_⟩
  · rw [← hgP, Convex.isFace_iff]
    exact (Convex.isFace_iff.mp hQ.1).image_continuousAffineEquiv g.toContinuousAffineEquiv
  · rw [Convex.affineDim_def]
    have hmap : vectorSpan ℝ (g '' Q) =
        (vectorSpan ℝ Q).map g.toAffineEquiv.linear.toLinearMap := by
      simpa [AffineEquiv.coe_toAffineMap, AffineEquiv.linear_toAffineMap, g.coe_toAffineEquiv] using
        (g.toAffineEquiv.toAffineMap.map_vectorSpan (s := Q)).symm
    have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = i := hQ.2.2
    rw [hmap, g.toAffineEquiv.linear.finrank_map_eq, hdimQ]

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_segment_eq_span_singleton {u v : E} :
    vectorSpan ℝ (segment ℝ u v) = ℝ ∙ (v - u) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a₁, b₁, -, -, hab₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, -, -, hab₂, rfl⟩ := hy
    have hdiff : (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) = (b₁ - b₂) • (v - u) := by
      rw [vsub_eq_sub, show a₁ = 1 - b₁ by linarith, show a₂ = 1 - b₂ by linarith]
      module
    change (a₁ • u + b₁ • v) -ᵥ (a₂ • u + b₂ • v) ∈ ℝ ∙ (v - u)
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)

private lemma isKFace_top_eq_self {P G : Set E} (hP : Convex.IsPolytope P)
    (hG : Convex.IsKFace P (Convex.affineDim P) G) : G = P := by
  by_contra hne
  have hlt := Convex.affineDim_lt_of_isFace_ne hP.convex hG.1 hG.2.1 hne
  have heq : Convex.affineDim G = Convex.affineDim P := hG.2.2
  omega

/-- Extending an edge `segment ℝ u v` (`u, v ∈ P.extremePoints ℝ`) of a full-dimensional polytope
`P` to two graded flags `F₁, F₂` that start at `{u}` and `{v}` respectively and agree from
dimension `1` up to `P`. -/
theorem exists_gradedFlag_extending_isEdge {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) (hdim : 1 ≤ Module.finrank ℝ E)
    {u v : E} (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    ∃ F₁ F₂ : Fin (Module.finrank ℝ E + 1) → Set E,
      Convex.IsGradedFlag P F₁ ∧ Convex.IsGradedFlag P F₂ ∧
      F₁ 0 = {u} ∧ F₂ 0 = {v} ∧
      F₁ 1 = segment ℝ u v ∧ F₂ 1 = segment ℝ u v ∧
      ∀ k : Fin (Module.finrank ℝ E + 1), 1 ≤ (k : ℕ) → F₁ k = F₂ k := by
  classical
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := hdim
  have hd : Convex.affineDim P = d := hfull.affineDim_eq
  let stepFace (k : ℕ) (Q : Set E) : Set E :=
    if h : k < d ∧ Convex.IsKFace P k Q then
      Classical.choose (Convex.exists_isKFace_succ_of_isKFace hP h.2 (hd ▸ h.1))
    else Q
  let tailChain : ℕ → Set E := Nat.rec (segment ℝ u v) fun m cur ↦ stepFace (m + 1) cur
  have htail_kface : ∀ m : ℕ, m + 1 ≤ d → Convex.IsKFace P (m + 1) (tailChain m) := by
    intro m
    induction m with
    | zero => intro _; exact Convex.isEdge_iff.mp hedge
    | succ m ih =>
      intro hm
      have hmlt : m + 1 < d := by omega
      have hKm := ih hmlt.le
      change Convex.IsKFace P (m + 1 + 1) (stepFace (m + 1) (tailChain m))
      dsimp only [stepFace]
      split_ifs with hcond
      · exact (Classical.choose_spec
          (Convex.exists_isKFace_succ_of_isKFace hP hcond.2 (hd ▸ hcond.1))).2
      · exact absurd ⟨hmlt, hKm⟩ hcond
  have htail_sub : ∀ m : ℕ, m + 1 < d → tailChain m ⊆ tailChain (m + 1) := by
    intro m hm
    have hKm := htail_kface m hm.le
    change tailChain m ⊆ stepFace (m + 1) (tailChain m)
    dsimp only [stepFace]
    split_ifs with hcond
    · exact (Classical.choose_spec
        (Convex.exists_isKFace_succ_of_isKFace hP hcond.2 (hd ▸ hcond.1))).1
    · exact absurd ⟨hm, hKm⟩ hcond
  have htail_top : tailChain (d - 1) = P := isKFace_top_eq_self hP <| by
    have h : Convex.IsKFace P (d - 1 + 1) (tailChain (d - 1)) := htail_kface (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega] at h
    nth_rw 1 [← hd] at h
    exact h
  let F₁ : Fin (d + 1) → Set E := fun i ↦ if i.val = 0 then {u} else tailChain (i.val - 1)
  let F₂ : Fin (d + 1) → Set E := fun i ↦ if i.val = 0 then {v} else tailChain (i.val - 1)
  have hF0 (w : E) (hw : w ∈ P.extremePoints ℝ) : Convex.IsKFace P 0 {w} :=
    Convex.isKFace_iff.mpr
      ⟨(hP.isFace_iff_isExtreme (convex_singleton w)).mpr (isExtreme_singleton.mpr hw),
        singleton_nonempty w, Convex.affineDim_singleton w⟩
  have hF_graded : ∀ (w : E), w ∈ P.extremePoints ℝ → w ∈ segment ℝ u v →
      Convex.IsGradedFlag P (fun i : Fin (d + 1) ↦
        if i.val = 0 then {w} else tailChain (i.val - 1)) := by
    intro w hw hwseg
    refine Convex.isGradedFlag_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · split_ifs with hi
      · rw [hi]; exact hF0 w hw
      · have hilt : i.val ≤ d := Nat.le_of_lt_succ i.isLt
        have h := htail_kface (i.val - 1) (by omega)
        rwa [show i.val - 1 + 1 = i.val by omega] at h
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ↓reduceIte]
      split_ifs with hi
      · rw [hi]; simpa [tailChain] using singleton_subset_iff.mpr hwseg
      · have hilt : i.val < d := i.isLt
        rw [show i.val = (i.val - 1) + 1 by omega]
        exact htail_sub (i.val - 1) (by omega)
    · split_ifs with hlast
      · exfalso; rw [Fin.val_last] at hlast; omega
      · rw [Fin.val_last, htail_top]
  have h1val : ((1 : Fin (d + 1)) : ℕ) = 1 :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd_pos)
  refine ⟨F₁, F₂, hF_graded u hu (left_mem_segment ℝ u v),
    hF_graded v hv (right_mem_segment ℝ u v), rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [F₁]; split_ifs with h0
    · exfalso; exact absurd (h0 ▸ h1val) (by omega)
    · change tailChain (((1 : Fin (d + 1)) : ℕ) - 1) = segment ℝ u v
      rw [h1val]; rfl
  · dsimp only [F₂]; split_ifs with h0
    · exfalso; exact absurd (h0 ▸ h1val) (by omega)
    · change tailChain (((1 : Fin (d + 1)) : ℕ) - 1) = segment ℝ u v
      rw [h1val]; rfl
  · intro k hk
    dsimp only [F₁, F₂]
    split_ifs with h0
    · exfalso; exact absurd h0 (by omega)
    · rfl

/-- In a full-dimensional regular polytope `P`, reflecting across the perpendicular bisector
hyperplane of any edge maps `P` onto itself. -/
theorem isRegularPolytope_affineReflection_mem {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) (hne : v - u ≠ 0) :
    EuclideanGeometry.affineReflection (midpoint ℝ u v) (v - u) hne '' P = P := by
  classical
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨F₁, F₂, hF₁, hF₂, hF₁0, hF₂0, hF₁1, hF₂1, hF_eq⟩ :=
    exists_gradedFlag_extending_isEdge hP.1 hfull hdim hu hv hedge
  let C₁ : Set (Set E) := insert ∅ (Set.range F₁)
  let C₂ : Set (Set E) := insert ∅ (Set.range F₂)
  have hC₁ : Convex.IsFlag P C₁ := hF₁.isFlag_insert_empty_range hP.1
  have hC₂ : Convex.IsFlag P C₂ := hF₂.isFlag_insert_empty_range hP.1
  obtain ⟨g, hgP, hgC⟩ := hP.2.2 C₁ C₂ hC₁ hC₂
  have hg_img : ∀ k : Fin (d + 1), g '' (F₁ k) = F₂ k := fun k ↦ by
    have hmem : g '' (F₁ k) ∈ C₂ := by
      rw [← hgC]
      exact mem_image_of_mem _ (mem_insert_of_mem ∅ ⟨k, rfl⟩)
    exact hC₂.eq_of_isKFace hP.1 hmem (mem_insert_of_mem ∅ ⟨k, rfl⟩)
      (isKFace_image_affineIsometryEquiv g hgP (hF₁.isKFace k)) (hF₂.isKFace k)
  have hgu : g u = v := by
    have h0 := hg_img 0
    rw [hF₁0, hF₂0, image_singleton, singleton_eq_singleton_iff] at h0
    exact h0
  have huv : u ≠ v := ne_of_isEdge_segment hedge
  have hgv : g v = u := by
    have h1 := hg_img 1
    rw [hF₁1, hF₂1] at h1
    have hext : g '' ({u, v} : Set E) = {u, v} := by
      rw [← extremePoints_segment_of_ne huv, ← g.coe_toAffineEquiv,
        extremePoints_image_affineEquiv g.toAffineEquiv, g.coe_toAffineEquiv, h1]
    have hu_in : u ∈ g '' ({u, v} : Set E) := hext.symm ▸ mem_insert u {v}
    rcases hu_in with ⟨w, rfl | rfl, hwu⟩
    · exfalso; exact huv (hwu.symm.trans hgu)
    · exact hwu
  let L : E ≃ₗᵢ[ℝ] E := g.linearIsometryEquiv
  let R : E ≃ₗᵢ[ℝ] E := EuclideanGeometry.hyperplaneReflection (v - u) hne
  have hL_map : ∀ k : Fin (d + 1),
      (vectorSpan ℝ (F₁ k)).map L.toLinearMap = vectorSpan ℝ (F₂ k) := fun k ↦ by
    have hmap := g.toAffineEquiv.toAffineMap.map_vectorSpan (s := F₁ k)
    rw [AffineEquiv.coe_toAffineMap, g.coe_toAffineEquiv, hg_img k,
      AffineEquiv.linear_toAffineMap] at hmap
    change (vectorSpan ℝ (F₁ k)).map g.linear.toLinearMap = vectorSpan ℝ (F₂ k)
    exact hmap
  have hL_sub : L (v - u) = -(v - u) := by
    change g.toAffineEquiv.toAffineMap.linear (v - u) = -(v - u)
    rw [← vsub_eq_sub, g.toAffineEquiv.toAffineMap.linear_apply_vsub]
    simp only [AffineEquiv.coe_toAffineMap, g.coe_toAffineEquiv, hgv, hgu, vsub_eq_sub]
    abel
  have hR_sub : R (v - u) = -(v - u) :=
    EuclideanGeometry.hyperplaneReflection_apply_self (v - u) hne
  have hLR_ind : ∀ j : ℕ, 1 ≤ j → ∀ hj : j ≤ d,
      ∀ x ∈ vectorSpan ℝ (F₁ ⟨j, by omega⟩), L x = R x := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro hj x hx
      have hk1 : (⟨1, by omega⟩ : Fin (d + 1)) = 1 :=
        Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      rw [hk1, hF₁1, vectorSpan_segment_eq_span_singleton, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul, map_smul, hL_sub, hR_sub]
    | @succ j hj1 ih =>
      intro hj
      let kFin : Fin (d + 1) := ⟨j, by omega⟩
      let kSucc : Fin (d + 1) := ⟨j + 1, by omega⟩
      have ihk := ih (by omega)
      let Fk : Set E := F₁ kFin
      let Fk1 : Set E := F₁ kSucc
      let Wk : Submodule ℝ E := vectorSpan ℝ Fk
      let Wk1 : Submodule ℝ E := vectorSpan ℝ Fk1
      have hFk_sub : Fk ⊆ Fk1 := hF₁.monotone (Fin.mk_le_mk.mpr (by omega))
      have hWk_le : Wk ≤ Wk1 := vectorSpan_mono ℝ hFk_sub
      have hFk_face : Convex.IsFace Fk1 Fk :=
        Convex.isFace_iff.mpr ((Convex.isFace_iff.mp (hF₁.isFace kFin)).mono
          (hF₁.isFace kSucc).subset hFk_sub)
      have hFk_ne : Fk ≠ Fk1 := fun heq ↦ by
        have hdimk : Convex.affineDim Fk = j := hF₁.affineDim_eq kFin
        have hdimk1 : Convex.affineDim Fk1 = j + 1 := hF₁.affineDim_eq kSucc
        rw [heq] at hdimk
        omega
      obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hFk_face) (hF₁.nonempty kFin)
      obtain ⟨x₀, hx₀Fk⟩ := hF₁.nonempty kFin
      change x₀ ∈ Fk at hx₀Fk
      obtain ⟨y, hyFk1, hynotFk⟩ := Set.nonempty_of_ssubset (hFk_sub.ssubset_of_ne hFk_ne)
      have hx₀_pair : x₀ ∈ Fk1 ∧ ∀ z ∈ Fk1, l z ≤ l x₀ := by rwa [hl] at hx₀Fk
      have hly_lt : l y < l x₀ := by
        refine lt_of_not_ge fun hge ↦ hynotFk ?_
        rw [hl]
        exact ⟨hyFk1, fun z hz ↦ (hx₀_pair.2 z hz).trans hge⟩
      have hWk_ker : Wk ≤ LinearMap.ker l.toLinearMap := by
        dsimp only [Wk]
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        change l (a - b) = 0
        rw [map_sub]
        have ha_pair : a ∈ Fk1 ∧ ∀ z ∈ Fk1, l z ≤ l a := by rwa [hl] at ha
        have hb_pair : b ∈ Fk1 ∧ ∀ z ∈ Fk1, l z ≤ l b := by rwa [hl] at hb
        exact sub_eq_zero.mpr (le_antisymm (hb_pair.2 a ha_pair.1) (ha_pair.2 b hb_pair.1))
      let p : E := Wk.starProjection (y - x₀)
      let q : E := (y - x₀) - p
      have hpWk : p ∈ Wk := Wk.starProjection_apply_mem (y - x₀)
      have hqOrth : q ∈ Wkᗮ := Wk.sub_starProjection_mem_orthogonal (y - x₀)
      have hyx₀_Wk1 : y - x₀ ∈ Wk1 :=
        vsub_mem_vectorSpan ℝ hyFk1 (hFk_sub hx₀Fk)
      have hqWk1 : q ∈ Wk1 := Wk1.sub_mem hyx₀_Wk1 (hWk_le hpWk)
      let K : Submodule ℝ E := Wkᗮ ⊓ Wk1
      have hqK : q ∈ K := ⟨hqOrth, hqWk1⟩
      have hlq_neg : l q < 0 := by
        have hlp : l p = 0 := hWk_ker hpWk
        have hlsub : l (y - x₀) = l y - l x₀ := map_sub l y x₀
        change l ((y - x₀) - p) < 0
        rw [map_sub, hlp, sub_zero, hlsub]
        linarith
      have hq0 : q ≠ 0 := fun hq ↦ by rw [hq, map_zero] at hlq_neg; exact lt_irrefl 0 hlq_neg
      have hsup : Wk ⊔ K = Wk1 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hWk_le
      have hinf : Wk ⊓ K = ⊥ :=
        le_bot_iff.mp ((inf_le_inf_left Wk inf_le_left).trans Wk.isCompl_orthogonal.inf_eq_bot.le)
      have hK_dim : Module.finrank ℝ K = 1 := by
        have hrank := Submodule.finrank_sup_add_finrank_inf_eq Wk K
        rw [hsup, hinf, finrank_bot, add_zero] at hrank
        have hd1 : Module.finrank ℝ Wk = j := by
          simpa [Wk, Convex.affineDim_def, kFin] using hF₁.affineDim_eq kFin
        have hd2 : Module.finrank ℝ Wk1 = j + 1 := by
          simpa [Wk1, Convex.affineDim_def, kSucc] using hF₁.affineDim_eq kSucc
        omega
      have hK_span : ℝ ∙ q = K :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hqK))
          (by rw [finrank_span_singleton hq0, hK_dim])
      have hL_Wk : Wk.map L.toLinearMap = Wk := by
        have h := hL_map kFin
        rw [← hF_eq kFin (by simp [kFin]; omega)] at h
        exact h
      have hL_Wk1 : Wk1.map L.toLinearMap = Wk1 := by
        have h := hL_map kSucc
        rw [← hF_eq kSucc (by simp [kSucc])] at h
        exact h
      have hL_mem_Wk : ∀ w ∈ Wk, L w ∈ Wk := fun w hw ↦
        hL_Wk ▸ Submodule.mem_map_of_mem hw
      have hLsymm_mem_Wk : ∀ w ∈ Wk, L.symm w ∈ Wk := fun w hw ↦ by
        rw [← hL_Wk] at hw
        obtain ⟨w', hw', hww'⟩ := Submodule.mem_map.mp hw
        change L w' = w at hww'
        rwa [← hww', L.symm_apply_apply]
      have hLq_mem_K : L q ∈ K := by
        refine ⟨fun w hw ↦ ?_, hL_Wk1 ▸ Submodule.mem_map_of_mem hqWk1⟩
        have hsymm : ⟪w, L q⟫ = ⟪L.symm w, q⟫ := by
          rw [← L.inner_map_map (L.symm w) q, L.apply_symm_apply]
        rw [hsymm]
        exact hqOrth (L.symm w) (hLsymm_mem_Wk w hw)
      rw [← hK_span, Submodule.mem_span_singleton] at hLq_mem_K
      obtain ⟨c, hc⟩ := hLq_mem_K
      have hc_abs : |c| = 1 := by
        have hnorm : ‖c • q‖ = ‖q‖ := by rw [hc, L.norm_map]
        rw [norm_smul, Real.norm_eq_abs] at hnorm
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hq0) (by simpa using hnorm)
      have hc_one : c = 1 := by
        have hgx₀ : g x₀ ∈ Fk := by
          have h := hg_img kFin
          rw [← hF_eq kFin (by simp [kFin]; omega)] at h
          change g x₀ ∈ F₁ kFin
          rw [← h]
          exact mem_image_of_mem g hx₀Fk
        have hgy : g y ∈ Fk1 := by
          have h := hg_img kSucc
          rw [← hF_eq kSucc (by simp [kSucc])] at h
          change g y ∈ F₁ kSucc
          rw [← h]
          exact mem_image_of_mem g hyFk1
        have hgx₀_pair : g x₀ ∈ Fk1 ∧ ∀ z ∈ Fk1, l z ≤ l (g x₀) := by rwa [hl] at hgx₀
        have hle0 : l (g y - g x₀) ≤ 0 := by
          rw [map_sub]
          linarith [hgx₀_pair.2 (g y) hgy]
        have hdiff : g y - g x₀ = L p + c • q := by
          rw [hc, ← map_add, show p + q = y - x₀ by dsimp [q]; abel, ← vsub_eq_sub]
          change g.toAffineMap y -ᵥ g.toAffineMap x₀ = g.toAffineMap.linear (y -ᵥ x₀)
          exact (g.toAffineMap.linear_apply_vsub y x₀).symm
        have hlp0 : l (L p) = 0 := hWk_ker (hL_mem_Wk p hpWk)
        rw [hdiff, map_add, map_smul, smul_eq_mul, hlp0, zero_add] at hle0
        rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
        · rfl
        · linarith
      have hLq : L q = q := by rw [← hc, hc_one, one_smul]
      have hvu_Wk : v - u ∈ Wk := by
        have hk1_le : (⟨1, by omega⟩ : Fin (d + 1)) ≤ kFin := Fin.mk_le_mk.mpr hj1
        have hsub1 : F₁ ⟨1, by omega⟩ ⊆ Fk := hF₁.monotone hk1_le
        have hk1_eq : (⟨1, by omega⟩ : Fin (d + 1)) = 1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
        have hvu1 : v - u ∈ vectorSpan ℝ (F₁ ⟨1, by omega⟩) := by
          rw [hk1_eq, hF₁1, vectorSpan_segment_eq_span_singleton]
          exact Submodule.subset_span (mem_singleton _)
        exact vectorSpan_mono ℝ hsub1 hvu1
      have hRq : R q = q :=
        EuclideanGeometry.hyperplaneReflection_apply_of_inner_eq_zero hne (hqOrth (v - u) hvu_Wk)
      intro x hx
      change x ∈ Wk1 at hx
      rw [← hsup, ← hK_span, Submodule.mem_sup] at hx
      obtain ⟨w, hw, z, hz, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [map_add, map_add, map_smul, map_smul, ihk w hw, hLq, hRq]
  have hL_eq_R : ∀ x : E, L x = R x := fun x ↦ by
    have hlast : F₁ (Fin.last d) = P := hF₁.last_eq
    have htop : vectorSpan ℝ P = ⊤ := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top]
    have hx : x ∈ vectorSpan ℝ (F₁ ⟨d, by omega⟩) := by
      have : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
      rw [this, hlast, htop]; exact Submodule.mem_top
    exact hLR_ind d hdim le_rfl x hx
  have hgm : g (midpoint ℝ u v) = midpoint ℝ u v := by
    change g.toAffineEquiv (midpoint ℝ u v) = midpoint ℝ u v
    rw [g.toAffineEquiv.map_midpoint, AffineIsometryEquiv.coe_toAffineEquiv, hgu, hgv,
      midpoint_comm v u]
  have hg_eq :
      ∀ x : E, g x = EuclideanGeometry.affineReflection (midpoint ℝ u v) (v - u) hne x := by
    intro x
    rw [EuclideanGeometry.affineReflection_apply]
    have hlin : g x - midpoint ℝ u v = L (x - midpoint ℝ u v) := by
      nth_rw 1 [← hgm]
      rw [← vsub_eq_sub, ← vsub_eq_sub]
      change g.toAffineEquiv x -ᵥ g.toAffineEquiv (midpoint ℝ u v) =
        g.toAffineEquiv.linear (x -ᵥ midpoint ℝ u v)
      exact (g.toAffineEquiv.toAffineMap.linear_apply_vsub x (midpoint ℝ u v)).symm
    rw [← hL_eq_R (x - midpoint ℝ u v), ← hlin, add_sub_cancel]
  calc EuclideanGeometry.affineReflection (midpoint ℝ u v) (v - u) hne '' P
      = g '' P := image_congr fun x _ ↦ (hg_eq x).symm
    _ = P := hgP

/-- Any two edges of a full-dimensional regular polytope are related by an ambient affine isometry
preserving the polytope. -/
theorem isRegularPolytope_exists_affineIsometryEquiv_edge {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u₁ v₁ u₂ v₂ : E}
    (hu₁ : u₁ ∈ P.extremePoints ℝ) (hv₁ : v₁ ∈ P.extremePoints ℝ)
    (hedge₁ : Convex.IsEdge P (segment ℝ u₁ v₁))
    (hu₂ : u₂ ∈ P.extremePoints ℝ) (hv₂ : v₂ ∈ P.extremePoints ℝ)
    (hedge₂ : Convex.IsEdge P (segment ℝ u₂ v₂)) :
    ∃ g : E ≃ᵃⁱ[ℝ] E, g '' P = P ∧ g u₁ = u₂ ∧ g v₁ = v₂ := by
  obtain ⟨F₁, -, hF₁, -, hF₁0, -, hF₁1, -, -⟩ :=
    exists_gradedFlag_extending_isEdge hP.1 hfull hdim hu₁ hv₁ hedge₁
  obtain ⟨F₂, -, hF₂, -, hF₂0, -, hF₂1, -, -⟩ :=
    exists_gradedFlag_extending_isEdge hP.1 hfull hdim hu₂ hv₂ hedge₂
  let C₁ : Set (Set E) := insert ∅ (Set.range F₁)
  let C₂ : Set (Set E) := insert ∅ (Set.range F₂)
  have hC₁ : Convex.IsFlag P C₁ := hF₁.isFlag_insert_empty_range hP.1
  have hC₂ : Convex.IsFlag P C₂ := hF₂.isFlag_insert_empty_range hP.1
  obtain ⟨g, hgP, hgC⟩ := hP.2.2 C₁ C₂ hC₁ hC₂
  have hg_img : ∀ k : Fin (Module.finrank ℝ E + 1), g '' (F₁ k) = F₂ k := fun k ↦ by
    have hmem : g '' (F₁ k) ∈ C₂ := by
      rw [← hgC]; exact mem_image_of_mem _ (mem_insert_of_mem ∅ ⟨k, rfl⟩)
    exact hC₂.eq_of_isKFace hP.1 hmem (mem_insert_of_mem ∅ ⟨k, rfl⟩)
      (isKFace_image_affineIsometryEquiv g hgP (hF₁.isKFace k)) (hF₂.isKFace k)
  have hgu : g u₁ = u₂ := by
    have h0 := hg_img 0
    rw [hF₁0, hF₂0, image_singleton, singleton_eq_singleton_iff] at h0
    exact h0
  have huv₂ : u₂ ≠ v₂ := ne_of_isEdge_segment hedge₂
  have hgv : g v₁ = v₂ := by
    have h1 := hg_img 1
    rw [hF₁1, hF₂1] at h1
    have hext : g '' ({u₁, v₁} : Set E) = {u₂, v₂} := by
      rw [← extremePoints_segment_of_ne (ne_of_isEdge_segment hedge₁),
        ← g.coe_toAffineEquiv, extremePoints_image_affineEquiv g.toAffineEquiv,
        g.coe_toAffineEquiv, h1, extremePoints_segment_of_ne huv₂]
    have hv_in : v₂ ∈ g '' ({u₁, v₁} : Set E) := hext.symm ▸ mem_insert_of_mem u₂ (mem_singleton v₂)
    rcases hv_in with ⟨w, rfl | rfl, hwv⟩
    · exfalso; exact huv₂ (hgu.symm.trans hwv)
    · exact hwv
  exact ⟨g, hgP, hgu, hgv⟩

/-- Every full-dimensional regular polytope is equilateral: all edge difference vectors have norm
equal to `edgeLength P`. -/
theorem isRegularPolytope_equilateral {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∀ x ∈ edgeDiffVectors P, ‖x‖ = edgeLength P := by
  have heq : ∀ y ∈ edgeDiffVectors P, ∀ z ∈ edgeDiffVectors P, ‖y‖ = ‖z‖ := by
    rintro _ ⟨u₁, hu₁, v₁, hv₁, -, hedge₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, -, hedge₂, rfl⟩
    obtain ⟨g, -, hgu, hgv⟩ := isRegularPolytope_exists_affineIsometryEquiv_edge hP hfull hdim
      hu₁ hv₁ hedge₁ hu₂ hv₂ hedge₂
    rw [← hgu, ← hgv, ← vsub_eq_sub, ← vsub_eq_sub]
    change ‖u₁ -ᵥ v₁‖ = ‖g.toAffineEquiv.toAffineMap u₁ -ᵥ g.toAffineEquiv.toAffineMap v₁‖
    rw [← g.toAffineEquiv.toAffineMap.linear_apply_vsub]
    exact (g.linearIsometryEquiv.norm_map (u₁ -ᵥ v₁)).symm
  exact fun x hx ↦ (edgeLength_eq_norm_of_equilateral heq hx).symm

/-- Every edge of a full-dimensional regular polytope has Euclidean length `edgeLength P`. -/
theorem dist_eq_edgeLength_of_isRegularPolytope {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) : dist u v = edgeLength P := by
  rw [dist_eq_norm]
  exact isRegularPolytope_equilateral hP hfull hdim (u - v)
    ⟨u, hu, v, hv, ne_of_isEdge_segment hedge, hedge, rfl⟩

end RegularSymmetry

/-! ### 2. Directional width, axis-alignment, and hyperplane/ball separation -/

section DirectionalAndSeparation

section GeneralSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Closed-ball separation criterion (disjoint interiors)**: if `P ⊆ Metric.closedBall c R`,
`r ∈ (0, 1)`, `u ≠ v`, and `(1 - r) * (2 * R) ≤ r * dist u v`, then `gcgStep r u '' P` and
`gcgStep r v '' P` have disjoint topological interiors. -/
theorem disjoint_interior_gcgStep_of_subset_closedBall {P : Set E} {c : E} {R r : ℝ}
    (hPR : P ⊆ Metric.closedBall c R) (hr : r ∈ Ioo (0 : ℝ) 1) {u v : E} (huv : u ≠ v)
    (hsep : (1 - r) * (2 * R) ≤ r * dist u v) :
    Disjoint (interior (gcgStep r u '' P)) (interior (gcgStep r v '' P)) := by
  have : Nontrivial E := ⟨⟨u, v, huv⟩⟩
  rw [gcgStep_image_interior hr.2.ne, gcgStep_image_interior hr.2.ne, Set.disjoint_left]
  rintro z ⟨x, hxint, hzx⟩ ⟨y, hyint, hzy⟩
  have hxball : x ∈ Metric.ball c R := (interior_closedBall' c R) ▸ interior_mono hPR hxint
  have hyball : y ∈ Metric.ball c R := (interior_closedBall' c R) ▸ interior_mono hPR hyint
  have hdist_xy : dist y x < 2 * R := by
    calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
      _ = dist y c + dist x c := by rw [dist_comm c x]
      _ < R + R := add_lt_add hyball hxball
      _ = 2 * R := by ring
  have hvec : r • (u - v) = (1 - r) • (y - x) := by
    have heq : (1 - r) • x + r • u = (1 - r) • y + r • v := hzx.trans hzy.symm
    calc r • (u - v) = ((1 - r) • x + r • u) - (1 - r) • x - r • v := by module
      _ = ((1 - r) • y + r • v) - (1 - r) • x - r • v := by rw [heq]
      _ = (1 - r) • (y - x) := by module
  have hnorm : r * dist u v = (1 - r) * dist y x := by
    have hn := congrArg norm hvec
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le,
      Real.norm_of_nonneg (sub_pos.mpr hr.2).le, ← dist_eq_norm, ← dist_eq_norm] at hn
    exact hn
  have hlt : (1 - r) * dist y x < (1 - r) * (2 * R) :=
    mul_lt_mul_of_pos_left hdist_xy (sub_pos.mpr hr.2)
  linarith

/-- **Closed-ball strict separation**: if `P ⊆ Metric.closedBall c R`, `r ∈ (0, 1)`, and
`(1 - r) * (2 * R) < r * dist u v`, then `gcgStep r u '' P` and `gcgStep r v '' P` are
disjoint. -/
theorem disjoint_gcgStep_of_subset_closedBall_of_lt {P : Set E} {c : E} {R r : ℝ}
    (hPR : P ⊆ Metric.closedBall c R) (hr : r ∈ Ioo (0 : ℝ) 1) {u v : E}
    (hsep : (1 - r) * (2 * R) < r * dist u v) :
    Disjoint (gcgStep r u '' P) (gcgStep r v '' P) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hxP, hzx⟩ ⟨y, hyP, hzy⟩
  have hxball : x ∈ Metric.closedBall c R := hPR hxP
  have hyball : y ∈ Metric.closedBall c R := hPR hyP
  have hdist_xy : dist y x ≤ 2 * R := by
    calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
      _ = dist y c + dist x c := by rw [dist_comm c x]
      _ ≤ R + R := add_le_add hyball hxball
      _ = 2 * R := by ring
  have hvec : r • (u - v) = (1 - r) • (y - x) := by
    have heq : (1 - r) • x + r • u = (1 - r) • y + r • v := hzx.trans hzy.symm
    calc r • (u - v) = ((1 - r) • x + r • u) - (1 - r) • x - r • v := by module
      _ = ((1 - r) • y + r • v) - (1 - r) • x - r • v := by rw [heq]
      _ = (1 - r) • (y - x) := by module
  have hnorm : r * dist u v = (1 - r) * dist y x := by
    have hn := congrArg norm hvec
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le,
      Real.norm_of_nonneg (sub_pos.mpr hr.2).le, ← dist_eq_norm, ← dist_eq_norm] at hn
    exact hn
  have hle : (1 - r) * dist y x ≤ (1 - r) * (2 * R) :=
    mul_le_mul_of_nonneg_left hdist_xy (sub_pos.mpr hr.2).le
  linarith

/-- **Hyperplane separation criterion (disjoint interiors)**: if `f : E →L[ℝ] ℝ` is nonzero with
`m ≤ f x ≤ M` for all `x ∈ P`, `r ∈ (0, 1)`, and `(1 - r) * (M - m) ≤ r * (f v - f u)`, then
`gcgStep r u '' P` and `gcgStep r v '' P` have disjoint topological interiors. -/
theorem disjoint_interior_gcgStep_of_hyperplane_separation {P : Set E}
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) {m M r : ℝ}
    (hm : ∀ x ∈ P, m ≤ f x) (hM : ∀ x ∈ P, f x ≤ M) (hr : r ∈ Ioo (0 : ℝ) 1)
    {u v : E} (hsep : (1 - r) * (M - m) ≤ r * (f v - f u)) :
    Disjoint (interior (gcgStep r u '' P)) (interior (gcgStep r v '' P)) := by
  have hint_lt : ∀ x ∈ interior P, f x < M := fun x hx ↦ by
    have hsub : P ⊆ f.supportingHalfspace M := fun z hz ↦ hM z hz
    have hx' : x ∈ interior (f.supportingHalfspace M) := interior_mono hsub hx
    rwa [f.interior_supportingHalfspace hf M] at hx'
  have hint_gt : ∀ x ∈ interior P, m < f x := fun x hx ↦ by
    have hsub : P ⊆ (-f).supportingHalfspace (-m) := fun z hz ↦ by
      change (-f) z ≤ -m; simp only [neg_apply]; linarith [hm z hz]
    have hx' : x ∈ interior ((-f).supportingHalfspace (-m)) := interior_mono hsub hx
    rw [(-f).interior_supportingHalfspace (neg_ne_zero.mpr hf) (-m)] at hx'
    change -f x < -m at hx'
    linarith
  rw [gcgStep_image_interior hr.2.ne, gcgStep_image_interior hr.2.ne, Set.disjoint_left]
  rintro p ⟨x, hxint, hpx⟩ ⟨y, hyint, hpy⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hfp₁ : f p < (1 - r) * M + r * f u := by
    rw [← hpx, gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (hint_lt x hxint) h1r]
  have hfp₂ : (1 - r) * m + r * f v < f p := by
    rw [← hpy, gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (hint_gt y hyint) h1r]
  linarith

/-- **Hyperplane strict separation**: if `f : E →L[ℝ] ℝ` satisfies `m ≤ f x ≤ M` for all
`x ∈ P`, `r ∈ (0, 1)`, and `(1 - r) * (M - m) < r * (f v - f u)`, then `gcgStep r u '' P` and
`gcgStep r v '' P` are disjoint. -/
theorem disjoint_gcgStep_of_hyperplane_separation_of_lt {P : Set E}
    (f : E →L[ℝ] ℝ) {m M r : ℝ} (hm : ∀ x ∈ P, m ≤ f x) (hM : ∀ x ∈ P, f x ≤ M)
    (hr : r ∈ Ioo (0 : ℝ) 1) {u v : E} (hsep : (1 - r) * (M - m) < r * (f v - f u)) :
    Disjoint (gcgStep r u '' P) (gcgStep r v '' P) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hxP, hpx⟩ ⟨y, hyP, hpy⟩
  have h1r : 0 ≤ 1 - r := (sub_pos.mpr hr.2).le
  have hfp₁ : f p ≤ (1 - r) * M + r * f u := by
    rw [← hpx, gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hM x hxP) h1r]
  have hfp₂ : (1 - r) * m + r * f v ≤ f p := by
    rw [← hpy, gcgStep_apply, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hm y hyP) h1r]
  linarith

end GeneralSeparation

section DirectionalWidthRegular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private noncomputable def affineReflectionAffineEquiv (m d : E) (hd : d ≠ 0) : E ≃ᵃ[ℝ] E where
  toFun := EuclideanGeometry.affineReflection m d hd
  invFun := EuclideanGeometry.affineReflection m d hd
  left_inv x := by
    rw [EuclideanGeometry.affineReflection_apply, EuclideanGeometry.affineReflection_apply,
      add_sub_cancel_left, EuclideanGeometry.hyperplaneReflection_involutive, add_sub_cancel]
  right_inv x := by
    rw [EuclideanGeometry.affineReflection_apply, EuclideanGeometry.affineReflection_apply,
      add_sub_cancel_left, EuclideanGeometry.hyperplaneReflection_involutive, add_sub_cancel]
  linear := (EuclideanGeometry.hyperplaneReflection d hd).toLinearEquiv
  map_vadd' x v := by
    simp only [Equiv.coe_fn_mk, vadd_eq_add, LinearIsometryEquiv.coe_toLinearEquiv,
      EuclideanGeometry.affineReflection_apply]
    rw [show v + x - m = v + (x - m) by abel, map_add]
    abel

omit [FiniteDimensional ℝ E] in
private lemma inner_hyperplaneReflection_self_dir (d : E) (hd : d ≠ 0) (y : E) :
    ⟪EuclideanGeometry.hyperplaneReflection d hd y, d⟫ = -⟪y, d⟫ := by
  have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [EuclideanGeometry.hyperplaneReflection_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm d y]
  field_simp [hnorm]
  ring

omit [FiniteDimensional ℝ E] in
private lemma inner_affineReflection_unit (m d : E) (hd : d ≠ 0) (x : E) :
    ⟪EuclideanGeometry.affineReflection m d hd x, ‖d‖⁻¹ • d⟫ =
      2 * ⟪m, ‖d‖⁻¹ • d⟫ - ⟪x, ‖d‖⁻¹ • d⟫ := by
  rw [EuclideanGeometry.affineReflection_apply, inner_add_left]
  have h1 : ⟪EuclideanGeometry.hyperplaneReflection d hd (x - m), ‖d‖⁻¹ • d⟫ =
      -(⟪x, ‖d‖⁻¹ • d⟫ - ⟪m, ‖d‖⁻¹ • d⟫) := by
    rw [real_inner_smul_right, inner_hyperplaneReflection_self_dir d hd (x - m),
      inner_sub_left, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [h1]
  ring

private lemma sInf_inner_unit_edge_eq_directionalWidth {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    let e := ‖v - u‖⁻¹ • (v - u)
    sSup ((fun x : E ↦ ⟪x, e⟫) '' P) = ⟪midpoint ℝ u v, e⟫ + directionalWidth P (v - u) / 2 ∧
    sInf ((fun x : E ↦ ⟪x, e⟫) '' P) = ⟪midpoint ℝ u v, e⟫ - directionalWidth P (v - u) / 2 := by
  intro e
  have huv : u ≠ v := ne_of_isEdge_segment hedge
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let m : E := midpoint ℝ u v
  let g := EuclideanGeometry.affineReflection m (v - u) hne
  have hgP : g '' P = P := isRegularPolytope_affineReflection_mem hP hfull hdim hu hv hedge hne
  let S : Set ℝ := (fun x : E ↦ ⟪x, e⟫) '' P
  have hS_comp : IsCompact S := hP.1.isCompact.image (continuous_id.inner continuous_const)
  have hS_ne : S.Nonempty := hP.2.1.image _
  have hS_symm : S = (fun t : ℝ ↦ 2 * ⟪m, e⟫ - t) '' S := by
    ext t; simp only [S, mem_image]; constructor
    · rintro ⟨x, hxP, rfl⟩
      have hxg : g.symm x ∈ P := by
        rw [← hgP] at hxP; rcases hxP with ⟨y, hyP, hyx⟩
        simpa [← hyx] using hyP
      refine ⟨⟪g.symm x, e⟫, ⟨g.symm x, hxg, rfl⟩, ?_⟩
      have hgx : g (g.symm x) = x := g.apply_symm_apply x
      have hin := inner_affineReflection_unit m (v - u) hne (g.symm x)
      change ⟪g (g.symm x), e⟫ = 2 * ⟪m, e⟫ - ⟪g.symm x, e⟫ at hin
      rw [hgx] at hin; linarith
    · rintro ⟨_, ⟨x, hxP, rfl⟩, rfl⟩
      refine ⟨g x, hgP ▸ mem_image_of_mem g hxP, ?_⟩
      exact inner_affineReflection_unit m (v - u) hne x
  have hInf_eq : sInf S = 2 * ⟪m, e⟫ - sSup S := by
    have hmap : S = (fun t : ℝ ↦ 2 * ⟪m, e⟫ + (-t)) '' S := by simpa [sub_eq_add_neg] using hS_symm
    have hneg_ne : (-S).Nonempty := hS_ne.neg
    have hneg_bdd : BddAbove (-S) := by
      obtain ⟨b, hb⟩ := hS_comp.bddBelow
      exact ⟨-b, fun t ht ↦ le_neg.mpr (hb ht)⟩
    have himg : (fun t : ℝ ↦ 2 * ⟪m, e⟫ + (-t)) '' S = (fun t : ℝ ↦ t + 2 * ⟪m, e⟫) '' (-S) := by
      ext r; simp only [mem_image, mem_neg]
      exact ⟨fun ⟨a, ha, haeq⟩ ↦ ⟨-a, by simpa using ha, by linarith⟩,
        fun ⟨a, ha, haeq⟩ ↦ ⟨-a, by simpa using ha, by linarith⟩⟩
    have hsSup_add : sSup ((fun t : ℝ ↦ t + 2 * ⟪m, e⟫) '' (-S)) = sSup (-S) + 2 * ⟪m, e⟫ := by
      obtain ⟨M, hM⟩ := hneg_bdd
      have hbdd' : BddAbove ((fun t : ℝ ↦ t + 2 * ⟪m, e⟫) '' (-S)) :=
        ⟨M + 2 * ⟪m, e⟫, by rintro _ ⟨t, ht, rfl⟩; exact add_le_add_left (hM ht) _⟩
      refine le_antisymm (csSup_le (hneg_ne.image _)
        (by rintro _ ⟨t, ht, rfl⟩; exact add_le_add_left (le_csSup ⟨M, hM⟩ ht) _)) ?_
      rw [← le_sub_iff_add_le]
      exact csSup_le hneg_ne fun t ht ↦ le_sub_iff_add_le.mpr (le_csSup hbdd' ⟨t, ht, rfl⟩)
    have h1 := congrArg sSup (hmap.trans himg)
    rw [hsSup_add, Real.sSup_neg] at h1
    linarith
  have hw : directionalWidth P (v - u) = sSup S - sInf S := rfl
  exact ⟨by linarith, by linarith⟩

/-- For any edge `segment ℝ u v` of a full-dimensional regular polytope `P`, the parallel diameter
`deltaParallel P` equals the directional width `directionalWidth P (v - u)`. -/
theorem deltaParallel_eq_directionalWidth_of_isRegularPolytope {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    deltaParallel P = directionalWidth P (v - u) := by
  have huv : u ≠ v := ne_of_isEdge_segment hedge
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let e : E := ‖v - u‖⁻¹ • (v - u)
  let m : E := midpoint ℝ u v
  let g := EuclideanGeometry.affineReflection m (v - u) hne
  have hgP : g '' P = P := isRegularPolytope_affineReflection_mem hP hfull hdim hu hv hedge hne
  obtain ⟨hSup_w, hInf_w⟩ := sInf_inner_unit_edge_eq_directionalWidth hP hfull hdim hu hv hedge
  have hPext_ne : (P.extremePoints ℝ).Nonempty :=
    extremePoints_nonempty_of_isPolytope_nonempty hP.1 hP.2.1
  obtain ⟨p₁, hp₁_ext, hp₁_max⟩ := hP.1.extremePoints_finite.isCompact.exists_isMaxOn hPext_ne
    ((continuous_id.inner continuous_const : Continuous fun x : E ↦ ⟪x, e⟫).continuousOn)
  have hp₁_sup : ⟪p₁, e⟫ = sSup ((fun x : E ↦ ⟪x, e⟫) '' P) := by
    rw [sSup_inner_image_eq_extremePoints hP.1]
    exact le_antisymm
      (le_csSup ((hP.1.extremePoints_finite.image _).bddAbove) ⟨p₁, hp₁_ext, rfl⟩)
      (csSup_le (hPext_ne.image _) fun _ ⟨y, hy, hyr⟩ ↦ hyr ▸ hp₁_max hy)
  let p₂ : E := g p₁
  have hp₂_ext : p₂ ∈ P.extremePoints ℝ := by
    have : g '' P.extremePoints ℝ = P.extremePoints ℝ := by
      let gAff := affineReflectionAffineEquiv m (v - u) hne
      have hcoe : (gAff : E → E) = g := rfl
      rw [← hcoe, extremePoints_image_affineEquiv gAff, hcoe, hgP]
    exact this ▸ mem_image_of_mem g hp₁_ext
  have hw_pos : 0 < directionalWidth P (v - u) := by
    have hbdd := (hP.1.isCompact.image (continuous_id.inner continuous_const : Continuous
      (fun x : E ↦ ⟪x, e⟫)))
    have hvu_diff : ⟪v, e⟫ - ⟪u, e⟫ = ‖v - u‖ := by
      dsimp only [e]
      rw [← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
    have hle : ‖v - u‖ ≤ directionalWidth P (v - u) := by
      rw [← hvu_diff, directionalWidth_def]
      exact sub_le_sub (le_csSup hbdd.bddAbove ⟨v, extremePoints_subset hv, rfl⟩)
        (csInf_le hbdd.bddBelow ⟨u, extremePoints_subset hu, rfl⟩)
    exact (norm_pos_iff.mpr hne).trans_le hle
  have hp₁p₂_eq : p₁ - p₂ = (directionalWidth P (v - u) / ‖v - u‖) • (v - u) := by
    have hsub_g : p₁ - p₂ = (2 * ⟪v - u, p₁ - m⟫ / ‖v - u‖ ^ 2) • (v - u) := by
      dsimp only [p₂, g]
      rw [EuclideanGeometry.affineReflection_apply, EuclideanGeometry.hyperplaneReflection_apply]
      module
    have hinner_m : ⟪v - u, p₁ - m⟫ = ‖v - u‖ * (directionalWidth P (v - u) / 2) := by
      have h1 : ⟪p₁ - m, e⟫ = directionalWidth P (v - u) / 2 := by
        rw [inner_sub_left, hp₁_sup]; linarith
      calc ⟪v - u, p₁ - m⟫ = ⟪p₁ - m, v - u⟫ := real_inner_comm _ _
        _ = ‖v - u‖ * ⟪p₁ - m, e⟫ := by
          dsimp only [e]; rw [real_inner_smul_right, ← mul_assoc,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
        _ = ‖v - u‖ * (directionalWidth P (v - u) / 2) := by rw [h1]
    rw [hsub_g, hinner_m]
    have hnorm0 : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    congr 1; field_simp [hnorm0]
  have hc_pos : 0 < directionalWidth P (v - u) / ‖v - u‖ :=
    div_pos hw_pos (norm_pos_iff.mpr hne)
  have hp₁p₂_ne : p₁ ≠ p₂ := fun h ↦ by
    have h0 : (directionalWidth P (v - u) / ‖v - u‖) • (v - u) = 0 := by
      rw [← hp₁p₂_eq, h, sub_self]
    rcases smul_eq_zero.mp h0 with hc0 | hvu0
    exacts [hc_pos.ne' hc0, hne hvu0]
  have hle_delta : directionalWidth P (v - u) ≤ deltaParallel P := by
    have hnorm : ‖p₁ - p₂‖ = directionalWidth P (v - u) := by
      rw [hp₁p₂_eq, norm_smul, Real.norm_of_nonneg hc_pos.le,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
    rw [← hnorm]
    exact le_deltaParallel_of_isParallelVectors hP.1 ⟨p₁, hp₁_ext, p₂, hp₂_ext, hp₁p₂_ne, rfl⟩
      ⟨v, hv, u, hu, huv.symm, segment_symm ℝ u v ▸ hedge, rfl⟩
      ⟨sub_ne_zero.mpr hp₁p₂_ne, hne, _, hp₁p₂_eq⟩
  have hdelta_le : deltaParallel P ≤ directionalWidth P (v - u) := by
    refine Real.sSup_le ?_ (directionalWidth_nonneg hP.1.isBounded _)
    rintro _ ⟨x, ⟨a, ha, b, hb, -, rfl⟩, w, ⟨u', hu', v', hv', -, hedge', rfl⟩,
      ⟨hx0, hw0, c, hc⟩, rfl⟩
    obtain ⟨h, hhP, hhu', hhv'⟩ := isRegularPolytope_exists_affineIsometryEquiv_edge hP hfull hdim
      hu' hv' hedge' hu hv hedge
    have hdw_eq : directionalWidth P (u' - v') = directionalWidth P (v - u) := by
      have hlin : h.linearIsometryEquiv (u' - v') = u - v := by
        rw [← vsub_eq_sub]
        change h.toAffineEquiv.toAffineMap.linear (u' -ᵥ v') = u - v
        rw [h.toAffineEquiv.toAffineMap.linear_apply_vsub, AffineEquiv.coe_toAffineMap,
          h.coe_toAffineEquiv, hhu', hhv', vsub_eq_sub]
      rw [← directionalWidth_image_affineIsometryEquiv h hP.1.isBounded (u' - v'), hhP, hlin,
        ← directionalWidth_neg P (v - u), neg_sub]
    have hab_norm : ‖a - b‖ = |⟪a - b, ‖u' - v'‖⁻¹ • (u' - v')⟫| := by
      rw [hc, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw0)),
        abs_of_nonneg (sq_nonneg ‖u' - v'‖)]
      field_simp [norm_ne_zero_iff.mpr hw0]
    let Sw : Set ℝ := (fun z : E ↦ ⟪z, ‖u' - v'‖⁻¹ • (u' - v')⟫) '' P
    have hSw_comp : IsCompact Sw := hP.1.isCompact.image (continuous_id.inner continuous_const)
    have ha_mem : ⟪a, ‖u' - v'‖⁻¹ • (u' - v')⟫ ∈ Sw := ⟨a, extremePoints_subset ha, rfl⟩
    have hb_mem : ⟪b, ‖u' - v'‖⁻¹ • (u' - v')⟫ ∈ Sw := ⟨b, extremePoints_subset hb, rfl⟩
    have hab_diff : |⟪a, ‖u' - v'‖⁻¹ • (u' - v')⟫ - ⟪b, ‖u' - v'‖⁻¹ • (u' - v')⟫| ≤
        sSup Sw - sInf Sw :=
      abs_sub_le_iff.mpr
        ⟨sub_le_sub (le_csSup hSw_comp.bddAbove ha_mem) (csInf_le hSw_comp.bddBelow hb_mem),
         sub_le_sub (le_csSup hSw_comp.bddAbove hb_mem) (csInf_le hSw_comp.bddBelow ha_mem)⟩
    rw [hab_norm, inner_sub_left, ← hdw_eq]
    exact hab_diff
  exact le_antisymm hdelta_le hle_delta

/-- Supremum of the unit-edge projection on a full-dimensional regular polytope `P`. -/
theorem sSup_inner_unit_edge_eq {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    sSup ((fun x : E ↦ ⟪x, ‖v - u‖⁻¹ • (v - u)⟫) '' P) =
      ⟪midpoint ℝ u v, ‖v - u‖⁻¹ • (v - u)⟫ + deltaParallel P / 2 := by
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope hP hfull hdim hu hv hedge]
  exact (sInf_inner_unit_edge_eq_directionalWidth hP hfull hdim hu hv hedge).1

/-- Infimum of the unit-edge projection on a full-dimensional regular polytope `P`. -/
theorem sInf_inner_unit_edge_eq {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    sInf ((fun x : E ↦ ⟪x, ‖v - u‖⁻¹ • (v - u)⟫) '' P) =
      ⟪midpoint ℝ u v, ‖v - u‖⁻¹ • (v - u)⟫ - deltaParallel P / 2 := by
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope hP hfull hdim hu hv hedge]
  exact (sInf_inner_unit_edge_eq_directionalWidth hP hfull hdim hu hv hedge).2

/-- Given any edge `segment ℝ u v` of a full-dimensional regular polytope `P`, there exist extreme
points `p₁, p₂` realizing the parallel diameter along `v - u`:
`p₁ - p₂ = (deltaParallel P / edgeLength P) • (v - u)`. -/
theorem exists_extremePoints_sub_eq_deltaParallel_smul_edge {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    ∃ p₁ ∈ P.extremePoints ℝ, ∃ p₂ ∈ P.extremePoints ℝ,
      p₁ - p₂ = (deltaParallel P / edgeLength P) • (v - u) := by
  have huv : u ≠ v := ne_of_isEdge_segment hedge
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  let e : E := ‖v - u‖⁻¹ • (v - u)
  let m : E := midpoint ℝ u v
  let g := EuclideanGeometry.affineReflection m (v - u) hne
  have hgP : g '' P = P := isRegularPolytope_affineReflection_mem hP hfull hdim hu hv hedge hne
  have hPext_ne : (P.extremePoints ℝ).Nonempty :=
    extremePoints_nonempty_of_isPolytope_nonempty hP.1 hP.2.1
  obtain ⟨p₁, hp₁_ext, hp₁_max⟩ := hP.1.extremePoints_finite.isCompact.exists_isMaxOn hPext_ne
    ((continuous_id.inner continuous_const : Continuous fun x : E ↦ ⟪x, e⟫).continuousOn)
  have hp₁_sup : ⟪p₁, e⟫ = ⟪m, e⟫ + deltaParallel P / 2 := by
    rw [← sSup_inner_unit_edge_eq hP hfull hdim hu hv hedge,
      sSup_inner_image_eq_extremePoints hP.1]
    exact le_antisymm
      (le_csSup ((hP.1.extremePoints_finite.image _).bddAbove) ⟨p₁, hp₁_ext, rfl⟩)
      (csSup_le (hPext_ne.image _) fun _ ⟨y, hy, hyr⟩ ↦ hyr ▸ hp₁_max hy)
  let p₂ : E := g p₁
  have hp₂_ext : p₂ ∈ P.extremePoints ℝ := by
    have : g '' P.extremePoints ℝ = P.extremePoints ℝ := by
      let gAff := affineReflectionAffineEquiv m (v - u) hne
      have hcoe : (gAff : E → E) = g := rfl
      rw [← hcoe, extremePoints_image_affineEquiv gAff, hcoe, hgP]
    exact this ▸ mem_image_of_mem g hp₁_ext
  refine ⟨p₁, hp₁_ext, p₂, hp₂_ext, ?_⟩
  have hsub_g : p₁ - p₂ = (2 * ⟪v - u, p₁ - m⟫ / ‖v - u‖ ^ 2) • (v - u) := by
    dsimp only [p₂, g]
    rw [EuclideanGeometry.affineReflection_apply, EuclideanGeometry.hyperplaneReflection_apply]
    module
  have hinner_m : ⟪v - u, p₁ - m⟫ = ‖v - u‖ * (deltaParallel P / 2) := by
    have h1 : ⟪p₁ - m, e⟫ = deltaParallel P / 2 := by rw [inner_sub_left, hp₁_sup]; ring
    calc ⟪v - u, p₁ - m⟫ = ⟪p₁ - m, v - u⟫ := real_inner_comm _ _
      _ = ‖v - u‖ * ⟪p₁ - m, e⟫ := by
        dsimp only [e]; rw [real_inner_smul_right, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
      _ = ‖v - u‖ * (deltaParallel P / 2) := by rw [h1]
  have hlen : ‖v - u‖ = edgeLength P := by
    rw [← dist_eq_norm, dist_comm]
    exact dist_eq_edgeLength_of_isRegularPolytope hP hfull hdim hu hv hedge
  have hlen0 : edgeLength P ≠ 0 := hlen ▸ norm_ne_zero_iff.mpr hne
  rw [hsub_g, hinner_m, hlen]
  congr 1; field_simp [hlen0]

end DirectionalWidthRegular

end DirectionalAndSeparation

/-! ### 3. Adjacent-edge optimal-ratio equivalence and global lifting criteria -/

section OptimalRatioTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma edge_unit_bounds {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    let e := ‖v - u‖⁻¹ • (v - u)
    let f : E →L[ℝ] ℝ := innerSL ℝ e
    f ≠ 0 ∧
    (∀ x ∈ P, ⟪midpoint ℝ u v, e⟫ - deltaParallel P / 2 ≤ f x) ∧
    (∀ x ∈ P, f x ≤ ⟪midpoint ℝ u v, e⟫ + deltaParallel P / 2) ∧
    f v - f u = edgeLength P := by
  intro e f
  have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_isEdge_segment hedge).symm
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (norm_pos_iff.mpr hne)).le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hf0 : f ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun g : E →L[ℝ] ℝ ↦ g e) h
    simp only [f, innerSL_apply_apply, real_inner_self_eq_norm_sq, he_norm, one_pow,
      zero_apply] at h1
    norm_num at h1
  have hS_comp : IsCompact ((fun x : E ↦ ⟪x, e⟫) '' P) :=
    hP.1.isCompact.image (continuous_id.inner continuous_const)
  have hsup := sSup_inner_unit_edge_eq hP hfull hdim hu hv hedge
  have hinf := sInf_inner_unit_edge_eq hP hfull hdim hu hv hedge
  refine ⟨hf0, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · change ⟪midpoint ℝ u v, e⟫ - deltaParallel P / 2 ≤ ⟪e, x⟫
    rw [real_inner_comm x e]
    dsimp only [e]
    rw [← hinf]
    exact csInf_le hS_comp.bddBelow ⟨x, hx, rfl⟩
  · change ⟪e, x⟫ ≤ ⟪midpoint ℝ u v, e⟫ + deltaParallel P / 2
    rw [real_inner_comm x e]
    dsimp only [e]
    rw [← hsup]
    exact le_csSup hS_comp.bddAbove ⟨x, hx, rfl⟩
  · change ⟪e, v⟫ - ⟪e, u⟫ = edgeLength P
    rw [← inner_sub_right, real_inner_comm]
    dsimp only [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul, ← dist_eq_norm, dist_comm]
    exact dist_eq_edgeLength_of_isRegularPolytope hP hfull hdim hu hv hedge

private lemma exists_edge_endpoints {P : Set E} (hP : Convex.IsPolytope P)
    (hfull : Convex.IsFullDimensional P) (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, Convex.IsEdge P (segment ℝ u v) := by
  obtain ⟨e, he⟩ := exists_isEdge_of_finrank_ge_one hP hfull hdim
  obtain ⟨u, hu, v, hv, -, rfl⟩ := exists_endpoints_eq_segment_of_isEdge hP he
  exact ⟨u, hu, v, hv, he⟩

/-- For any `r ∈ [optimalRatioFormula P, 1)` and any edge `segment ℝ u v` of a full-dimensional
regular polytope `P`, the scaled copies `gcgStep r u '' P` and `gcgStep r v '' P` have disjoint
topological interiors. -/
theorem disjoint_interior_gcgStep_of_isEdge_ge {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v))
    {r : ℝ} (hr : r ∈ Ico (optimalRatioFormula P) 1) :
    Disjoint (interior (gcgStep r u '' P)) (interior (gcgStep r v '' P)) := by
  have hℓ : 0 < edgeLength P := edgeLength_pos_of_exists_isEdge hP.1 ⟨_, hedge⟩
  have hle : edgeLength P ≤ deltaParallel P := edgeLength_le_deltaParallel hP.1
  have hr_oo : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(optimalRatioFormula_mem_Ioo hℓ hle).1.trans_le hr.1, hr.2⟩
  obtain ⟨hf0, hm, hM, hdiff⟩ := edge_unit_bounds hP hfull hdim hu hv hedge
  have hsum_pos : 0 < deltaParallel P + edgeLength P := add_pos (hℓ.trans_le hle) hℓ
  have hmul : deltaParallel P ≤ r * (deltaParallel P + edgeLength P) :=
    (div_le_iff₀ hsum_pos).mp hr.1
  refine disjoint_interior_gcgStep_of_hyperplane_separation _ hf0 hm hM hr_oo ?_
  rw [hdiff]
  linarith

/-- For any `r ∈ (optimalRatioFormula P, 1)` and any edge `segment ℝ u v` of a full-dimensional
regular polytope `P`, the scaled copies `gcgStep r u '' P` and `gcgStep r v '' P` are disjoint. -/
theorem disjoint_gcgStep_of_isEdge_gt {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v))
    {r : ℝ} (hr : r ∈ Ioo (optimalRatioFormula P) 1) :
    Disjoint (gcgStep r u '' P) (gcgStep r v '' P) := by
  have hℓ : 0 < edgeLength P := edgeLength_pos_of_exists_isEdge hP.1 ⟨_, hedge⟩
  have hle : edgeLength P ≤ deltaParallel P := edgeLength_le_deltaParallel hP.1
  have hr_oo : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(optimalRatioFormula_mem_Ioo hℓ hle).1.trans hr.1, hr.2⟩
  obtain ⟨-, hm, hM, hdiff⟩ := edge_unit_bounds hP hfull hdim hu hv hedge
  have hsum_pos : 0 < deltaParallel P + edgeLength P := add_pos (hℓ.trans_le hle) hℓ
  have hmul : deltaParallel P < r * (deltaParallel P + edgeLength P) :=
    (div_lt_iff₀ hsum_pos).mp hr.1
  refine disjoint_gcgStep_of_hyperplane_separation_of_lt _ hm hM hr_oo ?_
  rw [hdiff]
  linarith

/-- At `r = optimalRatioFormula P`, for any edge `segment ℝ u v`, there exist extreme points
`p₁, p₂ ∈ P.extremePoints ℝ` such that `gcgStep r u p₁ = gcgStep r v p₂`. -/
theorem exists_extremePoints_gcgStep_eq_of_isEdge_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    ∃ p₁ ∈ P.extremePoints ℝ, ∃ p₂ ∈ P.extremePoints ℝ,
      gcgStep (optimalRatioFormula P) u p₁ = gcgStep (optimalRatioFormula P) v p₂ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
    exists_extremePoints_sub_eq_deltaParallel_smul_edge hP hfull hdim hu hv hedge
  refine ⟨p₁, hp₁, p₂, hp₂, ?_⟩
  have hℓ : 0 < edgeLength P := edgeLength_pos_of_exists_isEdge hP.1 ⟨_, hedge⟩
  have hδ : 0 < deltaParallel P := hℓ.trans_le (edgeLength_le_deltaParallel hP.1)
  have hsum : deltaParallel P + edgeLength P ≠ 0 := (add_pos hδ hℓ).ne'
  rw [← sub_eq_zero]
  calc gcgStep (optimalRatioFormula P) u p₁ - gcgStep (optimalRatioFormula P) v p₂
      = (1 - optimalRatioFormula P) • (p₁ - p₂) - optimalRatioFormula P • (v - u) := by
        rw [gcgStep_apply, gcgStep_apply]; module
    _ = ((1 - optimalRatioFormula P) * (deltaParallel P / edgeLength P) -
          optimalRatioFormula P) • (v - u) := by rw [hp₁₂, smul_smul, sub_smul]
    _ = 0 := by
      rw [optimalRatioFormula_def]
      have hcoeff : (1 - deltaParallel P / (deltaParallel P + edgeLength P)) *
          (deltaParallel P / edgeLength P) - deltaParallel P / (deltaParallel P + edgeLength P) =
          0 := by
        field_simp [hsum, hℓ.ne']; ring
      rw [hcoeff, zero_smul]

/-- At `r = optimalRatioFormula P`, the scaled copies `gcgStep r u '' P` and `gcgStep r v '' P`
along any edge `segment ℝ u v` touch. -/
theorem gcgStep_touch_of_isEdge_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    (gcgStep (optimalRatioFormula P) u '' P ∩
      gcgStep (optimalRatioFormula P) v '' P).Nonempty := by
  obtain ⟨p₁, hp₁, p₂, hp₂, heq⟩ :=
    exists_extremePoints_gcgStep_eq_of_isEdge_optimalRatioFormula hP hfull hdim hu hv hedge
  exact ⟨gcgStep (optimalRatioFormula P) u p₁,
    mem_image_of_mem _ (extremePoints_subset hp₁),
    heq ▸ mem_image_of_mem _ (extremePoints_subset hp₂)⟩

/-- At `r = optimalRatioFormula P`, for any vertex finset `(V : Set E) = P.extremePoints ℝ`, the
scaled copies of the GCG attractor `gcgAttractor hr hV` along any edge `segment ℝ u v` touch. -/
theorem gcgStep_gcgAttractor_touch_of_isEdge_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {V : Finset E} (hV : V.Nonempty)
    (hVext : (V : Set E) = P.extremePoints ℝ)
    (hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    (gcgStep (optimalRatioFormula P) u '' (gcgAttractor hr hV : Set E) ∩
      gcgStep (optimalRatioFormula P) v '' (gcgAttractor hr hV : Set E)).Nonempty := by
  obtain ⟨p₁, hp₁, p₂, hp₂, heq⟩ :=
    exists_extremePoints_gcgStep_eq_of_isEdge_optimalRatioFormula hP hfull hdim hu hv hedge
  have hp₁V : p₁ ∈ V := Finset.mem_coe.mp (hVext.symm ▸ hp₁)
  have hp₂V : p₂ ∈ V := Finset.mem_coe.mp (hVext.symm ▸ hp₂)
  exact ⟨gcgStep (optimalRatioFormula P) u p₁,
    mem_image_of_mem _ (vertex_mem_gcgAttractor hr hV hp₁V),
    heq ▸ mem_image_of_mem _ (vertex_mem_gcgAttractor hr hV hp₂V)⟩

/-- For any `r ∈ (0, optimalRatioFormula P)` and any edge `segment ℝ u v`, the parameter
`s = r * edgeLength P / ((1 - r) * deltaParallel P)` lies in `(0, 1)` and yields an explicit
point `z ∈ interior (gcgStep r u '' P) ∩ interior (gcgStep r v '' P)`. -/
theorem exists_mem_inter_interior_gcgStep_of_lt {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {u v : E}
    (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (optimalRatioFormula P)) :
    let s := r * edgeLength P / ((1 - r) * deltaParallel P)
    s ∈ Ioo (0 : ℝ) 1 ∧
      (interior (gcgStep r u '' P) ∩ interior (gcgStep r v '' P)).Nonempty := by
  intro s
  have hℓ : 0 < edgeLength P := edgeLength_pos_of_exists_isEdge hP.1 ⟨_, hedge⟩
  have hle : edgeLength P ≤ deltaParallel P := edgeLength_le_deltaParallel hP.1
  have hδ : 0 < deltaParallel P := hℓ.trans_le hle
  have hopt_lt : optimalRatioFormula P < 1 := (optimalRatioFormula_mem_Ioo hℓ hle).2
  have hr1 : r < 1 := hr.2.trans hopt_lt
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdenom : 0 < (1 - r) * deltaParallel P := mul_pos h1r hδ
  have hs_pos : 0 < s := div_pos (mul_pos hr.1 hℓ) hdenom
  have hmul_lt : r * (deltaParallel P + edgeLength P) < deltaParallel P :=
    (lt_div_iff₀ (add_pos hδ hℓ)).mp hr.2
  have hs_lt : s < 1 := (div_lt_one hdenom).mpr (by linarith)
  refine ⟨⟨hs_pos, hs_lt⟩, ?_⟩
  have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_isEdge_segment hedge).symm
  let g := EuclideanGeometry.affineReflection (midpoint ℝ u v) (v - u) hne
  have hgP : g '' P = P := isRegularPolytope_affineReflection_mem hP hfull hdim hu hv hedge hne
  obtain ⟨x₀, hx₀int⟩ := hP.1.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hfull
  have hgx₀int : g x₀ ∈ interior P := by
    rw [← hgP, ← IsometryEquiv.coe_toHomeomorph, ← g.toHomeomorph.image_interior P]
    exact mem_image_of_mem _ hx₀int
  let c : E := midpoint ℝ x₀ (g x₀)
  have hcint : c ∈ interior P := by
    have hmid : c = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • g x₀ := by
      dsimp [c]; rw [midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
    rw [hmid]
    exact hP.1.convex.interior hx₀int hgx₀int (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
    exists_extremePoints_sub_eq_deltaParallel_smul_edge hP hfull hdim hu hv hedge
  let q₁ : E := (1 - s) • c + s • p₁
  let q₂ : E := (1 - s) • c + s • p₂
  have hq₁int : q₁ ∈ interior P := hP.1.convex.combo_interior_self_mem_interior hcint
    (extremePoints_subset hp₁) (sub_pos.mpr hs_lt) hs_pos.le (sub_add_cancel 1 s)
  have hq₂int : q₂ ∈ interior P := hP.1.convex.combo_interior_self_mem_interior hcint
    (extremePoints_subset hp₂) (sub_pos.mpr hs_lt) hs_pos.le (sub_add_cancel 1 s)
  have hq_eq : gcgStep r u q₁ = gcgStep r v q₂ := by
    rw [← sub_eq_zero]
    calc gcgStep r u q₁ - gcgStep r v q₂
        = ((1 - r) * s) • (p₁ - p₂) - r • (v - u) := by
          dsimp only [q₁, q₂]; rw [gcgStep_apply, gcgStep_apply]; module
      _ = (((1 - r) * s) * (deltaParallel P / edgeLength P) - r) • (v - u) := by
        rw [hp₁₂, smul_smul, sub_smul]
      _ = 0 := by
        have hcoeff : (1 - r) * s * (deltaParallel P / edgeLength P) - r = 0 := by
          dsimp only [s]; field_simp [h1r.ne', hδ.ne', hℓ.ne']; ring
        rw [hcoeff, zero_smul]
  refine ⟨gcgStep r u q₁, ?_, ?_⟩
  · rw [gcgStep_image_interior hr1.ne]; exact mem_image_of_mem _ hq₁int
  · rw [hq_eq, gcgStep_image_interior hr1.ne]; exact mem_image_of_mem _ hq₂int

/-- For `r ∈ (0, 1)`, `AdjacentNoInteriorOverlap P r` holds if and only if
`optimalRatioFormula P ≤ r`. -/
theorem adjacentNoInteriorOverlap_iff_ge {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    AdjacentNoInteriorOverlap P r ↔ optimalRatioFormula P ≤ r := by
  rw [adjacentNoInteriorOverlap_iff_interior hfull hr.2.ne]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun hle u hu v hv hedge ↦
    disjoint_interior_gcgStep_of_isEdge_ge hP hfull hdim hu hv hedge ⟨hle, hr.2⟩⟩
  have hlt : r < optimalRatioFormula P := not_le.mp hnot
  obtain ⟨u, hu, v, hv, hedge⟩ := exists_edge_endpoints hP.1 hfull hdim
  obtain ⟨-, z, hzu, hzv⟩ :=
    exists_mem_inter_interior_gcgStep_of_lt hP hfull hdim hu hv hedge ⟨hr.1, hlt⟩
  exact Set.disjoint_left.mp (h u hu v hv hedge) hzu hzv

/-- For `r ∈ (0, 1)`, `AdjacentRegionsTouch P r` holds if and only if
`r ≤ optimalRatioFormula P`. -/
theorem adjacentRegionsTouch_iff_le {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    AdjacentRegionsTouch P r ↔ r ≤ optimalRatioFormula P := by
  rw [adjacentRegionsTouch_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hedge, hinter⟩
    by_contra hnot
    exact Set.not_disjoint_iff_nonempty_inter.mpr hinter
      (disjoint_gcgStep_of_isEdge_gt hP hfull hdim hu hv hedge ⟨not_le.mp hnot, hr.2⟩)
  · intro hle
    obtain ⟨u, hu, v, hv, hedge⟩ := exists_edge_endpoints hP.1 hfull hdim
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨u, hu, v, hv, hedge,
        gcgStep_touch_of_isEdge_optimalRatioFormula hP hfull hdim hu hv hedge⟩
    · obtain ⟨-, z, hzu, hzv⟩ :=
        exists_mem_inter_interior_gcgStep_of_lt hP hfull hdim hu hv hedge ⟨hr.1, hlt⟩
      exact ⟨u, hu, v, hv, hedge, ⟨z, interior_subset hzu, interior_subset hzv⟩⟩

/-- Exact characterization of `IsAdjacentOptimalRatio`: `r` is the adjacent-edge optimal ratio
of a full-dimensional regular polytope `P` if and only if `r = optimalRatioFormula P`. -/
theorem isAdjacentOptimalRatio_iff_eq_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) (r : ℝ) :
    IsAdjacentOptimalRatio P r ↔ r = optimalRatioFormula P := by
  constructor
  · rintro ⟨hr, hno, htouch⟩
    have h1 := (adjacentNoInteriorOverlap_iff_ge hP hfull hdim hr).mp hno
    have h2 := (adjacentRegionsTouch_iff_le hP hfull hdim hr).mp htouch
    exact le_antisymm h2 h1
  · rintro rfl
    have he := exists_isEdge_of_finrank_ge_one hP.1 hfull hdim
    have hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1 :=
      optimalRatioFormula_mem_Ioo (edgeLength_pos_of_exists_isEdge hP.1 he)
        (edgeLength_le_deltaParallel hP.1)
    exact ⟨hr, (adjacentNoInteriorOverlap_iff_ge hP hfull hdim hr).mpr le_rfl,
      (adjacentRegionsTouch_iff_le hP hfull hdim hr).mpr le_rfl⟩

/-- Any global optimal ratio of a full-dimensional regular polytope is at least
`optimalRatioFormula P`. -/
theorem optimalRatioFormula_le_of_isOptimalRatio {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {r : ℝ} (hopt : IsOptimalRatio P r) :
    optimalRatioFormula P ≤ r :=
  (adjacentNoInteriorOverlap_iff_ge hP hfull hdim hopt.1).mp hopt.2.1.adjacent

/-- If `NoInteriorOverlap P (optimalRatioFormula P)` holds for a full-dimensional regular polytope
`P`, then `optimalRatioFormula P` is an optimal ratio of `P`. -/
theorem isOptimalRatio_of_noInteriorOverlap_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hno : NoInteriorOverlap P (optimalRatioFormula P)) :
    IsOptimalRatio P (optimalRatioFormula P) := by
  have he := exists_isEdge_of_finrank_ge_one hP.1 hfull hdim
  have hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1 :=
    optimalRatioFormula_mem_Ioo (edgeLength_pos_of_exists_isEdge hP.1 he)
      (edgeLength_le_deltaParallel hP.1)
  exact isOptimalRatio_of_noInteriorOverlap_of_adjacentRegionsTouch hr hno
    ((adjacentRegionsTouch_iff_le hP hfull hdim hr).mpr le_rfl)

/-- Under `NoInteriorOverlap P (optimalRatioFormula P)`, `optimalRatioFormula P` is the unique
optimal ratio of `P`: `IsOptimalRatio P r ↔ r = optimalRatioFormula P`. -/
theorem isOptimalRatio_iff_eq_of_noInteriorOverlap_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E)
    (hno : NoInteriorOverlap P (optimalRatioFormula P)) (r : ℝ) :
    IsOptimalRatio P r ↔ r = optimalRatioFormula P := by
  have hopt := isOptimalRatio_of_noInteriorOverlap_optimalRatioFormula hP hfull hdim hno
  exact ⟨fun hr ↦ isOptimalRatio_unique hP.1 hfull hr hopt, fun hr ↦ hr ▸ hopt⟩

/-- Under `NoInteriorOverlap P (optimalRatioFormula P)`, the GCG IFS on `V` (`(V : Set E) =
P.extremePoints ℝ`) satisfies the Open Set Condition via `interior P`. -/
theorem satisfiesOSC_optimalRatioFormula_of_noInteriorOverlap {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {V : Finset E} (hV : (V : Set E) = P.extremePoints ℝ)
    (hno : NoInteriorOverlap P (optimalRatioFormula P)) :
    Dynamics.SatisfiesOSC (gcgIFS (optimalRatioFormula P) V) :=
  satisfiesOSC_of_noInteriorOverlap hP.1 hfull hV
    (optimalRatioFormula_mem_Ioo
      (edgeLength_pos_of_exists_isEdge hP.1 (exists_isEdge_of_finrank_ge_one hP.1 hfull hdim))
      (edgeLength_le_deltaParallel hP.1)) hno

/-- Under `NoInteriorOverlap P (optimalRatioFormula P)`, distinct vertex-scaled copies of the
GCG attractor have disjoint topological interiors. -/
theorem disjoint_interior_gcgAttractor_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) {V : Finset E} (hV : V.Nonempty)
    (hVext : (V : Set E) = P.extremePoints ℝ)
    (hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1)
    (hno : NoInteriorOverlap P (optimalRatioFormula P))
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    Disjoint (interior (gcgStep (optimalRatioFormula P) u '' (gcgAttractor hr hV : Set E)))
      (interior (gcgStep (optimalRatioFormula P) v '' (gcgAttractor hr hV : Set E))) :=
  disjoint_interior_gcgAttractor_of_noInteriorOverlap hP.1.convex hP.1.isCompact.isClosed hV
    (hVext ▸ Subset.rfl) hr hno hu hv huv

omit [FiniteDimensional ℝ E] in
/-- Under `NoInteriorOverlap P (optimalRatioFormula P)`, distinct vertex-scaled copies of every
Hutchinson iterate `W^[n] P` have disjoint topological interiors. -/
theorem disjoint_interior_iterate_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) {V : Finset E} (hV : V.Nonempty)
    (hVext : (V : Set E) = P.extremePoints ℝ)
    (hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1)
    (hno : NoInteriorOverlap P (optimalRatioFormula P)) (n : ℕ)
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    let B₀ : NonemptyCompacts E := ⟨⟨P, hP.1.isCompact⟩, hP.2.1⟩
    Disjoint
      (interior (gcgStep (optimalRatioFormula P) u ''
        ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS (optimalRatioFormula P) V)
          (continuous_gcgIFS _ V))^[n] B₀ : Set E)))
      (interior (gcgStep (optimalRatioFormula P) v ''
        ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS (optimalRatioFormula P) V)
          (continuous_gcgIFS _ V))^[n] B₀ : Set E))) :=
  disjoint_interior_iterate_of_noInteriorOverlap hP.1.convex hV (hVext ▸ Subset.rfl) hr hno
    (Subset.rfl) n hu hv huv

/-- At `r = optimalRatioFormula P`, for any edge `segment ℝ u v` and any `n : ℕ`, the scaled
copies of the Hutchinson iterate `W^[n] P` touch. -/
theorem touch_iterate_of_isEdge_optimalRatioFormula {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {V : Finset E} (hV : V.Nonempty)
    (hVext : (V : Set E) = P.extremePoints ℝ)
    (hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {u v : E} (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (hedge : Convex.IsEdge P (segment ℝ u v)) :
    let B₀ : NonemptyCompacts E := ⟨⟨P, hP.1.isCompact⟩, hP.2.1⟩
    (gcgStep (optimalRatioFormula P) u ''
        ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS (optimalRatioFormula P) V)
          (continuous_gcgIFS _ V))^[n] B₀ : Set E) ∩
      gcgStep (optimalRatioFormula P) v ''
        ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS (optimalRatioFormula P) V)
          (continuous_gcgIFS _ V))^[n] B₀ : Set E)).Nonempty := by
  intro B₀
  have hB₀conv : Convex ℝ (B₀ : Set E) := hP.1.convex
  have hVB₀ : (V : Set E) ⊆ (B₀ : Set E) := by
    dsimp [B₀]; rw [hVext]; exact extremePoints_subset
  have hsub : (gcgAttractor hr hV : Set E) ⊆
      ((@Dynamics.hutchinsonOp V E _ _ hV.to_subtype (gcgIFS (optimalRatioFormula P) V)
        (continuous_gcgIFS _ V))^[n] B₀ : Set E) :=
    gcgAttractor_le_iterate hr hV hB₀conv hVB₀ n
  obtain ⟨z, hzu, hzv⟩ :=
    gcgStep_gcgAttractor_touch_of_isEdge_optimalRatioFormula hP hfull hdim hV hVext hr hu hv hedge
  exact ⟨z, image_mono hsub hzu, image_mono hsub hzv⟩

/-- **Ball-separation lifting criterion**: if `P ⊆ Metric.closedBall c R` is a full-dimensional
regular polytope and every non-adjacent pair of distinct extreme points satisfies
`2 * R ≤ (deltaParallel P / edgeLength P) * dist u v`, then `NoInteriorOverlap P
(optimalRatioFormula P)` holds. -/
theorem noInteriorOverlap_optimalRatioFormula_of_ball_separation {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {c : E} {R : ℝ} (hPR : P ⊆ Metric.closedBall c R)
    (hsep : ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge P (segment ℝ u v) →
      2 * R ≤ (deltaParallel P / edgeLength P) * dist u v) :
    NoInteriorOverlap P (optimalRatioFormula P) := by
  have he := exists_isEdge_of_finrank_ge_one hP.1 hfull hdim
  have hℓ : 0 < edgeLength P := edgeLength_pos_of_exists_isEdge hP.1 he
  have hδ : 0 < deltaParallel P := hℓ.trans_le (edgeLength_le_deltaParallel hP.1)
  have hr : optimalRatioFormula P ∈ Ioo (0 : ℝ) 1 :=
    optimalRatioFormula_mem_Ioo hℓ (edgeLength_le_deltaParallel hP.1)
  rw [noInteriorOverlap_iff_interior hfull hr.2.ne]
  intro u hu v hv huv
  by_cases hedge : Convex.IsEdge P (segment ℝ u v)
  · exact disjoint_interior_gcgStep_of_isEdge_ge hP hfull hdim hu hv hedge ⟨le_rfl, hr.2⟩
  · refine disjoint_interior_gcgStep_of_subset_closedBall hPR hr huv ?_
    have h1r_eq : 1 - optimalRatioFormula P = edgeLength P / (deltaParallel P + edgeLength P) := by
      rw [optimalRatioFormula_def]
      field_simp [(add_pos hδ hℓ).ne']
      ring
    have hmult := mul_le_mul_of_nonneg_left (hsep u hu v hv huv hedge)
      (div_pos hℓ (add_pos hδ hℓ)).le
    have hleft : edgeLength P / (deltaParallel P + edgeLength P) * (2 * R) =
        (1 - optimalRatioFormula P) * (2 * R) := by rw [h1r_eq]
    have hright : edgeLength P / (deltaParallel P + edgeLength P) *
        ((deltaParallel P / edgeLength P) * dist u v) = optimalRatioFormula P * dist u v := by
      rw [optimalRatioFormula_def]
      field_simp [(add_pos hδ hℓ).ne', hℓ.ne']
    linarith [hleft, hright]

/-- Under the ball-separation criterion on non-adjacent vertex pairs, `optimalRatioFormula P` is an
optimal ratio of `P` (`IsOptimalRatio P (optimalRatioFormula P)`). -/
theorem isOptimalRatio_optimalRatioFormula_of_ball_separation {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {c : E} {R : ℝ} (hPR : P ⊆ Metric.closedBall c R)
    (hsep : ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge P (segment ℝ u v) →
      2 * R ≤ (deltaParallel P / edgeLength P) * dist u v) :
    IsOptimalRatio P (optimalRatioFormula P) :=
  isOptimalRatio_of_noInteriorOverlap_optimalRatioFormula hP hfull hdim
    (noInteriorOverlap_optimalRatioFormula_of_ball_separation hP hfull hdim hPR hsep)

/-- Under the ball-separation criterion on non-adjacent vertex pairs, `optimalRatioFormula P` is
the unique optimal ratio of `P`: `IsOptimalRatio P r ↔ r = optimalRatioFormula P`. -/
theorem isOptimalRatio_iff_eq_of_ball_separation {P : Set E}
    (hP : Convex.IsRegularPolytope P) (hfull : Convex.IsFullDimensional P)
    (hdim : 1 ≤ Module.finrank ℝ E) {c : E} {R : ℝ} (hPR : P ⊆ Metric.closedBall c R)
    (hsep : ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge P (segment ℝ u v) →
      2 * R ≤ (deltaParallel P / edgeLength P) * dist u v) (r : ℝ) :
    IsOptimalRatio P r ↔ r = optimalRatioFormula P :=
  isOptimalRatio_iff_eq_of_noInteriorOverlap_optimalRatioFormula hP hfull hdim
    (noInteriorOverlap_optimalRatioFormula_of_ball_separation hP hfull hdim hPR hsep) r

end OptimalRatioTheorems

/-! ### 4. Concrete 1D verification: the unit interval `[-1, 1] ⊂ ℝ` -/

section WitnessOneDim

private lemma segment_neg_one_one : segment ℝ (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 :=
  segment_eq_Icc (by norm_num)

private lemma extremePoints_Icc_neg_one_one :
    (Icc (-1 : ℝ) 1).extremePoints ℝ = {-1, 1} := by
  rw [← segment_neg_one_one]
  exact extremePoints_segment_of_ne (by norm_num)

private lemma isEdge_Icc_neg_one_one :
    Convex.IsEdge (Icc (-1 : ℝ) 1) (segment ℝ (-1 : ℝ) 1) := by
  rw [segment_neg_one_one, Convex.isEdge_iff, Convex.isKFace_iff]
  refine ⟨Convex.isFace_self _, ⟨0, by norm_num, by norm_num⟩, ?_⟩
  rw [Convex.isFullDimensional_Icc_neg_one_one.affineDim_eq, Module.finrank_self]

/-- The unit interval `[-1, 1] ⊂ ℝ` has edge length `2`. -/
theorem edgeLength_Icc_neg_one_one : edgeLength (Icc (-1 : ℝ) 1) = 2 := by
  have heq := isRegularPolytope_equilateral Convex.isRegularPolytope_Icc_neg_one_one
    Convex.isFullDimensional_Icc_neg_one_one (by rw [Module.finrank_self])
  have hmem : (1 : ℝ) - (-1) ∈ edgeDiffVectors (Icc (-1 : ℝ) 1) := by
    refine ⟨1, ?_, -1, ?_, by norm_num, ?_, rfl⟩
    · rw [extremePoints_Icc_neg_one_one]; simp
    · rw [extremePoints_Icc_neg_one_one]; simp
    · rw [segment_symm]; exact isEdge_Icc_neg_one_one
  have h := (heq _ hmem).symm
  rwa [show (1 : ℝ) - (-1) = 2 by norm_num, Real.norm_of_nonneg (by norm_num)] at h

/-- The unit interval `[-1, 1] ⊂ ℝ` has parallel diameter `deltaParallel = 2`. -/
theorem deltaParallel_Icc_neg_one_one : deltaParallel (Icc (-1 : ℝ) 1) = 2 := by
  have hm1 : (-1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
    rw [extremePoints_Icc_neg_one_one]; simp
  have hp1 : (1 : ℝ) ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ := by
    rw [extremePoints_Icc_neg_one_one]; simp
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope
      Convex.isRegularPolytope_Icc_neg_one_one Convex.isFullDimensional_Icc_neg_one_one
      (by rw [Module.finrank_self]) hm1 hp1 isEdge_Icc_neg_one_one,
    directionalWidth_eq_extremePoints Convex.isRegularPolytope_Icc_neg_one_one.1,
    extremePoints_Icc_neg_one_one, directionalWidth_def]
  have hdir : ‖(1 : ℝ) - (-1)‖⁻¹ • ((1 : ℝ) - (-1)) = 1 := by norm_num [Real.norm_eq_abs]
  have himg : (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫) '' {-1, 1} = {-1, 1} := by simp
  rw [hdir, himg, csSup_pair, csInf_pair, max_eq_right (by norm_num), min_eq_left (by norm_num)]
  norm_num

/-- The optimal ratio formula evaluates to `1 / 2` on `[-1, 1] ⊂ ℝ`. -/
theorem optimalRatioFormula_Icc_neg_one_one :
    optimalRatioFormula (Icc (-1 : ℝ) 1) = 1 / 2 := by
  rw [optimalRatioFormula_def, deltaParallel_Icc_neg_one_one, edgeLength_Icc_neg_one_one]
  norm_num

/-- The optimal ratio of `[-1, 1] ⊂ ℝ` is `1 / 2` (and it is unique). -/
theorem isOptimalRatio_Icc_neg_one_one :
    IsOptimalRatio (Icc (-1 : ℝ) 1) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (Icc (-1 : ℝ) 1) r ↔ r = 1 / 2 := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Metric.closedBall (0 : ℝ) 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact hx
  have hvac : ∀ u ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ,
      ∀ v ∈ (Icc (-1 : ℝ) 1).extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge (Icc (-1 : ℝ) 1) (segment ℝ u v) →
      2 * (1 : ℝ) ≤ (deltaParallel (Icc (-1 : ℝ) 1) / edgeLength (Icc (-1 : ℝ) 1)) * dist u v := by
    intro u hu v hv huv hnot
    rw [extremePoints_Icc_neg_one_one] at hu hv
    exfalso
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hnot isEdge_Icc_neg_one_one
    · rw [segment_symm] at hnot; exact hnot isEdge_Icc_neg_one_one
    · exact huv rfl
  have hopt := isOptimalRatio_optimalRatioFormula_of_ball_separation
    Convex.isRegularPolytope_Icc_neg_one_one Convex.isFullDimensional_Icc_neg_one_one
    (by rw [Module.finrank_self]) hsub hvac
  have hiff := isOptimalRatio_iff_eq_of_ball_separation
    Convex.isRegularPolytope_Icc_neg_one_one Convex.isFullDimensional_Icc_neg_one_one
    (by rw [Module.finrank_self]) hsub hvac
  rw [optimalRatioFormula_Icc_neg_one_one] at hopt hiff
  exact ⟨hopt, hiff⟩

end WitnessOneDim

end Papers.arxiv_2505_18669
