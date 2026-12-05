module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2504_05861.HalfspacePerturb
import Papers.arxiv_2504_05861.HalfspaceVC
import Papers.arxiv_2504_05861.ShallowVertices

/-!
# Section 2.4 Infrastructure: Bottom-Vertex Triangulation & The Shallow Cutting Lemma

This module proves Matoušek's Shallow Cutting Lemma (`exists_shallow_cutting`) in every dimension
`D ≥ 1` by combining ray-shooting bottom-vertex triangulation of bounded cells with the general-
position perturbation (`HalfspacePerturb`), shallow random sampling (`HalfspaceVC`), and the
Upper Bound Theorem + Clarkson–Shor vertex bound (`ShallowVertices`).

## Main results

* `exists_shallow_cutting`: Matoušek's Shallow Cutting Lemma (`O_D(r^{⌊D/2⌋} (log r + 1)^D)`
  simplices covering all points of level `≤ n / r`, each strictly separated by `< n / r`
  halfspaces).
-/

public section

namespace Papers.arxiv_2504_05861

/-! ### 3. Ray-Shooting Bottom-Vertex Triangulation of Bounded Cells -/

/-- A face `G(F_eq)` of the polyhedron `{x | ∀ j ∈ U, hDot (H j) x ≤ (H j).offset}`. -/
private def polyFace {D M : ℕ} (H : Fin M → Halfspace D) (U F_eq : Finset (Fin M)) :
    Set (Fin D → ℝ) :=
  {x | (∀ j ∈ U, hDot (H j) x ≤ (H j).offset) ∧
       (∀ j ∈ F_eq, hDot (H j) x = (H j).offset)}

private lemma isClosed_polyFace {D M : ℕ} (H : Fin M → Halfspace D) (U F_eq : Finset (Fin M)) :
    IsClosed (polyFace H U F_eq) := by
  have hcont : ∀ j : Fin M, Continuous (fun x : Fin D → ℝ ↦ hDot (H j) x) := fun j ↦
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)
  have h1 : IsClosed {x : Fin D → ℝ | ∀ j ∈ U, hDot (H j) x ≤ (H j).offset} := by
    have : {x : Fin D → ℝ | ∀ j ∈ U, hDot (H j) x ≤ (H j).offset} =
        ⋂ j ∈ U, {x | hDot (H j) x ≤ (H j).offset} := by ext x; simp
    rw [this]
    exact isClosed_biInter fun j _ ↦ isClosed_le (hcont j) continuous_const
  have h2 : IsClosed {x : Fin D → ℝ | ∀ j ∈ F_eq, hDot (H j) x = (H j).offset} := by
    have : {x : Fin D → ℝ | ∀ j ∈ F_eq, hDot (H j) x = (H j).offset} =
        ⋂ j ∈ F_eq, {x | hDot (H j) x = (H j).offset} := by ext x; simp
    rw [this]
    exact isClosed_biInter fun j _ ↦ isClosed_eq (hcont j) continuous_const
  exact h1.inter h2

/-- If `c` avoids the span of `< D` normals `T`, there exists a descent direction `u` orthogonal to
all normals in `T` with `⟨c, u⟩ < 0`. -/
private lemma exists_descent_orthogonal {D M : ℕ} (H : Fin M → Halfspace D)
    (T : Finset (Fin M)) (c : Fin D → ℝ)
    (hc : c ∉ Submodule.span ℝ ((fun j ↦ (H j).normal) '' (T : Set (Fin M)))) :
    ∃ u : Fin D → ℝ,
      (∀ j ∈ T, hDot (H j) u = 0) ∧ ∑ r : Fin D, c r * u r < 0 := by
  let toE : (Fin D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D) := (EuclideanSpace.equiv (Fin D) ℝ).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin D)) :=
    Submodule.span ℝ ((fun j ↦ toE (H j).normal) '' (T : Set (Fin M)))
  have hcW : toE c ∉ W := by
    intro hmem
    apply hc
    have hmap : Submodule.map toE.symm.toLinearMap W =
        Submodule.span ℝ ((fun j ↦ (H j).normal) '' (T : Set (Fin M))) := by
      rw [Submodule.map_span, ← Set.image_comp]
      congr 1
    rw [← hmap]
    exact ⟨toE c, hmem, toE.symm_apply_apply c⟩
  let p : EuclideanSpace ℝ (Fin D) := W.starProjection (toE c)
  let d : EuclideanSpace ℝ (Fin D) := toE c - p
  have hd_ne : d ≠ 0 := by
    intro h0
    have heq : toE c = p := sub_eq_zero.mp h0
    rw [heq] at hcW
    exact hcW (Submodule.starProjection_apply_mem W (toE c))
  have hd_orth : d ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal (toE c)
  let u : Fin D → ℝ := fun r ↦ -(d r)
  refine ⟨u, ?_, ?_⟩
  · intro j hj
    have hvW : toE (H j).normal ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
    have h0 : inner ℝ (toE (H j).normal) d = 0 := (Submodule.mem_orthogonal W d).mp hd_orth _ hvW
    have hdot : ∑ r : Fin D, (H j).normal r * d r = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      simpa [dotProduct, toE, mul_comm] using h0
    simp only [hDot_eq_sum, u, mul_neg, Finset.sum_neg_distrib, hdot, neg_zero]
  · have hinner_pos : 0 < inner ℝ (toE c) d := by
      have hp_orth : inner ℝ p d = 0 :=
        (Submodule.mem_orthogonal W d).mp hd_orth p (Submodule.starProjection_apply_mem W (toE c))
      have hdecomp : toE c = p + d := by simp [d]
      rw [hdecomp, inner_add_left, hp_orth, zero_add]
      exact real_inner_self_pos.mpr hd_ne
    have hdot_pos : 0 < ∑ r : Fin D, c r * d r := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner_pos
      simpa [dotProduct, toE, mul_comm] using hinner_pos
    have hneg : ∑ r : Fin D, c r * u r = -(∑ r : Fin D, c r * d r) := by
      simp [u, Finset.sum_neg_distrib]
    linarith

/-- Every nonempty bounded face `polyFace H U F_eq` attains its `c`-minimum at a unique vertex
`I ∈ polyVertices H hGP U` containing `F_eq`. -/
private lemma exists_unique_face_bottom_vertex {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) (U F_eq : Finset (Fin M)) (hFU : F_eq ⊆ U)
    {Rbox : ℝ} (hbd : ∀ x ∈ polyFace H U ∅, ∀ r : Fin D, |x r| ≤ Rbox)
    {c : Fin D → ℝ}
    (hc_span : ∀ J : Finset (Fin M), J.card < D →
      c ∉ Submodule.span ℝ ((fun j ↦ (H j).normal) '' (J : Set (Fin M))))
    (hc_dist : ∀ I₁ I₂ : Finset (Fin M), (h1 : I₁.card = D) → (h2 : I₂.card = D) → I₁ ≠ I₂ →
      ∑ r : Fin D, c r * arrVertex H hGP I₁ h1 r ≠ ∑ r : Fin D, c r * arrVertex H hGP I₂ h2 r)
    (hne : (polyFace H U F_eq).Nonempty) :
    ∃! I : Finset (Fin M),
      I ∈ polyVertices H hGP U ∧ F_eq ⊆ I ∧
      ∃ hI : I.card = D,
        arrVertex H hGP I hI ∈ polyFace H U F_eq ∧
        ∀ x ∈ polyFace H U F_eq,
          ∑ r : Fin D, c r * arrVertex H hGP I hI r ≤ ∑ r : Fin D, c r * x r := by
  classical
  have hcomp : IsCompact (polyFace H U F_eq) := by
    refine (isCompact_univ_pi fun _ : Fin D ↦ isCompact_Icc (a := -Rbox) (b :=
      Rbox)).of_isClosed_subset
      (isClosed_polyFace H U F_eq) ?_
    intro x hx r _
    exact abs_le.mp (hbd x ⟨hx.1, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩ r)
  have hlin_cont : Continuous (fun x : Fin D → ℝ ↦ ∑ r : Fin D, c r * x r) :=
    continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r)
  obtain ⟨w, hwG, hw_min⟩ := hcomp.exists_isMinOn hne hlin_cont.continuousOn
  let T : Finset (Fin M) := U.filter fun j ↦ hDot (H j) w = (H j).offset
  have hFT : F_eq ⊆ T := fun j hj ↦ Finset.mem_filter.mpr ⟨hFU hj, hwG.2 j hj⟩
  -- `T.card` cannot be `< D`, otherwise `exists_descent_orthogonal` yields a strictly smaller
  -- point.
  have hT_ge : D ≤ T.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨u, huT, hcu⟩ := exists_descent_orthogonal H T c (hc_span T hlt)
    let slack : Finset ℝ :=
      ((U \ T).image fun j ↦
        if hDot (H j) u > 0 then ((H j).offset - hDot (H j) w) / hDot (H j) u else 1)
    let S_t : Finset ℝ := insert 1 slack
    have hSne : S_t.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let t : ℝ := S_t.min' hSne
    have ht_pos : 0 < t := by
      have hm := Finset.min'_mem S_t hSne
      simp only [S_t, Finset.mem_insert, slack, Finset.mem_image, Finset.mem_sdiff] at hm
      rcases hm with h1 | ⟨j, ⟨hjU, hjT⟩, hjeq⟩
      · dsimp only [t]; rw [h1]; exact zero_lt_one
      · dsimp only [t]; rw [← hjeq]
        split_ifs with hpos
        · have hle := hwG.1 j hjU
          have hne_eq : hDot (H j) w ≠ (H j).offset := fun eq ↦
            hjT (Finset.mem_filter.mpr ⟨hjU, eq⟩)
          exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne_eq)) hpos
        · exact zero_lt_one
    let w' : Fin D → ℝ := fun r ↦ w r + t * u r
    have hdot_w' : ∀ j : Fin M, hDot (H j) w' = hDot (H j) w + t * hDot (H j) u := fun j ↦ by
      simp only [hDot_eq_sum, w', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hw'_G : w' ∈ polyFace H U F_eq := by
      refine ⟨fun j hjU ↦ ?_, fun j hjF ↦ ?_⟩
      · rw [hdot_w']
        by_cases hjT : j ∈ T
        · rw [huT j hjT, mul_zero, add_zero]; exact hwG.1 j hjU
        · by_cases hpos : hDot (H j) u > 0
          · have htle : t ≤ ((H j).offset - hDot (H j) w) / hDot (H j) u := by
              have hmem : ((H j).offset - hDot (H j) w) / hDot (H j) u ∈ S_t :=
                Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hjT⟩, by simp [hpos]⟩)
              exact Finset.min'_le S_t _ hmem
            have hmul := (le_div_iff₀ hpos).mp htle
            linarith
          · push Not at hpos
            have : t * hDot (H j) u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hpos
            linarith [hwG.1 j hjU]
      · rw [hdot_w', huT j (hFT hjF), mul_zero, add_zero, hwG.2 j hjF]
    have hstrict : ∑ r : Fin D, c r * w' r < ∑ r : Fin D, c r * w r := by
      have hlin : ∑ r : Fin D, c r * w' r =
          (∑ r : Fin D, c r * w r) + t * (∑ r : Fin D, c r * u r) := by
        simp only [w', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hlin]
      have : t * (∑ r : Fin D, c r * u r) < 0 := mul_neg_of_pos_of_neg ht_pos hcu
      linarith
    exact not_lt.mpr (hw_min hw'_G) hstrict
  -- Moreover `T.card ≤ D` by `arrVertex_not_on_other`.
  obtain ⟨I, hIT, hIcard⟩ := Finset.exists_subset_card_eq hT_ge
  have hw_eq : w = arrVertex H hGP I hIcard :=
    eq_arrVertex hGP hIcard fun j hj ↦ (Finset.mem_filter.mp (hIT hj)).2
  have hTI : T = I := by
    apply Finset.Subset.antisymm _ hIT
    intro j hj
    by_contra hnot
    have heq := (Finset.mem_filter.mp hj).2
    rw [hw_eq] at heq
    exact arrVertex_not_on_other hGP hIcard hnot heq
  have hI_poly : I ∈ polyVertices H hGP U := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hIT.trans (Finset.filter_subset _ _), hIcard⟩, ?_⟩
    simp only [hIcard, ↓reduceDIte]
    intro j hj; rw [← hw_eq]; exact hwG.1 j hj
  refine ⟨I, ⟨hI_poly, hTI ▸ hFT, hIcard, hw_eq ▸ hwG, fun x hx ↦ hw_eq ▸ hw_min hx⟩, ?_⟩
  rintro I' ⟨_, _, hI'card, hv'G, hv'_min⟩
  by_contra hne'
  have h1 : ∑ r : Fin D, c r * arrVertex H hGP I hIcard r ≤
      ∑ r : Fin D, c r * arrVertex H hGP I' hI'card r := hw_eq ▸ hw_min hv'G
  have h2 : ∑ r : Fin D, c r * arrVertex H hGP I' hI'card r ≤
      ∑ r : Fin D, c r * arrVertex H hGP I hIcard r := by
    rw [← hw_eq]; exact hv'_min w hwG
  exact hc_dist I I' hIcard hI'card (Ne.symm hne') (le_antisymm h1 h2)

/-- The canonical bottom vertex of a nonempty bounded face `polyFace H U F_eq` (as a `D`-subset
`I ∈ polyVertices H hGP U` with `F_eq ⊆ I`). -/
private noncomputable def faceBottomVertex {D M : ℕ} (H : Fin M → Halfspace D)
    (hGP : GeneralPositionHalfspaces H) (U F_eq : Finset (Fin M)) (c : Fin D → ℝ) :
    Finset (Fin M) := by
  classical
  exact if h : ∃ I : Finset (Fin M),
      I ∈ polyVertices H hGP U ∧ F_eq ⊆ I ∧
      ∃ hI : I.card = D,
        arrVertex H hGP I hI ∈ polyFace H U F_eq ∧
        ∀ x ∈ polyFace H U F_eq,
          ∑ r : Fin D, c r * arrVertex H hGP I hI r ≤ ∑ r : Fin D, c r * x r
    then Classical.choose h else ∅

/-- **Ray-Shooting Bottom-Vertex Triangulation**: every point `x` of a bounded face
`polyFace H U F_eq` (`|F_eq| = D - d`) lies in the convex hull of a `(d + 1)`-tuple of points of
`polyFace H U F_eq` uniquely determined by a vertex `I_leaf ∈ polyVertices H hGP U`
(`F_eq ⊆ I_leaf`) and a short injective chain `chain : List (Fin M)` of length `≤ d` with elements
in `I_leaf \ F_eq` (giving at most `(D + 1) * D!` simplices per vertex). -/
private lemma bottomVertex_triangulation_face {D M : ℕ} {H : Fin M → Halfspace D}
    (hGP : GeneralPositionHalfspaces H) (U : Finset (Fin M))
    {Rbox : ℝ} (hbd : ∀ x ∈ polyFace H U ∅, ∀ r : Fin D, |x r| ≤ Rbox)
    {c : Fin D → ℝ}
    (hc_span : ∀ J : Finset (Fin M), J.card < D →
      c ∉ Submodule.span ℝ ((fun j ↦ (H j).normal) '' (J : Set (Fin M))))
    (hc_dist : ∀ I₁ I₂ : Finset (Fin M), (h1 : I₁.card = D) → (h2 : I₂.card = D) → I₁ ≠ I₂ →
      ∑ r : Fin D, c r * arrVertex H hGP I₁ h1 r ≠ ∑ r : Fin D, c r * arrVertex H hGP I₂ h2 r) :
    ∀ (d : ℕ) (F_eq : Finset (Fin M)),
      F_eq ⊆ U → F_eq.card + d = D →
      ∀ x ∈ polyFace H U F_eq,
        ∃ (I_leaf : Finset (Fin M)) (chain : List (Fin M)),
          I_leaf ∈ polyVertices H hGP U ∧
          F_eq ⊆ I_leaf ∧
          chain.Nodup ∧ chain.length ≤ d ∧ (∀ j ∈ chain, j ∈ I_leaf ∧ j ∉ F_eq) ∧
          let verts : Fin (d + 1) → (Fin D → ℝ) := fun q ↦
            let Fq := F_eq ∪ (chain.take q.1).toFinset
            let Iq := faceBottomVertex H hGP U Fq c
            if hq : Iq.card = D then arrVertex H hGP Iq hq else 0
          (∀ q : Fin (d + 1), verts q ∈ polyFace H U F_eq) ∧
          x ∈ convexHull ℝ (Set.range verts) := by
  classical
  intro d
  induction d with
  | zero =>
    intro F_eq hFU hcard x hx
    have hFcard : F_eq.card = D := by omega
    have huniq := exists_unique_face_bottom_vertex hGP U F_eq hFU hbd hc_span hc_dist ⟨x, hx⟩
    have hex : ∃ I : Finset (Fin M),
        I ∈ polyVertices H hGP U ∧ F_eq ⊆ I ∧
        ∃ hI : I.card = D,
          arrVertex H hGP I hI ∈ polyFace H U F_eq ∧
          ∀ y ∈ polyFace H U F_eq,
            ∑ r : Fin D, c r * arrVertex H hGP I hI r ≤ ∑ r : Fin D, c r * y r :=
      let ⟨I, hI, _⟩ := huniq; ⟨I, hI⟩
    let I0 := faceBottomVertex H hGP U F_eq c
    have hI0_ch : I0 = Classical.choose hex := by
      dsimp only [I0, faceBottomVertex]; simp only [hex, ↓reduceDIte]
    have hI0_spec : I0 ∈ polyVertices H hGP U ∧ F_eq ⊆ I0 ∧
        ∃ hI : I0.card = D, arrVertex H hGP I0 hI ∈ polyFace H U F_eq ∧
        ∀ y ∈ polyFace H U F_eq,
          ∑ r : Fin D, c r * arrVertex H hGP I0 hI r ≤ ∑ r : Fin D, c r * y r :=
      hI0_ch ▸ Classical.choose_spec hex
    obtain ⟨hI0_poly, hFI0, hI0_card, hv0_G, _⟩ := hI0_spec
    have hI0_eq : I0 = F_eq := (Finset.eq_of_subset_of_card_le hFI0 (by omega)).symm
    have hx_eq : x = arrVertex H hGP I0 hI0_card :=
      eq_arrVertex hGP hI0_card fun j hj ↦ hx.2 j (hI0_eq ▸ hj)
    have hEval : ∀ S : Finset (Fin M), S = F_eq →
        (let Iq := faceBottomVertex H hGP U S c
         if hq : Iq.card = D then arrVertex H hGP Iq hq else 0) =
          arrVertex H hGP I0 hI0_card := by
      rintro _ rfl; simp only [I0, hI0_card, ↓reduceDIte]
    refine ⟨I0, [], hI0_poly, hFI0, List.nodup_nil, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      ?_, ?_⟩
    · intro q
      dsimp only
      rw [hEval _ (by simp)]
      exact hv0_G
    · apply subset_convexHull
      refine ⟨0, ?_⟩
      dsimp only
      rw [hEval _ (by simp), hx_eq]
  | succ d ih =>
    intro F_eq hFU hcard x hx
    have huniq := exists_unique_face_bottom_vertex hGP U F_eq hFU hbd hc_span hc_dist ⟨x, hx⟩
    have hex : ∃ I : Finset (Fin M),
        I ∈ polyVertices H hGP U ∧ F_eq ⊆ I ∧
        ∃ hI : I.card = D,
          arrVertex H hGP I hI ∈ polyFace H U F_eq ∧
          ∀ y ∈ polyFace H U F_eq,
            ∑ r : Fin D, c r * arrVertex H hGP I hI r ≤ ∑ r : Fin D, c r * y r :=
      let ⟨I, hI, _⟩ := huniq; ⟨I, hI⟩
    let I0 := faceBottomVertex H hGP U F_eq c
    have hI0_ch : I0 = Classical.choose hex := by
      dsimp only [I0, faceBottomVertex]; simp only [hex, ↓reduceDIte]
    have hI0_spec : I0 ∈ polyVertices H hGP U ∧ F_eq ⊆ I0 ∧
        ∃ hI : I0.card = D, arrVertex H hGP I0 hI ∈ polyFace H U F_eq ∧
        ∀ y ∈ polyFace H U F_eq,
          ∑ r : Fin D, c r * arrVertex H hGP I0 hI r ≤ ∑ r : Fin D, c r * y r :=
      hI0_ch ▸ Classical.choose_spec hex
    obtain ⟨hI0_poly, hFI0, hI0_card, hv0_G, _⟩ := hI0_spec
    let w : Fin D → ℝ := arrVertex H hGP I0 hI0_card
    have hEval : ∀ S : Finset (Fin M), S = F_eq →
        (let Iq := faceBottomVertex H hGP U S c
         if hq : Iq.card = D then arrVertex H hGP Iq hq else 0) = w := by
      rintro _ rfl; simp only [w, I0, hI0_card, ↓reduceDIte]
    by_cases hxw : x = w
    · -- Degenerate branch `x = w`: emit empty chain `[]` at leaf `I0`!
      refine ⟨I0, [], hI0_poly, hFI0, List.nodup_nil, Nat.zero_le _,
        fun _ h ↦ (List.not_mem_nil h).elim, ?_, ?_⟩
      · intro q
        dsimp only
        rw [hEval _ (by simp)]
        exact hv0_G
      · apply subset_convexHull
        refine ⟨0, ?_⟩
        dsimp only
        rw [hEval _ (by simp), hxw]
    · -- Non-degenerate ray shooting `r(t) = w + t • (x - w)` for `t ≥ 1`.
      let dir : Fin D → ℝ := fun r ↦ x r - w r
      have hdir_ne : ∃ r : Fin D, dir r ≠ 0 := by
        by_contra hall; push Not at hall
        exact hxw (funext fun r ↦ sub_eq_zero.mp (hall r))
      have hdot_dir : ∀ j : Fin M, hDot (H j) dir = hDot (H j) x - hDot (H j) w := fun j ↦ by
        simp [hDot_eq_sum, dir, mul_sub, Finset.sum_sub_distrib]
      let active : Finset (Fin M) := U.filter fun j ↦ 0 < hDot (H j) dir
      -- `active` must be nonempty because `polyFace H U ∅` is bounded inside `[-Rbox, Rbox]^D`!
      have hact_ne : active.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨r₀, hr₀⟩ := hdir_ne
        let Tbig : ℝ := (2 * |Rbox| + 1) / |dir r₀| + 1
        have hTbig_pos : 0 < Tbig := by positivity
        let z : Fin D → ℝ := fun r ↦ w r + Tbig * dir r
        have hzG : z ∈ polyFace H U ∅ := by
          refine ⟨fun j hjU ↦ ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
          have hle0 : hDot (H j) dir ≤ 0 := by
            by_contra hgt
            have : j ∈ active := Finset.mem_filter.mpr ⟨hjU, not_le.mp hgt⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          have hdz : hDot (H j) z = hDot (H j) w + Tbig * hDot (H j) dir := by
            simp only [hDot_eq_sum, z, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
          rw [hdz]
          have : Tbig * hDot (H j) dir ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hTbig_pos.le hle0
          linarith [hv0_G.1 j hjU]
        have hzb : |z r₀| ≤ Rbox := hbd z hzG r₀
        have hwb : |w r₀| ≤ Rbox := hbd w ⟨hv0_G.1, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩ r₀
        have htri : Tbig * |dir r₀| ≤ |z r₀| + |w r₀| := by
          have h1 : Tbig * dir r₀ = z r₀ - w r₀ := by dsimp only [z]; ring
          have h2 : |Tbig * dir r₀| = Tbig * |dir r₀| := by
            rw [abs_mul, abs_of_pos hTbig_pos]
          rw [← h2, h1]
          exact abs_sub _ _
        have hge : 2 * |Rbox| + 1 < Tbig * |dir r₀| := by
          dsimp only [Tbig]
          rw [add_mul, div_mul_cancel₀ _ (abs_pos.mpr hr₀).ne', one_mul]
          linarith [abs_pos.mpr hr₀]
        have hRle : Rbox ≤ |Rbox| := le_abs_self Rbox
        linarith
      let ratio : Fin M → ℝ := fun j ↦ ((H j).offset - hDot (H j) w) / hDot (H j) dir
      obtain ⟨jstar, hjstar_act, hjstar_min⟩ := active.exists_min_image ratio hact_ne
      have hjstar_U : jstar ∈ U := (Finset.mem_filter.mp hjstar_act).1
      have hjstar_pos : 0 < hDot (H jstar) dir := (Finset.mem_filter.mp hjstar_act).2
      have hjstar_notI0 : jstar ∉ I0 := by
        intro hmem
        have hwj : hDot (H jstar) w = (H jstar).offset := arrVertex_eq hGP hI0_card hmem
        have hxj : hDot (H jstar) x ≤ (H jstar).offset := hx.1 jstar hjstar_U
        linarith [hdot_dir jstar]
      have hjstar_notF : jstar ∉ F_eq := fun h ↦ hjstar_notI0 (hFI0 h)
      let tstar : ℝ := ratio jstar
      have htstar_ge1 : 1 ≤ tstar := by
        dsimp only [tstar, ratio]
        rw [one_le_div hjstar_pos]
        linarith [hx.1 jstar hjstar_U, hdot_dir jstar]
      have htstar_pos : 0 < tstar := lt_of_lt_of_le zero_lt_one htstar_ge1
      let y : Fin D → ℝ := fun r ↦ w r + tstar * dir r
      have hdot_y : ∀ j : Fin M, hDot (H j) y = hDot (H j) w + tstar * hDot (H j) dir := fun j ↦ by
        simp only [hDot_eq_sum, y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
      let F' : Finset (Fin M) := insert jstar F_eq
      have hF'U : F' ⊆ U := Finset.insert_subset hjstar_U hFU
      have hF'card : F'.card + d = D := by rw [Finset.card_insert_of_notMem hjstar_notF]; omega
      have hy_F' : y ∈ polyFace H U F' := by
        refine ⟨fun j hjU ↦ ?_, fun j hjF' ↦ ?_⟩
        · rw [hdot_y]
          by_cases hpos : 0 < hDot (H j) dir
          · have hle : tstar ≤ ratio j := hjstar_min j (Finset.mem_filter.mpr ⟨hjU, hpos⟩)
            have hmul := (le_div_iff₀ hpos).mp hle
            linarith
          · push Not at hpos
            have : tstar * hDot (H j) dir ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hpos
            linarith [hv0_G.1 j hjU]
        · rw [Finset.mem_insert] at hjF'
          rcases hjF' with rfl | hjF
          · rw [hdot_y]
            dsimp only [tstar, ratio]
            rw [div_mul_cancel₀ _ hjstar_pos.ne']; ring
          · rw [hdot_y, hdot_dir, hx.2 j hjF, hv0_G.2 j hjF, sub_self, mul_zero, add_zero]
      -- Apply the induction hypothesis to `y` on `polyFace H U F'`!
      obtain ⟨I_leaf, chain', hIleaf_poly, hF'leaf, hnodup', hlen', hch_in', hverts'_G, hy_hull⟩ :=
        ih F' hF'U hF'card y hy_F'
      have hjstar_not_ch' : jstar ∉ chain' := fun h ↦
        (hch_in' jstar h).2 (Finset.mem_insert_self jstar F_eq)
      let chain : List (Fin M) := jstar :: chain'
      have hnodup : chain.Nodup := List.nodup_cons.mpr ⟨hjstar_not_ch', hnodup'⟩
      have hlen : chain.length ≤ d + 1 := by simp [chain]; omega
      have hFleaf : F_eq ⊆ I_leaf := (Finset.subset_insert jstar F_eq).trans hF'leaf
      have hch_in : ∀ j ∈ chain, j ∈ I_leaf ∧ j ∉ F_eq := by
        intro j hj
        rw [List.mem_cons] at hj
        rcases hj with rfl | hj'
        · exact ⟨hF'leaf (Finset.mem_insert_self _ F_eq), hjstar_notF⟩
        · exact ⟨(hch_in' j hj').1, fun h ↦ (hch_in' j hj').2 (Finset.mem_insert_of_mem h)⟩
      let verts : Fin (d + 2) → (Fin D → ℝ) := fun q ↦
        let Fq := F_eq ∪ (chain.take q.1).toFinset
        let Iq := faceBottomVertex H hGP U Fq c
        if hq : Iq.card = D then arrVertex H hGP Iq hq else 0
      let verts' : Fin (d + 1) → (Fin D → ℝ) := fun q ↦
        let Fq := F' ∪ (chain'.take q.1).toFinset
        let Iq := faceBottomVertex H hGP U Fq c
        if hq : Iq.card = D then arrVertex H hGP Iq hq else 0
      have hEq_set : ∀ {S₁ S₂ : Finset (Fin M)}, S₁ = S₂ →
          (let I₁ := faceBottomVertex H hGP U S₁ c
           if hq : I₁.card = D then arrVertex H hGP I₁ hq else 0) =
          (let I₂ := faceBottomVertex H hGP U S₂ c
           if hq : I₂.card = D then arrVertex H hGP I₂ hq else 0) := by
        rintro _ _ rfl; rfl
      have hv_zero : verts 0 = w := hEval _ (by simp)
      have hv_succ : ∀ q : Fin (d + 1), verts q.succ = verts' q := by
        intro q
        have hFq : F_eq ∪ (chain.take q.succ.1).toFinset = F' ∪ (chain'.take q.1).toFinset := by
          ext j
          simp only [chain, Fin.val_succ, List.take_succ_cons, List.toFinset_cons, F',
            Finset.mem_union, Finset.mem_insert]
          exact ⟨by rintro (h | rfl | h); · exact Or.inl (Or.inr h)
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inr h,
                 by rintro ((rfl | h) | h); · exact Or.inr (Or.inl rfl)
                    · exact Or.inl h
                    · exact Or.inr (Or.inr h)⟩
        exact hEq_set hFq
      refine ⟨I_leaf, chain, hIleaf_poly, hFleaf, hnodup, hlen, hch_in, ?_, ?_⟩
      · intro q
        cases q using Fin.cases with
        | zero =>
          change verts 0 ∈ polyFace H U F_eq
          rw [hv_zero]
          exact hv0_G
        | succ q' =>
          have hmem := hverts'_G q'
          have hvq : verts q'.succ ∈ polyFace H U F_eq := by
            rw [hv_succ q']
            exact ⟨hmem.1, fun j hj ↦ hmem.2 j (Finset.mem_insert_of_mem hj)⟩
          exact hvq
      · -- `x = (1 - 1/tstar) • w + (1/tstar) • y`, with `w = verts 0` and `y ∈ convexHull verts'`.
        have hw_hull : w ∈ convexHull ℝ (Set.range verts) :=
          subset_convexHull ℝ _ ⟨0, hv_zero⟩
        have hy_hull' : y ∈ convexHull ℝ (Set.range verts) := by
          refine convexHull_mono (fun z hz ↦ ?_) hy_hull
          obtain ⟨q', rfl⟩ := hz
          exact ⟨q'.succ, hv_succ q'⟩
        have hx_comb : x = (1 - 1 / tstar) • w + (1 / tstar) • y := by
          ext r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, dir]
          field_simp [htstar_pos.ne']
          ring
        rw [hx_comb]
        exact convex_convexHull ℝ _ hw_hull hy_hull'
          (sub_nonneg.mpr ((div_le_one htstar_pos).mpr htstar_ge1))
          (by positivity) (by ring)

/-- Counting injective lists of length `≤ D` drawn from a `D`-element finset: at most
`(D + 1) * D!`. -/
private lemma card_nodup_lists_in_finset_le {α : Type*} {D : ℕ}
    (I : Finset α) (hI : I.card = D) :
    ∃ S : Finset (List α),
      (∀ L : List α, L.Nodup → L.length ≤ D → (∀ a ∈ L, a ∈ I) → L ∈ S) ∧
      S.card ≤ (D + 1) * D.factorial := by
  classical
  -- Inject each such list `L` into `Fin (D + 1) × (Fin D ≃ I)` by extending `L` arbitrarily? Even
  -- simpler: for each length `k ≤ D`, map `L` of length `k` to `Fin k ↪ I` (card `D! / (D - k)! ≤
  -- D!`).
  let listsOfLen : (k : ℕ) → Finset (List α) := fun k ↦
    (Finset.univ : Finset (Fin k ↪ I)).image fun f ↦ List.ofFn (fun r : Fin k ↦ (f r).1)
  have hmem_k : ∀ (k : ℕ) (L : List α), L.Nodup → L.length = k → (∀ a ∈ L, a ∈ I) →
      L ∈ listsOfLen k := by
    intro k L hnd hlen hin
    let f : Fin k ↪ I :=
      ⟨fun r ↦ ⟨L.get (r.cast hlen.symm), hin _ (List.get_mem L _)⟩,
       fun r₁ r₂ heq ↦ by
         have hval : L.get (r₁.cast hlen.symm) = L.get (r₂.cast hlen.symm) :=
           congrArg Subtype.val heq
         have hget := (List.nodup_iff_injective_get.mp hnd) hval
         exact Fin.ext (by simpa using congrArg Fin.val hget)⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    apply List.ext_get (by simp [hlen])
    intro n h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  have hcard_k : ∀ k : ℕ, k ≤ D → (listsOfLen k).card ≤ D.factorial := by
    intro k hk
    calc (listsOfLen k).card
        ≤ (Finset.univ : Finset (Fin k ↪ I)).card := Finset.card_image_le
      _ = Fintype.card (Fin k ↪ I) := Finset.card_univ
      _ = (Fintype.card I).descFactorial (Fintype.card (Fin k)) := Fintype.card_embedding_eq
      _ = D.descFactorial k := by simp [Fintype.card_coe, hI]
      _ ≤ D.factorial := by
          have hmul : D.descFactorial k * (D - k).factorial = D.factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
              Nat.choose_mul_factorial_mul_factorial hk]
          have hpos : 1 ≤ (D - k).factorial := Nat.factorial_pos _
          nlinarith
  let S : Finset (List α) := (Finset.range (D + 1)).biUnion listsOfLen
  refine ⟨S, fun L hnd hlen hin ↦ Finset.mem_biUnion.mpr
    ⟨L.length, Finset.mem_range.mpr (by omega), hmem_k L.length L hnd rfl hin⟩, ?_⟩
  calc S.card
      ≤ ∑ k ∈ Finset.range (D + 1), (listsOfLen k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (D + 1), D.factorial := Finset.sum_le_sum fun k hk ↦
        hcard_k k (by have := Finset.mem_range.mp hk; omega)
    _ = (D + 1) * D.factorial := by simp

/-! ### 4. The Shallow Cutting Lemma (`exists_shallow_cutting`) -/

/-- **Matoušek's Shallow Cutting Lemma** (all dimensions `D ≥ 1`):
for every `D ≥ 1`, there exists `Ccut ≥ 1` (depending only on `D`) such that for every `m, n ≥ 1`,
every `r ≥ 2`, every `P : Fin m → (Fin D → ℝ)`, and every `S : Fin n → Halfspace D`, there exist
`t ≤ Ccut * r ^ (D / 2) * (Nat.log 2 r + 1) ^ D` simplices `v : Fin t → Fin (D + 1) → (Fin D → ℝ)`
and conflict lists `K : Fin t → Finset (Fin n)` such that:
1. Every point `P i` belonging to at most `n / r` halfspaces of `S` lies in
   `convexHull ℝ (Set.range (v ℓ))` for some `ℓ : Fin t`.
2. Every conflict list satisfies `(K ℓ).card < n / r`.
3. Every non-conflicting halfspace `j ∉ K ℓ` either contains ALL points of `P` inside simplex `ℓ`
   or contains NONE of them. -/
theorem exists_shallow_cutting (D : ℕ) (hD : 1 ≤ D) :
    ∃ Ccut : ℕ, 1 ≤ Ccut ∧ ∀ {m n r : ℕ}, 1 ≤ n → 2 ≤ r →
      ∀ (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D),
        ∃ (t : ℕ) (v : Fin t → Fin (D + 1) → (Fin D → ℝ))
          (K : Fin t → Finset (Fin n)),
          t ≤ Ccut * r ^ (D / 2) * (Nat.log 2 r + 1) ^ D ∧
          (∀ i : Fin m,
            (({j : Fin n | P i ∈ (S j).toSet}).ncard : ℝ) ≤ (n : ℝ) / (r : ℝ) →
            ∃ ℓ : Fin t, P i ∈ convexHull ℝ (Set.range (v ℓ))) ∧
          (∀ ℓ : Fin t, ((K ℓ).card : ℝ) < (n : ℝ) / (r : ℝ)) ∧
          (∀ (ℓ : Fin t) (j : Fin n), j ∉ K ℓ →
            (∀ i : Fin m, P i ∈ convexHull ℝ (Set.range (v ℓ)) → P i ∈ (S j).toSet) ∨
            (∀ i : Fin m, P i ∈ convexHull ℝ (Set.range (v ℓ)) → P i ∉ (S j).toSet)) := by
  classical
  obtain ⟨Csamp, hCsamp_pos, hsamp⟩ := exists_shallow_sample D
  let Ccut : ℕ :=
    2 ^ D * (D + 1) * D.factorial * 6 * (D + 1) * (12 * Csamp + 2 * D + 2) ^ D + 1
  refine ⟨Ccut, by omega, fun {m n r} hn hr P S ↦ ?_⟩
  -- Step 1: perturb `S` (plus `2 D` bounding-box halfspaces) into strict general position `H`.
  obtain ⟨H, Rbox, _, hGP_H, hH_iff, hH_ne, hH_box, hbox_bd⟩ :=
    exists_general_position_halfspaces hD P S
  -- Step 2: construct `Hflip` where `j < n` is reversed (`hDot (Hflip j) x > offset ↔ x ∈ S j`)
  -- and `j ≥ n` is kept (box inequalities `≤`).
  let flipMask : Fin (n + 2 * D) → Bool := fun t ↦ decide (t.1 < n)
  let Hflip : Fin (n + 2 * D) → Halfspace D := fun t ↦
    if flipMask t then halfspaceNeg (H t) else H t
  have hGP_flip : GeneralPositionHalfspaces Hflip := generalPosition_signFlip hGP_H flipMask
  -- Step 3: apply `exists_shallow_sample` to `S_H : Fin n → Halfspace D` (`H` restricted to `< n`).
  let S_H : Fin n → Halfspace D := fun j ↦ H ⟨j.1, by omega⟩
  obtain ⟨msamp, k', R, _, hmsamp_le, hk'_le, hR_net, hR_lev⟩ := hsamp hn hr S_H
  -- Form the deduplicated sample + box finset `U ⊆ Fin (n + 2 * D)`.
  let Rset : Finset (Fin (n + 2 * D)) :=
    Finset.univ.image fun s : Fin msamp ↦ (⟨(R s).1, by omega⟩ : Fin (n + 2 * D))
  let Box : Finset (Fin (n + 2 * D)) :=
    Finset.univ.image fun k : Fin (2 * D) ↦ (⟨n + k.1, by omega⟩ : Fin (n + 2 * D))
  let U : Finset (Fin (n + 2 * D)) := Rset ∪ Box
  have hU_card : U.card ≤ msamp + 2 * D := by
    calc U.card ≤ Rset.card + Box.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin msamp)).card + (Finset.univ : Finset (Fin (2 * D))).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = msamp + 2 * D := by simp
  -- Step 4: pick a single generic direction `c` for `Hflip`.
  obtain ⟨c, hc_span, hc_dist⟩ := exists_generic_direction Hflip hGP_flip
  -- Note: `hc_span` and `hc_dist` are invariant under arbitrary sign-flips of `Hflip`!
  have hflip_arrVertex : ∀ (σ : Fin (n + 2 * D) → Bool) (I : Finset (Fin (n + 2 * D)))
      (hI : I.card = D),
      arrVertex (fun t ↦ if σ t then halfspaceNeg (Hflip t) else Hflip t)
        (generalPosition_signFlip hGP_flip σ) I hI = arrVertex Hflip hGP_flip I hI := by
    intro σ I hI
    refine eq_arrVertex hGP_flip hI fun j hj ↦ ?_
    have heq := arrVertex_eq (generalPosition_signFlip hGP_flip σ) hI hj
    by_cases hs : σ j = true
    · simp only [hs, ↓reduceIte] at heq
      rw [hDot_neg] at heq
      exact neg_inj.mp heq
    · simpa [hs] using heq
  have hflip_span : ∀ (σ : Fin (n + 2 * D) → Bool) (J : Finset (Fin (n + 2 * D))), J.card < D →
      c ∉ Submodule.span ℝ
        ((fun j ↦ (if σ j then halfspaceNeg (Hflip j) else Hflip j).normal) ''
          (J : Set (Fin (n + 2 * D)))) := by
    intro σ J hJ hmem
    apply hc_span J hJ
    have hsub : Submodule.span ℝ
        ((fun j ↦ (if σ j then halfspaceNeg (Hflip j) else Hflip j).normal) ''
          (J : Set (Fin (n + 2 * D)))) ≤
        Submodule.span ℝ ((fun j ↦ (Hflip j).normal) '' (J : Set (Fin (n + 2 * D)))) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      by_cases hs : σ j = true
      · simp only [hs, ↓reduceIte]
        have hneg : (halfspaceNeg (Hflip j)).normal = -((Hflip j).normal) :=
          funext (halfspaceNeg_normal _)
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
    exact hsub hmem
  -- Step 5: define the set of low-level points `P_low` and their sign-cells `σ_p`.
  let Plow : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    (({j : Fin n | P i ∈ (S j).toSet}).ncard : ℝ) ≤ (n : ℝ) / (r : ℝ)
  -- For any `i : Fin m`, define the sign-flip `σP i` making `P i` satisfy EVERY constraint in `U`.
  let σP : Fin m → Fin (n + 2 * D) → Bool := fun i t ↦
    decide ((Hflip t).offset < hDot (Hflip t) (P i))
  -- Key property: every `P i` (`i ∈ Plow`) has level `≤ k'` in `U` (in `Hflip`), and every point
  -- in `polyFace (H_σ i) U ∅` stays inside `Box` (hence bounded by `Rbox`)!
  let Hcell : Fin m → Fin (n + 2 * D) → Halfspace D := fun i t ↦
    if σP i t then halfspaceNeg (Hflip t) else Hflip t
  have hPi_in_cell : ∀ i : Fin m, P i ∈ polyFace (Hcell i) U ∅ := by
    intro i
    refine ⟨fun t _ ↦ ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    dsimp only [Hcell, σP]
    by_cases hgt : (Hflip t).offset < hDot (Hflip t) (P i)
    · simp only [decide_eq_true_eq.mpr hgt, ↓reduceIte]
      rw [hDot_neg, halfspaceNeg_offset]; linarith
    · simp only [decide_eq_false_iff_not.mpr hgt, Bool.false_eq_true, ↓reduceIte]
      exact not_lt.mp hgt
  have hcell_bd : ∀ (i : Fin m) (x : Fin D → ℝ), x ∈ polyFace (Hcell i) U ∅ →
      ∀ r : Fin D, |x r| ≤ Rbox := by
    intro i x hx
    refine hbox_bd x fun k ↦ ?_
    let t : Fin (n + 2 * D) := ⟨n + k.1, by omega⟩
    have htU : t ∈ U := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    have hflip_f : flipMask t = false := by simp [flipMask, t]
    have hHflip_t : Hflip t = H t := by simp [Hflip, hflip_f]
    have hlt_box : hDot (Hflip t) (P i) < (Hflip t).offset := by
      rw [hHflip_t]; exact hH_box i k
    have hσf : σP i t = false := decide_eq_false (not_lt.mpr hlt_box.le)
    have hxt := hx.1 t htU
    simp only [Hcell, hσf, Bool.false_eq_true, ↓reduceIte, hHflip_t] at hxt
    exact hxt
  -- Every vertex of `polyFace (Hcell i) U ∅` for `i ∈ Plow` belongs to `shallowVertices Hflip U
  -- k'`.
  have hcell_verts_shallow : ∀ i ∈ Plow,
      polyVertices (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U ⊆
        shallowVertices Hflip hGP_flip U k' := by
    intro i hi I hI
    have hIU : I ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).1
    have hIcard : I.card = D := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    have hfeas : ∀ t ∈ U, hDot (Hcell i t) (arrVertex (Hcell i)
        (generalPosition_signFlip hGP_flip (σP i)) I hIcard) ≤ (Hcell i t).offset := by
      have h := (Finset.mem_filter.mp hI).2; simp only [hIcard, ↓reduceDIte] at h; exact h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hIU, hIcard⟩, ?_⟩
    simp only [hIcard, ↓reduceDIte]
    -- Every `t ∈ U` violated by `v_I` in `Hflip` MUST have `σP i t = true`, hence `t ∈ Rset` and
    -- `P i ∈ (S_H t).toSet`!
    have hsub_viol : (U.filter fun t ↦ (Hflip t).offset < hDot (Hflip t)
          (arrVertex Hflip hGP_flip I hIcard)) ⊆
        (Finset.univ.filter fun s : Fin msamp ↦ P i ∈ (S_H (R s)).toSet).image
          (fun s : Fin msamp ↦ (⟨(R s).1, by omega⟩ : Fin (n + 2 * D))) := by
      intro t ht
      obtain ⟨htU, hgt⟩ := Finset.mem_filter.mp ht
      have hσt : σP i t = true := by
        by_contra hnf
        have hfalse : σP i t = false := Bool.eq_false_iff.mpr hnf
        have hf := hfeas t htU
        rw [hflip_arrVertex (σP i) I hIcard] at hf
        simp only [Hcell, hfalse, Bool.false_eq_true, ↓reduceIte] at hf
        linarith
      have hgtP : (Hflip t).offset < hDot (Hflip t) (P i) := of_decide_eq_true hσt
      have ht_lt : t.1 < n := by
        by_contra hge; push Not at hge
        have hf : flipMask t = false := by simp [flipMask, show ¬ t.1 < n by omega]
        have hHft : Hflip t = H t := by simp [Hflip, hf]
        rw [hHft] at hgtP
        have hk : t.1 - n < 2 * D := by omega
        let k0 : Fin (2 * D) := ⟨t.1 - n, hk⟩
        have hteq : t = ⟨n + k0.1, by omega⟩ := Fin.ext (by dsimp [k0]; omega)
        rw [hteq, hDot_eq_sum] at hgtP
        linarith [hH_box i k0]
      have htR : t ∈ Rset := by
        rcases Finset.mem_union.mp htU with hR | hB
        · exact hR
        · exfalso
          obtain ⟨k, _, hkeq⟩ := Finset.mem_image.mp hB
          have : t.1 = n + k.1 := congrArg Fin.val hkeq.symm
          omega
      obtain ⟨s, _, hseq⟩ := Finset.mem_image.mp htR
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩, hseq⟩
      have hflip_t : flipMask t = true := by simp [flipMask, ht_lt]
      have hHft : Hflip t = halfspaceNeg (H t) := by simp [Hflip, hflip_t]
      rw [hHft, hDot_neg, halfspaceNeg_offset] at hgtP
      have hle : hDot (H t) (P i) ≤ (H t).offset := by linarith
      have hteq : t = ⟨(R s).1, by omega⟩ := hseq.symm
      rw [hteq] at hle
      exact hle
    have hlow_H : (({j : Fin n | P i ∈ (S_H j).toSet}).ncard : ℝ) ≤
        (n : ℝ) / (r : ℝ) := by
      have heq : {j : Fin n | P i ∈ (S_H j).toSet} = {j : Fin n | P i ∈ (S j).toSet} := by
        ext j; exact hH_iff i j
      rw [heq]
      exact (Finset.mem_filter.mp hi).2
    have hcnt_eq : (Finset.univ.filter fun s : Fin msamp ↦ P i ∈ (S_H (R s)).toSet).card =
        ({s : Fin msamp | P i ∈ (S_H (R s)).toSet}).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext s; simp
    calc (U.filter fun t ↦ (Hflip t).offset < hDot (Hflip t)
            (arrVertex Hflip hGP_flip I hIcard)).card
        ≤ ((Finset.univ.filter fun s : Fin msamp ↦ P i ∈ (S_H (R s)).toSet).image
            (fun s : Fin msamp ↦ (⟨(R s).1, by omega⟩ : Fin (n + 2 * D)))).card :=
          Finset.card_le_card hsub_viol
      _ ≤ (Finset.univ.filter fun s : Fin msamp ↦ P i ∈ (S_H (R s)).toSet).card :=
          Finset.card_image_le
      _ = ({s : Fin msamp | P i ∈ (S_H (R s)).toSet}).ncard := hcnt_eq
      _ ≤ k' := hR_lev (P i) hlow_H
  -- Step 6: build the finite family of simplices covering all `i ∈ Plow`!
  -- Each simplex is produced by `bottomVertex_triangulation_face` for some `i ∈ Plow`, so it is
  -- UNIQUELY determined by the triple `(I_leaf ∈ shallowVertices, signs_on_I_leaf : Fin D → Bool,
  -- chain : List (Fin (n + 2 * D)))`!
  -- Even simpler: index our cutting directly over the Finset of triples
  -- `(I_leaf, σ_I, chain)` where `I_leaf ∈ shallowVertices`, `σ_I : Fin D → Bool`, and `chain`
  -- is a nodup list of length `≤ D` in `I_leaf` — wait: to reconstruct `verts` directly from
  -- `(I_leaf, σ_I, chain)`, observe that `σP i` on EVERY `t ∈ U \ I_leaf` is UNIQUELY determined
  -- by `arrVertex Hflip hGP_flip I_leaf` (because `arrVertex` is strictly off `∂(Hflip t)` and
  -- lies in `polyFace (Hcell i) U ∅`!!).
  let σOfVertex : (I : Finset (Fin (n + 2 * D))) → (hI : I.card = D) →
      (Fin D → Bool) → (Fin (n + 2 * D) → Bool) := fun I hI b t ↦
    if ht : t ∈ I then
      b ((I.equivFin.trans (finCongr hI)) ⟨t, ht⟩)
    else
      decide ((Hflip t).offset < hDot (Hflip t) (arrVertex Hflip hGP_flip I hI))
  have hσ_agree : ∀ (i : Fin m) (I : Finset (Fin (n + 2 * D))) (hI : I.card = D),
      I ∈ polyVertices (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U →
      ∃ b : Fin D → Bool, ∀ t ∈ U, σOfVertex I hI b t = σP i t := by
    intro i I hI hIpoly
    let e : I ≃ Fin D := I.equivFin.trans (finCongr hI)
    let b : Fin D → Bool := fun q ↦ σP i (e.symm q).1
    refine ⟨b, fun t htU ↦ ?_⟩
    dsimp only [σOfVertex]
    by_cases htI : t ∈ I
    · simp only [htI, ↓reduceDIte]
      dsimp only [b]
      have : (e.symm (e ⟨t, htI⟩)).1 = t := by simp
      rw [this]
    · simp only [htI, ↓reduceDIte]
      have hfeas : hDot (Hcell i t) (arrVertex Hflip hGP_flip I hI) ≤ (Hcell i t).offset := by
        have h := (Finset.mem_filter.mp hIpoly).2
        simp only [hI, ↓reduceDIte] at h
        have h' := h t htU
        rwa [hflip_arrVertex (σP i) I hI] at h'
      have hne := arrVertex_not_on_other hGP_flip hI htI
      cases hσ : σP i t
      · simp only [Hcell, hσ, Bool.false_eq_true, ↓reduceIte] at hfeas
        exact decide_eq_false (not_lt.mpr hfeas)
      · simp only [Hcell, hσ, ↓reduceIte] at hfeas
        rw [hDot_neg, halfspaceNeg_offset] at hfeas
        have hgt : (Hflip t).offset < hDot (Hflip t) (arrVertex Hflip hGP_flip I hI) :=
          lt_of_le_of_ne (by linarith) hne.symm
        exact decide_eq_true hgt
  -- Now collect the finite set of active triples `(I, b, chain)` realized by some `i ∈ Plow`!
  -- Each `i ∈ Plow` produces ONE `(I_leaf, b, chain)` via `bottomVertex_triangulation_face`!
  -- Wait: even cleaner — just collect the Finset `ValidCells` of triples `(I, b, chain)` that
  -- actually come from some `i ∈ Plow`! Wait: `Plow` could be HUGE (`m` points), so to bound
  -- the number of DISTINCT simplices independently of `m`, we take the IMAGE of `Plow` in the
  -- space of triples `Σ I : shallowVertices, (Fin D → Bool) × List (Fin (n + 2 * D))`, whose
  -- cardinality is AT MOST `|shallowVertices| * 2^D * (D + 1) * D!`!
  let SV := shallowVertices Hflip hGP_flip U k'
  -- For each `i ∈ Plow`, obtain its triangulating simplex triple `(I_i, b_i, chain_i)`.
  have htri_P : ∀ i ∈ Plow,
      ∃ (I : Finset (Fin (n + 2 * D))) (hI : I.card = D) (b : Fin D → Bool)
        (chain : List (Fin (n + 2 * D))),
        I ∈ SV ∧ chain.Nodup ∧ chain.length ≤ D ∧ (∀ j ∈ chain, j ∈ I) ∧
        (∀ t ∈ U, σOfVertex I hI b t = σP i t) ∧
        let H_ib : Fin (n + 2 * D) → Halfspace D := fun t ↦
          if σOfVertex I hI b t then halfspaceNeg (Hflip t) else Hflip t
        let verts : Fin (D + 1) → (Fin D → ℝ) := fun q ↦
          let Fq := (chain.take q.1).toFinset
          let Iq := faceBottomVertex H_ib (generalPosition_signFlip hGP_flip (σOfVertex I hI b))
            U Fq c
          if hq : Iq.card = D then
            arrVertex H_ib (generalPosition_signFlip hGP_flip (σOfVertex I hI b)) Iq hq
          else 0
        (∀ q : Fin (D + 1), verts q ∈ polyFace (Hcell i) U ∅) ∧
        P i ∈ convexHull ℝ (Set.range verts) := by
    intro i hi
    have hc_dist_i : ∀ I₁ I₂ : Finset (Fin (n + 2 * D)), (h1 : I₁.card = D) → (h2 : I₂.card = D) →
        I₁ ≠ I₂ →
        ∑ r : Fin D, c r * arrVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) I₁ h1 r ≠
        ∑ r : Fin D, c r * arrVertex (Hcell i)
          (generalPosition_signFlip hGP_flip (σP i)) I₂ h2 r := by
      intro I₁ I₂ h1 h2 hne
      rw [hflip_arrVertex (σP i) I₁ h1, hflip_arrVertex (σP i) I₂ h2]
      exact hc_dist I₁ I₂ h1 h2 hne
    obtain ⟨I, chain, hIpoly, _, hnd, hlen, hchin, hvG, hPhull⟩ :=
      bottomVertex_triangulation_face (generalPosition_signFlip hGP_flip (σP i)) U
        (hcell_bd i) (hflip_span (σP i)) hc_dist_i D ∅ (Finset.empty_subset _) (by simp)
        (P i) (hPi_in_cell i)
    have hIcard : I.card = D := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hIpoly).1).2
    have hISV : I ∈ SV := hcell_verts_shallow i hi hIpoly
    obtain ⟨b, hb_eq⟩ := hσ_agree i I hIcard hIpoly
    -- Because `σOfVertex I hIcard b` agrees with `σP i` on all of `U`, `H_ib` agrees with `Hcell i`
    -- on all of `U`, so `polyFace`, `polyVertices`, and `faceBottomVertex` on `U` are IDENTICAL!
    let σ' := σOfVertex I hIcard b
    let H_ib : Fin (n + 2 * D) → Halfspace D := fun t ↦
      if σ' t then halfspaceNeg (Hflip t) else Hflip t
    have hH_eq : ∀ t ∈ U, H_ib t = Hcell i t := fun t htU ↦ by
      simp only [H_ib, Hcell, σ', hb_eq t htU]
    have hface_eq : ∀ Fq : Finset (Fin (n + 2 * D)), Fq ⊆ U →
        polyFace H_ib U Fq = polyFace (Hcell i) U Fq := fun Fq hFqU ↦ by
      ext x; simp only [polyFace, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun t ht ↦ hH_eq t ht ▸ h1 t ht, fun t ht ↦ hH_eq t (hFqU ht) ▸ h2 t ht⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun t ht ↦ (hH_eq t ht).symm ▸ h1 t ht,
          fun t ht ↦ (hH_eq t (hFqU ht)).symm ▸ h2 t ht⟩
    have hpolyV_eq : polyVertices H_ib (generalPosition_signFlip hGP_flip σ') U =
        polyVertices (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U := by
      ext J
      simp only [mem_polyVertices_iff]
      constructor
      · rintro ⟨hJU, hJcard, hfeas⟩
        refine ⟨hJU, hJcard, fun t ht ↦ ?_⟩
        have h1 := hfeas t ht
        rw [hflip_arrVertex σ' J hJcard, hH_eq t ht] at h1
        rwa [hflip_arrVertex (σP i) J hJcard]
      · rintro ⟨hJU, hJcard, hfeas⟩
        refine ⟨hJU, hJcard, fun t ht ↦ ?_⟩
        have h1 := hfeas t ht
        rw [hflip_arrVertex (σP i) J hJcard, ← hH_eq t ht] at h1
        rwa [hflip_arrVertex σ' J hJcard]
    have hbot_eq : ∀ q : Fin (D + 1),
        faceBottomVertex H_ib (generalPosition_signFlip hGP_flip σ') U (chain.take q.1).toFinset c =
        faceBottomVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U
          (∅ ∪ (chain.take q.1).toFinset) c := by
      intro q
      let Fq := (chain.take q.1).toFinset
      have hFqU : Fq ⊆ U := by
        intro j hj
        have hjch : j ∈ chain := List.mem_of_mem_take (List.mem_toFinset.mp hj)
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hIpoly).1).1 (hchin j hjch).1
      have hEq1 : (∅ ∪ Fq) = Fq := Finset.empty_union _
      rw [hEq1]
      dsimp only [faceBottomVertex]
      have hprop_iff : ∀ J : Finset (Fin (n + 2 * D)),
          (J ∈ polyVertices H_ib (generalPosition_signFlip hGP_flip σ') U ∧ Fq ⊆ J ∧
            ∃ hJ : J.card = D,
              arrVertex H_ib (generalPosition_signFlip hGP_flip σ') J hJ ∈ polyFace H_ib U Fq ∧
              ∀ y ∈ polyFace H_ib U Fq,
                ∑ r : Fin D, c r * arrVertex H_ib (generalPosition_signFlip hGP_flip σ') J hJ r ≤
                ∑ r : Fin D, c r * y r) ↔
          (J ∈ polyVertices (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U ∧ Fq ⊆ J ∧
            ∃ hJ : J.card = D,
              arrVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) J hJ ∈
                polyFace (Hcell i) U Fq ∧
              ∀ y ∈ polyFace (Hcell i) U Fq,
                ∑ r : Fin D, c r *
                  arrVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) J hJ r ≤
                ∑ r : Fin D, c r * y r) := by
        intro J
        rw [hpolyV_eq, hface_eq Fq hFqU]
        constructor
        · rintro ⟨h1, h2, hJ, h3, h4⟩
          rw [hflip_arrVertex σ' J hJ] at h3 h4
          refine ⟨h1, h2, hJ, ?_, ?_⟩
          · rwa [hflip_arrVertex (σP i) J hJ]
          · intro y hy; rw [hflip_arrVertex (σP i) J hJ]; exact h4 y hy
        · rintro ⟨h1, h2, hJ, h3, h4⟩
          rw [hflip_arrVertex (σP i) J hJ] at h3 h4
          refine ⟨h1, h2, hJ, ?_, ?_⟩
          · rwa [hflip_arrVertex σ' J hJ]
          · intro y hy; rw [hflip_arrVertex σ' J hJ]; exact h4 y hy
      split_ifs with h1 h2 h2
      · have hsp1 := (hprop_iff (Classical.choose h1)).mp (Classical.choose_spec h1)
        have hsp2 := Classical.choose_spec h2
        have hne_Fq : (polyFace (Hcell i) U Fq).Nonempty := by
          obtain ⟨_, _, hJ, hmem, _⟩ := hsp2; exact ⟨_, hmem⟩
        have huniq := exists_unique_face_bottom_vertex (generalPosition_signFlip hGP_flip (σP i))
          U Fq hFqU (hcell_bd i) (hflip_span (σP i)) hc_dist_i hne_Fq
        exact huniq.unique hsp1 hsp2
      · exact (h2 (let ⟨J, hJ⟩ := h1; ⟨J, (hprop_iff J).mp hJ⟩)).elim
      · exact (h1 (let ⟨J, hJ⟩ := h2; ⟨J, (hprop_iff J).mpr hJ⟩)).elim
      · rfl
    have hEq_if : ∀ {A B : Finset (Fin (n + 2 * D))}, A = B →
        (if hq : A.card = D then
          arrVertex H_ib (generalPosition_signFlip hGP_flip σ') A hq else 0) =
        (if hq : B.card = D then
          arrVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) B hq else 0) := by
      rintro A _ rfl
      split_ifs with hq
      · rw [hflip_arrVertex σ' A hq, hflip_arrVertex (σP i) A hq]
      · rfl
    have hverts_eq : (fun q : Fin (D + 1) ↦
          let Fq := (chain.take q.1).toFinset
          let Iq := faceBottomVertex H_ib (generalPosition_signFlip hGP_flip σ') U Fq c
          if hq : Iq.card = D then
            arrVertex H_ib (generalPosition_signFlip hGP_flip σ') Iq hq else 0) =
        (fun q : Fin (D + 1) ↦
          let Fq := ∅ ∪ (chain.take q.1).toFinset
          let Iq := faceBottomVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) U Fq c
          if hq : Iq.card = D then
            arrVertex (Hcell i) (generalPosition_signFlip hGP_flip (σP i)) Iq hq else 0) := by
      funext q
      exact hEq_if (hbot_eq q)
    refine ⟨I, hIcard, b, chain, hISV, hnd, hlen, fun j hj ↦ (hchin j hj).1, hb_eq, ?_, ?_⟩
    · intro q
      rw [hverts_eq]
      exact hvG q
    · rw [hverts_eq]
      exact hPhull
  -- Collect the deduplicated Finset of realized triples `(I, b, chain)`!
  let keyOf : (i : Fin m) → i ∈ Plow →
      Finset (Fin (n + 2 * D)) × (Fin D → Bool) × List (Fin (n + 2 * D)) := fun i hi ↦
    let h1 := htri_P i hi
    (Classical.choose h1,
     Classical.choose (Classical.choose_spec (Classical.choose_spec h1)),
     Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1))))
  let Keys : Finset (Finset (Fin (n + 2 * D)) × (Fin D → Bool) × List (Fin (n + 2 * D))) :=
    Plow.attach.image fun p ↦ keyOf p.1 p.2
  -- Bound `Keys.card ≤ SV.card * 2^D * (D + 1) * D!`!
  have hKeys_card : Keys.card ≤ SV.card * (2 ^ D * ((D + 1) * D.factorial)) := by
    have hlist : ∀ I ∈ SV, ∃ S : Finset (List (Fin (n + 2 * D))),
        (∀ L : List (Fin (n + 2 * D)), L.Nodup → L.length ≤ D → (∀ a ∈ L, a ∈ I) → L ∈ S) ∧
        S.card ≤ (D + 1) * D.factorial := fun I hI ↦
      card_nodup_lists_in_finset_le I (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    let BigSet : Finset (Finset (Fin (n + 2 * D)) × (Fin D → Bool) × List (Fin (n + 2 * D))) :=
      SV.biUnion fun I ↦
        if hI : I ∈ SV then
          ((Finset.univ : Finset (Fin D → Bool)) ×ˢ Classical.choose (hlist I hI)).image
            fun q ↦ (I, q.1, q.2)
        else ∅
    have hsub : Keys ⊆ BigSet := by
      intro x hx
      obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hx
      have hsp := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (htri_P i hi))))
      obtain ⟨hISV, hnd, hlen, hchin, _, _, _⟩ := hsp
      refine Finset.mem_biUnion.mpr ⟨_, hISV, ?_⟩
      simp only [hISV, ↓reduceDIte]
      refine Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (Classical.choose_spec (hlist _ hISV)).1 _ hnd hlen hchin⟩, rfl⟩
    calc Keys.card
        ≤ BigSet.card := Finset.card_le_card hsub
      _ ≤ ∑ I ∈ SV, (if hI : I ∈ SV then
            (((Finset.univ : Finset (Fin D → Bool)) ×ˢ Classical.choose (hlist I hI)).image
              fun q ↦ (I, q.1, q.2)).card else 0) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun I hI ↦ ?_)
          simp only [hI, ↓reduceDIte, le_rfl]
      _ ≤ ∑ _I ∈ SV, 2 ^ D * ((D + 1) * D.factorial) := by
          refine Finset.sum_le_sum fun I hI ↦ ?_
          simp only [hI, ↓reduceDIte]
          calc (((Finset.univ : Finset (Fin D → Bool)) ×ˢ Classical.choose (hlist I hI)).image
                  fun q ↦ (I, q.1, q.2)).card
              ≤ ((Finset.univ : Finset (Fin D → Bool)) ×ˢ Classical.choose (hlist I hI)).card :=
                Finset.card_image_le
            _ = (Finset.univ : Finset (Fin D → Bool)).card * (Classical.choose (hlist I hI)).card :=
                Finset.card_product _ _
            _ ≤ 2 ^ D * ((D + 1) * D.factorial) := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
                exact Nat.mul_le_mul_left _ (Classical.choose_spec (hlist I hI)).2
      _ = SV.card * (2 ^ D * ((D + 1) * D.factorial)) := by simp
  -- Bound `SV.card` in terms of `r ^ (D / 2) * (Nat.log 2 r + 1) ^ D`!
  let Lr : ℕ := Nat.log 2 r + 1
  have hSV_card : (SV.card : ℝ) ≤
      6 * (D + 1 : ℝ) * ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) *
        ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
    have hcs := card_shallowVertices_le Hflip hGP_flip U k'
    have hU_le : (U.card : ℝ) ≤ (Csamp + 2 * D : ℝ) * (r : ℝ) * (Lr : ℝ) := by
      have h1 : U.card ≤ Csamp * r * Lr + 2 * D := hU_card.trans (by dsimp only [Lr]; omega)
      have h2 : 1 ≤ r * Lr := by
        have : 1 ≤ Lr := by dsimp only [Lr]; omega
        nlinarith
      have h3 : Csamp * r * Lr + 2 * D ≤ (Csamp + 2 * D) * r * Lr := by nlinarith
      exact_mod_cast h1.trans h3
    have hk_le : (k' : ℝ) + 1 ≤ (10 * Csamp + 1 : ℝ) * (Lr : ℝ) := by
      have h1 : 1 ≤ Lr := by dsimp only [Lr]; omega
      have h2 : k' + 1 ≤ (10 * Csamp + 1) * Lr := by dsimp only [Lr]; nlinarith [hk'_le]
      exact_mod_cast h2
    have hterm : ∀ j ∈ Finset.range (D / 2 + 1),
        (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j) ≤
          ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
      intro j hj
      have hj_le : j ≤ D / 2 := by have := Finset.mem_range.mp hj; omega
      have hjD : j ≤ D := by omega
      have hch_le : (U.card.choose j : ℝ) ≤ (U.card : ℝ) ^ j := by
        have hchN : U.card.choose j ≤ U.card ^ j := by
          have h1 : U.card.choose j ≤ U.card.descFactorial j := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
          exact h1.trans (Nat.descFactorial_le_pow U.card j)
        exact_mod_cast hchN
      have hU_pow : (U.card : ℝ) ^ j ≤
          ((12 * Csamp + 2 * D + 2 : ℝ) ^ j) * ((r : ℝ) ^ j) * ((Lr : ℝ) ^ j) := by
        calc (U.card : ℝ) ^ j
            ≤ ((Csamp + 2 * D : ℝ) * (r : ℝ) * (Lr : ℝ)) ^ j :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le j
          _ ≤ ((12 * Csamp + 2 * D + 2 : ℝ) * (r : ℝ) * (Lr : ℝ)) ^ j := by
              refine pow_le_pow_left₀ (by positivity) ?_ j
              have : (Csamp + 2 * D : ℝ) ≤ (12 * Csamp + 2 * D + 2 : ℝ) := by
                have : (0 : ℝ) ≤ Csamp := Nat.cast_nonneg _; linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = ((12 * Csamp + 2 * D + 2 : ℝ) ^ j) * ((r : ℝ) ^ j) * ((Lr : ℝ) ^ j) := by
              rw [mul_pow, mul_pow]
      have hk_pow : ((k' : ℝ) + 1) ^ (D - j) ≤
          ((12 * Csamp + 2 * D + 2 : ℝ) ^ (D - j)) * ((Lr : ℝ) ^ (D - j)) := by
        calc ((k' : ℝ) + 1) ^ (D - j)
            ≤ ((10 * Csamp + 1 : ℝ) * (Lr : ℝ)) ^ (D - j) :=
              pow_le_pow_left₀ (by positivity) hk_le (D - j)
          _ ≤ ((12 * Csamp + 2 * D + 2 : ℝ) * (Lr : ℝ)) ^ (D - j) := by
              refine pow_le_pow_left₀ (by positivity) ?_ (D - j)
              have : (10 * Csamp + 1 : ℝ) ≤ (12 * Csamp + 2 * D + 2 : ℝ) := by
                have h1 : (0 : ℝ) ≤ Csamp := Nat.cast_nonneg _
                have h2 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
                linarith
              exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
          _ = ((12 * Csamp + 2 * D + 2 : ℝ) ^ (D - j)) * ((Lr : ℝ) ^ (D - j)) := mul_pow _ _ _
      have hr_pow : (r : ℝ) ^ j ≤ (r : ℝ) ^ (D / 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) hj_le
      calc (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j)
          ≤ (((12 * Csamp + 2 * D + 2 : ℝ) ^ j) * ((r : ℝ) ^ j) * ((Lr : ℝ) ^ j)) *
              (((12 * Csamp + 2 * D + 2 : ℝ) ^ (D - j)) * ((Lr : ℝ) ^ (D - j))) :=
            mul_le_mul (hch_le.trans hU_pow) hk_pow (by positivity) (by positivity)
        _ = ((12 * Csamp + 2 * D + 2 : ℝ) ^ (j + (D - j))) * ((r : ℝ) ^ j) *
              ((Lr : ℝ) ^ (j + (D - j))) := by rw [pow_add, pow_add]; ring
        _ = ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ j) * ((Lr : ℝ) ^ D) := by
            rw [Nat.add_sub_cancel' hjD]
        _ ≤ ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
            have h1 := mul_le_mul_of_nonneg_left hr_pow (by positivity :
              0 ≤ (12 * Csamp + 2 * D + 2 : ℝ) ^ D)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (SV.card : ℝ)
        ≤ 6 * ∑ j ∈ Finset.range (D / 2 + 1), (U.card.choose j : ℝ) * ((k' : ℝ) + 1) ^ (D - j) :=
          hcs
      _ ≤ 6 * ∑ _j ∈ Finset.range (D / 2 + 1),
            ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = 6 * ((D / 2 + 1 : ℕ) : ℝ) *
            ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
          simp; ring
      _ ≤ 6 * (D + 1 : ℝ) *
            ((12 * Csamp + 2 * D + 2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
          have hle : ((D / 2 + 1 : ℕ) : ℝ) ≤ (D + 1 : ℝ) := by
            exact_mod_cast (by omega : D / 2 + 1 ≤ D + 1)
          have h1 : 6 * ((D / 2 + 1 : ℕ) : ℝ) ≤ 6 * (D + 1 : ℝ) := by linarith
          have h2 : 0 ≤ ((12 * Csamp + 2 * D +
            2 : ℝ) ^ D) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
            positivity
          nlinarith
  -- Step 7: index the final cutting over `Fin Keys.card`!
  let t : ℕ := Keys.card
  let eK : Fin t ≃ Keys := Keys.equivFin.symm
  let vSimp : Fin t → Fin (D + 1) → (Fin D → ℝ) := fun ℓ ↦
    let key := (eK ℓ).1
    let I := key.1
    let b := key.2.1
    let chain := key.2.2
    if hI : I.card = D then
      let H_ib : Fin (n + 2 * D) → Halfspace D := fun s ↦
        if σOfVertex I hI b s then halfspaceNeg (Hflip s) else Hflip s
      fun q ↦
        let Fq := (chain.take q.1).toFinset
        let Iq := faceBottomVertex H_ib (generalPosition_signFlip hGP_flip (σOfVertex I hI b))
          U Fq c
        if hq : Iq.card = D then
          arrVertex H_ib (generalPosition_signFlip hGP_flip (σOfVertex I hI b)) Iq hq
        else 0
    else fun _ ↦ 0
  let Kconf : Fin t → Finset (Fin n) := fun ℓ ↦
    Finset.univ.filter fun j : Fin n ↦
      (∃ q : Fin (D + 1), hDot (S_H j) (vSimp ℓ q) < (S_H j).offset) ∧
      (∃ q : Fin (D + 1), (S_H j).offset < hDot (S_H j) (vSimp ℓ q))
  refine ⟨t, vSimp, Kconf, ?_, ?_, ?_, ?_⟩
  · -- Cardinality bound `t ≤ Ccut * r ^ (D / 2) * Lr ^ D`.
    have ht_real : (t : ℝ) ≤ (Ccut : ℝ) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
      have h1 : (t : ℝ) ≤ (SV.card : ℝ) * ((2 ^ D * ((D + 1) * D.factorial) : ℕ) : ℝ) := by
        exact_mod_cast hKeys_card
      have h2 := mul_le_mul_of_nonneg_right hSV_card (Nat.cast_nonneg (2 ^ D * ((D +
        1) * D.factorial)))
      have h3 : (t : ℝ) ≤
          ((2 ^ D * (D + 1) * D.factorial * 6 * (D + 1) * (12 * Csamp + 2 * D + 2) ^ D : ℕ) : ℝ) *
            ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
        calc (t : ℝ) ≤ _ := h1.trans h2
          _ = ((2 ^ D * (D + 1) * D.factorial * 6 * (D + 1) *
                (12 * Csamp + 2 * D + 2) ^ D : ℕ) : ℝ) *
                ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by push_cast; ring
      have h4 : ((2 ^ D * (D + 1) * D.factorial * 6 * (D + 1) *
            (12 * Csamp + 2 * D + 2) ^ D : ℕ) : ℝ) ≤ (Ccut : ℝ) := by
        exact_mod_cast (by dsimp only [Ccut]; omega)
      calc (t : ℝ) ≤ _ := h3
        _ ≤ (Ccut : ℝ) * ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by
            have hnn : 0 ≤ ((r : ℝ) ^ (D / 2)) * ((Lr : ℝ) ^ D) := by positivity
            nlinarith
    exact_mod_cast ht_real
  · -- Covering of every low-level point `i ∈ Plow`.
    intro i hi_low
    have hi : i ∈ Plow := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_low⟩
    have hkey_mem : keyOf i hi ∈ Keys :=
      Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    let ℓ : Fin t := eK.symm ⟨keyOf i hi, hkey_mem⟩
    refine ⟨ℓ, ?_⟩
    have hsp := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (htri_P i hi))))
    have hIcard : (keyOf i hi).1.card = D := Classical.choose (Classical.choose_spec (htri_P i hi))
    have hveq : vSimp ℓ = fun q ↦
        let Fq := ((keyOf i hi).2.2.take q.1).toFinset
        let H_ib : Fin (n + 2 * D) → Halfspace D := fun s ↦
          if σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1 s then halfspaceNeg (Hflip s)
          else Hflip s
        let Iq := faceBottomVertex H_ib
          (generalPosition_signFlip hGP_flip (σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1))
          U Fq c
        if hq : Iq.card = D then
          arrVertex H_ib
            (generalPosition_signFlip hGP_flip (σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1))
            Iq hq
        else 0 := by
      have hk_eq : (eK ℓ).1 = keyOf i hi :=
        congrArg Subtype.val (eK.apply_symm_apply ⟨keyOf i hi, hkey_mem⟩)
      dsimp only [vSimp]
      rw [hk_eq]
      simp only [hIcard, ↓reduceDIte]
    rw [hveq]
    exact hsp.2.2.2.2.2.2
  · -- Conflict-list size bound `< n / r` (from `hR_net`, since no sample separates `vSimp ℓ`).
    intro ℓ
    by_contra hge
    push Not at hge
    -- By `hR_net`, some sample halfspace `S_H (R s)` strictly separates `vSimp ℓ`!
    have hge' : (n : ℝ) / (r : ℝ) ≤ (({j : Fin n |
        (∃ q : Fin (D + 1), ∑ i : Fin D, (S_H j).normal i * vSimp ℓ q i < (S_H j).offset) ∧
        (∃ q : Fin (D + 1), (S_H j).offset < ∑ i : Fin D, (S_H j).normal i * vSimp ℓ q i)}).ncard :
        ℝ) := by
      have hce : (Kconf ℓ).card = ({j : Fin n |
          (∃ q : Fin (D + 1), ∑ i : Fin D, (S_H j).normal i * vSimp ℓ q i < (S_H j).offset) ∧
          (∃ q : Fin (D +
            1), (S_H j).offset < ∑ i : Fin D, (S_H j).normal i * vSimp ℓ q i)}).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1; ext j
        rw [Set.mem_toFinset]
        exact Finset.mem_filter.trans (by simp [hDot_eq_sum])
      rw [← hce]; exact hge
    obtain ⟨s, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := hR_net (vSimp ℓ) hge'
    -- Recover a witness point `i ∈ Plow` that generated `(eK ℓ).1`!
    obtain ⟨⟨i, hi⟩, _, hkey_eq⟩ := Finset.mem_image.mp (eK ℓ).2
    have hsp := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (htri_P i hi))))
    have hIcard : (keyOf i hi).1.card = D := Classical.choose (Classical.choose_spec (htri_P i hi))
    have hv_in_cell : ∀ q : Fin (D + 1), vSimp ℓ q ∈ polyFace (Hcell i) U ∅ := by
      intro q
      have hv_eq : vSimp ℓ = fun q ↦
          let Fq := ((keyOf i hi).2.2.take q.1).toFinset
          let H_ib : Fin (n + 2 * D) → Halfspace D := fun s ↦
            if σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1 s then halfspaceNeg (Hflip s)
            else Hflip s
          let Iq := faceBottomVertex H_ib
            (generalPosition_signFlip hGP_flip (σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1))
            U Fq c
          if hq : Iq.card = D then
            arrVertex H_ib
              (generalPosition_signFlip hGP_flip (σOfVertex (keyOf i hi).1 hIcard (keyOf i hi).2.1))
              Iq hq
          else 0 := by
        dsimp only [vSimp]
        rw [← hkey_eq]
        simp only [hIcard, ↓reduceDIte]
      rw [hv_eq]
      exact hsp.2.2.2.2.2.1 q
    let t0 : Fin (n + 2 * D) := ⟨(R s).1, by omega⟩
    have ht0U : t0 ∈ U := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
    have h1 := (hv_in_cell q1).1 t0 ht0U
    have h2 := (hv_in_cell q2).1 t0 ht0U
    have hflip_t0 : flipMask t0 = true := by simp [flipMask, t0]
    have hHft0 : Hflip t0 = halfspaceNeg (S_H (R s)) := by
      simp [Hflip, hflip_t0, S_H, t0]
    cases hσ : σP i t0
    · simp only [Hcell, hσ, Bool.false_eq_true, ↓reduceIte, hHft0] at h1
      rw [hDot_neg, halfspaceNeg_offset] at h1
      have : (S_H (R s)).offset ≤ hDot (S_H (R s)) (vSimp ℓ q1) := by linarith
      linarith [show hDot (S_H (R s)) (vSimp ℓ q1) < (S_H (R s)).offset from hq1]
    · simp only [Hcell, hσ, ↓reduceIte, hHft0] at h2
      rw [hDot_neg, hDot_neg, halfspaceNeg_offset, halfspaceNeg_offset] at h2
      have : hDot (S_H (R s)) (vSimp ℓ q2) ≤ (S_H (R s)).offset := by linarith
      linarith [show (S_H (R s)).offset < hDot (S_H (R s)) (vSimp ℓ q2) from hq2]
  · -- Non-conflicting halfspaces `j ∉ Kconf ℓ`: either all `P i ∈ Δ_ℓ` are inside `S j`, or none!
    intro ℓ j hj
    have hnot : ¬ ((∃ q : Fin (D + 1), hDot (S_H j) (vSimp ℓ q) < (S_H j).offset) ∧
        (∃ q : Fin (D + 1), (S_H j).offset < hDot (S_H j) (vSimp ℓ q))) := by
      intro h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    let L : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ hDot (S_H j) x
        map_add' := fun x y ↦ by simp [hDot_eq_sum, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [hDot_eq_sum, mul_left_comm, Finset.mul_sum] }
    by_cases hgt : ∃ q : Fin (D + 1), (S_H j).offset < hDot (S_H j) (vSimp ℓ q)
    · -- No vertex has `< offset`, so all vertices have `≥ offset`, hence all `x ∈ Δ_ℓ` have `≥`.
      have hge_v : ∀ q : Fin (D + 1), (S_H j).offset ≤ hDot (S_H j) (vSimp ℓ q) := by
        intro q
        by_contra hlt
        exact hnot ⟨⟨q, not_le.mp hlt⟩, hgt⟩
      right
      intro i hi_hull hiS
      have hconv : Convex ℝ {x : Fin D → ℝ | (S_H j).offset ≤ L x} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        have h1 := mul_le_mul_of_nonneg_left hx ha
        have h2 := mul_le_mul_of_nonneg_left hy hb
        have h3 : a * (S_H j).offset + b * (S_H j).offset = (S_H j).offset := by
          rw [← add_mul, hab, one_mul]
        linarith
      have hsub : convexHull ℝ (Set.range (vSimp ℓ)) ⊆ {x | (S_H j).offset ≤ L x} :=
        convexHull_min (by rintro _ ⟨q, rfl⟩; exact hge_v q) hconv
      have hge_Pi : (S_H j).offset ≤ hDot (S_H j) (P i) := hsub hi_hull
      have hle_Pi : hDot (S_H j) (P i) ≤ (S_H j).offset := (hH_iff i j).mpr hiS
      exact hH_ne i j (le_antisymm hle_Pi hge_Pi)
    · -- All vertices have `≤ offset`, so all `x ∈ Δ_ℓ` have `≤ offset` and lie in `S j`.
      push Not at hgt
      left
      intro i hi_hull
      have hconv : Convex ℝ {x : Fin D → ℝ | L x ≤ (S_H j).offset} := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        have h1 := mul_le_mul_of_nonneg_left hx ha
        have h2 := mul_le_mul_of_nonneg_left hy hb
        have h3 : a * (S_H j).offset + b * (S_H j).offset = (S_H j).offset := by
          rw [← add_mul, hab, one_mul]
        linarith
      have hsub : convexHull ℝ (Set.range (vSimp ℓ)) ⊆ {x | L x ≤ (S_H j).offset} :=
        convexHull_min (by rintro _ ⟨q, rfl⟩; exact hgt q) hconv
      exact (hH_iff i j).mp (hsub hi_hull)

end Papers.arxiv_2504_05861
