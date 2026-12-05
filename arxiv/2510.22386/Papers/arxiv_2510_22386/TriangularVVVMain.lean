module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.TriangularVVVCount

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 7 and Corollary 8: Triple Vertex Contacts in `ℝ³`

This module completes Section 4 of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`),
lifting the horizontal bound `card_horizontal_triangular_vvv` via an explicit affine reduction
to arbitrary triangular robots (Lemma 7) and constant-complexity convex polyhedral robots
(Corollary 8).

## Main results

* `Papers.arxiv_2510_22386.card_triangular_triple_vertex_contacts_faces`:
  `O(|F|²)` bound on triple vertex contacts of any triangular robot `B` in `ℝ³`.
* `Papers.arxiv_2510_22386.card_triangular_triple_vertex_contacts`:
  Lemma 7 (`\label{lem_triangular_vvv}`, `main.tex:187–189`), `O(n²)` bound.
* `Papers.arxiv_2510_22386.PolyhedralTripleGeneralPosition` and
  `Papers.arxiv_2510_22386.card_convexPolyhedron_triple_vertex_contacts`:
  Corollary 8 (`\label{cor_poly_vvv}`, `main.tex:273–279`), `O_B(n²)` bound for any convex
  polyhedral robot `B`.
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

/-- Explicit affine reduction sending any `TriangularRobot B` to a horizontal triangle in
`{z = 0}` while ensuring every mapped obstacle face satisfies `normal 1 ≠ 0`. -/
private theorem exists_horizontal_affine_reduction (B : TriangularRobot) (scene : ObstacleScene)
    (hgp : TriangularGeneralPosition B scene) :
    ∃ φ : Point3 ≃ᵃ[ℝ] Point3,
      (φ B.p₀) 2 = 0 ∧ (φ B.p₁) 2 = 0 ∧ (φ B.p₂) 2 = 0 ∧
      ∀ T ∈ (scene.mapAffine φ).allFaces, T.normal 1 ≠ 0 := by
  classical
  have hdet : det3 (B.p₁ - B.p₀) (B.p₂ - B.p₀) B.normal ≠ 0 := by
    rw [TriangularRobot.normal_eq_cross3, det3_self_cross3]
    exact (sq_pos_of_pos (norm_pos_iff.mpr B.hnoncol)).ne'
  let L₁ : Point3 ≃ₗ[ℝ] Point3 := linearEquivToStdBasis hdet
  let trans0 : Point3 ≃ᵃ[ℝ] Point3 := AffineEquiv.vaddConst ℝ (-B.p₀)
  let φ₁ : Point3 ≃ᵃ[ℝ] Point3 := trans0.trans L₁.toAffineEquiv
  have hφ₁_apply : ∀ x, φ₁ x = L₁ (x - B.p₀) := fun x => by
    have h1 : φ₁ x = L₁ (trans0 x) := rfl
    have h2 : trans0 x = x - B.p₀ := by simp [trans0, sub_eq_add_neg]
    rw [h1, h2]
  have hφ₁_p0 : φ₁ B.p₀ = 0 := by rw [hφ₁_apply, sub_self, map_zero]
  have hφ₁_p1 : φ₁ B.p₁ = e0 := by
    rw [hφ₁_apply]
    apply L₁.symm.injective
    simp only [LinearEquiv.symm_apply_apply, L₁, linearEquivToStdBasis_symm_apply, e0_zero, e0_one,
      e0_two
      ]
    module
  have hφ₁_p2 : φ₁ B.p₂ = e1 := by
    rw [hφ₁_apply]
    apply L₁.symm.injective
    simp only [LinearEquiv.symm_apply_apply, L₁, linearEquivToStdBasis_symm_apply, e1_zero, e1_one,
      e1_two
      ]
    module
  let scene₁ := scene.mapAffine φ₁
  have hnonhoriz : ∀ T₁ ∈ scene₁.allFaces, T₁.normal 0 ≠ 0 ∨ T₁.normal 1 ≠ 0 := by
    intro T₁ hT₁
    rw [ObstacleScene.allFaces_mapAffine] at hT₁
    rcases hT₁ with ⟨T, hT, rfl⟩
    by_contra hboth; push Not at hboth
    have he0_zero : inner ℝ (T.mapAffine φ₁).normal e0 = 0 := by
      rw [inner_point3]; simp [hboth.1]
    have h1 : (T.mapAffine φ₁).b - (T.mapAffine φ₁).a = L₁ (T.b - T.a) := by
      simp [φ₁, trans0]
    have h2 : (T.mapAffine φ₁).c - (T.mapAffine φ₁).a = L₁ (T.c - T.a) := by
      simp [φ₁, trans0]
    have he0_eq : e0 = L₁ (B.p₁ - B.p₀) := by rw [← hφ₁_apply, hφ₁_p1]
    rw [ObstacleTriangle.normal_eq_cross3, h1, h2, he0_eq] at he0_zero
    have hdet_eq := det3_map_linear L₁.toLinearMap (T.b - T.a) (T.c - T.a) (B.p₁ - B.p₀)
    rw [det3_eq_inner] at hdet_eq
    have hzero : linearDet3 L₁.toLinearMap * inner ℝ T.normal (B.p₁ - B.p₀) = 0 := by
      simpa [ObstacleTriangle.normal_eq_cross3, det3_eq_inner] using hdet_eq.symm.trans he0_zero
    exact (hgp.face_not_parallel_edge T hT).1
      ((mul_eq_zero.mp hzero).resolve_left (linearDet3_ne_zero L₁))
  let badK : Finset ℝ :=
    scene₁.finite_allFaces.toFinset.image fun T₁ => T₁.normal 1 / T₁.normal 0
  obtain ⟨k, _, hk⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ)) badK
  let φ : Point3 ≃ᵃ[ℝ] Point3 := φ₁.trans (horizontalShear k)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · simp [φ, hφ₁_p0]
  · simp [φ, hφ₁_p1]
  · simp [φ, hφ₁_p2]
  · intro T' hT'
    rw [ObstacleScene.allFaces_mapAffine] at hT'
    rcases hT' with ⟨T, hT, rfl⟩
    let T₁ := T.mapAffine φ₁
    have hT₁_mem : T₁ ∈ scene₁.allFaces := by
      rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T, hT, rfl⟩
    have hT'_eq : T.mapAffine φ = T₁.mapAffine (horizontalShear k) := by
      ext <;> simp [T₁, φ]
    rw [hT'_eq]
    have hn_comp : (T₁.mapAffine (horizontalShear k)).normal 1 =
        T₁.normal 1 - k * T₁.normal 0 := by
      simp only [ObstacleTriangle.normal_eq_cross3, ObstacleTriangle.mapAffine_a,
        ObstacleTriangle.mapAffine_b, ObstacleTriangle.mapAffine_c, cross3_zero, cross3_one,
          horizontalShear_apply,
        PiLp.sub_apply, mkPoint3_zero, mkPoint3_two]
      ring
    rw [hn_comp]
    intro h0
    rcases hnonhoriz T₁ hT₁_mem with hn0 | hn1'
    · apply hk
      refine Finset.mem_image.mpr ⟨T₁, scene₁.finite_allFaces.mem_toFinset.mpr hT₁_mem, ?_⟩
      field_simp [hn0]; linarith
    · have : T₁.normal 0 = 0 := by
        by_contra hn0
        apply hk
        refine Finset.mem_image.mpr ⟨T₁, scene₁.finite_allFaces.mem_toFinset.mpr hT₁_mem, ?_⟩
        field_simp [hn0]; linarith
      rw [this, mul_zero, sub_zero] at h0
      exact hn1' h0

/-- **Lemma 7** (`\label{lem_triangular_vvv}`, `main.tex:187–189`), sharp face-count form:
For any triangular robot `B` translating in `ℝ³` amidst polyhedral obstacles `scene` in general
position, the set of triple vertex contacts is finite and has cardinality at most
`4000 * scene.faceCount ^ 2`. -/
theorem card_triangular_triple_vertex_contacts_faces (B : TriangularRobot) (scene : ObstacleScene)
    (hgp : TriangularGeneralPosition B scene) :
    (TriangularTripleVertexPlacements B scene).Finite ∧
    (TriangularTripleVertexPlacements B scene).ncard ≤ 4000 * scene.faceCount ^ 2 := by
  obtain ⟨φ, h0, h1, h2, hn1⟩ := exists_horizontal_affine_reduction B scene hgp
  let B' : TriangularRobot :=
    { p₀ := φ B.p₀
      p₁ := φ B.p₁
      p₂ := φ B.p₂
      hnoncol := by
        let T : ObstacleTriangle := ⟨B.p₀, B.p₁, B.p₂, B.hnoncol⟩
        have := (T.mapAffine φ).hnoncol
        simpa [T, ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b,
          ObstacleTriangle.mapAffine_c] using this }
  let scene' := scene.mapAffine φ
  have hdet_ne := linearDet3_ne_zero φ.linear
  have hBn0 : B'.normal 0 = 0 := by
    simp only [TriangularRobot.normal_eq_cross3, B', cross3_zero,       PiLp.sub_apply, h0, h1,
      h2]; ring
  have hBn1 : B'.normal 1 = 0 := by
    simp only [TriangularRobot.normal_eq_cross3, B', cross3_one,       PiLp.sub_apply, h0, h1,
      h2]; ring
  have hBn2 : B'.normal 2 ≠ 0 := fun hc => B'.hnoncol (point3_ext hBn0 hBn1 hc)
  have hnot_parB : ∀ T ∈ scene.allFaces, cross3 (T.mapAffine φ).normal B'.normal ≠ 0 := by
    intro T hT hcb
    have h0x := congrArg (· 0) hcb
    simp only [cross3_zero, PiLp.zero_apply, hBn1, mul_zero,
      sub_zero] at h0x
    exact hn1 (T.mapAffine φ) (by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T, hT, rfl⟩)
      ((mul_eq_zero.mp h0x).resolve_right hBn2)
  have hgp' : TriangularGeneralPosition B' scene' := by
    have hmap_norm_inner : ∀ (T : ObstacleTriangle) (u : Point3),
        inner ℝ (T.mapAffine φ).normal (φ.linear u) =
          linearDet3 φ.linear.toLinearMap * inner ℝ T.normal u := by
      intro T u
      have ha : (T.mapAffine φ).b - (T.mapAffine φ).a = φ.linear (T.b - T.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b]
        exact affineEquiv_sub φ T.b T.a
      have hb : (T.mapAffine φ).c - (T.mapAffine φ).a = φ.linear (T.c - T.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_c]
        exact affineEquiv_sub φ T.c T.a
      rw [ObstacleTriangle.normal_eq_cross3, ha, hb]
      exact det3_map_linear φ.linear.toLinearMap (T.b - T.a) (T.c - T.a) u
    have hBnorm_inner : ∀ u : Point3,
        inner ℝ B'.normal (φ.linear u) = linearDet3 φ.linear.toLinearMap * inner ℝ B.normal u := by
      intro u
      have ha : B'.p₁ - B'.p₀ = φ.linear (B.p₁ - B.p₀) := affineEquiv_sub φ B.p₁ B.p₀
      have hb : B'.p₂ - B'.p₀ = φ.linear (B.p₂ - B.p₀) := affineEquiv_sub φ B.p₂ B.p₀
      rw [TriangularRobot.normal_eq_cross3, ha, hb]
      exact det3_map_linear φ.linear.toLinearMap (B.p₁ - B.p₀) (B.p₂ - B.p₀) u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro T' hT'
      rw [ObstacleScene.allFaces_mapAffine] at hT'
      rcases hT' with ⟨T, hT, rfl⟩
      have he1 : B'.p₁ - B'.p₀ = φ.linear (B.p₁ - B.p₀) := affineEquiv_sub φ B.p₁ B.p₀
      have he2 : B'.p₂ - B'.p₀ = φ.linear (B.p₂ - B.p₀) := affineEquiv_sub φ B.p₂ B.p₀
      have he3 : B'.p₂ - B'.p₁ = φ.linear (B.p₂ - B.p₁) := affineEquiv_sub φ B.p₂ B.p₁
      rw [he1, he2, he3, hmap_norm_inner, hmap_norm_inner, hmap_norm_inner]
      have h := hgp.face_not_parallel_edge T hT
      exact ⟨mul_ne_zero hdet_ne h.1, mul_ne_zero hdet_ne h.2.1, mul_ne_zero hdet_ne h.2.2⟩
    · intro T' hT'
      rw [ObstacleScene.allFaces_mapAffine] at hT'
      rcases hT' with ⟨T, hT, rfl⟩
      exact hnot_parB T hT
    · intro T₁' hT₁' T₂' hT₂' hne
      rw [ObstacleScene.allFaces_mapAffine] at hT₁' hT₂'
      rcases hT₁' with ⟨T₁, hT₁, rfl⟩
      rcases hT₂' with ⟨T₂, hT₂, rfl⟩
      have hTne : T₁ ≠ T₂ := fun h => hne (by rw [h])
      intro hdet0
      have hdet_old := hgp.distinct_face_slices_nonparallel T₁ hT₁ T₂ hT₂ hTne
      have hex : ∃ u : Point3, u ≠ 0 ∧ inner ℝ (T₁.mapAffine φ).normal u = 0 ∧
          inner ℝ (T₂.mapAffine φ).normal u = 0 ∧ inner ℝ B'.normal u = 0 := by
        by_cases hc : cross3 (T₁.mapAffine φ).normal (T₂.mapAffine φ).normal = 0
        · refine ⟨cross3 (T₁.mapAffine φ).normal B'.normal, hnot_parB T₁ hT₁,
            by rw [real_inner_comm]; exact inner_cross3_left _ _, ?_,
            by rw [real_inner_comm]; exact inner_cross3_right _ _⟩
          have hcoord : (T₁.mapAffine φ).normal 1 ≠ 0 :=
            hn1 _ (by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T₁, hT₁, rfl⟩)
          have hcx := congrArg (· 0) hc
          have hcy := congrArg (· 1) hc
          have hcz := congrArg (· 2) hc
          simp only [cross3_zero, cross3_one, cross3_two,
            PiLp.zero_apply] at hcx hcy hcz
          have hsc : (T₂.mapAffine φ).normal =
              ((T₂.mapAffine φ).normal 1 / (T₁.mapAffine φ).normal 1) •
                (T₁.mapAffine φ).normal := by
            apply point3_ext <;> simp only [PiLp.smul_apply, smul_eq_mul] <;>
              field_simp [hcoord] <;> linarith
          rw [hsc, inner_smul_left, real_inner_comm, inner_cross3_left, mul_zero]
        · exact ⟨cross3 (T₁.mapAffine φ).normal (T₂.mapAffine φ).normal, hc,
            by rw [real_inner_comm]; exact inner_cross3_left _ _,
            by rw [real_inner_comm]; exact inner_cross3_right _ _,
            by rw [real_inner_comm]; exact hdet0⟩
      rcases hex with ⟨u, hu0, h1u, h2u, hBu⟩
      let w : Point3 := φ.linear.symm u
      have hw0 : w ≠ 0 := fun h => hu0 (by simpa [w] using congrArg φ.linear h)
      have h1w : inner ℝ T₁.normal w = 0 := by
        have := hmap_norm_inner T₁ w
        simp only [w, LinearEquiv.apply_symm_apply, h1u] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hdet_ne
      have h2w : inner ℝ T₂.normal w = 0 := by
        have := hmap_norm_inner T₂ w
        simp only [w, LinearEquiv.apply_symm_apply, h2u] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hdet_ne
      have hBw : inner ℝ B.normal w = 0 := by
        have := hBnorm_inner w
        simp only [w, LinearEquiv.apply_symm_apply, hBu] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hdet_ne
      have hcr := cramer3_eq (r := w) hdet_old
      have : w = 0 := by
        have hdot : inner ℝ w w = 0 := by
          have h0 : inner ℝ
              ((det3 w T₂.normal B.normal / det3 T₁.normal T₂.normal B.normal) • T₁.normal +
               (det3 T₁.normal w B.normal / det3 T₁.normal T₂.normal B.normal) • T₂.normal +
               (det3 T₁.normal T₂.normal w / det3 T₁.normal T₂.normal B.normal) • B.normal) w = 0 :=
            by simp [inner_add_left, inner_smul_left, h1w, h2w, hBw]
          rwa [hcr] at h0
        exact inner_self_eq_zero.mp hdot
      exact hw0 this
    · intro T' hT'
      rw [ObstacleScene.allFaces_mapAffine] at hT'
      rcases hT' with ⟨T, hT, rfl⟩
      have h := hgp.face_verts_distinct_height T hT
      have hsub_ne : ∀ x y : Point3, inner ℝ B.normal x ≠ inner ℝ B.normal y →
          inner ℝ B'.normal (φ x) ≠ inner ℝ B'.normal (φ y) := by
        intro x y hne heq
        apply hne
        have hdiff : inner ℝ B'.normal (φ.linear (x - y)) = 0 := by
          rw [← affineEquiv_sub φ x y, inner_sub_right, heq, sub_self]
        rw [hBnorm_inner] at hdiff
        have h0 := (mul_eq_zero.mp hdiff).resolve_left hdet_ne
        rw [inner_sub_right] at h0
        linarith
      simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b,
        ObstacleTriangle.mapAffine_c]
      exact ⟨hsub_ne T.a T.b h.1, hsub_ne T.a T.c h.2.1, hsub_ne T.b T.c h.2.2⟩
    · intro T₀' hT₀' T₁' hT₁' T₂' hT₂' h01' h02' h12' v₁ hv₁ v₂ hv₂
      rw [ObstacleScene.allFaces_mapAffine] at hT₀' hT₁' hT₂'
      rcases hT₀' with ⟨T₀, hT₀, rfl⟩
      rcases hT₁' with ⟨T₁, hT₁, rfl⟩
      rcases hT₂' with ⟨T₂, hT₂, rfl⟩
      have pull : ∀ (x v : Point3) (T : ObstacleTriangle),
          φ x + v ∈ (T.mapAffine φ).toSet → x + φ.linear.symm v ∈ T.toSet := by
        intro x v T hm
        rw [ObstacleTriangle.toSet_mapAffine] at hm
        rcases hm with ⟨y, hy, hyEq⟩
        have h1 : φ (x + φ.linear.symm v) = φ x + v := by
          have := φ.map_vadd x (φ.linear.symm v)
          simpa [vadd_eq_add, add_comm] using this
        have : x + φ.linear.symm v = y := φ.injective (h1.trans hyEq.symm)
        exact this ▸ hy
      have heq := hgp.three_vertex_unique T₀ hT₀ T₁ hT₁ T₂ hT₂
        (fun h => h01' (by rw [h])) (fun h => h02' (by rw [h])) (fun h => h12' (by rw [h]))
        ⟨pull B.p₀ v₁ T₀ hv₁.1, pull B.p₁ v₁ T₁ hv₁.2.1, pull B.p₂ v₁ T₂ hv₁.2.2⟩
        ⟨pull B.p₀ v₂ T₀ hv₂.1, pull B.p₁ v₂ T₁ hv₂.2.1, pull B.p₂ v₂ T₂ hv₂.2.2⟩
      exact φ.linear.symm.injective heq
  have hBbody : B'.body = φ '' B.body := by
    simp only [TriangularRobot.body_eq_convexHull, B']
    have hset : ({φ B.p₀, φ B.p₁, φ B.p₂} : Set Point3) =
        φ.toAffineMap '' ({B.p₀, B.p₁, B.p₂} : Set Point3) := by
      simp [Set.image_insert_eq]
    rw [hset, ← φ.toAffineMap.image_convexHull]
    rfl
  have himg : φ.linear '' TriangularTripleVertexPlacements B scene ⊆
      TriangularTripleVertexPlacements B' scene' := by
    rintro _ ⟨v, ⟨hfree, T₀, hT₀, T₁, hT₁, T₂, hT₂, h01, h02, h12, hr0, hr1, hr2⟩, rfl⟩
    have hfree' : IsFreePlacement B'.body scene' (φ.linear v) := by
      rw [hBbody]
      exact (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene v).mpr hfree
    have hrel : ∀ (x : Point3) (T : ObstacleTriangle),
        x + v ∈ T.relint → φ x + φ.linear v ∈ (T.mapAffine φ).relint := by
      intro x T hx
      rw [ObstacleTriangle.relint_mapAffine]
      refine ⟨x + v, hx, ?_⟩
      have := φ.map_vadd x v
      simpa [vadd_eq_add, add_comm] using this
    refine ⟨hfree', T₀.mapAffine φ, by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T₀, hT₀, rfl⟩,
      T₁.mapAffine φ, by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T₁, hT₁, rfl⟩,
      T₂.mapAffine φ, by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T₂, hT₂, rfl⟩,
      fun h => h01 (ObstacleTriangle.mapAffine_injective φ h),
      fun h => h02 (ObstacleTriangle.mapAffine_injective φ h),
      fun h => h12 (ObstacleTriangle.mapAffine_injective φ h),
      hrel B.p₀ T₀ hr0, hrel B.p₁ T₁ hr1, hrel B.p₂ T₂ hr2⟩
  have hbound := card_horizontal_triangular_vvv B' scene' ⟨h0, h1, h2⟩ hgp' hn1
  have hfin : (TriangularTripleVertexPlacements B scene).Finite :=
    (hbound.1.subset himg).of_finite_image φ.linear.injective.injOn
  refine ⟨hfin, ?_⟩
  have hle : (TriangularTripleVertexPlacements B scene).ncard ≤
      (TriangularTripleVertexPlacements B' scene').ncard := by
    rw [← Set.ncard_image_of_injective _ φ.linear.injective]
    exact Set.ncard_le_ncard himg hbound.1
  rw [← ObstacleScene.faceCount_mapAffine φ scene]
  exact hle.trans hbound.2

/-- **Lemma 7** (`\label{lem_triangular_vvv}`, `main.tex:187–189`):
Let `B` be a triangular robot that is free to translate in `ℝ³` amidst polyhedral obstacles with
`n = scene.vertexCount` total vertices (and linear face complexity `|F| ≤ cF * n`). Then the
number of triple vertex contacts that `B` can make with obstacles is `O(n²)`. -/
theorem card_triangular_triple_vertex_contacts (B : TriangularRobot) (scene : ObstacleScene)
    (cE cF : ℕ) (hlin : scene.HasLinearFeatureComplexity cE cF)
    (hgp : TriangularGeneralPosition B scene) :
    (TriangularTripleVertexPlacements B scene).Finite ∧
    (TriangularTripleVertexPlacements B scene).ncard ≤ 4000 * cF ^ 2 * scene.vertexCount ^ 2 := by
  have h := card_triangular_triple_vertex_contacts_faces B scene hgp
  refine ⟨h.1, h.2.trans ?_⟩
  have hsq : scene.faceCount ^ 2 ≤ (cF * scene.vertexCount) ^ 2 :=
    Nat.pow_le_pow_left hlin.2 2
  calc 4000 * scene.faceCount ^ 2
      ≤ 4000 * (cF * scene.vertexCount) ^ 2 := Nat.mul_le_mul_left 4000 hsq
    _ = 4000 * cF ^ 2 * scene.vertexCount ^ 2 := by ring

/-- General position for all 3-vertex triangles spanned by vertices of a convex polyhedral
robot `B`, used in Corollary 8 (`\label{cor_poly_vvv}`, `main.tex:273–279`). -/
@[expose] def PolyhedralTripleGeneralPosition
    (B : ConvexPolyhedralRobot) (scene : ObstacleScene) : Prop :=
  ∀ (p₀ p₁ p₂ : Point3) (hp₀ : p₀ ∈ B.vertices) (hp₁ : p₁ ∈ B.vertices) (hp₂ : p₂ ∈ B.vertices)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂),
    TriangularGeneralPosition
      ⟨p₀, p₁, p₂, cross3_ne_zero_of_extremePoints
        (B.vertices_extreme p₀ hp₀) (B.vertices_extreme p₁ hp₁) (B.vertices_extreme p₂ hp₂)
        h01 h02 h12⟩ scene

/-- **Corollary 8** (`\label{cor_poly_vvv}`, `main.tex:273–279`):
Let `B` be a convex polyhedral robot of constant complexity (`r = B.vertices.card`) that is free
to translate in `ℝ³` amidst polyhedral obstacles with `n = scene.vertexCount` total vertices
(and `|F| ≤ cF * n`). Then the number of triple vertex contacts that `B` can make with obstacles
is `O_B(n²)` (specifically `≤ 4000 * B.vertices.card ^ 3 * cF ^ 2 * n ^ 2`). -/
theorem card_convexPolyhedron_triple_vertex_contacts (B : ConvexPolyhedralRobot)
    (scene : ObstacleScene) (cE cF : ℕ) (hlin : scene.HasLinearFeatureComplexity cE cF)
    (hgp : PolyhedralTripleGeneralPosition B scene) :
    (TripleVertexContactPlacements B scene).Finite ∧
    (TripleVertexContactPlacements B scene).ncard ≤
      4000 * B.vertices.card ^ 3 * cF ^ 2 * scene.vertexCount ^ 2 := by
  classical
  let triples := B.vertices ×ˢ (B.vertices ×ˢ B.vertices)
  let Piece (t : Point3 × Point3 × Point3) : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧
      t.1 ∈ B.vertices ∧ t.2.1 ∈ B.vertices ∧ t.2.2 ∈ B.vertices ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ∃ T₀ ∈ scene.allFaces, ∃ T₁ ∈ scene.allFaces, ∃ T₂ ∈ scene.allFaces,
        T₀ ≠ T₁ ∧ T₀ ≠ T₂ ∧ T₁ ≠ T₂ ∧
        t.1 + v ∈ T₀.relint ∧ t.2.1 + v ∈ T₁.relint ∧ t.2.2 + v ∈ T₂.relint}
  have hcov : TripleVertexContactPlacements B scene ⊆ ⋃ t ∈ (triples : Set _), Piece t := by
    rintro v ⟨hfree, p₀, p₁, p₂, hp₀, hp₁, hp₂, T₀, T₁, T₂, hT₀, hT₁, hT₂,
      h01, h02, h12, hT01, hT02, hT12, hr0, hr1, hr2⟩
    refine Set.mem_iUnion₂.mpr ⟨(p₀, p₁, p₂),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp₀, Finset.mem_product.mpr ⟨hp₁, hp₂⟩⟩), ?_⟩
    exact ⟨hfree, hp₀, hp₁, hp₂, h01, h02, h12, T₀, hT₀, T₁, hT₁, T₂, hT₂, hT01, hT02, hT12,
      hr0, hr1, hr2⟩
  have hPiece_le : ∀ t ∈ triples,
      (Piece t).Finite ∧ (Piece t).ncard ≤ 4000 * cF ^ 2 * scene.vertexCount ^ 2 := by
    intro t ht
    by_cases hvalid : t.1 ∈ B.vertices ∧ t.2.1 ∈ B.vertices ∧ t.2.2 ∈ B.vertices ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    · rcases hvalid with ⟨hp₀, hp₁, hp₂, h01, h02, h12⟩
      let B' : TriangularRobot :=
        ⟨t.1, t.2.1, t.2.2, cross3_ne_zero_of_extremePoints
          (B.vertices_extreme t.1 hp₀) (B.vertices_extreme t.2.1 hp₁)
          (B.vertices_extreme t.2.2 hp₂) h01 h02 h12⟩
      have hB'sub : B'.body ⊆ B.body := by
        rw [TriangularRobot.body_eq_convexHull, B.body_eq_convexHull]
        refine convexHull_mono ?_
        rintro x (rfl | rfl | rfl) <;> assumption
      have hsub : Piece t ⊆ TriangularTripleVertexPlacements B' scene := by
        rintro v ⟨hfree, _, _, _, _, _, _, rest⟩
        exact ⟨hfree.mono hB'sub, rest⟩
      have hb := card_triangular_triple_vertex_contacts B' scene cE cF hlin
        (hgp t.1 t.2.1 t.2.2 hp₀ hp₁ hp₂ h01 h02 h12)
      exact ⟨hb.1.subset hsub, (Set.ncard_le_ncard hsub hb.1).trans hb.2⟩
    · have hemp : Piece t = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]; rintro ⟨_, h1, h2, h3, h4, h5, h6, _⟩
        exact hvalid ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hemp]; simp
  have hU := ncard_biUnion_finset_le triples Piece (4000 * cF ^ 2 * scene.vertexCount ^ 2)
    (fun t ht => (hPiece_le t ht).1) (fun t ht => (hPiece_le t ht).2)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans ?_⟩
  have hcard : triples.card = B.vertices.card ^ 3 := by
    simp only [triples, Finset.card_product]; ring
  rw [hcard] at hU
  calc (⋃ t ∈ (triples : Set _), Piece t).ncard
      ≤ B.vertices.card ^ 3 * (4000 * cF ^ 2 * scene.vertexCount ^ 2) := hU.2
    _ = 4000 * B.vertices.card ^ 3 * cF ^ 2 * scene.vertexCount ^ 2 := by ring

end Papers.arxiv_2510_22386
