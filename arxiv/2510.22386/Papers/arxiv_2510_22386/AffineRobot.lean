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

public import Papers.arxiv_2510_22386.SceneGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Invariance of Polyhedral Robots, General Position, and Free-Space Complexity

This module establishes the affine invariance of `ConvexPolyhedralRobot`, `InGeneralPosition`,
`TripleContactPlacements`, `TripleContactPlacementsWoThreeNonparallelEdges`, and
`freeSpaceComplexity` under invertible affine transformations `φ : Point3 ≃ᵃ[ℝ] Point3`
(`main.tex:70, 284, 344`). This immediately extends the canonical unit-square (`Theorem 1`) and
unit-cube (`Theorem 4`) bounds to arbitrary parallelograms and parallelepipeds.

## Main definitions

* `Papers.arxiv_2510_22386.RobotEdge.mapAffine`,
  `Papers.arxiv_2510_22386.RobotFace.mapAffine`, and
  `Papers.arxiv_2510_22386.ConvexPolyhedralRobot.mapAffine`:
  Push-forward of a convex polyhedral robot by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`.

## Main results

* `Papers.arxiv_2510_22386.InGeneralPosition.mapAffine`:
  Standing general position is preserved under any affine equivalence `φ`.
* `Papers.arxiv_2510_22386.tripleContactPlacementsWoThreeNonparallelEdges_mapAffine`:
  Equivariance of triple contacts without three mutually non-parallel robot edges.
* `Papers.arxiv_2510_22386.freeSpaceComplexity_mapAffine`:
  Exact affine invariance `freeSpaceComplexity (B.mapAffine φ) (scene.mapAffine φ) =
  freeSpaceComplexity B scene`.
-/

namespace Papers.arxiv_2510_22386

open Set Finset

private lemma point3_basis_decomp (x : Point3) :
    x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
  apply point3_ext <;> simp

private lemma eq_of_inner_forall {a b : Point3} (h : ∀ y : Point3, inner ℝ a y = inner ℝ b y) :
    a = b := by
  have h0 : inner ℝ (a - b) (a - b) = 0 := by rw [inner_sub_left, h (a - b), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private noncomputable def pullNormal (L : Point3 ≃ₗ[ℝ] Point3) (n : Point3) : Point3 :=
  mkPoint3 (inner ℝ n (L.symm e0)) (inner ℝ n (L.symm e1)) (inner ℝ n (L.symm e2))

private lemma inner_pullNormal (L : Point3 ≃ₗ[ℝ] Point3) (n y : Point3) :
    inner ℝ (pullNormal L n) y = inner ℝ n (L.symm y) := by
  conv_rhs => rw [point3_basis_decomp y]
  rw [map_add, map_add, map_smul, map_smul, map_smul, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right]
  simp only [pullNormal, inner_point3, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  ring

private lemma inner_pullNormal_apply (L : Point3 ≃ₗ[ℝ] Point3) (n x : Point3) :
    inner ℝ (pullNormal L n) (L x) = inner ℝ n x := by
  rw [inner_pullNormal, L.symm_apply_apply]

private lemma pullNormal_injective (L : Point3 ≃ₗ[ℝ] Point3) :
    Function.Injective (pullNormal L) := fun n₁ n₂ h =>
  eq_of_inner_forall fun y => by
    rw [← inner_pullNormal_apply L n₁ y, ← inner_pullNormal_apply L n₂ y, h]

private lemma pullNormal_ne_zero (L : Point3 ≃ₗ[ℝ] Point3) {n : Point3} (hn : n ≠ 0) :
    pullNormal L n ≠ 0 := fun h0 => by
  have h1 : inner ℝ n n = 0 := by
    rw [← inner_pullNormal_apply L n n, h0, inner_zero_left]
  exact hn (inner_self_eq_zero.mp h1)

private lemma pullNormal_zero (L : Point3 ≃ₗ[ℝ] Point3) : pullNormal L 0 = 0 := by
  apply point3_ext <;> simp [pullNormal]

private lemma pullNormal_smul (L : Point3 ≃ₗ[ℝ] Point3) (c : ℝ) (n : Point3) :
    pullNormal L (c • n) = c • pullNormal L n :=
  eq_of_inner_forall fun y => by
    rw [inner_pullNormal, inner_smul_left, inner_smul_left, inner_pullNormal]

private lemma det3_linearEquiv (L : Point3 ≃ₗ[ℝ] Point3) (u v w : Point3) :
    det3 (L u) (L v) (L w) = det3 (L e0) (L e1) (L e2) * det3 u v w := by
  have hL : ∀ x : Point3, L x = x 0 • L e0 + x 1 • L e1 + x 2 • L e2 := fun x => by
    conv_lhs => rw [point3_basis_decomp x]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [hL u, hL v, hL w]
  simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3_linearEquiv_ne_zero (L : Point3 ≃ₗ[ℝ] Point3) :
    det3 (L e0) (L e1) (L e2) ≠ 0 := by
  intro h0
  have h1 := det3_linearEquiv L (L.symm e0) (L.symm e1) (L.symm e2)
  simp only [LinearEquiv.apply_symm_apply, h0, zero_mul] at h1
  have h2 : det3 e0 e1 e2 = 1 := by simp [det3_eq_coords]
  linarith

private lemma cross3_linearEquiv (L : Point3 ≃ₗ[ℝ] Point3) (u v : Point3) :
    cross3 (L u) (L v) = det3 (L e0) (L e1) (L e2) • pullNormal L (cross3 u v) := by
  apply eq_of_inner_forall
  intro y
  have hy : y = L (L.symm y) := (L.apply_symm_apply y).symm
  rw [hy]
  change det3 (L u) (L v) (L (L.symm y)) = _
  rw [det3_linearEquiv, inner_smul_left, inner_pullNormal_apply]
  rfl

private lemma det3_pullNormal_basis (L : Point3 ≃ₗ[ℝ] Point3) :
    det3 (pullNormal L e0) (pullNormal L e1) (pullNormal L e2) =
      det3 (L.symm e0) (L.symm e1) (L.symm e2) := by
  have hcoord : ∀ (i : Fin 3) (x : Point3), inner ℝ (match i with
      | 0 => e0 | 1 => e1 | 2 => e2) x = x i := fun i x => by
    fin_cases i <;> simp [inner_point3]
  have h0 : ∀ x, inner ℝ e0 x = x 0 := hcoord 0
  have h1 : ∀ x, inner ℝ e1 x = x 1 := hcoord 1
  have h2 : ∀ x, inner ℝ e2 x = x 2 := hcoord 2
  simp only [pullNormal, det3_eq_coords, mkPoint3_zero, mkPoint3_one, mkPoint3_two, h0, h1, h2]
  ring

private lemma det3_pullNormal_mul (L : Point3 ≃ₗ[ℝ] Point3) :
    det3 (L e0) (L e1) (L e2) * det3 (pullNormal L e0) (pullNormal L e1) (pullNormal L e2) = 1 := by
  rw [det3_pullNormal_basis]
  have h := det3_linearEquiv L (L.symm e0) (L.symm e1) (L.symm e2)
  simp only [LinearEquiv.apply_symm_apply] at h
  have h1 : det3 e0 e1 e2 = 1 := by simp [det3_eq_coords]
  linarith

private lemma pullNormal_linear (L : Point3 ≃ₗ[ℝ] Point3) (n : Point3) :
    pullNormal L n = n 0 • pullNormal L e0 + n 1 • pullNormal L e1 + n 2 • pullNormal L e2 :=
  eq_of_inner_forall fun y => by
    rw [inner_pullNormal, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_pullNormal, inner_pullNormal, inner_pullNormal]
    conv_lhs => rw [point3_basis_decomp n]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]

private lemma det3_pullNormal (L : Point3 ≃ₗ[ℝ] Point3) (u v w : Point3) :
    det3 (pullNormal L u) (pullNormal L v) (pullNormal L w) =
      det3 (pullNormal L e0) (pullNormal L e1) (pullNormal L e2) * det3 u v w := by
  rw [pullNormal_linear L u, pullNormal_linear L v, pullNormal_linear L w]
  simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross3_pullNormal (L : Point3 ≃ₗ[ℝ] Point3) (u v : Point3) :
    cross3 (pullNormal L u) (pullNormal L v) =
      det3 (pullNormal L e0) (pullNormal L e1) (pullNormal L e2) • L (cross3 u v) := by
  apply eq_of_inner_forall
  intro y
  have hy : y = pullNormal L (pullNormal L.symm y) := eq_of_inner_forall fun z => by
    rw [inner_pullNormal, inner_pullNormal]; simp
  rw [hy]
  change det3 (pullNormal L u) (pullNormal L v) (pullNormal L (pullNormal L.symm y)) = _
  rw [det3_pullNormal, inner_smul_left, conj_trivial,
    real_inner_comm (pullNormal L (pullNormal L.symm y)) (L (cross3 u v)),
    inner_pullNormal_apply, real_inner_comm]
  rfl

private noncomputable def affineHomeo (φ : Point3 ≃ᵃ[ℝ] Point3) : Point3 ≃ₜ Point3 :=
  φ.linear.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight (φ 0))

private lemma affineHomeo_apply (φ : Point3 ≃ᵃ[ℝ] Point3) (x : Point3) :
    affineHomeo φ x = φ x := by
  change φ.linear x + φ 0 = φ x
  have h := φ.map_vadd 0 x
  simpa [vadd_eq_add] using h.symm

private lemma continuous_affineEquiv (φ : Point3 ≃ᵃ[ℝ] Point3) : Continuous φ := by
  have h : (φ : Point3 → Point3) = affineHomeo φ := funext fun x => (affineHomeo_apply φ x).symm
  rw [h]; exact (affineHomeo φ).continuous

private lemma image_frontier_affineEquiv (φ : Point3 ≃ᵃ[ℝ] Point3) (S : Set Point3) :
    frontier (φ '' S) = φ '' frontier S := by
  have h : (φ : Point3 → Point3) = affineHomeo φ := funext fun x => (affineHomeo_apply φ x).symm
  rw [h]; exact ((affineHomeo φ).image_frontier S).symm

private lemma obstacleEdge_dir_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    (e.mapAffine φ).dir = φ.linear e.dir := by
  simp [ObstacleEdge.dir_eq_sub, affineEquiv_sub]

private lemma connectedComponentIn_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (S : Set X) {x : X} (hx : x ∈ S) :
    connectedComponentIn (h '' S) (h x) = h '' connectedComponentIn S x := by
  apply Set.Subset.antisymm
  · intro y hy
    have hyS : y ∈ h '' S := connectedComponentIn_subset _ _ hy
    rcases hyS with ⟨z, hz, rfl⟩
    have hconn : IsPreconnected (h.symm '' connectedComponentIn (h '' S) (h x)) :=
      isPreconnected_connectedComponentIn.image h.symm h.symm.continuous.continuousOn
    have hsub : h.symm '' connectedComponentIn (h '' S) (h x) ⊆ S := by
      rintro _ ⟨w, hw, rfl⟩
      rcases connectedComponentIn_subset _ _ hw with ⟨a, ha, rfl⟩
      simpa using ha
    have hx_in : x ∈ h.symm '' connectedComponentIn (h '' S) (h x) :=
      ⟨h x, mem_connectedComponentIn ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩
    have hz_in : z ∈ connectedComponentIn S x :=
      hconn.subset_connectedComponentIn hx_in hsub ⟨h z, hy, h.symm_apply_apply z⟩
    exact ⟨z, hz_in, rfl⟩
  · have hconn : IsPreconnected (h '' connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn.image h h.continuous.continuousOn
    exact hconn.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      (Set.image_mono (connectedComponentIn_subset S x))

public section

/-- Push a `RobotEdge` forward by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`. -/
def RobotEdge.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : RobotEdge) : RobotEdge where
  a := φ e.a
  b := φ e.b
  hne := fun h => e.hne (φ.injective h)

theorem RobotEdge.mapAffine_injective (φ : Point3 ≃ᵃ[ℝ] Point3) :
    Function.Injective (RobotEdge.mapAffine φ) := fun e₁ e₂ h => by
  have ha : φ e₁.a = φ e₂.a := congrArg RobotEdge.a h
  have hb : φ e₁.b = φ e₂.b := congrArg RobotEdge.b h
  exact RobotEdge.ext (φ.injective ha) (φ.injective hb)

theorem RobotEdge.dir_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : RobotEdge) :
    (e.mapAffine φ).dir = φ.linear e.dir :=
  affineEquiv_sub φ e.b e.a

theorem RobotEdge.toSet_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : RobotEdge) :
    (e.mapAffine φ).toSet = φ '' e.toSet := by
  change segment ℝ (φ.toAffineMap e.a) (φ.toAffineMap e.b) = φ.toAffineMap '' segment ℝ e.a e.b
  exact (image_segment (𝕜 := ℝ) φ.toAffineMap e.a e.b).symm

theorem RobotEdge.openSet_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : RobotEdge) :
    (e.mapAffine φ).openSet = φ '' e.openSet := by
  change openSegment ℝ (φ.toAffineMap e.a) (φ.toAffineMap e.b) =
    φ.toAffineMap '' openSegment ℝ e.a e.b
  exact (image_openSegment (𝕜 := ℝ) φ.toAffineMap e.a e.b).symm

/-- Push a `RobotFace` forward by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`. -/
noncomputable def RobotFace.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (F : RobotFace) : RobotFace where
  toSet := φ '' F.toSet
  relint := φ '' F.relint
  normal := pullNormal φ.linear F.normal
  hnormal := pullNormal_ne_zero φ.linear F.hnormal
  origin := φ F.origin
  subset_plane := by
    rintro _ ⟨x, hx, rfl⟩
    rw [affineEquiv_sub, inner_pullNormal_apply]
    exact F.subset_plane x hx
  relint_subset := Set.image_mono F.relint_subset
  relint_open := by
    rintro _ ⟨p, hp, rfl⟩
    rcases F.relint_open p hp with ⟨ε, hε, hball⟩
    let L : Point3 →L[ℝ] Point3 := φ.linear.symm.toContinuousLinearMap
    let C : ℝ := ‖L‖ + 1
    have hC : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC, fun q hq hdist => ?_⟩
    have hq_pl : inner ℝ F.normal (φ.symm q - F.origin) = 0 := by
      have h1 : q - φ F.origin = φ.linear (φ.symm q - F.origin) := by
        rw [← affineEquiv_sub φ (φ.symm q) F.origin, φ.apply_symm_apply]
      rw [h1, inner_pullNormal_apply] at hq; exact hq
    have hq_dist : ‖φ.symm q - p‖ < ε := by
      have h1 : φ.symm q - p = L (q - φ p) := by
        have := affineEquiv_sub φ.symm q (φ p)
        simpa [L, AffineEquiv.symm_apply_apply] using this
      rw [h1]
      have hle : ‖L (q - φ p)‖ ≤ ‖L‖ * ‖q - φ p‖ := L.le_opNorm _
      have h2 : ‖L‖ * ‖q - φ p‖ ≤ C * ‖q - φ p‖ := by
        dsimp only [C]; nlinarith [norm_nonneg (q - φ p)]
      have h3 : C * ‖q - φ p‖ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      rw [mul_div_cancel₀ _ hC.ne'] at h3
      linarith
    exact ⟨φ.symm q, hball (φ.symm q) hq_pl hq_dist, φ.apply_symm_apply q⟩
  isCompact := F.isCompact.image (continuous_affineEquiv φ)
  convex_relint := F.convex_relint.affine_image φ.toAffineMap

theorem RobotFace.mapAffine_injective (φ : Point3 ≃ᵃ[ℝ] Point3) :
    Function.Injective (RobotFace.mapAffine φ) := fun F₁ F₂ h => by
  have h1 : φ '' F₁.toSet = φ '' F₂.toSet := congrArg RobotFace.toSet h
  have h2 : φ '' F₁.relint = φ '' F₂.relint := congrArg RobotFace.relint h
  have h3 : pullNormal φ.linear F₁.normal = pullNormal φ.linear F₂.normal :=
    congrArg RobotFace.normal h
  have h4 : φ F₁.origin = φ F₂.origin := congrArg RobotFace.origin h
  have ht : F₁.toSet = F₂.toSet := Set.image_injective.mpr φ.injective h1
  have hr : F₁.relint = F₂.relint := Set.image_injective.mpr φ.injective h2
  have hn : F₁.normal = F₂.normal := pullNormal_injective φ.linear h3
  have ho : F₁.origin = F₂.origin := φ.injective h4
  cases F₁; cases F₂
  simp only at ht hr hn ho
  subst ht hr hn ho; rfl

/-- Push a `ConvexPolyhedralRobot` forward by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`
(`main.tex:70`). -/
noncomputable def ConvexPolyhedralRobot.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) : ConvexPolyhedralRobot := by
  classical
  let L : Point3 →L[ℝ] Point3 := φ.linear.symm.toContinuousLinearMap
  let C : ℝ := ‖L‖ + 1
  have hC : 0 < C := by positivity
  refine
    { body := φ '' B.body
      isCompact := B.isCompact.image (continuous_affineEquiv φ)
      convex := B.convex.affine_image φ.toAffineMap
      vertices := B.vertices.image φ
      edges := B.edges.image (RobotEdge.mapAffine φ)
      faces := B.faces.image (RobotFace.mapAffine φ)
      body_eq_convexHull := ?_
      vertices_extreme := ?_
      edges_subset := ?_
      faces_subset := ?_
      edge_verts_mem := ?_
      face_frontier_subset_edges := ?_
      frontier_subset_features := ?_
      face_local_shift := ?_
      edge_local_shift := ?_ }
  · rw [B.body_eq_convexHull, Finset.coe_image]
    change φ.toAffineMap '' convexHull ℝ (B.vertices : Set Point3) =
      convexHull ℝ (φ.toAffineMap '' (B.vertices : Set Point3))
    exact φ.toAffineMap.image_convexHull (B.vertices : Set Point3)
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hex := B.vertices_extreme p hp
    refine ⟨⟨p, hex.1, rfl⟩, fun y hy z hz hmem => ?_⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rcases hz with ⟨z₀, hz₀, rfl⟩
    have hmem' : φ p ∈ φ.toAffineMap '' openSegment ℝ y₀ z₀ := by
      rwa [image_openSegment (𝕜 := ℝ) φ.toAffineMap]
    rcases hmem' with ⟨q, hq, hqeq⟩
    have hpeq : p = q := φ.injective hqeq.symm
    exact congrArg φ (hex.2 hy₀ hz₀ (hpeq ▸ hq))
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [RobotEdge.toSet_mapAffine]
    exact Set.image_mono (B.edges_subset e₀ he₀)
  · intro F hF
    rcases Finset.mem_image.mp hF with ⟨F₀, hF₀, rfl⟩
    exact Set.image_mono (B.faces_subset F₀ hF₀)
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have hv := B.edge_verts_mem e₀ he₀
    exact ⟨Finset.mem_image_of_mem φ hv.1, Finset.mem_image_of_mem φ hv.2⟩
  · intro F hF x hx
    rcases Finset.mem_image.mp hF with ⟨F₀, hF₀, rfl⟩
    rcases hx.1 with ⟨y, hy, rfl⟩
    have hynot : y ∉ F₀.relint := fun h => hx.2 ⟨y, h, rfl⟩
    rcases Set.mem_iUnion₂.mp (B.face_frontier_subset_edges F₀ hF₀ ⟨hy, hynot⟩) with ⟨e₀, he₀, hye⟩
    exact Set.mem_iUnion₂.mpr ⟨e₀.mapAffine φ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he₀),
      (RobotEdge.toSet_mapAffine φ e₀).symm ▸ ⟨y, hye, rfl⟩⟩
  · intro x hx
    rw [image_frontier_affineEquiv] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases B.frontier_subset_features hy with (hyV | hyE) | hyF
    · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hyV)))
    · rcases Set.mem_iUnion₂.mp hyE with ⟨e₀, he₀, hye⟩
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e₀.mapAffine φ,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he₀),
        (RobotEdge.openSet_mapAffine φ e₀).symm ▸ ⟨y, hye, rfl⟩⟩))
    · rcases Set.mem_iUnion₂.mp hyF with ⟨F₀, hF₀, hyf⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨F₀.mapAffine φ,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hF₀), ⟨y, hyf, rfl⟩⟩)
  · intro F hF b₀ hb₀
    rcases Finset.mem_image.mp hF with ⟨F₀, hF₀, rfl⟩
    rcases hb₀ with ⟨y₀, hy₀, rfl⟩
    rcases B.face_local_shift F₀ hF₀ y₀ hy₀ with ⟨r, hr, hshift⟩
    refine ⟨r / C, div_pos hr hC, fun b u hb hbb hu_orth hu_norm => ?_⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hy_dist : ‖y - y₀‖ < r := by
      have h1 : y - y₀ = L (φ y - φ y₀) := by
        rw [affineEquiv_sub]; simp [L]
      rw [h1]
      have h2 : ‖L (φ y - φ y₀)‖ ≤ C * ‖φ y - φ y₀‖ := by
        have := L.le_opNorm (φ y - φ y₀); dsimp only [C]; nlinarith [norm_nonneg (φ y - φ y₀)]
      have h3 : C * ‖φ y - φ y₀‖ < C * (r / C) := mul_lt_mul_of_pos_left hbb hC
      rw [mul_div_cancel₀ _ hC.ne'] at h3; linarith
    have hu'_norm : ‖φ.linear.symm u‖ < r := by
      have h2 : ‖L u‖ ≤ C * ‖u‖ := by
        have := L.le_opNorm u; dsimp only [C]; nlinarith [norm_nonneg u]
      have h3 : C * ‖u‖ < C * (r / C) := mul_lt_mul_of_pos_left hu_norm hC
      rw [mul_div_cancel₀ _ hC.ne'] at h3
      change ‖L u‖ < r; linarith
    have hu'_orth : inner ℝ F₀.normal (φ.linear.symm u) = 0 := by
      rwa [← inner_pullNormal]
    refine ⟨y + φ.linear.symm u, hshift y (φ.linear.symm u) hy hy_dist hu'_orth hu'_norm, ?_⟩
    have := φ.map_vadd y (φ.linear.symm u)
    simpa [vadd_eq_add, add_comm] using this
  · intro e he b₀ hb₀
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [RobotEdge.openSet_mapAffine] at hb₀
    rcases hb₀ with ⟨y₀, hy₀, rfl⟩
    rcases B.edge_local_shift e₀ he₀ y₀ hy₀ with ⟨r, hr, hshift⟩
    refine ⟨min r (r / C), lt_min hr (div_pos hr hC), fun b s hb hbb hs => ?_⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hy_dist : ‖y - y₀‖ < r := by
      have h1 : y - y₀ = L (φ y - φ y₀) := by rw [affineEquiv_sub]; simp [L]
      rw [h1]
      have h2 : ‖L (φ y - φ y₀)‖ ≤ C * ‖φ y - φ y₀‖ := by
        have := L.le_opNorm (φ y - φ y₀); dsimp only [C]; nlinarith [norm_nonneg (φ y - φ y₀)]
      have hbb' : ‖φ y - φ y₀‖ < r / C := lt_of_lt_of_le hbb (min_le_right _ _)
      have h3 : C * ‖φ y - φ y₀‖ < C * (r / C) := mul_lt_mul_of_pos_left hbb' hC
      rw [mul_div_cancel₀ _ hC.ne'] at h3; linarith
    have hs' : |s| < r := lt_of_lt_of_le hs (min_le_left _ _)
    refine ⟨y + s • e₀.dir, hshift y s hy hy_dist hs', ?_⟩
    have h1 := φ.map_vadd y (s • e₀.dir)
    simp only [vadd_eq_add, add_comm, map_smul] at h1
    rw [RobotEdge.dir_mapAffine]; exact h1

@[simp]
theorem ConvexPolyhedralRobot.mapAffine_body (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) : (B.mapAffine φ).body = φ '' B.body := by
  simp [ConvexPolyhedralRobot.mapAffine]

theorem ConvexPolyhedralRobot.mem_mapAffine_vertices (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) (p : Point3) :
    p ∈ (B.mapAffine φ).vertices ↔ ∃ p₀ ∈ B.vertices, φ p₀ = p := by
  classical
  simp [ConvexPolyhedralRobot.mapAffine]

theorem ConvexPolyhedralRobot.mem_mapAffine_edges (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) (e : RobotEdge) :
    e ∈ (B.mapAffine φ).edges ↔ ∃ e₀ ∈ B.edges, e₀.mapAffine φ = e := by
  classical
  simp [ConvexPolyhedralRobot.mapAffine]

theorem ConvexPolyhedralRobot.mem_mapAffine_faces (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) (F : RobotFace) :
    F ∈ (B.mapAffine φ).faces ↔ ∃ F₀ ∈ B.faces, F₀.mapAffine φ = F := by
  classical
  simp [ConvexPolyhedralRobot.mapAffine]

theorem ConvexPolyhedralRobot.mapAffine_symm_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) : (B.mapAffine φ).mapAffine φ.symm = B := by
  classical
  have hedge : ∀ e : RobotEdge, (e.mapAffine φ).mapAffine φ.symm = e := fun e => by
    cases e; simp [RobotEdge.mapAffine]
  have hface : ∀ F : RobotFace, (F.mapAffine φ).mapAffine φ.symm = F := fun F => by
    cases F with
    | mk toSet relint normal hnormal origin _ _ _ _ _ =>
      have hnorm : pullNormal φ.symm.linear (pullNormal φ.linear normal) = normal :=
        eq_of_inner_forall fun z => by
          rw [inner_pullNormal, inner_pullNormal]; simp
      have hto : φ.symm '' (φ '' toSet) = toSet := by ext x; simp
      have hre : φ.symm '' (φ '' relint) = relint := by ext x; simp
      simp only [RobotFace.mapAffine, hto, hre, hnorm, AffineEquiv.symm_apply_apply]
  cases B with
  | mk body _ _ vertices edges faces _ _ _ _ _ _ _ _ _ =>
    have hb : φ.symm '' (φ '' body) = body := by ext x; simp
    have hv : (vertices.image φ).image φ.symm = vertices := by ext x; simp
    have he : (edges.image (RobotEdge.mapAffine φ)).image (RobotEdge.mapAffine φ.symm) = edges := by
      ext e; simp [hedge]
    have hf : (faces.image (RobotFace.mapAffine φ)).image (RobotFace.mapAffine φ.symm) = faces := by
      ext F; simp [hface]
    simp only [ConvexPolyhedralRobot.mapAffine, hb, hv, he, hf]

/-- Standing general position `InGeneralPosition B scene` is preserved under any affine
equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`. -/
theorem InGeneralPosition.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) {B : ConvexPolyhedralRobot}
    {scene : ObstacleScene} (hgp : InGeneralPosition B scene) :
    InGeneralPosition (B.mapAffine φ) (scene.mapAffine φ) := by
  classical
  let L := φ.linear
  set dL := det3 (L e0) (L e1) (L e2)
  have hdL : dL ≠ 0 := det3_linearEquiv_ne_zero L
  set dP := det3 (pullNormal L e0) (pullNormal L e1) (pullNormal L e2)
  have hdP : dP ≠ 0 := fun h => by
    have := det3_pullNormal_mul L; rw [show det3 (pullNormal L e0) (pullNormal L e1)
      (pullNormal L e2) = dP from rfl, h, mul_zero] at this; norm_num at this
  have hTnorm : ∀ T : ObstacleTriangle, (T.mapAffine φ).normal = dL • pullNormal L T.normal :=
    fun T => by
      simp only [ObstacleTriangle.normal_eq_cross3, ObstacleTriangle.mapAffine_a,
        ObstacleTriangle.mapAffine_b, ObstacleTriangle.mapAffine_c, affineEquiv_sub]
      exact cross3_linearEquiv L (T.b - T.a) (T.c - T.a)
  have hV_mem := ConvexPolyhedralRobot.mem_mapAffine_vertices φ B
  have hE_mem := ConvexPolyhedralRobot.mem_mapAffine_edges φ B
  have hF_mem := ConvexPolyhedralRobot.mem_mapAffine_faces φ B
  -- Pull back contact specifications from `(B.mapAffine φ, scene.mapAffine φ)` to `(B, scene)`.
  let pullG : GenericContactSpec (B.mapAffine φ) (scene.mapAffine φ) → GenericContactSpec B scene
    | .vertex p hp T hT =>
        have h1 := (hV_mem p).mp hp
        have h2 := (ObstacleScene.allFaces_mapAffine φ scene).symm ▸ hT
        .vertex h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
    | .edge eB heB eC heC =>
        have h1 := (hE_mem eB).mp heB
        have h2 := (ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC
        .edge h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
    | .face F hF q hq =>
        have h1 := (hF_mem F).mp hF
        have h2 := (ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq
        .face h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
  have hpullG_inj : Function.Injective pullG := by
    intro O₁ O₂ h
    cases O₁ with
    | vertex p₁ hp₁ T₁ hT₁ =>
      cases O₂ with
      | vertex p₂ hp₂ T₂ hT₂ =>
        simp only [pullG, GenericContactSpec.vertex.injEq] at h
        have hp1 := ((hV_mem p₁).mp hp₁).choose_spec.2
        have hp2 := ((hV_mem p₂).mp hp₂).choose_spec.2
        have hT1 := ((ObstacleScene.allFaces_mapAffine φ scene).symm ▸ hT₁).choose_spec.2
        have hT2 := ((ObstacleScene.allFaces_mapAffine φ scene).symm ▸ hT₂).choose_spec.2
        have hpeq : p₁ = p₂ := by rw [← hp1, ← hp2, h.1]
        have hTeq : T₁ = T₂ := by rw [← hT1, ← hT2, h.2]
        subst hpeq hTeq; rfl
      | edge _ _ _ _ => simp [pullG] at h
      | face _ _ _ _ => simp [pullG] at h
    | edge eB₁ heB₁ eC₁ heC₁ =>
      cases O₂ with
      | vertex _ _ _ _ => simp [pullG] at h
      | edge eB₂ heB₂ eC₂ heC₂ =>
        simp only [pullG, GenericContactSpec.edge.injEq] at h
        have h1 := ((hE_mem eB₁).mp heB₁).choose_spec.2
        have h2 := ((hE_mem eB₂).mp heB₂).choose_spec.2
        have h3 := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC₁).choose_spec.2
        have h4 := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC₂).choose_spec.2
        have he1 : eB₁ = eB₂ := by rw [← h1, ← h2, h.1]
        have he2 : eC₁ = eC₂ := by rw [← h3, ← h4, h.2]
        subst he1 he2; rfl
      | face _ _ _ _ => simp [pullG] at h
    | face F₁ hF₁ q₁ hq₁ =>
      cases O₂ with
      | vertex _ _ _ _ => simp [pullG] at h
      | edge _ _ _ _ => simp [pullG] at h
      | face F₂ hF₂ q₂ hq₂ =>
        simp only [pullG, GenericContactSpec.face.injEq] at h
        have h1 := ((hF_mem F₁).mp hF₁).choose_spec.2
        have h2 := ((hF_mem F₂).mp hF₂).choose_spec.2
        have h3 := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq₁).choose_spec.2
        have h4 := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq₂).choose_spec.2
        have hF12 : F₁ = F₂ := by rw [← h1, ← h2, h.1]
        have hq12 : q₁ = q₂ := by rw [← h3, ← h4, h.2]
        subst hF12 hq12; rfl
  have hpullG_strict : ∀ (O : GenericContactSpec (B.mapAffine φ) (scene.mapAffine φ)) (v : Point3),
      RealizesStrictContact O v → RealizesStrictContact (pullG O) (L.symm v) := by
    intro O v hO
    have hmap_add : ∀ x : Point3, φ (x + L.symm v) = φ x + v := fun x => by
      have := φ.map_vadd x (L.symm v); simpa [L, vadd_eq_add, add_comm] using this
    cases O with
    | vertex p hp T hT =>
      dsimp only [pullG] at hO ⊢
      rw [realizesStrictContact_vertex] at hO ⊢
      have hp' := ((hV_mem p).mp hp).choose_spec.2
      have hT' := ((ObstacleScene.allFaces_mapAffine φ scene).symm ▸ hT).choose_spec.2
      rw [← hp', ← hT', ObstacleTriangle.relint_mapAffine] at hO
      rcases hO with ⟨y, hy, hyEq⟩
      exact (φ.injective ((hmap_add _).trans hyEq.symm)) ▸ hy
    | edge eB heB eC heC =>
      dsimp only [pullG] at hO ⊢
      rw [realizesStrictContact_edge] at hO ⊢
      have heB' := ((hE_mem eB).mp heB).choose_spec.2
      have heC' := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC).choose_spec.2
      rw [← heB', ← heC', RobotEdge.openSet_mapAffine, ObstacleEdge.openSet_mapAffine] at hO
      rcases hO with ⟨x, ⟨_, ⟨b, hb, rfl⟩, hbv⟩, ⟨c, hc, hcx⟩⟩
      have hceq : b + L.symm v = c := φ.injective ((hmap_add b).trans (hbv.trans hcx.symm))
      exact ⟨c, ⟨b, hb, hceq⟩, hc⟩
    | face F hF q hq =>
      dsimp only [pullG] at hO ⊢
      rw [realizesStrictContact_face] at hO ⊢
      have hF' := ((hF_mem F).mp hF).choose_spec.2
      have hq' := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq).choose_spec.2
      rw [← hF', ← hq'] at hO
      rcases hO with ⟨_, ⟨f, hf, rfl⟩, hfv⟩
      exact ⟨f, hf, φ.injective ((hmap_add f).trans hfv)⟩
  let pullS : SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ) →
      SinglyDegenerateSpec B scene
    | .vertexEdge p hp eC heC =>
        have h1 := (hV_mem p).mp hp
        have h2 := (ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC
        .vertexEdge h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
    | .edgeVertex eB heB q hq =>
        have h1 := (hE_mem eB).mp heB
        have h2 := (ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq
        .edgeVertex h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
  have hpullS_inj : Function.Injective pullS := by
    intro D₁ D₂ h
    cases D₁ with
    | vertexEdge p₁ hp₁ eC₁ heC₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ =>
        simp only [pullS, SinglyDegenerateSpec.vertexEdge.injEq] at h
        have h1 := ((hV_mem p₁).mp hp₁).choose_spec.2
        have h2 := ((hV_mem p₂).mp hp₂).choose_spec.2
        have h3 := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC₁).choose_spec.2
        have h4 := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC₂).choose_spec.2
        have hp : p₁ = p₂ := by rw [← h1, ← h2, h.1]
        have he : eC₁ = eC₂ := by rw [← h3, ← h4, h.2]
        subst hp he; rfl
      | edgeVertex _ _ _ _ => simp [pullS] at h
    | edgeVertex eB₁ heB₁ q₁ hq₁ =>
      cases D₂ with
      | vertexEdge _ _ _ _ => simp [pullS] at h
      | edgeVertex eB₂ heB₂ q₂ hq₂ =>
        simp only [pullS, SinglyDegenerateSpec.edgeVertex.injEq] at h
        have h1 := ((hE_mem eB₁).mp heB₁).choose_spec.2
        have h2 := ((hE_mem eB₂).mp heB₂).choose_spec.2
        have h3 := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq₁).choose_spec.2
        have h4 := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq₂).choose_spec.2
        have he : eB₁ = eB₂ := by rw [← h1, ← h2, h.1]
        have hq : q₁ = q₂ := by rw [← h3, ← h4, h.2]
        subst he hq; rfl
  have hpullS_closed :
      ∀ (D : SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ)) (v : Point3),
      RealizesClosedSinglyDeg D v → RealizesClosedSinglyDeg (pullS D) (L.symm v) := by
    intro D v hD
    have hmap_add : ∀ x : Point3, φ (x + L.symm v) = φ x + v := fun x => by
      have := φ.map_vadd x (L.symm v); simpa [L, vadd_eq_add, add_comm] using this
    cases D with
    | vertexEdge p hp eC heC =>
      dsimp only [pullS] at hD ⊢
      rw [realizesClosedSinglyDeg_vertexEdge] at hD ⊢
      have hp' := ((hV_mem p).mp hp).choose_spec.2
      have heC' := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC).choose_spec.2
      rw [← hp', ← heC', ObstacleEdge.toSet_mapAffine] at hD
      rcases hD with ⟨y, hy, hyEq⟩
      exact (φ.injective ((hmap_add _).trans hyEq.symm)) ▸ hy
    | edgeVertex eB heB q hq =>
      dsimp only [pullS] at hD ⊢
      rw [realizesClosedSinglyDeg_edgeVertex] at hD ⊢
      have heB' := ((hE_mem eB).mp heB).choose_spec.2
      have hq' := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq).choose_spec.2
      rw [← heB', ← hq', RobotEdge.toSet_mapAffine] at hD
      rcases hD with ⟨_, ⟨b, hb, rfl⟩, hbv⟩
      exact ⟨b, hb, φ.injective ((hmap_add b).trans hbv)⟩
  have hpullS_strict :
      ∀ (D : SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ)) (v : Point3),
      RealizesStrictSinglyDeg D v → RealizesStrictSinglyDeg (pullS D) (L.symm v) := by
    intro D v hD
    have hmap_add : ∀ x : Point3, φ (x + L.symm v) = φ x + v := fun x => by
      have := φ.map_vadd x (L.symm v); simpa [L, vadd_eq_add, add_comm] using this
    cases D with
    | vertexEdge p hp eC heC =>
      dsimp only [pullS] at hD ⊢
      rw [realizesStrictSinglyDeg_vertexEdge] at hD ⊢
      have hp' := ((hV_mem p).mp hp).choose_spec.2
      have heC' := ((ObstacleScene.allEdges_mapAffine φ scene).symm ▸ heC).choose_spec.2
      rw [← hp', ← heC', ObstacleEdge.openSet_mapAffine] at hD
      rcases hD with ⟨y, hy, hyEq⟩
      exact (φ.injective ((hmap_add _).trans hyEq.symm)) ▸ hy
    | edgeVertex eB heB q hq =>
      dsimp only [pullS] at hD ⊢
      rw [realizesStrictSinglyDeg_edgeVertex] at hD ⊢
      have heB' := ((hE_mem eB).mp heB).choose_spec.2
      have hq' := ((ObstacleScene.allVertices_mapAffine φ scene).symm ▸ hq).choose_spec.2
      rw [← heB', ← hq', RobotEdge.openSet_mapAffine] at hD
      rcases hD with ⟨_, ⟨b, hb, rfl⟩, hbv⟩
      exact ⟨b, hb, φ.injective ((hmap_add b).trans hbv)⟩
  have hfree_pull : ∀ v, IsFreePlacement (B.mapAffine φ).body (scene.mapAffine φ) v →
      IsFreePlacement B.body scene (L.symm v) := fun v hv => by
    rw [ConvexPolyhedralRobot.mapAffine_body] at hv
    have hv' : IsFreePlacement (φ '' B.body) (scene.mapAffine φ) (φ.linear (L.symm v)) := by
      simpa [L] using hv
    exact (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene (L.symm v)).mp hv'
  refine
    { face_not_parallel_robotEdge := ?_
      edge_not_parallel_robotEdge := ?_
      edge_not_parallel_robotFace := ?_
      face_not_parallel_robotFace := ?_
      chord_not_parallel_face := ?_
      distinct_face_slices_nonparallel := ?_
      face_verts_distinct_height := ?_
      three_vertex_plane_gp := ?_
      edge_proj_nonparallel := ?_
      distinct_verts_distinct_face_plane := ?_
      three_vertex_unique := ?_
      three_strict_generic_unique := ?_
      singly_deg_generic_unique := ?_
      no_four_strict_generic := ?_
      parallel_edges_not_same_obstacle_edge := ?_
      nonparallel_edges_contact_planes_nonparallel := ?_
      no_two_distinct_singly_deg := ?_ }
  · intro T hT e he
    rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
    rcases (hE_mem e).mp he with ⟨e₀, he₀, rfl⟩
    rw [hTnorm T₀, RobotEdge.dir_mapAffine, inner_smul_left, inner_pullNormal_apply]
    exact mul_ne_zero hdL (hgp.face_not_parallel_robotEdge T₀ hT₀ e₀ he₀)
  · intro eC heC eB heB
    rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
    rcases (hE_mem eB).mp heB with ⟨eB₀, heB₀, rfl⟩
    rw [obstacleEdge_dir_mapAffine, RobotEdge.dir_mapAffine, cross3_linearEquiv]
    exact smul_ne_zero hdL
      (pullNormal_ne_zero L (hgp.edge_not_parallel_robotEdge eC₀ heC₀ eB₀ heB₀))
  · intro eC heC F hF
    rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
    rcases (hF_mem F).mp hF with ⟨F₀, hF₀, rfl⟩
    rw [obstacleEdge_dir_mapAffine]
    change inner ℝ (pullNormal L F₀.normal) (L eC₀.dir) ≠ 0
    rw [inner_pullNormal_apply]
    exact hgp.edge_not_parallel_robotFace eC₀ heC₀ F₀ hF₀
  · intro T hT F hF
    rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
    rcases (hF_mem F).mp hF with ⟨F₀, hF₀, rfl⟩
    rw [hTnorm T₀]
    change cross3 (dL • pullNormal L T₀.normal) (pullNormal L F₀.normal) ≠ 0
    have hsm : cross3 (dL • pullNormal L T₀.normal) (pullNormal L F₀.normal) =
        dL • cross3 (pullNormal L T₀.normal) (pullNormal L F₀.normal) := by
      apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two,
        PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hsm, cross3_pullNormal, smul_smul]
    exact smul_ne_zero (mul_ne_zero hdL hdP)
      (fun h => hgp.face_not_parallel_robotFace T₀ hT₀ F₀ hF₀ (L.injective (by simpa using h)))
  · intro p₁ hp₁ p₂ hp₂ hpne T hT
    rcases (hV_mem p₁).mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases (hV_mem p₂).mp hp₂ with ⟨q₂, hq₂, rfl⟩
    rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
    rw [hTnorm T₀, affineEquiv_sub, inner_smul_left, inner_pullNormal_apply]
    exact mul_ne_zero hdL (hgp.chord_not_parallel_face q₁ hq₁ q₂ hq₂ (fun h => hpne (by rw [h]))
      T₀ hT₀)
  · intro F hF T₁ hT₁ T₂ hT₂ hne
    rcases (hF_mem F).mp hF with ⟨F₀, hF₀, rfl⟩
    rw [ObstacleScene.allFaces_mapAffine] at hT₁ hT₂
    rcases hT₁ with ⟨T₁₀, hT₁₀, rfl⟩; rcases hT₂ with ⟨T₂₀, hT₂₀, rfl⟩
    rw [hTnorm T₁₀, hTnorm T₂₀]
    change det3 (dL • pullNormal L T₁₀.normal) (dL • pullNormal L T₂₀.normal)
      (pullNormal L F₀.normal) ≠ 0
    have hsc : det3 (dL • pullNormal L T₁₀.normal) (dL • pullNormal L T₂₀.normal)
        (pullNormal L F₀.normal) =
        dL * dL * det3 (pullNormal L T₁₀.normal) (pullNormal L T₂₀.normal)
          (pullNormal L F₀.normal) := by
      simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsc, det3_pullNormal]
    exact mul_ne_zero (mul_ne_zero hdL hdL) (mul_ne_zero hdP
      (hgp.distinct_face_slices_nonparallel F₀ hF₀ T₁₀ hT₁₀ T₂₀ hT₂₀ (fun h => hne (by rw [h]))))
  · intro F hF T hT
    rcases (hF_mem F).mp hF with ⟨F₀, hF₀, rfl⟩
    rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
    have h := hgp.face_verts_distinct_height F₀ hF₀ T₀ hT₀
    have hsub : ∀ x y : Point3, inner ℝ F₀.normal x ≠ inner ℝ F₀.normal y →
        inner ℝ (F₀.mapAffine φ).normal (φ x) ≠ inner ℝ (F₀.mapAffine φ).normal (φ y) := by
      intro x y hxy heq; apply hxy
      have h1 : inner ℝ (pullNormal L F₀.normal) (φ x - φ y) = 0 := by
        rw [inner_sub_right]; exact sub_eq_zero.mpr heq
      rw [affineEquiv_sub, inner_pullNormal_apply, inner_sub_right] at h1
      linarith
    simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b,
      ObstacleTriangle.mapAffine_c]
    exact ⟨hsub T₀.a T₀.b h.1, hsub T₀.a T₀.c h.2.1, hsub T₀.b T₀.c h.2.2⟩
  · intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    rcases (hV_mem p₀).mp hp₀ with ⟨q₀, hq₀, rfl⟩
    rcases (hV_mem p₁).mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases (hV_mem p₂).mp hp₂ with ⟨q₂, hq₂, rfl⟩
    have h3 := hgp.three_vertex_plane_gp q₀ hq₀ q₁ hq₁ q₂ hq₂
      (fun h => h01 (by rw [h])) (fun h => h02 (by rw [h])) (fun h => h12 (by rw [h]))
    set n₀ := cross3 (q₁ - q₀) (q₂ - q₀)
    have hn_eq : cross3 (φ q₁ - φ q₀) (φ q₂ - φ q₀) = dL • pullNormal L n₀ := by
      rw [affineEquiv_sub, affineEquiv_sub]; exact cross3_linearEquiv L (q₁ - q₀) (q₂ - q₀)
    refine ⟨fun T hT => ?_, fun T₁ hT₁ T₂ hT₂ hTne => ?_, fun T hT => ?_⟩
    · rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
      rw [hTnorm T₀, hn_eq]
      have hsc : cross3 (dL • pullNormal L T₀.normal) (dL • pullNormal L n₀) =
          (dL * dL * dP) • L (cross3 T₀.normal n₀) := by
        have h1 : cross3 (dL • pullNormal L T₀.normal) (dL • pullNormal L n₀) =
            (dL * dL) • cross3 (pullNormal L T₀.normal) (pullNormal L n₀) := by
          apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two,
            PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [h1, cross3_pullNormal, smul_smul]
      rw [hsc]
      exact smul_ne_zero (mul_ne_zero (mul_ne_zero hdL hdL) hdP)
        (fun h => h3.1 T₀ hT₀ (L.injective (by simpa using h)))
    · rw [ObstacleScene.allFaces_mapAffine] at hT₁ hT₂
      rcases hT₁ with ⟨T₁₀, hT₁₀, rfl⟩; rcases hT₂ with ⟨T₂₀, hT₂₀, rfl⟩
      rw [hTnorm T₁₀, hTnorm T₂₀, hn_eq]
      have hsc : det3 (dL • pullNormal L T₁₀.normal) (dL • pullNormal L T₂₀.normal)
          (dL • pullNormal L n₀) =
          dL * dL * dL * det3 (pullNormal L T₁₀.normal) (pullNormal L T₂₀.normal)
            (pullNormal L n₀) := by
        simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsc, det3_pullNormal]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hdL hdL) hdL)
        (mul_ne_zero hdP (h3.2.1 T₁₀ hT₁₀ T₂₀ hT₂₀ (fun h => hTne (by rw [h]))))
    · rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
      have h := h3.2.2 T₀ hT₀
      have hsub : ∀ x y : Point3, inner ℝ n₀ x ≠ inner ℝ n₀ y →
          inner ℝ (dL • pullNormal L n₀) (φ x) ≠ inner ℝ (dL • pullNormal L n₀) (φ y) := by
        intro x y hxy heq; apply hxy
        have h1 : inner ℝ (dL • pullNormal L n₀) (φ x - φ y) = 0 := by
          rw [inner_sub_right]; exact sub_eq_zero.mpr heq
        rw [affineEquiv_sub, inner_smul_left, inner_pullNormal_apply] at h1
        have h2 := (mul_eq_zero.mp (by simpa using h1)).resolve_left hdL
        rw [inner_sub_right] at h2; linarith
      rw [hn_eq]; simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b,
        ObstacleTriangle.mapAffine_c]
      exact ⟨hsub T₀.a T₀.b h.1, hsub T₀.a T₀.c h.2.1, hsub T₀.b T₀.c h.2.2⟩
  · intro eB heB e₁ he₁ e₂ he₂ hne
    rcases (hE_mem eB).mp heB with ⟨eB₀, heB₀, rfl⟩
    rw [ObstacleScene.allEdges_mapAffine] at he₁ he₂
    rcases he₁ with ⟨e₁₀, he₁₀, rfl⟩; rcases he₂ with ⟨e₂₀, he₂₀, rfl⟩
    rw [obstacleEdge_dir_mapAffine, obstacleEdge_dir_mapAffine, RobotEdge.dir_mapAffine,
      det3_linearEquiv]
    exact mul_ne_zero hdL (hgp.edge_proj_nonparallel eB₀ heB₀ e₁₀ he₁₀ e₂₀ he₂₀
      (fun h => hne (by rw [h])))
  · intro F₁ hF₁ F₂ hF₂ hpar q₁ hq₁ q₂ hq₂ hqne
    rcases (hF_mem F₁).mp hF₁ with ⟨F₁₀, hF₁₀, rfl⟩
    rcases (hF_mem F₂).mp hF₂ with ⟨F₂₀, hF₂₀, rfl⟩
    rw [ObstacleScene.allVertices_mapAffine] at hq₁ hq₂
    rcases hq₁ with ⟨r₁, hr₁, rfl⟩; rcases hq₂ with ⟨r₂, hr₂, rfl⟩
    have hpar0 : AreParallel3 F₁₀.normal F₂₀.normal := by
      change cross3 (pullNormal L F₁₀.normal) (pullNormal L F₂₀.normal) = 0 at hpar
      rw [cross3_pullNormal] at hpar
      have h0 := (smul_eq_zero.mp hpar).resolve_left hdP
      exact L.injective (by simpa using h0)
    change inner ℝ (pullNormal L F₁₀.normal) (φ r₁ - φ F₁₀.origin) ≠
      inner ℝ (pullNormal L F₁₀.normal) (φ r₂ - φ F₂₀.origin)
    rw [affineEquiv_sub, affineEquiv_sub, inner_pullNormal_apply, inner_pullNormal_apply]
    exact hgp.distinct_verts_distinct_face_plane F₁₀ hF₁₀ F₂₀ hF₂₀ hpar0 r₁ hr₁ r₂ hr₂
      (fun h => hqne (by rw [h]))
  · intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12 T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12 v₁ hv₁ v₂ hv₂
    rcases (hV_mem p₀).mp hp₀ with ⟨q₀, hq₀, rfl⟩
    rcases (hV_mem p₁).mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases (hV_mem p₂).mp hp₂ with ⟨q₂, hq₂, rfl⟩
    rw [ObstacleScene.allFaces_mapAffine] at hT₀ hT₁ hT₂
    rcases hT₀ with ⟨T₀', hT₀', rfl⟩; rcases hT₁ with ⟨T₁', hT₁', rfl⟩
    rcases hT₂ with ⟨T₂', hT₂', rfl⟩
    have pullT : ∀ (q v : Point3) (T : ObstacleTriangle),
        φ q + v ∈ (T.mapAffine φ).toSet → q + L.symm v ∈ T.toSet := fun q v T hm => by
      rw [ObstacleTriangle.toSet_mapAffine] at hm; rcases hm with ⟨y, hy, hyEq⟩
      have h1 : φ (q + L.symm v) = φ q + v := by
        have := φ.map_vadd q (L.symm v); simpa [L, vadd_eq_add, add_comm] using this
      exact (φ.injective (h1.trans hyEq.symm)) ▸ hy
    have heq := hgp.three_vertex_unique q₀ hq₀ q₁ hq₁ q₂ hq₂
      (fun h => h01 (by rw [h])) (fun h => h02 (by rw [h])) (fun h => h12 (by rw [h]))
      T₀' hT₀' T₁' hT₁' T₂' hT₂'
      (fun h => hT01 (by rw [h])) (fun h => hT02 (by rw [h])) (fun h => hT12 (by rw [h]))
      ⟨pullT q₀ v₁ T₀' hv₁.1, pullT q₁ v₁ T₁' hv₁.2.1, pullT q₂ v₁ T₂' hv₁.2.2⟩
      ⟨pullT q₀ v₂ T₀' hv₂.1, pullT q₁ v₂ T₁' hv₂.2.1, pullT q₂ v₂ T₂' hv₂.2.2⟩
    exact L.symm.injective heq
  · intro O₁ O₂ O₃ h12 h13 h23 v₁ hv₁ v₂ hv₂
    have heq := hgp.three_strict_generic_unique (pullG O₁) (pullG O₂) (pullG O₃)
      (fun h => h12 (hpullG_inj h)) (fun h => h13 (hpullG_inj h)) (fun h => h23 (hpullG_inj h))
      ⟨hpullG_strict O₁ v₁ hv₁.1, hpullG_strict O₂ v₁ hv₁.2.1, hpullG_strict O₃ v₁ hv₁.2.2⟩
      ⟨hpullG_strict O₁ v₂ hv₂.1, hpullG_strict O₂ v₂ hv₂.2.1, hpullG_strict O₃ v₂ hv₂.2.2⟩
    exact L.symm.injective heq
  · intro D O v₁ hv₁ v₂ hv₂
    have heq := hgp.singly_deg_generic_unique (pullS D) (pullG O)
      ⟨hfree_pull v₁ hv₁.1, hpullS_closed D v₁ hv₁.2.1, hpullG_strict O v₁ hv₁.2.2⟩
      ⟨hfree_pull v₂ hv₂.1, hpullS_closed D v₂ hv₂.2.1, hpullG_strict O v₂ hv₂.2.2⟩
    exact L.symm.injective heq
  · intro v O₁ O₂ O₃ O₄ h12 h13 h14 h23 h24 h34 h
    exact hgp.no_four_strict_generic (L.symm v) (pullG O₁) (pullG O₂) (pullG O₃) (pullG O₄)
      (fun e => h12 (hpullG_inj e)) (fun e => h13 (hpullG_inj e)) (fun e => h14 (hpullG_inj e))
      (fun e => h23 (hpullG_inj e)) (fun e => h24 (hpullG_inj e)) (fun e => h34 (hpullG_inj e))
      ⟨hpullG_strict O₁ v h.1, hpullG_strict O₂ v h.2.1, hpullG_strict O₃ v h.2.2.1,
        hpullG_strict O₄ v h.2.2.2⟩
  · intro e₁ he₁ e₂ he₂ hne hpar eC heC
    rcases (hE_mem e₁).mp he₁ with ⟨e₁₀, he₁₀, rfl⟩
    rcases (hE_mem e₂).mp he₂ with ⟨e₂₀, he₂₀, rfl⟩
    rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
    have hpar0 : AreParallel3 e₁₀.dir e₂₀.dir := by
      change cross3 (e₁₀.mapAffine φ).dir (e₂₀.mapAffine φ).dir = 0 at hpar
      rw [RobotEdge.dir_mapAffine, RobotEdge.dir_mapAffine, cross3_linearEquiv] at hpar
      have h0 := (smul_eq_zero.mp hpar).resolve_left hdL
      exact pullNormal_injective L (by rwa [pullNormal_zero])
    change det3 (φ e₂₀.a - φ e₁₀.a) (e₁₀.mapAffine φ).dir (eC₀.mapAffine φ).dir ≠ 0
    rw [affineEquiv_sub, RobotEdge.dir_mapAffine, obstacleEdge_dir_mapAffine, det3_linearEquiv]
    exact mul_ne_zero hdL (hgp.parallel_edges_not_same_obstacle_edge e₁₀ he₁₀ e₂₀ he₂₀
      (fun h => hne (by rw [h])) hpar0 eC₀ heC₀)
  · intro eB₁ heB₁ eB₂ heB₂ hnpar eC₁ heC₁ eC₂ heC₂
    rcases (hE_mem eB₁).mp heB₁ with ⟨eB₁₀, heB₁₀, rfl⟩
    rcases (hE_mem eB₂).mp heB₂ with ⟨eB₂₀, heB₂₀, rfl⟩
    rw [ObstacleScene.allEdges_mapAffine] at heC₁ heC₂
    rcases heC₁ with ⟨eC₁₀, heC₁₀, rfl⟩; rcases heC₂ with ⟨eC₂₀, heC₂₀, rfl⟩
    have hnpar0 : ¬ AreParallel3 eB₁₀.dir eB₂₀.dir := fun h0 => hnpar (by
      change cross3 (eB₁₀.mapAffine φ).dir (eB₂₀.mapAffine φ).dir = 0
      rw [RobotEdge.dir_mapAffine, RobotEdge.dir_mapAffine, cross3_linearEquiv, h0,
        pullNormal_zero, smul_zero])
    rw [obstacleEdge_dir_mapAffine, obstacleEdge_dir_mapAffine, RobotEdge.dir_mapAffine,
      RobotEdge.dir_mapAffine, cross3_linearEquiv, cross3_linearEquiv]
    have hsc : cross3 (dL • pullNormal L (cross3 eC₁₀.dir eB₁₀.dir))
        (dL • pullNormal L (cross3 eC₂₀.dir eB₂₀.dir)) =
        (dL * dL * dP) • L (cross3 (cross3 eC₁₀.dir eB₁₀.dir) (cross3 eC₂₀.dir eB₂₀.dir)) := by
      have h1 : cross3 (dL • pullNormal L (cross3 eC₁₀.dir eB₁₀.dir))
          (dL • pullNormal L (cross3 eC₂₀.dir eB₂₀.dir)) =
          (dL * dL) • cross3 (pullNormal L (cross3 eC₁₀.dir eB₁₀.dir))
            (pullNormal L (cross3 eC₂₀.dir eB₂₀.dir)) := by
        apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two,
          PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [h1, cross3_pullNormal, smul_smul]
    rw [hsc]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero hdL hdL) hdP)
      (fun h => hgp.nonparallel_edges_contact_planes_nonparallel eB₁₀ heB₁₀ eB₂₀ heB₂₀ hnpar0
        eC₁₀ heC₁₀ eC₂₀ heC₂₀ (L.injective (by simpa using h)))
  · intro D₁ D₂ hne v hfree h1 h2
    exact hgp.no_two_distinct_singly_deg (pullS D₁) (pullS D₂) (fun h => hne (hpullS_inj h))
      (L.symm v) (hfree_pull v hfree) (hpullS_strict D₁ v h1) (hpullS_strict D₂ v h2)

/-- Exact affine equivariance of `TripleContactPlacementsWoThreeNonparallelEdges` (`main.tex:70`).
-/
theorem tripleContactPlacementsWoThreeNonparallelEdges_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    TripleContactPlacementsWoThreeNonparallelEdges (B.mapAffine φ) (scene.mapAffine φ) =
      φ.linear '' TripleContactPlacementsWoThreeNonparallelEdges B scene := by
  classical
  let L := φ.linear
  have hdL : det3 (L e0) (L e1) (L e2) ≠ 0 := det3_linearEquiv_ne_zero L
  have hpush_dir : ∀ e₁ e₂ : RobotEdge,
      AreParallel3 (e₁.mapAffine φ).dir (e₂.mapAffine φ).dir ↔ AreParallel3 e₁.dir e₂.dir :=
    fun e₁ e₂ => by
      simp only [areParallel3_iff, RobotEdge.dir_mapAffine, cross3_linearEquiv]
      constructor
      · intro h
        have h0 := (smul_eq_zero.mp h).resolve_left hdL
        exact pullNormal_injective L (by rwa [pullNormal_zero])
      · intro h; rw [h, pullNormal_zero, smul_zero]
  let pushG : GenericContactSpec B scene →
      GenericContactSpec (B.mapAffine φ) (scene.mapAffine φ)
    | .vertex p hp T hT =>
        .vertex (φ p) ((ConvexPolyhedralRobot.mem_mapAffine_vertices φ B _).mpr ⟨p, hp, rfl⟩)
          (T.mapAffine φ) (by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T, hT, rfl⟩)
    | .edge eB heB eC heC =>
        .edge (eB.mapAffine φ)
          ((ConvexPolyhedralRobot.mem_mapAffine_edges φ B _).mpr ⟨eB, heB, rfl⟩)
          (eC.mapAffine φ) (by rw [ObstacleScene.allEdges_mapAffine]; exact ⟨eC, heC, rfl⟩)
    | .face F hF q hq =>
        .face (F.mapAffine φ)
          ((ConvexPolyhedralRobot.mem_mapAffine_faces φ B _).mpr ⟨F, hF, rfl⟩)
          (φ q) (by rw [ObstacleScene.allVertices_mapAffine]; exact ⟨q, hq, rfl⟩)
  have hpushG_bij : Function.Bijective pushG := by
    constructor
    · intro O₁ O₂ h
      cases O₁ <;> cases O₂ <;>
        simp only [pushG, GenericContactSpec.vertex.injEq, GenericContactSpec.edge.injEq,
          GenericContactSpec.face.injEq, reduceCtorEq] at h
      · have h1 := φ.injective h.1; have h2 := ObstacleTriangle.mapAffine_injective φ h.2
        subst h1 h2; rfl
      · have h1 := RobotEdge.mapAffine_injective φ h.1
        have h2 := ObstacleEdge.mapAffine_injective φ h.2
        subst h1 h2; rfl
      · have h1 := RobotFace.mapAffine_injective φ h.1; have h2 := φ.injective h.2
        subst h1 h2; rfl
    · intro O
      cases O with
      | vertex p hp T hT =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_vertices φ B p).mp hp with ⟨p₀, hp₀, rfl⟩
        rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
        exact ⟨.vertex p₀ hp₀ T₀ hT₀, rfl⟩
      | edge eB heB eC heC =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_edges φ B eB).mp heB with ⟨eB₀, heB₀, rfl⟩
        rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
        exact ⟨.edge eB₀ heB₀ eC₀ heC₀, rfl⟩
      | face F hF q hq =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_faces φ B F).mp hF with ⟨F₀, hF₀, rfl⟩
        rw [ObstacleScene.allVertices_mapAffine] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
        exact ⟨.face F₀ hF₀ q₀ hq₀, rfl⟩
  have hstrict_iff : ∀ (O : GenericContactSpec B scene) (v : Point3),
      RealizesStrictContact (pushG O) (L v) ↔ RealizesStrictContact O v := fun O v => by
    have hmap_add : ∀ x : Point3, φ (x + v) = φ x + L v := fun x => by
      have := φ.map_vadd x v; simpa [L, vadd_eq_add, add_comm] using this
    cases O with
    | vertex p _ T _ =>
      simp only [pushG, realizesStrictContact_vertex,         ObstacleTriangle.relint_mapAffine,
        Set.mem_image]
      exact ⟨fun ⟨y, hy, hyeq⟩ => (φ.injective ((hmap_add p).trans hyeq.symm)) ▸ hy,
        fun h => ⟨p + v, h, hmap_add p⟩⟩
    | edge eB _ eC _ =>
      simp only [pushG, realizesStrictContact_edge,
        RobotEdge.openSet_mapAffine,
        ObstacleEdge.openSet_mapAffine, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, hbv⟩, ⟨c, hc, hcx⟩⟩
        exact ⟨c, ⟨b, hb, φ.injective ((hmap_add b).trans (hbv.trans hcx.symm))⟩, hc⟩
      · rintro ⟨c, ⟨b, hb, hbv⟩, hc⟩
        exact ⟨φ c, ⟨φ b, ⟨b, hb, rfl⟩, (hmap_add b).symm.trans (congrArg φ hbv)⟩, ⟨c, hc, rfl⟩⟩
    | face F _ q _ =>
      simp only [pushG,         realizesStrictContact_face, RobotFace.mapAffine, Set.mem_image]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hfv⟩ => ⟨f, hf, φ.injective ((hmap_add f).trans hfv)⟩,
        fun ⟨f, hf, hfv⟩ => ⟨φ f, ⟨f, hf, rfl⟩, (hmap_add f).symm.trans (congrArg φ hfv)⟩⟩
  have hinv_iff : ∀ O₁ O₂ O₃ : GenericContactSpec B scene,
      InvolvesThreeNonparallelEdges (pushG O₁) (pushG O₂) (pushG O₃) ↔
        InvolvesThreeNonparallelEdges O₁ O₂ O₃ := fun O₁ O₂ O₃ => by
    cases O₁ <;> cases O₂ <;> cases O₃ <;> first
      | (dsimp only [pushG]; simp only [involvesThreeNonparallelEdges_edge, hpush_dir])
      | simp [pushG, involvesThreeNonparallelEdges_iff]
  ext w
  constructor
  · rintro ⟨hfree, O₁, O₂, O₃, h12, h13, h23, hwo, hr1, hr2, hr3⟩
    rcases hpushG_bij.2 O₁ with ⟨P₁, rfl⟩
    rcases hpushG_bij.2 O₂ with ⟨P₂, rfl⟩
    rcases hpushG_bij.2 O₃ with ⟨P₃, rfl⟩
    refine ⟨L.symm w, ⟨?_, P₁, P₂, P₃, fun h => h12 (by rw [h]), fun h => h13 (by rw [h]),
      fun h => h23 (by rw [h]), fun h => hwo ((hinv_iff P₁ P₂ P₃).mpr h), ?_, ?_, ?_⟩,
      L.apply_symm_apply w⟩
    · rw [ConvexPolyhedralRobot.mapAffine_body] at hfree
      exact (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene (L.symm w)).mp
        (by simpa [L] using hfree)
    · exact (hstrict_iff P₁ (L.symm w)).mp (by simpa [L] using hr1)
    · exact (hstrict_iff P₂ (L.symm w)).mp (by simpa [L] using hr2)
    · exact (hstrict_iff P₃ (L.symm w)).mp (by simpa [L] using hr3)
  · rintro ⟨v, ⟨hfree, O₁, O₂, O₃, h12, h13, h23, hwo, hr1, hr2, hr3⟩, rfl⟩
    refine ⟨?_, pushG O₁, pushG O₂, pushG O₃, fun h => h12 (hpushG_bij.1 h),
      fun h => h13 (hpushG_bij.1 h), fun h => h23 (hpushG_bij.1 h),
      fun h => hwo ((hinv_iff O₁ O₂ O₃).mp h), (hstrict_iff O₁ v).mpr hr1,
      (hstrict_iff O₂ v).mpr hr2, (hstrict_iff O₃ v).mpr hr3⟩
    rw [ConvexPolyhedralRobot.mapAffine_body]
    exact (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene v).mpr hfree

/-- Exact affine invariance of `freeSpaceComplexity` (`main.tex:70`): any invertible affine
transformation `φ` preserves the vertex, edge, and face counts of the free space `ℱ`. -/
theorem freeSpaceComplexity_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    freeSpaceComplexity (B.mapAffine φ) (scene.mapAffine φ) = freeSpaceComplexity B scene := by
  classical
  let L := φ.linear
  let hL : Point3 ≃ₜ Point3 := L.toContinuousLinearEquiv.toHomeomorph
  have hL_apply : ∀ v, hL v = L v := fun _ => rfl
  have hfree_eq : freeSpace (B.mapAffine φ).body (scene.mapAffine φ) =
      L '' freeSpace B.body scene := by
    ext w; simp only [mem_freeSpace_iff, Set.mem_image,
      ConvexPolyhedralRobot.mapAffine_body]
    constructor
    · intro hw
      refine ⟨L.symm w, (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene (L.symm w)).mp
        (by simpa [L] using hw), L.apply_symm_apply w⟩
    · rintro ⟨v, hv, rfl⟩
      exact (ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene v).mpr hv
  let pushG : GenericContactSpec B scene →
      GenericContactSpec (B.mapAffine φ) (scene.mapAffine φ)
    | .vertex p hp T hT =>
        .vertex (φ p) ((ConvexPolyhedralRobot.mem_mapAffine_vertices φ B _).mpr ⟨p, hp, rfl⟩)
          (T.mapAffine φ) (by rw [ObstacleScene.allFaces_mapAffine]; exact ⟨T, hT, rfl⟩)
    | .edge eB heB eC heC =>
        .edge (eB.mapAffine φ)
          ((ConvexPolyhedralRobot.mem_mapAffine_edges φ B _).mpr ⟨eB, heB, rfl⟩)
          (eC.mapAffine φ) (by rw [ObstacleScene.allEdges_mapAffine]; exact ⟨eC, heC, rfl⟩)
    | .face F hF q hq =>
        .face (F.mapAffine φ)
          ((ConvexPolyhedralRobot.mem_mapAffine_faces φ B _).mpr ⟨F, hF, rfl⟩)
          (φ q) (by rw [ObstacleScene.allVertices_mapAffine]; exact ⟨q, hq, rfl⟩)
  let pushS : SinglyDegenerateSpec B scene →
      SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ)
    | .vertexEdge p hp eC heC =>
        .vertexEdge (φ p) ((ConvexPolyhedralRobot.mem_mapAffine_vertices φ B _).mpr ⟨p, hp, rfl⟩)
          (eC.mapAffine φ) (by rw [ObstacleScene.allEdges_mapAffine]; exact ⟨eC, heC, rfl⟩)
    | .edgeVertex eB heB q hq =>
        .edgeVertex (eB.mapAffine φ)
          ((ConvexPolyhedralRobot.mem_mapAffine_edges φ B _).mpr ⟨eB, heB, rfl⟩)
          (φ q) (by rw [ObstacleScene.allVertices_mapAffine]; exact ⟨q, hq, rfl⟩)
  let pushD : DoublyDegenerateSpec B scene →
      DoublyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ) := fun D =>
    ⟨φ D.p, (ConvexPolyhedralRobot.mem_mapAffine_vertices φ B _).mpr ⟨D.p, D.hp, rfl⟩,
     φ D.q, by rw [ObstacleScene.allVertices_mapAffine]; exact ⟨D.q, D.hq, rfl⟩⟩
  have hG_bij : Function.Bijective pushG := by
    constructor
    · intro O₁ O₂ h
      cases O₁ <;> cases O₂ <;>
        simp only [pushG, GenericContactSpec.vertex.injEq, GenericContactSpec.edge.injEq,
          GenericContactSpec.face.injEq, reduceCtorEq] at h
      · have h1 := φ.injective h.1; have h2 := ObstacleTriangle.mapAffine_injective φ h.2
        subst h1 h2; rfl
      · have h1 := RobotEdge.mapAffine_injective φ h.1
        have h2 := ObstacleEdge.mapAffine_injective φ h.2
        subst h1 h2; rfl
      · have h1 := RobotFace.mapAffine_injective φ h.1; have h2 := φ.injective h.2
        subst h1 h2; rfl
    · intro O; cases O with
      | vertex p hp T hT =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_vertices φ B p).mp hp with ⟨p₀, hp₀, rfl⟩
        rw [ObstacleScene.allFaces_mapAffine] at hT; rcases hT with ⟨T₀, hT₀, rfl⟩
        exact ⟨.vertex p₀ hp₀ T₀ hT₀, rfl⟩
      | edge eB heB eC heC =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_edges φ B eB).mp heB with ⟨eB₀, heB₀, rfl⟩
        rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
        exact ⟨.edge eB₀ heB₀ eC₀ heC₀, rfl⟩
      | face F hF q hq =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_faces φ B F).mp hF with ⟨F₀, hF₀, rfl⟩
        rw [ObstacleScene.allVertices_mapAffine] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
        exact ⟨.face F₀ hF₀ q₀ hq₀, rfl⟩
  have hS_bij : Function.Bijective pushS := by
    constructor
    · intro D₁ D₂ h
      cases D₁ <;> cases D₂ <;>
        simp only [pushS, SinglyDegenerateSpec.vertexEdge.injEq,
          SinglyDegenerateSpec.edgeVertex.injEq, reduceCtorEq] at h
      · have h1 := φ.injective h.1; have h2 := ObstacleEdge.mapAffine_injective φ h.2
        subst h1 h2; rfl
      · have h1 := RobotEdge.mapAffine_injective φ h.1; have h2 := φ.injective h.2
        subst h1 h2; rfl
    · intro D; cases D with
      | vertexEdge p hp eC heC =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_vertices φ B p).mp hp with ⟨p₀, hp₀, rfl⟩
        rw [ObstacleScene.allEdges_mapAffine] at heC; rcases heC with ⟨eC₀, heC₀, rfl⟩
        exact ⟨.vertexEdge p₀ hp₀ eC₀ heC₀, rfl⟩
      | edgeVertex eB heB q hq =>
        rcases (ConvexPolyhedralRobot.mem_mapAffine_edges φ B eB).mp heB with ⟨eB₀, heB₀, rfl⟩
        rw [ObstacleScene.allVertices_mapAffine] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
        exact ⟨.edgeVertex eB₀ heB₀ q₀ hq₀, rfl⟩
  have hD_surj : Function.Surjective pushD := fun D => by
    have hp := (ConvexPolyhedralRobot.mem_mapAffine_vertices φ B D.p).mp D.hp
    have hq := D.hq; rw [ObstacleScene.allVertices_mapAffine] at hq
    rcases hp with ⟨p₀, hp₀, hpEq⟩; rcases hq with ⟨q₀, hq₀, hqEq⟩
    refine ⟨⟨p₀, hp₀, q₀, hq₀⟩, ?_⟩
    cases D; simp only [pushD] at hpEq hqEq ⊢; subst hpEq hqEq; rfl
  have hmap_add : ∀ x v : Point3, φ (x + v) = φ x + L v := fun x v => by
    have := φ.map_vadd x v; simpa [L, vadd_eq_add, add_comm] using this
  have hG_strict : ∀ O v, RealizesStrictContact (pushG O) (L v) ↔ RealizesStrictContact O v := by
    intro O v; cases O with
    | vertex p _ T _ =>
      simp only [pushG, realizesStrictContact_vertex,         ObstacleTriangle.relint_mapAffine,
        Set.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => (φ.injective ((hmap_add p v).trans heq.symm)) ▸ hy,
        fun h => ⟨p + v, h, hmap_add p v⟩⟩
    | edge eB _ eC _ =>
      simp only [pushG, realizesStrictContact_edge,
        RobotEdge.openSet_mapAffine,
        ObstacleEdge.openSet_mapAffine, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun ⟨_, ⟨_, ⟨b, hb, rfl⟩, hbv⟩, ⟨c, hc, hcx⟩⟩ =>
          ⟨c, ⟨b, hb, φ.injective ((hmap_add b v).trans (hbv.trans hcx.symm))⟩, hc⟩,
        fun ⟨c, ⟨b, hb, hbv⟩, hc⟩ =>
          ⟨φ c, ⟨φ b, ⟨b, hb, rfl⟩, (hmap_add b v).symm.trans (congrArg φ hbv)⟩, ⟨c, hc, rfl⟩⟩⟩
    | face F _ q _ =>
      simp only [pushG,         realizesStrictContact_face, RobotFace.mapAffine, Set.mem_image]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hfv⟩ => ⟨f, hf, φ.injective ((hmap_add f v).trans hfv)⟩,
        fun ⟨f, hf, hfv⟩ => ⟨φ f, ⟨f, hf, rfl⟩, (hmap_add f v).symm.trans (congrArg φ hfv)⟩⟩
  have hG_closed : ∀ O v, RealizesClosedContact (pushG O) (L v) ↔ RealizesClosedContact O v := by
    intro O v; cases O with
    | vertex p _ T _ =>
      simp only [pushG, realizesClosedContact_vertex,         ObstacleTriangle.toSet_mapAffine,
        Set.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => (φ.injective ((hmap_add p v).trans heq.symm)) ▸ hy,
        fun h => ⟨p + v, h, hmap_add p v⟩⟩
    | edge eB _ eC _ =>
      simp only [pushG, realizesClosedContact_edge,
        RobotEdge.toSet_mapAffine,
        ObstacleEdge.toSet_mapAffine, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun ⟨_, ⟨_, ⟨b, hb, rfl⟩, hbv⟩, ⟨c, hc, hcx⟩⟩ =>
          ⟨c, ⟨b, hb, φ.injective ((hmap_add b v).trans (hbv.trans hcx.symm))⟩, hc⟩,
        fun ⟨c, ⟨b, hb, hbv⟩, hc⟩ =>
          ⟨φ c, ⟨φ b, ⟨b, hb, rfl⟩, (hmap_add b v).symm.trans (congrArg φ hbv)⟩, ⟨c, hc, rfl⟩⟩⟩
    | face F _ q _ =>
      simp only [pushG,         realizesClosedContact_face, RobotFace.mapAffine, Set.mem_image]
      exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hfv⟩ => ⟨f, hf, φ.injective ((hmap_add f v).trans hfv)⟩,
        fun ⟨f, hf, hfv⟩ => ⟨φ f, ⟨f, hf, rfl⟩, (hmap_add f v).symm.trans (congrArg φ hfv)⟩⟩
  have hS_closed : ∀ D v, RealizesClosedSinglyDeg (pushS D) (L v) ↔
      RealizesClosedSinglyDeg D v := by
    intro D v; cases D with
    | vertexEdge p _ eC _ =>
      simp only [pushS, realizesClosedSinglyDeg_vertexEdge,         ObstacleEdge.toSet_mapAffine,
        Set.mem_image]
      exact ⟨fun ⟨y, hy, heq⟩ => (φ.injective ((hmap_add p v).trans heq.symm)) ▸ hy,
        fun h => ⟨p + v, h, hmap_add p v⟩⟩
    | edgeVertex eB _ q _ =>
      simp only [pushS, realizesClosedSinglyDeg_edgeVertex,
        RobotEdge.toSet_mapAffine, Set.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hbv⟩ => ⟨b, hb, φ.injective ((hmap_add b v).trans hbv)⟩,
        fun ⟨b, hb, hbv⟩ => ⟨φ b, ⟨b, hb, rfl⟩, (hmap_add b v).symm.trans (congrArg φ hbv)⟩⟩
  have hD_real : ∀ D v, RealizesDoublyDeg (pushD D) (L v) ↔ RealizesDoublyDeg D v := fun D v => by
    simp only [pushD, realizesDoublyDeg_iff, ← hmap_add]
    exact φ.injective.eq_iff
  have hV_eq : freeSpaceVertices (B.mapAffine φ) (scene.mapAffine φ) =
      L '' freeSpaceVertices B scene := by
    ext w
    have hw : w = L (L.symm w) := (L.apply_symm_apply w).symm
    rw [hw]
    simp only [Set.mem_image, L.injective.eq_iff, exists_eq_right]
    have hf : IsFreePlacement (B.mapAffine φ).body (scene.mapAffine φ) (L (L.symm w)) ↔
        IsFreePlacement B.body scene (L.symm w) := by
      rw [ConvexPolyhedralRobot.mapAffine_body]
      exact ObstacleScene.isFreePlacement_mapAffine_iff φ B.body scene (L.symm w)
    simp only [mem_freeSpaceVertices_iff, mem_tripleContactPlacements_iff, hf]
    constructor
    · rintro (⟨h1, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3⟩ | ⟨h1, D, O, rD, rO⟩ | ⟨h1, D, rD⟩)
      · rcases hG_bij.2 O₁ with ⟨P₁, rfl⟩; rcases hG_bij.2 O₂ with ⟨P₂, rfl⟩
        rcases hG_bij.2 O₃ with ⟨P₃, rfl⟩
        exact Or.inl ⟨h1, P₁, P₂, P₃, fun e => h12 (by rw [e]), fun e => h13 (by rw [e]),
          fun e => h23 (by rw [e]), (hG_strict P₁ _).mp r1, (hG_strict P₂ _).mp r2,
          (hG_strict P₃ _).mp r3⟩
      · rcases hS_bij.2 D with ⟨D₀, rfl⟩; rcases hG_bij.2 O with ⟨P, rfl⟩
        exact Or.inr (Or.inl ⟨h1, D₀, P, (hS_closed D₀ _).mp rD, (hG_strict P _).mp rO⟩)
      · rcases hD_surj D with ⟨D₀, rfl⟩
        exact Or.inr (Or.inr ⟨h1, D₀, (hD_real D₀ _).mp rD⟩)
    · rintro (⟨h1, P₁, P₂, P₃, h12, h13, h23, r1, r2, r3⟩ | ⟨h1, D₀, P, rD, rO⟩ | ⟨h1, D₀, rD⟩)
      · exact Or.inl ⟨h1, pushG P₁, pushG P₂, pushG P₃,
          fun e => h12 (hG_bij.1 e), fun e => h13 (hG_bij.1 e), fun e => h23 (hG_bij.1 e),
          (hG_strict P₁ _).mpr r1, (hG_strict P₂ _).mpr r2, (hG_strict P₃ _).mpr r3⟩
      · exact Or.inr (Or.inl ⟨h1, pushS D₀, pushG P, (hS_closed D₀ _).mpr rD,
          (hG_strict P _).mpr rO⟩)
      · exact Or.inr (Or.inr ⟨h1, pushD D₀, (hD_real D₀ _).mpr rD⟩)
  have hE_eq : freeSpaceEdges (B.mapAffine φ) (scene.mapAffine φ) =
      (Set.image L) '' freeSpaceEdges B scene := by
    have hS_set : ∀ D, (freeSpace (B.mapAffine φ).body (scene.mapAffine φ) ∩
        singlyDegPatch (pushS D)) \ freeSpaceVertices (B.mapAffine φ) (scene.mapAffine φ) =
        L '' ((freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene) :=
      fun D => by
      rw [hfree_eq, hV_eq, show singlyDegPatch (pushS D) = L '' singlyDegPatch D by
        ext w; rw [show w = L (L.symm w) from (L.apply_symm_apply w).symm]
        simp only [mem_singlyDegPatch_iff, Set.mem_image, L.injective.eq_iff,
          exists_eq_right, hS_closed]]
      rw [← Set.image_inter L.injective, ← Set.image_sdiff L.injective]
    have hG_set : ∀ O₁ O₂,
        (freeSpace (B.mapAffine φ).body (scene.mapAffine φ) ∩
          {v | RealizesStrictContact (pushG O₁) v ∧ RealizesStrictContact (pushG O₂) v}) \
          freeSpaceVertices (B.mapAffine φ) (scene.mapAffine φ) =
        L '' ((freeSpace B.body scene ∩
          {v | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v}) \
          freeSpaceVertices B scene) := fun O₁ O₂ => by
      rw [hfree_eq, hV_eq, show {v | RealizesStrictContact (pushG O₁) v ∧
          RealizesStrictContact (pushG O₂) v} =
          L '' {v | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v} by
        ext w; rw [show w = L (L.symm w) from (L.apply_symm_apply w).symm]
        simp only [mem_ofPred_eq, Set.mem_image, L.injective.eq_iff, exists_eq_right, hG_strict]]
      rw [← Set.image_inter L.injective, ← Set.image_sdiff L.injective]
    ext E; constructor
    · rintro ⟨hEne, ⟨D, x, hx, rfl⟩ | ⟨O₁, O₂, hne, x, hx, rfl⟩⟩
      · rcases hS_bij.2 D with ⟨D₀, rfl⟩
        rw [hS_set D₀] at hx ⊢
        rcases hx with ⟨x₀, hx₀, rfl⟩
        refine ⟨connectedComponentIn _ x₀, ⟨⟨x₀, mem_connectedComponentIn hx₀⟩,
          Or.inl ⟨D₀, x₀, hx₀, rfl⟩⟩, ?_⟩
        exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
      · rcases hG_bij.2 O₁ with ⟨P₁, rfl⟩; rcases hG_bij.2 O₂ with ⟨P₂, rfl⟩
        rw [hG_set P₁ P₂] at hx ⊢
        rcases hx with ⟨x₀, hx₀, rfl⟩
        refine ⟨connectedComponentIn _ x₀, ⟨⟨x₀, mem_connectedComponentIn hx₀⟩,
          Or.inr ⟨P₁, P₂, fun e => hne (by rw [e]), x₀, hx₀, rfl⟩⟩, ?_⟩
        exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
    · rintro ⟨E₀, ⟨hE₀ne, ⟨D₀, x₀, hx₀, rfl⟩ | ⟨P₁, P₂, hne, x₀, hx₀, rfl⟩⟩, rfl⟩
      · refine ⟨hE₀ne.image L, Or.inl ⟨pushS D₀, L x₀, (hS_set D₀).symm ▸ ⟨x₀, hx₀, rfl⟩, ?_⟩⟩
        rw [hS_set D₀]; exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
      · refine ⟨hE₀ne.image L, Or.inr ⟨pushG P₁, pushG P₂, fun e => hne (hG_bij.1 e), L x₀,
          (hG_set P₁ P₂).symm ▸ ⟨x₀, hx₀, rfl⟩, ?_⟩⟩
        rw [hG_set P₁ P₂]; exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
  have hF_eq : freeSpaceFaces (B.mapAffine φ) (scene.mapAffine φ) =
      (Set.image L) '' freeSpaceFaces B scene := by
    have hFace_set : ∀ O : GenericContactSpec B scene,
        (freeSpace (B.mapAffine φ).body (scene.mapAffine φ) ∩
          {v | RealizesStrictContact (pushG O) v}) \
          ((⋃ (O' : GenericContactSpec (B.mapAffine φ) (scene.mapAffine φ)) (_ : O' ≠ pushG O),
              contactPatch O') ∪
           (⋃ D : SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ), singlyDegPatch D)) =
        L '' ((freeSpace B.body scene ∩ {v | RealizesStrictContact O v}) \
          ((⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') ∪
           (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D))) := fun O => by
      ext w
      rw [show w = L (L.symm w) from (L.apply_symm_apply w).symm]
      simp only [Set.mem_image, L.injective.eq_iff, exists_eq_right, Set.mem_sdiff,
        Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, mem_ofPred_eq, hG_strict,
          mem_contactPatch_iff,
        mem_singlyDegPatch_iff, hfree_eq]
      have hU1 : (∃ O', ∃ (_ : O' ≠ pushG O), RealizesClosedContact O' (L (L.symm w))) ↔
          (∃ P', ∃ (_ : P' ≠ O), RealizesClosedContact P' (L.symm w)) := by
        constructor
        · rintro ⟨O', hne, hO'⟩; rcases hG_bij.2 O' with ⟨P', rfl⟩
          exact ⟨P', fun e => hne (by rw [e]), (hG_closed P' _).mp hO'⟩
        · rintro ⟨P', hne, hP'⟩
          exact ⟨pushG P', fun e => hne (hG_bij.1 e), (hG_closed P' _).mpr hP'⟩
      have hU2 : (∃ D : SinglyDegenerateSpec (B.mapAffine φ) (scene.mapAffine φ),
            RealizesClosedSinglyDeg D (L (L.symm w))) ↔
          (∃ D₀ : SinglyDegenerateSpec B scene, RealizesClosedSinglyDeg D₀ (L.symm w)) := by
        constructor
        · rintro ⟨D, hD⟩; rcases hS_bij.2 D with ⟨D₀, rfl⟩
          exact ⟨D₀, (hS_closed D₀ _).mp hD⟩
        · rintro ⟨D₀, hD₀⟩; exact ⟨pushS D₀, (hS_closed D₀ _).mpr hD₀⟩
      rw [hU1, hU2]
    ext F; constructor
    · rintro ⟨hFne, O, x, hx, rfl⟩
      rcases hG_bij.2 O with ⟨P, rfl⟩
      rw [hFace_set P] at hx ⊢
      rcases hx with ⟨x₀, hx₀, rfl⟩
      refine ⟨connectedComponentIn _ x₀, ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, P, x₀, hx₀, rfl⟩, ?_⟩
      exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
    · rintro ⟨F₀, ⟨hF₀ne, P, x₀, hx₀, rfl⟩, rfl⟩
      refine ⟨hF₀ne.image L, pushG P, L x₀, (hFace_set P).symm ▸ ⟨x₀, hx₀, rfl⟩, ?_⟩
      rw [hFace_set P]; exact (connectedComponentIn_image_homeomorph hL _ hx₀).symm
  simp only [freeSpaceComplexity_eq_add, hV_eq, hE_eq, hF_eq]
  rw [Set.ncard_image_of_injective _ L.injective,
    Set.ncard_image_of_injective _ (Set.image_injective.mpr L.injective),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr L.injective)]

end

end Papers.arxiv_2510_22386
