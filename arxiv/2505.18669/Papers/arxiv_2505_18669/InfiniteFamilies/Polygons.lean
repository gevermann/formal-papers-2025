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

public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2505_18669.OptimalRatio

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2505_18669.InfiniteFamilies.Helpers
import TauCeti.Analysis.Convex.Exposed

/-!
# Regular $k$-Gons ($k \ge 3$) and Table 1 Optimal GCG Ratios

Formalization of the first infinite family of regular polytopes—regular $k$-gons ($k \ge 3$) in
$\mathbb{R}^2$—together with Table 1 specializations (triangle, square, pentagon, hexagon).

## Main declarations

- `regularPolygonHull`, `regularPolygonHull_def`, `isPolytope_regularPolygonHull`,
  `regularPolygonHull_subset_closedBall`, `isFullDimensional_regularPolygonHull`,
  `extremePoints_regularPolygonHull`, `isEdge_regularPolygonHull_iff`,
  `isRegularPolytope_regularPolygonHull`, `edgeLength_regularPolygonHull`,
  `deltaParallel_regularPolygonHull_mod_four_eq_two`,
  `deltaParallel_regularPolygonHull_mod_four_eq_zero`, `deltaParallel_regularPolygonHull_odd`,
  `isOptimalRatio_regularPolygonHull`.
- **Table 1 specializations**: `isOptimalRatio_triangle`, `isOptimalRatio_square`,
  `isOptimalRatio_pentagon`, `isOptimalRatio_hexagon`.

## Source correspondence

Corresponds to `main.tex`, Section 5, Table 1 (lines 459–472).
-/

public section

open Set TopologicalSpace Metric
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2505_18669

section RegularPolygon

/-- The canonical regular `k`-gon centered at `0` with circumradius `1` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def regularPolygonHull (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Polygon.regular k 0 1 0).hull ℝ

/-- Definitional unfolding of `regularPolygonHull`. -/
theorem regularPolygonHull_def (k : ℕ) :
    regularPolygonHull k = (Polygon.regular k 0 1 0).hull ℝ := rfl

/-- `regularPolygonHull k` is a convex polytope for every `k : ℕ`. -/
theorem isPolytope_regularPolygonHull (k : ℕ) : Convex.IsPolytope (regularPolygonHull k) := by
  classical
  refine ⟨Finset.univ.image (Polygon.regular k 0 1 0), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, regularPolygonHull_def,
    Polygon.hull_def, Polygon.vertexSet_def]

/-- `regularPolygonHull k` is contained in the closed unit ball around `0`. -/
theorem regularPolygonHull_subset_closedBall (k : ℕ) :
    regularPolygonHull k ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [regularPolygonHull_def, Polygon.hull_def, Polygon.vertexSet_def]
  refine convexHull_min ?_ (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rintro _ ⟨m, rfl⟩
  rw [Metric.mem_closedBall, Polygon.dist_regular_center k 0 zero_le_one 0 m]

/-- `regularPolygonHull k` is full-dimensional for `3 ≤ k`. -/
theorem isFullDimensional_regularPolygonHull {k : ℕ} (hk : 3 ≤ k) :
    Convex.IsFullDimensional (regularPolygonHull k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hstrict := Polygon.isStrictlyPosConvex_regular hk 0 one_pos 0
  rw [Convex.isFullDimensional_iff]
  exact ((Polygon.regular k 0 1 0).convex_hull ℝ).interior_nonempty_iff_affineSpan_eq_top.mp
    ⟨_, hstrict.centroid_mem_interior_hull⟩

/-- Extreme points of `regularPolygonHull k` (`3 ≤ k`) are the `k` regular polygon vertices. -/
theorem extremePoints_regularPolygonHull {k : ℕ} (hk : 3 ≤ k) :
    (regularPolygonHull k).extremePoints ℝ = Set.range (Polygon.regular k 0 1 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hstrict := Polygon.isStrictlyPosConvex_regular hk 0 one_pos 0
  rw [regularPolygonHull_def, hstrict.extremePoints_hull, Polygon.vertexSet_def]

private lemma finRotate_ne_self_of_three_le {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    finRotate k m ≠ m := by
  intro heq; have : NeZero k := ⟨by omega⟩
  have hval := congrArg Fin.val heq
  rw [Fin.coe_finRotate_eq_ite] at hval
  split_ifs at hval <;> omega

private lemma sum_finset_two_support {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (a b : α) (hab : a ≠ b) (f : α → M)
    (hf : ∀ j ∈ s, j ≠ a → j ≠ b → f j = 0) :
    ∑ j ∈ s, f j = (if a ∈ s then f a else 0) + (if b ∈ s then f b else 0) := by
  have hs1 : ∑ j ∈ s, f j = ∑ j ∈ s ∩ {a, b}, f j :=
    (Finset.sum_subset Finset.inter_subset_left fun j hj hjn ↦
      hf j hj (fun h ↦ hjn (Finset.mem_inter.mpr ⟨hj, by simp [h]⟩))
        (fun h ↦ hjn (Finset.mem_inter.mpr ⟨hj, by simp [h]⟩))).symm
  have hs2 : ∑ j ∈ s ∩ {a, b}, f j = ∑ j ∈ s ∩ {a, b}, (if j ∈ s then f j else 0) :=
    Finset.sum_congr rfl fun j hj ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_inter.mp hj).1 h).symm
  have hs3 : ∑ j ∈ s ∩ {a, b}, (if j ∈ s then f j else 0) =
      ∑ j ∈ ({a, b} : Finset α), (if j ∈ s then f j else 0) :=
    Finset.sum_subset (Finset.inter_subset_right (s₁ := s) (s₂ := {a, b})) fun j hj hjn ↦
      ite_eq_right_iff.mpr fun hjs ↦ absurd (Finset.mem_inter.mpr ⟨hjs, hj⟩) hjn
  rw [hs1, hs2, hs3, Finset.sum_pair hab]

private lemma regular_edge_isEdge {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    Convex.IsEdge (regularPolygonHull k)
      (segment ℝ (Polygon.regular k 0 1 0 m) (Polygon.regular k 0 1 0 (finRotate k m))) := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let poly := Polygon.regular k 0 1 0
  let o := EuclideanGeometry.stdPlaneOrientation
  have hstrict := Polygon.isStrictlyPosConvex_regular hk 0 one_pos 0
  let l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (-(o.areaForm (poly.edgeVec m))).toContinuousLinearMap
  let M : ℝ := o.areaForm (poly.edgeVec m) (-poly m)
  have hl_apply (x : EuclideanSpace ℝ (Fin 2)) :
      l x = -(o.areaForm (poly.edgeVec m) (x -ᵥ poly m)) + M := by
    change -(o.areaForm (poly.edgeVec m) x) = _; simp only [vsub_eq_sub, map_sub, map_neg, M]; ring
  have hle : ∀ x ∈ regularPolygonHull k, l x ≤ M := fun x hx ↦ by
    have hx_hp := mem_iInter.mp
      (Polygon.hull_subset_iInter_closedEdgeHalfPlane hstrict.isWeaklyPosConvex hx) m
    rw [Polygon.mem_closedEdgeHalfPlane_iff] at hx_hp; rw [hl_apply]; linarith
  have hm_eq : l (poly m) = M := by simp [hl_apply]
  have hrot_eq : l (poly (finRotate k m)) = M := by
    rw [hl_apply, ← Polygon.edgeVec_def, o.areaForm_apply_self, neg_zero, zero_add]
  have hlt_other : ∀ j : Fin k, j ≠ m → j ≠ finRotate k m → l (poly j) < M := by
    intro j hjm hjr
    have hj := Polygon.mem_openEdgeHalfPlane_iff.mp
      (hstrict.vertex_mem_openEdgeHalfPlane m j hjm hjr)
    rw [hl_apply]; linarith
  have hface_eq : ∀ x ∈ regularPolygonHull k,
      x ∈ segment ℝ (poly m) (poly (finRotate k m)) ↔ l x = M := by
    intro x hx; constructor
    · rintro ⟨a, b, _, _, hab, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hm_eq, hrot_eq]
      linear_combination M * hab
    · intro hlx
      rw [regularPolygonHull_def, Polygon.hull_def, Polygon.vertexSet_def,
        convexHull_range_eq_exists_affineCombination] at hx
      obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hx
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hlx ⊢; rw [map_sum] at hlx
      have hsum_M : ∑ j ∈ s, w j * (M - l (poly j)) = 0 := by
        simp_rw [map_smul, smul_eq_mul] at hlx
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]; linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (hw_nn j hj) (sub_nonneg.mpr (hle _ (poly.apply_mem_hull ℝ j)))).mp hsum_M
      have hsupp : ∀ j ∈ s, j ≠ m → j ≠ finRotate k m → w j = 0 := fun j hj hjm hjr ↦
        (mul_eq_zero.mp (hall0 j hj)).resolve_right (sub_ne_zero.mpr (hlt_other j hjm hjr).ne')
      have hne_mr : m ≠ finRotate k m := (finRotate_ne_self_of_three_le hk m).symm
      refine ⟨if m ∈ s then w m else 0, if finRotate k m ∈ s then w (finRotate k m) else 0,
        by split_ifs with h <;> [exact hw_nn m h; exact le_rfl],
        by split_ifs with h <;> [exact hw_nn _ h; exact le_rfl],
        by rw [← hw_sum]
           exact (sum_finset_two_support s m (finRotate k m) hne_mr w hsupp).symm, ?_⟩
      have hs_eq := (sum_finset_two_support s m (finRotate k m) hne_mr (fun j ↦ w j • poly j)
        fun j hj h1 h2 ↦ by rw [hsupp j hj h1 h2, zero_smul]).symm
      simpa only [ite_smul, zero_smul] using hs_eq
  have hseg_sub : segment ℝ (poly m) (poly (finRotate k m)) ⊆ regularPolygonHull k :=
    (poly.convex_hull ℝ).segment_subset (poly.apply_mem_hull ℝ m)
      (poly.apply_mem_hull ℝ (finRotate k m))
  rw [Convex.isEdge_iff, Convex.isKFace_iff]
  refine ⟨isFace_linearFunctional_eq_iff_subset l hle hface_eq hseg_sub,
    ⟨poly m, left_mem_segment ℝ _ _⟩, ?_⟩
  rw [Convex.affineDim_def, ifVectorSpan_segment_eq_span_singleton,
    finrank_span_singleton (sub_ne_zero.mpr (hstrict.injective.ne
      (finRotate_ne_self_of_three_le hk m)))]

private lemma not_isFace_regular_nonadjacent {k : ℕ} (hk : 3 ≤ k) {a b : Fin k}
    (hab : a ≠ b) (hba : b ≠ finRotate k a) (hab_rot : a ≠ finRotate k b) :
    ¬ Convex.IsEdge (regularPolygonHull k)
      (segment ℝ (Polygon.regular k 0 1 0 a) (Polygon.regular k 0 1 0 b)) := by
  intro hedge
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let poly := Polygon.regular k 0 1 0
  have hstrict := Polygon.isStrictlyPosConvex_regular hk 0 one_pos 0
  have hmid_int : midpoint ℝ (poly a) (poly b) ∈ interior (regularPolygonHull k) := by
    rw [regularPolygonHull_def, hstrict.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter]
    intro i; rw [Polygon.mem_openEdgeHalfPlane_iff]
    have hmid_eq : midpoint ℝ (poly a) (poly b) -ᵥ poly i =
        (1 / 2 : ℝ) • (poly a -ᵥ poly i) + (1 / 2 : ℝ) • (poly b -ᵥ poly i) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, one_div, vsub_eq_sub, smul_add]; module
    rw [hmid_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ha_nn := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hstrict.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i a)
    have hb_nn := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (hstrict.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i b)
    by_cases ha_i : a = i ∨ a = finRotate k i
    · have hb_not : b ≠ i ∧ b ≠ finRotate k i := by
        rcases ha_i with rfl | rfl
        · exact ⟨hab.symm, hba⟩
        · exact ⟨fun hbi ↦ hab_rot (hbi ▸ rfl), fun hbr ↦ hab hbr.symm⟩
      have hb_pos := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hstrict.vertex_mem_openEdgeHalfPlane i b hb_not.1 hb_not.2)
      linarith
    · push Not at ha_i
      have ha_pos := Polygon.mem_openEdgeHalfPlane_iff.mp
        (hstrict.vertex_mem_openEdgeHalfPlane i a ha_i.1 ha_i.2)
      linarith
  have heq_hull := (Convex.isFace_iff.mp hedge.1).eq_of_mem_intrinsicInterior
    (midpoint_mem_segment (poly a) (poly b)) (interior_subset_intrinsicInterior hmid_int)
  have hdim1 := hedge.2.2
  have hdim2 : Convex.affineDim (regularPolygonHull k) = 2 := by
    rw [(isFullDimensional_regularPolygonHull hk).affineDim_eq, finrank_euclideanSpace_fin]
  rw [heq_hull, hdim2] at hdim1; omega

/-- Edge classification for `regularPolygonHull k` (`3 ≤ k`): a segment between two extreme points
is an edge if and only if the two vertices are consecutive in cyclic order. -/
theorem isEdge_regularPolygonHull_iff {k : ℕ} (hk : 3 ≤ k) {a b : Fin k} :
    Convex.IsEdge (regularPolygonHull k)
      (segment ℝ (Polygon.regular k 0 1 0 a) (Polygon.regular k 0 1 0 b)) ↔
      b = finRotate k a ∨ a = finRotate k b := by
  refine ⟨fun hedge ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · have hab : a ≠ b := by rintro rfl; exact (ne_of_isEdge_segment hedge) rfl
    push Not at hnot; exact not_isFace_regular_nonadjacent hk hab hnot.1 hnot.2 hedge
  · rintro (rfl | rfl)
    · exact regular_edge_isEdge hk a
    · rw [segment_symm]; exact regular_edge_isEdge hk b

private noncomputable def xAxisReflection :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])

private lemma xAxisReflection_regular {k : ℕ} (j : Fin k) :
    xAxisReflection (Polygon.regular k 0 1 0 j) = Polygon.regular k 0 1 0 (-j) := by
  rcases k with _ | k'
  · exact j.elim0
  · have hang : Real.cos (2 * Real.pi * ((-j : Fin (k' + 1)) : ℕ) / (k' + 1 : ℕ)) =
        Real.cos (2 * Real.pi * (j : ℕ) / (k' + 1 : ℕ)) ∧
        Real.sin (2 * Real.pi * ((-j : Fin (k' + 1)) : ℕ) / (k' + 1 : ℕ)) =
        -Real.sin (2 * Real.pi * (j : ℕ) / (k' + 1 : ℕ)) := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hval : ((-j : Fin (k' + 1)) : ℕ) = (k' + 1) - (j : ℕ) := by
          rw [Fin.val_neg]; simp [hj0]
        rw [hval, Nat.cast_sub j.isLt.le, Nat.cast_add, Nat.cast_one]
        have hk0 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show 2 * Real.pi * (((k' : ℝ) + 1) - (j : ℝ)) / ((k' : ℝ) + 1) =
            2 * Real.pi - 2 * Real.pi * (j : ℝ) / ((k' : ℝ) + 1) by field_simp [hk0],
          Real.cos_two_pi_sub, Real.sin_two_pi_sub]; exact ⟨rfl, rfl⟩
    ext i; fin_cases i
    · change (Polygon.regular (k' + 1) 0 1 0 j) 0 = (Polygon.regular (k' + 1) 0 1 0 (-j)) 0
      simp only [Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte, one_mul]
      exact hang.1.symm
    · change -(Polygon.regular (k' + 1) 0 1 0 j) 1 = (Polygon.regular (k' + 1) 0 1 0 (-j)) 1
      simp only [Polygon.regular_apply, PiLp.zero_apply, zero_add, Fin.reduceEq, ↓reduceIte,
        one_mul]
      exact hang.2.symm

private noncomputable def rotLinIso (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  invFun x := WithLp.toLp 2
    ![Real.cos θ * x 0 + Real.sin θ * x 1, -Real.sin θ * x 0 + Real.cos θ * x 1]
  left_inv x := by ext i; fin_cases i <;> dsimp <;>
    [linear_combination x 0 * Real.cos_sq_add_sin_sq θ;
     linear_combination x 1 * Real.cos_sq_add_sin_sq θ]
  right_inv x := by ext i; fin_cases i <;> dsimp <;>
    [linear_combination x 0 * Real.cos_sq_add_sin_sq θ;
     linear_combination x 1 * Real.cos_sq_add_sin_sq θ]
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    dsimp; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma rotLinIso_regular {k : ℕ} (m j : Fin k) :
    rotLinIso (2 * Real.pi * (m : ℕ) / k) (Polygon.regular k 0 1 0 j) =
      Polygon.regular k 0 1 0 (j + m) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos j))
  have hang : 2 * Real.pi * ((j + m : Fin k) : ℕ) / k =
      2 * Real.pi * (j : ℕ) / k + 2 * Real.pi * (m : ℕ) / k ∨
      2 * Real.pi * ((j + m : Fin k) : ℕ) / k =
      2 * Real.pi * (j : ℕ) / k + 2 * Real.pi * (m : ℕ) / k - 2 * Real.pi := by
    rw [Fin.val_add]; by_cases h : (j : ℕ) + (m : ℕ) < k
    · left; rw [Nat.mod_eq_of_lt h, Nat.cast_add]; ring
    · right; have hle := Nat.le_of_not_lt h
      have hmod : ((j : ℕ) + (m : ℕ)) % k = (j : ℕ) + (m : ℕ) - k := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by have := j.isLt; have := m.isLt; omega)]
      rw [hmod, Nat.cast_sub hle, Nat.cast_add]; field_simp [hk0]
  ext i; fin_cases i
  · change Real.cos (2 * Real.pi * (m : ℕ) / k) * (Polygon.regular k 0 1 0 j) 0 -
      Real.sin (2 * Real.pi * (m : ℕ) / k) * (Polygon.regular k 0 1 0 j) 1 =
      (Polygon.regular k 0 1 0 (j + m)) 0
    simp only [Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte, Fin.reduceEq, one_mul]
    rw [← Real.cos_add, add_comm (2 * Real.pi * (m : ℕ) / k)]
    rcases hang with heq | heq <;> [rw [heq]; rw [heq, Real.cos_sub_two_pi]]
  · change Real.sin (2 * Real.pi * (m : ℕ) / k) * (Polygon.regular k 0 1 0 j) 0 +
      Real.cos (2 * Real.pi * (m : ℕ) / k) * (Polygon.regular k 0 1 0 j) 1 =
      (Polygon.regular k 0 1 0 (j + m)) 1
    simp only [Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte, Fin.reduceEq, one_mul]
    rw [← Real.sin_add, add_comm (2 * Real.pi * (m : ℕ) / k)]
    rcases hang with heq | heq <;> [rw [heq]; rw [heq, Real.sin_sub_two_pi]]

/-- For every `k ≥ 3`, `regularPolygonHull k` is a regular polytope in `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isRegularPolytope_regularPolygonHull {k : ℕ} (hk : 3 ≤ k) :
    Convex.IsRegularPolytope (regularPolygonHull k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have : NeZero k := ⟨by omega⟩
  let poly := Polygon.regular k 0 1 0
  have hinj : Function.Injective poly :=
    (Polygon.isStrictlyPosConvex_regular hk 0 one_pos 0).injective
  let i0 : Fin k := 0; let i1 : Fin k := finRotate k i0
  let F₀ : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![{poly i0}, segment ℝ (poly i0) (poly i1), regularPolygonHull k]
  refine isRegularPolytope_of_gradedFlag_transitive (isPolytope_regularPolygonHull k)
    (isFullDimensional_regularPolygonHull hk) finrank_euclideanSpace_fin (F₀ := F₀) fun F hF ↦ ?_
  have hF0_sub := (Convex.affineDim_eq_zero_iff_subsingleton
    (E := EuclideanSpace ℝ (Fin 2))).mp (hF.affineDim_eq 0)
  obtain ⟨u, hu⟩ := hF.nonempty 0
  have hF0_eq : F 0 = {u} := Subset.antisymm (fun _ h ↦ hF0_sub h hu) (singleton_subset_iff.mpr hu)
  have hu_ext : u ∈ (regularPolygonHull k).extremePoints ℝ :=
    ((hF.isFace 0).extremePoints_eq ▸ (by rw [hF0_eq]; simp : u ∈ (F 0).extremePoints ℝ)).1
  obtain ⟨a, rfl⟩ := (extremePoints_regularPolygonHull hk) ▸ hu_ext
  have hedge : Convex.IsEdge (regularPolygonHull k) (F 1) := Convex.isEdge_iff.mpr (hF.isKFace 1)
  obtain ⟨v₁, hv₁, v₂, hv₂, _, hF1_eq⟩ :=
    exists_endpoints_eq_segment_of_isEdge (isPolytope_regularPolygonHull k) hedge
  rw [extremePoints_regularPolygonHull hk] at hv₁ hv₂
  obtain ⟨p, rfl⟩ := hv₁; obtain ⟨q, rfl⟩ := hv₂
  have hpq := (isEdge_regularPolygonHull_iff hk).mp (hF1_eq ▸ hedge)
  have ha_mem : poly a ∈ F 1 := by
    have h01 := hF.monotone (by decide : (0 : Fin 3) ≤ 1); rw [hF0_eq] at h01
    exact h01 (mem_singleton _)
  have ha_ext : poly a ∈ (F 1).extremePoints ℝ := (hF.isFace 1).extremePoints_eq ▸
    ⟨(extremePoints_regularPolygonHull hk).symm ▸ mem_range_self a, ha_mem⟩
  rw [hF1_eq, extremePoints_segment_of_ne (hinj.ne (by
    rcases hpq with rfl | rfl
    · exact (finRotate_ne_self_of_three_le hk p).symm
    · exact finRotate_ne_self_of_three_le hk q))] at ha_ext
  have hapq : a = p ∨ a = q := ha_ext.imp (fun h ↦ hinj h) (fun h ↦ hinj h)
  have hF1_cases : F 1 = segment ℝ (poly a) (poly (finRotate k a)) ∨
      F 1 = segment ℝ (poly a) (poly ((finRotate k).symm a)) := by
    rcases hapq with rfl | rfl <;> rcases hpq with h1 | h2
    · exact Or.inl (h1 ▸ hF1_eq)
    · right; rw [hF1_eq, h2, Equiv.symm_apply_apply]
    · right; rw [hF1_eq, segment_symm, h1, Equiv.symm_apply_apply]
    · exact Or.inl (by rw [hF1_eq, segment_symm, h2])
  have himg_hull : ∀ (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin k, L (poly j) ∈ Set.range poly) →
      (∀ j' : Fin k, ∃ j : Fin k, L (poly j) = poly j') →
      L.toAffineIsometryEquiv '' regularPolygonHull k = regularPolygonHull k := by
    intro L hfwd hrev
    have hrange : L '' Set.range poly = Set.range poly := by
      ext y; exact ⟨by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact hfwd j,
        by rintro ⟨j', rfl⟩; obtain ⟨j, hj⟩ := hrev j'; exact ⟨poly j, mem_range_self j, hj⟩⟩
    change L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap '' regularPolygonHull k = _
    rw [regularPolygonHull_def, Polygon.hull_def, Polygon.vertexSet_def,
      (L.toAffineIsometryEquiv.toAffineEquiv.toAffineMap).image_convexHull]
    exact congrArg (convexHull ℝ) hrange
  have hi1_val : (i1 : ℕ) = 1 := Fin.coe_finRotate_of_add_one_lt (by simp [i0]; omega)
  have hF2 : F 2 = regularPolygonHull k := hF.last_eq
  rcases hF1_cases with hF1_pos | hF1_neg
  · let L := rotLinIso (2 * Real.pi * (a : ℕ) / k)
    refine ⟨L.toAffineIsometryEquiv, himg_hull L (fun j ↦ ⟨j + a, (rotLinIso_regular a j).symm⟩)
      (fun j' ↦ ⟨j' - a, by dsimp [poly]; rw [rotLinIso_regular, sub_add_cancel]⟩), fun m ↦ ?_⟩
    fin_cases m <;> dsimp [F₀]
    · rw [hF0_eq, image_singleton]; congr 2; simpa [L, i0] using rotLinIso_regular a i0
    · rw [hF1_pos]; change L '' segment ℝ (poly i0) (poly i1) = _
      have himg_seg : L '' segment ℝ (poly i0) (poly i1) =
          segment ℝ (L (poly i0)) (L (poly i1)) :=
        image_segment ℝ L.toLinearMap.toAffineMap (poly i0) (poly i1)
      have hi0 : L (poly i0) = poly a := by simpa [L, i0] using rotLinIso_regular a i0
      have hi1 : L (poly i1) = poly (finRotate k a) := by
        have hrot : i1 + a = finRotate k a := Fin.ext <| by
          rw [Fin.val_add, hi1_val, Fin.coe_finRotate_eq_ite]; split_ifs with ha1
          · rw [add_comm 1 (a : ℕ), ha1, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega), add_comm]
        simpa [L, hrot] using rotLinIso_regular a i1
      rw [himg_seg, hi0, hi1]
    · rw [hF2]; exact himg_hull L (fun j ↦ ⟨j + a, (rotLinIso_regular a j).symm⟩)
        (fun j' ↦ ⟨j' - a, by dsimp [poly]; rw [rotLinIso_regular, sub_add_cancel]⟩)
  · let L := xAxisReflection.trans (rotLinIso (2 * Real.pi * (a : ℕ) / k))
    have hL (j : Fin k) : L (poly j) = poly (-j + a) := by
      change rotLinIso (2 * Real.pi * (a : ℕ) / k) (xAxisReflection (poly j)) = _
      dsimp [poly]; rw [xAxisReflection_regular j, rotLinIso_regular a (-j)]
    refine ⟨L.toAffineIsometryEquiv, himg_hull L (fun j ↦ ⟨-j + a, (hL j).symm⟩)
      (fun j' ↦ ⟨-(j' - a), by rw [hL, neg_neg, sub_add_cancel]⟩), fun m ↦ ?_⟩
    fin_cases m <;> dsimp [F₀]
    · rw [hF0_eq, image_singleton]; congr 2; simpa [i0] using hL i0
    · rw [hF1_neg]; change L '' segment ℝ (poly i0) (poly i1) = _
      have himg_seg : L '' segment ℝ (poly i0) (poly i1) =
          segment ℝ (L (poly i0)) (L (poly i1)) :=
        image_segment ℝ L.toLinearMap.toAffineMap (poly i0) (poly i1)
      have hi0 : L (poly i0) = poly a := by simpa [i0] using hL i0
      have hi1 : L (poly i1) = poly ((finRotate k).symm a) := by
        have hrot : -i1 + a = (finRotate k).symm a := by
          apply (finRotate k).injective; rw [Equiv.apply_symm_apply]
          have hi1_ne : i1 ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hi1_val; omega
          have hneg1 : ((-i1 : Fin k) : ℕ) = k - 1 := by rw [Fin.val_neg, hi1_val]; simp [hi1_ne]
          apply Fin.ext; rw [Fin.coe_finRotate_eq_ite, Fin.val_add, hneg1]
          by_cases ha0 : (a : ℕ) = 0
          · have ha_eq : a = 0 := Fin.ext ha0; subst ha_eq
            simp [Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 1 + 1 = k by omega]
          · have hmod : (k - 1 + (a : ℕ)) % k = (a : ℕ) - 1 := by
              rw [show k - 1 + (a : ℕ) = ((a : ℕ) - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; omega
        simpa [hrot] using hL i1
      rw [himg_seg, hi0, hi1]
    · rw [hF2]; exact himg_hull L (fun j ↦ ⟨-j + a, (hL j).symm⟩)
        (fun j' ↦ ⟨-(j' - a), by rw [hL, neg_neg, sub_add_cancel]⟩)

/-- Exact edge length of `regularPolygonHull k` (`3 ≤ k`): $\ell = 2 \sin(\pi / k)$. -/
theorem edgeLength_regularPolygonHull {k : ℕ} (hk : 3 ≤ k) :
    edgeLength (regularPolygonHull k) = 2 * Real.sin (Real.pi / k) := by
  let poly := Polygon.regular k 0 1 0; let i0 : Fin k := ⟨0, by omega⟩
  have heq := isRegularPolytope_equilateral (isRegularPolytope_regularPolygonHull hk)
    (isFullDimensional_regularPolygonHull hk) (by rw [finrank_euclideanSpace_fin]; omega)
  have hedge : Convex.IsEdge (regularPolygonHull k)
      (segment ℝ (poly (finRotate k i0)) (poly i0)) := by
    rw [segment_symm]; exact regular_edge_isEdge hk i0
  have hmem : poly (finRotate k i0) - poly i0 ∈ edgeDiffVectors (regularPolygonHull k) := by
    refine ⟨poly (finRotate k i0), ?_, poly i0, ?_, ne_of_isEdge_segment hedge, hedge, rfl⟩
    · rw [extremePoints_regularPolygonHull hk]; exact mem_range_self _
    · rw [extremePoints_regularPolygonHull hk]; exact mem_range_self _
  have hnorm : ‖poly (finRotate k i0) - poly i0‖ = 2 * Real.sin (Real.pi / k) := by
    have h1 := (poly.edgeLength_eq_norm_edgeVec i0).symm
    rw [Polygon.edgeVec_def, vsub_eq_sub] at h1
    rw [h1, Polygon.edgeLength_regular (by omega) 0 zero_le_one 0 i0, mul_one]
  exact (heq _ hmem).symm.trans hnorm

private lemma sin_pi_div_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Real.sin (Real.pi / k) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
    ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))

private lemma regular_unit_edge_dir_inner {k : ℕ} (hk : 3 ≤ k) (m : Fin k) :
    let poly := Polygon.regular k 0 1 0; let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := finRotate k i0
    ⟪poly m, ‖poly i1 - poly i0‖⁻¹ • (poly i1 - poly i0)⟫ =
      Real.sin ((2 * (m : ℝ) - 1) * Real.pi / k) := by
  intro poly i0 i1
  have hi1_val : (i1 : ℕ) = 1 := Fin.coe_finRotate_of_add_one_lt (by simp [i0]; omega)
  have hsin_pos : 0 < Real.sin (Real.pi / k) := sin_pi_div_pos hk
  have hnorm_eq : ‖poly i1 - poly i0‖ = 2 * Real.sin (Real.pi / k) := by
    have h1 := (poly.edgeLength_eq_norm_edgeVec i0).symm
    rw [Polygon.edgeVec_def, vsub_eq_sub] at h1
    rw [h1, Polygon.edgeLength_regular (by omega) 0 zero_le_one 0 i0, mul_one]
  have hcos2 : Real.cos (2 * Real.pi / k) = 1 - 2 * Real.sin (Real.pi / k) ^ 2 := by
    have h1 := Real.cos_two_mul' (Real.pi / k)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi / k)
    rw [show 2 * (Real.pi / k) = 2 * Real.pi / k by ring] at h1; linarith
  have hsin2 : Real.sin (2 * Real.pi / k) =
      2 * Real.sin (Real.pi / k) * Real.cos (Real.pi / k) := by
    simpa [show 2 * (Real.pi / k) = 2 * Real.pi / k by ring] using Real.sin_two_mul (Real.pi / k)
  have he_eq : ‖poly i1 - poly i0‖⁻¹ • (poly i1 - poly i0) =
      WithLp.toLp 2 ![-Real.sin (Real.pi / k), Real.cos (Real.pi / k)] := by
    ext j; fin_cases j <;> dsimp <;> rw [hnorm_eq]
    · change (2 * Real.sin (Real.pi / k))⁻¹ * ((poly i1) 0 - (poly i0) 0) = -Real.sin (Real.pi / k)
      simp only [poly, Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte,
        one_mul, i0, hi1_val, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
      rw [mul_one, hcos2]; field_simp [hsin_pos.ne']; ring
    · change (2 * Real.sin (Real.pi / k))⁻¹ * ((poly i1) 1 - (poly i0) 1) = Real.cos (Real.pi / k)
      simp only [poly, Polygon.regular_apply, PiLp.zero_apply, zero_add, Fin.reduceEq,
        ↓reduceIte, one_mul, i0, hi1_val, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
        Real.sin_zero, sub_zero]
      rw [mul_one, hsin2]; field_simp [hsin_pos.ne']
  rw [he_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial, Fin.sum_univ_two,
    poly, Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte, Fin.reduceEq, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (2 * (m : ℝ) - 1) * Real.pi / k = 2 * Real.pi * (m : ℕ) / k - Real.pi / k by ring,
    Real.sin_sub]; ring

private lemma deltaParallel_regularPolygonHull_eq_sSup_sub_sInf {k : ℕ} (hk : 3 ≤ k) :
    let S : Set ℝ := (fun m : Fin k ↦ Real.sin ((2 * (m : ℝ) - 1) * Real.pi / k)) '' Set.univ
    deltaParallel (regularPolygonHull k) = sSup S - sInf S := by
  intro S; let poly := Polygon.regular k 0 1 0
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := finRotate k i0
  have hu : poly i0 ∈ (regularPolygonHull k).extremePoints ℝ := by
    rw [extremePoints_regularPolygonHull hk]; exact mem_range_self i0
  have hv : poly i1 ∈ (regularPolygonHull k).extremePoints ℝ := by
    rw [extremePoints_regularPolygonHull hk]; exact mem_range_self i1
  rw [deltaParallel_eq_directionalWidth_of_isRegularPolytope
      (isRegularPolytope_regularPolygonHull hk) (isFullDimensional_regularPolygonHull hk)
      (by rw [finrank_euclideanSpace_fin]; omega) hu hv (regular_edge_isEdge hk i0),
    directionalWidth_eq_extremePoints (isPolytope_regularPolygonHull k),
    extremePoints_regularPolygonHull hk, directionalWidth_def]
  have himg : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪x, ‖poly i1 - poly i0‖⁻¹ • (poly i1 - poly i0)⟫) '' Set.range poly = S := by
    ext r; simp only [S, mem_image, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, (regular_unit_edge_dir_inner hk m).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨poly m, ⟨m, rfl⟩, regular_unit_edge_dir_inner hk m⟩
  rw [himg]

private lemma cos_int_mul_pi_div_le_of_bounds {N : ℕ} (hN : 2 ≤ N) {r : ℤ}
    (hr1 : 1 ≤ r) (hrle : 2 * r ≤ N) :
    |Real.cos ((r : ℝ) * Real.pi / N)| ≤ Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h2r : (2 : ℝ) * r ≤ N := by exact_mod_cast hrle
  have hpiN_le : Real.pi / N ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hN2
  have hangle_le : (r : ℝ) * Real.pi / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hNpos two_pos]; nlinarith [Real.pi_pos]
  have hcos_nn := Real.cos_nonneg_of_mem_Icc
    ⟨le_trans (neg_nonpos.mpr (by positivity)) (by positivity), hangle_le⟩
  rw [abs_of_nonneg hcos_nn]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, hpiN_le.trans (by linarith [Real.pi_pos])⟩
    ⟨by positivity, hangle_le.trans (by linarith [Real.pi_pos])⟩
    (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hNpos.le)

private lemma abs_cos_int_mul_pi_div_le {N : ℕ} (hN : 2 ≤ N) (hNeven : N % 2 = 0)
    (a : ℤ) (ha : a % 2 ≠ 0) :
    |Real.cos ((a : ℝ) * Real.pi / N)| ≤ Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℤ) < N := by omega
  let q : ℤ := a / N; let b : ℤ := a % N
  have hdiv : a = q * N + b := by dsimp [q, b]; rw [Int.emod_def]; ring
  have hb0 := Int.emod_nonneg a hNpos.ne'; have hblt := Int.emod_lt_of_pos a hNpos
  have hb_odd : b % 2 ≠ 0 := fun hb2 ↦ ha <| Int.emod_eq_zero_of_dvd <| by
    rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) q)
      (Int.dvd_of_emod_eq_zero hb2)
  have hb1 : 1 ≤ b := by omega
  have hNreal : (N : ℝ) ≠ 0 := by positivity
  have hsplit : (a : ℝ) * Real.pi / N = (b : ℝ) * Real.pi / N + q * Real.pi := by
    have hdiv_r : (a : ℝ) = (q : ℝ) * N + b := by exact_mod_cast hdiv
    rw [hdiv_r]; field_simp [hNreal]; ring
  rw [hsplit, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  by_cases hble : 2 * b ≤ N
  · exact cos_int_mul_pi_div_le_of_bounds hN hb1 hble
  · let r : ℤ := N - b
    have hr1 : 1 ≤ r := by omega
    have hrle : 2 * r ≤ N := by omega
    have hsub : (b : ℝ) * Real.pi / N = Real.pi - (r : ℝ) * Real.pi / N := by
      have hr_cast : (r : ℝ) = N - b := by exact_mod_cast rfl
      rw [hr_cast]; field_simp [hNreal]; ring
    rw [hsub, Real.cos_pi_sub, abs_neg]; exact cos_int_mul_pi_div_le_of_bounds hN hr1 hrle

private lemma sSup_sInf_eq_of_bounds {S : Set ℝ} {M : ℝ} (hM : ∀ x ∈ S, |x| ≤ M)
    (hpos : M ∈ S) (hneg : -M ∈ S) : sSup S - sInf S = 2 * M := by
  have hsup : sSup S = M := le_antisymm (csSup_le ⟨M, hpos⟩ fun x hx ↦ (abs_le.mp (hM x hx)).2)
    (le_csSup ⟨M, fun x hx ↦ (abs_le.mp (hM x hx)).2⟩ hpos)
  have hinf : sInf S = -M := le_antisymm (csInf_le ⟨-M, fun x hx ↦ (abs_le.mp (hM x hx)).1⟩ hneg)
    (le_csInf ⟨-M, hneg⟩ fun x hx ↦ (abs_le.mp (hM x hx)).1)
  rw [hsup, hinf]; ring

private lemma sin_pi_add_eq (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring

private lemma sin_pi_div_two_add_eq (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

/-- Parallel diameter of `regularPolygonHull k` when `k % 4 = 2` (`k ≥ 3`): $\delta_\parallel = 2$.
-/
theorem deltaParallel_regularPolygonHull_mod_four_eq_two {k : ℕ} (hk : 3 ≤ k)
    (hmod : k % 4 = 2) : deltaParallel (regularPolygonHull k) = 2 := by
  rw [deltaParallel_regularPolygonHull_eq_sSup_sub_sInf hk]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  let m₁ : Fin k := ⟨(k + 2) / 4, by omega⟩; let m₂ : Fin k := ⟨(3 * k + 2) / 4, by omega⟩
  have hm₁ : (1 : ℝ) = Real.sin ((2 * (m₁ : ℝ) - 1) * Real.pi / k) := by
    have h1 : 4 * (m₁ : ℝ) = k + 2 := by
      exact_mod_cast (by simp [m₁]; omega : 4 * (m₁ : ℕ) = k + 2)
    rw [show (2 * (m₁ : ℝ) - 1) * Real.pi / k = Real.pi / 2 by field_simp [hk0]; linarith,
      Real.sin_pi_div_two]
  have hm₂ : (-1 : ℝ) = Real.sin ((2 * (m₂ : ℝ) - 1) * Real.pi / k) := by
    have h2 : 4 * (m₂ : ℝ) = 3 * k + 2 := by
      exact_mod_cast (by simp [m₂]; omega : 4 * (m₂ : ℕ) = 3 * k + 2)
    rw [show (2 * (m₂ : ℝ) - 1) * Real.pi / k = Real.pi + Real.pi / 2 by
      field_simp [hk0]; linarith, sin_pi_add_eq, Real.sin_pi_div_two]
  have h := sSup_sInf_eq_of_bounds
    (S := (fun m : Fin k ↦ Real.sin ((2 * (m : ℝ) - 1) * Real.pi / k)) '' Set.univ) (M := 1)
    (by rintro _ ⟨m, _, rfl⟩; exact Real.abs_sin_le_one _)
    ⟨m₁, mem_univ _, hm₁.symm⟩ ⟨m₂, mem_univ _, hm₂.symm⟩
  linarith

/-- Parallel diameter of `regularPolygonHull k` when `k % 4 = 0` (`k ≥ 3`):
$\delta_\parallel = 2 \cos(\pi / k)$. -/
theorem deltaParallel_regularPolygonHull_mod_four_eq_zero {k : ℕ} (hk : 3 ≤ k)
    (hmod : k % 4 = 0) :
    deltaParallel (regularPolygonHull k) = 2 * Real.cos (Real.pi / k) := by
  rw [deltaParallel_regularPolygonHull_eq_sSup_sub_sInf hk]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hbound : ∀ x ∈ (fun m : Fin k ↦ Real.sin ((2 * (m : ℝ) - 1) * Real.pi / k)) '' Set.univ,
      |x| ≤ Real.cos (Real.pi / k) := by
    rintro _ ⟨m, _, rfl⟩; dsimp only
    let a : ℤ := (k : ℤ) / 2 - (2 * (m : ℤ) - 1)
    have hk2 : (k : ℝ) / 2 = ((k / 2 : ℤ) : ℝ) := by
      have hcast : (k : ℝ) = 2 * (((k : ℤ) / 2 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (k : ℤ) = 2 * (k / 2))
      linarith
    have hang : (2 * (m : ℝ) - 1) * Real.pi / k = Real.pi / 2 - (a : ℝ) * Real.pi / k := by
      have ha_r : (a : ℝ) = ((k : ℤ) / 2 : ℤ) - (2 * (m : ℝ) - 1) := by exact_mod_cast rfl
      rw [ha_r, ← hk2]; field_simp [hk0]; ring
    rw [hang, Real.sin_pi_div_two_sub]
    exact abs_cos_int_mul_pi_div_le (by omega) (by omega) a (by dsimp [a]; omega)
  let m₁ : Fin k := ⟨k / 4, by omega⟩; let m₂ : Fin k := ⟨3 * k / 4, by omega⟩
  have hm₁ : Real.cos (Real.pi / k) = Real.sin ((2 * (m₁ : ℝ) - 1) * Real.pi / k) := by
    have h1r : 4 * (m₁ : ℝ) = k := by exact_mod_cast (by simp [m₁]; omega : 4 * (m₁ : ℕ) = k)
    rw [show (2 * (m₁ : ℝ) - 1) * Real.pi / k = Real.pi / 2 - Real.pi / k by
      field_simp [hk0]; linarith, Real.sin_pi_div_two_sub]
  have hm₂ : -Real.cos (Real.pi / k) = Real.sin ((2 * (m₂ : ℝ) - 1) * Real.pi / k) := by
    have h2r : 4 * (m₂ : ℝ) = 3 * k := by
      exact_mod_cast (by simp [m₂]; omega : 4 * (m₂ : ℕ) = 3 * k)
    rw [show (2 * (m₂ : ℝ) - 1) * Real.pi / k = Real.pi + (Real.pi / 2 - Real.pi / k) by
      field_simp [hk0]; linarith, sin_pi_add_eq, Real.sin_pi_div_two_sub]
  exact sSup_sInf_eq_of_bounds hbound ⟨m₁, mem_univ _, hm₁.symm⟩ ⟨m₂, mem_univ _, hm₂.symm⟩

/-- Parallel diameter of `regularPolygonHull k` when `k` is odd (`k ≥ 3`):
$\delta_\parallel = 2 \cos(\pi / (2 k))$. -/
theorem deltaParallel_regularPolygonHull_odd {k : ℕ} (hk : 3 ≤ k) (hmod : k % 2 = 1) :
    deltaParallel (regularPolygonHull k) = 2 * Real.cos (Real.pi / (2 * k)) := by
  rw [deltaParallel_regularPolygonHull_eq_sSup_sub_sInf hk]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hbound : ∀ x ∈ (fun m : Fin k ↦ Real.sin ((2 * (m : ℝ) - 1) * Real.pi / k)) '' Set.univ,
      |x| ≤ Real.cos (Real.pi / (2 * k)) := by
    rintro _ ⟨m, _, rfl⟩; dsimp only
    let a : ℤ := (k : ℤ) - 2 * (2 * (m : ℤ) - 1)
    have hang : (2 * (m : ℝ) - 1) * Real.pi / k =
        Real.pi / 2 - (a : ℝ) * Real.pi / ((2 * k : ℕ) : ℝ) := by
      have ha_r : (a : ℝ) = (k : ℝ) - 2 * (2 * (m : ℝ) - 1) := by exact_mod_cast rfl
      rw [ha_r, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk0]; ring
    rw [hang, Real.sin_pi_div_two_sub, ← show ((2 * k : ℕ) : ℝ) = 2 * k by push_cast; ring]
    exact abs_cos_int_mul_pi_div_le (by omega) (by omega) a (by dsimp [a]; omega)
  rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with hk1 | hk3
  · let m₁ : Fin k := ⟨(k + 3) / 4, by omega⟩; let m₂ : Fin k := ⟨(3 * k + 1) / 4, by omega⟩
    have hm₁ : Real.cos (Real.pi / (2 * k)) = Real.sin ((2 * (m₁ : ℝ) - 1) * Real.pi / k) := by
      have h1r : 4 * (m₁ : ℝ) = k + 3 := by
        exact_mod_cast (by simp [m₁]; omega : 4 * (m₁ : ℕ) = k + 3)
      rw [show (2 * (m₁ : ℝ) - 1) * Real.pi / k = Real.pi / 2 + Real.pi / (2 * k) by
        field_simp [hk0]; linarith, sin_pi_div_two_add_eq]
    have hm₂ : -Real.cos (Real.pi / (2 * k)) = Real.sin ((2 * (m₂ : ℝ) - 1) * Real.pi / k) := by
      have h2r : 4 * (m₂ : ℝ) = 3 * k + 1 := by
        exact_mod_cast (by simp [m₂]; omega : 4 * (m₂ : ℕ) = 3 * k + 1)
      rw [show (2 * (m₂ : ℝ) - 1) * Real.pi / k = Real.pi + (Real.pi / 2 - Real.pi / (2 * k)) by
        field_simp [hk0]; linarith, sin_pi_add_eq, Real.sin_pi_div_two_sub]
    exact sSup_sInf_eq_of_bounds hbound ⟨m₁, mem_univ _, hm₁.symm⟩ ⟨m₂, mem_univ _, hm₂.symm⟩
  · let m₁ : Fin k := ⟨(k + 1) / 4, by omega⟩
    have hm₁ : Real.cos (Real.pi / (2 * k)) = Real.sin ((2 * (m₁ : ℝ) - 1) * Real.pi / k) := by
      have h1r : 4 * (m₁ : ℝ) = k + 1 := by
        exact_mod_cast (by simp [m₁]; omega : 4 * (m₁ : ℕ) = k + 1)
      rw [show (2 * (m₁ : ℝ) - 1) * Real.pi / k = Real.pi / 2 - Real.pi / (2 * k) by
        field_simp [hk0]; linarith, Real.sin_pi_div_two_sub]
    rcases (by omega : k = 3 ∨ 7 ≤ k) with rfl | hk7
    · let m₂ : Fin 3 := 0
      have hm₂ : -Real.cos (Real.pi / (2 * (3 : ℕ))) =
          Real.sin ((2 * (m₂ : ℝ) - 1) * Real.pi / (3 : ℕ)) := by
        simp only [m₂, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_ofNat]
        rw [show (-1 : ℝ) * Real.pi / 3 = -(Real.pi / 3) by ring,
          show 2 * (3 : ℝ) = 6 by ring, Real.sin_neg, Real.sin_pi_div_three, Real.cos_pi_div_six]
      exact sSup_sInf_eq_of_bounds hbound ⟨m₁, mem_univ _, hm₁.symm⟩ ⟨m₂, mem_univ _, hm₂.symm⟩
    · let m₂ : Fin k := ⟨(3 * k + 3) / 4, by omega⟩
      have hm₂ : -Real.cos (Real.pi / (2 * k)) = Real.sin ((2 * (m₂ : ℝ) - 1) * Real.pi / k) := by
        have h2r : 4 * (m₂ : ℝ) = 3 * k + 3 := by
          exact_mod_cast (by simp [m₂]; omega : 4 * (m₂ : ℕ) = 3 * k + 3)
        rw [show (2 * (m₂ : ℝ) - 1) * Real.pi / k = Real.pi + (Real.pi / 2 + Real.pi / (2 * k)) by
          field_simp [hk0]; linarith, sin_pi_add_eq, sin_pi_div_two_add_eq]
      exact sSup_sInf_eq_of_bounds hbound ⟨m₁, mem_univ _, hm₁.symm⟩ ⟨m₂, mem_univ _, hm₂.symm⟩

private lemma two_cos_pi_div_le_deltaParallel {k : ℕ} (hk : 4 ≤ k) :
    2 * Real.cos (Real.pi / k) ≤ deltaParallel (regularPolygonHull k) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hpi_le : Real.pi / k ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast (by omega : 2 ≤ k))
  rcases Nat.even_or_odd k with hev | hodd
  · have hkeven := Nat.even_iff.mp hev
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 2) with h0 | h2
    · rw [deltaParallel_regularPolygonHull_mod_four_eq_zero (by omega) h0]
    · rw [deltaParallel_regularPolygonHull_mod_four_eq_two (by omega) h2]
      linarith [Real.cos_le_one (Real.pi / k)]
  · rw [deltaParallel_regularPolygonHull_odd (by omega) (Nat.odd_iff.mp hodd)]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    have h2k_le : (k : ℝ) ≤ 2 * k := by linarith
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, (div_le_div_of_nonneg_left Real.pi_pos.le hk0 h2k_le).trans
        (hpi_le.trans (by linarith [Real.pi_pos]))⟩
      ⟨by positivity, hpi_le.trans (by linarith [Real.pi_pos])⟩
      (div_le_div_of_nonneg_left Real.pi_pos.le hk0 h2k_le)

private lemma dist_regular_vertices {k : ℕ} (hk : 4 ≤ k) (a b : Fin k)
    (hba : b ≠ finRotate k a) (hab_rot : a ≠ finRotate k b) (hab : a ≠ b) :
    2 * Real.sin (2 * Real.pi / k) ≤
      dist (Polygon.regular k 0 1 0 a) (Polygon.regular k 0 1 0 b) := by
  let poly := Polygon.regular k 0 1 0
  let d : ℕ := if (a : ℕ) ≤ (b : ℕ) then (b : ℕ) - (a : ℕ) else k + (b : ℕ) - (a : ℕ)
  have hd_bounds : 2 ≤ d ∧ d ≤ k - 2 := by
    have ha := a.isLt; have hb := b.isLt
    have hne0 : d ≠ 0 := fun h0 ↦ hab (Fin.ext (by dsimp [d] at h0; split_ifs at h0 <;> omega))
    have hne1 : d ≠ 1 := fun h1 ↦ hba <| Fin.ext <| by
      rw [Fin.coe_finRotate_eq_ite]; dsimp [d] at h1; split_ifs at h1 ⊢ <;> omega
    have hne_prev : d ≠ k - 1 := fun hprev ↦ hab_rot <| Fin.ext <| by
      rw [Fin.coe_finRotate_eq_ite]; dsimp [d] at hprev; split_ifs at hprev ⊢ <;> omega
    by_cases hab_le : (a : ℕ) ≤ (b : ℕ) <;>
      simp only [d, hab_le, ↓reduceIte] at hne0 hne1 hne_prev ⊢ <;> omega
  have hdist_sq : dist (poly a) (poly b) ^ 2 = (2 * Real.sin (Real.pi * d / k)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, poly,
      Polygon.regular_apply, PiLp.zero_apply, zero_add, ↓reduceIte, Fin.reduceEq, one_mul]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hcos_d : Real.cos (2 * Real.pi * (a : ℕ) / k - 2 * Real.pi * (b : ℕ) / k) =
        Real.cos (2 * Real.pi * d / k) := by
      by_cases hab_le : (a : ℕ) ≤ (b : ℕ)
      · have hd_r : (d : ℝ) = (b : ℝ) - (a : ℝ) := by
          rw [show d = (b : ℕ) - (a : ℕ) by dsimp [d]; simp [hab_le], Nat.cast_sub hab_le]
        rw [← Real.cos_neg, show -(2 * Real.pi * (a : ℝ) / k - 2 * Real.pi * (b : ℝ) / k) =
          2 * Real.pi * d / k by rw [hd_r]; ring]
      · have hd_r : (d : ℝ) = (k : ℝ) + (b : ℝ) - (a : ℝ) := by
          rw [show d = k + (b : ℕ) - (a : ℕ) by dsimp [d]; simp [hab_le],
            Nat.cast_sub (by have := a.isLt; omega), Nat.cast_add]
        rw [← Real.cos_neg, show -(2 * Real.pi * (a : ℝ) / k - 2 * Real.pi * (b : ℝ) / k) =
          2 * Real.pi * d / k - 2 * Real.pi by rw [hd_r]; field_simp [hk0]; ring,
          Real.cos_sub_two_pi]
    have hcd : Real.cos (2 * Real.pi * (a : ℕ) / k) * Real.cos (2 * Real.pi * (b : ℕ) / k) +
        Real.sin (2 * Real.pi * (a : ℕ) / k) * Real.sin (2 * Real.pi * (b : ℕ) / k) =
        Real.cos (2 * Real.pi * d / k) := by rw [← hcos_d, Real.cos_sub]
    have hc2 : Real.cos (2 * Real.pi * d / k) = 1 - 2 * Real.sin (Real.pi * d / k) ^ 2 := by
      have h1 := Real.cos_two_mul' (Real.pi * d / k)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * d / k)
      rw [show 2 * (Real.pi * d / k) = 2 * Real.pi * d / k by ring] at h1; linarith
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * (a : ℕ) / k) +
      Real.cos_sq_add_sin_sq (2 * Real.pi * (b : ℕ) / k) - 2 * hcd - 2 * hc2
  have hsin_d_nn : 0 ≤ Real.sin (Real.pi * d / k) := by
    have hk_pos : (0 : ℝ) < k := by positivity
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hk_pos]
    have hdr : (d : ℝ) ≤ k := by exact_mod_cast (by omega : d ≤ k)
    nlinarith [Real.pi_pos]
  rw [(sq_eq_sq₀ dist_nonneg (by positivity)).mp hdist_sq]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  have hk_pos : (0 : ℝ) < k := by positivity
  have h2_le_d : (2 : ℝ) ≤ d := by exact_mod_cast hd_bounds.1
  have hd_le_k2 : (d : ℝ) ≤ (k : ℝ) - 2 := by
    have : (d : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hd_bounds.2
    rwa [Nat.cast_sub (by omega)] at this
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2pi_ge : -(Real.pi / 2) ≤ 2 * Real.pi / k :=
    le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  have h2pi_le : 2 * Real.pi / k ≤ Real.pi / 2 :=
    (div_le_div_iff₀ hk_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  by_cases hd_half : (d : ℝ) ≤ k / 2
  · exact Real.strictMonoOn_sin.monotoneOn ⟨h2pi_ge, h2pi_le⟩
      ⟨le_trans (neg_nonpos.mpr (by positivity)) (by positivity),
        (div_le_div_iff₀ hk_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩
      (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk_pos.le)
  · rw [show Real.sin (Real.pi * d / k) = Real.sin (Real.pi * (k - d) / k) by
      rw [show Real.pi * d / k = Real.pi - Real.pi * (k - d) / k by field_simp [hk_pos.ne']; ring,
        Real.sin_pi_sub]]
    exact Real.strictMonoOn_sin.monotoneOn ⟨h2pi_ge, h2pi_le⟩
      ⟨le_trans (neg_nonpos.mpr (by positivity))
        (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hk_pos.le),
        (div_le_div_iff₀ hk_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩
      (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hk_pos.le)

/-- For every `k ≥ 3`, `optimalRatioFormula (regularPolygonHull k)` is the unique optimal ratio of
`regularPolygonHull k`. -/
theorem isOptimalRatio_regularPolygonHull {k : ℕ} (hk : 3 ≤ k) :
    IsOptimalRatio (regularPolygonHull k) (optimalRatioFormula (regularPolygonHull k)) ∧
      ∀ r : ℝ, IsOptimalRatio (regularPolygonHull k) r ↔
        r = optimalRatioFormula (regularPolygonHull k) := by
  have hreg := isRegularPolytope_regularPolygonHull hk
  have hfull := isFullDimensional_regularPolygonHull hk
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hsep : ∀ u ∈ (regularPolygonHull k).extremePoints ℝ,
      ∀ v ∈ (regularPolygonHull k).extremePoints ℝ, u ≠ v →
      ¬ Convex.IsEdge (regularPolygonHull k) (segment ℝ u v) →
      2 * (1 : ℝ) ≤
        (deltaParallel (regularPolygonHull k) / edgeLength (regularPolygonHull k)) * dist u v := by
    intro u hu v hv huv hnot
    rw [extremePoints_regularPolygonHull hk] at hu hv
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ huv (congrArg _ h)
    have hnot_rot : ¬ (b = finRotate k a ∨ a = finRotate k b) :=
      fun h ↦ hnot ((isEdge_regularPolygonHull_iff hk).mpr h)
    push Not at hnot_rot
    rcases eq_or_lt_of_le hk with rfl | hk4
    · exfalso; fin_cases a <;> fin_cases b <;> revert hab hnot_rot <;> decide
    · have hk4' : 4 ≤ k := hk4
      have hk4_r : (4 : ℝ) ≤ k := by exact_mod_cast hk4'
      have hkpos : (0 : ℝ) < k := by positivity
      have hℓ_eq := edgeLength_regularPolygonHull hk
      have hℓ_pos : 0 < edgeLength (regularPolygonHull k) := by
        rw [hℓ_eq]; exact mul_pos two_pos (sin_pi_div_pos hk)
      have hδ_le := two_cos_pi_div_le_deltaParallel hk4'
      have hdist_le : 4 * Real.sin (Real.pi / k) * Real.cos (Real.pi / k) ≤
          dist (Polygon.regular k 0 1 0 a) (Polygon.regular k 0 1 0 b) := by
        have h := dist_regular_vertices hk4' a b hnot_rot.1 hnot_rot.2 hab
        rw [show 2 * Real.pi / k = 2 * (Real.pi / k) by ring, Real.sin_two_mul] at h; linarith
      have hcos_pos : 0 < Real.cos (Real.pi / k) :=
        Real.cos_pos_of_mem_Ioo
          ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos))
            (div_nonneg Real.pi_pos.le hkpos.le),
          (div_lt_div_iff₀ hkpos two_pos).mpr (by nlinarith [Real.pi_pos])⟩
      have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / k) := by
        rw [← Real.cos_pi_div_four]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ k))⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hk4_r)
      have hpow2 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi / k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcos_ge 2
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcos_sq : 1 / 2 ≤ Real.cos (Real.pi / k) ^ 2 := by
        rw [div_pow, hsq2] at hpow2; linarith
      have hmul_eq : (2 * Real.cos (Real.pi / k) / (2 * Real.sin (Real.pi / k))) *
          (4 * Real.sin (Real.pi / k) * Real.cos (Real.pi / k)) =
          4 * Real.cos (Real.pi / k) ^ 2 := by
        have hsin_ne : Real.sin (Real.pi / k) ≠ 0 := (sin_pi_div_pos hk).ne'
        field_simp [hsin_ne]
      have hle_prod := mul_le_mul (div_le_div_of_nonneg_right hδ_le hℓ_pos.le) hdist_le
        (mul_nonneg (mul_nonneg (by norm_num) (sin_pi_div_pos hk).le) hcos_pos.le)
        (div_nonneg (le_trans (mul_nonneg two_pos.le hcos_pos.le) hδ_le) hℓ_pos.le)
      rw [hℓ_eq, hmul_eq] at hle_prod
      rw [← hℓ_eq] at hle_prod; linarith
  exact ⟨isOptimalRatio_optimalRatioFormula_of_ball_separation hreg hfull hdim
      (regularPolygonHull_subset_closedBall k) hsep,
    isOptimalRatio_iff_eq_of_ball_separation hreg hfull hdim
      (regularPolygonHull_subset_closedBall k) hsep⟩

/-- Table 1 (Triangle, $k = 3$): $\delta_\parallel = \ell$ and $r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_triangle :
    deltaParallel (regularPolygonHull 3) = edgeLength (regularPolygonHull 3) ∧
      optimalRatioFormula (regularPolygonHull 3) = 1 / 2 ∧
      IsOptimalRatio (regularPolygonHull 3) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularPolygonHull 3) r ↔ r = 1 / 2 := by
  have hk : (3 : ℕ) ≤ 3 := le_rfl
  have hℓ : edgeLength (regularPolygonHull 3) = Real.sqrt 3 := by
    rw [edgeLength_regularPolygonHull hk, Nat.cast_ofNat, Real.sin_pi_div_three]; ring
  have hδ : deltaParallel (regularPolygonHull 3) = Real.sqrt 3 := by
    rw [deltaParallel_regularPolygonHull_odd hk (by decide), Nat.cast_ofNat,
      show Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring
  have hopt : optimalRatioFormula (regularPolygonHull 3) = 1 / 2 := by
    rw [optimalRatioFormula_def, hδ, hℓ]; have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs]; ring
  have hmain := isOptimalRatio_regularPolygonHull hk; rw [hopt] at hmain
  exact ⟨hδ.trans hℓ.symm, hopt, hmain⟩

/-- Table 1 (Square, $k = 4$): $\delta_\parallel = \ell$ and $r_{\mathrm{opt}} = 1/2$. -/
theorem isOptimalRatio_square :
    deltaParallel (regularPolygonHull 4) = edgeLength (regularPolygonHull 4) ∧
      optimalRatioFormula (regularPolygonHull 4) = 1 / 2 ∧
      IsOptimalRatio (regularPolygonHull 4) (1 / 2) ∧
      ∀ r : ℝ, IsOptimalRatio (regularPolygonHull 4) r ↔ r = 1 / 2 := by
  have hk : 3 ≤ 4 := by omega
  have hℓ : edgeLength (regularPolygonHull 4) = Real.sqrt 2 := by
    rw [edgeLength_regularPolygonHull hk, Nat.cast_ofNat, Real.sin_pi_div_four]; ring
  have hδ : deltaParallel (regularPolygonHull 4) = Real.sqrt 2 := by
    rw [deltaParallel_regularPolygonHull_mod_four_eq_zero hk (by decide), Nat.cast_ofNat,
      Real.cos_pi_div_four]; ring
  have hopt : optimalRatioFormula (regularPolygonHull 4) = 1 / 2 := by
    rw [optimalRatioFormula_def, hδ, hℓ]; have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; ring
  have hmain := isOptimalRatio_regularPolygonHull hk; rw [hopt] at hmain
  exact ⟨hδ.trans hℓ.symm, hopt, hmain⟩

/-- Table 1 (Pentagon, $k = 5$): $\delta_\parallel = \varphi \ell$ and
$r_{\mathrm{opt}} = \varphi^{-1}$. -/
theorem isOptimalRatio_pentagon :
    deltaParallel (regularPolygonHull 5) =
        Real.goldenRatio * edgeLength (regularPolygonHull 5) ∧
      optimalRatioFormula (regularPolygonHull 5) = Real.goldenRatio⁻¹ ∧
      IsOptimalRatio (regularPolygonHull 5) Real.goldenRatio⁻¹ ∧
      ∀ r : ℝ, IsOptimalRatio (regularPolygonHull 5) r ↔ r = Real.goldenRatio⁻¹ := by
  have hk : 3 ≤ 5 := by omega
  have h2cos : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]; ring
  have hδℓ : deltaParallel (regularPolygonHull 5) =
      Real.goldenRatio * edgeLength (regularPolygonHull 5) := by
    rw [deltaParallel_regularPolygonHull_odd hk (by decide), edgeLength_regularPolygonHull hk,
      Nat.cast_ofNat, ← h2cos,
      show Real.cos (Real.pi / (2 * (5 : ℝ))) =
        2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) by
        rw [show Real.pi / (2 * (5 : ℝ)) = Real.pi / 2 - 2 * (Real.pi / 5) by ring,
          Real.cos_pi_div_two_sub, Real.sin_two_mul]]
    ring
  have hℓ_ne : edgeLength (regularPolygonHull 5) ≠ 0 := by
    rw [edgeLength_regularPolygonHull hk]; exact (mul_pos two_pos (sin_pi_div_pos hk)).ne'
  have hφ_pos := Real.goldenRatio_pos
  have hopt : optimalRatioFormula (regularPolygonHull 5) = Real.goldenRatio⁻¹ := by
    rw [optimalRatioFormula_def, hδℓ,
      show Real.goldenRatio * edgeLength (regularPolygonHull 5) +
        edgeLength (regularPolygonHull 5) =
        (Real.goldenRatio + 1) * edgeLength (regularPolygonHull 5) by ring,
      mul_div_mul_right _ _ hℓ_ne, ← Real.goldenRatio_sq]
    field_simp [hφ_pos.ne']
  have hmain := isOptimalRatio_regularPolygonHull hk; rw [hopt] at hmain
  exact ⟨hδℓ, hopt, hmain⟩

/-- Table 1 (Hexagon, $k = 6$): $\delta_\parallel = 2 \ell$ and $r_{\mathrm{opt}} = 2/3$. -/
theorem isOptimalRatio_hexagon :
    deltaParallel (regularPolygonHull 6) = 2 * edgeLength (regularPolygonHull 6) ∧
      optimalRatioFormula (regularPolygonHull 6) = 2 / 3 ∧
      IsOptimalRatio (regularPolygonHull 6) (2 / 3) ∧
      ∀ r : ℝ, IsOptimalRatio (regularPolygonHull 6) r ↔ r = 2 / 3 := by
  have hk : 3 ≤ 6 := by omega
  have hℓ : edgeLength (regularPolygonHull 6) = 1 := by
    rw [edgeLength_regularPolygonHull hk, Nat.cast_ofNat, Real.sin_pi_div_six]; norm_num
  have hδ : deltaParallel (regularPolygonHull 6) = 2 :=
    deltaParallel_regularPolygonHull_mod_four_eq_two hk (by decide)
  have hopt : optimalRatioFormula (regularPolygonHull 6) = 2 / 3 := by
    rw [optimalRatioFormula_def, hδ, hℓ]; norm_num
  have hmain := isOptimalRatio_regularPolygonHull hk; rw [hopt] at hmain
  exact ⟨by rw [hδ, hℓ]; norm_num, hopt, hmain⟩

end RegularPolygon

end Papers.arxiv_2505_18669
