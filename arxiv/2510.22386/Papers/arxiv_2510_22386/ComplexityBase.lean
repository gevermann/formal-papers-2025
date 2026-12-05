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

public import Papers.arxiv_2510_22386.TriangularVVVMain

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Contact-Plane Geometry and Boundary-Shift Lemmas for Free-Space Complexity

This module formalizes Section 2 (`main.tex:125–136`) of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`):
under general position, the combinatorial complexity `freeSpaceComplexity B scene` (total number
of vertices, edges, and faces of the free space `ℱ`) is bounded linearly in terms of
`(freeSpaceVertices B scene).ncard` plus quadratic feature-count terms, and hence reduces
asymptotically to bounding `TripleContactPlacements B scene`.

## Main results

* `Papers.arxiv_2510_22386.inGeneralPosition_implies_polyhedralTripleGP`:
  Standing general position `InGeneralPosition B scene` implies `PolyhedralTripleGeneralPosition`.
* `Papers.arxiv_2510_22386.isClosed_freeSpace`:
  The free space `freeSpace B.body scene` is closed in `Point3`.
* `Papers.arxiv_2510_22386.card_freeSpaceEdges_le`:
  Finiteness and linear-in-vertices bound on `freeSpaceEdges B scene`.
* `Papers.arxiv_2510_22386.card_freeSpaceFaces_le`:
  Finiteness and linear-in-edges bound on `freeSpaceFaces B scene`.
* `Papers.arxiv_2510_22386.card_freeSpaceComplexity_le`:
  Section 2 reduction (`main.tex:136`) bounding `freeSpaceComplexity B scene` by `O_B(n²)` plus
  a constant multiple of `(TripleContactPlacements B scene).ncard`.
-/

namespace Papers.arxiv_2510_22386

open Set Finset Filter Topology

public theorem cross3_triple_right (w n₁ n₂ : Point3) :
    cross3 w (cross3 n₁ n₂) = (inner ℝ w n₂) • n₁ - (inner ℝ w n₁) • n₂ := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, inner_point3,       PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross3_quad_same_right (a c b : Point3) :
    cross3 (cross3 a b) (cross3 c b) = (det3 a c b) • b := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, det3_eq_coords,             PiLp.smul_apply,
      smul_eq_mul] <;> ring

public theorem eq_smul_of_cross3_eq_zero {w d : Point3} (hd : d ≠ 0) (h0 : cross3 w d = 0) :
    w = (inner ℝ w d / ‖d‖ ^ 2) • d := by
  have hnorm : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
  have htrip : cross3 d (cross3 w d) = 0 := by
    rw [h0]; apply point3_ext <;> simp
  have h1 : cross3 d (cross3 w d) = (inner ℝ d d) • w - (inner ℝ d w) • d :=
    cross3_triple_right d w d
  rw [htrip, real_inner_self_eq_norm_sq, real_inner_comm w d] at h1
  have h2 : (‖d‖ ^ 2) • w = (inner ℝ w d) • d := sub_eq_zero.mp h1.symm
  calc w = (1 : ℝ) • w := (one_smul ℝ w).symm
    _ = ((‖d‖ ^ 2)⁻¹ * ‖d‖ ^ 2) • w := by rw [inv_mul_cancel₀ hnorm]
    _ = (‖d‖ ^ 2)⁻¹ • ((‖d‖ ^ 2) • w) := mul_smul _ _ _
    _ = (‖d‖ ^ 2)⁻¹ • ((inner ℝ w d) • d) := by rw [h2]
    _ = (inner ℝ w d / ‖d‖ ^ 2) • d := by rw [smul_smul, div_eq_inv_mul]

private lemma inner_eq_zero_of_cross3_eq_zero {u v w : Point3} (hv : v ≠ 0)
    (hpar : cross3 u v = 0) (hvw : inner ℝ v w = 0) : inner ℝ u w = 0 := by
  rw [eq_smul_of_cross3_eq_zero hv hpar, inner_smul_left, hvw, mul_zero]

public theorem exists_orth_in_plane {n : Point3} (hn : n ≠ 0) (v : Point3)
    (hv : inner ℝ n v = 0) : ∃ w : Point3, w ≠ 0 ∧ inner ℝ n w = 0 ∧ inner ℝ v w = 0 := by
  by_cases hv0 : v = 0
  · subst hv0
    have hbasis : cross3 n e0 ≠ 0 ∨ cross3 n e1 ≠ 0 := by
      by_contra h; push Not at h
      have h0x := congrArg (fun p : Point3 => p 1) h.1
      have h0y := congrArg (fun p : Point3 => p 2) h.1
      have h1x := congrArg (fun p : Point3 => p 2) h.2
      simp only [cross3_one, cross3_two, e0_zero, e0_one, e0_two, e1_zero, e1_one,
                PiLp.zero_apply] at h0x h0y h1x
      exact hn (point3_ext (by simp; linarith) (by simp; linarith) (by simp; linarith))
    rcases hbasis with h0 | h1
    · exact ⟨cross3 n e0, h0, by rw [real_inner_comm]; exact inner_cross3_left _ _, by simp⟩
    · exact ⟨cross3 n e1, h1, by rw [real_inner_comm]; exact inner_cross3_left _ _, by simp⟩
  · refine ⟨cross3 n v, ?_, by rw [real_inner_comm]; exact inner_cross3_left _ _,
      by rw [real_inner_comm]; exact inner_cross3_right _ _⟩
    intro h0
    have h1 := eq_smul_of_cross3_eq_zero hn (by rw [cross3_anticomm, h0, neg_zero])
    rw [real_inner_comm, hv, zero_div, zero_smul] at h1
    exact hv0 h1

private lemma tendsto_subseq_of_fintype {ι : Type*} [Finite ι] {P : ℕ → ι → Prop}
    (h : ∀ n, ∃ i, P n i) : ∃ (i : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, P (φ n) i := by
  classical
  have hinf : ∃ i : ι, {n : ℕ | P n i}.Infinite := by
    by_contra hall; push Not at hall
    have hfin : (⋃ i : ι, {n : ℕ | P n i}).Finite := Set.finite_iUnion hall
    have huniv : (⋃ i : ι, {n : ℕ | P n i}) = Set.univ := by
      ext n; simp only [Set.mem_iUnion, mem_ofPred_eq, Set.mem_univ, iff_true]; exact h n
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  rcases hinf with ⟨i, hi⟩
  have hstep : ∀ m : ℕ, ∃ k > m, P k i := fun m => by
    rcases hi.exists_gt m with ⟨k, hkP, hkm⟩
    exact ⟨k, hkm, hkP⟩
  let φ : ℕ → ℕ := Nat.rec (hi.nonempty.choose) (fun _ prev => (hstep prev).choose)
  refine ⟨i, φ, strictMono_nat_of_lt_succ fun n => (hstep (φ n)).choose_spec.1, fun n => ?_⟩
  cases n with
  | zero => exact hi.nonempty.choose_spec
  | succ k => exact (hstep (φ k)).choose_spec.2

public theorem not_mem_openSet_implies_endpoints_obs (e : ObstacleEdge) {x : Point3}
    (hx : x ∈ e.toSet) (hno : x ∉ e.openSet) : x = e.a ∨ x = e.b := by
  rw [ObstacleEdge.toSet_eq_segment, segment_eq_image'] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  by_cases h0 : t = 0
  · left; simp [h0]
  · by_cases h1 : t = 1
    · right; simp [h1]
    · exfalso; apply hno
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image']
      exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, rfl⟩

public theorem not_mem_openSet_implies_endpoints_rob (e : RobotEdge) {x : Point3}
    (hx : x ∈ e.toSet) (hno : x ∉ e.openSet) : x = e.a ∨ x = e.b := by
  rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  by_cases h0 : t = 0
  · left; simp [h0]
  · by_cases h1 : t = 1
    · right; simp [h1]
    · exfalso; apply hno
      rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
      exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, rfl⟩

private lemma openSegment_shift_mem_rob (e : RobotEdge) {q : Point3} (hq : q ∈ e.openSet) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → q + t • e.dir ∈ e.openSet := by
  rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hq
  rcases hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  refine ⟨min θ (1 - θ), lt_min hθ0 (by linarith), fun t ht => ?_⟩
  rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
  have ht' := abs_lt.mp ht
  have h1 : min θ (1 - θ) ≤ θ := min_le_left _ _
  have h2 : min θ (1 - θ) ≤ 1 - θ := min_le_right _ _
  refine ⟨θ + t, ⟨by linarith, by linarith⟩, ?_⟩
  change e.a + (θ + t) • (e.b - e.a) = e.a + θ • (e.b - e.a) + t • (e.b - e.a)
  module

private lemma mem_obs_frontier_decomp (C : PolyhedralObstacle) {q : Point3}
    (hq : q ∈ frontier C.body) :
    (∃ T ∈ C.faces, q ∈ T.relint) ∨
    (∃ eC ∈ C.edges, q ∈ eC.openSet) ∨
    (q ∈ C.vertices ∧ ∃ eC ∈ C.edges, q ∈ eC.toSet) := by
  by_cases hTrel : ∃ T ∈ C.faces, q ∈ T.relint
  · exact Or.inl hTrel
  · push Not at hTrel
    rw [C.frontier_eq_biUnion_faces] at hq
    rcases Set.mem_iUnion₂.mp hq with ⟨T, hT, hqT⟩
    have hq_fr : q ∈ T.toSet \ T.relint := ⟨hqT, hTrel T hT⟩
    rcases Set.mem_iUnion₂.mp (C.face_edges_mem T hT hq_fr) with ⟨eC, heC, hqeC⟩
    by_cases heopen : q ∈ eC.openSet
    · exact Or.inr (Or.inl ⟨eC, heC, heopen⟩)
    · rcases not_mem_openSet_implies_endpoints_obs eC hqeC heopen with rfl | rfl
      · exact Or.inr (Or.inr ⟨(C.edge_verts_mem eC heC).1, eC, heC, hqeC⟩)
      · exact Or.inr (Or.inr ⟨(C.edge_verts_mem eC heC).2, eC, heC, hqeC⟩)

private lemma impossible_robEdge_obsFace {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) {v : Point3} (hfree : IsFreePlacement B.body scene v)
    {i : Fin scene.numObstacles} {eB : RobotEdge} (heB : eB ∈ B.edges)
    {T : ObstacleTriangle} (hT : T ∈ (scene.obstacles i).faces)
    {b : Point3} (hb : b ∈ eB.openSet) (hq : b + v ∈ T.relint) : False := by
  have hTscene : T ∈ scene.allFaces := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hT⟩
  have hne : inner ℝ T.normal eB.dir ≠ 0 := hgp.face_not_parallel_robotEdge T hTscene eB heB
  rcases openSegment_shift_mem_rob eB hb with ⟨δ, hδ, hshift⟩
  rcases (scene.obstacles i).face_inward_halfBall T hT (b + v) hq with ⟨s, hs, ε, hε, hhalf⟩
  have hdir_pos : 0 < ‖eB.dir‖ := norm_pos_iff.mpr eB.dir_ne_zero
  let t0 : ℝ := min (δ / 2) (ε / (2 * ‖eB.dir‖))
  have ht0 : 0 < t0 := lt_min (half_pos hδ) (by positivity)
  have hsn : s * inner ℝ T.normal eB.dir ≠ 0 := by rcases hs with rfl | rfl <;> simp [hne]
  let t : ℝ := if 0 < s * inner ℝ T.normal eB.dir then t0 else -t0
  have habs_t : |t| = t0 := by dsimp only [t]; split_ifs <;> simp [abs_of_pos ht0]
  have hbt : b + t • eB.dir ∈ B.body :=
    B.edges_subset eB heB (eB.openSet_subset_toSet
      (hshift t (by rw [habs_t]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))))
  have hdist : ‖(b + t • eB.dir + v) - (b + v)‖ < ε := by
    rw [show (b + t • eB.dir + v) - (b + v) = t • eB.dir by abel,
      norm_smul, Real.norm_eq_abs, habs_t]
    have hle : t0 ≤ ε / (2 * ‖eB.dir‖) := min_le_right _ _
    have h1 : t0 * ‖eB.dir‖ ≤ (ε / (2 * ‖eB.dir‖)) * ‖eB.dir‖ :=
      mul_le_mul_of_nonneg_right hle hdir_pos.le
    have h2 : (ε / (2 * ‖eB.dir‖)) * ‖eB.dir‖ = ε / 2 := by field_simp [hdir_pos.ne']
    linarith
  have hside : 0 < s * inner ℝ T.normal ((b + t • eB.dir + v) - (b + v)) := by
    rw [show (b + t • eB.dir + v) - (b + v) = t • eB.dir by abel, inner_smul_right]
    dsimp only [t]; split_ifs with hpos
    · nlinarith
    · have hneg : s * inner ℝ T.normal eB.dir < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsn
      nlinarith
  exact Set.disjoint_left.mp (hfree i) ⟨b + t • eB.dir, hbt, rfl⟩
    (hhalf (b + t • eB.dir + v) hdist hside)

private lemma impossible_robFace_obsEdge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) {v : Point3} (hfree : IsFreePlacement B.body scene v)
    {i : Fin scene.numObstacles} {F : RobotFace} (hF : F ∈ B.faces)
    {eC : ObstacleEdge} (heC : eC ∈ (scene.obstacles i).edges)
    {b : Point3} (hb : b ∈ F.relint) (hq : b + v ∈ eC.openSet) : False := by
  have heCscene : eC ∈ scene.allEdges := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr heC⟩
  have hα : inner ℝ F.normal eC.dir ≠ 0 := hgp.edge_not_parallel_robotFace eC heCscene F hF
  rcases (scene.obstacles i).edge_inward_wedge eC heC (b + v) hq with ⟨w, ε, hε, hwedge⟩
  rcases F.relint_open b hb with ⟨δ, hδ, hopen⟩
  let κ : ℝ := -inner ℝ F.normal w / inner ℝ F.normal eC.dir
  let M : ℝ := |κ| * ‖eC.dir‖ + ‖w‖ + 1
  have hM : 0 < M := by positivity
  let t : ℝ := min (ε / (2 * (|κ| + 1))) (δ / (2 * M))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  let s : ℝ := t * κ
  let u : Point3 := s • eC.dir + t • w
  have hu_orth : inner ℝ F.normal u = 0 := by
    simp only [u, s, κ, inner_add_right, inner_smul_right]
    field_simp [hα]; ring
  have hbu_plane : inner ℝ F.normal ((b + u) - F.origin) = 0 := by
    rw [show (b + u) - F.origin = (b - F.origin) + u by abel, inner_add_right,
      F.subset_plane b (F.relint_subset hb), hu_orth, add_zero]
  have hu_norm : ‖(b + u) - b‖ < δ := by
    rw [add_sub_cancel_left]
    have h1 : ‖u‖ ≤ t * M := by
      calc ‖s • eC.dir + t • w‖ ≤ ‖s • eC.dir‖ + ‖t • w‖ := norm_add_le _ _
        _ = |t * κ| * ‖eC.dir‖ + |t| * ‖w‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ = t * (|κ| * ‖eC.dir‖ + ‖w‖) := by rw [abs_mul, abs_of_pos ht]; ring
        _ ≤ t * M := by dsimp only [M]; nlinarith
    have h2 : t ≤ δ / (2 * M) := min_le_right _ _
    have h3 : t * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right h2 hM.le
    have h4 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM.ne']
    linarith
  have hbu : b + u ∈ B.body :=
    B.faces_subset F hF (F.relint_subset (hopen (b + u) hbu_plane hu_norm))
  have ht_le : t ≤ ε / (2 * (|κ| + 1)) := min_le_left _ _
  have hden : 0 < |κ| + 1 := by positivity
  have hs_lt : |s| < ε := by
    rw [show |s| = t * |κ| by rw [abs_mul, abs_of_pos ht]]
    have h1 : t * |κ| ≤ t * (|κ| + 1) := by nlinarith
    have h2 : t * (|κ| + 1) ≤ (ε / (2 * (|κ| + 1))) * (|κ| + 1) :=
      mul_le_mul_of_nonneg_right ht_le hden.le
    have h3 : (ε / (2 * (|κ| + 1))) * (|κ| + 1) = ε / 2 := by field_simp [hden.ne']
    linarith
  have ht_lt : t < ε := by
    have h1 : t ≤ t * (|κ| + 1) := by nlinarith [abs_nonneg κ]
    have h2 : t * (|κ| + 1) ≤ (ε / (2 * (|κ| + 1))) * (|κ| + 1) :=
      mul_le_mul_of_nonneg_right ht_le hden.le
    have h3 : (ε / (2 * (|κ| + 1))) * (|κ| + 1) = ε / 2 := by field_simp [hden.ne']
    linarith
  have hint : (b + u) + v ∈ interior (scene.obstacles i).body := by
    have hpt : (b + u) + v = (b + v) + s • eC.dir + t • w := by simp only [u]; abel
    rw [hpt]; exact hwedge s t hs_lt ht ht_lt
  exact Set.disjoint_left.mp (hfree i) ⟨b + u, hbu, rfl⟩ hint

private lemma impossible_robFace_obsFace {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) {v : Point3} (hfree : IsFreePlacement B.body scene v)
    {i : Fin scene.numObstacles} {F : RobotFace} (hF : F ∈ B.faces)
    {T : ObstacleTriangle} (hT : T ∈ (scene.obstacles i).faces)
    {b : Point3} (hb : b ∈ F.relint) (hq : b + v ∈ T.relint) : False := by
  have hTscene : T ∈ scene.allFaces := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hT⟩
  have hcr : cross3 T.normal F.normal ≠ 0 := hgp.face_not_parallel_robotFace T hTscene F hF
  let c : Point3 := cross3 T.normal F.normal
  let u₀ : Point3 := cross3 F.normal c
  have huF : inner ℝ F.normal u₀ = 0 := by rw [real_inner_comm]; exact inner_cross3_left _ _
  have huT : inner ℝ T.normal u₀ = ‖c‖ ^ 2 := by
    have h1 : inner ℝ T.normal u₀ = inner ℝ c c := by
      simp only [u₀, c, inner_point3, cross3_zero, cross3_one, cross3_two
        ]; ring
    rw [h1, real_inner_self_eq_norm_sq]
  have huT_ne : inner ℝ T.normal u₀ ≠ 0 := by
    rw [huT]; exact (sq_pos_of_pos (norm_pos_iff.mpr hcr)).ne'
  have hu0_ne : u₀ ≠ 0 := fun h => huT_ne (by rw [h, inner_zero_right])
  have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu0_ne
  rcases F.relint_open b hb with ⟨δ, hδ, hopen⟩
  rcases (scene.obstacles i).face_inward_halfBall T hT (b + v) hq with ⟨s, hs, ε, hε, hhalf⟩
  have hsn : s * inner ℝ T.normal u₀ ≠ 0 := by rcases hs with rfl | rfl <;> simp [huT_ne]
  let t0 : ℝ := min (δ / (2 * ‖u₀‖)) (ε / (2 * ‖u₀‖))
  have ht0 : 0 < t0 := lt_min (by positivity) (by positivity)
  let t : ℝ := if 0 < s * inner ℝ T.normal u₀ then t0 else -t0
  have habs_t : |t| = t0 := by dsimp only [t]; split_ifs <;> simp [abs_of_pos ht0]
  have hnorm_tu : ‖t • u₀‖ = t0 * ‖u₀‖ := by rw [norm_smul, Real.norm_eq_abs, habs_t]
  have hbu_plane : inner ℝ F.normal ((b + t • u₀) - F.origin) = 0 := by
    rw [show (b + t • u₀) - F.origin = (b - F.origin) + t • u₀ by abel, inner_add_right,
      F.subset_plane b (F.relint_subset hb), inner_smul_right, huF, mul_zero, add_zero]
  have hdist_δ : ‖(b + t • u₀) - b‖ < δ := by
    rw [add_sub_cancel_left, hnorm_tu]
    have h1 : t0 ≤ δ / (2 * ‖u₀‖) := min_le_left _ _
    have h2 : t0 * ‖u₀‖ ≤ (δ / (2 * ‖u₀‖)) * ‖u₀‖ := mul_le_mul_of_nonneg_right h1 hu0_pos.le
    have h3 : (δ / (2 * ‖u₀‖)) * ‖u₀‖ = δ / 2 := by field_simp [hu0_pos.ne']
    linarith
  have hdist_ε : ‖(b + t • u₀ + v) - (b + v)‖ < ε := by
    rw [show (b + t • u₀ + v) - (b + v) = t • u₀ by abel, hnorm_tu]
    have h1 : t0 ≤ ε / (2 * ‖u₀‖) := min_le_right _ _
    have h2 : t0 * ‖u₀‖ ≤ (ε / (2 * ‖u₀‖)) * ‖u₀‖ := mul_le_mul_of_nonneg_right h1 hu0_pos.le
    have h3 : (ε / (2 * ‖u₀‖)) * ‖u₀‖ = ε / 2 := by field_simp [hu0_pos.ne']
    linarith
  have hside : 0 < s * inner ℝ T.normal ((b + t • u₀ + v) - (b + v)) := by
    rw [show (b + t • u₀ + v) - (b + v) = t • u₀ by abel, inner_smul_right]
    dsimp only [t]; split_ifs with hpos
    · nlinarith
    · have hneg : s * inner ℝ T.normal u₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsn
      nlinarith
  have hbu : b + t • u₀ ∈ B.body :=
    B.faces_subset F hF (F.relint_subset (hopen (b + t • u₀) hbu_plane hdist_δ))
  exact Set.disjoint_left.mp (hfree i) ⟨b + t • u₀, hbu, rfl⟩
    (hhalf (b + t • u₀ + v) hdist_ε hside)

private lemma mem_frontier_of_mem_body_obs_frontier {B : ConvexPolyhedralRobot}
    {scene : ObstacleScene} {v : Point3} (hfree : IsFreePlacement B.body scene v)
    {i : Fin scene.numObstacles} {b : Point3} (hb : b ∈ B.body)
    (hq : b + v ∈ frontier (scene.obstacles i).body) : b ∈ frontier B.body := by
  rw [frontier, B.isCompact.isClosed.closure_eq]
  refine ⟨hb, fun hbint => ?_⟩
  rcases Metric.isOpen_iff.mp isOpen_interior b hbint with ⟨ε, hε, hball⟩
  have hcl : b + v ∈ closure (interior (scene.obstacles i).body) := by
    rw [(scene.obstacles i).isRegularClosed]
    exact (scene.obstacles i).isCompact.isClosed.frontier_subset hq
  rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨y, hyint, hydist⟩
  have hyb : y - v ∈ B.body := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [dist_comm, dist_eq_norm] at hydist
    simpa [sub_sub, add_comm] using hydist))
  exact Set.disjoint_left.mp (hfree i) ⟨y - v, hyb, sub_add_cancel y v⟩ hyint

public theorem card_components_open_diff_finite_Ioo {a b : ℝ} {F V : Set ℝ}
    (hF : IsClosed F) (hV : V.Finite) (hUopen : IsOpen ((F ∩ Ioo a b) \ V)) :
    let U := (F ∩ Ioo a b) \ V
    ({C : Set ℝ | ∃ x ∈ U, C = connectedComponentIn U x}).Finite ∧
    ({C : Set ℝ | ∃ x ∈ U, C = connectedComponentIn U x}).ncard ≤ 1 + (V ∩ Ioo a b).ncard := by
  classical
  intro U
  let Comps : Set (Set ℝ) := {C | ∃ x ∈ U, C = connectedComponentIn U x}
  let Targets : Set ℝ := insert a (V ∩ Ioo a b)
  have hTfin : Targets.Finite := (hV.inter_of_left _).insert a
  have hTcard : Targets.ncard ≤ 1 + (V ∩ Ioo a b).ncard := by
    dsimp only [Targets]
    have h := Set.ncard_insert_le a (V ∩ Ioo a b); omega
  have hComp_open : ∀ C ∈ Comps, IsOpen C := by
    rintro C ⟨x, _, rfl⟩
    exact hUopen.connectedComponentIn
  have hComp_bddBelow : ∀ C ∈ Comps, BddBelow C := by
    rintro C ⟨x, _, rfl⟩
    exact ⟨a, fun y hy => (connectedComponentIn_subset U x hy).1.2.1.le⟩
  have hComp_Ioo : ∀ C ∈ Comps, ∃ r : ℝ, sInf C < r ∧ Ioo (sInf C) r ⊆ C := by
    intro C hC
    rcases hC with ⟨x, hx, rfl⟩
    have hne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hbdd : BddBelow (connectedComponentIn U x) := hComp_bddBelow _ ⟨x, hx, rfl⟩
    set α := sInf (connectedComponentIn U x)
    have hα_lt_x : α < x := by
      rcases Metric.isOpen_iff.mp (hComp_open _ ⟨x, hx, rfl⟩) x (mem_connectedComponentIn hx)
        with ⟨δ, hδ, hball⟩
      have hm : x - δ / 2 ∈ connectedComponentIn U x := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
      have := csInf_le hbdd hm; linarith
    refine ⟨x, hα_lt_x, fun y hy => ?_⟩
    rcases exists_lt_of_csInf_lt hne hy.1 with ⟨z, hzC, hzy⟩
    exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
      hzC (mem_connectedComponentIn hx) ⟨hzy.le, hy.2.le⟩
  have hmaps : MapsTo sInf Comps Targets := by
    intro C hC
    rcases hC with ⟨x, hx, rfl⟩
    set α := sInf (connectedComponentIn U x)
    have hne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hbdd : BddBelow (connectedComponentIn U x) := hComp_bddBelow _ ⟨x, hx, rfl⟩
    have ha_le : a ≤ α := le_csInf hne fun y hy => (connectedComponentIn_subset U x hy).1.2.1.le
    by_cases hαa : α = a
    · exact hαa ▸ Set.mem_insert a _
    · right
      have ha_lt : a < α := lt_of_le_of_ne ha_le (Ne.symm hαa)
      have hα_lt_b : α < b := lt_of_le_of_lt (csInf_le hbdd (mem_connectedComponentIn hx)) hx.1.2.2
      have hα_cl : α ∈ closure (connectedComponentIn U x) := csInf_mem_closure hne hbdd
      have hαF : α ∈ F :=
        hF.closure_subset_iff.mpr ((connectedComponentIn_subset U x).trans fun _ h => h.1.1) hα_cl
      have hα_notU : α ∉ U := by
        intro hαU
        rcases Metric.isOpen_iff.mp hUopen α hαU with ⟨δ, hδ, hball⟩
        have hI_sub : Ioo (α - δ) (α + δ) ⊆ U := fun y hy => hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
        rcases exists_lt_of_csInf_lt hne (show α < α + δ by linarith) with ⟨z, hzC, hzlt⟩
        have hz_in : z ∈ Ioo (α - δ) (α + δ) := ⟨by linarith [csInf_le hbdd hzC], hzlt⟩
        have hconn : IsPreconnected (Ioo (α - δ) (α + δ) ∪ connectedComponentIn U x) :=
          isPreconnected_Ioo.union' ⟨z, hz_in, hzC⟩ isPreconnected_connectedComponentIn
        have hsub : Ioo (α - δ) (α + δ) ∪ connectedComponentIn U x ⊆ U :=
          Set.union_subset hI_sub (connectedComponentIn_subset U x)
        have hmax := hconn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hx)) hsub
        have hbad : α - δ / 2 ∈ connectedComponentIn U x :=
          hmax (Or.inl ⟨by linarith, by linarith⟩)
        have := csInf_le hbdd hbad; linarith
      have hαV : α ∈ V := by
        by_contra hnotV
        exact hα_notU ⟨⟨hαF, ha_lt, hα_lt_b⟩, hnotV⟩
      exact ⟨hαV, ha_lt, hα_lt_b⟩
  have hinj : InjOn sInf Comps := by
    intro C₁ hC₁ C₂ hC₂ heq
    rcases hComp_Ioo C₁ hC₁ with ⟨r₁, hr₁, hI₁⟩
    rcases hComp_Ioo C₂ hC₂ with ⟨r₂, hr₂, hI₂⟩
    rw [heq] at hr₁ hI₁
    let m : ℝ := (sInf C₂ + min r₁ r₂) / 2
    have hmin_gt : sInf C₂ < min r₁ r₂ := lt_min hr₁ hr₂
    have hm1 : m ∈ C₁ := hI₁ ⟨by dsimp only [m]; linarith,
      by dsimp only [m]; linarith [min_le_left r₁ r₂]⟩
    have hm2 : m ∈ C₂ := hI₂ ⟨by dsimp only [m]; linarith,
      by dsimp only [m]; linarith [min_le_right r₁ r₂]⟩
    rcases hC₁ with ⟨x₁, _, rfl⟩
    rcases hC₂ with ⟨x₂, _, rfl⟩
    rw [connectedComponentIn_eq hm1, connectedComponentIn_eq hm2]
  have hCfin : Comps.Finite := (hTfin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
  refine ⟨hCfin, ?_⟩
  have hle : Comps.ncard ≤ Targets.ncard := by
    rw [Set.ncard_eq_toFinset_card Comps hCfin, Set.ncard_eq_toFinset_card Targets hTfin]
    exact Finset.card_le_card_of_injOn sInf
      (fun C hC => Finset.mem_coe.mpr (hTfin.mem_toFinset.mpr
        (hmaps (hCfin.mem_toFinset.mp (Finset.mem_coe.mp hC)))))
      (fun C₁ hC₁ C₂ hC₂ h => hinj (hCfin.mem_toFinset.mp (Finset.mem_coe.mp hC₁))
        (hCfin.mem_toFinset.mp (Finset.mem_coe.mp hC₂)) h)
  exact hle.trans hTcard

public theorem isPreconnected_open_convex_diff_finite_plane {n : Point3} (hn : n ≠ 0) {c : ℝ}
    {U V : Set Point3} (hUplane : ∀ x ∈ U, inner ℝ n x = c) (hUcvx : Convex ℝ U)
    (hUopen : ∀ x ∈ U, ∃ ε > 0, ∀ y : Point3, inner ℝ n y = c → ‖y - x‖ < ε → y ∈ U)
    (hVfin : V.Finite) : IsPreconnected (U \ V) := by
  by_cases hne : (U \ V).Nonempty
  · suffices h : IsPathConnected (U \ V) from h.isConnected.isPreconnected
    rcases hne with ⟨x₀, hx₀⟩
    refine ⟨x₀, hx₀, fun y hy => ?_⟩
    by_cases hxy : x₀ = y
    · subst hxy; exact JoinedIn.refl hx₀
    · have hdx_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hdx_orth : inner ℝ n (y - x₀) = 0 := by
        rw [inner_sub_right, hUplane y hy.1, hUplane x₀ hx₀.1, sub_self]
      rcases exists_orth_in_plane hn (y - x₀) hdx_orth with ⟨w, hw0, hwn, hwv⟩
      let m : Point3 := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y
      have hmU : m ∈ U := hUcvx hx₀.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
      rcases hUopen m hmU with ⟨ε, hε, hball⟩
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let R : ℝ := ε / (2 * ‖w‖)
      have hRpos : 0 < R := by positivity
      let p : ℝ → Point3 := fun t => m + t • w
      have hpU : ∀ t ∈ Ioo 0 R, p t ∈ U := fun t ht => by
        refine hball (p t) ?_ ?_
        · rw [show p t = m + t • w from rfl, inner_add_right, hUplane m hmU,
            inner_smul_right, hwn, mul_zero, add_zero]
        · rw [show p t - m = t • w by simp only [p]; abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht.1]
          have h1 : t * ‖w‖ < R * ‖w‖ := mul_lt_mul_of_pos_right ht.2 hwpos
          have h2 : R * ‖w‖ = ε / 2 := by dsimp only [R]; field_simp [hwpos.ne']
          linarith
      have hcoord : ∀ (q : Point3) (a b : ℝ),
          q - x₀ = a • (y - x₀) + b • w →
          a = inner ℝ (y - x₀) (q - x₀) / ‖y - x₀‖ ^ 2 ∧ b = inner ℝ w (q - x₀) / ‖w‖ ^ 2 := by
        intro q a b hq
        have hd2 : ‖y - x₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hdx_ne)).ne'
        have hw2 : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos hwpos).ne'
        constructor
        · have h1 := congrArg (inner ℝ (y - x₀)) hq
          rw [inner_add_right, inner_smul_right, inner_smul_right, hwv, mul_zero, add_zero,
            real_inner_self_eq_norm_sq] at h1
          exact (eq_div_iff hd2).mpr (by linarith)
        · have h2 := congrArg (inner ℝ w) hq
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm (y - x₀) w,
            hwv, mul_zero, zero_add, real_inner_self_eq_norm_sq] at h2
          exact (eq_div_iff hw2).mpr (by linarith)
      have hbad_sub : ∀ q ∈ V,
          ({t ∈ Ioo 0 R | q ∈ segment ℝ x₀ (p t) ∪ segment ℝ (p t) y}).Subsingleton := by
        intro q hq t₁ ht₁ t₂ ht₂
        have hq_not : q ≠ x₀ ∧ q ≠ y := ⟨fun h => hx₀.2 (h ▸ hq), fun h => hy.2 (h ▸ hq)⟩
        let α := inner ℝ (y - x₀) (q - x₀) / ‖y - x₀‖ ^ 2
        let β := inner ℝ w (q - x₀) / ‖w‖ ^ 2
        have ht_eq : ∀ t, q ∈ segment ℝ x₀ (p t) ∪ segment ℝ (p t) y →
            t = β / (2 * min α (1 - α)) := by
          intro t hmem
          rcases hmem with h1 | h2
          · rw [segment_eq_image'] at h1
            rcases h1 with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
            have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h =>
              hq_not.1 (by rw [← hθeq, ← h]; simp)
            have hqsub : q - x₀ = (θ / 2) • (y - x₀) + (θ * t) • w := by
              rw [← hθeq]; dsimp only [p, m]; module
            rcases hcoord q (θ / 2) (θ * t) hqsub with ⟨hα, hβ⟩
            have hα' : α = θ / 2 := hα.symm
            have hmin : min α (1 - α) = θ / 2 := by rw [hα']; exact min_eq_left (by linarith)
            rw [hmin, show 2 * (θ / 2) = θ by ring, show β = θ * t from hβ.symm,
              mul_div_cancel_left₀ t hθpos.ne']
          · rw [segment_eq_image'] at h2
            rcases h2 with ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩
            have hθlt : θ < 1 := lt_of_le_of_ne hθ1 fun h =>
              hq_not.2 (by rw [← hθeq, h]; simp)
            have hqsub : q - x₀ = ((1 + θ) / 2) • (y - x₀) + ((1 - θ) * t) • w := by
              rw [← hθeq]; dsimp only [p, m]; module
            rcases hcoord q ((1 + θ) / 2) ((1 - θ) * t) hqsub with ⟨hα, hβ⟩
            have hα' : α = (1 + θ) / 2 := hα.symm
            have hmin : min α (1 - α) = (1 - θ) / 2 := by
              rw [hα', min_eq_right (by linarith)]; ring
            rw [hmin, show 2 * ((1 - θ) / 2) = 1 - θ by ring,
              show β = (1 - θ) * t from hβ.symm, mul_div_cancel_left₀ t (by linarith)]
        exact (ht_eq t₁ ht₁.2).trans (ht_eq t₂ ht₂.2).symm
      let Bad : Set ℝ := ⋃ q ∈ V, {t ∈ Ioo 0 R | q ∈ segment ℝ x₀ (p t) ∪ segment ℝ (p t) y}
      have hBad_fin : Bad.Finite := hVfin.biUnion fun q hq => (hbad_sub q hq).finite
      have hGood_ne : (Ioo 0 R \ Bad).Nonempty :=
        ((Set.Ioo_infinite hRpos).sdiff hBad_fin).nonempty
      rcases hGood_ne with ⟨t, htI, htNotBad⟩
      have hseg1 : segment ℝ x₀ (p t) ⊆ U \ V := fun z hz =>
        ⟨hUcvx.segment_subset hx₀.1 (hpU t htI) hz, fun hzV =>
          htNotBad (Set.mem_biUnion hzV ⟨htI, Or.inl hz⟩)⟩
      have hseg2 : segment ℝ (p t) y ⊆ U \ V := fun z hz =>
        ⟨hUcvx.segment_subset (hpU t htI) hy.1 hz, fun hzV =>
          htNotBad (Set.mem_biUnion hzV ⟨htI, Or.inr hz⟩)⟩
      have hpt_in : p t ∈ U \ V := hseg1 (right_mem_segment ℝ x₀ (p t))
      have hj1 : JoinedIn (U \ V) x₀ (p t) :=
        ((convex_segment x₀ (p t)).isPathConnected ⟨x₀, left_mem_segment ℝ _ _⟩).joinedIn
          x₀ (left_mem_segment ℝ _ _) (p t) (right_mem_segment ℝ _ _) |>.mono hseg1
      have hj2 : JoinedIn (U \ V) (p t) y :=
        ((convex_segment (p t) y).isPathConnected ⟨p t, left_mem_segment ℝ _ _⟩).joinedIn
          (p t) (left_mem_segment ℝ _ _) y (right_mem_segment ℝ _ _) |>.mono hseg2
      exact hj1.trans hj2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

public theorem isOpen_in_plane_halfDisk {n n' : Point3} {c c' : ℝ}
    {z : Point3} (hz : inner ℝ n z = c) (hz' : inner ℝ n' z = c')
    (hnc : cross3 n n' ≠ 0) {r : ℝ} (hr : 0 < r) (side : Bool) :
    let H : Set Point3 :=
      {w | inner ℝ n w = c ∧ ‖w - z‖ < r ∧
        if side then c' < inner ℝ n' w else inner ℝ n' w < c'}
    H.Nonempty ∧ IsPreconnected H := by
  intro H
  have hcvx : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.1, hy.1]
      linear_combination c * hab
    · have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
        have := congrArg (· • z) hab; rw [one_smul, add_smul] at this
        calc a • x + b • y - z = a • x + b • y - (a • z + b • z) := by rw [this]
          _ = a • (x - z) + b • (y - z) := by module
      rw [hsub]
      calc ‖a • (x - z) + b • (y - z)‖ ≤ ‖a • (x - z)‖ + ‖b • (y - z)‖ := norm_add_le _ _
        _ = a * ‖x - z‖ + b * ‖y - z‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * r + b * r := by
            by_cases ha0 : a = 0
            · subst ha0; have hb1 : b = 1 := by linarith
              subst hb1; linarith [hy.2.1]
            · nlinarith [hx.2.1, hy.2.1, lt_of_le_of_ne ha (Ne.symm ha0)]
        _ = r := by linear_combination r * hab
    · have hlin : inner ℝ n' (a • x + b • y) = a * inner ℝ n' x + b * inner ℝ n' y := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hcr : a * c' + b * c' = c' := by linear_combination c' * hab
      cases side
      · have hx2 : inner ℝ n' x < c' := by simpa [H] using hx.2.2
        have hy2 : inner ℝ n' y < c' := by simpa [H] using hy.2.2
        simp only [Bool.false_eq_true, ↓reduceIte, hlin]
        by_cases ha0 : a = 0
        · rw [ha0, show b = 1 by linarith]; linarith
        · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
      · have hx2 : c' < inner ℝ n' x := by simpa [H] using hx.2.2
        have hy2 : c' < inner ℝ n' y := by simpa [H] using hy.2.2
        simp only [↓reduceIte, hlin]
        by_cases ha0 : a = 0
        · rw [ha0, show b = 1 by linarith]; linarith
        · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
  let d : Point3 := cross3 (cross3 n n') n
  have hdn : inner ℝ n d = 0 := by rw [real_inner_comm]; exact inner_cross3_right _ _
  have hdn' : inner ℝ n' d = ‖cross3 n n'‖ ^ 2 := by
    have h1 : inner ℝ n' d = inner ℝ (cross3 n n') (cross3 n n') := by
      simp only [d, inner_point3, cross3_zero, cross3_one, cross3_two
        ]; ring
    rw [h1, real_inner_self_eq_norm_sq]
  have hd_pos : 0 < inner ℝ n' d := by rw [hdn']; exact sq_pos_of_pos (norm_pos_iff.mpr hnc)
  have hd_ne : d ≠ 0 := fun h => hd_pos.ne' (by rw [h, inner_zero_right])
  have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let s : ℝ := if side then r / (2 * ‖d‖) else -(r / (2 * ‖d‖))
  refine ⟨⟨z + s • d, ?_, ?_, ?_⟩, hcvx.isPreconnected⟩
  · rw [inner_add_right, hz, inner_smul_right, hdn, mul_zero, add_zero]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |s| = r / (2 * ‖d‖) := by
      dsimp only [s]; split_ifs <;> simp [abs_of_pos (show 0 < r / (2 * ‖d‖) by positivity)]
    rw [habs]
    have : r / (2 * ‖d‖) * ‖d‖ = r / 2 := by field_simp [hdnorm.ne']
    linarith
  · rw [inner_add_right, hz', inner_smul_right]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, s]
      have : 0 < r / (2 * ‖d‖) := by positivity
      nlinarith
    · simp only [↓reduceIte, s]
      have : 0 < r / (2 * ‖d‖) := by positivity
      nlinarith

public section

/-- Standing general position `InGeneralPosition B scene` implies `PolyhedralTripleGeneralPosition`
for Corollary 8 (`main.tex:273–279`). -/
theorem inGeneralPosition_implies_polyhedralTripleGP {B : ConvexPolyhedralRobot}
    {scene : ObstacleScene} (hgp : InGeneralPosition B scene) :
    PolyhedralTripleGeneralPosition B scene := by
  intro p₀ p₁ p₂ hp₀ hp₁ hp₂ h01 h02 h12
  have h3 := hgp.three_vertex_plane_gp p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
  exact
    { face_not_parallel_edge := fun T hT =>
        ⟨hgp.chord_not_parallel_face p₀ hp₀ p₁ hp₁ h01 T hT,
         hgp.chord_not_parallel_face p₀ hp₀ p₂ hp₂ h02 T hT,
         hgp.chord_not_parallel_face p₁ hp₁ p₂ hp₂ h12 T hT⟩
      face_not_parallel_plane := h3.1
      distinct_face_slices_nonparallel := h3.2.1
      face_verts_distinct_height := h3.2.2
      three_vertex_unique := fun T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12 =>
        hgp.three_vertex_unique p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12 T₀ hT₀ T₁ hT₁ T₂ hT₂
          hT01 hT02 hT12 }

/-- Corollary 8 under `InGeneralPosition`: triple vertex contacts of any convex polyhedral robot
`B` are `O_B(n²)`. -/
theorem card_tripleVertexContactPlacements_of_inGeneralPosition (B : ConvexPolyhedralRobot)
    (scene : ObstacleScene) (cE cF : ℕ) (hlin : scene.HasLinearFeatureComplexity cE cF)
    (hgp : InGeneralPosition B scene) :
    (TripleVertexContactPlacements B scene).Finite ∧
    (TripleVertexContactPlacements B scene).ncard ≤
      4000 * B.vertices.card ^ 3 * cF ^ 2 * scene.vertexCount ^ 2 :=
  card_convexPolyhedron_triple_vertex_contacts B scene cE cF hlin
    (inGeneralPosition_implies_polyhedralTripleGP hgp)

/-- The free space `freeSpace B.body scene` is closed in `Point3`. -/
theorem isClosed_freeSpace (B : Set Point3) (scene : ObstacleScene) :
    IsClosed (freeSpace B scene) := by
  rw [← isOpen_compl_iff]
  have hEq : (freeSpace B scene)ᶜ =
      ⋃ (i : Fin scene.numObstacles), ⋃ b ∈ B,
        (fun v : Point3 => b + v) ⁻¹' interior (scene.obstacles i).body := by
    ext v
    simp only [Set.mem_compl_iff, mem_freeSpace_iff, isFreePlacement_iff,       Set.disjoint_left,
      Set.mem_image, not_forall, not_not, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨i, x, ⟨b, hb, rfl⟩, hx⟩
      exact ⟨i, b, hb, hx⟩
    · rintro ⟨i, b, hb, hx⟩
      exact ⟨i, b + v, ⟨b, hb, rfl⟩, hx⟩
  rw [hEq]
  exact isOpen_iUnion fun i => isOpen_biUnion fun b _ =>
    isOpen_interior.preimage (continuous_const.add continuous_id)

/-- Normal vector to the supporting contact plane of a generic contact specification `O`. -/
@[expose] noncomputable def contactNormal {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) : Point3 :=
  match O with
  | .vertex _ _ T _ => T.normal
  | .edge eB _ eC _ => cross3 eC.dir eB.dir
  | .face F _ _ _ => F.normal

/-- Right-hand side offset of the supporting contact plane `⟪contactNormal O, v⟫ = contactOffset O`.
-/
@[expose] noncomputable def contactOffset {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) : ℝ :=
  match O with
  | .vertex p _ T _ => inner ℝ T.normal (T.a - p)
  | .edge eB _ eC _ => inner ℝ (cross3 eC.dir eB.dir) (eC.a - eB.a)
  | .face F _ q _ => inner ℝ F.normal (q - F.origin)

/-- Direction vector of the 1D supporting line of a singly-degenerate contact specification `D`. -/
@[expose] def singlyDegDir {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) : Point3 :=
  match D with
  | .vertexEdge _ _ eC _ => eC.dir
  | .edgeVertex eB _ _ _ => eB.dir

@[simp] theorem singlyDegDir_vertexEdge {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {p : Point3} {hp : p ∈ B.vertices} {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges} :
    singlyDegDir (.vertexEdge p hp eC heC) = eC.dir := rfl

@[simp] theorem singlyDegDir_edgeVertex {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {eB : RobotEdge} {heB : eB ∈ B.edges} {q : Point3} {hq : q ∈ scene.allVertices} :
    singlyDegDir (.edgeVertex eB heB q hq) = eB.dir := rfl

theorem contactNormal_ne_zero {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (O : GenericContactSpec B scene) :
    contactNormal O ≠ 0 := by
  cases O with
  | vertex _ _ T _ => exact T.normal_ne_zero
  | edge eB heB eC heC => exact hgp.edge_not_parallel_robotEdge eC heC eB heB
  | face F _ _ _ => exact F.hnormal

theorem realizesClosedContact_mem_plane {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {O : GenericContactSpec B scene} {v : Point3} (h : RealizesClosedContact O v) :
    inner ℝ (contactNormal O) v = contactOffset O := by
  cases O with
  | vertex p _ T _ =>
      have hpl : inner ℝ T.normal ((p + v) - T.a) = 0 := T.toSet_subset_plane h
      have hsub : (p + v) - T.a = v - (T.a - p) := by abel
      rw [hsub, inner_sub_right] at hpl
      exact sub_eq_zero.mp hpl
  | edge eB _ eC _ =>
      rcases h with ⟨x, ⟨b, hb, hbv⟩, hxC⟩
      rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hb
      rw [ObstacleEdge.toSet_eq_segment, segment_eq_image'] at hxC
      rcases hb with ⟨tB, _, rfl⟩
      rcases hxC with ⟨tC, _, hxCeq⟩
      have hv : v - (eC.a - eB.a) = tC • eC.dir - tB • eB.dir := by
        have h1 : eB.a + tB • eB.dir + v = eC.a + tC • eC.dir := hbv.trans hxCeq.symm
        change v - (eC.a - eB.a) = tC • (eC.b - eC.a) - tB • (eB.b - eB.a)
        have h2 : eB.a + tB • (eB.b - eB.a) + v = eC.a + tC • (eC.b - eC.a) := h1
        rw [← sub_eq_zero] at h2 ⊢
        convert h2 using 1; module
      have h0 : inner ℝ (cross3 eC.dir eB.dir) (v - (eC.a - eB.a)) = 0 := by
        rw [hv, inner_sub_right, inner_smul_right, inner_smul_right, inner_cross3_left,
          inner_cross3_right]; ring
      rw [inner_sub_right] at h0
      exact sub_eq_zero.mp h0
  | face F _ q _ =>
      rcases h with ⟨f, hf, hfv⟩
      have hpl : inner ℝ F.normal (f - F.origin) = 0 := F.subset_plane f hf
      have hsub : v - (q - F.origin) = -(f - F.origin) := by
        have : f + v = q := hfv
        rw [← this]; abel
      have h0 : inner ℝ F.normal (v - (q - F.origin)) = 0 := by
        rw [hsub, inner_neg_right, hpl, neg_zero]
      rw [inner_sub_right] at h0
      exact sub_eq_zero.mp h0

theorem contactNormals_nonparallel {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (hfaces_ne : B.faces.Nonempty)
    (hpar_faces : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces, F₁ ≠ F₂ → AreParallel3 F₁.normal F₂.normal →
      Disjoint F₁.toSet F₂.toSet)
    {O₁ O₂ : GenericContactSpec B scene} (hne : O₁ ≠ O₂) {v : Point3}
    (h₁ : RealizesClosedContact O₁ v) (h₂ : RealizesClosedContact O₂ v) :
    cross3 (contactNormal O₁) (contactNormal O₂) ≠ 0 := by
  have symm_ne : ∀ a b : Point3, cross3 a b ≠ 0 → cross3 b a ≠ 0 := fun a b h h0 =>
    h (by rw [cross3_anticomm, h0, neg_zero])
  cases O₁ with
  | vertex p₁ hp₁ T₁ hT₁ =>
    cases O₂ with
    | vertex p₂ hp₂ T₂ hT₂ =>
      by_cases hTeq : T₁ = T₂
      · subst hTeq
        have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
        exfalso
        have h1 := realizesClosedContact_mem_plane h₁
        have h2 := realizesClosedContact_mem_plane h₂
        simp only [contactNormal, contactOffset] at h1 h2
        have hdiff : inner ℝ T₁.normal (p₂ - p₁) = 0 := by
          have : p₂ - p₁ = (T₁.a - p₁) - (T₁.a - p₂) := by abel
          rw [this, inner_sub_right]; linarith
        exact hgp.chord_not_parallel_face p₁ hp₁ p₂ hp₂ hpne T₁ hT₁ hdiff
      · rcases hfaces_ne with ⟨F, hF⟩
        intro h0; simp only [contactNormal] at h0
        have hd := hgp.distinct_face_slices_nonparallel F hF T₁ hT₁ T₂ hT₂ hTeq
        rw [det3_eq_inner, h0, inner_zero_left] at hd; exact hd rfl
    | edge eB heB eC heC =>
      intro h0
      have horth : inner ℝ (cross3 eC.dir eB.dir) eB.dir = 0 := inner_cross3_right _ _
      exact hgp.face_not_parallel_robotEdge T₁ hT₁ eB heB
        (inner_eq_zero_of_cross3_eq_zero (hgp.edge_not_parallel_robotEdge eC heC eB heB) h0 horth)
    | face F hF q hq => exact hgp.face_not_parallel_robotFace T₁ hT₁ F hF
  | edge eB₁ heB₁ eC₁ heC₁ =>
    cases O₂ with
    | vertex p₂ hp₂ T₂ hT₂ =>
      apply symm_ne
      intro h0
      have horth : inner ℝ (cross3 eC₁.dir eB₁.dir) eB₁.dir = 0 := inner_cross3_right _ _
      exact hgp.face_not_parallel_robotEdge T₂ hT₂ eB₁ heB₁
        (inner_eq_zero_of_cross3_eq_zero (hgp.edge_not_parallel_robotEdge eC₁ heC₁ eB₁ heB₁)
          h0 horth)
    | edge eB₂ heB₂ eC₂ heC₂ =>
      by_cases hpar : AreParallel3 eB₁.dir eB₂.dir
      · have hsmul : eB₂.dir = (inner ℝ eB₂.dir eB₁.dir / ‖eB₁.dir‖ ^ 2) • eB₁.dir :=
          eq_smul_of_cross3_eq_zero eB₁.dir_ne_zero (by rw [cross3_anticomm, hpar, neg_zero])
        set c := inner ℝ eB₂.dir eB₁.dir / ‖eB₁.dir‖ ^ 2
        have hc0 : c ≠ 0 := fun hc => eB₂.dir_ne_zero (by rw [hsmul, hc, zero_smul])
        by_cases hCeq : eC₁ = eC₂
        · subst hCeq
          have hBne : eB₁ ≠ eB₂ := fun h => hne (by subst h; rfl)
          exfalso
          rcases h₁ with ⟨x₁, ⟨b₁, hb₁, hbv₁⟩, hxC₁⟩
          rcases h₂ with ⟨x₂, ⟨b₂, hb₂, hbv₂⟩, hxC₂⟩
          rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hb₁ hb₂
          rw [ObstacleEdge.toSet_eq_segment, segment_eq_image'] at hxC₁ hxC₂
          rcases hb₁ with ⟨t₁, _, rfl⟩; rcases hb₂ with ⟨t₂, _, rfl⟩
          rcases hxC₁ with ⟨s₁, _, hx₁⟩; rcases hxC₂ with ⟨s₂, _, hx₂⟩
          have hsub : eB₂.a - eB₁.a = (t₁ - t₂ * c) • eB₁.dir + (s₂ - s₁) • eC₁.dir := by
            have he1 : eB₁.a + t₁ • eB₁.dir + v = eC₁.a + s₁ • eC₁.dir := hbv₁.trans hx₁.symm
            have he2 : eB₂.a + t₂ • eB₂.dir + v = eC₁.a + s₂ • eC₁.dir := hbv₂.trans hx₂.symm
            rw [hsmul, smul_smul] at he2
            have hdiff : (eB₂.a + (t₂ * c) • eB₁.dir + v) - (eB₁.a + t₁ • eB₁.dir + v) =
                (eC₁.a + s₂ • eC₁.dir) - (eC₁.a + s₁ • eC₁.dir) := by rw [he1, he2]
            have h3 : (eB₂.a - eB₁.a) + (t₂ * c - t₁) • eB₁.dir = (s₂ - s₁) • eC₁.dir := by
              convert hdiff using 1 <;> module
            rw [← sub_eq_zero] at h3 ⊢; convert h3 using 1; module
          have hdet0 : det3 (eB₂.a - eB₁.a) eB₁.dir eC₁.dir = 0 := by
            rw [hsub]
            simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact hgp.parallel_edges_not_same_obstacle_edge eB₁ heB₁ eB₂ heB₂ hBne hpar eC₁ heC₁ hdet0
        · intro h0; simp only [contactNormal] at h0
          have hcalc : cross3 (cross3 eC₁.dir eB₁.dir) (cross3 eC₂.dir eB₂.dir) =
              (c * det3 eC₁.dir eC₂.dir eB₁.dir) • eB₁.dir := by
            have hcr2 : cross3 eC₂.dir eB₂.dir = c • cross3 eC₂.dir eB₁.dir := by
              rw [hsmul]; apply point3_ext <;>
                simp only [cross3_zero, cross3_one, cross3_two,                   PiLp.smul_apply,
                  smul_eq_mul] <;> ring
            have hcr3 : cross3 (cross3 eC₁.dir eB₁.dir) (c • cross3 eC₂.dir eB₁.dir) =
                c • cross3 (cross3 eC₁.dir eB₁.dir) (cross3 eC₂.dir eB₁.dir) := by
              apply point3_ext <;>
                simp only [cross3_zero, cross3_one, cross3_two,                   PiLp.smul_apply,
                  smul_eq_mul] <;> ring
            rw [hcr2, hcr3, cross3_quad_same_right, smul_smul]
          rw [hcalc] at h0
          rcases smul_eq_zero.mp h0 with hm | hb0
          · rcases mul_eq_zero.mp hm with hc' | hd
            · exact hc0 hc'
            · exact hgp.edge_proj_nonparallel eB₁ heB₁ eC₁ heC₁ eC₂ heC₂ hCeq hd
          · exact eB₁.dir_ne_zero hb0
      · exact hgp.nonparallel_edges_contact_planes_nonparallel eB₁ heB₁ eB₂ heB₂ hpar
          eC₁ heC₁ eC₂ heC₂
    | face F hF q hq =>
      intro h0; simp only [contactNormal] at h0
      have horth : inner ℝ (cross3 eC₁.dir eB₁.dir) eC₁.dir = 0 := inner_cross3_left _ _
      exact hgp.edge_not_parallel_robotFace eC₁ heC₁ F hF
        (inner_eq_zero_of_cross3_eq_zero (hgp.edge_not_parallel_robotEdge eC₁ heC₁ eB₁ heB₁)
          (by rw [cross3_anticomm, h0, neg_zero]) horth)
  | face F₁ hF₁ q₁ hq₁ =>
    cases O₂ with
    | vertex p₂ hp₂ T₂ hT₂ =>
      exact symm_ne _ _ (hgp.face_not_parallel_robotFace T₂ hT₂ F₁ hF₁)
    | edge eB₂ heB₂ eC₂ heC₂ =>
      intro h0; simp only [contactNormal] at h0
      have horth : inner ℝ (cross3 eC₂.dir eB₂.dir) eC₂.dir = 0 := inner_cross3_left _ _
      exact hgp.edge_not_parallel_robotFace eC₂ heC₂ F₁ hF₁
        (inner_eq_zero_of_cross3_eq_zero (hgp.edge_not_parallel_robotEdge eC₂ heC₂ eB₂ heB₂)
          h0 horth)
    | face F₂ hF₂ q₂ hq₂ =>
      intro hpar; simp only [contactNormal] at hpar
      by_cases hqeq : q₁ = q₂
      · subst hqeq
        have hFne : F₁ ≠ F₂ := fun h => hne (by subst h; rfl)
        rcases h₁ with ⟨f₁, hf₁, hfv₁⟩
        rcases h₂ with ⟨f₂, hf₂, hfv₂⟩
        have hfeq : f₁ = f₂ := add_right_cancel (hfv₁.trans hfv₂.symm)
        exact Set.disjoint_left.mp (hpar_faces F₁ hF₁ F₂ hF₂ hFne hpar) hf₁ (hfeq ▸ hf₂)
      · have h1 := realizesClosedContact_mem_plane h₁
        have h2 := realizesClosedContact_mem_plane h₂
        simp only [contactNormal, contactOffset] at h1 h2
        have hsmul : F₂.normal = (inner ℝ F₂.normal F₁.normal / ‖F₁.normal‖ ^ 2) • F₁.normal :=
          eq_smul_of_cross3_eq_zero F₁.hnormal (by rw [cross3_anticomm, hpar, neg_zero])
        set c := inner ℝ F₂.normal F₁.normal / ‖F₁.normal‖ ^ 2
        have hc0 : c ≠ 0 := fun hc => F₂.hnormal (by rw [hsmul, hc, zero_smul])
        rw [hsmul, inner_smul_left, inner_smul_left] at h2
        have h2' : inner ℝ F₁.normal v = inner ℝ F₁.normal (q₂ - F₂.origin) :=
          mul_left_cancel₀ hc0 (by simpa using h2)
        exact hgp.distinct_verts_distinct_face_plane F₁ hF₁ F₂ hF₂ hpar q₁ hq₁ q₂ hq₂ hqeq
          (h1.symm.trans h2')

end

private lemma isCompact_segment3 (a b : Point3) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

public theorem isClosed_contactPatch {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) : IsClosed (contactPatch O) := by
  cases O with
  | vertex p _ T _ =>
      have hcomp : IsCompact T.toSet :=
        Set.Finite.isCompact_convexHull ℝ (by simp : ({T.a, T.b, T.c} : Set Point3).Finite)
      exact hcomp.isClosed.preimage (continuous_const.add continuous_id)
  | edge eB _ eC _ =>
      have hEq : contactPatch (.edge eB ‹_› eC ‹_›) =
          (fun x : Point3 × Point3 => x.2 - x.1) '' (eB.toSet ×ˢ eC.toSet) := by
        ext v; simp only [mem_contactPatch_iff,           realizesClosedContact_edge, Set.Nonempty,
          Set.mem_inter_iff,
          Set.mem_image, Set.mem_prod, Prod.exists]
        constructor
        · rintro ⟨x, ⟨b, hb, rfl⟩, hxC⟩; exact ⟨b, b + v, ⟨hb, hxC⟩, by abel⟩
        · rintro ⟨b, c, ⟨hb, hc⟩, rfl⟩; exact ⟨c, ⟨b, hb, by abel⟩, hc⟩
      rw [hEq]
      exact ((isCompact_segment3 eB.a eB.b).prod (isCompact_segment3 eC.a eC.b)).image
        (continuous_snd.sub continuous_fst) |>.isClosed
  | face F _ q _ =>
      have hEq : contactPatch (.face F ‹_› q ‹_›) = (fun v => q - v) ⁻¹' F.toSet := by
        ext v; simp only [mem_contactPatch_iff,           realizesClosedContact_face, Set.mem_image,
          Set.mem_preimage]
        exact ⟨fun ⟨f, hf, hfv⟩ => by rw [← hfv, add_sub_cancel_right]; exact hf,
          fun hq => ⟨q - v, hq, sub_add_cancel q v⟩⟩
      rw [hEq]
      exact F.isCompact.isClosed.preimage (continuous_const.sub continuous_id)

public theorem isClosed_singlyDegPatch {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) : IsClosed (singlyDegPatch D) := by
  cases D with
  | vertexEdge p _ eC _ =>
      exact (isCompact_segment3 eC.a eC.b).isClosed.preimage (continuous_const.add continuous_id)
  | edgeVertex eB _ q _ =>
      have hEq : singlyDegPatch (.edgeVertex eB ‹_› q ‹_›) = (fun v => q - v) ⁻¹' eB.toSet := by
        ext v; simp only [mem_singlyDegPatch_iff,           realizesClosedSinglyDeg_edgeVertex,
          Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨b, hb, hbv⟩ => by rw [← hbv, add_sub_cancel_right]; exact hb,
          fun hq => ⟨q - v, hq, sub_add_cancel q v⟩⟩
      rw [hEq]
      exact (isCompact_segment3 eB.a eB.b).isClosed.preimage (continuous_const.sub continuous_id)

public theorem realizesStrictContact_props {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (O : GenericContactSpec B scene) :
    let U := {v : Point3 | RealizesStrictContact O v}
    Convex ℝ U ∧
    (∃ R : ℝ, ∀ v ∈ U, ‖v‖ ≤ R) ∧
    (∀ v ∈ U, ∃ ε > 0, ∀ w : Point3,
      inner ℝ (contactNormal O) w = contactOffset O → ‖w - v‖ < ε → w ∈ U) := by
  intro U
  cases O with
  | vertex p _ T _ =>
      have hTcvx : Convex ℝ T.relint := by
        rintro _ ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hs₁, rfl⟩ _ ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, hs₂, rfl⟩
          a b ha hb hab
        refine ⟨a * u₁ + b * u₂, a * v₁ + b * v₂, a * w₁ + b * w₂, ?_, ?_, ?_,
          by linear_combination a * hs₁ + b * hs₂ + hab, by module⟩
        · by_cases ha0 : a = 0
          · rw [ha0, show b = 1 by linarith]; linarith
          · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
        · by_cases ha0 : a = 0
          · rw [ha0, show b = 1 by linarith]; linarith
          · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
        · by_cases ha0 : a = 0
          · rw [ha0, show b = 1 by linarith]; linarith
          · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0)]
      have hcvx : Convex ℝ U := fun x hx y hy a b ha hb hab => by
        change p + (a • x + b • y) ∈ T.relint
        have hEq : p + (a • x + b • y) = a • (p + x) + b • (p + y) := by
          have := congrArg (· • p) hab; rw [one_smul, add_smul] at this
          calc p + (a • x + b • y) = (a • p + b • p) + (a • x + b • y) := by rw [this]
            _ = a • (p + x) + b • (p + y) := by module
        rw [hEq]; exact hTcvx hx hy ha hb hab
      have hcomp : IsCompact T.toSet :=
        Set.Finite.isCompact_convexHull ℝ (by simp : ({T.a, T.b, T.c} : Set Point3).Finite)
      rcases hcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
      have hbdd : ∃ R' : ℝ, ∀ v ∈ U, ‖v‖ ≤ R' := ⟨R + ‖p‖, fun v hv => by
        have h1 : ‖p + v‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR (T.relint_subset_toSet hv)
        have h2 : ‖v‖ ≤ ‖p + v‖ + ‖p‖ := by
          calc ‖v‖ = ‖(p + v) - p‖ := by congr 1; abel
            _ ≤ ‖p + v‖ + ‖p‖ := norm_sub_le _ _
        linarith⟩
      have hopen : ∀ v ∈ U, ∃ ε > 0, ∀ w : Point3,
          inner ℝ T.normal w = inner ℝ T.normal (T.a - p) → ‖w - v‖ < ε → w ∈ U := by
        intro v hv
        rcases T.relint_open_in_plane hv with ⟨ε, hε, hball⟩
        refine ⟨ε, hε, fun w hw hdist => hball (p + w) ?_ ?_⟩
        · change inner ℝ T.normal ((p + w) - T.a) = 0
          rw [show (p + w) - T.a = w - (T.a - p) by abel, inner_sub_right, hw, sub_self]
        · rw [show (p + w) - (p + v) = w - v by abel]; exact hdist
      exact ⟨hcvx, hbdd, hopen⟩
  | edge eB heB eC heC =>
      have hcr : cross3 eC.dir eB.dir ≠ 0 := hgp.edge_not_parallel_robotEdge eC heC eB heB
      have hUeq : ∀ v : Point3, v ∈ U ↔ ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
          v = (eC.a - eB.a) + s • eC.dir - t • eB.dir := by
        intro v
        simp only [U, mem_ofPred_eq, realizesStrictContact_edge,
          Set.Nonempty, Set.mem_inter_iff,
          Set.mem_image, RobotEdge.openSet_eq_openSegment, ObstacleEdge.openSet_eq_openSegment,
            openSegment_eq_image']
        constructor
        · rintro ⟨x, ⟨_, ⟨t, ht, rfl⟩, hbv⟩, ⟨s, hs, hx⟩⟩
          refine ⟨s, hs, t, ht, ?_⟩
          have h1 : eB.a + t • eB.dir + v = eC.a + s • eC.dir := hbv.trans hx.symm
          rw [← sub_eq_zero] at h1 ⊢; convert h1 using 1; module
        · rintro ⟨s, hs, t, ht, rfl⟩
          refine ⟨eC.a + s • eC.dir, ⟨eB.a + t • eB.dir, ⟨t, ht, rfl⟩, ?_⟩, ⟨s, hs, rfl⟩⟩
          change eB.a + t • (eB.b - eB.a) + ((eC.a - eB.a) + s • (eC.b - eC.a) -
            t • (eB.b - eB.a)) = eC.a + s • (eC.b - eC.a)
          module
      have hcvx : Convex ℝ U := by
        intro x hx y hy a b ha hb hab
        rcases (hUeq x).mp hx with ⟨s₁, hs₁, t₁, ht₁, rfl⟩
        rcases (hUeq y).mp hy with ⟨s₂, hs₂, t₂, ht₂, rfl⟩
        rw [hUeq]
        refine ⟨a * s₁ + b * s₂, convex_Ioo 0 1 hs₁ hs₂ ha hb hab,
          a * t₁ + b * t₂, convex_Ioo 0 1 ht₁ ht₂ ha hb hab, ?_⟩
        have h1 := congrArg (· • (eC.a - eB.a)) hab; rw [one_smul, add_smul] at h1
        calc a • ((eC.a - eB.a) + s₁ • eC.dir - t₁ • eB.dir) +
              b • ((eC.a - eB.a) + s₂ • eC.dir - t₂ • eB.dir)
            = (a • (eC.a - eB.a) + b • (eC.a - eB.a)) +
              (a * s₁ + b * s₂) • eC.dir - (a * t₁ + b * t₂) • eB.dir := by module
          _ = (eC.a - eB.a) + (a * s₁ + b * s₂) • eC.dir - (a * t₁ + b * t₂) • eB.dir := by rw [h1]
      have hbdd : ∃ R : ℝ, ∀ v ∈ U, ‖v‖ ≤ R := ⟨‖eC.a - eB.a‖ + ‖eC.dir‖ + ‖eB.dir‖, fun v hv => by
        rcases (hUeq v).mp hv with ⟨s, hs, t, ht, rfl⟩
        calc ‖(eC.a - eB.a) + s • eC.dir - t • eB.dir‖
            ≤ ‖(eC.a - eB.a) + s • eC.dir‖ + ‖t • eB.dir‖ := norm_sub_le _ _
          _ ≤ ‖eC.a - eB.a‖ + ‖s • eC.dir‖ + ‖t • eB.dir‖ := by
              linarith [norm_add_le (eC.a - eB.a) (s • eC.dir)]
          _ = ‖eC.a - eB.a‖ + s * ‖eC.dir‖ + t * ‖eB.dir‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hs.1, abs_of_pos ht.1]
          _ ≤ ‖eC.a - eB.a‖ + ‖eC.dir‖ + ‖eB.dir‖ := by
              nlinarith [hs.2, ht.2, norm_nonneg eC.dir, norm_nonneg eB.dir]⟩
      have hopen : ∀ v ∈ U, ∃ ε > 0, ∀ w : Point3,
          inner ℝ (cross3 eC.dir eB.dir) w = inner ℝ (cross3 eC.dir eB.dir) (eC.a - eB.a) →
          ‖w - v‖ < ε → w ∈ U := by
        intro v hv
        rcases (hUeq v).mp hv with ⟨s, hs, t, ht, rfl⟩
        set n := cross3 eC.dir eB.dir
        have hdet_eq : det3 eC.dir eB.dir n = ‖n‖ ^ 2 := det3_self_cross3 eC.dir eB.dir
        have hdet : det3 eC.dir eB.dir n ≠ 0 := by
          rw [hdet_eq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hcr)).ne'
        let m : ℝ := min (min s (1 - s)) (min t (1 - t))
        have hm : 0 < m :=
          lt_min (lt_min hs.1 (by linarith [hs.2])) (lt_min ht.1 (by linarith [ht.2]))
        let M : ℝ := (‖cross3 eB.dir n‖ + ‖cross3 n eC.dir‖ + 1) / ‖n‖ ^ 2
        have hM : 0 < M := by have := norm_pos_iff.mpr hcr; positivity
        refine ⟨m / (2 * M), by positivity, fun w hw hdist => ?_⟩
        set δ := w - ((eC.a - eB.a) + s • eC.dir - t • eB.dir)
        have hδn : inner ℝ n δ = 0 := by
          have hvpl : inner ℝ n ((eC.a - eB.a) + s • eC.dir - t • eB.dir) =
              inner ℝ n (eC.a - eB.a) := by
            rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
              inner_cross3_left, inner_cross3_right]; ring
          rw [show δ = w - ((eC.a - eB.a) + s • eC.dir - t • eB.dir) from rfl,
            inner_sub_right, hw, hvpl, sub_self]
        have hcr_δ := cramer3_eq (r := δ) hdet
        have h3zero : det3 eC.dir eB.dir δ = 0 := hδn
        rw [h3zero, zero_div, zero_smul, add_zero] at hcr_δ
        set ds := det3 δ eB.dir n / det3 eC.dir eB.dir n
        set dt := det3 eC.dir δ n / det3 eC.dir eB.dir n
        have hds_le : |ds| ≤ M * ‖δ‖ := by
          have h1 : det3 δ eB.dir n = inner ℝ (cross3 eB.dir n) δ := by
            simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two]; ring
          rw [show |ds| = |inner ℝ (cross3 eB.dir n) δ| / ‖n‖ ^ 2 by
            rw [abs_div, hdet_eq, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hcr)), h1]]
          have hcs := abs_real_inner_le_norm (cross3 eB.dir n) δ
          have hnum : |inner ℝ (cross3 eB.dir n) δ| ≤
              (‖cross3 eB.dir n‖ + ‖cross3 n eC.dir‖ + 1) * ‖δ‖ := by
            nlinarith [norm_nonneg (cross3 n eC.dir), norm_nonneg δ]
          calc |inner ℝ (cross3 eB.dir n) δ| / ‖n‖ ^ 2
              ≤ ((‖cross3 eB.dir n‖ + ‖cross3 n eC.dir‖ + 1) * ‖δ‖) / ‖n‖ ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = M * ‖δ‖ := by dsimp only [M]; ring
        have hdt_le : |dt| ≤ M * ‖δ‖ := by
          have h1 : det3 eC.dir δ n = inner ℝ (cross3 n eC.dir) δ := by
            simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two]; ring
          rw [show |dt| = |inner ℝ (cross3 n eC.dir) δ| / ‖n‖ ^ 2 by
            rw [abs_div, hdet_eq, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hcr)), h1]]
          have hcs := abs_real_inner_le_norm (cross3 n eC.dir) δ
          have hnum : |inner ℝ (cross3 n eC.dir) δ| ≤
              (‖cross3 eB.dir n‖ + ‖cross3 n eC.dir‖ + 1) * ‖δ‖ := by
            nlinarith [norm_nonneg (cross3 eB.dir n), norm_nonneg δ]
          calc |inner ℝ (cross3 n eC.dir) δ| / ‖n‖ ^ 2
              ≤ ((‖cross3 eB.dir n‖ + ‖cross3 n eC.dir‖ + 1) * ‖δ‖) / ‖n‖ ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = M * ‖δ‖ := by dsimp only [M]; ring
        have hMδ : M * ‖δ‖ < m / 2 := by
          have h1 : M * ‖δ‖ < M * (m / (2 * M)) := mul_lt_mul_of_pos_left hdist hM
          have h2 : M * (m / (2 * M)) = m / 2 := by field_simp [hM.ne']
          linarith
        have hds_lt := abs_lt.mp (lt_of_le_of_lt hds_le hMδ)
        have hdt_lt := abs_lt.mp (lt_of_le_of_lt hdt_le hMδ)
        have hm1 : m ≤ s := (min_le_left _ _).trans (min_le_left _ _)
        have hm2 : m ≤ 1 - s := (min_le_left _ _).trans (min_le_right _ _)
        have hm3 : m ≤ t := (min_le_right _ _).trans (min_le_left _ _)
        have hm4 : m ≤ 1 - t := (min_le_right _ _).trans (min_le_right _ _)
        rw [hUeq]
        refine ⟨s + ds, ⟨by linarith, by linarith⟩, t - dt, ⟨by linarith, by linarith⟩, ?_⟩
        have hw_eq : w = ((eC.a - eB.a) + s • eC.dir - t • eB.dir) +
            (ds • eC.dir + dt • eB.dir) := by
          rw [hcr_δ]; simp only [δ]; abel
        rw [hw_eq]; module
      exact ⟨hcvx, hbdd, hopen⟩
  | face F _ q _ =>
      have hUeq : ∀ v : Point3, v ∈ U ↔ q - v ∈ F.relint := fun v => by
        simp only [U, mem_ofPred_eq,           realizesStrictContact_face, Set.mem_image]
        exact ⟨fun ⟨f, hf, hfv⟩ => by rw [← hfv, add_sub_cancel_right]; exact hf,
          fun hq => ⟨q - v, hq, sub_add_cancel q v⟩⟩
      have hcvx : Convex ℝ U := fun x hx y hy a b ha hb hab => by
        rw [hUeq] at hx hy ⊢
        have hEq : q - (a • x + b • y) = a • (q - x) + b • (q - y) := by
          have := congrArg (· • q) hab; rw [one_smul, add_smul] at this
          calc q - (a • x + b • y) = (a • q + b • q) - (a • x + b • y) := by rw [this]
            _ = a • (q - x) + b • (q - y) := by module
        rw [hEq]; exact F.convex_relint hx hy ha hb hab
      rcases F.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
      have hbdd : ∃ R' : ℝ, ∀ v ∈ U, ‖v‖ ≤ R' := ⟨R + ‖q‖, fun v hv => by
        have h1 : ‖q - v‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hR (F.relint_subset ((hUeq v).mp hv))
        have h2 : ‖v‖ ≤ ‖q‖ + ‖q - v‖ := by
          calc ‖v‖ = ‖q - (q - v)‖ := by congr 1; abel
            _ ≤ ‖q‖ + ‖q - v‖ := norm_sub_le _ _
        linarith⟩
      have hopen : ∀ v ∈ U, ∃ ε > 0, ∀ w : Point3,
          inner ℝ F.normal w = inner ℝ F.normal (q - F.origin) → ‖w - v‖ < ε → w ∈ U := by
        intro v hv
        rcases F.relint_open (q - v) ((hUeq v).mp hv) with ⟨ε, hε, hball⟩
        refine ⟨ε, hε, fun w hw hdist => (hUeq w).mpr (hball (q - w) ?_ ?_)⟩
        · rw [show (q - w) - F.origin = (q - F.origin) - w by abel, inner_sub_right, hw, sub_self]
        · rw [show (q - w) - (q - v) = -(w - v) by abel, norm_neg]; exact hdist
      exact ⟨hcvx, hbdd, hopen⟩

public theorem exists_contact_of_tendsto_nonFree {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) {v : Point3} (hfree : IsFreePlacement B.body scene v)
    {u : ℕ → Point3} (hu : Tendsto u atTop (nhds v))
    (hbad : ∀ n, ¬ IsFreePlacement B.body scene (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (((∃ D : DoublyDegenerateSpec B scene, RealizesDoublyDeg D v) ∧
       (∃ D₁ : SinglyDegenerateSpec B scene, RealizesClosedSinglyDeg D₁ v)) ∨
      (∃ D : SinglyDegenerateSpec B scene, RealizesStrictSinglyDeg D v ∧
        ¬ (∃ s : ℕ → ℝ, Tendsto s atTop (nhds 0) ∧ ∀ n, u (φ n) - v = s n • singlyDegDir D)) ∨
      (∃ O : GenericContactSpec B scene, RealizesStrictContact O v ∧
        ¬ (∀ n, inner ℝ (contactNormal O) (u (φ n) - v) = 0))) := by
  have hex : ∀ n, ∃ i : Fin scene.numObstacles,
      ∃ b ∈ B.body, b + u n ∈ interior (scene.obstacles i).body := by
    intro n
    have h := hbad n
    simp only [isFreePlacement_iff, Set.disjoint_left, Set.mem_image, not_forall, not_not] at h
    rcases h with ⟨i, _, ⟨b, hb, rfl⟩, hx⟩
    exact ⟨i, b, hb, hx⟩
  rcases tendsto_subseq_of_fintype hex with ⟨i, φ₁, hφ₁, hobs⟩
  choose bseq hbseq_mem hbseq_int using hobs
  rcases B.isCompact.tendsto_subseq hbseq_mem with ⟨b, hbB, φ₂, hφ₂, hb_tend⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have huφ : Tendsto (u ∘ φ) atTop (nhds v) := hu.comp hφ.tendsto_atTop
  have hbu_tend : Tendsto (fun n => bseq (φ₂ n) + u (φ n)) atTop (nhds (b + v)) :=
    hb_tend.add huφ
  have hq_cl : b + v ∈ (scene.obstacles i).body :=
    (scene.obstacles i).isCompact.isClosed.mem_of_tendsto hbu_tend
      (Eventually.of_forall fun n => interior_subset (hbseq_int (φ₂ n)))
  have hq_fr : b + v ∈ frontier (scene.obstacles i).body := by
    rw [frontier, (scene.obstacles i).isCompact.isClosed.closure_eq]
    exact ⟨hq_cl, fun hint => Set.disjoint_left.mp (hfree i) ⟨b, hbB, rfl⟩ hint⟩
  have hb_fr : b ∈ frontier B.body := mem_frontier_of_mem_body_obs_frontier hfree hbB hq_fr
  refine ⟨φ, hφ, ?_⟩
  -- Helper: extract large index `n` where sequences are within `r` of their limits.
  have hclose_b : ∀ r > 0, ∃ N, ∀ n ≥ N, ‖bseq (φ₂ n) - b‖ < r := fun r hr => by
    have h := Metric.tendsto_atTop.mp hb_tend r hr
    rcases h with ⟨N, hN⟩; exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hclose_q : ∀ r > 0, ∃ N, ∀ n ≥ N, ‖(bseq (φ₂ n) + u (φ n)) - (b + v)‖ < r := fun r hr => by
    have h := Metric.tendsto_atTop.mp hbu_tend r hr
    rcases h with ⟨N, hN⟩; exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  have hclose_u : ∀ r > 0, ∃ N, ∀ n ≥ N, ‖u (φ n) - v‖ < r := fun r hr => by
    have h := Metric.tendsto_atTop.mp huφ r hr
    rcases h with ⟨N, hN⟩; exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  -- Decompose `b ∈ frontier B.body` and `b + v ∈ frontier C.body`.
  rcases B.frontier_subset_features hb_fr with (hbV | hbE) | hbF
  · -- Case 1: `b ∈ B.vertices`.
    have hbV' : b ∈ B.vertices := hbV
    rcases mem_obs_frontier_decomp (scene.obstacles i) hq_fr with
      ⟨T, hT, hqT⟩ | ⟨eC, heC, hqeC⟩ | ⟨hqV, eC, heC, hqeC⟩
    · -- `(vertex b, open face T)`: strict generic vertex contact.
      right; right
      have hTscene : T ∈ scene.allFaces := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hT⟩
      refine ⟨.vertex b hbV' T hTscene, hqT, fun hall => ?_⟩
      rcases (scene.obstacles i).face_local_shift T hT (b + v) hqT with ⟨r, hr, hshift⟩
      rcases hclose_q r hr with ⟨N₁, hN₁⟩
      rcases hclose_u r hr with ⟨N₂, hN₂⟩
      let n := max N₁ N₂
      have horth : inner ℝ T.normal (-(u (φ n) - v)) = 0 := by
        have hn := hall n; simp only [contactNormal] at hn
        rw [inner_neg_right, hn, neg_zero]
      have hnorm : ‖-(u (φ n) - v)‖ < r := by rw [norm_neg]; exact hN₂ n (le_max_right _ _)
      have hint := hshift (bseq (φ₂ n) + u (φ n)) (-(u (φ n) - v))
        (hN₁ n (le_max_left _ _)) horth hnorm (hbseq_int (φ₂ n))
      rw [show bseq (φ₂ n) + u (φ n) + -(u (φ n) - v) = bseq (φ₂ n) + v by abel] at hint
      exact Set.disjoint_left.mp (hfree i) ⟨bseq (φ₂ n), hbseq_mem (φ₂ n), rfl⟩ hint
    · -- `(vertex b, open edge eC)`: strict singly-degenerate contact.
      right; left
      have heCscene : eC ∈ scene.allEdges := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr heC⟩
      refine ⟨.vertexEdge b hbV' eC heCscene, hqeC, ?_⟩
      rintro ⟨s, hs_tend, hs_eq⟩
      rcases (scene.obstacles i).edge_local_shift eC heC (b + v) hqeC with ⟨r, hr, hshift⟩
      rcases hclose_q r hr with ⟨N₁, hN₁⟩
      rcases Metric.tendsto_atTop.mp hs_tend r hr with ⟨N₂, hN₂⟩
      let n := max N₁ N₂
      have hsn : |-s n| < r := by
        rw [abs_neg]; simpa [Real.dist_eq] using hN₂ n (le_max_right _ _)
      have hint := hshift (bseq (φ₂ n) + u (φ n)) (-s n)
        (hN₁ n (le_max_left _ _)) hsn (hbseq_int (φ₂ n))
      have hpt : bseq (φ₂ n) + u (φ n) + (-s n) • eC.dir = bseq (φ₂ n) + v := by
        have h1 : u (φ n) - v = s n • eC.dir := hs_eq n
        rw [neg_smul, ← h1]; abel
      rw [hpt] at hint
      exact Set.disjoint_left.mp (hfree i) ⟨bseq (φ₂ n), hbseq_mem (φ₂ n), rfl⟩ hint
    · -- `(vertex b, vertex b+v)` on edge `eC`: doubly-degenerate + closed singly-degenerate!
      left
      have hqVscene : b + v ∈ scene.allVertices := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hqV⟩
      have heCscene : eC ∈ scene.allEdges := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr heC⟩
      exact ⟨⟨⟨b, hbV', b + v, hqVscene⟩, rfl⟩, ⟨.vertexEdge b hbV' eC heCscene, hqeC⟩⟩
  · -- Case 2: `b ∈ eB.openSet`.
    rcases Set.mem_iUnion₂.mp hbE with ⟨eB, heB, hbeB⟩
    have heB' : eB ∈ B.edges := heB
    rcases mem_obs_frontier_decomp (scene.obstacles i) hq_fr with
      ⟨T, hT, hqT⟩ | ⟨eC, heC, hqeC⟩ | ⟨hqV, _, _, _⟩
    · exact absurd (impossible_robEdge_obsFace hgp hfree heB' hT hbeB hqT) id
    · -- `(open edge eB, open edge eC)`: strict generic edge contact.
      right; right
      have heCscene : eC ∈ scene.allEdges := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr heC⟩
      refine ⟨.edge eB heB' eC heCscene, ⟨b + v, ⟨b, hbeB, rfl⟩, hqeC⟩, fun hall => ?_⟩
      rcases B.edge_local_shift eB heB' b hbeB with ⟨rB, hrB, hshiftB⟩
      rcases (scene.obstacles i).edge_local_shift eC heC (b + v) hqeC with ⟨rC, hrC, hshiftC⟩
      set nvec := cross3 eC.dir eB.dir
      have hcr : nvec ≠ 0 := hgp.edge_not_parallel_robotEdge eC heCscene eB heB'
      have hdet_eq : det3 eC.dir eB.dir nvec = ‖nvec‖ ^ 2 := det3_self_cross3 eC.dir eB.dir
      have hdet : det3 eC.dir eB.dir nvec ≠ 0 := by
        rw [hdet_eq]; exact (sq_pos_of_pos (norm_pos_iff.mpr hcr)).ne'
      let r : ℝ := min rB rC
      have hr : 0 < r := lt_min hrB hrC
      let M : ℝ := (‖cross3 eB.dir nvec‖ + ‖cross3 nvec eC.dir‖ + 1) / ‖nvec‖ ^ 2
      have hM : 0 < M := by have := norm_pos_iff.mpr hcr; positivity
      rcases hclose_b r hr with ⟨N₁, hN₁⟩
      rcases hclose_q r hr with ⟨N₂, hN₂⟩
      rcases hclose_u (r / (2 * M)) (by positivity) with ⟨N₃, hN₃⟩
      let n := max N₁ (max N₂ N₃)
      have hcr_u := cramer3_eq (r := u (φ n) - v) hdet
      have h3zero : det3 eC.dir eB.dir (u (φ n) - v) = 0 := hall n
      rw [h3zero, zero_div, zero_smul, add_zero] at hcr_u
      set sC := det3 (u (φ n) - v) eB.dir nvec / det3 eC.dir eB.dir nvec
      set sB := det3 eC.dir (u (φ n) - v) nvec / det3 eC.dir eB.dir nvec
      have hdu_lt : ‖u (φ n) - v‖ < r / (2 * M) :=
        hN₃ n ((le_max_right _ _).trans (le_max_right _ _))
      have hMdu : M * ‖u (φ n) - v‖ < r / 2 := by
        have h1 : M * ‖u (φ n) - v‖ < M * (r / (2 * M)) := mul_lt_mul_of_pos_left hdu_lt hM
        have h2 : M * (r / (2 * M)) = r / 2 := by field_simp [hM.ne']
        linarith
      have hsC_lt : |sC| < r := by
        have h1 : det3 (u (φ n) - v) eB.dir nvec =
            inner ℝ (cross3 eB.dir nvec) (u (φ n) - v) := by
          simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two]; ring
        have h2 : |sC| ≤ M * ‖u (φ n) - v‖ := by
          rw [show |sC| = |inner ℝ (cross3 eB.dir nvec) (u (φ n) - v)| / ‖nvec‖ ^ 2 by
            rw [abs_div, hdet_eq, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hcr)), h1]]
          have hcs := abs_real_inner_le_norm (cross3 eB.dir nvec) (u (φ n) - v)
          have hnum : |inner ℝ (cross3 eB.dir nvec) (u (φ n) - v)| ≤
              (‖cross3 eB.dir nvec‖ + ‖cross3 nvec eC.dir‖ + 1) * ‖u (φ n) - v‖ := by
            nlinarith [norm_nonneg (cross3 nvec eC.dir), norm_nonneg (u (φ n) - v)]
          calc |inner ℝ (cross3 eB.dir nvec) (u (φ n) - v)| / ‖nvec‖ ^ 2
              ≤ ((‖cross3 eB.dir nvec‖ + ‖cross3 nvec eC.dir‖ + 1) *
                  ‖u (φ n) - v‖) / ‖nvec‖ ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = M * ‖u (φ n) - v‖ := by dsimp only [M]; ring
        linarith
      have hsB_lt : |sB| < r := by
        have h1 : det3 eC.dir (u (φ n) - v) nvec =
            inner ℝ (cross3 nvec eC.dir) (u (φ n) - v) := by
          simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two]; ring
        have h2 : |sB| ≤ M * ‖u (φ n) - v‖ := by
          rw [show |sB| = |inner ℝ (cross3 nvec eC.dir) (u (φ n) - v)| / ‖nvec‖ ^ 2 by
            rw [abs_div, hdet_eq, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hcr)), h1]]
          have hcs := abs_real_inner_le_norm (cross3 nvec eC.dir) (u (φ n) - v)
          have hnum : |inner ℝ (cross3 nvec eC.dir) (u (φ n) - v)| ≤
              (‖cross3 eB.dir nvec‖ + ‖cross3 nvec eC.dir‖ + 1) * ‖u (φ n) - v‖ := by
            nlinarith [norm_nonneg (cross3 eB.dir nvec), norm_nonneg (u (φ n) - v)]
          calc |inner ℝ (cross3 nvec eC.dir) (u (φ n) - v)| / ‖nvec‖ ^ 2
              ≤ ((‖cross3 eB.dir nvec‖ + ‖cross3 nvec eC.dir‖ + 1) *
                  ‖u (φ n) - v‖) / ‖nvec‖ ^ 2 :=
                div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = M * ‖u (φ n) - v‖ := by dsimp only [M]; ring
        linarith
      have hb_in : bseq (φ₂ n) + sB • eB.dir ∈ B.body :=
        hshiftB (bseq (φ₂ n)) sB (hbseq_mem (φ₂ n))
          (lt_of_lt_of_le (hN₁ n (le_max_left _ _)) (min_le_left _ _))
          (lt_of_lt_of_le hsB_lt (min_le_left _ _))
      have hint := hshiftC (bseq (φ₂ n) + u (φ n)) (-sC)
        (lt_of_lt_of_le (hN₂ n ((le_max_left _ _).trans (le_max_right _ _))) (min_le_right _ _))
        (by rw [abs_neg]; exact lt_of_lt_of_le hsC_lt (min_le_right _ _))
        (hbseq_int (φ₂ n))
      have hpt : bseq (φ₂ n) + u (φ n) + (-sC) • eC.dir = bseq (φ₂ n) + sB • eB.dir + v := by
        have h1 : u (φ n) - v = sC • eC.dir + sB • eB.dir := hcr_u.symm
        rw [neg_smul]; rw [← sub_eq_zero] at h1 ⊢; convert h1 using 1; module
      rw [hpt] at hint
      exact Set.disjoint_left.mp (hfree i) ⟨bseq (φ₂ n) + sB • eB.dir, hb_in, rfl⟩ hint
    · -- `(open edge eB, vertex b+v)`: strict singly-degenerate contact.
      right; left
      have hqVscene : b + v ∈ scene.allVertices := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hqV⟩
      refine ⟨.edgeVertex eB heB' (b + v) hqVscene, ⟨b, hbeB, rfl⟩, ?_⟩
      rintro ⟨s, hs_tend, hs_eq⟩
      rcases B.edge_local_shift eB heB' b hbeB with ⟨r, hr, hshift⟩
      rcases hclose_b r hr with ⟨N₁, hN₁⟩
      rcases Metric.tendsto_atTop.mp hs_tend r hr with ⟨N₂, hN₂⟩
      let n := max N₁ N₂
      have hsn : |s n| < r := by simpa [Real.dist_eq] using hN₂ n (le_max_right _ _)
      have hb_in : bseq (φ₂ n) + s n • eB.dir ∈ B.body :=
        hshift (bseq (φ₂ n)) (s n) (hbseq_mem (φ₂ n)) (hN₁ n (le_max_left _ _)) hsn
      have hpt : bseq (φ₂ n) + s n • eB.dir + v = bseq (φ₂ n) + u (φ n) := by
        have h1 : u (φ n) - v = s n • eB.dir := hs_eq n
        rw [← h1]; abel
      exact Set.disjoint_left.mp (hfree i) ⟨bseq (φ₂ n) + s n • eB.dir, hb_in, hpt⟩
        (hbseq_int (φ₂ n))
  · -- Case 3: `b ∈ F.relint`.
    rcases Set.mem_iUnion₂.mp hbF with ⟨F, hF, hbF'⟩
    have hF' : F ∈ B.faces := hF
    rcases mem_obs_frontier_decomp (scene.obstacles i) hq_fr with
      ⟨T, hT, hqT⟩ | ⟨eC, heC, hqeC⟩ | ⟨hqV, _, _, _⟩
    · exact absurd (impossible_robFace_obsFace hgp hfree hF' hT hbF' hqT) id
    · exact absurd (impossible_robFace_obsEdge hgp hfree hF' heC hbF' hqeC) id
    · -- `(open face F, vertex b+v)`: strict generic face contact.
      right; right
      have hqVscene : b + v ∈ scene.allVertices := Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hqV⟩
      refine ⟨.face F hF' (b + v) hqVscene, ⟨b, hbF', rfl⟩, fun hall => ?_⟩
      rcases B.face_local_shift F hF' b hbF' with ⟨r, hr, hshift⟩
      rcases hclose_b r hr with ⟨N₁, hN₁⟩
      rcases hclose_u r hr with ⟨N₂, hN₂⟩
      let n := max N₁ N₂
      have hb_in : bseq (φ₂ n) + (u (φ n) - v) ∈ B.body :=
        hshift (bseq (φ₂ n)) (u (φ n) - v) (hbseq_mem (φ₂ n)) (hN₁ n (le_max_left _ _))
          (hall n) (hN₂ n (le_max_right _ _))
      have hpt : bseq (φ₂ n) + (u (φ n) - v) + v = bseq (φ₂ n) + u (φ n) := by abel
      exact Set.disjoint_left.mp (hfree i) ⟨bseq (φ₂ n) + (u (φ n) - v), hb_in, hpt⟩
        (hbseq_int (φ₂ n))

public theorem connectedComponentIn_image_line {o d : Point3} (hd : d ≠ 0) (U : Set ℝ)
    {t : ℝ} (ht : t ∈ U) :
    let γ : ℝ → Point3 := fun s => o + s • d
    connectedComponentIn (γ '' U) (γ t) = γ '' connectedComponentIn U t := by
  intro γ
  let π : Point3 → ℝ := fun v => inner ℝ (v - o) d / ‖d‖ ^ 2
  have hnorm : ‖d‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne'
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hπ_cont : Continuous π :=
    ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hπγ : ∀ s : ℝ, π (γ s) = s := fun s => by
    simp only [π, γ, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial]
    exact mul_div_cancel_right₀ s hnorm
  apply Set.Subset.antisymm
  · intro y hy
    have hy_in : y ∈ γ '' U := connectedComponentIn_subset (γ '' U) (γ t) hy
    rcases hy_in with ⟨s, hs, rfl⟩
    have hconn : IsPreconnected (π '' connectedComponentIn (γ '' U) (γ t)) :=
      isPreconnected_connectedComponentIn.image π hπ_cont.continuousOn
    have hsub : π '' connectedComponentIn (γ '' U) (γ t) ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      rcases connectedComponentIn_subset (γ '' U) (γ t) hz with ⟨r, hr, rfl⟩
      rwa [hπγ r]
    have ht_in : t ∈ π '' connectedComponentIn (γ '' U) (γ t) :=
      ⟨γ t, mem_connectedComponentIn ⟨t, ht, rfl⟩, hπγ t⟩
    have hs_in : s ∈ connectedComponentIn U t :=
      hconn.subset_connectedComponentIn ht_in hsub ⟨γ s, hy, hπγ s⟩
    exact ⟨s, hs_in, rfl⟩
  · have hconn : IsPreconnected (γ '' connectedComponentIn U t) :=
      isPreconnected_connectedComponentIn.image γ hγ_cont.continuousOn
    exact hconn.subset_connectedComponentIn ⟨t, mem_connectedComponentIn ht, rfl⟩
      (Set.image_mono (connectedComponentIn_subset U t))


end Papers.arxiv_2510_22386
