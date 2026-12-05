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

public import Papers.arxiv_2510_22386.PolygonFace
public import Papers.arxiv_2510_22386.PolygonEdge
public import Papers.arxiv_2510_22386.AffineRobot

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5 and 6: Theorems 1 and 3 and Conjecture 2 (Squares, Parallelograms, and Polygons)

This module formalizes the edge-contact parametric-plane strip argument of Sections 5.1 and 6 of
`arXiv:2510.22386` and proves the main results for polygonal robots:

* **Theorem 3** (`\label{thm_fully-parallel_wo_one_case}`, `main.tex:97–99`):
  `card_fullyParallel_triple_contacts_wo_three_nonparallel_edges` — for any fully-parallel convex
  polygon `P`, triple contacts not involving three mutually non-parallel edges are `O_P(n²)`.
* **Conjecture 2** (`\label{conj_fully_parallel}`, `main.tex:91–93`):
  `FullyParallelFreeSpaceConjecture` — open conjecture `Prop` definition stating that the full
  free-space complexity of any fully-parallel convex polygon is `O_P(n²)`.
* **Theorem 1** (`\label{thm_rect}`, `main.tex:70, 76–78`):
  `card_unitSquare_triple_contacts`, `card_unitSquare_freeSpaceComplexity`, and the affine-invariant
  parallelogram version `card_parallelogram_freeSpaceComplexity` proving that the free-space
  complexity of any translating square, rectangle, or parallelogram in `ℝ³` is `O(n²)`.
-/

namespace Papers.arxiv_2510_22386

open Set

private lemma ncard_biUnion_sum_le {ι α : Type*} (s : Finset ι) (F : ι → Set α)
    (hfin : ∀ i ∈ s, (F i).Finite) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : (F a).Finite := hfin a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
          F a ∪ ⋃ i ∈ (s : Set ι), F i := by
        ext x; simp
      rw [hEq, Finset.sum_insert ha]
      exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩

private lemma ncard_biUnion_const_le {ι α : Type*} (s : Finset ι) (F : ι → Set α) (C : ℕ)
    (hfin : ∀ i ∈ s, (F i).Finite) (hcard : ∀ i ∈ s, (F i).ncard ≤ C) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ s.card * C := by
  have h := ncard_biUnion_sum_le s F hfin
  refine ⟨h.1, h.2.trans ?_⟩
  calc ∑ i ∈ s, (F i).ncard ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hcard
    _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_vvv_faces_of_gp (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene) :
    (TripleVertexContactPlacements B scene).Finite ∧
    (TripleVertexContactPlacements B scene).ncard ≤
      4000 * B.vertices.card ^ 3 * scene.faceCount ^ 2 := by
  classical
  have hptgp := inGeneralPosition_implies_polyhedralTripleGP hgp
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
      (Piece t).Finite ∧ (Piece t).ncard ≤ 4000 * scene.faceCount ^ 2 := by
    intro t _
    by_cases hvalid : t.1 ∈ B.vertices ∧ t.2.1 ∈ B.vertices ∧ t.2.2 ∈ B.vertices ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
    · rcases hvalid with ⟨hp₀, hp₁, hp₂, h01, h02, h12⟩
      let B' : TriangularRobot :=
        ⟨t.1, t.2.1, t.2.2, cross3_ne_zero_of_extremePoints
          (B.vertices_extreme t.1 hp₀) (B.vertices_extreme t.2.1 hp₁)
          (B.vertices_extreme t.2.2 hp₂) h01 h02 h12⟩
      have hB'sub : B'.body ⊆ B.body := by
        rw [TriangularRobot.body_eq_convexHull, B.body_eq_convexHull]
        exact convexHull_mono (by rintro x (rfl | rfl | rfl) <;> assumption)
      have hsub : Piece t ⊆ TriangularTripleVertexPlacements B' scene := by
        rintro v ⟨hfree, _, _, _, _, _, _, rest⟩
        exact ⟨hfree.mono hB'sub, rest⟩
      have hb := card_triangular_triple_vertex_contacts_faces B' scene
        (hptgp t.1 t.2.1 t.2.2 hp₀ hp₁ hp₂ h01 h02 h12)
      exact ⟨hb.1.subset hsub, (Set.ncard_le_ncard hsub hb.1).trans hb.2⟩
    · have hemp : Piece t = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]; rintro ⟨_, h1, h2, h3, h4, h5, h6, _⟩
        exact hvalid ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hemp]; simp
  have hU := ncard_biUnion_const_le triples Piece (4000 * scene.faceCount ^ 2)
    (fun t ht => (hPiece_le t ht).1) (fun t ht => (hPiece_le t ht).2)
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : triples.card = B.vertices.card ^ 3 := by
    simp only [triples, Finset.card_product]; ring
  rw [hcard]; ring_nf; exact le_rfl

public section

/-- Number of overlapping horizontal strips of height `P.minOppEdgeLen i` covering edge `i`
(`Icc 0 (P.edgeLen i)`). -/
@[expose] noncomputable def FullyParallelPolygon.edgeStripCount (P : FullyParallelPolygon)
    (i : Fin (2 * P.halfSides)) : ℕ :=
  Nat.ceil (2 * P.edgeLen i / P.minOppEdgeLen i) + 2

/-- Sum of `edgeStripCount` over all `2k` edges of `P`. -/
@[expose] noncomputable def FullyParallelPolygon.edgeStripSum (P : FullyParallelPolygon) : ℕ :=
  ∑ i : Fin (2 * P.halfSides), P.edgeStripCount i

/-- **Theorem 3 (Explicit Feature-Count Form)** (`\label{thm_fully-parallel_wo_one_case}`,
`main.tex:97–99`): for any fully-parallel convex polygon `P` translating amidst polyhedral obstacles
in general position, the set of triple contacts not involving three mutually non-parallel edges of
`P` is finite and bounded quadratically in the obstacle feature counts `(n, |E|, |F|)`. -/
theorem card_fullyParallel_triple_contacts_wo_three_nonparallel_edges_explicit
    (P : FullyParallelPolygon) (scene : ObstacleScene)
    (hgp : InGeneralPosition P.toRobot scene) :
    let i₀ : Fin (2 * P.halfSides) := ⟨0, by have := P.hk; omega⟩
    (TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene).Finite ∧
    (TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene).ncard ≤
      (P.slideRatioSum * scene.vertexCount * scene.edgeCount +
        160 * P.halfSides ^ 2 * P.stripCount i₀ * scene.vertexCount * scene.faceCount) +
      2 * P.slideRatioSum * scene.edgeCount ^ 2 +
      4000 * (2 * P.halfSides) ^ 3 * scene.faceCount ^ 2 +
      160 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount * scene.faceCount +
      4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount *
        (24 * scene.faceCount + 10 * scene.edgeCount) := by
  classical
  intro i₀
  have hFace := card_fullyParallel_face_contacts P scene hgp
  have hPar := card_fullyParallel_parallel_edge_contacts P scene hgp
  have hVVV := card_vvv_faces_of_gp P.toRobot scene hgp
  have hVcard_P : P.toRobot.vertices.card ≤ 2 * P.halfSides := by
    have hsub : P.toRobot.vertices ⊆ Finset.univ.image (fun m => embedXZ (P.verts m)) := by
      intro x hx; rcases (P.mem_toRobot_vertices x).mp hx with ⟨m, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp))
  have hVVV_le : (TripleVertexContactPlacements P.toRobot scene).ncard ≤
      4000 * (2 * P.halfSides) ^ 3 * scene.faceCount ^ 2 := by
    have h1 := hVVV.2
    have hpow : P.toRobot.vertices.card ^ 3 ≤ (2 * P.halfSides) ^ 3 :=
      Nat.pow_le_pow_left hVcard_P 3
    have h2 : 4000 * P.toRobot.vertices.card ^ 3 * scene.faceCount ^ 2 ≤
        4000 * (2 * P.halfSides) ^ 3 * scene.faceCount ^ 2 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    exact h1.trans h2
  -- Remaining cases: (1) `(edge i, vertex a, vertex b)` (`a ≠ b`),
  -- (2) `(edge i, vertex a, non-parallel edge k)` (`k ≠ i, P.oppIdx i`).
  have hEfin := scene.finite_allEdges
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  let u3of (i : Fin (2 * P.halfSides)) : Point3 := embedXZ ((P.edgeLen i)⁻¹ • P.edgeVec i)
  let tLoOf (i : Fin (2 * P.halfSides)) (r : Fin (P.edgeStripCount i)) : ℝ :=
    (r.val : ℝ) * (P.minOppEdgeLen i / 2) - P.minOppEdgeLen i / 4
  -- Case R1: `(edge i, vertex a, vertex b)`
  let Idx1 : Finset (Σ i : Fin (2 * P.halfSides),
      ObstacleEdge × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin (P.edgeStripCount i)) :=
    Finset.univ.sigma fun i => Efin ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))
  let F1 : (Σ i : Fin (2 * P.halfSides),
      ObstacleEdge × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin (P.edgeStripCount i)) →
      Set Point3 := fun idx =>
    let i := idx.1
    let eC₁ := idx.2.1
    let a := idx.2.2.1
    let b := idx.2.2.2.1
    let r := idx.2.2.2.2
    if eC₁ ∈ scene.allEdges then
      if a ≠ b then
        {v | IsFreePlacement P.toRobot.body scene v ∧
          (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧
            pt 1 ∈ Ioo (tLoOf i r) (tLoOf i r + P.minOppEdgeLen i) ∧
            (eC₁.a + pt 0 • eC₁.dir) - ((P.robotEdge i).a + pt 1 • u3of i) = v) ∧
          (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts a) + v ∈ T₂.relint) ∧
          (∃ T₃ ∈ scene.allFaces, embedXZ (P.verts b) + v ∈ T₃.relint)}
      else ∅
    else ∅
  have hper1 : ∀ idx ∈ Idx1, (F1 idx).Finite ∧ (F1 idx).ncard ≤ 40 * scene.faceCount := by
    intro idx hidx
    rcases Finset.mem_sigma.mp hidx with ⟨_, h2⟩
    have heC : idx.2.1 ∈ scene.allEdges := hEfin.mem_toFinset.mp (Finset.mem_product.mp h2).1
    simp only [F1, heC, ↓reduceIte]
    split_ifs with hab
    · exact card_edge_two_vertices_strip_le P hgp idx.1 idx.2.1 heC idx.2.2.1 idx.2.2.2.1 hab
        (tLoOf idx.1 idx.2.2.2.2)
    · simp
  let All1 : Set Point3 := ⋃ idx ∈ (Idx1 : Set _), F1 idx
  have hU1 := ncard_biUnion_const_le Idx1 F1 (40 * scene.faceCount)
    (fun idx hidx => (hper1 idx hidx).1) (fun idx hidx => (hper1 idx hidx).2)
  have h1_le : All1.ncard ≤
      160 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount * scene.faceCount := by
    refine hU1.2.trans ?_
    have hcard : Idx1.card = 4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount := by
      simp only [Idx1, Finset.card_sigma, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        hEcard]
      calc ∑ i : Fin (2 * P.halfSides),
            scene.edgeCount * (2 * P.halfSides * (2 * P.halfSides * P.edgeStripCount i))
          = ∑ i : Fin (2 * P.halfSides),
              (4 * P.halfSides ^ 2 * scene.edgeCount) * P.edgeStripCount i := by
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (4 * P.halfSides ^ 2 * scene.edgeCount) * P.edgeStripSum := by
              rw [← Finset.mul_sum]; rfl
        _ = 4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount := by ring
    rw [hcard]; ring_nf; exact le_rfl
  -- Case R2: `(edge i, vertex a, non-parallel edge k)`
  let Idx2 : Finset (Σ i : Fin (2 * P.halfSides),
      ObstacleEdge × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin (P.edgeStripCount i)) :=
    Idx1
  let F2 : (Σ i : Fin (2 * P.halfSides),
      ObstacleEdge × Fin (2 * P.halfSides) × Fin (2 * P.halfSides) × Fin (P.edgeStripCount i)) →
      Set Point3 := fun idx =>
    let i := idx.1
    let eC₁ := idx.2.1
    let a := idx.2.2.1
    let k := idx.2.2.2.1
    let r := idx.2.2.2.2
    if eC₁ ∈ scene.allEdges then
      if k ≠ i ∧ k ≠ P.oppIdx i then
        {v | IsFreePlacement P.toRobot.body scene v ∧
          (∃ pt : Point2, pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧
            pt 1 ∈ Ioo (tLoOf i r) (tLoOf i r + P.minOppEdgeLen i) ∧
            (eC₁.a + pt 0 • eC₁.dir) - ((P.robotEdge i).a + pt 1 • u3of i) = v) ∧
          (∃ T₂ ∈ scene.allFaces, embedXZ (P.verts a) + v ∈ T₂.relint) ∧
          (∃ eC₃ ∈ scene.allEdges,
            (((· + v) '' (P.robotEdge k).openSet) ∩ eC₃.openSet).Nonempty)}
      else ∅
    else ∅
  have hper2 : ∀ idx ∈ Idx2,
      (F2 idx).Finite ∧ (F2 idx).ncard ≤ 24 * scene.faceCount + 10 * scene.edgeCount := by
    intro idx hidx
    rcases Finset.mem_sigma.mp hidx with ⟨_, h2⟩
    have heC : idx.2.1 ∈ scene.allEdges := hEfin.mem_toFinset.mp (Finset.mem_product.mp h2).1
    simp only [F2, heC, ↓reduceIte]
    split_ifs with hknp
    · exact card_edge_vertex_nonpar_edge_strip_le P hgp idx.1 idx.2.1 heC idx.2.2.1 idx.2.2.2.1
        hknp.1 hknp.2 (tLoOf idx.1 idx.2.2.2.2)
    · simp
  let All2 : Set Point3 := ⋃ idx ∈ (Idx2 : Set _), F2 idx
  have hU2 := ncard_biUnion_const_le Idx2 F2 (24 * scene.faceCount + 10 * scene.edgeCount)
    (fun idx hidx => (hper2 idx hidx).1) (fun idx hidx => (hper2 idx hidx).2)
  have h2_le : All2.ncard ≤
      4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount *
        (24 * scene.faceCount + 10 * scene.edgeCount) := by
    refine hU2.2.trans ?_
    have hcard : Idx2.card = 4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount := by
      simp only [Idx2, Idx1, Finset.card_sigma, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, hEcard]
      calc ∑ i : Fin (2 * P.halfSides),
            scene.edgeCount * (2 * P.halfSides * (2 * P.halfSides * P.edgeStripCount i))
          = ∑ i : Fin (2 * P.halfSides),
              (4 * P.halfSides ^ 2 * scene.edgeCount) * P.edgeStripCount i := by
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (4 * P.halfSides ^ 2 * scene.edgeCount) * P.edgeStripSum := by
              rw [← Finset.mul_sum]; rfl
        _ = 4 * P.halfSides ^ 2 * P.edgeStripSum * scene.edgeCount := by ring
    rw [hcard]
  -- Helper: extract parametric point `(s, t)` and strip `r` from edge contact `(robotEdge i, eC₁)`.
  have extract_strip : ∀ (i : Fin (2 * P.halfSides)) (eC₁ : ObstacleEdge) (v : Point3),
      (((· + v) '' (P.robotEdge i).openSet) ∩ eC₁.openSet).Nonempty →
      ∃ (r : Fin (P.edgeStripCount i)) (pt : Point2),
        pt 0 ∈ Ioo (0 : ℝ) 1 ∧ pt 1 ∈ Ioo 0 (P.edgeLen i) ∧
        pt 1 ∈ Ioo (tLoOf i r) (tLoOf i r + P.minOppEdgeLen i) ∧
        (eC₁.a + pt 0 • eC₁.dir) - ((P.robotEdge i).a + pt 1 • u3of i) = v := by
    intro i eC₁ v ⟨c, ⟨b, hb, hbv⟩, hc⟩
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc
    rcases hb with ⟨θ, hθ, rfl⟩; rcases hc with ⟨s, hs, rfl⟩
    have hlen_pos : 0 < P.edgeLen i := P.edgeLen_pos i
    let t : ℝ := θ * P.edgeLen i
    have htIoo : t ∈ Ioo 0 (P.edgeLen i) :=
      ⟨mul_pos hθ.1 hlen_pos, by nlinarith [hθ.2, hlen_pos]⟩
    have hstrip := exists_strip_cover_Icc (a := 0) (b := P.edgeLen i)
      (P.minOppEdgeLen_pos i) t (Ioo_subset_Icc_self htIoo)
    have hN_eq : Nat.ceil (2 * (P.edgeLen i - 0) / P.minOppEdgeLen i) + 2 =
        P.edgeStripCount i := by
      simp only [FullyParallelPolygon.edgeStripCount, sub_zero]
    rcases hstrip with ⟨r0, hr0⟩
    let r : Fin (P.edgeStripCount i) := ⟨r0.val, hN_eq ▸ r0.isLt⟩
    have htr : t ∈ Ioo (tLoOf i r) (tLoOf i r + P.minOppEdgeLen i) := by
      simpa [tLoOf, r] using hr0
    refine ⟨r, mkPoint2 s t, by simpa using hs, by simpa using htIoo, by simpa using htr, ?_⟩
    have he1_u3 : (P.robotEdge i).dir = P.edgeLen i • u3of i := by
      dsimp only [u3of]
      rw [P.robotEdge_dir i, embedXZ_smul, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
    have hbv' : ((P.robotEdge i).a + t • u3of i) + v = eC₁.a + s • eC₁.dir := by
      dsimp only [t]; rw [← smul_smul, ← he1_u3]; exact hbv
    simp only [mkPoint2_zero, mkPoint2_one]
    rw [← hbv']; abel
  -- Cover `TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene` by the 5 cases:
  let BigU : Set Point3 :=
    FaceContactTripleContacts P.toRobot scene ∪
    ParallelEdgeTripleContacts P.toRobot scene ∪
    TripleVertexContactPlacements P.toRobot scene ∪
    All1 ∪ All2
  have hcov : TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene ⊆ BigU := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, hnot3np, r1, r2, r3⟩
    -- Helper to place any `(edge, vertex, vertex)` triple into `All1`:
    have mk_EVV : ∀ {eB : RobotEdge} {heB : eB ∈ P.toRobot.edges}
        {eC : ObstacleEdge} {heC : eC ∈ scene.allEdges}
        {p₂ : Point3} {hp₂ : p₂ ∈ P.toRobot.vertices}
        {T₂ : ObstacleTriangle} {hT₂ : T₂ ∈ scene.allFaces}
        {p₃ : Point3} {hp₃ : p₃ ∈ P.toRobot.vertices}
        {T₃ : ObstacleTriangle} {hT₃ : T₃ ∈ scene.allFaces},
        GenericContactSpec.vertex p₂ hp₂ T₂ hT₂ ≠ GenericContactSpec.vertex p₃ hp₃ T₃ hT₃ →
        RealizesStrictContact (.edge eB heB eC heC) v →
        RealizesStrictContact (.vertex p₂ hp₂ T₂ hT₂) v →
        RealizesStrictContact (.vertex p₃ hp₃ T₃ hT₃) v →
        v ∈ All1 := by
      intro eB heB eC heC p₂ hp₂ T₂ hT₂ p₃ hp₃ T₃ hT₃ hneV rE rV2 rV3
      rcases (P.mem_toRobot_edges eB).mp heB with ⟨i, rfl⟩
      rcases (P.mem_toRobot_vertices p₂).mp hp₂ with ⟨a, rfl⟩
      rcases (P.mem_toRobot_vertices p₃).mp hp₃ with ⟨b, rfl⟩
      have hab : a ≠ b := by
        intro hab'; subst hab'
        have hTne : T₂ ≠ T₃ := fun h => by subst h; exact hneV rfl
        exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT₂ hT₃ hTne) rV2 rV3
      rcases extract_strip i eC v rE with ⟨r, pt, hpt0, hpt1, hptr, hveq⟩
      refine Set.mem_iUnion₂.mpr ⟨⟨i, (eC, a, b, r)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr heC,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩⟩), ?_⟩
      simp only [F1, heC, eq_true hab, ↓reduceIte, mem_ofPred_eq]
      exact ⟨hfree, ⟨pt, hpt0, hpt1, hptr, hveq⟩, ⟨T₂, hT₂, rV2⟩, ⟨T₃, hT₃, rV3⟩⟩
    -- Helper to place any `(edge, edge, vertex)` triple into `ParallelEdge ∪ All2`:
    have mk_EEV : ∀ {e₁ : RobotEdge} {he₁ : e₁ ∈ P.toRobot.edges}
        {eC₁ : ObstacleEdge} {heC₁ : eC₁ ∈ scene.allEdges}
        {e₂ : RobotEdge} {he₂ : e₂ ∈ P.toRobot.edges}
        {eC₂ : ObstacleEdge} {heC₂ : eC₂ ∈ scene.allEdges}
        {p₃ : Point3} {hp₃ : p₃ ∈ P.toRobot.vertices}
        {T₃ : ObstacleTriangle} {hT₃ : T₃ ∈ scene.allFaces},
        GenericContactSpec.edge e₁ he₁ eC₁ heC₁ ≠ GenericContactSpec.edge e₂ he₂ eC₂ heC₂ →
        RealizesStrictContact (.edge e₁ he₁ eC₁ heC₁) v →
        RealizesStrictContact (.edge e₂ he₂ eC₂ heC₂) v →
        RealizesStrictContact (.vertex p₃ hp₃ T₃ hT₃) v →
        v ∈ ParallelEdgeTripleContacts P.toRobot scene ∨ v ∈ All2 := by
      intro e₁ he₁ eC₁ heC₁ e₂ he₂ eC₂ heC₂ p₃ hp₃ T₃ hT₃ hneE rE1 rE2 rV3
      rcases (P.mem_toRobot_edges e₁).mp he₁ with ⟨i, rfl⟩
      rcases (P.mem_toRobot_edges e₂).mp he₂ with ⟨k, rfl⟩
      rcases (P.mem_toRobot_vertices p₃).mp hp₃ with ⟨a, rfl⟩
      by_cases hpar : k = i ∨ k = P.oppIdx i
      · left
        refine ⟨hfree, .edge (P.robotEdge i) he₁ eC₁ heC₁, .edge (P.robotEdge k) he₂ eC₂ heC₂,
          .vertex (embedXZ (P.verts a)) hp₃ T₃ hT₃, hneE, by simp, by simp, rE1, rE2, rV3,
          P.robotEdge i, he₁, eC₁, heC₁, P.robotEdge k, he₂, eC₂, heC₂, rfl, rfl,
          (P.robotEdge_parallel_iff i k).mpr hpar⟩
      · right
        push Not at hpar
        rcases extract_strip i eC₁ v rE1 with ⟨r, pt, hpt0, hpt1, hptr, hveq⟩
        refine Set.mem_iUnion₂.mpr ⟨⟨i, (eC₁, a, k, r)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr heC₁,
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩⟩), ?_⟩
        simp only [F2, heC₁, eq_true hpar, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hfree, ⟨pt, hpt0, hpt1, hptr, hveq⟩, ⟨T₃, hT₃, rV3⟩, ⟨eC₂, heC₂, rE2⟩⟩
    cases O₁ with
    | face F₁ hF₁ q₁ hq₁ =>
        exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hfree, _, O₂, O₃, h12, h13, h23, r1, r2, r3, F₁, hF₁, q₁, hq₁, rfl⟩)))
    | vertex p₁ hp₁ T₁ hT₁ =>
        cases O₂ with
        | face F₂ hF₂ q₂ hq₂ =>
            exact Or.inl (Or.inl (Or.inl (Or.inl
              ⟨hfree, _, _, O₃, h12.symm, h23, h13, r2, r1, r3, F₂, hF₂, q₂, hq₂, rfl⟩)))
        | vertex p₂ hp₂ T₂ hT₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ =>
                exact Or.inl (Or.inl (Or.inl (Or.inl
                  ⟨hfree, _, _, _, h13.symm, h23.symm, h12, r3, r1, r2, F₃, hF₃, q₃, hq₃, rfl⟩)))
            | edge e₃ he₃ eC₃ heC₃ =>
                exact Or.inl (Or.inr (mk_EVV h12 r3 r1 r2))
            | vertex p₃ hp₃ T₃ hT₃ =>
                -- All 3 vertex contacts: distinct vertices (`allFaces_relint_disjoint`) &
                -- distinct faces (`chord_not_parallel_face`).
                have hvp_ne : ∀ {p q : Point3} {hp : p ∈ P.toRobot.vertices}
                    {hq : q ∈ P.toRobot.vertices} {T S : ObstacleTriangle}
                    {hT : T ∈ scene.allFaces} {hS : S ∈ scene.allFaces},
                    GenericContactSpec.vertex p hp T hT ≠ GenericContactSpec.vertex q hq S hS →
                    p + v ∈ T.relint → q + v ∈ S.relint → p ≠ q ∧ T ≠ S := by
                  intro p q hp hq T S hT hS hne hpT hqS
                  have hpq : p ≠ q := by
                    intro he; subst he
                    have hTS : T ≠ S := fun h => by subst h; exact hne rfl
                    exact Set.disjoint_left.mp (scene.allFaces_relint_disjoint hT hS hTS) hpT hqS
                  refine ⟨hpq, fun hTS => ?_⟩
                  subst hTS
                  have h1 : inner ℝ T.normal (p + v - T.a) = 0 :=
                    T.toSet_subset_plane (T.relint_subset_toSet hpT)
                  have h2 : inner ℝ T.normal (q + v - T.a) = 0 :=
                    T.toSet_subset_plane (T.relint_subset_toSet hqS)
                  apply hgp.chord_not_parallel_face p hp q hq hpq T hT
                  have hsub : q - p = (q + v - T.a) - (p + v - T.a) := by abel
                  rw [hsub, inner_sub_right, h2, h1, sub_self]
                have h12' := hvp_ne h12 r1 r2
                have h13' := hvp_ne h13 r1 r3
                have h23' := hvp_ne h23 r2 r3
                exact Or.inl (Or.inl (Or.inr ⟨hfree, p₁, p₂, p₃, hp₁, hp₂, hp₃, T₁, T₂, T₃,
                  hT₁, hT₂, hT₃, h12'.1, h13'.1, h23'.1, h12'.2, h13'.2, h23'.2, r1, r2, r3⟩))
        | edge e₂ he₂ eC₂ heC₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ =>
                exact Or.inl (Or.inl (Or.inl (Or.inl
                  ⟨hfree, _, _, _, h13.symm, h23.symm, h12, r3, r1, r2, F₃, hF₃, q₃, hq₃, rfl⟩)))
            | vertex p₃ hp₃ T₃ hT₃ =>
                exact Or.inl (Or.inr (mk_EVV h13 r2 r1 r3))
            | edge e₃ he₃ eC₃ heC₃ =>
                rcases mk_EEV h23 r2 r3 r1 with hP | hA2
                · exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
                · exact Or.inr hA2
    | edge e₁ he₁ eC₁ heC₁ =>
        cases O₂ with
        | face F₂ hF₂ q₂ hq₂ =>
            exact Or.inl (Or.inl (Or.inl (Or.inl
              ⟨hfree, _, _, O₃, h12.symm, h23, h13, r2, r1, r3, F₂, hF₂, q₂, hq₂, rfl⟩)))
        | vertex p₂ hp₂ T₂ hT₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ =>
                exact Or.inl (Or.inl (Or.inl (Or.inl
                  ⟨hfree, _, _, _, h13.symm, h23.symm, h12, r3, r1, r2, F₃, hF₃, q₃, hq₃, rfl⟩)))
            | vertex p₃ hp₃ T₃ hT₃ =>
                exact Or.inl (Or.inr (mk_EVV h23 r1 r2 r3))
            | edge e₃ he₃ eC₃ heC₃ =>
                rcases mk_EEV h13 r1 r3 r2 with hP | hA2
                · exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
                · exact Or.inr hA2
        | edge e₂ he₂ eC₂ heC₂ =>
            cases O₃ with
            | face F₃ hF₃ q₃ hq₃ =>
                exact Or.inl (Or.inl (Or.inl (Or.inl
                  ⟨hfree, _, _, _, h13.symm, h23.symm, h12, r3, r1, r2, F₃, hF₃, q₃, hq₃, rfl⟩)))
            | vertex p₃ hp₃ T₃ hT₃ =>
                rcases mk_EEV h12 r1 r2 r3 with hP | hA2
                · exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
                · exact Or.inr hA2
            | edge e₃ he₃ eC₃ heC₃ =>
                -- Three edge contacts with `¬ InvolvesThreeNonparallelEdges`: two are parallel!
                simp only [involvesThreeNonparallelEdges_edge, not_and, not_not] at hnot3np
                by_cases h12p : AreParallel3 e₁.dir e₂.dir
                · exact Or.inl (Or.inl (Or.inl (Or.inr
                    ⟨hfree, _, _, _, h12, h13, h23, r1, r2, r3, e₁, he₁, eC₁, heC₁, e₂, he₂,
                      eC₂, heC₂, rfl, rfl, h12p⟩)))
                · by_cases h13p : AreParallel3 e₁.dir e₃.dir
                  · exact Or.inl (Or.inl (Or.inl (Or.inr
                      ⟨hfree, _, _, _, h13, h12, h23.symm, r1, r3, r2, e₁, he₁, eC₁, heC₁, e₃, he₃,
                        eC₃, heC₃, rfl, rfl, h13p⟩)))
                  · have h23p : AreParallel3 e₂.dir e₃.dir := hnot3np h12p h13p
                    exact Or.inl (Or.inl (Or.inl (Or.inr
                      ⟨hfree, _, _, _, h23, h12.symm, h13.symm, r2, r3, r1, e₂, he₂, eC₂, heC₂,
                        e₃, he₃, eC₃, heC₃, rfl, rfl, h23p⟩)))
  have hBigFin : BigU.Finite :=
    (((hFace.1.union hPar.1).union hVVV.1).union hU1.1).union hU2.1
  refine ⟨hBigFin.subset hcov, ?_⟩
  have h1 := Set.ncard_le_ncard hcov hBigFin
  dsimp only [BigU] at h1
  have h2 := Set.ncard_union_le
    (FaceContactTripleContacts P.toRobot scene ∪ ParallelEdgeTripleContacts P.toRobot scene ∪
      TripleVertexContactPlacements P.toRobot scene ∪ All1) All2
  have h3 := Set.ncard_union_le
    (FaceContactTripleContacts P.toRobot scene ∪ ParallelEdgeTripleContacts P.toRobot scene ∪
      TripleVertexContactPlacements P.toRobot scene) All1
  have h4 := Set.ncard_union_le
    (FaceContactTripleContacts P.toRobot scene ∪ ParallelEdgeTripleContacts P.toRobot scene)
    (TripleVertexContactPlacements P.toRobot scene)
  have h5 := Set.ncard_union_le
    (FaceContactTripleContacts P.toRobot scene) (ParallelEdgeTripleContacts P.toRobot scene)
  have hF_le := hFace.2
  have hP_le := hPar.2
  dsimp only [i₀]
  omega

/-- **Theorem 3** (`\label{thm_fully-parallel_wo_one_case}`, `main.tex:97–99`):
Let `P` be a fully-parallel convex polygon that is free to translate in `ℝ³` amidst polyhedral
obstacles in general position with `n` vertices and linear feature complexity (`|E| ≤ cE * n`,
`|F| ≤ cF * n`). Then the number of triple contacts *not* involving three mutually non-parallel
edges of `P` is `O_P(n²)` (with a constant `C` depending only on `P, cE, cF`). -/
theorem card_fullyParallel_triple_contacts_wo_three_nonparallel_edges
    (P : FullyParallelPolygon) (cE cF : ℕ) :
    ∃ C : ℕ, ∀ scene : ObstacleScene,
      InGeneralPosition P.toRobot scene →
      scene.HasLinearFeatureComplexity cE cF →
      (TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene).Finite ∧
      (TripleContactPlacementsWoThreeNonparallelEdges P.toRobot scene).ncard ≤
        C * scene.vertexCount ^ 2 := by
  let i₀ : Fin (2 * P.halfSides) := ⟨0, by have := P.hk; omega⟩
  refine ⟨P.slideRatioSum * cE + 160 * P.halfSides ^ 2 * P.stripCount i₀ * cF +
    2 * P.slideRatioSum * cE ^ 2 + 4000 * (2 * P.halfSides) ^ 3 * cF ^ 2 +
    160 * P.halfSides ^ 2 * P.edgeStripSum * cE * cF +
    4 * P.halfSides ^ 2 * P.edgeStripSum * cE * (24 * cF + 10 * cE),
    fun scene hgp ⟨hE, hF⟩ => ?_⟩
  have hexp := card_fullyParallel_triple_contacts_wo_three_nonparallel_edges_explicit P scene hgp
  refine ⟨hexp.1, hexp.2.trans ?_⟩
  set n := scene.vertexCount
  set E := scene.edgeCount
  set F := scene.faceCount
  have hEsq : E ^ 2 ≤ cE ^ 2 * n ^ 2 := by
    calc E ^ 2 = E * E := sq E
      _ ≤ (cE * n) * (cE * n) := Nat.mul_le_mul hE hE
      _ = cE ^ 2 * n ^ 2 := by ring
  have hFsq : F ^ 2 ≤ cF ^ 2 * n ^ 2 := by
    calc F ^ 2 = F * F := sq F
      _ ≤ (cF * n) * (cF * n) := Nat.mul_le_mul hF hF
      _ = cF ^ 2 * n ^ 2 := by ring
  have hEF : E * F ≤ cE * cF * n ^ 2 := by
    calc E * F ≤ (cE * n) * (cF * n) := Nat.mul_le_mul hE hF
      _ = cE * cF * n ^ 2 := by ring
  have hnE : n * E ≤ cE * n ^ 2 := by
    calc n * E ≤ n * (cE * n) := Nat.mul_le_mul_left n hE
      _ = cE * n ^ 2 := by ring
  have hnF : n * F ≤ cF * n ^ 2 := by
    calc n * F ≤ n * (cF * n) := Nat.mul_le_mul_left n hF
      _ = cF * n ^ 2 := by ring
  have h1 : P.slideRatioSum * n * E ≤ P.slideRatioSum * cE * n ^ 2 := by
    calc P.slideRatioSum * n * E = P.slideRatioSum * (n * E) := by ring
      _ ≤ P.slideRatioSum * (cE * n ^ 2) := Nat.mul_le_mul_left _ hnE
      _ = P.slideRatioSum * cE * n ^ 2 := by ring
  have h2 : 160 * P.halfSides ^ 2 * P.stripCount i₀ * n * F ≤
      160 * P.halfSides ^ 2 * P.stripCount i₀ * cF * n ^ 2 := by
    calc 160 * P.halfSides ^ 2 * P.stripCount i₀ * n * F
        = 160 * P.halfSides ^ 2 * P.stripCount i₀ * (n * F) := by ring
      _ ≤ 160 * P.halfSides ^ 2 * P.stripCount i₀ * (cF * n ^ 2) := Nat.mul_le_mul_left _ hnF
      _ = 160 * P.halfSides ^ 2 * P.stripCount i₀ * cF * n ^ 2 := by ring
  have h3 : 2 * P.slideRatioSum * E ^ 2 ≤ 2 * P.slideRatioSum * cE ^ 2 * n ^ 2 := by
    calc 2 * P.slideRatioSum * E ^ 2 ≤ 2 * P.slideRatioSum * (cE ^ 2 * n ^ 2) :=
          Nat.mul_le_mul_left _ hEsq
      _ = 2 * P.slideRatioSum * cE ^ 2 * n ^ 2 := by ring
  have h4 : 4000 * (2 * P.halfSides) ^ 3 * F ^ 2 ≤
      4000 * (2 * P.halfSides) ^ 3 * cF ^ 2 * n ^ 2 := by
    calc 4000 * (2 * P.halfSides) ^ 3 * F ^ 2
        ≤ 4000 * (2 * P.halfSides) ^ 3 * (cF ^ 2 * n ^ 2) := Nat.mul_le_mul_left _ hFsq
      _ = 4000 * (2 * P.halfSides) ^ 3 * cF ^ 2 * n ^ 2 := by ring
  have h5 : 160 * P.halfSides ^ 2 * P.edgeStripSum * E * F ≤
      160 * P.halfSides ^ 2 * P.edgeStripSum * cE * cF * n ^ 2 := by
    calc 160 * P.halfSides ^ 2 * P.edgeStripSum * E * F
        = 160 * P.halfSides ^ 2 * P.edgeStripSum * (E * F) := by ring
      _ ≤ 160 * P.halfSides ^ 2 * P.edgeStripSum * (cE * cF * n ^ 2) := Nat.mul_le_mul_left _ hEF
      _ = 160 * P.halfSides ^ 2 * P.edgeStripSum * cE * cF * n ^ 2 := by ring
  have h6 : 4 * P.halfSides ^ 2 * P.edgeStripSum * E * (24 * F + 10 * E) ≤
      4 * P.halfSides ^ 2 * P.edgeStripSum * cE * (24 * cF + 10 * cE) * n ^ 2 := by
    have hlin : E * (24 * F + 10 * E) ≤ cE * (24 * cF + 10 * cE) * n ^ 2 := by
      have : E * (24 * F + 10 * E) = 24 * (E * F) + 10 * E ^ 2 := by ring
      rw [this]
      calc 24 * (E * F) + 10 * E ^ 2
          ≤ 24 * (cE * cF * n ^ 2) + 10 * (cE ^ 2 * n ^ 2) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hEF) (Nat.mul_le_mul_left _ hEsq)
        _ = cE * (24 * cF + 10 * cE) * n ^ 2 := by ring
    calc 4 * P.halfSides ^ 2 * P.edgeStripSum * E * (24 * F + 10 * E)
        = 4 * P.halfSides ^ 2 * P.edgeStripSum * (E * (24 * F + 10 * E)) := by ring
      _ ≤ 4 * P.halfSides ^ 2 * P.edgeStripSum * (cE * (24 * cF + 10 * cE) * n ^ 2) :=
          Nat.mul_le_mul_left _ hlin
      _ = 4 * P.halfSides ^ 2 * P.edgeStripSum * cE * (24 * cF + 10 * cE) * n ^ 2 := by ring
  have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h1 h2) h3) h4) h5) h6
  calc (P.slideRatioSum * n * E + 160 * P.halfSides ^ 2 * P.stripCount i₀ * n * F) +
        2 * P.slideRatioSum * E ^ 2 + 4000 * (2 * P.halfSides) ^ 3 * F ^ 2 +
        160 * P.halfSides ^ 2 * P.edgeStripSum * E * F +
        4 * P.halfSides ^ 2 * P.edgeStripSum * E * (24 * F + 10 * E)
      ≤ _ := htot
    _ = _ := by ring

/-- **Conjecture 2** (`\label{conj_fully_parallel}`, `main.tex:91–93`, open conjecture):
For any fully-parallel convex polygon `P` translating in `ℝ³` amidst polyhedral obstacles in
general position with linear feature complexity, the free-space complexity of `P` is `O_P(n²)`. -/
@[expose] def FullyParallelFreeSpaceConjecture : Prop :=
  ∀ (P : FullyParallelPolygon) (cE cF : ℕ), ∃ C : ℕ,
    ∀ scene : ObstacleScene,
      InGeneralPosition P.toRobot scene →
      scene.HasLinearFeatureComplexity cE cF →
      freeSpaceComplexity P.toRobot scene ≤ C * scene.vertexCount ^ 2

/-- **Theorem 1 (Triple Contacts for Unit Square)** (`\label{thm_rect}`, `main.tex:76–78`):
Since a square has only two edge directions, every triple contact of `unitSquareRobot` avoids
three mutually non-parallel edges; hence the total number of triple contacts is `O(n²)`. -/
theorem card_unitSquare_triple_contacts (cE cF : ℕ) :
    ∃ C : ℕ, ∀ scene : ObstacleScene,
      InGeneralPosition FullyParallelPolygon.unitSquareRobot scene →
      scene.HasLinearFeatureComplexity cE cF →
      (TripleContactPlacements FullyParallelPolygon.unitSquareRobot scene).Finite ∧
      (TripleContactPlacements FullyParallelPolygon.unitSquareRobot scene).ncard ≤
        C * scene.vertexCount ^ 2 := by
  rcases card_fullyParallel_triple_contacts_wo_three_nonparallel_edges
    FullyParallelPolygon.unitSquarePolygon cE cF with ⟨C, hC⟩
  refine ⟨C, fun scene hgp hlin => ?_⟩
  have hEq : TripleContactPlacements FullyParallelPolygon.unitSquareRobot scene =
      TripleContactPlacementsWoThreeNonparallelEdges
        FullyParallelPolygon.unitSquareRobot scene := by
    ext v; simp only [mem_tripleContactPlacements_iff,
      mem_tripleContactPlacementsWoThreeNonparallelEdges_iff]
    constructor
    · rintro ⟨hf, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3⟩
      exact ⟨hf, O₁, O₂, O₃, h12, h13, h23,
        FullyParallelPolygon.unitSquareRobot_not_three_nonparallel_edges O₁ O₂ O₃, r1, r2, r3⟩
    · rintro ⟨hf, O₁, O₂, O₃, h12, h13, h23, _, r1, r2, r3⟩
      exact ⟨hf, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3⟩
  rw [hEq]
  exact hC scene hgp hlin

/-- **Theorem 1** (`\label{thm_rect}`, `main.tex:76–78`):
Let `B` be the canonical translating unit square robot in `ℝ³` amidst polyhedral obstacles in
general position with `n` vertices and linear feature complexity (`|E| ≤ cE * n`, `|F| ≤ cF * n`).
Then the full free-space complexity `freeSpaceComplexity B scene` is `O(n²)`. -/
theorem card_unitSquare_freeSpaceComplexity (cE cF : ℕ) :
    ∃ C : ℕ, ∀ scene : ObstacleScene,
      InGeneralPosition FullyParallelPolygon.unitSquareRobot scene →
      scene.HasLinearFeatureComplexity cE cF →
      freeSpaceComplexity FullyParallelPolygon.unitSquareRobot scene ≤
        C * scene.vertexCount ^ 2 := by
  classical
  rcases card_unitSquare_triple_contacts cE cF with ⟨C₃, hC₃⟩
  let P := FullyParallelPolygon.unitSquarePolygon
  let B := FullyParallelPolygon.unitSquareRobot
  have hVcard : B.vertices.card ≤ 4 := by
    have hsub : B.vertices ⊆ Finset.univ.image (fun m => embedXZ (P.verts m)) := by
      intro x hx; rcases (P.mem_toRobot_vertices x).mp hx with ⟨m, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by
        rw [Finset.card_univ, Fintype.card_fin]
        simp [P, FullyParallelPolygon.unitSquarePolygon_halfSides]))
  have hEcard : B.edges.card ≤ 4 := by
    have hsub : B.edges ⊆ Finset.univ.image P.robotEdge := by
      intro e he; rcases (P.mem_toRobot_edges e).mp he with ⟨m, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by
        rw [Finset.card_univ, Fintype.card_fin]
        simp [P, FullyParallelPolygon.unitSquarePolygon_halfSides]))
  have hFcard : B.faces.card ≤ 1 := by
    have hfeq : B.faces = {P.robotFace} := P.toRobot_faces
    rw [hfeq]; simp
  let Ks : ℕ := 4 * cE + 4
  let Kg : ℕ := 4 * cF + 4 * cE + 1
  refine ⟨36 * C₃ + 36 * (Ks * Kg) + 36 * 4 + 5 * Ks + 5 * Kg ^ 2 + Kg, fun scene hgp hlin => ?_⟩
  rcases hC₃ scene hgp hlin with ⟨htfin, htcard⟩
  have htcard' : (TripleContactPlacements B scene).ncard ≤ C₃ * scene.vertexCount ^ 2 := htcard
  have hcx := card_freeSpaceComplexity_le B scene hgp P.toRobot_faces_nonempty
    P.toRobot_faces_par_disjoint htfin
  set n := scene.vertexCount
  have hElin : scene.edgeCount ≤ cE * n := hlin.1
  have hFlin : scene.faceCount ≤ cF * n := hlin.2
  by_cases hn0 : n = 0
  · have hE0 : scene.edgeCount = 0 := by rw [hn0, mul_zero] at hElin; omega
    have hF0 : scene.faceCount = 0 := by rw [hn0, mul_zero] at hFlin; omega
    have ht0 : (TripleContactPlacements B scene).ncard = 0 := by
      change (TripleContactPlacements B scene).ncard ≤ C₃ * n ^ 2 at htcard'
      rw [hn0, sq, mul_zero, mul_zero] at htcard'; omega
    dsimp only at hcx
    rw [hn0, hE0, hF0, ht0] at hcx
    simpa [B, hn0] using hcx
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_le_sq : n ≤ n ^ 2 := by
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left n hn1
        _ = n ^ 2 := (sq n).symm
    let S_sing := B.vertices.card * scene.edgeCount + B.edges.card * n
    let G := B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount + B.faces.card * n
    have hS_le : S_sing ≤ Ks * n := by
      calc S_sing ≤ 4 * (cE * n) + 4 * n :=
            Nat.add_le_add (Nat.mul_le_mul hVcard hElin) (Nat.mul_le_mul_right n hEcard)
        _ = Ks * n := by dsimp only [Ks]; ring
    have hG_le : G ≤ Kg * n := by
      calc G ≤ 4 * (cF * n) + 4 * (cE * n) + 1 * n :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hVcard hFlin)
              (Nat.mul_le_mul hEcard hElin)) (Nat.mul_le_mul_right n hFcard)
        _ = Kg * n := by dsimp only [Kg]; ring
    have hSG : S_sing * G ≤ Ks * Kg * n ^ 2 := by
      calc S_sing * G ≤ (Ks * n) * (Kg * n) := Nat.mul_le_mul hS_le hG_le
        _ = Ks * Kg * n ^ 2 := by ring
    have hG2 : G ^ 2 ≤ Kg ^ 2 * n ^ 2 := by
      calc G ^ 2 = G * G := sq G
        _ ≤ (Kg * n) * (Kg * n) := Nat.mul_le_mul hG_le hG_le
        _ = Kg ^ 2 * n ^ 2 := by ring
    have hVn : B.vertices.card * n ≤ 4 * n ^ 2 := by
      calc B.vertices.card * n ≤ 4 * n := Nat.mul_le_mul_right n hVcard
        _ ≤ 4 * n ^ 2 := Nat.mul_le_mul_left 4 hn_le_sq
    have hSn2 : S_sing ≤ Ks * n ^ 2 := hS_le.trans (Nat.mul_le_mul_left Ks hn_le_sq)
    have hGn2 : G ≤ Kg * n ^ 2 := hG_le.trans (Nat.mul_le_mul_left Kg hn_le_sq)
    have hcx' : freeSpaceComplexity B scene ≤
        36 * (TripleContactPlacements B scene).ncard +
        36 * (S_sing * G) + 36 * (B.vertices.card * n) +
        5 * S_sing + 5 * G ^ 2 + G := hcx
    have htcard'' : (TripleContactPlacements B scene).ncard ≤ C₃ * n ^ 2 := htcard'
    calc freeSpaceComplexity B scene
        ≤ 36 * (C₃ * n ^ 2) + 36 * (Ks * Kg * n ^ 2) + 36 * (4 * n ^ 2) +
            5 * (Ks * n ^ 2) + 5 * (Kg ^ 2 * n ^ 2) + Kg * n ^ 2 := by
          have := Nat.mul_le_mul_left 36 htcard''
          have := Nat.mul_le_mul_left 36 hSG
          have := Nat.mul_le_mul_left 36 hVn
          have := Nat.mul_le_mul_left 5 hSn2
          have := Nat.mul_le_mul_left 5 hG2
          omega
      _ = (36 * C₃ + 36 * (Ks * Kg) + 36 * 4 + 5 * Ks + 5 * Kg ^ 2 + Kg) * n ^ 2 := by ring

/-- **Theorem 1 (Affine-Invariant Parallelogram Form)** (`main.tex:70, 76–78`):
By affine invariance, for *any* affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`, the free-space
complexity of the translating square, rectangle, or parallelogram `unitSquareRobot.mapAffine φ`
amidst polyhedral obstacles in general position with linear feature complexity is `O(n²)` with a
universal constant independent of both `φ` and `scene`. -/
theorem card_parallelogram_freeSpaceComplexity (cE cF : ℕ) :
    ∃ C : ℕ, ∀ (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene),
      InGeneralPosition (FullyParallelPolygon.unitSquareRobot.mapAffine φ) scene →
      scene.HasLinearFeatureComplexity cE cF →
      freeSpaceComplexity (FullyParallelPolygon.unitSquareRobot.mapAffine φ) scene ≤
        C * scene.vertexCount ^ 2 := by
  rcases card_unitSquare_freeSpaceComplexity cE cF with ⟨C, hC⟩
  refine ⟨C, fun φ scene hgp hlin => ?_⟩
  let scene' := scene.mapAffine φ.symm
  have hgp' : InGeneralPosition FullyParallelPolygon.unitSquareRobot scene' := by
    have h := hgp.mapAffine φ.symm
    rwa [ConvexPolyhedralRobot.mapAffine_symm_mapAffine] at h
  have hlin' : scene'.HasLinearFeatureComplexity cE cF := by
    rw [ObstacleScene.hasLinearFeatureComplexity_iff]
    dsimp only [scene']
    rw [ObstacleScene.vertexCount_mapAffine, ObstacleScene.edgeCount_mapAffine,
      ObstacleScene.faceCount_mapAffine]
    exact hlin
  have hcx : freeSpaceComplexity (FullyParallelPolygon.unitSquareRobot.mapAffine φ) scene =
      freeSpaceComplexity FullyParallelPolygon.unitSquareRobot scene' := by
    have h := freeSpaceComplexity_mapAffine φ.symm
      (FullyParallelPolygon.unitSquareRobot.mapAffine φ) scene
    rw [ConvexPolyhedralRobot.mapAffine_symm_mapAffine] at h
    exact h.symm
  rw [hcx]
  have hv : scene'.vertexCount = scene.vertexCount := ObstacleScene.vertexCount_mapAffine _ _
  rw [← hv]
  exact hC scene' hgp' hlin'

end

end Papers.arxiv_2510_22386
