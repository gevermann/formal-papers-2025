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

public import Papers.arxiv_2510_22386.WitnessCube
public import Papers.arxiv_2510_22386.WitnessHexagon

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consolidated Non-Degenerate Joint-Hypothesis Witnesses

This module completes unconditional non-vacuity witnesses (under standard Lean axioms) for every
headline theorem of `arXiv:2510.22386` on genuine, non-degenerate geometric configurations:

* **Unit Square** (`witnessSquare_inGeneralPosition`): transfers `InGeneralPosition` from
  `unitCubeRobot` to `FullyParallelPolygon.unitSquareRobot` on `witnessTetScene` (**Theorem 1**,
  **Lemma 9**, **Lemma 10**, **Section 2 complexity reduction**).
* **Polyhedron & Triangle** (`witnessCube_polyhedralTripleGP`, `witnessTri`,
  `witnessTri_triangularGP`): witnesses for **Lemma 7** and **Corollary 8**.
* **Affine Shear** (`witnessShear`, `witnessParallelogram_inGeneralPosition`,
  `witnessParallelepiped_inGeneralPosition`): genuine non-isometric parallelogram and
  parallelepiped witnesses for the affine-invariant forms of **Theorem 1** and **Theorem 4**.
* **Free Placements**: explicit collision-free placement `mkPoint3 10 10 10` for all four robots.
* **Planar Segment Envelopes** (`witnessSegsA`, `witnessSegsB`, `witnessSegsBInt`): concrete
  non-empty-intersection witnesses for **Remark (Section 3)**, **Lemma 5**, and **Lemma 6**
  (with `witnessSegsBInt` genuinely non-disjoint to witness the full generality of **Lemma 6**).
* **Consolidated Joint Witness** (`all_headline_theorems_nonvacuous`): instantiates all main
  bounds simultaneously on non-degenerate witnesses.
-/

namespace Papers.arxiv_2510_22386

open Set Finset

public section

/-! ### 1. Unit Square General Position via Subcomplex Transfer from the Unit Cube -/

private lemma unitSquareVert_eq
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    FullyParallelPolygon.unitSquarePolygon.verts i =
      match i.val with
      | 0 => mkPoint2 0 0
      | 1 => mkPoint2 1 0
      | 2 => mkPoint2 1 1
      | _ => mkPoint2 0 1 := by
  fin_cases i <;>
    exact (FullyParallelPolygon.unitSquarePolygon_verts_eq _).trans rfl

private lemma unitSquareVert_mem_cube
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    embedXZ (FullyParallelPolygon.unitSquarePolygon.verts i) ∈ unitCubeRobot.vertices := by
  rw [mem_unitCubeRobot_vertices]
  fin_cases i
  · exact ⟨0, 0, 0, by apply point3_ext <;> simp [unitSquareVert_eq]⟩
  · exact ⟨1, 0, 0, by apply point3_ext <;> simp [unitSquareVert_eq]⟩
  · exact ⟨1, 0, 1, by apply point3_ext <;> simp [unitSquareVert_eq]⟩
  · exact ⟨0, 0, 1, by apply point3_ext <;> simp [unitSquareVert_eq]⟩

private noncomputable def sqEdgeCube
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) : RobotEdge :=
  match i.val with
  | 0 => cubeEdge 0 0 0
  | 1 => cubeEdge 2 1 0
  | 2 => cubeEdge 0 0 1
  | _ => cubeEdge 2 0 0

private lemma sqEdgeCube_mem
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    sqEdgeCube i ∈ unitCubeRobot.edges := by
  rw [mem_unitCubeRobot_edges]
  fin_cases i
  · exact ⟨0, 0, 0, rfl⟩
  · exact ⟨2, 1, 0, rfl⟩
  · exact ⟨0, 0, 1, rfl⟩
  · exact ⟨2, 0, 0, rfl⟩

private lemma sqEdgeCube_eq_or_swap
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    (sqEdgeCube i = FullyParallelPolygon.unitSquarePolygon.robotEdge i) ∨
    ((sqEdgeCube i).a = (FullyParallelPolygon.unitSquarePolygon.robotEdge i).b ∧
     (sqEdgeCube i).b = (FullyParallelPolygon.unitSquarePolygon.robotEdge i).a) := by
  fin_cases i
  · left; apply RobotEdge.ext <;> (apply point3_ext <;> (
      simp only [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
        unitSquareVert_eq, FullyParallelPolygon.nextIdx_eq];
      simp [sqEdgeCube, cubeEdge_a, cubeEdge_b, FullyParallelPolygon.unitSquarePolygon_halfSides]))
  · left; apply RobotEdge.ext <;> (apply point3_ext <;> (
      simp only [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
        unitSquareVert_eq, FullyParallelPolygon.nextIdx_eq];
      simp [sqEdgeCube, cubeEdge_a, cubeEdge_b, FullyParallelPolygon.unitSquarePolygon_halfSides]))
  · right; constructor <;> (apply point3_ext <;> (
      simp only [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
        unitSquareVert_eq, FullyParallelPolygon.nextIdx_eq];
      simp [sqEdgeCube, cubeEdge_a, cubeEdge_b, FullyParallelPolygon.unitSquarePolygon_halfSides]))
  · right; constructor <;> (apply point3_ext <;> (
      simp only [FullyParallelPolygon.robotEdge_a, FullyParallelPolygon.robotEdge_b,
        unitSquareVert_eq, FullyParallelPolygon.nextIdx_eq];
      simp [sqEdgeCube, cubeEdge_a, cubeEdge_b, FullyParallelPolygon.unitSquarePolygon_halfSides]))

private lemma sqEdgeCube_toSet
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    (sqEdgeCube i).toSet = (FullyParallelPolygon.unitSquarePolygon.robotEdge i).toSet := by
  rcases sqEdgeCube_eq_or_swap i with h | ⟨ha, hb⟩
  · rw [h]
  · simp only [RobotEdge.toSet_eq_segment, ha, hb, segment_symm]

private lemma sqEdgeCube_openSet
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    (sqEdgeCube i).openSet = (FullyParallelPolygon.unitSquarePolygon.robotEdge i).openSet := by
  rcases sqEdgeCube_eq_or_swap i with h | ⟨ha, hb⟩
  · rw [h]
  · simp only [RobotEdge.openSet_eq_openSegment, ha, hb, openSegment_symm]

private lemma sqEdgeCube_dir
    (i : Fin (2 * FullyParallelPolygon.unitSquarePolygon.halfSides)) :
    (sqEdgeCube i).dir = (FullyParallelPolygon.unitSquarePolygon.robotEdge i).dir ∨
    (sqEdgeCube i).dir = -(FullyParallelPolygon.unitSquarePolygon.robotEdge i).dir := by
  rcases sqEdgeCube_eq_or_swap i with h | ⟨ha, hb⟩
  · left; rw [h]
  · right; simp only [RobotEdge.dir_eq_sub, ha, hb]; abel

private lemma sqEdgeCube_inj : Function.Injective sqEdgeCube := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (
    have h0 := congrArg (fun e : RobotEdge => e.a 0) hij
    have h2 := congrArg (fun e : RobotEdge => e.a 2) hij
    have hd := congrArg (fun e : RobotEdge => e.dir 0) hij
    simp [sqEdgeCube, cubeEdge_a, cubeEdge_b, RobotEdge.dir_eq_sub]
      at h0 h2 hd)

private lemma sqFace_relint_eq :
    FullyParallelPolygon.unitSquarePolygon.robotFace.relint = (cubeFace 1 0).relint := by
  ext p
  rw [FullyParallelPolygon.robotFace_relint]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [FullyParallelPolygon.unitSquarePolygon.mem_interior_body2D_iff] at hq
    have h0 := hq ⟨0, by decide⟩; have h1 := hq ⟨1, by decide⟩
    have h2 := hq ⟨2, by decide⟩; have h3 := hq ⟨3, by decide⟩
    simp only [FullyParallelPolygon.edgeVec_eq_sub, unitSquareVert_eq,
      FullyParallelPolygon.nextIdx_eq] at h0 h1 h2 h3
    simp [FullyParallelPolygon.unitSquarePolygon_halfSides, det2_eq_coords] at h0 h1 h2 h3
    refine ⟨by simp , ?_, ?_⟩
    · simp only [axisNext_one, embedXZ_apply_two, Set.mem_Ioo]; constructor <;> linarith
    · simp only [axisPrev_one, embedXZ_apply_zero, Set.mem_Ioo]; constructor <;> linarith
  · rintro ⟨hp1, hp2, hp0⟩
    simp only [bitVal_zero, axisNext_one, axisPrev_one, Set.mem_Ioo] at hp1 hp2 hp0
    have hp1' : p 1 = 0 := by simpa using hp1
    refine ⟨mkPoint2 (p 0) (p 2), ?_,
      point3_ext (by simp ) (by simpa  using hp1'.symm) (by simp )⟩
    rw [FullyParallelPolygon.unitSquarePolygon.mem_interior_body2D_iff]
    intro i
    fin_cases i <;> (
      simp only [FullyParallelPolygon.edgeVec_eq_sub, unitSquareVert_eq,
        FullyParallelPolygon.nextIdx_eq];
      simp [FullyParallelPolygon.unitSquarePolygon_halfSides, det2_eq_coords]) <;>
      linarith

private lemma sqFace_normal_eq :
    FullyParallelPolygon.unitSquarePolygon.robotFace.normal = (cubeFace 1 0).normal := by
  apply point3_ext <;> simp [FullyParallelPolygon.robotFace_normal]

private lemma sqFace_origin_eq :
    FullyParallelPolygon.unitSquarePolygon.robotFace.origin = (cubeFace 1 0).origin := by
  apply point3_ext <;> simp [FullyParallelPolygon.robotFace_origin]

private noncomputable def sqSpecToCube
    (O : GenericContactSpec FullyParallelPolygon.unitSquareRobot witnessTetScene) :
    GenericContactSpec unitCubeRobot witnessTetScene :=
  match O with
  | .vertex p hp T hT =>
      .vertex p (by
        rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p).mp hp with ⟨i, rfl⟩
        exact unitSquareVert_mem_cube i) T hT
  | .edge eB heB eC heC =>
      let i := Classical.choose ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp
        heB)
      .edge (sqEdgeCube i) (sqEdgeCube_mem i) eC heC
  | .face _ _ q hq =>
      .face (cubeFace 1 0) ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩) q hq

private lemma sqSpecToCube_inj : Function.Injective sqSpecToCube := by
  intro O₁ O₂ h
  cases O₁ with
  | vertex p₁ hp₁ T₁ hT₁ =>
      cases O₂ with
      | vertex p₂ hp₂ T₂ hT₂ =>
          simp only [sqSpecToCube, GenericContactSpec.vertex.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | edge _ _ _ _ => simp [sqSpecToCube] at h
      | face _ _ _ _ => simp [sqSpecToCube] at h
  | edge e₁ he₁ eC₁ heC₁ =>
      cases O₂ with
      | vertex _ _ _ _ => simp [sqSpecToCube] at h
      | face _ _ _ _ => simp [sqSpecToCube] at h
      | edge e₂ he₂ eC₂ heC₂ =>
          simp only [sqSpecToCube, GenericContactSpec.edge.injEq] at h
          rcases h with ⟨heq, rfl⟩
          have hi := sqEdgeCube_inj heq
          have h1 := Classical.choose_spec
            ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₁).mp he₁)
          have h2 := Classical.choose_spec
            ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₂).mp he₂)
          have he12 : e₁ = e₂ := h1.symm.trans (hi ▸ h2)
          subst he12; rfl
  | face F₁ hF₁ q₁ hq₁ =>
      cases O₂ with
      | vertex _ _ _ _ => simp [sqSpecToCube] at h
      | edge _ _ _ _ => simp [sqSpecToCube] at h
      | face F₂ hF₂ q₂ hq₂ =>
          simp only [sqSpecToCube, GenericContactSpec.face.injEq] at h
          rcases h with ⟨_, rfl⟩
          have h1 : F₁ = FullyParallelPolygon.unitSquarePolygon.robotFace := by
            rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF₁
            rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF₁
            exact Finset.mem_singleton.mp hF₁
          have h2 : F₂ = FullyParallelPolygon.unitSquarePolygon.robotFace := by
            rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF₂
            rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF₂
            exact Finset.mem_singleton.mp hF₂
          subst h1; subst h2; rfl

private lemma sqSpecToCube_strict
    {O : GenericContactSpec FullyParallelPolygon.unitSquareRobot witnessTetScene} {v : Point3}
    (h : RealizesStrictContact O v) : RealizesStrictContact (sqSpecToCube O) v := by
  cases O with
  | vertex p hp T hT => exact h
  | edge eB heB eC heC =>
      dsimp only [sqSpecToCube]
      rw [realizesStrictContact_edge] at h ⊢
      have hspec := Classical.choose_spec
        ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp heB)
      rw [sqEdgeCube_openSet, hspec]
      exact h
  | face F hF q hq =>
      dsimp only [sqSpecToCube]
      rw [realizesStrictContact_face]
      have hFeq : F = FullyParallelPolygon.unitSquarePolygon.robotFace := by
        rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF
        rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF
        exact Finset.mem_singleton.mp hF
      subst hFeq
      rw [realizesStrictContact_face, sqFace_relint_eq] at h
      exact h

private noncomputable def sqSinglyToCube
    (D : SinglyDegenerateSpec FullyParallelPolygon.unitSquareRobot witnessTetScene) :
    SinglyDegenerateSpec unitCubeRobot witnessTetScene :=
  match D with
  | .vertexEdge p hp eC heC =>
      .vertexEdge p (by
        rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p).mp hp with ⟨i, rfl⟩
        exact unitSquareVert_mem_cube i) eC heC
  | .edgeVertex eB heB q hq =>
      let i := Classical.choose ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp
        heB)
      .edgeVertex (sqEdgeCube i) (sqEdgeCube_mem i) q hq

private lemma sqSinglyToCube_inj : Function.Injective sqSinglyToCube := by
  intro D₁ D₂ h
  cases D₁ with
  | vertexEdge p₁ hp₁ eC₁ heC₁ =>
      cases D₂ with
      | vertexEdge p₂ hp₂ eC₂ heC₂ =>
          simp only [sqSinglyToCube, SinglyDegenerateSpec.vertexEdge.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | edgeVertex _ _ _ _ => simp [sqSinglyToCube] at h
  | edgeVertex e₁ he₁ q₁ hq₁ =>
      cases D₂ with
      | vertexEdge _ _ _ _ => simp [sqSinglyToCube] at h
      | edgeVertex e₂ he₂ q₂ hq₂ =>
          simp only [sqSinglyToCube, SinglyDegenerateSpec.edgeVertex.injEq] at h
          rcases h with ⟨heq, rfl⟩
          have hi := sqEdgeCube_inj heq
          have h1 := Classical.choose_spec
            ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₁).mp he₁)
          have h2 := Classical.choose_spec
            ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₂).mp he₂)
          have he12 : e₁ = e₂ := h1.symm.trans (hi ▸ h2)
          subst he12; rfl

private lemma sqSinglyToCube_closed
    {D : SinglyDegenerateSpec FullyParallelPolygon.unitSquareRobot witnessTetScene} {v : Point3}
    (h : RealizesClosedSinglyDeg D v) : RealizesClosedSinglyDeg (sqSinglyToCube D) v := by
  cases D with
  | vertexEdge p hp eC heC => exact h
  | edgeVertex eB heB q hq =>
      dsimp only [sqSinglyToCube]
      rw [realizesClosedSinglyDeg_edgeVertex] at h ⊢
      have hspec := Classical.choose_spec
        ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp heB)
      rw [sqEdgeCube_toSet, hspec]; exact h

private lemma sqSinglyToCube_strict
    {D : SinglyDegenerateSpec FullyParallelPolygon.unitSquareRobot witnessTetScene} {v : Point3}
    (h : RealizesStrictSinglyDeg D v) : RealizesStrictSinglyDeg (sqSinglyToCube D) v := by
  cases D with
  | vertexEdge p hp eC heC => exact h
  | edgeVertex eB heB q hq =>
      dsimp only [sqSinglyToCube]
      rw [realizesStrictSinglyDeg_edgeVertex] at h ⊢
      have hspec := Classical.choose_spec
        ((FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp heB)
      rw [sqEdgeCube_openSet, hspec]; exact h

/-- **Joint General Position Witness for the Unit Square** (`Theorem 1`, `Lemma 9`, `Lemma 10`):
`FullyParallelPolygon.unitSquareRobot` and `witnessTetScene` satisfy all 17 standing conditions of
`InGeneralPosition`. -/
theorem witnessSquare_inGeneralPosition :
    InGeneralPosition FullyParallelPolygon.unitSquareRobot witnessTetScene where
  face_not_parallel_robotEdge := by
    intro T hT e he
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e).mp he with ⟨i, rfl⟩
    have h := witnessCube_inGeneralPosition.face_not_parallel_robotEdge T hT (sqEdgeCube i)
      (sqEdgeCube_mem i)
    rcases sqEdgeCube_dir i with hd | hd
    · rwa [hd] at h
    · rw [hd, inner_neg_right, neg_ne_zero] at h; exact h
  edge_not_parallel_robotEdge := by
    intro eC heC eB heB
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp heB with ⟨i, rfl⟩
    have h := witnessCube_inGeneralPosition.edge_not_parallel_robotEdge eC heC (sqEdgeCube i)
      (sqEdgeCube_mem i)
    rcases sqEdgeCube_dir i with hd | hd
    · rwa [hd] at h
    · rw [hd, w_cross3_neg_right, neg_ne_zero] at h
      exact h
  edge_not_parallel_robotFace := by
    intro e he F hF
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF
    rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF
    rw [Finset.mem_singleton.mp hF, sqFace_normal_eq]
    exact witnessCube_inGeneralPosition.edge_not_parallel_robotFace e he (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩)
  face_not_parallel_robotFace := by
    intro T hT F hF
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF
    rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF
    rw [Finset.mem_singleton.mp hF, sqFace_normal_eq]
    exact witnessCube_inGeneralPosition.face_not_parallel_robotFace T hT (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩)
  chord_not_parallel_face := by
    intro p₁ hp₁ p₂ hp₂ hne T hT
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
    exact witnessCube_inGeneralPosition.chord_not_parallel_face _ (unitSquareVert_mem_cube i₁)
      _ (unitSquareVert_mem_cube i₂) hne T hT
  distinct_face_slices_nonparallel := by
    intro F hF T₁ hT₁ T₂ hT₂ hne
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF
    rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF
    rw [Finset.mem_singleton.mp hF, sqFace_normal_eq]
    exact witnessCube_inGeneralPosition.distinct_face_slices_nonparallel (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩) T₁ hT₁ T₂ hT₂ hne
  face_verts_distinct_height := by
    intro F hF T hT
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF
    rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF
    rw [Finset.mem_singleton.mp hF, sqFace_normal_eq]
    exact witnessCube_inGeneralPosition.face_verts_distinct_height (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩) T hT
  three_vertex_plane_gp := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₀).mp hp₀ with ⟨i₀, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
    exact witnessCube_inGeneralPosition.three_vertex_plane_gp _ (unitSquareVert_mem_cube i₀)
      _ (unitSquareVert_mem_cube i₁) _ (unitSquareVert_mem_cube i₂) h01 h02 h12
  edge_proj_nonparallel := by
    intro eB heB e₁ he₁ e₂ he₂ hne
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB).mp heB with ⟨i, rfl⟩
    have h := witnessCube_inGeneralPosition.edge_proj_nonparallel (sqEdgeCube i) (sqEdgeCube_mem i)
      e₁ he₁ e₂ he₂ hne
    rcases sqEdgeCube_dir i with hd | hd
    · rwa [hd] at h
    · rw [hd, show det3 e₁.dir e₂.dir (-(FullyParallelPolygon.unitSquarePolygon.robotEdge i).dir) =
        -det3 e₁.dir e₂.dir (FullyParallelPolygon.unitSquarePolygon.robotEdge i).dir by
        simp only [det3_eq_coords, PiLp.neg_apply]; ring, neg_ne_zero] at h
      exact h
  distinct_verts_distinct_face_plane := by
    intro F₁ hF₁ F₂ hF₂ hpar q₁ hq₁ q₂ hq₂ hne
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot] at hF₁ hF₂
    rw [FullyParallelPolygon.unitSquarePolygon.toRobot_faces] at hF₁ hF₂
    rw [Finset.mem_singleton.mp hF₁, Finset.mem_singleton.mp hF₂, sqFace_normal_eq,
      sqFace_origin_eq]
    exact witnessCube_inGeneralPosition.distinct_verts_distinct_face_plane (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩) (cubeFace 1 0)
      ((mem_unitCubeRobot_faces _).mpr ⟨1, 0, rfl⟩) (by simp [areParallel3_iff, w_cross3_self])
      q₁ hq₁ q₂ hq₂ hne
  three_vertex_unique := by
    intro p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12 T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₀).mp hp₀ with ⟨i₀, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
    exact witnessCube_inGeneralPosition.three_vertex_unique _ (unitSquareVert_mem_cube i₀)
      _ (unitSquareVert_mem_cube i₁) _ (unitSquareVert_mem_cube i₂) h01 h02 h12
      T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12
  three_strict_generic_unique := fun O₁ O₂ O₃ h12 h13 h23 v₁ hv₁ v₂ hv₂ =>
    witnessCube_inGeneralPosition.three_strict_generic_unique
      (sqSpecToCube O₁) (sqSpecToCube O₂) (sqSpecToCube O₃)
      (fun h => h12 (sqSpecToCube_inj h)) (fun h => h13 (sqSpecToCube_inj h))
      (fun h => h23 (sqSpecToCube_inj h))
      ⟨sqSpecToCube_strict hv₁.1, sqSpecToCube_strict hv₁.2.1, sqSpecToCube_strict hv₁.2.2⟩
      ⟨sqSpecToCube_strict hv₂.1, sqSpecToCube_strict hv₂.2.1, sqSpecToCube_strict hv₂.2.2⟩
  singly_deg_generic_unique := fun D O v₁ hv₁ v₂ hv₂ =>
    witnessCube_singly_deg_generic_unique_strong (sqSinglyToCube D) (sqSpecToCube O)
      ⟨sqSinglyToCube_closed hv₁.2.1, sqSpecToCube_strict hv₁.2.2⟩
      ⟨sqSinglyToCube_closed hv₂.2.1, sqSpecToCube_strict hv₂.2.2⟩
  no_four_strict_generic := fun v O₁ O₂ O₃ O₄ h12 h13 h14 h23 h24 h34 ⟨r1, r2, r3, r4⟩ =>
    witnessCube_inGeneralPosition.no_four_strict_generic v
      (sqSpecToCube O₁) (sqSpecToCube O₂) (sqSpecToCube O₃) (sqSpecToCube O₄)
      (fun h => h12 (sqSpecToCube_inj h)) (fun h => h13 (sqSpecToCube_inj h))
      (fun h => h14 (sqSpecToCube_inj h)) (fun h => h23 (sqSpecToCube_inj h))
      (fun h => h24 (sqSpecToCube_inj h)) (fun h => h34 (sqSpecToCube_inj h))
      ⟨sqSpecToCube_strict r1, sqSpecToCube_strict r2, sqSpecToCube_strict r3,
        sqSpecToCube_strict r4⟩
  parallel_edges_not_same_obstacle_edge := by
    intro e₁ he₁ e₂ he₂ hne hpar eC heC
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₁).mp he₁ with ⟨i₁, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges e₂).mp he₂ with ⟨i₂, rfl⟩
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
    have hcube := witnessCube_inGeneralPosition.parallel_edges_not_same_obstacle_edge
      (sqEdgeCube i₁) (sqEdgeCube_mem i₁) (sqEdgeCube i₂) (sqEdgeCube_mem i₂)
      (fun h => hi (sqEdgeCube_inj h))
      (by
        rcases sqEdgeCube_dir i₁ with h1 | h1 <;> rcases sqEdgeCube_dir i₂ with h2 | h2
        · simpa [areParallel3_iff, h1, h2] using hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_right, neg_eq_zero]; exact hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_left, neg_eq_zero]; exact hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_left, w_cross3_neg_right, neg_neg]; exact hpar)
      eC heC
    have habs : |det3 ((FullyParallelPolygon.unitSquarePolygon.robotEdge i₂).a -
        (FullyParallelPolygon.unitSquarePolygon.robotEdge i₁).a)
        (FullyParallelPolygon.unitSquarePolygon.robotEdge i₁).dir eC.dir| =
        |det3 ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a) (sqEdgeCube i₁).dir eC.dir| := by
      have hsub : ∃ c : ℝ,
          ((FullyParallelPolygon.unitSquarePolygon.robotEdge i₂).a -
            (FullyParallelPolygon.unitSquarePolygon.robotEdge i₁).a) =
          ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a) + c • (sqEdgeCube i₁).dir := by
        have hpar' : i₂ = FullyParallelPolygon.unitSquarePolygon.oppIdx i₁ := by
          rcases (FullyParallelPolygon.unitSquarePolygon.robotEdge_parallel_iff i₁ i₂).mp hpar
            with rfl | h
          · exact absurd rfl hi
          · exact h
        subst hpar'
        fin_cases i₁
        · exact ⟨1, by apply point3_ext <;> (
            simp only [FullyParallelPolygon.robotEdge_a, unitSquareVert_eq, sqEdgeCube,
              FullyParallelPolygon.oppIdx_eq];
            simp [cubeEdge_a, cubeEdge_b, RobotEdge.dir_eq_sub,
              FullyParallelPolygon.unitSquarePolygon_halfSides])⟩
        · exact ⟨1, by apply point3_ext <;> (
            simp only [FullyParallelPolygon.robotEdge_a, unitSquareVert_eq, sqEdgeCube,
              FullyParallelPolygon.oppIdx_eq];
            simp [cubeEdge_a, cubeEdge_b, RobotEdge.dir_eq_sub,
              FullyParallelPolygon.unitSquarePolygon_halfSides])⟩
        · exact ⟨-1, by apply point3_ext <;> (
            simp only [FullyParallelPolygon.robotEdge_a, unitSquareVert_eq, sqEdgeCube,
              FullyParallelPolygon.oppIdx_eq];
            simp [cubeEdge_a, cubeEdge_b, RobotEdge.dir_eq_sub,
              FullyParallelPolygon.unitSquarePolygon_halfSides])⟩
        · exact ⟨-1, by apply point3_ext <;> (
            simp only [FullyParallelPolygon.robotEdge_a, unitSquareVert_eq, sqEdgeCube,
              FullyParallelPolygon.oppIdx_eq];
            simp [cubeEdge_a, cubeEdge_b, RobotEdge.dir_eq_sub,
              FullyParallelPolygon.unitSquarePolygon_halfSides])⟩
      rcases hsub with ⟨c, hc⟩
      rw [hc]
      rcases sqEdgeCube_dir i₁ with hd | hd
      · rw [← hd, show det3 ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a + c • (sqEdgeCube i₁).dir)
          (sqEdgeCube i₁).dir eC.dir =
          det3 ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a) (sqEdgeCube i₁).dir eC.dir by
          simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      · have hd' : (FullyParallelPolygon.unitSquarePolygon.robotEdge i₁).dir =
            -(sqEdgeCube i₁).dir := by rw [hd, neg_neg]
        rw [hd', show det3 ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a + c • (sqEdgeCube i₁).dir)
          (-(sqEdgeCube i₁).dir) eC.dir =
          -det3 ((sqEdgeCube i₂).a - (sqEdgeCube i₁).a) (sqEdgeCube i₁).dir eC.dir by
          simp only [det3_eq_coords, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          ring, abs_neg]
    intro h0; rw [h0, abs_zero] at habs; exact hcube (abs_eq_zero.mp habs.symm)
  nonparallel_edges_contact_planes_nonparallel := by
    intro eB₁ heB₁ eB₂ heB₂ hnp eC₁ heC₁ eC₂ heC₂
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB₁).mp heB₁ with ⟨i₁, rfl⟩
    rcases (FullyParallelPolygon.unitSquarePolygon.mem_toRobot_edges eB₂).mp heB₂ with ⟨i₂, rfl⟩
    have hcube := witnessCube_inGeneralPosition.nonparallel_edges_contact_planes_nonparallel
      (sqEdgeCube i₁) (sqEdgeCube_mem i₁) (sqEdgeCube i₂) (sqEdgeCube_mem i₂)
      (fun hpar => hnp (by
        rcases sqEdgeCube_dir i₁ with h1 | h1 <;> rcases sqEdgeCube_dir i₂ with h2 | h2
        · simpa [areParallel3_iff, h1, h2] using hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_right, neg_eq_zero] at hpar; exact hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_left, neg_eq_zero] at hpar; exact hpar
        · rw [areParallel3_iff, h1, h2, w_cross3_neg_left, w_cross3_neg_right, neg_neg] at hpar
          exact hpar))
      eC₁ heC₁ eC₂ heC₂
    rcases sqEdgeCube_dir i₁ with h1 | h1 <;> rcases sqEdgeCube_dir i₂ with h2 | h2
    · rwa [h1, h2] at hcube
    · rw [h1, h2, w_cross3_neg_right, w_cross3_neg_right, neg_ne_zero] at hcube; exact hcube
    · rw [h1, h2, w_cross3_neg_right, w_cross3_neg_left, neg_ne_zero] at hcube; exact hcube
    · rw [h1, h2, w_cross3_neg_right, w_cross3_neg_right, w_cross3_neg_left, w_cross3_neg_right,
        neg_neg] at hcube
      exact hcube
  no_two_distinct_singly_deg := fun D₁ D₂ hne v _ h1 h2 =>
    witnessCube_no_two_distinct_singly_deg_strong (sqSinglyToCube D₁) (sqSinglyToCube D₂)
      (fun h => hne (sqSinglyToCube_inj h)) v (sqSinglyToCube_strict h1) (sqSinglyToCube_strict h2)

/-! ### 2. Polyhedron, Triangle, Affine Shear, and Free-Placement Witnesses -/

/-- **Corollary 8 General Position Witness**: `unitCubeRobot` and `witnessTetScene` satisfy
`PolyhedralTripleGeneralPosition`. -/
theorem witnessCube_polyhedralTripleGP :
    PolyhedralTripleGeneralPosition unitCubeRobot witnessTetScene := by
  intro p₀ p₁ p₂ hp₀ hp₁ hp₂ h01 h02 h12
  have h3 := witnessCube_inGeneralPosition.three_vertex_plane_gp p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
  refine
    { face_not_parallel_edge := fun T hT =>
        ⟨witnessCube_inGeneralPosition.chord_not_parallel_face p₀ hp₀ p₁ hp₁ h01 T hT,
         witnessCube_inGeneralPosition.chord_not_parallel_face p₀ hp₀ p₂ hp₂ h02 T hT,
         witnessCube_inGeneralPosition.chord_not_parallel_face p₁ hp₁ p₂ hp₂ h12 T hT⟩
      face_not_parallel_plane := h3.1
      distinct_face_slices_nonparallel := h3.2.1
      face_verts_distinct_height := h3.2.2
      three_vertex_unique := fun T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12 =>
        witnessCube_inGeneralPosition.three_vertex_unique p₀ hp₀ p₁ hp₁ p₂ hp₂ h01 h02 h12
          T₀ hT₀ T₁ hT₁ T₂ hT₂ hT01 hT02 hT12 }

/-- Concrete non-degenerate triangular robot `conv{(0,0,0), (1,0,0), (0,1,0)}` for **Lemma 7**. -/
noncomputable def witnessTri : TriangularRobot where
  p₀ := cubeVert 0 0 0
  p₁ := cubeVert 1 0 0
  p₂ := cubeVert 0 1 0
  hnoncol := by
    intro h0
    have h2 := congrArg (fun p : Point3 => p 2) h0
    simp  at h2

/-- **Lemma 7 General Position Witness**: `witnessTri` and `witnessTetScene` satisfy
`TriangularGeneralPosition`. -/
theorem witnessTri_triangularGP : TriangularGeneralPosition witnessTri witnessTetScene :=
  witnessCube_polyhedralTripleGP (cubeVert 0 0 0) (cubeVert 1 0 0) (cubeVert 0 1 0)
    ((mem_unitCubeRobot_vertices _).mpr ⟨0, 0, 0, rfl⟩)
    ((mem_unitCubeRobot_vertices _).mpr ⟨1, 0, 0, rfl⟩)
    ((mem_unitCubeRobot_vertices _).mpr ⟨0, 1, 0, rfl⟩)
    (fun h => by have := congrArg (fun p : Point3 => p 0) h; simp  at this)
    (fun h => by have := congrArg (fun p : Point3 => p 1) h; simp  at this)
    (fun h => by have := congrArg (fun p : Point3 => p 0) h; simp  at this)

/-- A concrete non-isometric affine shear `(x, y, z) ↦ (2x + y + 1, 3y + 2, x + z + 3)` mapping
`unitSquareRobot` to a non-square parallelogram and `unitCubeRobot` to a non-cube parallelepiped. -/
noncomputable def witnessShear : Point3 ≃ᵃ[ℝ] Point3 :=
  let L : Point3 ≃ₗ[ℝ] Point3 :=
    { toFun := fun p => mkPoint3 (2 * p 0 + p 1) (3 * p 1) (p 0 + p 2)
      map_add' := fun a b => by apply point3_ext <;> simp <;> ring
      map_smul' := fun c a => by apply point3_ext <;> simp <;> ring
      invFun := fun q => mkPoint3 ((3 * q 0 - q 1) / 6) (q 1 / 3) (q 2 - (3 * q 0 - q 1) / 6)
      left_inv := fun p => by apply point3_ext <;> simp <;> ring
      right_inv := fun q => by apply point3_ext <;> simp <;> ring }
  L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (mkPoint3 1 2 3))

theorem witnessParallelogram_inGeneralPosition :
    InGeneralPosition (FullyParallelPolygon.unitSquareRobot.mapAffine witnessShear)
      (witnessTetScene.mapAffine witnessShear) :=
  witnessSquare_inGeneralPosition.mapAffine witnessShear

theorem witnessParallelepiped_inGeneralPosition :
    InGeneralPosition (unitCubeRobot.mapAffine witnessShear)
      (witnessTetScene.mapAffine witnessShear) :=
  witnessCube_inGeneralPosition.mapAffine witnessShear

theorem witnessTetScene_mapAffine_linearComplexity :
    (witnessTetScene.mapAffine witnessShear).HasLinearFeatureComplexity 2 1 := by
  rw [ObstacleScene.hasLinearFeatureComplexity_iff]
  rw [ObstacleScene.vertexCount_mapAffine, ObstacleScene.edgeCount_mapAffine,
    ObstacleScene.faceCount_mapAffine]
  exact witnessTetScene_hasLinearFeatureComplexity

/-- Free-placement witness: translating any robot contained in `[0, 3] × ℝ × ℝ` by
`mkPoint3 10 10 10` is strictly collision-free against `witnessTetScene`. -/
private lemma isFree_mkPoint3_ten {B : Set Point3} (hB : ∀ x ∈ B, (0 : ℝ) ≤ x 0) :
    IsFreePlacement B witnessTetScene (mkPoint3 10 10 10) := by
  intro i
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, hxv⟩ hy
  dsimp only at hxv
  have hfr : ∀ z ∈ frontier (witnessTetScene.obstacles i).body, ‖z‖ < (1 : ℝ) / 20 := by
    intro z hz
    rw [(witnessTetScene.obstacles i).frontier_eq_biUnion_faces] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨T, hT, hzT⟩
    have hverts := (witnessTetScene.obstacles i).face_verts_mem T hT
    have hna : ‖T.a‖ < 1 / 20 := by
      rcases (witnessTetScene_mem_allVertices T.a).mp (Set.mem_iUnion.mpr ⟨i, hverts.1⟩) with
        ⟨m, hm⟩
      exact hm ▸ wVert_norm_lt m
    have hnb : ‖T.b‖ < 1 / 20 := by
      rcases (witnessTetScene_mem_allVertices T.b).mp (Set.mem_iUnion.mpr ⟨i, hverts.2.1⟩) with
        ⟨m, hm⟩
      exact hm ▸ wVert_norm_lt m
    have hnc : ‖T.c‖ < 1 / 20 := by
      rcases (witnessTetScene_mem_allVertices T.c).mp (Set.mem_iUnion.mpr ⟨i, hverts.2.2⟩) with
        ⟨m, hm⟩
      exact hm ▸ wVert_norm_lt m
    have hsubT : T.toSet ⊆ Metric.ball (0 : Point3) (1 / 20) := by
      refine convexHull_min ?_ (convex_ball _ _)
      rintro q (rfl | rfl | rfl) <;> (simp only [Metric.mem_ball, dist_zero_right]; assumption)
    have hlt := hsubT hzT
    simp only [Metric.mem_ball, dist_zero_right] at hlt
    exact hlt
  have hynorm : ‖y‖ < (1 : ℝ) / 20 := by
    by_contra hge
    have hge' : (1 : ℝ) / 20 ≤ ‖y‖ := not_lt.mp hge
    have hypos : (0 : ℝ) < ‖y‖ := by linarith
    rcases Metric.isBounded_iff_subset_closedBall 0 |>.mp
        (witnessTetScene.obstacles i).isCompact.isBounded with ⟨R, hR⟩
    set M : ℝ := max 2 ((max R 0 + 1) / ‖y‖)
    have hM1 : (1 : ℝ) ≤ M := le_trans (by norm_num) (le_max_left _ _)
    have hMR : R < M * ‖y‖ := by
      have h1 : (max R 0 + 1) / ‖y‖ ≤ M := le_max_right _ _
      have h2 : max R 0 + 1 ≤ M * ‖y‖ := (div_le_iff₀ hypos).mp h1
      linarith [le_max_left R 0]
    have hMnot : M • y ∉ (witnessTetScene.obstacles i).body := by
      intro hmem
      have hle : ‖M • y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have heq : ‖M • y‖ = M * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    let K := (witnessTetScene.obstacles i).body
    let f : ℝ → Point3 := fun t => t • y
    have hf : Continuous f := continuous_id.smul continuous_const
    have hU : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
    have hV : IsOpen (f ⁻¹' Kᶜ) :=
      (witnessTetScene.obstacles i).isCompact.isClosed.isOpen_compl.preimage hf
    have hnotfr : ∀ t ∈ Icc (1 : ℝ) M, f t ∉ frontier K := by
      intro t ht hft
      have hlt := hfr (f t) hft
      have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
      have htn : ‖f t‖ = t * ‖y‖ := by
        simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [ht.1]
    have hsub : Icc (1 : ℝ) M ⊆ (f ⁻¹' interior K) ∪ (f ⁻¹' Kᶜ) := by
      intro t ht
      by_cases hmem : f t ∈ K
      · left
        have hcl : f t ∈ closure K := subset_closure hmem
        exact by_contra fun hni => hnotfr t ht ⟨hcl, hni⟩
      · exact Or.inr hmem
    have hneU : (Icc (1 : ℝ) M ∩ (f ⁻¹' interior K)).Nonempty :=
      ⟨1, ⟨le_rfl, hM1⟩, by simpa [f, K] using hy⟩
    have hneV : (Icc (1 : ℝ) M ∩ (f ⁻¹' Kᶜ)).Nonempty := ⟨M, ⟨hM1, le_rfl⟩, hMnot⟩
    rcases isPreconnected_Icc _ _ hU hV hsub hneU hneV with ⟨t, _, htU, htV⟩
    exact htV (interior_subset htU)
  have hnorm : |y 0| < 1 / 20 := by
    have hlt := (PiLp.norm_apply_le y 0).trans_lt hynorm
    simpa [Real.norm_eq_abs] using hlt
  have hx0 : 0 ≤ x 0 := hB x hx
  have hy0 : y 0 = x 0 + 10 := by
    have := congrArg (fun p : Point3 => p 0) hxv
    simpa using this.symm
  linarith [(abs_lt.mp hnorm).2]

theorem witnessCube_isFree :
    IsFreePlacement unitCubeRobot.body witnessTetScene (mkPoint3 10 10 10) :=
  isFree_mkPoint3_ten fun x hx => by
    rw [unitCubeRobot_body] at hx
    exact hx.1.1

theorem witnessSquare_isFree :
    IsFreePlacement FullyParallelPolygon.unitSquareRobot.body witnessTetScene (mkPoint3 10 10 10) :=
  isFree_mkPoint3_ten fun x hx => by
    rw [FullyParallelPolygon.unitSquareRobot_eq_toRobot, FullyParallelPolygon.toRobot_body,
      FullyParallelPolygon.unitSquarePolygon_body3D] at hx
    exact hx.1.1

theorem witnessHexagon_isFree :
    IsFreePlacement witnessHexagon.toRobot.body witnessTetScene (mkPoint3 10 10 10) :=
  isFree_mkPoint3_ten fun _ hx => witnessHexagon_x_nonneg hx

theorem witnessTri_isFree :
    IsFreePlacement witnessTri.body witnessTetScene (mkPoint3 10 10 10) :=
  isFree_mkPoint3_ten fun x hx => by
    have hsub : witnessTri.body ⊆ unitCubeRobot.body := by
      rw [TriangularRobot.body_eq_convexHull, unitCubeRobot.body_eq_convexHull]
      refine convexHull_mono ?_
      rintro p (rfl | rfl | rfl)
      · exact Finset.mem_coe.mpr ((mem_unitCubeRobot_vertices _).mpr ⟨0, 0, 0, rfl⟩)
      · exact Finset.mem_coe.mpr ((mem_unitCubeRobot_vertices _).mpr ⟨1, 0, 0, rfl⟩)
      · exact Finset.mem_coe.mpr ((mem_unitCubeRobot_vertices _).mpr ⟨0, 1, 0, rfl⟩)
    have hx' := hsub hx
    rw [unitCubeRobot_body] at hx'
    exact hx'.1.1

/-! ### 3. Planar Envelope Witnesses (Remark, Lemma 5, and Lemma 6) -/

/-- Segment `y = x` on `[0, 2]`. -/
def wSegA1 : NonverticalSegment := ⟨0, 2, 1, 0, by norm_num⟩

/-- Segment `y = x - 2` on `[1, 3]` (parallel and strictly disjoint from `wSegA1`). -/
def wSegA2 : NonverticalSegment := ⟨1, 3, 1, -2, by norm_num⟩

/-- Segment `y = 2 - x` on `[0, 2]`. -/
def wSegB1 : NonverticalSegment := ⟨0, 2, -1, 2, by norm_num⟩

/-- Segment `y = 4 - x` on `[1, 3]` (parallel and strictly disjoint from `wSegB1`). -/
def wSegB2 : NonverticalSegment := ⟨1, 3, -1, 4, by norm_num⟩

/-- Horizontal segment `y = 3/2` on `[0, 3]` intersecting both `wSegB1` and `wSegB2`. -/
noncomputable def wSegB3 : NonverticalSegment := ⟨0, 3, 0, 3 / 2, by norm_num⟩

/-- Pairwise-disjoint planar segment family `{wSegA1, wSegA2}`. -/
noncomputable def witnessSegsA : Finset NonverticalSegment := by
  classical exact {wSegA1, wSegA2}

/-- Pairwise-disjoint planar segment family `{wSegB1, wSegB2}` (for **Lemma 5**). -/
noncomputable def witnessSegsB : Finset NonverticalSegment := by
  classical exact {wSegB1, wSegB2}

/-- Non-disjoint planar segment family `{wSegB1, wSegB2, wSegB3}` (for **Lemma 6**). -/
noncomputable def witnessSegsBInt : Finset NonverticalSegment := by
  classical exact {wSegB1, wSegB2, wSegB3}

private lemma subsingleton_inter_of_slope_ne {s₁ s₂ : NonverticalSegment}
    (hne : s₁.slope ≠ s₂.slope) : (s₁.toSet ∩ s₂.toSet).Subsingleton := by
  intro p hp q hq
  have hx : (s₁.slope - s₂.slope) * (p 0 - q 0) = 0 := by
    have h1 := hp.1.2.symm.trans hp.2.2; have h2 := hq.1.2.symm.trans hq.2.2
    simp only [NonverticalSegment.eval_eq_linear] at h1 h2; linarith
  have hpq0 : p 0 = q 0 := by linarith [(mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)]
  exact point2_ext hpq0 (hp.1.2.trans (by rw [hpq0, ← hq.1.2]))

theorem witnessSegsA_disjoint : PairwiseDisjointSegs witnessSegsA := by
  classical
  intro s₁ hs₁ s₂ hs₂ hne
  simp only [witnessSegsA, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · exact hne rfl
  · have := hp₁.2.symm.trans hp₂.2; simp [wSegA1, wSegA2, NonverticalSegment.eval_eq_linear] at this
  · have := hp₁.2.symm.trans hp₂.2; simp [wSegA1, wSegA2, NonverticalSegment.eval_eq_linear] at this
  · exact hne rfl

theorem witnessSegsB_disjoint : PairwiseDisjointSegs witnessSegsB := by
  classical
  intro s₁ hs₁ s₂ hs₂ hne
  simp only [witnessSegsB, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · exact hne rfl
  · have := hp₁.2.symm.trans hp₂.2; simp [wSegB1, wSegB2, NonverticalSegment.eval_eq_linear] at this
  · have := hp₁.2.symm.trans hp₂.2; simp [wSegB1, wSegB2, NonverticalSegment.eval_eq_linear] at this
  · exact hne rfl

/-- `witnessSegsBInt` genuinely contains intersecting segments (`wSegB1` and `wSegB3` meet at
`(1/2, 3/2)`), witnessing **Lemma 6** strictly beyond **Lemma 5**. -/
theorem witnessSegsBInt_not_disjoint : ¬ PairwiseDisjointSegs witnessSegsBInt := by
  classical
  intro hdisj
  have h1 : wSegB1 ∈ witnessSegsBInt := by simp [witnessSegsBInt]
  have h3 : wSegB3 ∈ witnessSegsBInt := by simp [witnessSegsBInt]
  have hne : wSegB1 ≠ wSegB3 := fun h => by
    have := congrArg NonverticalSegment.slope h; norm_num [wSegB1, wSegB3] at this
  have h1m : mkPoint2 (1 / 2) (3 / 2) ∈ wSegB1.toSet :=
    ⟨⟨by norm_num [wSegB1], by norm_num [wSegB1]⟩, by norm_num [wSegB1,
      NonverticalSegment.eval_eq_linear]⟩
  have h3m : mkPoint2 (1 / 2) (3 / 2) ∈ wSegB3.toSet :=
    ⟨⟨by norm_num [wSegB3], by norm_num [wSegB3]⟩, by norm_num [wSegB3,
      NonverticalSegment.eval_eq_linear]⟩
  exact Set.disjoint_left.mp (hdisj wSegB1 h1 wSegB3 h3 hne) h1m h3m

theorem witnessSegs_subsingleton_B :
    ∀ s₁ ∈ witnessSegsA, ∀ s₂ ∈ witnessSegsB, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
  classical
  intro s₁ hs₁ s₂ hs₂
  simp only [witnessSegsA, witnessSegsB, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    exact subsingleton_inter_of_slope_ne (by norm_num [wSegA1, wSegA2, wSegB1, wSegB2])

theorem witnessSegs_subsingleton_BInt :
    ∀ s₁ ∈ witnessSegsA, ∀ s₂ ∈ witnessSegsBInt, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
  classical
  intro s₁ hs₁ s₂ hs₂
  simp only [witnessSegsA, witnessSegsBInt, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;>
    exact subsingleton_inter_of_slope_ne (by norm_num [wSegA1, wSegA2, wSegB1, wSegB2, wSegB3])

/-- Non-emptiness of `EnvelopeIntersections`: `(1, 1)` lies on the upper envelope of `witnessSegsA`
and the lower envelope of both `witnessSegsB` and `witnessSegsBInt`. -/
theorem witnessSegs_inter_nonempty :
    mkPoint2 1 1 ∈ EnvelopeIntersections witnessSegsA witnessSegsB ∧
    mkPoint2 1 1 ∈ EnvelopeIntersections witnessSegsA witnessSegsBInt := by
  classical
  have hA1 : mkPoint2 1 1 ∈ wSegA1.toSet :=
    ⟨⟨by norm_num [wSegA1], by norm_num [wSegA1]⟩, by norm_num [wSegA1,
      NonverticalSegment.eval_eq_linear]⟩
  have hB1 : mkPoint2 1 1 ∈ wSegB1.toSet :=
    ⟨⟨by norm_num [wSegB1], by norm_num [wSegB1]⟩, by norm_num [wSegB1,
      NonverticalSegment.eval_eq_linear]⟩
  have hEnvA : OnEnvelope witnessSegsA (mkPoint2 1 1) := Or.inr ⟨⟨wSegA1, by simp [witnessSegsA],
    hA1⟩, fun s hs _ => by
      simp only [witnessSegsA, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num [wSegA1, wSegA2, NonverticalSegment.eval_eq_linear]⟩
  have hEnvB : OnEnvelope witnessSegsB (mkPoint2 1 1) := Or.inl ⟨⟨wSegB1, by simp [witnessSegsB],
    hB1⟩, fun s hs _ => by
      simp only [witnessSegsB, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num [wSegB1, wSegB2, NonverticalSegment.eval_eq_linear]⟩
  have hEnvBI : OnEnvelope witnessSegsBInt (mkPoint2 1 1) := Or.inl ⟨⟨wSegB1,
    by simp [witnessSegsBInt], hB1⟩, fun s hs _ => by
      simp only [witnessSegsBInt, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        norm_num [wSegB1, wSegB2, wSegB3, NonverticalSegment.eval_eq_linear]⟩
  exact ⟨⟨⟨wSegA1, by simp [witnessSegsA], wSegB1, by simp [witnessSegsB], hA1, hB1⟩,
      hEnvA, hEnvB⟩,
    ⟨⟨wSegA1, by simp [witnessSegsA], wSegB1, by simp [witnessSegsBInt], hA1, hB1⟩,
      hEnvA, hEnvBI⟩⟩

/-! ### 4. Consolidated Non-Vacuity Theorem Instantiating All Headline Results -/

/-- Consolidated unconditional non-vacuity verification: every headline theorem of
`arXiv:2510.22386` (Remark, Lemmas 5–7, Corollary 8, Lemmas 9–10, Theorems 1, 3, and 4, and
their affine-invariant forms) has non-degenerate, jointly-satisfied hypotheses on concrete
geometric witnesses under standard Lean axioms. -/
theorem all_headline_theorems_nonvacuous :
    -- Remark (Section 3): K₃ bipartition
    (∃ S₁ ⊆ ({0, 1, 2} : Finset ℕ),
      3 ≤ 2 * (({(0, 1), (1, 2), (2, 0)} : Finset (ℕ × ℕ)).filter
        (fun e => (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁))).card) ∧
    -- Lemma 5 & Lemma 6: non-empty envelope intersections
    (1 ≤ (EnvelopeIntersections witnessSegsA witnessSegsB).ncard ∧
      (EnvelopeIntersections witnessSegsA witnessSegsB).ncard ≤ 80) ∧
    (1 ≤ (EnvelopeIntersections witnessSegsA witnessSegsBInt).ncard ∧
      (EnvelopeIntersections witnessSegsA witnessSegsBInt).ncard ≤ 170) ∧
    -- Lemma 7 & Corollary 8
    (TriangularTripleVertexPlacements witnessTri witnessTetScene).Finite ∧
    (TripleVertexContactPlacements unitCubeRobot witnessTetScene).Finite ∧
    -- Theorem 1 (square & parallelogram), Theorem 3 (non-square hexagon), Theorem 4 (cube & box)
    (∃ C : ℕ, freeSpaceComplexity FullyParallelPolygon.unitSquareRobot witnessTetScene ≤ C * 16) ∧
    (∃ C : ℕ, freeSpaceComplexity (FullyParallelPolygon.unitSquareRobot.mapAffine witnessShear)
      (witnessTetScene.mapAffine witnessShear) ≤ C * 16) ∧
    (∃ C : ℕ, (TripleContactPlacementsWoThreeNonparallelEdges witnessHexagon.toRobot
      witnessTetScene).ncard ≤ C * 16) ∧
    (∃ C : ℕ, (TripleContactPlacementsWoThreeNonparallelEdges unitCubeRobot
      witnessTetScene).ncard ≤ C * 16) ∧
    (∃ C : ℕ, (TripleContactPlacementsWoThreeNonparallelEdges
      (unitCubeRobot.mapAffine witnessShear)
      (witnessTetScene.mapAffine witnessShear)).ncard ≤ C * 16) := by
  classical
  have hrem := exists_bipartition_ge_half_pairs ({0, 1, 2} : Finset ℕ)
    ({(0, 1), (1, 2), (2, 0)} : Finset (ℕ × ℕ)) (by decide)
  have hL5 := card_envelopeIntersections_two_nonintersecting
    witnessSegsA_disjoint witnessSegsB_disjoint witnessSegs_subsingleton_B
  have hL6 := card_envelopeIntersections_one_nonintersecting
    witnessSegsA_disjoint witnessSegs_subsingleton_BInt
  rw [← Finset.coe_union, Set.ncard_coe_finset] at hL5 hL6
  have hfin_env : ∀ {S₁ S₂ : Finset NonverticalSegment},
      (∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) →
      (EnvelopeIntersections S₁ S₂).Finite := fun {S₁ S₂} hno =>
    (S₁.finite_toSet.biUnion fun s₁ hs₁ =>
      S₂.finite_toSet.biUnion fun s₂ hs₂ => (hno s₁ hs₁ s₂ hs₂).finite).subset <| by
      rintro p ⟨⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩, _, _⟩
      exact Set.mem_biUnion hs₁ (Set.mem_biUnion hs₂ ⟨hp₁, hp₂⟩)
  have h5_fin : (EnvelopeIntersections witnessSegsA witnessSegsB).Finite :=
    hfin_env witnessSegs_subsingleton_B
  have h6_fin : (EnvelopeIntersections witnessSegsA witnessSegsBInt).Finite :=
    hfin_env witnessSegs_subsingleton_BInt
  have h5_pos : 1 ≤ (EnvelopeIntersections witnessSegsA witnessSegsB).ncard :=
    Set.ncard_pos h5_fin |>.mpr ⟨mkPoint2 1 1, witnessSegs_inter_nonempty.1⟩
  have h6_pos : 1 ≤ (EnvelopeIntersections witnessSegsA witnessSegsBInt).ncard :=
    Set.ncard_pos h6_fin |>.mpr ⟨mkPoint2 1 1, witnessSegs_inter_nonempty.2⟩
  have hcard5 : (witnessSegsA ∪ witnessSegsB).card ≤ 4 := by
    have h1 := Finset.card_union_le witnessSegsA witnessSegsB
    have hA : witnessSegsA.card ≤ 2 := by
      dsimp only [witnessSegsA]; exact (Finset.card_insert_le _ _).trans (by simp)
    have hB : witnessSegsB.card ≤ 2 := by
      dsimp only [witnessSegsB]; exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hcard6 : (witnessSegsA ∪ witnessSegsBInt).card ≤ 5 := by
    have h1 := Finset.card_union_le witnessSegsA witnessSegsBInt
    have hA : witnessSegsA.card ≤ 2 := by
      dsimp only [witnessSegsA]; exact (Finset.card_insert_le _ _).trans (by simp)
    have hB : witnessSegsBInt.card ≤ 3 := by
      dsimp only [witnessSegsBInt]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    omega
  have hL7 := (card_triangular_triple_vertex_contacts witnessTri witnessTetScene 2 1
    witnessTetScene_hasLinearFeatureComplexity witnessTri_triangularGP).1
  have hC8 := (card_convexPolyhedron_triple_vertex_contacts unitCubeRobot witnessTetScene 2 1
    witnessTetScene_hasLinearFeatureComplexity witnessCube_polyhedralTripleGP).1
  obtain ⟨C1, hT1⟩ := card_unitSquare_freeSpaceComplexity 2 1
  obtain ⟨C1p, hT1p⟩ := card_parallelogram_freeSpaceComplexity 2 1
  obtain ⟨C3, hT3⟩ :=
    card_fullyParallel_triple_contacts_wo_three_nonparallel_edges witnessHexagon 2 1
  obtain ⟨C4, hT4⟩ := card_unitCube_triple_contacts_wo_three_nonparallel_edges 2 1
  obtain ⟨C4p, hT4p⟩ := card_parallelepiped_triple_contacts_wo_three_nonparallel_edges 2 1
  have hvc : witnessTetScene.vertexCount = 4 := witnessTetScene_vertexCount
  have hvcm : (witnessTetScene.mapAffine witnessShear).vertexCount = 4 := by
    rw [ObstacleScene.vertexCount_mapAffine, hvc]
  refine ⟨hrem, ⟨h5_pos, by omega⟩, ⟨h6_pos, by omega⟩, hL7, hC8, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨C1, ?_⟩
    simpa [hvc] using hT1 witnessTetScene witnessSquare_inGeneralPosition
      witnessTetScene_hasLinearFeatureComplexity
  · refine ⟨C1p, ?_⟩
    simpa [hvcm] using hT1p witnessShear (witnessTetScene.mapAffine witnessShear)
      witnessParallelogram_inGeneralPosition witnessTetScene_mapAffine_linearComplexity
  · refine ⟨C3, ?_⟩
    simpa [hvc] using (hT3 witnessTetScene witnessHexagon_inGeneralPosition
      witnessTetScene_hasLinearFeatureComplexity).2
  · refine ⟨C4, ?_⟩
    simpa [hvc] using (hT4 witnessTetScene witnessCube_inGeneralPosition
      witnessTetScene_hasLinearFeatureComplexity).2
  · refine ⟨C4p, ?_⟩
    simpa [hvcm] using (hT4p witnessShear (witnessTetScene.mapAffine witnessShear)
      witnessParallelepiped_inGeneralPosition witnessTetScene_mapAffine_linearComplexity).2

end

end Papers.arxiv_2510_22386
