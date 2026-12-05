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

public import Papers.arxiv_2510_22386.WitnessTet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base Geometry, Certificates, and Contact Combinatorics for `witnessHexagon`

This module constructs `witnessHexagon : FullyParallelPolygon`, a concrete non-square,
non-centrally-symmetric fully-parallel convex hexagon (`k = 3`, opposite edge lengths `2 ≠ 1` and
`2√2 ≠ √2`), together with its exact integer general-position certificates against
`witnessTetScene`, feature-separation bounds, and the triple-contact uniqueness and
no-four-strict-contacts proofs used by `WitnessHexagon.lean`.
-/

namespace Papers.arxiv_2510_22386

open Set

public section

/-- A concrete non-square, non-centrally-symmetric fully-parallel convex hexagon (`k = 3`) in the
`xz`-plane with vertices `(0, 0), (2, 0), (3, 1), (3, 3), (2, 3), (0, 1)`. Opposite edge pairs have
distinct lengths (`2 ≠ 1`, `2√2 ≠ √2`, `2 ≠ 1`), witnessing the full generality of Theorem 3. -/
@[expose] noncomputable def witnessHexagon : FullyParallelPolygon where
  halfSides := 3
  hk := by omega
  verts := fun i =>
    match i.val with
    | 0 => mkPoint2 0 0
    | 1 => mkPoint2 2 0
    | 2 => mkPoint2 3 1
    | 3 => mkPoint2 3 3
    | 4 => mkPoint2 2 3
    | _ => mkPoint2 0 1
  strictConvex := fun i => by
    fin_cases i <;> norm_num [det2_eq_coords]
  leftOfEdge := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [det2_eq_coords]
  strictLeftOfEdge := fun i j hji hjni => by
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hji) <;>
      (try exact absurd rfl hjni) <;>
      norm_num [det2_eq_coords]
  oppositeParallel := fun i => by
    fin_cases i
    · exact ⟨1 / 2, by norm_num, by apply point2_ext <;> norm_num⟩
    · exact ⟨2, by norm_num, by apply point2_ext <;> norm_num⟩
    · exact ⟨1 / 2, by norm_num, by apply point2_ext <;> norm_num⟩
    · exact ⟨2, by norm_num, by apply point2_ext <;> norm_num⟩
    · exact ⟨1 / 2, by norm_num, by apply point2_ext <;> norm_num⟩
    · exact ⟨2, by norm_num, by apply point2_ext <;> norm_num⟩

theorem witnessHexagon_halfSides : witnessHexagon.halfSides = 3 := rfl

/-- `witnessHexagon` is genuinely not centrally symmetric (opposite edges `0` and `3` have
unequal lengths `2 ≠ 1`). -/
theorem witnessHexagon_not_equal_opposite_edges :
    witnessHexagon.edgeLen ⟨0, by decide⟩ ≠ witnessHexagon.edgeLen ⟨3, by decide⟩ := by
  have h0 : witnessHexagon.edgeLen ⟨0, by decide⟩ ^ 2 = 4 := by
    rw [FullyParallelPolygon.edgeLen_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [FullyParallelPolygon.edgeVec_eq_sub, FullyParallelPolygon.nextIdx_eq, witnessHexagon]
    norm_num
  have h3 : witnessHexagon.edgeLen ⟨3, by decide⟩ ^ 2 = 1 := by
    rw [FullyParallelPolygon.edgeLen_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [FullyParallelPolygon.edgeVec_eq_sub, FullyParallelPolygon.nextIdx_eq, witnessHexagon]
    norm_num
  intro heq; rw [heq] at h0; linarith

/-! ### Integer Geometry and Exact Certificates for `witnessHexagon` -/

theorem mem_witnessHexagon_vertices (x : Point3) :
    x ∈ witnessHexagon.toRobot.vertices ↔ ∃ i : Fin 6, embedXZ (witnessHexagon.verts i) = x :=
  witnessHexagon.mem_toRobot_vertices x

theorem mem_witnessHexagon_edges (e : RobotEdge) :
    e ∈ witnessHexagon.toRobot.edges ↔ ∃ i : Fin 6, witnessHexagon.robotEdge i = e :=
  witnessHexagon.mem_toRobot_edges e

/-- Exact integer 3D coordinates of the 6 vertices of `witnessHexagon`. -/
@[expose] def hexVertZ (i : Fin 6) : Vec3Z :=
  match i.val with
  | 0 => (0, 0, 0)
  | 1 => (2, 0, 0)
  | 2 => (3, 0, 1)
  | 3 => (3, 0, 3)
  | 4 => (2, 0, 3)
  | _ => (0, 0, 1)

/-- The three primitive edge directions `(1,0,0)`, `(1,0,1)`, `(0,0,1)` of `witnessHexagon`. -/
@[expose] def hexDirZ (d : Fin 3) : Vec3Z :=
  match d.val with
  | 0 => (1, 0, 0)
  | 1 => (1, 0, 1)
  | _ => (0, 0, 1)

/-- Direction class (`i mod 3`) of edge `i` of `witnessHexagon`. -/
@[expose] def hexEdgeDirIdx (i : Fin 6) : Fin 3 :=
  ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩

/-- Cyclic successor `i + 1 (mod 6)` on `Fin 6`. -/
@[expose] def hexNext (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩

/-- Exact signed scale factor relating `(witnessHexagon.robotEdge i).dir` to `hexDirZ`. -/
@[expose] def hexEdgeScale (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => -1
  | 4 => -2
  | _ => -1

theorem hexEdgeScale_ne_zero (i : Fin 6) : hexEdgeScale i ≠ 0 := by
  fin_cases i <;> norm_num [hexEdgeScale]

theorem hexVert_eq_intPt (i : Fin 6) :
    embedXZ (witnessHexagon.verts i) = intPt (hexVertZ i) := by
  fin_cases i <;> (apply point3_ext <;> simp [witnessHexagon, hexVertZ])

theorem hexEdge_dir_eq (i : Fin 6) :
    (witnessHexagon.robotEdge i).dir = hexEdgeScale i • intPt (hexDirZ (hexEdgeDirIdx i)) := by
  fin_cases i <;>
    (apply point3_ext <;>
      simp [FullyParallelPolygon.robotEdge_dir, FullyParallelPolygon.edgeVec_eq_sub,
        FullyParallelPolygon.nextIdx_eq, witnessHexagon, hexEdgeScale, hexDirZ,
        hexEdgeDirIdx]) <;>
    norm_num

theorem hexEdge_a_eq (i : Fin 6) :
    (witnessHexagon.robotEdge i).a = intPt (hexVertZ i) :=
  (witnessHexagon.robotEdge_a i).trans (hexVert_eq_intPt i)

theorem hexEdge_b_eq (i : Fin 6) :
    (witnessHexagon.robotEdge i).b = intPt (hexVertZ (hexNext i)) := by
  fin_cases i <;>
    (apply point3_ext <;>
      simp [FullyParallelPolygon.nextIdx_eq, witnessHexagon, hexNext, hexVertZ])

theorem hex_wFaceVerts_distinct (fi : Fin 4) :
    (wFaceVerts fi).1 ≠ (wFaceVerts fi).2.1 ∧ (wFaceVerts fi).1 ≠ (wFaceVerts fi).2.2 ∧
    (wFaceVerts fi).2.1 ≠ (wFaceVerts fi).2.2 := by
  fin_cases fi <;> decide

theorem hex_k4_dir (d : Fin 3) :
    ∃ k a b c : Fin 4, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((0 < det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) (hexDirZ d) ∧
        0 < det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) (hexDirZ d) ∧
        0 < det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) (hexDirZ d)) ∨
       (det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) (hexDirZ d) < 0 ∧
        det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) (hexDirZ d) < 0 ∧
        det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) (hexDirZ d) < 0)) := by
  fin_cases d <;> decide

theorem hex_cert_fn_dir : ∀ fi : Fin 4, ∀ d : Fin 3, dotZ (wFaceNormZ fi) (hexDirZ d) ≠ 0 := by
  decide

theorem hex_cert_ed_dir :
    ∀ ei : Fin 6, ∀ d : Fin 3, crossZ (wEdgeDirZ ei) (hexDirZ d) ≠ (0, 0, 0) := by decide

theorem hex_cert_chord_fn :
    ∀ fi : Fin 4, ∀ i j : Fin 6, i ≠ j →
      dotZ (wFaceNormZ fi) (subZ (hexVertZ j) (hexVertZ i)) ≠ 0 := by decide

theorem hex_cert_edge_proj :
    ∀ d : Fin 3, ∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ →
      det3Z (wEdgeDirZ e₁) (wEdgeDirZ e₂) (hexDirZ d) ≠ 0 := by decide

theorem hex_cert_par_edges :
    ∀ i j : Fin 6, i ≠ j → hexEdgeDirIdx i = hexEdgeDirIdx j → ∀ ei : Fin 6,
      det3Z (subZ (hexVertZ j) (hexVertZ i)) (hexDirZ (hexEdgeDirIdx i)) (wEdgeDirZ ei) ≠ 0 :=
  by decide

theorem hex_cert_nonpar_edge_planes :
    ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → ∀ e₁ e₂ : Fin 6,
      crossZ (crossZ (wEdgeDirZ e₁) (hexDirZ d₁)) (crossZ (wEdgeDirZ e₂) (hexDirZ d₂)) ≠
        (0, 0, 0) := by decide

theorem hex_cert_vert_edge_dir :
    ∀ ei : Fin 6, ∀ q : Fin 4, q ≠ wEdgeA ei → q ≠ wEdgeB ei → ∀ d : Fin 3,
      det3Z (subZ (wVertZ q) (wVertZ (wEdgeA ei))) (wEdgeDirZ ei) (hexDirZ d) ≠ 0 := by decide

theorem hex_cert_three_vert_y :
    ∀ i₀ i₁ i₂ : Fin 6, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (crossZ (subZ (hexVertZ i₁) (hexVertZ i₀)) (subZ (hexVertZ i₂) (hexVertZ i₀))).2.1 ≠ 0 :=
  by decide

theorem hex_cert_three_vert_xz :
    ∀ i₀ i₁ i₂ : Fin 6,
      let cr := crossZ (subZ (hexVertZ i₁) (hexVertZ i₀)) (subZ (hexVertZ i₂) (hexVertZ i₀))
      cr.1 = 0 ∧ cr.2.2 = 0 := by decide

theorem hex_cert_face_edge_transverse :
    ∀ fi : Fin 4, ∀ ei : Fin 6,
      dotZ (wFaceNormZ fi) (wEdgeDirZ ei) = 0 →
      (wEdgeA ei = (wFaceVerts fi).1 ∨ wEdgeA ei = (wFaceVerts fi).2.1 ∨
        wEdgeA ei = (wFaceVerts fi).2.2) ∧
      (wEdgeB ei = (wFaceVerts fi).1 ∨ wEdgeB ei = (wFaceVerts fi).2.1 ∨
        wEdgeB ei = (wFaceVerts fi).2.2) := by decide

theorem hex_cert_dir_cross_y :
    ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → (crossZ (hexDirZ d₁) (hexDirZ d₂)).2.1 ≠ 0 := by decide

theorem hex_cert_dir_cross_xz :
    ∀ d₁ d₂ : Fin 3,
      (crossZ (hexDirZ d₁) (hexDirZ d₂)).1 = 0 ∧ (crossZ (hexDirZ d₁) (hexDirZ d₂)).2.2 = 0 :=
  by decide

private lemma hex_cert_tri_vfe :
    ∀ fi : Fin 4, ∀ d : Fin 3, ∀ ei : Fin 6,
      det3Z (wFaceNormZ fi) (0, 1, 0) (crossZ (wEdgeDirZ ei) (hexDirZ d)) ≠ 0 := by decide

private lemma hex_cert_tri_vee :
    ∀ fi : Fin 4, ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → ∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ →
      det3Z (wFaceNormZ fi) (crossZ (wEdgeDirZ e₁) (hexDirZ d₁))
        (crossZ (wEdgeDirZ e₂) (hexDirZ d₂)) ≠ 0 := by decide

private lemma hex_cert_tri_fee :
    ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → ∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ →
      det3Z (0, 1, 0) (crossZ (wEdgeDirZ e₁) (hexDirZ d₁))
        (crossZ (wEdgeDirZ e₂) (hexDirZ d₂)) ≠ 0 := by decide

private def hexQuadOkZ (fi qi : Fin 4) (d₁ d₂ : Fin 3) (e₁ e₂ : Fin 6) : Bool :=
  let n₁ := wFaceNormZ fi; let r₁ := dotZ n₁ (wVertZ (wFaceVerts fi).1)
  let n₂ : Vec3Z := (0, 1, 0); let r₂ := (wVertZ qi).2.1
  let n₃ := crossZ (wEdgeDirZ e₁) (hexDirZ d₁); let r₃ := dotZ n₃ (wVertZ (wEdgeA e₁))
  let n₄ := crossZ (wEdgeDirZ e₂) (hexDirZ d₂); let r₄ := dotZ n₄ (wVertZ (wEdgeA e₂))
  let D := det3Z n₁ n₂ n₃
  let wx := det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2)
  let wy := det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2)
  let wz := det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃)
  D != 0 &&
    (dotZ n₄ (wx, wy, wz) != D * r₄ ||
      ([0, 1, 2, 3] : List (Fin 4)).any fun m =>
        let vm := wVertZ m
        wx == D * vm.1 && wy == D * vm.2.1 && wz == D * vm.2.2)

private lemma hex_cert_quad_vfee :
    ∀ fi qi : Fin 4, ∀ d₁ d₂ : Fin 3, d₁ ≠ d₂ → ∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ →
      hexQuadOkZ fi qi d₁ d₂ e₁ e₂ = true := by decide

/-! ### Feature Separation and Disjointness on `witnessHexagon` -/

theorem hexEdge_y_zero (m : Fin 6) {x : Point3} (hx : x ∈ (witnessHexagon.robotEdge m).toSet) :
    x 1 = 0 := by
  rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hx
  rcases hx with ⟨t, _, rfl⟩
  dsimp only
  rw [hexEdge_a_eq, hexEdge_b_eq]
  fin_cases m <;> norm_num [hexNext, hexVertZ]

theorem hexVert_dist_ge {i j : Fin 6} (hne : i ≠ j) :
    ¬ ‖embedXZ (witnessHexagon.verts i) - embedXZ (witnessHexagon.verts j)‖ < (1 : ℝ) / 10 := by
  intro hlt
  have h0 : |(embedXZ (witnessHexagon.verts i) - embedXZ (witnessHexagon.verts j)) 0| < 1 / 10 :=
    by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (embedXZ (witnessHexagon.verts i) -
        embedXZ (witnessHexagon.verts j)) 0).trans_lt hlt
  have h2 : |(embedXZ (witnessHexagon.verts i) - embedXZ (witnessHexagon.verts j)) 2| < 1 / 10 :=
    by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (embedXZ (witnessHexagon.verts i) -
        embedXZ (witnessHexagon.verts j)) 2).trans_lt hlt
  rw [hexVert_eq_intPt, hexVert_eq_intPt] at h0 h2
  fin_cases i <;> fin_cases j <;>
    (try exact absurd rfl hne) <;>
    first
      | (norm_num [hexVertZ] at h0; done)
      | norm_num [hexVertZ] at h2

private lemma hexEdge_coords {m : Fin 6} {x : Point3}
    (hx : x ∈ (witnessHexagon.robotEdge m).toSet) :
    (m = 0 → 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ x 2 = 0) ∧
    (m = 1 → 2 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧ x 0 - x 2 = 2) ∧
    (m = 2 → x 0 = 3 ∧ 1 ≤ x 2 ∧ x 2 ≤ 3) ∧
    (m = 3 → 2 ≤ x 0 ∧ x 0 ≤ 3 ∧ x 2 = 3) ∧
    (m = 4 → 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 1 ≤ x 2 ∧ x 2 ≤ 3 ∧ x 0 - x 2 = -1) ∧
    (m = 5 → x 0 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) := by
  rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only
  rw [hexEdge_a_eq, hexEdge_b_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩

private lemma hexEdge_open_coords {m : Fin 6} {x : Point3}
    (hx : x ∈ (witnessHexagon.robotEdge m).openSet) :
    (m = 0 → 0 < x 0 ∧ x 0 < 2 ∧ x 2 = 0) ∧
    (m = 1 → 2 < x 0 ∧ x 0 < 3 ∧ 0 < x 2 ∧ x 2 < 1 ∧ x 0 - x 2 = 2) ∧
    (m = 2 → x 0 = 3 ∧ 1 < x 2 ∧ x 2 < 3) ∧
    (m = 3 → 2 < x 0 ∧ x 0 < 3 ∧ x 2 = 3) ∧
    (m = 4 → 0 < x 0 ∧ x 0 < 2 ∧ 1 < x 2 ∧ x 2 < 3 ∧ x 0 - x 2 = -1) ∧
    (m = 5 → x 0 = 0 ∧ 0 < x 2 ∧ x 2 < 1) := by
  rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only
  rw [hexEdge_a_eq, hexEdge_b_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
      by norm_num; linarith, by norm_num⟩
  · rintro rfl; simp only [hexNext, hexVertZ, intPt_zero, intPt_two, PiLp.add_apply,
    PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩

theorem hex_vert_near_edge_incident {i m : Fin 6} {x : Point3}
    (hx : x ∈ (witnessHexagon.robotEdge m).toSet)
    (hdist : ‖embedXZ (witnessHexagon.verts i) - x‖ < (1 : ℝ) / 10) :
    i = m ∨ i = hexNext m := by
  have h0 : |(embedXZ (witnessHexagon.verts i)) 0 - x 0| < 1 / 10 := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (embedXZ (witnessHexagon.verts i) - x) 0).trans_lt hdist
  have h2 : |(embedXZ (witnessHexagon.verts i)) 2 - x 2| < 1 / 10 := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (embedXZ (witnessHexagon.verts i) - x) 2).trans_lt hdist
  rw [hexVert_eq_intPt] at h0 h2
  have hc := hexEdge_coords hx
  rcases abs_lt.mp h0 with ⟨h0l, h0u⟩; rcases abs_lt.mp h2 with ⟨h2l, h2u⟩
  fin_cases m
  · rcases hc.1 rfl with ⟨hx0l, hx0u, hx2⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)
  · rcases hc.2.1 rfl with ⟨hx0l, hx0u, hx2l, hx2u, hxz⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)
  · rcases hc.2.2.1 rfl with ⟨hx0, hx2l, hx2u⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)
  · rcases hc.2.2.2.1 rfl with ⟨hx0l, hx0u, hx2⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)
  · rcases hc.2.2.2.2.1 rfl with ⟨hx0l, hx0u, hx2l, hx2u, hxz⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)
  · rcases hc.2.2.2.2.2 rfl with ⟨hx0, hx2l, hx2u⟩
    fin_cases i <;>
      first | left; rfl | right; rfl | (norm_num [hexVertZ] at h0l h0u h2l h2u; linarith)

theorem hex_edges_near_adjacent {m₁ m₂ : Fin 6} {x₁ x₂ : Point3}
    (hx₁ : x₁ ∈ (witnessHexagon.robotEdge m₁).toSet)
    (hx₂ : x₂ ∈ (witnessHexagon.robotEdge m₂).toSet)
    (hdist : ‖x₁ - x₂‖ < (1 : ℝ) / 10) :
    m₁ = m₂ ∨ m₁ = hexNext m₂ ∨ m₂ = hexNext m₁ := by
  have h0 : |x₁ 0 - x₂ 0| < 1 / 10 := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x₁ - x₂) 0).trans_lt hdist
  have h2 : |x₁ 2 - x₂ 2| < 1 / 10 := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x₁ - x₂) 2).trans_lt hdist
  rcases abs_lt.mp h0 with ⟨h0l, h0u⟩; rcases abs_lt.mp h2 with ⟨h2l, h2u⟩
  have c1 := hexEdge_coords hx₁; have c2 := hexEdge_coords hx₂
  fin_cases m₁ <;> fin_cases m₂
  all_goals first
    | left; rfl | right; left; rfl | right; right; rfl
    | (try rcases c1.1 rfl with ⟨_, _, _⟩); (try rcases c1.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c1.2.2.1 rfl with ⟨_, _, _⟩); (try rcases c1.2.2.2.1 rfl with ⟨_, _, _⟩);
      (try rcases c1.2.2.2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c1.2.2.2.2.2 rfl with ⟨_, _, _⟩);
      (try rcases c2.1 rfl with ⟨_, _, _⟩); (try rcases c2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c2.2.2.1 rfl with ⟨_, _, _⟩); (try rcases c2.2.2.2.1 rfl with ⟨_, _, _⟩);
      (try rcases c2.2.2.2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c2.2.2.2.2.2 rfl with ⟨_, _, _⟩);
      linarith

theorem hex_openEdges_disjoint {m₁ m₂ : Fin 6} (hne : m₁ ≠ m₂)
    {x : Point3} (h1 : x ∈ (witnessHexagon.robotEdge m₁).openSet)
    (h2 : x ∈ (witnessHexagon.robotEdge m₂).openSet) : False := by
  have c1 := hexEdge_open_coords h1; have c2 := hexEdge_open_coords h2
  fin_cases m₁ <;> fin_cases m₂
  all_goals first
    | exact absurd rfl hne
    | (try rcases c1.1 rfl with ⟨_, _, _⟩); (try rcases c1.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c1.2.2.1 rfl with ⟨_, _, _⟩); (try rcases c1.2.2.2.1 rfl with ⟨_, _, _⟩);
      (try rcases c1.2.2.2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c1.2.2.2.2.2 rfl with ⟨_, _, _⟩);
      (try rcases c2.1 rfl with ⟨_, _, _⟩); (try rcases c2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c2.2.2.1 rfl with ⟨_, _, _⟩); (try rcases c2.2.2.2.1 rfl with ⟨_, _, _⟩);
      (try rcases c2.2.2.2.2.1 rfl with ⟨_, _, _, _, _⟩);
      (try rcases c2.2.2.2.2.2 rfl with ⟨_, _, _⟩);
      linarith

theorem hex_adjacent_nonparallel {m₁ m₂ : Fin 6}
    (hne : m₁ ≠ m₂) (hadj : m₁ = hexNext m₂ ∨ m₂ = hexNext m₁) :
    hexEdgeDirIdx m₁ ≠ hexEdgeDirIdx m₂ := by
  revert m₁ m₂ hne hadj; decide

private lemma hex_no_three_pairwise_adjacent (m₁ m₂ m₃ : Fin 6)
    (h12 : m₁ ≠ m₂) (h13 : m₁ ≠ m₃) (h23 : m₂ ≠ m₃)
    (a12 : m₁ = m₂ ∨ m₁ = hexNext m₂ ∨ m₂ = hexNext m₁)
    (a13 : m₁ = m₃ ∨ m₁ = hexNext m₃ ∨ m₃ = hexNext m₁)
    (a23 : m₂ = m₃ ∨ m₂ = hexNext m₃ ∨ m₃ = hexNext m₂) : False := by
  revert m₁ m₂ m₃ h12 h13 h23 a12 a13 a23; decide

theorem hex_edge_sub_vert {vi m : Fin 6} (hinc : vi = m ∨ vi = hexNext m) (t : ℝ) :
    (witnessHexagon.robotEdge m).a +
      t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) -
      embedXZ (witnessHexagon.verts vi) =
    ((if vi = m then t else t - 1) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
  have hd : (witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a =
      hexEdgeScale m • intPt (hexDirZ (hexEdgeDirIdx m)) := hexEdge_dir_eq m
  rcases hinc with rfl | rfl
  · simp only [↓reduceIte, mul_smul]
    have ha : (witnessHexagon.robotEdge vi).a = embedXZ (witnessHexagon.verts vi) := rfl
    rw [← ha, hd]; module
  · have hne' : hexNext m ≠ m := by fin_cases m <;> decide
    simp only [hne', ↓reduceIte, mul_smul]
    have hb : (witnessHexagon.robotEdge m).b = embedXZ (witnessHexagon.verts (hexNext m)) := by
      rw [hexEdge_b_eq, hexVert_eq_intPt]
    rw [← hb]
    have : (witnessHexagon.robotEdge m).a +
        t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) -
        (witnessHexagon.robotEdge m).b =
        (t - 1) • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) := by module
    rw [this, hd]

theorem hex_edge_disjoint_face_relint {m : Fin 6} {x : Point3}
    (he : x ∈ (witnessHexagon.robotEdge m).toSet) (hf : x ∈ witnessHexagon.robotFace.relint) :
    False := by
  rw [FullyParallelPolygon.robotFace_relint] at hf
  rcases hf with ⟨q, hq, hqx⟩
  rw [witnessHexagon.mem_interior_body2D_iff] at hq
  have hpos := hq m
  rw [RobotEdge.toSet_eq_segment, segment_eq_image'] at he
  rcases he with ⟨t, _, htx⟩
  dsimp only at htx
  rw [witnessHexagon.robotEdge_a m, witnessHexagon.robotEdge_b m] at htx
  have hq0 : q 0 = (witnessHexagon.verts m + t • witnessHexagon.edgeVec m) 0 := by
    have h := congrArg (fun p : Point3 => p 0) (hqx.trans htx.symm)
    rw [witnessHexagon.edgeVec_eq_sub m]
    simpa using h
  have hq1 : q 1 = (witnessHexagon.verts m + t • witnessHexagon.edgeVec m) 1 := by
    have h := congrArg (fun p : Point3 => p 2) (hqx.trans htx.symm)
    rw [witnessHexagon.edgeVec_eq_sub m]
    simpa using h
  have hdet0 : det2 (witnessHexagon.edgeVec m) (q - witnessHexagon.verts m) = 0 := by
    simp only [det2_eq_coords, PiLp.sub_apply, hq0, hq1, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  linarith

theorem hex_face_y_eq_zero {x : Point3} (hx : x ∈ witnessHexagon.robotFace.relint) : x 1 = 0 := by
  have := witnessHexagon.robotFace.subset_plane x (witnessHexagon.robotFace.relint_subset hx)
  rw [FullyParallelPolygon.robotFace_normal, FullyParallelPolygon.robotFace_origin, sub_zero,
    inner_point3] at this
  simpa  using this

theorem hex_wVert_y_inj {q₁ q₂ : Fin 4} (h : wVert q₁ 1 = wVert q₂ 1) : q₁ = q₂ := by
  by_contra hne
  have hcalc : ∀ r : Fin 4, wVert r 1 = (dotZ (axisZ 1) (wVertZ r) : ℝ) / 1000 := fun r => by
    rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt,
      inner_smul_right,
      inner_intPt]; ring
  rw [hcalc, hcalc] at h
  have hzeq : dotZ (axisZ 1) (wVertZ q₁) = dotZ (axisZ 1) (wVertZ q₂) := by
    have : (dotZ (axisZ 1) (wVertZ q₁) : ℝ) = (dotZ (axisZ 1) (wVertZ q₂) : ℝ) := by linarith
    exact_mod_cast this
  exact cube_cert_vert_height 1 q₁ q₂ hne hzeq

/-! ### Pairwise Contact Incompatibility, Triple Uniqueness, and No Four Contacts -/

theorem hex_pair_incomp {v : Point3}
    {O₁ O₂ : GenericContactSpec witnessHexagon.toRobot witnessTetScene}
    (hne : O₁ ≠ O₂) (r1 : RealizesStrictContact O₁ v) (r2 : RealizesStrictContact O₂ v) :
    (match O₁, O₂ with
     | .vertex _ _ _ _, .vertex _ _ _ _ => False
     | .face _ _ _ _, .face _ _ _ _ => False
     | .edge e₁ _ eC₁ _, .edge e₂ _ eC₂ _ => ¬ AreParallel3 e₁.dir e₂.dir ∧ eC₁ ≠ eC₂
     | _, _ => True) := by
  cases O₁ with
  | vertex p₁ hp₁ T₁ hT₁ =>
      cases O₂ with
      | vertex p₂ hp₂ T₂ hT₂ =>
          rcases (mem_witnessHexagon_vertices p₁).mp hp₁ with ⟨i₁, rfl⟩
          rcases (mem_witnessHexagon_vertices p₂).mp hp₂ with ⟨i₂, rfl⟩
          have hdist := witnessTet_dist_lt
            (witnessTetScene_mem_body_of_face hT₁ (T₁.relint_subset_toSet r1))
            (witnessTetScene_mem_body_of_face hT₂ (T₂.relint_subset_toSet r2))
          rw [show (embedXZ (witnessHexagon.verts i₁) + v) -
              (embedXZ (witnessHexagon.verts i₂) + v) =
              embedXZ (witnessHexagon.verts i₁) - embedXZ (witnessHexagon.verts i₂) by abel]
            at hdist
          have hi : i₁ = i₂ := by by_contra h; exact hexVert_dist_ge h hdist
          subst hi
          have hTne : T₁ ≠ T₂ := fun h => by subst h; exact hne rfl
          exact Set.disjoint_left.mp (witnessTetScene.allFaces_relint_disjoint hT₁ hT₂ hTne) r1 r2
      | edge _ _ _ _ => trivial
      | face _ _ _ _ => trivial
  | face F₁ hF₁ q₁ hq₁ =>
      cases O₂ with
      | face F₂ hF₂ q₂ hq₂ =>
          rw [witnessHexagon.toRobot_faces] at hF₁ hF₂
          have hF1 : F₁ = witnessHexagon.robotFace := Finset.mem_singleton.mp hF₁
          have hF2 : F₂ = witnessHexagon.robotFace := Finset.mem_singleton.mp hF₂
          subst hF1; subst hF2
          rcases (witnessTetScene_mem_allVertices q₁).mp hq₁ with ⟨q1i, rfl⟩
          rcases (witnessTetScene_mem_allVertices q₂).mp hq₂ with ⟨q2i, rfl⟩
          rcases r1 with ⟨x₁, hx₁, hxv₁⟩; rcases r2 with ⟨x₂, hx₂, hxv₂⟩
          dsimp only at hxv₁ hxv₂
          have hqy : wVert q1i 1 = wVert q2i 1 := by
            have h1' := congrArg (fun p : Point3 => p 1) hxv₁
            have h2' := congrArg (fun p : Point3 => p 1) hxv₂
            simp only [PiLp.add_apply, hex_face_y_eq_zero hx₁, hex_face_y_eq_zero hx₂, zero_add]
              at h1' h2'
            exact h1'.symm.trans h2'
          have hqeq : q1i = q2i := hex_wVert_y_inj hqy
          subst hqeq; exact hne rfl
      | vertex _ _ _ _ => trivial
      | edge _ _ _ _ => trivial
  | edge e₁ he₁ eC₁ heC₁ =>
      cases O₂ with
      | edge e₂ he₂ eC₂ heC₂ =>
          rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩
          rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩
          rcases (witnessTetScene_mem_allEdges eC₁).mp heC₁ with ⟨ei₁, ha1, hb1⟩
          rcases (witnessTetScene_mem_allEdges eC₂).mp heC₂ with ⟨ei₂, ha2, hb2⟩
          rcases r1 with ⟨y₁, ⟨x₁, hx₁, hxv₁⟩, hy₁⟩
          rcases r2 with ⟨y₂, ⟨x₂, hx₂, hxv₂⟩, hy₂⟩
          dsimp only at hxv₁ hxv₂
          have hdist := witnessTet_dist_lt
            (witnessTetScene_mem_body_of_edge heC₁ (ObstacleEdge.openSet_subset_toSet _ hy₁))
            (witnessTetScene_mem_body_of_edge heC₂ (ObstacleEdge.openSet_subset_toSet _ hy₂))
          rw [show y₁ - y₂ = x₁ - x₂ by rw [← hxv₁, ← hxv₂]; abel] at hdist
          have hadj := hex_edges_near_adjacent (RobotEdge.openSet_subset_toSet _ hx₁)
            (RobotEdge.openSet_subset_toSet _ hx₂) hdist
          have hmne : m₁ ≠ m₂ := by
            intro hmeq; subst hmeq
            have heCne : eC₁ ≠ eC₂ := fun h => by subst h; exact hne rfl
            rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx₁ hx₂
            rcases hx₁ with ⟨t₁, _, ht₁⟩; rcases hx₂ with ⟨t₂, _, ht₂⟩
            dsimp only at ht₁ ht₂
            have hdiff : y₁ - y₂ =
                ((t₁ - t₂) * hexEdgeScale m₁) • intPt (hexDirZ (hexEdgeDirIdx m₁)) := by
              rw [← hxv₁, ← hxv₂, ← ht₁, ← ht₂]
              have hd : (witnessHexagon.robotEdge m₁).b - (witnessHexagon.robotEdge m₁).a =
                  hexEdgeScale m₁ • intPt (hexDirZ (hexEdgeDirIdx m₁)) := hexEdge_dir_eq m₁
              rw [hd]; module
            obtain ⟨k, a, b, c, hka, hkb, hkc, hab, hac, hbc, hsign⟩ :=
              hex_k4_dir (hexEdgeDirIdx m₁)
            exact witnessTet_no_line_two_openEdges (hexDirZ (hexEdgeDirIdx m₁)) k a b c
              hka hkb hkc hab hac hbc hsign (hex_cert_edge_proj (hexEdgeDirIdx m₁))
              heC₁ heC₂ heCne hy₁ hy₂ hdiff
          have hdir_ne : hexEdgeDirIdx m₁ ≠ hexEdgeDirIdx m₂ :=
            hex_adjacent_nonparallel hmne (hadj.resolve_left hmne)
          constructor
          · intro hpar
            rw [areParallel3_iff, hexEdge_dir_eq, hexEdge_dir_eq, w_cross3_smul_left,
              w_cross3_smul_right, cross3_intPt] at hpar
            have h0 : intPt (crossZ (hexDirZ (hexEdgeDirIdx m₁)) (hexDirZ (hexEdgeDirIdx m₂))) =
                0 :=
              (smul_eq_zero.mp ((smul_eq_zero.mp hpar).resolve_left
                (hexEdgeScale_ne_zero m₁))).resolve_left (hexEdgeScale_ne_zero m₂)
            have hy0 := congrArg (fun p : Point3 => p 1) h0
            simp only [intPt_one, PiLp.zero_apply] at hy0
            exact hex_cert_dir_cross_y _ _ hdir_ne (Int.cast_eq_zero.mp hy0)
          · intro heCeq; subst heCeq
            have hy1y : y₁ 1 = y₂ 1 := by
              have h1' := congrArg (fun p : Point3 => p 1) hxv₁
              have h2' := congrArg (fun p : Point3 => p 1) hxv₂
              simp only [PiLp.add_apply, hexEdge_y_zero m₁ (RobotEdge.openSet_subset_toSet _ hx₁),
                hexEdge_y_zero m₂ (RobotEdge.openSet_subset_toSet _ hx₂), zero_add] at h1' h2'
              exact h1'.symm.trans h2'
            rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy₁ hy₂
            rcases hy₁ with ⟨s₁, _, hs₁⟩; rcases hy₂ with ⟨s₂, _, hs₂⟩
            dsimp only at hs₁ hs₂
            have hdir_ne1 : eC₁.dir 1 ≠ 0 := by
              rw [← inner_cubeAxisVec, cubeAxisVec_eq_intPt, ObstacleEdge.dir_eq_sub, ha1, hb1]
              simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, inner_smul_right, inner_intPt]
              exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (cube_cert_ax_ed ei₁ 1))
            have hs_eq : s₁ = s₂ := by
              have h1' := congrArg (fun p : Point3 => p 1) hs₁
              have h2' := congrArg (fun p : Point3 => p 1) hs₂
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1' h2'
              have h0 : (s₁ - s₂) * eC₁.dir 1 = 0 := by
                simp only [ObstacleEdge.dir_eq_sub, PiLp.sub_apply]; nlinarith
              linarith [(mul_eq_zero.mp h0).resolve_right hdir_ne1]
            have hy_eq : y₁ = y₂ := hs₁.symm.trans (hs_eq ▸ hs₂)
            have hx_eq : x₁ = x₂ := add_right_cancel (hxv₁.trans (hy_eq.trans hxv₂.symm))
            exact hex_openEdges_disjoint hmne (hx_eq ▸ hx₁) hx₂
      | vertex _ _ _ _ => trivial
      | face _ _ _ _ => trivial

private lemma hex_no_three_edges {v : Point3} {m₁ m₂ m₃ : Fin 6} {eC₁ eC₂ eC₃ : ObstacleEdge}
    (hm1 : witnessHexagon.robotEdge m₁ ∈ witnessHexagon.toRobot.edges)
    (hm2 : witnessHexagon.robotEdge m₂ ∈ witnessHexagon.toRobot.edges)
    (hm3 : witnessHexagon.robotEdge m₃ ∈ witnessHexagon.toRobot.edges)
    (heC1 : eC₁ ∈ witnessTetScene.allEdges) (heC2 : eC₂ ∈ witnessTetScene.allEdges)
    (heC3 : eC₃ ∈ witnessTetScene.allEdges)
    (h12 : GenericContactSpec.edge (witnessHexagon.robotEdge m₁) hm1 eC₁ heC1 ≠
      .edge (witnessHexagon.robotEdge m₂) hm2 eC₂ heC2)
    (h13 : GenericContactSpec.edge (witnessHexagon.robotEdge m₁) hm1 eC₁ heC1 ≠
      .edge (witnessHexagon.robotEdge m₃) hm3 eC₃ heC3)
    (h23 : GenericContactSpec.edge (witnessHexagon.robotEdge m₂) hm2 eC₂ heC2 ≠
      .edge (witnessHexagon.robotEdge m₃) hm3 eC₃ heC3)
    (r1 : RealizesStrictContact (.edge (witnessHexagon.robotEdge m₁) hm1 eC₁ heC1) v)
    (r2 : RealizesStrictContact (.edge (witnessHexagon.robotEdge m₂) hm2 eC₂ heC2) v)
    (r3 : RealizesStrictContact (.edge (witnessHexagon.robotEdge m₃) hm3 eC₃ heC3) v) :
    False := by
  have hnp12 := (hex_pair_incomp h12 r1 r2).1
  have hnp13 := (hex_pair_incomp h13 r1 r3).1
  have hnp23 := (hex_pair_incomp h23 r2 r3).1
  have hm12 : m₁ ≠ m₂ :=
    fun h => by subst h; exact hnp12 (by simp [areParallel3_iff, w_cross3_self])
  have hm13 : m₁ ≠ m₃ :=
    fun h => by subst h; exact hnp13 (by simp [areParallel3_iff, w_cross3_self])
  have hm23 : m₂ ≠ m₃ :=
    fun h => by subst h; exact hnp23 (by simp [areParallel3_iff, w_cross3_self])
  rcases r1 with ⟨y₁, ⟨x₁, hx₁, hxv₁⟩, hy₁⟩
  rcases r2 with ⟨y₂, ⟨x₂, hx₂, hxv₂⟩, hy₂⟩
  rcases r3 with ⟨y₃, ⟨x₃, hx₃, hxv₃⟩, hy₃⟩
  dsimp only at hxv₁ hxv₂ hxv₃
  have hb1 := witnessTetScene_mem_body_of_edge heC1 (ObstacleEdge.openSet_subset_toSet _ hy₁)
  have hb2 := witnessTetScene_mem_body_of_edge heC2 (ObstacleEdge.openSet_subset_toSet _ hy₂)
  have hb3 := witnessTetScene_mem_body_of_edge heC3 (ObstacleEdge.openSet_subset_toSet _ hy₃)
  have hd12 : ‖x₁ - x₂‖ < 1 / 10 := by
    have := witnessTet_dist_lt hb1 hb2
    rwa [show y₁ - y₂ = x₁ - x₂ by rw [← hxv₁, ← hxv₂]; abel] at this
  have hd13 : ‖x₁ - x₃‖ < 1 / 10 := by
    have := witnessTet_dist_lt hb1 hb3
    rwa [show y₁ - y₃ = x₁ - x₃ by rw [← hxv₁, ← hxv₃]; abel] at this
  have hd23 : ‖x₂ - x₃‖ < 1 / 10 := by
    have := witnessTet_dist_lt hb2 hb3
    rwa [show y₂ - y₃ = x₂ - x₃ by rw [← hxv₂, ← hxv₃]; abel] at this
  exact hex_no_three_pairwise_adjacent m₁ m₂ m₃ hm12 hm13 hm23
    (hex_edges_near_adjacent (RobotEdge.openSet_subset_toSet _ hx₁)
      (RobotEdge.openSet_subset_toSet _ hx₂) hd12)
    (hex_edges_near_adjacent (RobotEdge.openSet_subset_toSet _ hx₁)
      (RobotEdge.openSet_subset_toSet _ hx₃) hd13)
    (hex_edges_near_adjacent (RobotEdge.openSet_subset_toSet _ hx₂)
      (RobotEdge.openSet_subset_toSet _ hx₃) hd23)

theorem hex_strict_orth_diff
    {O : GenericContactSpec witnessHexagon.toRobot witnessTetScene} {v₁ v₂ : Point3}
    (h1 : RealizesStrictContact O v₁) (h2 : RealizesStrictContact O v₂) :
    ∃ nZ : Vec3Z, inner ℝ (intPt nZ) (v₂ - v₁) = 0 ∧
      match O with
      | .vertex _ _ T _ =>
          ∃ fi : Fin 4, T.a = wVert (wFaceVerts fi).1 ∧ T.b = wVert (wFaceVerts fi).2.1 ∧
            T.c = wVert (wFaceVerts fi).2.2 ∧ nZ = wFaceNormZ fi
      | .face _ _ _ _ => nZ = (0, 1, 0)
      | .edge eB _ eC _ =>
          ∃ (m : Fin 6) (ei : Fin 6), eB = witnessHexagon.robotEdge m ∧
            eC.a = wVert (wEdgeA ei) ∧ eC.b = wVert (wEdgeB ei) ∧
            nZ = crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m)) := by
  cases O with
  | vertex p hp T hT =>
      rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
      have hpl : ∀ v, p + v ∈ T.relint → inner ℝ T.normal ((p + v) - T.a) = 0 := by
        rintro v ⟨u1, u2, u3, _, _, _, hs, hEq⟩
        have : (p + v) - T.a = u2 • (T.b - T.a) + u3 • (T.c - T.a) := by
          rw [hEq, show u1 = 1 - u2 - u3 by linarith]; module
        rw [this, inner_add_right, inner_smul_right, inner_smul_right,
          ObstacleTriangle.normal_eq_cross3,
          inner_cross3_left, inner_cross3_right]; ring
      have horth : inner ℝ T.normal (v₂ - v₁) = 0 := by
        rw [show v₂ - v₁ = ((p + v₂) - T.a) - ((p + v₁) - T.a) by abel, inner_sub_right,
          hpl v₂ h2, hpl v₁ h1, sub_self]
      rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc] at horth
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt,
        real_inner_smul_left] at horth
      have h0 : inner ℝ (intPt (wFaceNormZ fi)) (v₂ - v₁) = 0 := by
        rw [wFaceNormZ_eq]; linarith
      exact ⟨wFaceNormZ fi, h0, fi, hTa, hTb, hTc, rfl⟩
  | face F hF q hq =>
      rw [witnessHexagon.toRobot_faces] at hF
      have hFeq : F = witnessHexagon.robotFace := Finset.mem_singleton.mp hF
      subst hFeq
      rcases h1 with ⟨x₁, hx₁, hxv₁⟩; rcases h2 with ⟨x₂, hx₂, hxv₂⟩
      dsimp only at hxv₁ hxv₂
      refine ⟨(0, 1, 0), ?_, rfl⟩
      have h1' := congrArg (fun p : Point3 => p 1) hxv₁
      have h2' := congrArg (fun p : Point3 => p 1) hxv₂
      simp only [PiLp.add_apply, hex_face_y_eq_zero hx₁, hex_face_y_eq_zero hx₂, zero_add]
        at h1' h2'
      rw [inner_point3]
      simp only [intPt_zero, intPt_one, intPt_two,         PiLp.sub_apply, Int.cast_zero,
        Int.cast_one]
      linarith
  | edge eB heB eC heC =>
      rcases (mem_witnessHexagon_edges eB).mp heB with ⟨m, rfl⟩
      rcases (witnessTetScene_mem_allEdges eC).mp heC with ⟨ei, hea, heb⟩
      have hpl : ∀ v, RealizesStrictContact (.edge (witnessHexagon.robotEdge m) heB eC heC) v →
          inner ℝ (cross3 eC.dir (witnessHexagon.robotEdge m).dir)
            ((witnessHexagon.robotEdge m).a + v - eC.a) = 0 := by
        rintro v ⟨y, ⟨x, hx, hxv⟩, hy⟩
        dsimp only at hxv
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx; rcases hx with ⟨t, _,
          rfl⟩
        rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy; rcases hy with ⟨s, _,
          rfl⟩
        dsimp only at hxv
        have hdiff : (witnessHexagon.robotEdge m).a + v - eC.a =
            s • eC.dir - t • (witnessHexagon.robotEdge m).dir := by
          simp only [ObstacleEdge.dir_eq_sub, RobotEdge.dir_eq_sub]
          rw [show (witnessHexagon.robotEdge m).a + v - eC.a =
            (eC.a + s • (eC.b - eC.a) - eC.a) -
            ((witnessHexagon.robotEdge m).a +
              t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a) + v -
              ((witnessHexagon.robotEdge m).a + v)) by rw [hxv]; abel]
          module
        rw [hdiff, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_cross3_left, inner_cross3_right]; ring
      have horth : inner ℝ (cross3 eC.dir (witnessHexagon.robotEdge m).dir) (v₂ - v₁) = 0 := by
        rw [show v₂ - v₁ = ((witnessHexagon.robotEdge m).a + v₂ - eC.a) -
            ((witnessHexagon.robotEdge m).a + v₁ - eC.a) by abel,
          inner_sub_right, hpl v₂ h2, hpl v₁ h1, sub_self]
      rw [ObstacleEdge.dir_eq_sub, hea, heb, hexEdge_dir_eq] at horth
      simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt,
        real_inner_smul_left] at horth
      have h0 : inner ℝ (intPt (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m))))
          (v₂ - v₁) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left
          (hexEdgeScale_ne_zero m))).resolve_left (by norm_num)
      exact ⟨crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m)), h0, m, ei, rfl, hea, heb, rfl⟩

private lemma vec3_zero_of_orth_detZ {n₁ n₂ n₃ : Vec3Z} {u : Point3}
    (hdet : det3Z n₁ n₂ n₃ ≠ 0)
    (h1 : inner ℝ (intPt n₁) u = 0) (h2 : inner ℝ (intPt n₂) u = 0)
    (h3 : inner ℝ (intPt n₃) u = 0) : u = 0 := by
  have hd : det3 (intPt n₁) (intPt n₂) (intPt n₃) ≠ 0 := by
    rw [det3_intPt]; exact Int.cast_ne_zero.mpr hdet
  have hcr := cramer3_eq (r := u) hd
  have hdot : inner ℝ u u = 0 := by
    have h0 : inner ℝ
        ((det3 u (intPt n₂) (intPt n₃) / det3 (intPt n₁) (intPt n₂) (intPt n₃)) • intPt n₁ +
         (det3 (intPt n₁) u (intPt n₃) / det3 (intPt n₁) (intPt n₂) (intPt n₃)) • intPt n₂ +
         (det3 (intPt n₁) (intPt n₂) u / det3 (intPt n₁) (intPt n₂) (intPt n₃)) • intPt n₃) u =
        0 := by simp [inner_add_left, inner_smul_left, h1, h2, h3]
    rwa [hcr] at h0
  exact inner_self_eq_zero.mp hdot

private lemma hex_three_ordered_eq {O₁ O₂ O₃ : GenericContactSpec witnessHexagon.toRobot
    witnessTetScene} {v₁ v₂ : Point3}
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h23 : O₂ ≠ O₃)
    (r1 : RealizesStrictContact O₁ v₁ ∧ RealizesStrictContact O₂ v₁ ∧ RealizesStrictContact O₃ v₁)
    (r2 : RealizesStrictContact O₁ v₂ ∧ RealizesStrictContact O₂ v₂ ∧ RealizesStrictContact O₃ v₂)
    (hord : (match O₁, O₂, O₃ with
      | .vertex _ _ _ _, .face _ _ _ _, .edge _ _ _ _ => True
      | .vertex _ _ _ _, .edge _ _ _ _, .edge _ _ _ _ => True
      | .face _ _ _ _, .edge _ _ _ _, .edge _ _ _ _ => True
      | _, _, _ => False)) : v₁ = v₂ := by
  obtain ⟨n₁, ho1, hm1⟩ := hex_strict_orth_diff r1.1 r2.1
  obtain ⟨n₂, ho2, hm2⟩ := hex_strict_orth_diff r1.2.1 r2.2.1
  obtain ⟨n₃, ho3, hm3⟩ := hex_strict_orth_diff r1.2.2 r2.2.2
  suffices hdet : det3Z n₁ n₂ n₃ ≠ 0 by
    exact (sub_eq_zero.mp (vec3_zero_of_orth_detZ hdet ho1 ho2 ho3)).symm
  have hd_ne : ∀ {m₁ m₂ : Fin 6},
      ¬ AreParallel3 (witnessHexagon.robotEdge m₁).dir (witnessHexagon.robotEdge m₂).dir →
      hexEdgeDirIdx m₁ ≠ hexEdgeDirIdx m₂ := fun hnp heq => hnp (by
    rw [areParallel3_iff, hexEdge_dir_eq, hexEdge_dir_eq, heq, w_cross3_smul_left,
      w_cross3_smul_right, w_cross3_self, smul_zero, smul_zero])
  have he_ne : ∀ {eC₁ eC₂ : ObstacleEdge} {e₁ e₂ : Fin 6}, eC₁ ≠ eC₂ →
      eC₁.a = wVert (wEdgeA e₁) → eC₁.b = wVert (wEdgeB e₁) →
      eC₂.a = wVert (wEdgeA e₂) → eC₂.b = wVert (wEdgeB e₂) → e₁ ≠ e₂ :=
    fun hne ha1 hb1 ha2 hb2 heq => hne (by
      subst heq; exact ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))
  cases O₁ <;> cases O₂ <;> cases O₃ <;> try exact False.elim hord
  · have hp23 := hex_pair_incomp h23 r1.2.1 r1.2.2
    rcases hm1 with ⟨fi, _, _, _, rfl⟩
    rcases hm2 with ⟨m₁, e₁, rfl, ha1, hb1, rfl⟩
    rcases hm3 with ⟨m₂, e₂, rfl, ha2, hb2, rfl⟩
    exact hex_cert_tri_vee fi _ _ (hd_ne hp23.1) _ _ (he_ne hp23.2 ha1 hb1 ha2 hb2)
  · rcases hm1 with ⟨fi, _, _, _, rfl⟩
    subst hm2
    rcases hm3 with ⟨m, ei, _, _, _, rfl⟩
    exact hex_cert_tri_vfe fi (hexEdgeDirIdx m) ei
  · have hp23 := hex_pair_incomp h23 r1.2.1 r1.2.2
    subst hm1
    rcases hm2 with ⟨m₁, e₁, rfl, ha1, hb1, rfl⟩
    rcases hm3 with ⟨m₂, e₂, rfl, ha2, hb2, rfl⟩
    exact hex_cert_tri_fee _ _ (hd_ne hp23.1) _ _ (he_ne hp23.2 ha1 hb1 ha2 hb2)

theorem hex_three_strict_unique
    (O₁ O₂ O₃ : GenericContactSpec witnessHexagon.toRobot witnessTetScene)
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h23 : O₂ ≠ O₃) :
    {v : Point3 | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
      RealizesStrictContact O₃ v}.Subsingleton := by
  intro v₁ hv₁ v₂ hv₂
  have hp12 := hex_pair_incomp h12 hv₁.1 hv₁.2.1
  have hp13 := hex_pair_incomp h13 hv₁.1 hv₁.2.2
  have hp23 := hex_pair_incomp h23 hv₁.2.1 hv₁.2.2
  cases O₁ <;> cases O₂ <;> cases O₃
  all_goals first
    | exact False.elim hp12 | exact False.elim hp13 | exact False.elim hp23
    | exact hex_three_ordered_eq h12 h13 h23 hv₁ hv₂ trivial
    | exact hex_three_ordered_eq h13 h12 h23.symm ⟨hv₁.1, hv₁.2.2, hv₁.2.1⟩
        ⟨hv₂.1, hv₂.2.2, hv₂.2.1⟩ trivial
    | exact hex_three_ordered_eq h12.symm h23 h13 ⟨hv₁.2.1, hv₁.1, hv₁.2.2⟩
        ⟨hv₂.2.1, hv₂.1, hv₂.2.2⟩ trivial
    | exact hex_three_ordered_eq h23 h12.symm h13.symm ⟨hv₁.2.1, hv₁.2.2, hv₁.1⟩
        ⟨hv₂.2.1, hv₂.2.2, hv₂.1⟩ trivial
    | exact hex_three_ordered_eq h13.symm h23.symm h12 ⟨hv₁.2.2, hv₁.1, hv₁.2.1⟩
        ⟨hv₂.2.2, hv₂.1, hv₂.2.1⟩ trivial
    | exact hex_three_ordered_eq h23.symm h13.symm h12.symm ⟨hv₁.2.2, hv₁.2.1, hv₁.1⟩
        ⟨hv₂.2.2, hv₂.2.1, hv₂.1⟩ trivial
    | (rename_i e₁ he₁ _ _ e₂ he₂ _ _ e₃ he₃ _ _;
       rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩;
       rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩;
       rcases (mem_witnessHexagon_edges e₃).mp he₃ with ⟨m₃, rfl⟩;
       exact False.elim (hex_no_three_edges _ _ _ _ _ _ h12 h13 h23 hv₁.1 hv₁.2.1 hv₁.2.2))

private lemma hex_quad_vfee_false {v : Point3} {p : Point3}
    {hp : p ∈ witnessHexagon.toRobot.vertices}
    {T : ObstacleTriangle} {hT : T ∈ witnessTetScene.allFaces}
    {F : RobotFace} {hF : F ∈ witnessHexagon.toRobot.faces}
    {q : Point3} {hq : q ∈ witnessTetScene.allVertices}
    {eB₁ eB₂ : RobotEdge} {heB₁ : eB₁ ∈ witnessHexagon.toRobot.edges}
    {heB₂ : eB₂ ∈ witnessHexagon.toRobot.edges}
    {eC₁ eC₂ : ObstacleEdge} {heC₁ : eC₁ ∈ witnessTetScene.allEdges}
    {heC₂ : eC₂ ∈ witnessTetScene.allEdges}
    (hne : GenericContactSpec.edge eB₁ heB₁ eC₁ heC₁ ≠ .edge eB₂ heB₂ eC₂ heC₂)
    (rV : RealizesStrictContact (.vertex p hp T hT) v)
    (rF : RealizesStrictContact (.face F hF q hq) v)
    (rE₁ : RealizesStrictContact (.edge eB₁ heB₁ eC₁ heC₁) v)
    (rE₂ : RealizesStrictContact (.edge eB₂ heB₂ eC₂ heC₂) v) : False := by
  rcases (mem_witnessHexagon_vertices p).mp hp with ⟨vi, rfl⟩
  rcases (witnessTetScene_mem_allFaces T).mp hT with ⟨fi, hTa, hTb, hTc⟩
  rw [witnessHexagon.toRobot_faces] at hF
  have hFeq : F = witnessHexagon.robotFace := Finset.mem_singleton.mp hF
  subst hFeq
  rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨qi, rfl⟩
  rcases (mem_witnessHexagon_edges eB₁).mp heB₁ with ⟨m₁, rfl⟩
  rcases (mem_witnessHexagon_edges eB₂).mp heB₂ with ⟨m₂, rfl⟩
  rcases (witnessTetScene_mem_allEdges eC₁).mp heC₁ with ⟨ei₁, ha1, hb1⟩
  rcases (witnessTetScene_mem_allEdges eC₂).mp heC₂ with ⟨ei₂, ha2, hb2⟩
  have hpe := hex_pair_incomp hne rE₁ rE₂
  have hd_ne : hexEdgeDirIdx m₁ ≠ hexEdgeDirIdx m₂ := fun heq => hpe.1 (by
    rw [areParallel3_iff, hexEdge_dir_eq, hexEdge_dir_eq, heq, w_cross3_smul_left,
      w_cross3_smul_right, w_cross3_self, smul_zero, smul_zero])
  have he_ne : ei₁ ≠ ei₂ := fun heq => hpe.2 (by
    subst heq; exact ObstacleEdge.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm))
  set w := embedXZ (witnessHexagon.verts vi) + v
  have heq1 : inner ℝ (intPt (wFaceNormZ fi)) ((1000 : ℝ) • w) =
      (dotZ (wFaceNormZ fi) (wVertZ (wFaceVerts fi).1) : ℝ) := by
    rcases rV with ⟨u1, u2, u3, _, _, _, hs, hEq⟩
    have hsub : w - T.a = u2 • (T.b - T.a) + u3 • (T.c - T.a) := by
      rw [show w = embedXZ (witnessHexagon.verts vi) + v from rfl, hEq,
        show u1 = 1 - u2 - u3 by linarith]; module
    have hperp : inner ℝ T.normal (w - T.a) = 0 := by
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right,
        ObstacleTriangle.normal_eq_cross3,
        inner_cross3_left, inner_cross3_right]; ring
    rw [ObstacleTriangle.normal_eq_cross3, hTa, hTb, hTc] at hperp
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right, cross3_intPt,
      real_inner_smul_left, inner_sub_right] at hperp
    have h1 : inner ℝ (intPt (wFaceNormZ fi)) w =
        inner ℝ (intPt (wFaceNormZ fi)) (wVert (wFaceVerts fi).1) := by
      rw [wFaceNormZ_eq, wVert_eq_ptOfZ]; linarith
    rw [inner_smul_right, h1, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right,
      inner_intPt]; ring
  have heq2 : inner ℝ (intPt ((0, 1, 0) : Vec3Z)) ((1000 : ℝ) • w) = ((wVertZ qi).2.1 : ℝ) := by
    rcases rF with ⟨x, hx, hxv⟩
    dsimp only at hxv
    have hwy : w 1 = wVert qi 1 := by
      have h1' := congrArg (fun p : Point3 => p 1) hxv
      simp only [PiLp.add_apply, hex_face_y_eq_zero hx, zero_add] at h1'
      simp only [w, PiLp.add_apply, embedXZ_apply_one,         zero_add, h1']
    rw [inner_point3]
    simp only [intPt_zero, intPt_one, intPt_two,       PiLp.smul_apply, smul_eq_mul,
      Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero, hwy, wVert_eq_ptOfZ,
        ptOfZ_one]
    ring
  have hEdgeEq : ∀ (m : Fin 6) (hm : witnessHexagon.robotEdge m ∈ witnessHexagon.toRobot.edges)
      (eC : ObstacleEdge) (heC : eC ∈ witnessTetScene.allEdges) (ei : Fin 6),
      eC.a = wVert (wEdgeA ei) → eC.b = wVert (wEdgeB ei) →
      RealizesStrictContact (.edge (witnessHexagon.robotEdge m) hm eC heC) v →
      inner ℝ (intPt (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m)))) ((1000 : ℝ) • w) =
        (dotZ (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m))) (wVertZ (wEdgeA ei)) : ℝ) := by
    intro m hm eC heC ei hea heb rE
    rcases rE with ⟨y, ⟨x, hx, hxv⟩, hy⟩
    dsimp only at hxv
    have hdist : ‖embedXZ (witnessHexagon.verts vi) - x‖ < 1 / 10 := by
      have := witnessTet_dist_lt (witnessTetScene_mem_body_of_face hT (T.relint_subset_toSet rV))
        (witnessTetScene_mem_body_of_edge heC (ObstacleEdge.openSet_subset_toSet _ hy))
      rwa [show w - y = embedXZ (witnessHexagon.verts vi) - x by rw [← hxv]; simp only [w]; abel]
        at this
    have hinc := hex_vert_near_edge_incident (RobotEdge.openSet_subset_toSet _ hx) hdist
    rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx; rcases hx with ⟨t, _, rfl⟩
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hy; rcases hy with ⟨s, _,
      rfl⟩
    dsimp only at hxv
    have hw_sub : w - eC.a = s • eC.dir -
        ((if vi = m then t else t - 1) * hexEdgeScale m) • intPt (hexDirZ (hexEdgeDirIdx m)) := by
      have h1 : w - (eC.a + s • (eC.b - eC.a)) =
          embedXZ (witnessHexagon.verts vi) -
            ((witnessHexagon.robotEdge m).a +
              t • ((witnessHexagon.robotEdge m).b - (witnessHexagon.robotEdge m).a)) := by
        rw [← hxv]; simp only [w]; abel
      rw [show w - eC.a = s • eC.dir + (w - (eC.a + s • (eC.b - eC.a))) by
        simp only [ObstacleEdge.dir_eq_sub]; abel, h1, ← neg_sub, hex_edge_sub_vert hinc t]; abel
    have hperp : inner ℝ (cross3 eC.dir (intPt (hexDirZ (hexEdgeDirIdx m)))) (w - eC.a) = 0 := by
      rw [hw_sub, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_cross3_left, inner_cross3_right]; ring
    rw [ObstacleEdge.dir_eq_sub, hea, heb] at hperp
    simp only [wVert_eq_ptOfZ, ptOfZ_sub_eq, w_cross3_smul_left, cross3_intPt, real_inner_smul_left,
      inner_sub_right] at hperp
    have h1 : inner ℝ (intPt (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m)))) w =
        inner ℝ (intPt (crossZ (wEdgeDirZ ei) (hexDirZ (hexEdgeDirIdx m)))) (wVert (wEdgeA ei)) :=
      by rw [wEdgeDirZ_eq, wVert_eq_ptOfZ]; linarith
    rw [inner_smul_right, h1, wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, inner_smul_right,
      inner_intPt]; ring
  have heq3 := hEdgeEq m₁ heB₁ eC₁ heC₁ ei₁ ha1 hb1 rE₁
  have heq4 := hEdgeEq m₂ heB₂ eC₂ heC₂ ei₂ ha2 hb2 rE₂
  have hok := hex_cert_quad_vfee fi qi (hexEdgeDirIdx m₁) (hexEdgeDirIdx m₂) hd_ne ei₁ ei₂ he_ne
  simp only [hexQuadOkZ, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq] at hok
  set n₁ := wFaceNormZ fi; set r₁ := dotZ n₁ (wVertZ (wFaceVerts fi).1)
  set n₂ : Vec3Z := (0, 1, 0); set r₂ := (wVertZ qi).2.1
  set n₃ := crossZ (wEdgeDirZ ei₁) (hexDirZ (hexEdgeDirIdx m₁))
  set r₃ := dotZ n₃ (wVertZ (wEdgeA ei₁))
  set n₄ := crossZ (wEdgeDirZ ei₂) (hexDirZ (hexEdgeDirIdx m₂))
  set r₄ := dotZ n₄ (wVertZ (wEdgeA ei₂))
  set D := det3Z n₁ n₂ n₃
  have hD : D ≠ 0 := hok.1
  have htok : tripleSysOkZ n₁ n₂ n₃ r₁ r₂ r₃ = true := tripleSysOkZ_of_det_ne_zero hD
  obtain ⟨_, hcr⟩ := tripleSys_unique_of_okZ htok heq1 heq2 heq3
  rcases hok.2 with hdot_ne | ⟨m, _, hm_ok⟩
  · apply hdot_ne
    have hdot_r : (dotZ n₄ (det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, 1, 0) (r₃, n₃.2.1, n₃.2.2),
        det3Z (n₁.1, r₁, n₁.2.2) (0, r₂, 0) (n₃.1, r₃, n₃.2.2),
        det3Z (n₁.1, n₁.2.1, r₁) (0, 1, r₂) (n₃.1, n₃.2.1, r₃)) : ℝ) =
        ((D * r₄ : ℤ) : ℝ) := by
      dsimp only [n₂] at hcr
      rw [← inner_intPt, ← hcr, inner_smul_right, heq4]; push_cast; ring
    exact_mod_cast hdot_r
  · rcases hm_ok with ⟨⟨hx, hy⟩, hz⟩
    have hwm : w = wVert m := by
      have h1 : (D : ℝ) • ((1000 : ℝ) • w) = (D : ℝ) • intPt (wVertZ m) := by
        dsimp only [n₂] at hcr
        rw [hcr]
        apply point3_ext
        · simp [hx]
        · simp [hy]
        · simp [hz]
      have h2 : (1000 : ℝ) • w = intPt (wVertZ m) :=
        smul_right_injective Point3 (Int.cast_ne_zero.mpr hD) h1
      rw [wVert_eq_ptOfZ, ptOfZ_eq_smul_intPt, ← h2, smul_smul]; norm_num
    have rV' : w ∈ T.relint := rV
    rw [hwm] at rV'
    exact wVert_notMem_face_relint fi m hTa hTb hTc rV'

theorem hex_no_four_strict (v : Point3)
    (O₁ O₂ O₃ O₄ : GenericContactSpec witnessHexagon.toRobot witnessTetScene)
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h14 : O₁ ≠ O₄)
    (h23 : O₂ ≠ O₃) (h24 : O₂ ≠ O₄) (h34 : O₃ ≠ O₄) :
    ¬ (RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v ∧
       RealizesStrictContact O₃ v ∧ RealizesStrictContact O₄ v) := by
  rintro ⟨r1, r2, r3, r4⟩
  have p12 := hex_pair_incomp h12 r1 r2; have p13 := hex_pair_incomp h13 r1 r3
  have p14 := hex_pair_incomp h14 r1 r4; have p23 := hex_pair_incomp h23 r2 r3
  have p24 := hex_pair_incomp h24 r2 r4; have p34 := hex_pair_incomp h34 r3 r4
  cases O₁ <;> cases O₂ <;> cases O₃ <;> cases O₄
  all_goals first
    | exact False.elim p12 | exact False.elim p13 | exact False.elim p14
    | exact False.elim p23 | exact False.elim p24 | exact False.elim p34
    | exact hex_quad_vfee_false h34 r1 r2 r3 r4 | exact hex_quad_vfee_false h24 r1 r3 r2 r4
    | exact hex_quad_vfee_false h23 r1 r4 r2 r3 | exact hex_quad_vfee_false h34 r2 r1 r3 r4
    | exact hex_quad_vfee_false h14 r2 r3 r1 r4 | exact hex_quad_vfee_false h13 r2 r4 r1 r3
    | exact hex_quad_vfee_false h24 r3 r1 r2 r4 | exact hex_quad_vfee_false h14 r3 r2 r1 r4
    | exact hex_quad_vfee_false h12 r3 r4 r1 r2 | exact hex_quad_vfee_false h23 r4 r1 r2 r3
    | exact hex_quad_vfee_false h13 r4 r2 r1 r3 | exact hex_quad_vfee_false h12 r4 r3 r1 r2
    | (rename_i _ _ _ _ e₁ he₁ _ _ e₂ he₂ _ _ e₃ he₃ _ _;
       rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩;
       rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩;
       rcases (mem_witnessHexagon_edges e₃).mp he₃ with ⟨m₃, rfl⟩;
       exact hex_no_three_edges _ _ _ _ _ _ h23 h24 h34 r2 r3 r4)
    | (rename_i e₁ he₁ _ _ _ _ _ _ e₂ he₂ _ _ e₃ he₃ _ _;
       rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩;
       rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩;
       rcases (mem_witnessHexagon_edges e₃).mp he₃ with ⟨m₃, rfl⟩;
       exact hex_no_three_edges _ _ _ _ _ _ h13 h14 h34 r1 r3 r4)
    | (rename_i e₁ he₁ _ _ e₂ he₂ _ _ _ _ _ _ e₃ he₃ _ _;
       rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩;
       rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩;
       rcases (mem_witnessHexagon_edges e₃).mp he₃ with ⟨m₃, rfl⟩;
       exact hex_no_three_edges _ _ _ _ _ _ h12 h14 h24 r1 r2 r4)
    | (rename_i e₁ he₁ _ _ e₂ he₂ _ _ e₃ he₃ _ _ _ _ _ _;
       rcases (mem_witnessHexagon_edges e₁).mp he₁ with ⟨m₁, rfl⟩;
       rcases (mem_witnessHexagon_edges e₂).mp he₂ with ⟨m₂, rfl⟩;
       rcases (mem_witnessHexagon_edges e₃).mp he₃ with ⟨m₃, rfl⟩;
       exact hex_no_three_edges _ _ _ _ _ _ h12 h13 h23 r1 r2 r3)

theorem witnessHexagon_x_nonneg {x : Point3} (hx : x ∈ witnessHexagon.toRobot.body) :
    (0 : ℝ) ≤ x 0 := by
  rw [FullyParallelPolygon.toRobot_body] at hx
  rcases hx with ⟨q, hq, rfl⟩
  rw [witnessHexagon.body2D_eq_halfPlanes] at hq
  have h5 := hq ⟨5, by decide⟩
  simp only [FullyParallelPolygon.edgeVec_eq_sub, FullyParallelPolygon.nextIdx_eq,
    witnessHexagon, det2_eq_coords, PiLp.sub_apply, mkPoint2_zero, mkPoint2_one] at h5
  simpa using show (0 : ℝ) ≤ q 0 by linarith

end

end Papers.arxiv_2510_22386
