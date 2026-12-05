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

public import Papers.arxiv_2510_22386.PolygonSlide

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (Part 1): Unit Cube Robot, Sliding Properties, and 1D Sliding Bounds

This module constructs the canonical translating unit cube robot `unitCubeRobot` (`body = [0, 1]³`,
`main.tex:344`) as a `ConvexPolyhedralRobot`, proves its axis-aligned sliding/blocking properties,
and proves the three 1D sliding triple-contact bounds of Section 7 (`main.tex:352`):

* Two same or parallel edges (`card_unitCube_parallel_edge_contacts`, `O(|E|²)`).
* Two non-parallel faces (`card_unitCube_two_nonpar_faces`, `O(n²)`).
* One face and one edge parallel to that face (`card_unitCube_face_and_par_edge`, `O(n |E|)`).
-/

namespace Papers.arxiv_2510_22386

open Set

public section

/-- Standard basis vector along axis `a : Fin 3`. -/
@[expose] noncomputable def cubeAxisVec (a : Fin 3) : Point3 :=
  match a with
  | 0 => mkPoint3 1 0 0
  | 1 => mkPoint3 0 1 0
  | 2 => mkPoint3 0 0 1

@[simp] theorem cubeAxisVec_zero : cubeAxisVec 0 = mkPoint3 1 0 0 := rfl
@[simp] theorem cubeAxisVec_one : cubeAxisVec 1 = mkPoint3 0 1 0 := rfl
@[simp] theorem cubeAxisVec_two : cubeAxisVec 2 = mkPoint3 0 0 1 := rfl

/-- Cyclic successor axis on `Fin 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
@[expose] def axisNext (a : Fin 3) : Fin 3 :=
  match a with
  | 0 => 1
  | 1 => 2
  | 2 => 0

@[simp] theorem axisNext_zero : axisNext 0 = 1 := rfl
@[simp] theorem axisNext_one : axisNext 1 = 2 := rfl
@[simp] theorem axisNext_two : axisNext 2 = 0 := rfl

/-- Cyclic predecessor axis on `Fin 3` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
@[expose] def axisPrev (a : Fin 3) : Fin 3 :=
  match a with
  | 0 => 2
  | 1 => 0
  | 2 => 1

@[simp] theorem axisPrev_zero : axisPrev 0 = 2 := rfl
@[simp] theorem axisPrev_one : axisPrev 1 = 0 := rfl
@[simp] theorem axisPrev_two : axisPrev 2 = 1 := rfl

/-- Real coordinate value `0` or `1` associated with `b : Fin 2`. -/
@[expose] def bitVal (b : Fin 2) : ℝ :=
  if b = 0 then 0 else 1

@[simp] theorem bitVal_zero : bitVal 0 = 0 := rfl
@[simp] theorem bitVal_one : bitVal 1 = 1 := rfl

theorem bitVal_mem_Icc (b : Fin 2) : bitVal b ∈ Icc (0 : ℝ) 1 := by
  fin_cases b <;> simp [bitVal]

theorem bitVal_eq_zero_or_one (b : Fin 2) : bitVal b = 0 ∨ bitVal b = 1 := by
  fin_cases b <;> simp [bitVal]

theorem bitVal_injective : Function.Injective bitVal := by
  intro b₁ b₂ h; fin_cases b₁ <;> fin_cases b₂ <;> simp [bitVal] at h ⊢

theorem axisNext_ne (a : Fin 3) : axisNext a ≠ a := by
  fin_cases a <;> decide

theorem axisPrev_ne (a : Fin 3) : axisPrev a ≠ a := by
  fin_cases a <;> decide

theorem axisNext_ne_axisPrev (a : Fin 3) : axisNext a ≠ axisPrev a := by
  fin_cases a <;> decide

theorem cubeAxisVec_apply_self (a : Fin 3) : cubeAxisVec a a = 1 := by
  fin_cases a <;> simp [cubeAxisVec]

theorem cubeAxisVec_apply_ne {a k : Fin 3} (h : k ≠ a) : cubeAxisVec a k = 0 := by
  fin_cases a <;> fin_cases k <;> simp [cubeAxisVec] at h ⊢

theorem inner_cubeAxisVec (a : Fin 3) (p : Point3) : inner ℝ (cubeAxisVec a) p = p a := by
  fin_cases a <;> simp [cubeAxisVec, inner_point3]

theorem inner_cubeAxisVec_right (p : Point3) (a : Fin 3) : inner ℝ p (cubeAxisVec a) = p a := by
  rw [real_inner_comm, inner_cubeAxisVec]

theorem norm_cubeAxisVec (a : Fin 3) : ‖cubeAxisVec a‖ = 1 := by
  have hsq : ‖cubeAxisVec a‖ ^ 2 = 1 := by
    rw [norm_sq_point3]; fin_cases a <;> simp [cubeAxisVec]
  nlinarith [norm_nonneg (cubeAxisVec a)]

theorem cubeAxisVec_ne_zero (a : Fin 3) : cubeAxisVec a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_cubeAxisVec]; norm_num)

theorem cross3_cubeAxisVec_next (a : Fin 3) :
    cross3 (cubeAxisVec a) (cubeAxisVec (axisNext a)) = cubeAxisVec (axisPrev a) := by
  fin_cases a <;> apply point3_ext <;> simp [cubeAxisVec, axisNext, axisPrev]

theorem cross3_cubeAxisVec_prev (a : Fin 3) :
    cross3 (cubeAxisVec a) (cubeAxisVec (axisPrev a)) = -cubeAxisVec (axisNext a) := by
  fin_cases a <;> apply point3_ext <;> simp [cubeAxisVec, axisNext, axisPrev]

theorem point3_decomp_axis (a : Fin 3) (p : Point3) :
    p = p a • cubeAxisVec a + p (axisNext a) • cubeAxisVec (axisNext a) +
      p (axisPrev a) • cubeAxisVec (axisPrev a) := by
  fin_cases a <;> apply point3_ext <;> simp [cubeAxisVec, axisNext, axisPrev]

theorem point3_ext_axis (a : Fin 3) {p q : Point3}
    (h1 : p a = q a) (h2 : p (axisNext a) = q (axisNext a))
    (h3 : p (axisPrev a) = q (axisPrev a)) : p = q := by
  fin_cases a
  · exact point3_ext h1 h2 h3
  · exact point3_ext h3 h1 h2
  · exact point3_ext h2 h3 h1

theorem mem_unitCubeBody_axis (a : Fin 3) (p : Point3) :
    p ∈ unitCubeBody ↔
      p a ∈ Icc (0 : ℝ) 1 ∧ p (axisNext a) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev a) ∈ Icc (0 : ℝ) 1 := by
  fin_cases a <;> simp only [mem_unitCubeBody_iff, axisNext, axisPrev] <;> tauto

/-- Vertex `(bitVal i, bitVal j, bitVal k)` of the unit cube `[0, 1]³`. -/
@[expose] noncomputable def cubeVert (i j k : Fin 2) : Point3 :=
  mkPoint3 (bitVal i) (bitVal j) (bitVal k)

@[simp] theorem cubeVert_zero (i j k : Fin 2) : cubeVert i j k 0 = bitVal i := by simp [cubeVert]
@[simp] theorem cubeVert_one (i j k : Fin 2) : cubeVert i j k 1 = bitVal j := by simp [cubeVert]
@[simp] theorem cubeVert_two (i j k : Fin 2) : cubeVert i j k 2 = bitVal k := by simp [cubeVert]

/-- Edge of the unit cube `[0, 1]³` running along axis `ax` at transverse coordinates `(u, v)`. -/
@[expose] noncomputable def cubeEdge (ax : Fin 3) (u v : Fin 2) : RobotEdge where
  a := bitVal u • cubeAxisVec (axisNext ax) + bitVal v • cubeAxisVec (axisPrev ax)
  b := bitVal u • cubeAxisVec (axisNext ax) + bitVal v • cubeAxisVec (axisPrev ax) + cubeAxisVec ax
  hne := by
    intro h
    have hax := congrArg (fun p : Point3 => p ax) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      cubeAxisVec_apply_ne (axisNext_ne ax).symm,
      cubeAxisVec_apply_ne (axisPrev_ne ax).symm,
      cubeAxisVec_apply_self] at hax
    linarith

theorem cubeEdge_a (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).a =
      bitVal u • cubeAxisVec (axisNext ax) + bitVal v • cubeAxisVec (axisPrev ax) := rfl
theorem cubeEdge_b (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).b =
      bitVal u • cubeAxisVec (axisNext ax) + bitVal v • cubeAxisVec (axisPrev ax) +
        cubeAxisVec ax := rfl

theorem cubeEdge_dir (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).dir = cubeAxisVec ax := by
  simp [RobotEdge.dir_eq_sub, cubeEdge]

theorem cubeEdge_a_self (ax : Fin 3) (u v : Fin 2) : (cubeEdge ax u v).a ax = 0 := by
  simp [cubeEdge, cubeAxisVec_apply_ne (axisNext_ne ax).symm,
    cubeAxisVec_apply_ne (axisPrev_ne ax).symm]

theorem cubeEdge_a_next (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).a (axisNext ax) = bitVal u := by
  simp [cubeEdge, cubeAxisVec_apply_self,
    cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax)]

theorem cubeEdge_a_prev (ax : Fin 3) (u v : Fin 2) :
    (cubeEdge ax u v).a (axisPrev ax) = bitVal v := by
  simp [cubeEdge, cubeAxisVec_apply_self,
    cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax).symm]

theorem cubeEdge_a_coord_eq_zero_or_one (ax : Fin 3) (u v : Fin 2) (k : Fin 3) :
    (cubeEdge ax u v).a k = 0 ∨ (cubeEdge ax u v).a k = 1 := by
  fin_cases ax <;> fin_cases k <;> fin_cases u <;> fin_cases v <;>
    simp [cubeEdge, cubeAxisVec, axisNext, axisPrev, bitVal]

theorem mem_cubeEdge_toSet_iff (ax : Fin 3) (u v : Fin 2) (p : Point3) :
    p ∈ (cubeEdge ax u v).toSet ↔
      p ax ∈ Icc (0 : ℝ) 1 ∧ p (axisNext ax) = bitVal u ∧ p (axisPrev ax) = bitVal v := by
  rw [RobotEdge.toSet_eq_segment, segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hdir : (cubeEdge ax u v).b - (cubeEdge ax u v).a = cubeAxisVec ax := cubeEdge_dir ax u v
    rw [hdir]
    refine ⟨?_, ?_, ?_⟩
    · simp [cubeEdge_a_self, cubeAxisVec_apply_self, ht]
    · simp [cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax)]
    · simp [cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax)]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p ax, h1, ?_⟩
    have hdir : (cubeEdge ax u v).b - (cubeEdge ax u v).a = cubeAxisVec ax := cubeEdge_dir ax u v
    rw [hdir]
    apply point3_ext_axis ax
    · simp [cubeEdge_a_self, cubeAxisVec_apply_self]
    · simp [cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax), h2]
    · simp [cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax), h3]

theorem mem_cubeEdge_openSet_iff (ax : Fin 3) (u v : Fin 2) (p : Point3) :
    p ∈ (cubeEdge ax u v).openSet ↔
      p ax ∈ Ioo (0 : ℝ) 1 ∧ p (axisNext ax) = bitVal u ∧ p (axisPrev ax) = bitVal v := by
  rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hdir : (cubeEdge ax u v).b - (cubeEdge ax u v).a = cubeAxisVec ax := cubeEdge_dir ax u v
    rw [hdir]
    refine ⟨?_, ?_, ?_⟩
    · simp [cubeEdge_a_self, cubeAxisVec_apply_self, ht]
    · simp [cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax)]
    · simp [cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax)]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p ax, h1, ?_⟩
    have hdir : (cubeEdge ax u v).b - (cubeEdge ax u v).a = cubeAxisVec ax := cubeEdge_dir ax u v
    rw [hdir]
    apply point3_ext_axis ax
    · simp [cubeEdge_a_self, cubeAxisVec_apply_self]
    · simp [cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax), h2]
    · simp [cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax), h3]

theorem cubeEdge_parallel_iff (ax₁ ax₂ : Fin 3) (u₁ v₁ u₂ v₂ : Fin 2) :
    AreParallel3 (cubeEdge ax₁ u₁ v₁).dir (cubeEdge ax₂ u₂ v₂).dir ↔ ax₁ = ax₂ := by
  rw [cubeEdge_dir, cubeEdge_dir, areParallel3_iff]
  constructor
  · intro h
    by_contra hne
    fin_cases ax₁ <;> fin_cases ax₂
    all_goals first
      | exact hne rfl
      | (have h0 := congrArg (fun p : Point3 => p 0) h
         have h1 := congrArg (fun p : Point3 => p 1) h
         have h2 := congrArg (fun p : Point3 => p 2) h
         simp [cubeAxisVec] at h0 h1 h2)
  · rintro rfl; fin_cases ax₁ <;> apply point3_ext <;> simp [cubeAxisVec]

/-- Face of the unit cube `[0, 1]³` perpendicular to axis `ax` at coordinate `bitVal side`. -/
@[expose] noncomputable def cubeFace (ax : Fin 3) (side : Fin 2) : RobotFace where
  toSet := {p | p ax = bitVal side ∧
    p (axisNext ax) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Icc (0 : ℝ) 1}
  relint := {p | p ax = bitVal side ∧
    p (axisNext ax) ∈ Ioo (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Ioo (0 : ℝ) 1}
  normal := cubeAxisVec ax
  hnormal := cubeAxisVec_ne_zero ax
  origin := bitVal side • cubeAxisVec ax
  subset_plane := fun x hx => by
    rw [inner_cubeAxisVec]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
    exact sub_eq_zero.mpr hx.1
  relint_subset := fun _ hp => ⟨hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
  relint_open := fun p hp => by
    let r : ℝ := min (min (p (axisNext ax)) (1 - p (axisNext ax)))
      (min (p (axisPrev ax)) (1 - p (axisPrev ax)))
    have hr : 0 < r := lt_min (lt_min hp.2.1.1 (sub_pos.mpr hp.2.1.2))
      (lt_min hp.2.2.1 (sub_pos.mpr hp.2.2.2))
    refine ⟨r, hr, fun q hq hqp => ?_⟩
    rw [inner_cubeAxisVec] at hq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one] at hq
    have hcoord : ∀ k : Fin 3, |q k - p k| < r := fun k => by
      calc |q k - p k| = ‖(q - p) k‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) k
        _ < r := hqp
    have h1 := abs_lt.mp (lt_of_lt_of_le (hcoord (axisNext ax))
      ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := abs_lt.mp (lt_of_lt_of_le (hcoord (axisNext ax))
      ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := abs_lt.mp (lt_of_lt_of_le (hcoord (axisPrev ax))
      ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := abs_lt.mp (lt_of_lt_of_le (hcoord (axisPrev ax))
      ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨sub_eq_zero.mp hq, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  isCompact := by
    have hcl : IsClosed {p : Point3 | p ax = bitVal side ∧
        p (axisNext ax) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Icc (0 : ℝ) 1} := by
      have heq : {p : Point3 | p ax = bitVal side ∧
          p (axisNext ax) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Icc (0 : ℝ) 1} =
          {p : Point3 | p ax = bitVal side} ∩
          ({p : Point3 | p (axisNext ax) ∈ Icc (0 : ℝ) 1} ∩
           {p : Point3 | p (axisPrev ax) ∈ Icc (0 : ℝ) 1}) := by ext p; simp
      rw [heq]
      refine (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) ax)
        continuous_const).inter ?_
      exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ)
        (axisNext ax))).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (axisPrev ax)))
    have hsub : {p : Point3 | p ax = bitVal side ∧
        p (axisNext ax) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Icc (0 : ℝ) 1} ⊆
        Metric.closedBall (0 : Point3) 2 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcube : p ∈ unitCubeBody := (mem_unitCubeBody_axis ax p).mpr
        ⟨hp.1 ▸ bitVal_mem_Icc side, hp.2.1, hp.2.2⟩
      have hsq : ‖p‖ ^ 2 ≤ 4 := by
        rw [norm_sq_point3]
        nlinarith [hcube.1.1, hcube.1.2, hcube.2.1.1, hcube.2.1.2, hcube.2.2.1, hcube.2.2.2]
      nlinarith [norm_nonneg p]
    exact (isCompact_closedBall (0 : Point3) 2).of_isClosed_subset hcl hsub
  convex_relint := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.1, hy.1]
      linear_combination bitVal side * hab
    · exact (convex_Ioo 0 1) hx.2.1 hy.2.1 ha hb hab
    · exact (convex_Ioo 0 1) hx.2.2 hy.2.2 ha hb hab

@[simp] theorem cubeFace_normal (ax : Fin 3) (side : Fin 2) :
    (cubeFace ax side).normal = cubeAxisVec ax := rfl
@[simp] theorem cubeFace_origin (ax : Fin 3) (side : Fin 2) :
    (cubeFace ax side).origin = bitVal side • cubeAxisVec ax := rfl
theorem mem_cubeFace_relint_iff (ax : Fin 3) (side : Fin 2) {p : Point3} :
    p ∈ (cubeFace ax side).relint ↔
      p ax = bitVal side ∧ p (axisNext ax) ∈ Ioo (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl
theorem mem_cubeFace_toSet_iff (ax : Fin 3) (side : Fin 2) {p : Point3} :
    p ∈ (cubeFace ax side).toSet ↔
      p ax = bitVal side ∧ p (axisNext ax) ∈ Icc (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

theorem cubeFace_parallel_iff (ax₁ ax₂ : Fin 3) (s₁ s₂ : Fin 2) :
    AreParallel3 (cubeFace ax₁ s₁).normal (cubeFace ax₂ s₂).normal ↔ ax₁ = ax₂ := by
  simpa [cubeFace, cubeEdge_dir] using cubeEdge_parallel_iff ax₁ ax₂ 0 0 0 0

theorem isClosed_unitCubeBody : IsClosed unitCubeBody := by
  have h : unitCubeBody =
      {p : Point3 | p 0 ∈ Icc (0 : ℝ) 1} ∩
      ({p : Point3 | p 1 ∈ Icc (0 : ℝ) 1} ∩ {p : Point3 | p 2 ∈ Icc (0 : ℝ) 1}) := by
    ext p; simp [mem_unitCubeBody_iff]
  rw [h]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

theorem isCompact_unitCubeBody : IsCompact unitCubeBody := by
  have hsub : unitCubeBody ⊆ Metric.closedBall (0 : Point3) 2 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 4 := by
      rw [norm_sq_point3]
      nlinarith [hp.1.1, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2]
    nlinarith [norm_nonneg p]
  exact (isCompact_closedBall (0 : Point3) 2).of_isClosed_subset isClosed_unitCubeBody hsub

theorem convex_unitCubeBody : Convex ℝ unitCubeBody := by
  intro x hx y hy a b ha hb hab
  exact ⟨(convex_Icc 0 1) hx.1 hy.1 ha hb hab,
    (convex_Icc 0 1) hx.2.1 hy.2.1 ha hb hab,
    (convex_Icc 0 1) hx.2.2 hy.2.2 ha hb hab⟩

theorem interior_unitCubeBody :
    interior unitCubeBody =
      {p : Point3 | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 ∧ p 2 ∈ Ioo (0 : ℝ) 1} := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp) with ⟨ε, hε, hball⟩
    have hcoord : ∀ k : Fin 3, p k ∈ Ioo (0 : ℝ) 1 := fun k => by
      have hplus : p + (ε / 2) • cubeAxisVec k ∈ unitCubeBody := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hε), norm_cubeAxisVec, mul_one]
        linarith
      have hminus : p - (ε / 2) • cubeAxisVec k ∈ unitCubeBody := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (half_pos hε), norm_cubeAxisVec, mul_one]
        linarith
      have h1 := ((mem_unitCubeBody_axis k _).mp hplus).1.2
      have h2 := ((mem_unitCubeBody_axis k _).mp hminus).1.1
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        cubeAxisVec_apply_self, mul_one] at h1 h2
      exact ⟨by linarith, by linarith⟩
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  · refine interior_maximal (fun p hp =>
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩) ?_
    have h : {p : Point3 | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 ∧ p 2 ∈ Ioo (0 : ℝ) 1} =
        {p : Point3 | p 0 ∈ Ioo (0 : ℝ) 1} ∩
        ({p : Point3 | p 1 ∈ Ioo (0 : ℝ) 1} ∩ {p : Point3 | p 2 ∈ Ioo (0 : ℝ) 1}) := by
      ext p; simp
    rw [h]
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

/-- The 8 vertices of the canonical unit cube `[0, 1]³`. -/
@[expose] noncomputable def cubeVertices : Finset Point3 := by
  classical
  exact (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).image (fun t => cubeVert t.1 t.2.1 t.2.2)

/-- The 12 axis-aligned edges of the canonical unit cube `[0, 1]³`. -/
@[expose] noncomputable def cubeEdges : Finset RobotEdge := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin 2 × Fin 2)).image (fun t => cubeEdge t.1 t.2.1 t.2.2)

/-- The 6 axis-aligned faces of the canonical unit cube `[0, 1]³`. -/
@[expose] noncomputable def cubeFaces : Finset RobotFace := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin 2)).image (fun t => cubeFace t.1 t.2)

/-- The canonical unit cube robot `B = [0, 1]³` (`main.tex:344`) as a `ConvexPolyhedralRobot`. -/
noncomputable def unitCubeRobot : ConvexPolyhedralRobot where
  body := unitCubeBody
  isCompact := isCompact_unitCubeBody
  convex := convex_unitCubeBody
  vertices := cubeVertices
  edges := cubeEdges
  faces := cubeFaces
  body_eq_convexHull := by
    classical
    have hvert_mem : ∀ i j k : Fin 2, cubeVert i j k ∈ cubeVertices := fun i j k =>
      Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩
    have hverts_sub : (cubeVertices : Set Point3) ⊆ unitCubeBody := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨⟨i, j, k⟩, _, rfl⟩
      exact ⟨by simpa [cubeVert] using bitVal_mem_Icc i,
        by simpa [cubeVert] using bitVal_mem_Icc j,
        by simpa [cubeVert] using bitVal_mem_Icc k⟩
    apply Set.Subset.antisymm
    · intro p hp
      have hcv := convex_convexHull ℝ (cubeVertices : Set Point3)
      have hv : ∀ i j k : Fin 2, cubeVert i j k ∈ convexHull ℝ (cubeVertices : Set Point3) :=
        fun i j k => subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvert_mem i j k))
      have hline : ∀ j k : Fin 2,
          (1 - p 0) • cubeVert 0 j k + p 0 • cubeVert 1 j k ∈
            convexHull ℝ (cubeVertices : Set Point3) := fun j k =>
        hcv (hv 0 j k) (hv 1 j k) (sub_nonneg.mpr hp.1.2) hp.1.1 (sub_add_cancel 1 (p 0))
      have hsq : ∀ k : Fin 2,
          (1 - p 1) • ((1 - p 0) • cubeVert 0 0 k + p 0 • cubeVert 1 0 k) +
            p 1 • ((1 - p 0) • cubeVert 0 1 k + p 0 • cubeVert 1 1 k) ∈
            convexHull ℝ (cubeVertices : Set Point3) := fun k =>
        hcv (hline 0 k) (hline 1 k) (sub_nonneg.mpr hp.2.1.2) hp.2.1.1 (sub_add_cancel 1 (p 1))
      have htot := hcv (hsq 0) (hsq 1) (sub_nonneg.mpr hp.2.2.2) hp.2.2.1 (sub_add_cancel 1 (p 2))
      have heq : (1 - p 2) • ((1 - p 1) • ((1 - p 0) • cubeVert 0 0 0 + p 0 • cubeVert 1 0 0) +
            p 1 • ((1 - p 0) • cubeVert 0 1 0 + p 0 • cubeVert 1 1 0)) +
          p 2 • ((1 - p 1) • ((1 - p 0) • cubeVert 0 0 1 + p 0 • cubeVert 1 0 1) +
            p 1 • ((1 - p 0) • cubeVert 0 1 1 + p 0 • cubeVert 1 1 1)) = p := by
        apply point3_ext <;> simp [cubeVert, bitVal] <;> ring
      rwa [heq] at htot
    · exact convexHull_min hverts_sub convex_unitCubeBody
  vertices_extreme := by
    classical
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨i, j, k⟩, _, rfl⟩
    refine ⟨⟨by simpa [cubeVert] using bitVal_mem_Icc i,
      by simpa [cubeVert] using bitVal_mem_Icc j,
      by simpa [cubeVert] using bitVal_mem_Icc k⟩, ?_⟩
    intro x hx y hy hmem
    rw [openSegment_eq_image] at hmem
    rcases hmem with ⟨t, ht, hcomb⟩
    have hfix : ∀ (c : Fin 3), (cubeVert i j k) c = 0 ∨ (cubeVert i j k) c = 1 →
        x c ∈ Icc (0 : ℝ) 1 → y c ∈ Icc (0 : ℝ) 1 →
        x c = (cubeVert i j k) c ∧ y c = (cubeVert i j k) c := fun c h01 hxc hyc => by
      have hc := congrArg (fun q : Point3 => q c) hcomb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
      rcases h01 with h0 | h1
      · rw [h0] at hc; exact ⟨by nlinarith [ht.1, ht.2, hxc.1, hyc.1],
          by nlinarith [ht.1, ht.2, hxc.1, hyc.1]⟩
      · rw [h1] at hc; exact ⟨by nlinarith [ht.1, ht.2, hxc.2, hyc.2],
          by nlinarith [ht.1, ht.2, hxc.2, hyc.2]⟩
    have h0 := hfix 0 (by simpa [cubeVert] using bitVal_eq_zero_or_one i) hx.1 hy.1
    have h1 := hfix 1 (by simpa [cubeVert] using bitVal_eq_zero_or_one j) hx.2.1 hy.2.1
    have h2 := hfix 2 (by simpa [cubeVert] using bitVal_eq_zero_or_one k) hx.2.2 hy.2.2
    exact point3_ext h0.1 h1.1 h2.1
  edges_subset := by
    classical
    intro e he p hp
    rcases Finset.mem_image.mp he with ⟨⟨ax, u, v⟩, _, rfl⟩
    rcases (mem_cubeEdge_toSet_iff ax u v p).mp hp with ⟨h1, h2, h3⟩
    exact (mem_unitCubeBody_axis ax p).mpr ⟨h1, h2 ▸ bitVal_mem_Icc u, h3 ▸ bitVal_mem_Icc v⟩
  faces_subset := by
    classical
    intro F hF p hp
    rcases Finset.mem_image.mp hF with ⟨⟨ax, side⟩, _, rfl⟩
    exact (mem_unitCubeBody_axis ax p).mpr ⟨hp.1 ▸ bitVal_mem_Icc side, hp.2.1, hp.2.2⟩
  edge_verts_mem := by
    classical
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨ax, u, v⟩, _, rfl⟩
    have hmem_bit : ∀ q : Point3, (∀ c : Fin 3, q c = 0 ∨ q c = 1) → q ∈ cubeVertices :=
      fun q hq => by
        have hex : ∀ c : Fin 3, ∃ b : Fin 2, q c = bitVal b := fun c => by
          rcases hq c with h0 | h1
          · exact ⟨0, by simp [bitVal, h0]⟩
          · exact ⟨1, by simp [bitVal, h1]⟩
        rcases hex 0 with ⟨i, hi⟩; rcases hex 1 with ⟨j, hj⟩; rcases hex 2 with ⟨k, hk⟩
        have hqeq : q = cubeVert i j k := point3_ext (by simp [cubeVert, hi])
          (by simp [cubeVert, hj]) (by simp [cubeVert, hk])
        rw [hqeq]; exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩
    refine ⟨hmem_bit _ (cubeEdge_a_coord_eq_zero_or_one ax u v), hmem_bit _ fun c => ?_⟩
    fin_cases ax <;> fin_cases c <;> fin_cases u <;> fin_cases v <;>
      simp [cubeEdge, cubeAxisVec, axisNext, axisPrev, bitVal]
  face_frontier_subset_edges := by
    classical
    intro F hF p ⟨hpF, hpnot⟩
    rcases Finset.mem_image.mp hF with ⟨⟨ax, side⟩, _, rfl⟩
    have hnot : ¬ (p (axisNext ax) ∈ Ioo (0 : ℝ) 1 ∧ p (axisPrev ax) ∈ Ioo (0 : ℝ) 1) :=
      fun h => hpnot ⟨hpF.1, h.1, h.2⟩
    have hbdry : (p (axisNext ax) = 0 ∨ p (axisNext ax) = 1) ∨
        (p (axisPrev ax) = 0 ∨ p (axisPrev ax) = 1) := by
      by_contra h
      push Not at h
      exact hnot ⟨⟨lt_of_le_of_ne hpF.2.1.1 (Ne.symm h.1.1), lt_of_le_of_ne hpF.2.1.2 h.1.2⟩,
        ⟨lt_of_le_of_ne hpF.2.2.1 (Ne.symm h.2.1), lt_of_le_of_ne hpF.2.2.2 h.2.2⟩⟩
    rcases hbdry with hnext | hprev
    · have hu : ∃ u : Fin 2, p (axisNext ax) = bitVal u := by
        rcases hnext with h0 | h1
        · exact ⟨0, by simp [bitVal, h0]⟩
        · exact ⟨1, by simp [bitVal, h1]⟩
      rcases hu with ⟨u, hu⟩
      refine Set.mem_iUnion₂.mpr ⟨cubeEdge (axisPrev ax) side u,
        Finset.mem_image.mpr ⟨(axisPrev ax, side, u), Finset.mem_univ _, rfl⟩, ?_⟩
      rw [mem_cubeEdge_toSet_iff]
      have h1 : axisNext (axisPrev ax) = ax := by fin_cases ax <;> rfl
      have h2 : axisPrev (axisPrev ax) = axisNext ax := by fin_cases ax <;> rfl
      rw [h1, h2]
      exact ⟨hpF.2.2, hpF.1, hu⟩
    · have hv : ∃ v : Fin 2, p (axisPrev ax) = bitVal v := by
        rcases hprev with h0 | h1
        · exact ⟨0, by simp [bitVal, h0]⟩
        · exact ⟨1, by simp [bitVal, h1]⟩
      rcases hv with ⟨v, hv⟩
      refine Set.mem_iUnion₂.mpr ⟨cubeEdge (axisNext ax) v side,
        Finset.mem_image.mpr ⟨(axisNext ax, v, side), Finset.mem_univ _, rfl⟩, ?_⟩
      rw [mem_cubeEdge_toSet_iff]
      have h1 : axisNext (axisNext ax) = axisPrev ax := by fin_cases ax <;> rfl
      have h2 : axisPrev (axisNext ax) = ax := by fin_cases ax <;> rfl
      rw [h1, h2]
      exact ⟨hpF.2.1, hv, hpF.1⟩
  frontier_subset_features := by
    classical
    intro p hp
    rw [frontier, isClosed_unitCubeBody.closure_eq, interior_unitCubeBody] at hp
    rcases hp with ⟨hcube, hnotint⟩
    have hcase : ∀ c : Fin 3, p c ∈ Ioo (0 : ℝ) 1 ∨ ∃ b : Fin 2, p c = bitVal b := fun c => by
      have hc : p c ∈ Icc (0 : ℝ) 1 := ((mem_unitCubeBody_axis c p).mp hcube).1
      by_cases h0 : p c = 0
      · exact Or.inr ⟨0, by simp [bitVal, h0]⟩
      · by_cases h1 : p c = 1
        · exact Or.inr ⟨1, by simp [bitVal, h1]⟩
        · exact Or.inl ⟨lt_of_le_of_ne hc.1 (Ne.symm h0), lt_of_le_of_ne hc.2 h1⟩
    rcases hcase 0 with h0 | ⟨b0, hb0⟩ <;> rcases hcase 1 with h1 | ⟨b1, hb1⟩ <;>
      rcases hcase 2 with h2 | ⟨b2, hb2⟩
    · exact absurd ⟨h0, h1, h2⟩ hnotint
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨cubeFace 2 b2,
        Finset.mem_image.mpr ⟨(2, b2), Finset.mem_univ _, rfl⟩, ⟨hb2, h0, h1⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨cubeFace 1 b1,
        Finset.mem_image.mpr ⟨(1, b1), Finset.mem_univ _, rfl⟩, ⟨hb1, h2, h0⟩⟩)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨cubeEdge 0 b1 b2,
        Finset.mem_image.mpr ⟨(0, b1, b2), Finset.mem_univ _, rfl⟩,
        (mem_cubeEdge_openSet_iff 0 b1 b2 p).mpr ⟨h0, hb1, hb2⟩⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨cubeFace 0 b0,
        Finset.mem_image.mpr ⟨(0, b0), Finset.mem_univ _, rfl⟩, ⟨hb0, h1, h2⟩⟩)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨cubeEdge 1 b2 b0,
        Finset.mem_image.mpr ⟨(1, b2, b0), Finset.mem_univ _, rfl⟩,
        (mem_cubeEdge_openSet_iff 1 b2 b0 p).mpr ⟨h1, hb2, hb0⟩⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨cubeEdge 2 b0 b1,
        Finset.mem_image.mpr ⟨(2, b0, b1), Finset.mem_univ _, rfl⟩,
        (mem_cubeEdge_openSet_iff 2 b0 b1 p).mpr ⟨h2, hb0, hb1⟩⟩))
    · left; left
      have hpeq : p = cubeVert b0 b1 b2 := point3_ext (by simp [cubeVert, hb0])
        (by simp [cubeVert, hb1]) (by simp [cubeVert, hb2])
      rw [hpeq]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(b0, b1, b2), Finset.mem_univ _, rfl⟩)
  face_local_shift := by
    classical
    intro F hF b₀ hb₀
    rcases Finset.mem_image.mp hF with ⟨⟨ax, side⟩, _, rfl⟩
    let r : ℝ := min (min (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
      (min (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax))) / 2
    have hr : 0 < r := half_pos (lt_min (lt_min hb₀.2.1.1 (sub_pos.mpr hb₀.2.1.2))
      (lt_min hb₀.2.2.1 (sub_pos.mpr hb₀.2.2.2)))
    refine ⟨r, hr, fun b u hb hbb0 hu_orth hu_norm => ?_⟩
    have huax : u ax = 0 := by simpa [cubeFace, inner_cubeAxisVec] using hu_orth
    have hbound : ∀ k : Fin 3, |(b + u) k - b₀ k| < 2 * r := fun k => by
      have h1 : |b k - b₀ k| < r := by
        have hle := PiLp.norm_apply_le (b - b₀) k
        simp only [Real.norm_eq_abs, PiLp.sub_apply] at hle; linarith
      have h2 : |u k| < r := by
        have hle := PiLp.norm_apply_le u k
        simp only [Real.norm_eq_abs] at hle; linarith
      have htri : |(b + u) k - b₀ k| ≤ |b k - b₀ k| + |u k| := by
        simpa [PiLp.add_apply, add_sub_right_comm] using abs_add_le (b k - b₀ k) (u k)
      linarith
    have h1 := abs_lt.mp (lt_of_lt_of_le (hbound (axisNext ax))
      (show 2 * r ≤ b₀ (axisNext ax) by
        dsimp only [r]
        have := (min_le_left (min (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
          (min (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))).trans
          (min_le_left (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
        linarith))
    have h2 := abs_lt.mp (lt_of_lt_of_le (hbound (axisNext ax))
      (show 2 * r ≤ 1 - b₀ (axisNext ax) by
        dsimp only [r]
        have := (min_le_left (min (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
          (min (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))).trans
          (min_le_right (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
        linarith))
    have h3 := abs_lt.mp (lt_of_lt_of_le (hbound (axisPrev ax))
      (show 2 * r ≤ b₀ (axisPrev ax) by
        dsimp only [r]
        have := (min_le_right (min (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
          (min (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))).trans
          (min_le_left (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))
        linarith))
    have h4 := abs_lt.mp (lt_of_lt_of_le (hbound (axisPrev ax))
      (show 2 * r ≤ 1 - b₀ (axisPrev ax) by
        dsimp only [r]
        have := (min_le_right (min (b₀ (axisNext ax)) (1 - b₀ (axisNext ax)))
          (min (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))).trans
          (min_le_right (b₀ (axisPrev ax)) (1 - b₀ (axisPrev ax)))
        linarith))
    refine (mem_unitCubeBody_axis ax (b + u)).mpr ⟨?_, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
    have hbax := ((mem_unitCubeBody_axis ax b).mp hb).1
    simpa [PiLp.add_apply, huax] using hbax
  edge_local_shift := by
    classical
    intro e he b₀ hb₀
    rcases Finset.mem_image.mp he with ⟨⟨ax, u, v⟩, _, rfl⟩
    rcases (mem_cubeEdge_openSet_iff ax u v b₀).mp hb₀ with ⟨hb0ax, _, _⟩
    let r : ℝ := min (b₀ ax) (1 - b₀ ax) / 2
    have hr : 0 < r := half_pos (lt_min hb0ax.1 (sub_pos.mpr hb0ax.2))
    refine ⟨r, hr, fun b s hb hbb0 hs => ?_⟩
    rw [cubeEdge_dir]
    have hba := (mem_unitCubeBody_axis ax b).mp hb
    have hdiff : |b ax - b₀ ax| < r := by
      have hle := PiLp.norm_apply_le (b - b₀) ax
      simp only [Real.norm_eq_abs, PiLp.sub_apply] at hle; linarith
    have htri : |(b + s • cubeAxisVec ax) ax - b₀ ax| < 2 * r := by
      have h1 : |(b + s • cubeAxisVec ax) ax - b₀ ax| ≤ |b ax - b₀ ax| + |s| := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
        simpa [add_sub_right_comm] using abs_add_le (b ax - b₀ ax) s
      linarith
    have h1 := abs_lt.mp (lt_of_lt_of_le htri
      (show 2 * r ≤ b₀ ax by dsimp only [r]; linarith [min_le_left (b₀ ax) (1 - b₀ ax)]))
    have h2 := abs_lt.mp (lt_of_lt_of_le htri
      (show 2 * r ≤ 1 - b₀ ax by dsimp only [r]; linarith [min_le_right (b₀ ax) (1 - b₀ ax)]))
    refine (mem_unitCubeBody_axis ax _).mpr ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simpa [PiLp.add_apply, PiLp.smul_apply, cubeAxisVec_apply_ne (axisNext_ne ax)] using hba.2.1
    · simpa [PiLp.add_apply, PiLp.smul_apply, cubeAxisVec_apply_ne (axisPrev_ne ax)] using hba.2.2

theorem unitCubeRobot_body : unitCubeRobot.body = unitCubeBody := by rfl

theorem mem_unitCubeRobot_vertices (p : Point3) :
    p ∈ unitCubeRobot.vertices ↔ ∃ i j k : Fin 2, cubeVert i j k = p := by
  classical
  change p ∈ cubeVertices ↔ _
  simp only [cubeVertices, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

theorem mem_unitCubeRobot_edges (e : RobotEdge) :
    e ∈ unitCubeRobot.edges ↔ ∃ ax : Fin 3, ∃ u v : Fin 2, cubeEdge ax u v = e := by
  classical
  change e ∈ cubeEdges ↔ _
  simp only [cubeEdges, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

theorem mem_unitCubeRobot_faces (F : RobotFace) :
    F ∈ unitCubeRobot.faces ↔ ∃ ax : Fin 3, ∃ side : Fin 2, cubeFace ax side = F := by
  classical
  change F ∈ cubeFaces ↔ _
  simp only [cubeFaces, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

theorem unitCubeRobot_vertices_card_le : unitCubeRobot.vertices.card ≤ 8 := by
  classical
  change cubeVertices.card ≤ 8
  exact Finset.card_image_le.trans (by simp)

/-- For any vertex `p` of the unit cube and any coordinate axis `ax`, the unit-length segment
from `p` in direction `± cubeAxisVec ax` (inward into `[0, 1]³`) lies inside `unitCubeBody`. -/
theorem cube_vertex_slide_segment {p : Point3} (hp : p ∈ unitCubeRobot.vertices) (ax : Fin 3) :
    let s : ℝ := if p ax = 0 then 1 else -1
    (s = 1 ∨ s = -1) ∧ ∀ τ ∈ Icc (0 : ℝ) 1, p + (τ * s) • cubeAxisVec ax ∈ unitCubeRobot.body := by
  rcases (mem_unitCubeRobot_vertices p).mp hp with ⟨i, j, k, rfl⟩
  have hp_cube : cubeVert i j k ∈ unitCubeBody :=
    ⟨by simpa [cubeVert] using bitVal_mem_Icc i,
      by simpa [cubeVert] using bitVal_mem_Icc j,
      by simpa [cubeVert] using bitVal_mem_Icc k⟩
  have h01 : (cubeVert i j k) ax = 0 ∨ (cubeVert i j k) ax = 1 := by
    fin_cases ax <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubeVert, bitVal]
  intro s
  refine ⟨by dsimp only [s]; split_ifs <;> simp, fun τ hτ => ?_⟩
  rw [unitCubeRobot_body, mem_unitCubeBody_axis ax]
  have hax := (mem_unitCubeBody_axis ax (cubeVert i j k)).mp hp_cube
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
    dsimp only [s]
    rcases h01 with h0 | h1
    · simp only [h0, ↓reduceIte, zero_add, mul_one]; exact hτ
    · simp only [h1, one_ne_zero, ↓reduceIte, mul_neg, mul_one]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply, cubeAxisVec_apply_ne (axisNext_ne ax)] using hax.2.1
  · simpa [PiLp.add_apply, PiLp.smul_apply, cubeAxisVec_apply_ne (axisPrev_ne ax)] using hax.2.2

/-- Sliding a point on a non-parallel edge `cubeEdge ax' u v` (`ax' ≠ ax`) inward along `ax`
for any `τ ∈ (0, 1)` lands in the relative interior of the unique cube face spanned by `ax'` and
`ax`. -/
theorem cube_edge_slide_to_faceRelint {ax ax' : Fin 3} (hne : ax' ≠ ax) (u v : Fin 2) :
    ∃ (third : Fin 3) (side : Fin 2) (s : ℝ),
      third ≠ ax ∧ third ≠ ax' ∧ (s = 1 ∨ s = -1) ∧
      (s = if (cubeEdge ax' u v).a ax = 0 then 1 else -1) ∧
      ∀ b₀ ∈ (cubeEdge ax' u v).openSet, ∀ τ ∈ Ioo (0 : ℝ) 1,
        b₀ + (τ * s) • cubeAxisVec ax ∈ (cubeFace third side).relint := by
  have hcases : ax = axisNext ax' ∨ ax = axisPrev ax' := by
    fin_cases ax <;> fin_cases ax' <;> simp [axisNext, axisPrev] at hne ⊢
  rcases hcases with rfl | rfl
  · -- `ax = axisNext ax'`, so `third = axisPrev ax'`, `side = v`, `s` determined by `u`!
    refine ⟨axisPrev ax', v, if bitVal u = 0 then 1 else -1,
      (axisNext_ne_axisPrev ax').symm, axisPrev_ne ax',
      by split_ifs <;> simp, by rw [cubeEdge_a_next], fun b₀ hb₀ τ hτ => ?_⟩
    rcases (mem_cubeEdge_openSet_iff ax' u v b₀).mp hb₀ with ⟨hbax', hbu, hbv⟩
    have h1 : axisNext (axisPrev ax') = ax' := by fin_cases ax' <;> rfl
    have h2 : axisPrev (axisPrev ax') = axisNext ax' := by fin_cases ax' <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax').symm, hbv, mul_zero, add_zero]
    · rw [h1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        cubeAxisVec_apply_ne (axisNext_ne ax').symm, mul_zero, add_zero]
      exact hbax'
    · rw [h2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one, hbu]
      fin_cases u
      · simpa [bitVal] using hτ
      · have hb1 : bitVal ⟨1, by omega⟩ = 1 := by simp [bitVal]
        change bitVal ⟨1, by omega⟩ + τ * (if bitVal ⟨1, by omega⟩ = 0 then 1 else -1) ∈
          Ioo (0 : ℝ) 1
        simp only [hb1, one_ne_zero, ↓reduceIte]
        exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · -- `ax = axisPrev ax'`, so `third = axisNext ax'`, `side = u`, `s` determined by `v`!
    refine ⟨axisNext ax', u, if bitVal v = 0 then 1 else -1,
      axisNext_ne_axisPrev ax', axisNext_ne ax',
      by split_ifs <;> simp, by rw [cubeEdge_a_prev], fun b₀ hb₀ τ hτ => ?_⟩
    rcases (mem_cubeEdge_openSet_iff ax' u v b₀).mp hb₀ with ⟨hbax', hbu, hbv⟩
    have h1 : axisNext (axisNext ax') = axisPrev ax' := by fin_cases ax' <;> rfl
    have h2 : axisPrev (axisNext ax') = ax' := by fin_cases ax' <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax'), hbu, mul_zero, add_zero]
    · rw [h1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one, hbv]
      fin_cases v
      · simpa [bitVal] using hτ
      · have hb1 : bitVal ⟨1, by omega⟩ = 1 := by simp [bitVal]
        change bitVal ⟨1, by omega⟩ + τ * (if bitVal ⟨1, by omega⟩ = 0 then 1 else -1) ∈
          Ioo (0 : ℝ) 1
        simp only [hb1, one_ne_zero, ↓reduceIte]
        exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    · rw [h2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        cubeAxisVec_apply_ne (axisPrev_ne ax').symm, mul_zero, add_zero]
      exact hbax'

/-- Local preservation of contacts parallel to axis `ax` under small shifts `t • cubeAxisVec ax`. -/
theorem cube_preserves_strict_along_axis {scene : ObstacleScene} {ax : Fin 3}
    {O : GenericContactSpec unitCubeRobot scene} {v : Point3}
    (hpar : (∃ u v' eC heC, O = .edge (cubeEdge ax u v')
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v', rfl⟩) eC heC) ∨
        (∃ ax' side q hq, ax' ≠ ax ∧ O = .face (cubeFace ax' side)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax', side, rfl⟩) q hq))
    (hr : RealizesStrictContact O v) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → RealizesStrictContact O (v + t • cubeAxisVec ax) := by
  rcases hpar with ⟨u, v', eC, heC, rfl⟩ | ⟨ax', side, q, hq, hne, rfl⟩
  · rcases hr with ⟨c, ⟨b, hb, hbv⟩, hc⟩
    rcases (mem_cubeEdge_openSet_iff ax u v' b).mp hb with ⟨hbax, hbu, hbv'⟩
    let ε : ℝ := min (b ax) (1 - b ax)
    have hε : 0 < ε := lt_min hbax.1 (sub_pos.mpr hbax.2)
    refine ⟨ε, hε, fun t ht => ?_⟩
    have h1 := abs_lt.mp (lt_of_lt_of_le ht (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le ht (min_le_right _ _))
    refine ⟨c, ⟨b - t • cubeAxisVec ax, (mem_cubeEdge_openSet_iff ax u v' _).mpr ⟨?_, ?_, ?_⟩, ?_⟩,
      hc⟩
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
      exact ⟨by linarith, by linarith⟩
    · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hbu]
    · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hbv']
    · dsimp only
      have : (b - t • cubeAxisVec ax) + (v + t • cubeAxisVec ax) = b + v := by abel
      rw [this]; exact hbv
  · rcases hr with ⟨f, hf, hfv⟩
    have hcases : ax = axisNext ax' ∨ ax = axisPrev ax' := by
      fin_cases ax <;> fin_cases ax' <;> simp [axisNext, axisPrev] at hne ⊢
    let ε : ℝ := min (min (f (axisNext ax')) (1 - f (axisNext ax')))
      (min (f (axisPrev ax')) (1 - f (axisPrev ax')))
    have hε : 0 < ε := lt_min (lt_min hf.2.1.1 (sub_pos.mpr hf.2.1.2))
      (lt_min hf.2.2.1 (sub_pos.mpr hf.2.2.2))
    refine ⟨ε, hε, fun t ht => ⟨f - t • cubeAxisVec ax, ?_, ?_⟩⟩
    · have hfa : (f - t • cubeAxisVec ax) ax' = bitVal side := by
        simp [cubeAxisVec_apply_ne hne, hf.1]
      rcases hcases with rfl | rfl
      · have h1 := abs_lt.mp (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _)))
        have h2 := abs_lt.mp (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _)))
        refine ⟨hfa, ?_, ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
          exact ⟨by linarith, by linarith⟩
        · simp [cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax').symm, hf.2.2]
      · have h3 := abs_lt.mp (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _)))
        have h4 := abs_lt.mp (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _)))
        refine ⟨hfa, ?_, ?_⟩
        · simp [cubeAxisVec_apply_ne (axisNext_ne_axisPrev ax'), hf.2.1]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self, mul_one]
          exact ⟨by linarith, by linarith⟩
    · dsimp only
      have : (f - t • cubeAxisVec ax) + (v + t • cubeAxisVec ax) = f + v := by abel
      rw [this]; exact hfv

/-- **Unit-Cube Axis-Sliding Blocking Lemma**: if a third contact `O₃` at placement `v` is NOT
parallel to `ax` (i.e. it is a vertex contact, a non-parallel edge contact, or a face contact
perpendicular to `ax`), then sliding by `-(τ * s) • cubeAxisVec ax` for `τ ∈ (0, 1)` leaves the
free space for one of `s ∈ {1, -1}`. -/
theorem cube_third_contact_blocks_axis_slide {scene : ObstacleScene}
    (hgp : InGeneralPosition unitCubeRobot scene) {ax : Fin 3}
    {O₁ O₂ O₃ : GenericContactSpec unitCubeRobot scene}
    (h12 : O₁ ≠ O₂) (h13 : O₁ ≠ O₃) (h23 : O₂ ≠ O₃)
    (hpar1 : (∃ u v' eC heC, O₁ = .edge (cubeEdge ax u v')
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v', rfl⟩) eC heC) ∨
        (∃ ax' side q hq, ax' ≠ ax ∧ O₁ = .face (cubeFace ax' side)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax', side, rfl⟩) q hq))
    (hpar2 : (∃ u v' eC heC, O₂ = .edge (cubeEdge ax u v')
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u, v', rfl⟩) eC heC) ∨
        (∃ ax' side q hq, ax' ≠ ax ∧ O₂ = .face (cubeFace ax' side)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax', side, rfl⟩) q hq))
    {v : Point3}
    (r1 : RealizesStrictContact O₁ v) (r2 : RealizesStrictContact O₂ v)
    (r3 : RealizesStrictContact O₃ v) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1,
        ¬ IsFreePlacement unitCubeRobot.body scene (v - (τ * s) • cubeAxisVec ax) := by
  cases O₃ with
  | vertex p hp T hT =>
      rcases cube_vertex_slide_segment hp ax with ⟨hs, hseg⟩
      have hT_ax : inner ℝ T.normal (cubeAxisVec ax) ≠ 0 := by
        have h := hgp.face_not_parallel_robotEdge T hT (cubeEdge ax 0 0)
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, 0, 0, rfl⟩)
        rwa [cubeEdge_dir] at h
      exact ⟨if p ax = 0 then 1 else -1, hs, fun τ hτ =>
        not_free_of_vertex_slide_segment hT r3 (cubeAxisVec_ne_zero ax) hT_ax hs hseg hτ⟩
  | edge e₃ he₃ eC₃ heC₃ =>
      rcases (mem_unitCubeRobot_edges e₃).mp he₃ with ⟨ax', u', v', rfl⟩
      by_cases hax : ax' = ax
      · subst ax'
        exfalso
        rcases cube_preserves_strict_along_axis hpar1 r1 with ⟨ε₁, hε₁, hp1⟩
        rcases cube_preserves_strict_along_axis hpar2 r2 with ⟨ε₂, hε₂, hp2⟩
        rcases cube_preserves_strict_along_axis
          (Or.inl ⟨u', v', eC₃, heC₃, rfl⟩) r3 with ⟨ε₃, hε₃, hp3⟩
        let t : ℝ := min (min ε₁ ε₂) ε₃ / 2
        have ht_pos : 0 < t := half_pos (lt_min (lt_min hε₁ hε₂) hε₃)
        have ht1 : |t| < ε₁ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]
          linarith [(min_le_left (min ε₁ ε₂) ε₃).trans (min_le_left ε₁ ε₂)]
        have ht2 : |t| < ε₂ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]
          linarith [(min_le_left (min ε₁ ε₂) ε₃).trans (min_le_right ε₁ ε₂)]
        have ht3 : |t| < ε₃ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]; linarith [min_le_right (min ε₁ ε₂) ε₃]
        have heq := hgp.three_strict_generic_unique O₁ O₂ _ h12 h13 h23
          ⟨r1, r2, r3⟩ ⟨hp1 t ht1, hp2 t ht2, hp3 t ht3⟩
        have hzero : t • cubeAxisVec ax = 0 := by
          have := congrArg (· - v) heq.symm; simpa using this
        exact absurd (smul_eq_zero.mp hzero)
          (by push Not; exact ⟨ht_pos.ne', cubeAxisVec_ne_zero ax⟩)
      · rcases cube_edge_slide_to_faceRelint hax u' v' with ⟨third, side, s, _, _, hs, _, hpush⟩
        refine ⟨s, hs, fun τ hτ => ?_⟩
        rcases r3 with ⟨c₀, ⟨b₀, hb₀, hbv⟩, hc₀⟩
        have hFmem : cubeFace third side ∈ unitCubeRobot.faces :=
          (mem_unitCubeRobot_faces _).mpr ⟨third, side, rfl⟩
        have htr : inner ℝ (cubeFace third side).normal eC₃.dir ≠ 0 :=
          hgp.edge_not_parallel_robotFace eC₃ heC₃ (cubeFace third side) hFmem
        have hsum : (b₀ + (τ * s) • cubeAxisVec ax) + (v - (τ * s) • cubeAxisVec ax) = c₀ := by
          have : (b₀ + (τ * s) • cubeAxisVec ax) + (v - (τ * s) • cubeAxisVec ax) = b₀ + v := by
            abel
          rw [this]; exact hbv
        exact not_free_of_faceRelint_hits_edge hFmem (hpush b₀ hb₀ τ hτ) heC₃ hc₀ hsum htr
  | face F₃ hF₃ q₃ hq₃ =>
      rcases (mem_unitCubeRobot_faces F₃).mp hF₃ with ⟨ax', side, rfl⟩
      by_cases hax : ax' = ax
      · subst ax'
        let s : ℝ := if side = 0 then 1 else -1
        have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
        refine ⟨s, hs, fun τ hτ => ?_⟩
        rcases r3 with ⟨f₀, hf₀, hfv⟩
        have hint : f₀ + (τ * s) • cubeAxisVec ax ∈ interior unitCubeRobot.body := by
          rw [unitCubeRobot_body, interior_unitCubeBody]
          have hax_in : (f₀ + (τ * s) • cubeAxisVec ax) ax ∈ Ioo (0 : ℝ) 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeAxisVec_apply_self,
              mul_one, hf₀.1]
            dsimp only [s]; fin_cases side
            · simpa [bitVal] using hτ
            · simp only [bitVal]
              split_ifs with hs0
              · exact absurd hs0 (by decide)
              · simp only [mul_neg, mul_one]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          have hnext_in : (f₀ + (τ * s) • cubeAxisVec ax) (axisNext ax) ∈ Ioo (0 : ℝ) 1 := by
            simpa [cubeAxisVec_apply_ne (axisNext_ne ax)] using hf₀.2.1
          have hprev_in : (f₀ + (τ * s) • cubeAxisVec ax) (axisPrev ax) ∈ Ioo (0 : ℝ) 1 := by
            simpa [cubeAxisVec_apply_ne (axisPrev_ne ax)] using hf₀.2.2
          fin_cases ax
          · exact ⟨hax_in, hnext_in, hprev_in⟩
          · exact ⟨hprev_in, hax_in, hnext_in⟩
          · exact ⟨hnext_in, hprev_in, hax_in⟩
        rcases Set.mem_iUnion.mp hq₃ with ⟨idx, hqidx⟩
        have hqbody : q₃ ∈ (scene.obstacles idx).body :=
          (scene.obstacles idx).isCompact.isClosed.frontier_subset
            ((scene.obstacles idx).vertices_subset q₃ (Finset.mem_coe.mp hqidx))
        have hsum : (f₀ + (τ * s) • cubeAxisVec ax) + (v - (τ * s) • cubeAxisVec ax) = q₃ := by
          have : (f₀ + (τ * s) • cubeAxisVec ax) + (v - (τ * s) • cubeAxisVec ax) = f₀ + v := by
            abel
          rw [this]; exact hfv
        exact not_free_of_interior_hits_obstacle hint hqbody hsum
      · exfalso
        rcases cube_preserves_strict_along_axis hpar1 r1 with ⟨ε₁, hε₁, hp1⟩
        rcases cube_preserves_strict_along_axis hpar2 r2 with ⟨ε₂, hε₂, hp2⟩
        rcases cube_preserves_strict_along_axis
          (Or.inr ⟨ax', side, q₃, hq₃, hax, rfl⟩) r3 with ⟨ε₃, hε₃, hp3⟩
        let t : ℝ := min (min ε₁ ε₂) ε₃ / 2
        have ht_pos : 0 < t := half_pos (lt_min (lt_min hε₁ hε₂) hε₃)
        have ht1 : |t| < ε₁ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]
          linarith [(min_le_left (min ε₁ ε₂) ε₃).trans (min_le_left ε₁ ε₂)]
        have ht2 : |t| < ε₂ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]
          linarith [(min_le_left (min ε₁ ε₂) ε₃).trans (min_le_right ε₁ ε₂)]
        have ht3 : |t| < ε₃ := by
          rw [abs_of_pos ht_pos]; dsimp only [t]; linarith [min_le_right (min ε₁ ε₂) ε₃]
        have heq := hgp.three_strict_generic_unique O₁ O₂ _ h12 h13 h23
          ⟨r1, r2, r3⟩ ⟨hp1 t ht1, hp2 t ht2, hp3 t ht3⟩
        have hzero : t • cubeAxisVec ax = 0 := by
          have := congrArg (· - v) heq.symm; simpa using this
        exact absurd (smul_eq_zero.mp hzero)
          (by push Not; exact ⟨ht_pos.ne', cubeAxisVec_ne_zero ax⟩)

private lemma ncard_biUnion_const_le_cube {ι α : Type*} (s : Finset ι) (F : ι → Set α) (C : ℕ)
    (hfin : ∀ i ∈ s, (F i).Finite) (hcard : ∀ i ∈ s, (F i).ncard ≤ C) :
    (⋃ i ∈ (s : Set ι), F i).Finite ∧ (⋃ i ∈ (s : Set ι), F i).ncard ≤ s.card * C := by
  classical
  have hsum : (⋃ i ∈ (s : Set ι), F i).Finite ∧
      (⋃ i ∈ (s : Set ι), F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hfa := hfin a (Finset.mem_insert_self a s)
        have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcard i (Finset.mem_insert_of_mem hi))
        have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
            F a ∪ ⋃ i ∈ (s : Set ι), F i := by ext x; simp
        rw [hEq, Finset.sum_insert ha]
        exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  calc ∑ i ∈ s, (F i).ncard ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hcard
    _ = s.card * C := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_unitCube_slide_line_le_two {scene : ObstacleScene} {ax : Fin 3}
    {S : Set Point3} {φ : ℝ → Point3}
    (hfree_S : ∀ v ∈ S, IsFreePlacement unitCubeRobot.body scene v)
    (hsub : S ⊆ φ '' {t | t ∈ Ioo (0 : ℝ) 1 ∧ φ t ∈ S})
    (hstep : ∀ t t' : ℝ, φ t - (t' - t) • cubeAxisVec ax = φ t')
    (hblock : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ S →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ τ ∈ Ioo (0 : ℝ) 1,
        ¬ IsFreePlacement unitCubeRobot.body scene (φ t - (τ * s) • cubeAxisVec ax)) :
    S.Finite ∧ S.ncard ≤ 2 := by
  let Tset : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ φ t ∈ S}
  have hblk : ∀ t ∈ Tset, (∀ t' ∈ Tset, t' ≤ t) ∨ (∀ t' ∈ Tset, t ≤ t') := by
    intro t ⟨ht, hS⟩
    rcases hblock t ht hS with ⟨s, rfl | rfl, hnf⟩
    · left; intro t' ⟨ht', hS'⟩
      by_contra hlt; push Not at hlt
      have hτ : t' - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hlt, by linarith [ht'.2, ht.1]⟩
      have heq : φ t - ((t' - t) * 1) • cubeAxisVec ax = φ t' := by rw [mul_one]; exact hstep t t'
      exact hnf (t' - t) hτ (heq.symm ▸ hfree_S _ hS')
    · right; intro t' ⟨ht', hS'⟩
      by_contra hlt; push Not at hlt
      have hτ : t - t' ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hlt, by linarith [ht.2, ht'.1]⟩
      have heq : φ t - ((t - t') * (-1)) • cubeAxisVec ax = φ t' := by
        rw [show (t - t') * (-1) = t' - t by ring]; exact hstep t t'
      exact hnf (t - t') hτ (heq.symm ▸ hfree_S _ hS')
  have hTcard := card_sliding_legal_le_two (a := 0) (b := 1) (d := 1) (by norm_num) (T := Tset)
    (fun t ht => ht.1) (fun t ht => by
      rcases hblk t ht with hL | hR
      · left; rw [Set.disjoint_left]; intro t' ht' hI; linarith [hL t' ht', hI.1]
      · right; rw [Set.disjoint_left]; intro t' ht' hI; linarith [hR t' ht', hI.2])
  exact ⟨(hTcard.1.image φ).subset hsub,
    ((Set.ncard_le_ncard hsub (hTcard.1.image φ)).trans (Set.ncard_image_le hTcard.1)).trans
      hTcard.2⟩

/-- **1D Sliding Case (a) for the Unit Cube** (`main.tex:352`):
Triple contacts of `unitCubeRobot` involving two same or parallel edges are at most
`96 * scene.edgeCount ^ 2` (`≤ 2` per quadruple `(ax, u₁, v₁, u₂, v₂, eC₁, eC₂)`). -/
theorem card_unitCube_parallel_edge_contacts (scene : ObstacleScene)
    (hgp : InGeneralPosition unitCubeRobot scene) :
    (ParallelEdgeTripleContacts unitCubeRobot scene).Finite ∧
    (ParallelEdgeTripleContacts unitCubeRobot scene).ncard ≤ 96 * scene.edgeCount ^ 2 := by
  classical
  have hEfin := scene.finite_allEdges
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  let Idx : Finset (Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × ObstacleEdge × ObstacleEdge) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ
      (Efin ×ˢ Efin)))))
  let Slice (idx : Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × ObstacleEdge × ObstacleEdge) :
      Set Point3 :=
    let ax := idx.1
    let e₁ := cubeEdge ax idx.2.1 idx.2.2.1
    let e₂ := cubeEdge ax idx.2.2.2.1 idx.2.2.2.2.1
    let eC₁ := idx.2.2.2.2.2.1
    let eC₂ := idx.2.2.2.2.2.2
    if h : eC₁ ∈ scene.allEdges ∧ eC₂ ∈ scene.allEdges then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec unitCubeRobot scene,
          GenericContactSpec.edge e₁ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩) eC₁ h.1 ≠
            GenericContactSpec.edge e₂ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩) eC₂ h.2 ∧
          GenericContactSpec.edge e₁ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩)
              eC₁ h.1 ≠ O₃ ∧
          GenericContactSpec.edge e₂ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩)
              eC₂ h.2 ≠ O₃ ∧
          RealizesStrictContact (.edge e₁ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩)
              eC₁ h.1) v ∧
          RealizesStrictContact (.edge e₂ ((mem_unitCubeRobot_edges _).mpr ⟨ax, _, _, rfl⟩)
              eC₂ h.2) v ∧
          RealizesStrictContact O₃ v}
    else ∅
  have hper : ∀ idx ∈ Idx, (Slice idx).Finite ∧ (Slice idx).ncard ≤ 2 := by
    intro ⟨ax, u₁, v₁, u₂, v₂, eC₁, eC₂⟩ hidx
    have heC1 : eC₁ ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).2).2).2).1
    have heC2 : eC₂ ∈ scene.allEdges :=
      hEfin.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2).2).2).2).2
    simp only [Slice, heC1, heC2, and_self, ↓reduceDIte]
    let S : Set Point3 :=
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec unitCubeRobot scene,
          GenericContactSpec.edge (cubeEdge ax u₁ v₁)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₁, v₁, rfl⟩) eC₁ heC1 ≠
            GenericContactSpec.edge (cubeEdge ax u₂ v₂)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₂, v₂, rfl⟩) eC₂ heC2 ∧
          GenericContactSpec.edge (cubeEdge ax u₁ v₁)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₁, v₁, rfl⟩) eC₁ heC1 ≠ O₃ ∧
          GenericContactSpec.edge (cubeEdge ax u₂ v₂)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₂, v₂, rfl⟩) eC₂ heC2 ≠ O₃ ∧
          RealizesStrictContact (.edge (cubeEdge ax u₁ v₁)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₁, v₁, rfl⟩) eC₁ heC1) v ∧
          RealizesStrictContact (.edge (cubeEdge ax u₂ v₂)
              ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₂, v₂, rfl⟩) eC₂ heC2) v ∧
          RealizesStrictContact O₃ v}
    change S.Finite ∧ S.ncard ≤ 2
    by_cases hne : S.Nonempty
    · rcases hne with ⟨v₀, hfree₀, O₃₀, h12₀, _, _, r1₀, r2₀, _⟩
      have heC_ne : eC₁ ≠ eC₂ := by
        intro heq; subst heq
        have he12 : cubeEdge ax u₁ v₁ ≠ cubeEdge ax u₂ v₂ := fun h => h12₀ (by simp [h])
        have hdet := hgp.parallel_edges_not_same_obstacle_edge (cubeEdge ax u₁ v₁)
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₁, v₁, rfl⟩) (cubeEdge ax u₂ v₂)
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₂, v₂, rfl⟩) he12
          ((cubeEdge_parallel_iff ax ax u₁ v₁ u₂ v₂).mpr rfl) eC₁ heC1
        rcases r1₀ with ⟨c₁, ⟨b₁, hb₁, hbv₁⟩, hc₁⟩
        rcases r2₀ with ⟨c₂, ⟨b₂, hb₂, hbv₂⟩, hc₂⟩
        rw [RobotEdge.openSet_eq_openSegment, openSegment_eq_image'] at hb₁ hb₂
        rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₁ hc₂
        rcases hb₁ with ⟨t₁, _, rfl⟩; rcases hb₂ with ⟨t₂, _, rfl⟩
        rcases hc₁ with ⟨s₁, _, rfl⟩; rcases hc₂ with ⟨s₂, _, rfl⟩
        have hdiff : (cubeEdge ax u₂ v₂).a - (cubeEdge ax u₁ v₁).a =
            (t₁ - t₂) • (cubeEdge ax u₁ v₁).dir + (s₂ - s₁) • eC₁.dir := by
          have hd1 : (cubeEdge ax u₁ v₁).b - (cubeEdge ax u₁ v₁).a = cubeAxisVec ax :=
            cubeEdge_dir ax u₁ v₁
          have hd2 : (cubeEdge ax u₂ v₂).b - (cubeEdge ax u₂ v₂).a = cubeAxisVec ax :=
            cubeEdge_dir ax u₂ v₂
          rw [hd1] at hbv₁; rw [hd2] at hbv₂; rw [cubeEdge_dir]
          have h1' : (cubeEdge ax u₁ v₁).a + t₁ • cubeAxisVec ax + v₀ = eC₁.a + s₁ • eC₁.dir := hbv₁
          have h2' : (cubeEdge ax u₂ v₂).a + t₂ • cubeAxisVec ax + v₀ = eC₁.a + s₂ • eC₁.dir := hbv₂
          calc (cubeEdge ax u₂ v₂).a - (cubeEdge ax u₁ v₁).a
              = ((cubeEdge ax u₂ v₂).a + t₂ • cubeAxisVec ax + v₀) -
                  ((cubeEdge ax u₁ v₁).a + t₁ • cubeAxisVec ax + v₀) +
                  (t₁ - t₂) • cubeAxisVec ax := by module
            _ = (eC₁.a + s₂ • eC₁.dir) - (eC₁.a + s₁ • eC₁.dir) +
                  (t₁ - t₂) • cubeAxisVec ax := by rw [h1', h2']
            _ = (t₁ - t₂) • cubeAxisVec ax + (s₂ - s₁) • eC₁.dir := by module
        apply hdet
        rw [hdiff, det3_eq_coords]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hdet_ne : det3 eC₁.dir eC₂.dir (cubeAxisVec ax) ≠ 0 := by
        have h := hgp.edge_proj_nonparallel (cubeEdge ax u₁ v₁)
          ((mem_unitCubeRobot_edges _).mpr ⟨ax, u₁, v₁, rfl⟩) eC₁ heC1 eC₂ heC2 heC_ne
        rwa [cubeEdge_dir] at h
      -- Extract unique `s₁` from any `v ∈ S`:
      rcases r1₀ with ⟨c₁₀, ⟨b₁₀, hb₁₀, hbv₁₀⟩, hc₁₀⟩
      rcases r2₀ with ⟨c₂₀, ⟨b₂₀, hb₂₀, hbv₂₀⟩, hc₂₀⟩
      rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₁₀ hc₂₀
      rcases hc₁₀ with ⟨s₁₀, _, hc₁₀eq⟩; rcases hc₂₀ with ⟨s₂₀, _, hc₂₀eq⟩
      let c₁Fixed : Point3 := eC₁.a + s₁₀ • eC₁.dir
      have hS_param : ∀ v ∈ S, ∃ t ∈ Ioo (0 : ℝ) 1,
          v = c₁Fixed - ((cubeEdge ax u₁ v₁).a + t • cubeAxisVec ax) := by
        intro v ⟨_, _, _, _, _, r1, r2, _⟩
        rcases r1 with ⟨c₁, ⟨b₁, hb₁, hbv₁⟩, hc₁⟩
        rcases r2 with ⟨c₂, ⟨b₂, hb₂, hbv₂⟩, hc₂⟩
        rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₁ hc₂
        rcases hc₁ with ⟨s₁, _, hc₁eq⟩; rcases hc₂ with ⟨s₂, _, hc₂eq⟩
        have hb₁' := (mem_cubeEdge_openSet_iff ax u₁ v₁ b₁).mp hb₁
        have hb₂' := (mem_cubeEdge_openSet_iff ax u₂ v₂ b₂).mp hb₂
        have hb₁₀' := (mem_cubeEdge_openSet_iff ax u₁ v₁ b₁₀).mp hb₁₀
        have hb₂₀' := (mem_cubeEdge_openSet_iff ax u₂ v₂ b₂₀).mp hb₂₀
        have hlin : (s₁ - s₁₀) • eC₁.dir + (s₂₀ - s₂) • eC₂.dir +
            ((b₁₀ ax - b₁ ax) - (b₂₀ ax - b₂ ax)) • cubeAxisVec ax = 0 := by
          have h1 : (eC₁.a + s₁ • eC₁.dir) - (eC₂.a + s₂ • eC₂.dir) = b₁ - b₂ := by
            have ha : b₁ + v = eC₁.a + s₁ • eC₁.dir := hbv₁.trans hc₁eq.symm
            have hb : b₂ + v = eC₂.a + s₂ • eC₂.dir := hbv₂.trans hc₂eq.symm
            rw [← ha, ← hb]; abel
          have h0 : (eC₁.a + s₁₀ • eC₁.dir) - (eC₂.a + s₂₀ • eC₂.dir) = b₁₀ - b₂₀ := by
            have ha : b₁₀ + v₀ = eC₁.a + s₁₀ • eC₁.dir := hbv₁₀.trans hc₁₀eq.symm
            have hb : b₂₀ + v₀ = eC₂.a + s₂₀ • eC₂.dir := hbv₂₀.trans hc₂₀eq.symm
            rw [← ha, ← hb]; abel
          have hb_diff : (b₁ - b₂) - (b₁₀ - b₂₀) =
              ((b₁ ax - b₁₀ ax) - (b₂ ax - b₂₀ ax)) • cubeAxisVec ax := by
            apply point3_ext_axis ax
            · simp [cubeAxisVec_apply_self]; ring
            · simp [cubeAxisVec_apply_ne (axisNext_ne ax), hb₁'.2.1, hb₂'.2.1, hb₁₀'.2.1, hb₂₀'.2.1]
            · simp [cubeAxisVec_apply_ne (axisPrev_ne ax), hb₁'.2.2, hb₂'.2.2, hb₁₀'.2.2, hb₂₀'.2.2]
          calc (s₁ - s₁₀) • eC₁.dir + (s₂₀ - s₂) • eC₂.dir +
                ((b₁₀ ax - b₁ ax) - (b₂₀ ax - b₂ ax)) • cubeAxisVec ax
              = ((eC₁.a + s₁ • eC₁.dir) - (eC₂.a + s₂ • eC₂.dir)) -
                  ((eC₁.a + s₁₀ • eC₁.dir) - (eC₂.a + s₂₀ • eC₂.dir)) +
                  ((b₁₀ ax - b₁ ax) - (b₂₀ ax - b₂ ax)) • cubeAxisVec ax := by module
            _ = ((b₁ - b₂) - (b₁₀ - b₂₀)) +
                  ((b₁₀ ax - b₁ ax) - (b₂₀ ax - b₂ ax)) • cubeAxisVec ax := by rw [h1, h0]
            _ = 0 := by rw [hb_diff]; module
        have hs₁_eq : s₁ = s₁₀ := by
          have hcr := congrArg (fun z => inner ℝ (cross3 eC₂.dir (cubeAxisVec ax)) z) hlin
          rw [inner_zero_right, inner_add_right, inner_add_right, inner_smul_right,
            inner_smul_right, inner_smul_right, inner_cross3_left, inner_cross3_right,
            mul_zero, mul_zero, add_zero, add_zero] at hcr
          have hcyc : inner ℝ (cross3 eC₂.dir (cubeAxisVec ax)) eC₁.dir =
              det3 eC₁.dir eC₂.dir (cubeAxisVec ax) := by
            simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two
              ]
            ring
          rw [hcyc] at hcr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcr).resolve_right hdet_ne)
        refine ⟨b₁ ax, hb₁'.1, ?_⟩
        have hb₁_eq : b₁ = (cubeEdge ax u₁ v₁).a + b₁ ax • cubeAxisVec ax := by
          apply point3_ext_axis ax
          · simp [cubeEdge_a_self, cubeAxisVec_apply_self]
          · simp [cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax), hb₁'.2.1]
          · simp [cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax), hb₁'.2.2]
        have hbv₁' : b₁ + v = c₁Fixed := by
          dsimp only [c₁Fixed]; rw [← hs₁_eq]; exact hbv₁.trans hc₁eq.symm
        rw [← hb₁_eq, ← hbv₁']; abel
      let φ : ℝ → Point3 := fun t => c₁Fixed - ((cubeEdge ax u₁ v₁).a + t • cubeAxisVec ax)
      let Tset : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ φ t ∈ S}
      have hφ_sub : S ⊆ φ '' Tset := by
        intro v hv; rcases hS_param v hv with ⟨t, ht, rfl⟩; exact ⟨t, ⟨ht, hv⟩, rfl⟩
      exact card_unitCube_slide_line_le_two (ax := ax) (φ := φ) (fun _ hv => hv.1) hφ_sub
        (fun t t' => by dsimp only [φ]; module)
        (fun t _ ⟨_, O₃, h12, h13, h23, r1, r2, r3⟩ =>
          cube_third_contact_blocks_axis_slide hgp h12 h13 h23
            (Or.inl ⟨u₁, v₁, eC₁, heC1, rfl⟩) (Or.inl ⟨u₂, v₂, eC₂, heC2, rfl⟩) r1 r2 r3)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  let All : Set Point3 := ⋃ idx ∈ (Idx : Set _), Slice idx
  have hU := ncard_biUnion_const_le_cube Idx Slice 2
    (fun idx hidx => (hper idx hidx).1) (fun idx hidx => (hper idx hidx).2)
  have hcov : ParallelEdgeTripleContacts unitCubeRobot scene ⊆ All := by
    rintro v ⟨hfree, O₁, O₂, O₃, h12, h13, h23, r1, r2, r3, e₁, he₁, eC₁, heC₁, e₂, he₂, eC₂,
      heC₂, rfl, rfl, hpar⟩
    rcases (mem_unitCubeRobot_edges e₁).mp he₁ with ⟨ax, u₁, v₁, rfl⟩
    rcases (mem_unitCubeRobot_edges e₂).mp he₂ with ⟨ax₂, u₂, v₂, rfl⟩
    have hax : ax = ax₂ := (cubeEdge_parallel_iff ax ax₂ u₁ v₁ u₂ v₂).mp hpar
    subst hax
    refine Set.mem_iUnion₂.mpr ⟨(ax, u₁, v₁, u₂, v₂, eC₁, eC₂),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hEfin.mem_toFinset.mpr heC₁,
              hEfin.mem_toFinset.mpr heC₂⟩⟩⟩⟩⟩⟩), ?_⟩
    simp only [Slice, heC₁, heC₂, and_self, ↓reduceDIte, mem_ofPred_eq]
    exact ⟨hfree, O₃, h12, h13, h23, r1, r2, r3⟩
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : Idx.card = 48 * scene.edgeCount ^ 2 := by
    simp only [Idx, Finset.card_product, Finset.card_univ, Fintype.card_fin, hEcard]; ring
  rw [hcard]; ring_nf; exact le_rfl

/-- Free triple contacts of `unitCubeRobot` involving two non-parallel face contacts
(`main.tex:352`). -/
@[expose] def CubeTwoNonparFaceContacts (scene : ObstacleScene) : Set Point3 :=
  {v | IsFreePlacement unitCubeRobot.body scene v ∧
    ∃ (ax₁ ax₂ : Fin 3) (s₁ s₂ : Fin 2) (q₁ q₂ : Point3)
      (hq₁ : q₁ ∈ scene.allVertices) (hq₂ : q₂ ∈ scene.allVertices)
      (O₃ : GenericContactSpec unitCubeRobot scene),
      ax₁ ≠ ax₂ ∧
      GenericContactSpec.face (cubeFace ax₁ s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
        q₁ hq₁ ≠ O₃ ∧
      GenericContactSpec.face (cubeFace ax₂ s₂) ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩)
        q₂ hq₂ ≠ O₃ ∧
      RealizesStrictContact (.face (cubeFace ax₁ s₁)
        ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq₁) v ∧
      RealizesStrictContact (.face (cubeFace ax₂ s₂)
        ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩) q₂ hq₂) v ∧
      RealizesStrictContact O₃ v}

/-- **1D Sliding Case (b) for the Unit Cube** (`main.tex:352`):
Triple contacts of `unitCubeRobot` involving two non-parallel faces are at most
`72 * scene.vertexCount ^ 2` (`≤ 2` per sextuple `(ax₁, s₁, q₁, ax₂, s₂, q₂)`). -/
theorem card_unitCube_two_nonpar_faces (scene : ObstacleScene)
    (hgp : InGeneralPosition unitCubeRobot scene) :
    (CubeTwoNonparFaceContacts scene).Finite ∧
    (CubeTwoNonparFaceContacts scene).ncard ≤ 72 * scene.vertexCount ^ 2 := by
  classical
  have hVfin := scene.finite_allVertices
  let Vfin : Finset Point3 := hVfin.toFinset
  have hVcard : Vfin.card = scene.vertexCount := by
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hVfin]
  let Idx : Finset (Fin 3 × Fin 2 × Fin 3 × Fin 2 × Point3 × Point3) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Vfin ×ˢ Vfin))))
  let Slice (idx : Fin 3 × Fin 2 × Fin 3 × Fin 2 × Point3 × Point3) : Set Point3 :=
    let ax₁ := idx.1
    let s₁ := idx.2.1
    let ax₂ := idx.2.2.1
    let s₂ := idx.2.2.2.1
    let q₁ := idx.2.2.2.2.1
    let q₂ := idx.2.2.2.2.2
    if h : q₁ ∈ scene.allVertices ∧ q₂ ∈ scene.allVertices ∧ ax₁ ≠ ax₂ then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec unitCubeRobot scene,
          GenericContactSpec.face (cubeFace ax₁ s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
            q₁ h.1 ≠ O₃ ∧
          GenericContactSpec.face (cubeFace ax₂ s₂) ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩)
            q₂ h.2.1 ≠ O₃ ∧
          RealizesStrictContact (.face (cubeFace ax₁ s₁)
            ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ h.1) v ∧
          RealizesStrictContact (.face (cubeFace ax₂ s₂)
            ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩) q₂ h.2.1) v ∧
          RealizesStrictContact O₃ v}
    else ∅
  have hper : ∀ idx ∈ Idx, (Slice idx).Finite ∧ (Slice idx).ncard ≤ 2 := by
    intro ⟨ax₁, s₁, ax₂, s₂, q₁, q₂⟩ hidx
    have hq1 : q₁ ∈ scene.allVertices := hVfin.mem_toFinset.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hidx).2).2).2).2).1
    have hq2 : q₂ ∈ scene.allVertices := hVfin.mem_toFinset.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hidx).2).2).2).2).2
    by_cases hax : ax₁ ≠ ax₂
    · simp only [Slice, hq1, hq2, eq_true hax, and_self, ↓reduceDIte]
      let S : Set Point3 :=
        {v | IsFreePlacement unitCubeRobot.body scene v ∧
          ∃ O₃ : GenericContactSpec unitCubeRobot scene,
            GenericContactSpec.face (cubeFace ax₁ s₁)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq1 ≠ O₃ ∧
            GenericContactSpec.face (cubeFace ax₂ s₂)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩) q₂ hq2 ≠ O₃ ∧
            RealizesStrictContact (.face (cubeFace ax₁ s₁)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq1) v ∧
            RealizesStrictContact (.face (cubeFace ax₂ s₂)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩) q₂ hq2) v ∧
            RealizesStrictContact O₃ v}
      change S.Finite ∧ S.ncard ≤ 2
      let ax₃ : Fin 3 := if ax₂ = axisNext ax₁ then axisPrev ax₁ else axisNext ax₁
      have h31 : ax₃ ≠ ax₁ := by
        dsimp only [ax₃]; split_ifs
        · exact axisPrev_ne ax₁
        · exact axisNext_ne ax₁
      have h32 : ax₃ ≠ ax₂ := by
        dsimp only [ax₃]; split_ifs with h
        · rw [h]; exact (axisNext_ne_axisPrev ax₁).symm
        · exact Ne.symm h
      have h12_spec :
          GenericContactSpec.face (cubeFace ax₁ s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
            q₁ hq1 ≠
          GenericContactSpec.face (cubeFace ax₂ s₂) ((mem_unitCubeRobot_faces _).mpr ⟨ax₂, s₂, rfl⟩)
            q₂ hq2 := by
        intro h; simp only [GenericContactSpec.face.injEq] at h
        have hpar : AreParallel3 (cubeFace ax₁ s₁).normal (cubeFace ax₂ s₂).normal := by
          rw [h.1]; exact (cubeFace_parallel_iff ax₂ ax₂ s₂ s₂).mpr rfl
        exact hax ((cubeFace_parallel_iff ax₁ ax₂ s₁ s₂).mp hpar)
      let v₀ : Point3 := (q₁ ax₁ - bitVal s₁) • cubeAxisVec ax₁ +
        (q₂ ax₂ - bitVal s₂) • cubeAxisVec ax₂ + q₁ ax₃ • cubeAxisVec ax₃
      let φ : ℝ → Point3 := fun t => v₀ - t • cubeAxisVec ax₃
      let Tset : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ φ t ∈ S}
      have hφ_sub : S ⊆ φ '' Tset := by
        intro v hv
        rcases hv with ⟨hfree, O₃, h13, h23, r1, r2, r3⟩
        rcases r1 with ⟨f₁, hf₁, hfv₁⟩
        rcases r2 with ⟨f₂, hf₂, hfv₂⟩
        have hf₁3 : f₁ ax₃ ∈ Ioo (0 : ℝ) 1 := by
          dsimp only [ax₃]; split_ifs
          · exact hf₁.2.2
          · exact hf₁.2.1
        have hv_eq : φ (f₁ ax₃) = v := by
          have hv1 : v ax₁ = q₁ ax₁ - bitVal s₁ := by
            have h := congrArg (fun p : Point3 => p ax₁) hfv₁
            simp only [PiLp.add_apply, hf₁.1] at h; linarith
          have hv2 : v ax₂ = q₂ ax₂ - bitVal s₂ := by
            have h := congrArg (fun p : Point3 => p ax₂) hfv₂
            simp only [PiLp.add_apply, hf₂.1] at h; linarith
          have hv3 : v ax₃ = q₁ ax₃ - f₁ ax₃ := by
            have h := congrArg (fun p : Point3 => p ax₃) hfv₁
            simp only [PiLp.add_apply] at h; linarith
          have hperm : ∀ c : Fin 3, c = ax₁ ∨ c = ax₂ ∨ c = ax₃ := by
            intro c; dsimp only [ax₃]
            fin_cases ax₁ <;> fin_cases ax₂ <;> fin_cases c <;>
              simp [axisNext, axisPrev] at hax ⊢
          ext c
          rcases hperm c with rfl | rfl | rfl
          · simp [φ, v₀, cubeAxisVec_apply_self, cubeAxisVec_apply_ne hax,
              cubeAxisVec_apply_ne h31.symm, hv1]
          · simp [φ, v₀, cubeAxisVec_apply_self, cubeAxisVec_apply_ne hax.symm,
              cubeAxisVec_apply_ne h32.symm, hv2]
          · simp [φ, v₀, cubeAxisVec_apply_self, cubeAxisVec_apply_ne h31,
              cubeAxisVec_apply_ne h32, hv3]
        exact ⟨f₁ ax₃, ⟨hf₁3, hv_eq.symm ▸ ⟨hfree, O₃, h13, h23,
          ⟨f₁, hf₁, hfv₁⟩, ⟨f₂, hf₂, hfv₂⟩, r3⟩⟩, hv_eq⟩
      exact card_unitCube_slide_line_le_two (ax := ax₃) (φ := φ) (fun _ hv => hv.1) hφ_sub
        (fun t t' => by dsimp only [φ]; module)
        (fun t _ ⟨_, O₃, h13, h23, r1, r2, r3⟩ =>
          cube_third_contact_blocks_axis_slide hgp h12_spec h13 h23
            (Or.inr ⟨ax₁, s₁, q₁, hq1, h31.symm, rfl⟩)
            (Or.inr ⟨ax₂, s₂, q₂, hq2, h32.symm, rfl⟩) r1 r2 r3)
    · simp only [Slice, hax, and_false, ↓reduceDIte]; simp
  let All : Set Point3 := ⋃ idx ∈ (Idx : Set _), Slice idx
  have hU := ncard_biUnion_const_le_cube Idx Slice 2
    (fun idx hidx => (hper idx hidx).1) (fun idx hidx => (hper idx hidx).2)
  have hcov : CubeTwoNonparFaceContacts scene ⊆ All := by
    rintro v ⟨hfree, ax₁, ax₂, s₁, s₂, q₁, q₂, hq₁, hq₂, O₃, hax, h13, h23, r1, r2, r3⟩
    refine Set.mem_iUnion₂.mpr ⟨(ax₁, s₁, ax₂, s₂, q₁, q₂),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨hVfin.mem_toFinset.mpr hq₁, hVfin.mem_toFinset.mpr hq₂⟩⟩⟩⟩⟩), ?_⟩
    simp only [Slice, hq₁, hq₂, eq_true hax, and_self, ↓reduceDIte, mem_ofPred_eq]
    exact ⟨hfree, O₃, h13, h23, r1, r2, r3⟩
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : Idx.card = 36 * scene.vertexCount ^ 2 := by
    simp only [Idx, Finset.card_product, Finset.card_univ, Fintype.card_fin, hVcard]; ring
  rw [hcard]; ring_nf; exact le_rfl

/-- Free triple contacts of `unitCubeRobot` involving a face contact and an edge parallel to that
face (`main.tex:352`). -/
@[expose] def CubeFaceAndParEdgeContacts (scene : ObstacleScene) : Set Point3 :=
  {v | IsFreePlacement unitCubeRobot.body scene v ∧
    ∃ (ax₁ ax₂ : Fin 3) (s₁ u v' : Fin 2) (q₁ : Point3) (hq₁ : q₁ ∈ scene.allVertices)
      (eC₂ : ObstacleEdge) (heC₂ : eC₂ ∈ scene.allEdges)
      (O₃ : GenericContactSpec unitCubeRobot scene),
      ax₁ ≠ ax₂ ∧
      GenericContactSpec.face (cubeFace ax₁ s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
        q₁ hq₁ ≠ O₃ ∧
      GenericContactSpec.edge (cubeEdge ax₂ u v')
        ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ heC₂ ≠ O₃ ∧
      RealizesStrictContact (.face (cubeFace ax₁ s₁)
        ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq₁) v ∧
      RealizesStrictContact (.edge (cubeEdge ax₂ u v')
        ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ heC₂) v ∧
      RealizesStrictContact O₃ v}

/-- **1D Sliding Case (c) for the Unit Cube** (`main.tex:352`):
Triple contacts of `unitCubeRobot` involving a face and an edge parallel to that face are at most
`144 * scene.vertexCount * scene.edgeCount` (`≤ 2` per septuple). -/
theorem card_unitCube_face_and_par_edge (scene : ObstacleScene)
    (hgp : InGeneralPosition unitCubeRobot scene) :
    (CubeFaceAndParEdgeContacts scene).Finite ∧
    (CubeFaceAndParEdgeContacts scene).ncard ≤ 144 * scene.vertexCount * scene.edgeCount := by
  classical
  have hVfin := scene.finite_allVertices
  have hEfin := scene.finite_allEdges
  let Vfin : Finset Point3 := hVfin.toFinset
  let Efin : Finset ObstacleEdge := hEfin.toFinset
  have hVcard : Vfin.card = scene.vertexCount := by
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hVfin]
  have hEcard : Efin.card = scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hEfin]
  let Idx : Finset (Fin 3 × Fin 2 × Fin 3 × Fin 2 × Fin 2 × Point3 × ObstacleEdge) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ
      (Vfin ×ˢ Efin)))))
  let Slice (idx : Fin 3 × Fin 2 × Fin 3 × Fin 2 × Fin 2 × Point3 × ObstacleEdge) : Set Point3 :=
    let ax₁ := idx.1
    let s₁ := idx.2.1
    let ax₂ := idx.2.2.1
    let u := idx.2.2.2.1
    let v' := idx.2.2.2.2.1
    let q₁ := idx.2.2.2.2.2.1
    let eC₂ := idx.2.2.2.2.2.2
    if h : q₁ ∈ scene.allVertices ∧ eC₂ ∈ scene.allEdges ∧ ax₁ ≠ ax₂ then
      {v | IsFreePlacement unitCubeRobot.body scene v ∧
        ∃ O₃ : GenericContactSpec unitCubeRobot scene,
          GenericContactSpec.face (cubeFace ax₁ s₁) ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
            q₁ h.1 ≠ O₃ ∧
          GenericContactSpec.edge (cubeEdge ax₂ u v')
            ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ h.2.1 ≠ O₃ ∧
          RealizesStrictContact (.face (cubeFace ax₁ s₁)
            ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ h.1) v ∧
          RealizesStrictContact (.edge (cubeEdge ax₂ u v')
            ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ h.2.1) v ∧
          RealizesStrictContact O₃ v}
    else ∅
  have hper : ∀ idx ∈ Idx, (Slice idx).Finite ∧ (Slice idx).ncard ≤ 2 := by
    intro ⟨ax₁, s₁, ax₂, u, v', q₁, eC₂⟩ hidx
    have hq1 : q₁ ∈ scene.allVertices := hVfin.mem_toFinset.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hidx).2).2).2).2).2).1
    have heC2 : eC₂ ∈ scene.allEdges := hEfin.mem_toFinset.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hidx).2).2).2).2).2).2
    by_cases hax : ax₁ ≠ ax₂
    · simp only [Slice, hq1, heC2, eq_true hax, and_self, ↓reduceDIte]
      let S : Set Point3 :=
        {v | IsFreePlacement unitCubeRobot.body scene v ∧
          ∃ O₃ : GenericContactSpec unitCubeRobot scene,
            GenericContactSpec.face (cubeFace ax₁ s₁)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq1 ≠ O₃ ∧
            GenericContactSpec.edge (cubeEdge ax₂ u v')
                ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ heC2 ≠ O₃ ∧
            RealizesStrictContact (.face (cubeFace ax₁ s₁)
                ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩) q₁ hq1) v ∧
            RealizesStrictContact (.edge (cubeEdge ax₂ u v')
                ((mem_unitCubeRobot_edges _).mpr ⟨ax₂, u, v', rfl⟩) eC₂ heC2) v ∧
            RealizesStrictContact O₃ v}
      change S.Finite ∧ S.ncard ≤ 2
      have heC_ax1 : eC₂.dir ax₁ ≠ 0 := by
        have h := hgp.edge_not_parallel_robotFace eC₂ heC2 (cubeFace ax₁ s₁)
          ((mem_unitCubeRobot_faces _).mpr ⟨ax₁, s₁, rfl⟩)
        simpa [cubeFace, inner_cubeAxisVec] using h
      let e₂ : RobotEdge := cubeEdge ax₂ u v'
      let sFixed : ℝ := (e₂.a ax₁ + (q₁ ax₁ - bitVal s₁) - eC₂.a ax₁) / eC₂.dir ax₁
      let cFixed : Point3 := eC₂.a + sFixed • eC₂.dir
      let φ : ℝ → Point3 := fun t => cFixed - (e₂.a + t • cubeAxisVec ax₂)
      let Tset : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ φ t ∈ S}
      have hφ_sub : S ⊆ φ '' Tset := by
        intro v hv
        rcases hv with ⟨hfree, O₃, h13, h23, r1, r2, r3⟩
        have r1_orig := r1
        have r2_orig := r2
        rcases r1 with ⟨f₁, hf₁, hfv₁⟩
        rcases r2 with ⟨c₂, ⟨b₂, hb₂, hbv₂⟩, hc₂⟩
        rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hc₂
        rcases hc₂ with ⟨s, _, hc₂eq⟩
        have hb₂' := (mem_cubeEdge_openSet_iff ax₂ u v' b₂).mp hb₂
        have hb₂_eq : b₂ = e₂.a + b₂ ax₂ • cubeAxisVec ax₂ := by
          apply point3_ext_axis ax₂
          · simp [e₂, cubeEdge_a_self, cubeAxisVec_apply_self]
          · simp [e₂, cubeEdge_a_next, cubeAxisVec_apply_ne (axisNext_ne ax₂), hb₂'.2.1]
          · simp [e₂, cubeEdge_a_prev, cubeAxisVec_apply_ne (axisPrev_ne ax₂), hb₂'.2.2]
        have hb₂_ax1 : b₂ ax₁ = e₂.a ax₁ := by
          rw [hb₂_eq]; simp [cubeAxisVec_apply_ne hax]
        have hv_ax1 : v ax₁ = q₁ ax₁ - bitVal s₁ := by
          have h := congrArg (fun p : Point3 => p ax₁) hfv₁
          simp only [PiLp.add_apply, hf₁.1] at h; linarith
        have hs_eq : s = sFixed := by
          have hbv_eq : b₂ + v = eC₂.a + s • eC₂.dir := hbv₂.trans hc₂eq.symm
          have h := congrArg (fun p : Point3 => p ax₁) hbv_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb₂_ax1, hv_ax1] at h
          dsimp only [sFixed]; field_simp [heC_ax1]; linarith
        have hv_eq : φ (b₂ ax₂) = v := by
          have hbv' : b₂ + v = cFixed := by
            dsimp only [cFixed]; rw [← hs_eq]; exact hbv₂.trans hc₂eq.symm
          dsimp only [φ]; rw [← hb₂_eq, ← hbv']; abel
        exact ⟨b₂ ax₂, ⟨hb₂'.1, hv_eq.symm ▸ ⟨hfree, O₃, h13, h23, r1_orig, r2_orig, r3⟩⟩, hv_eq⟩
      exact card_unitCube_slide_line_le_two (ax := ax₂) (φ := φ) (fun _ hv => hv.1) hφ_sub
        (fun t t' => by dsimp only [φ]; module)
        (fun t _ ⟨_, O₃, h13, h23, r1, r2, r3⟩ =>
          cube_third_contact_blocks_axis_slide hgp (by simp) h13 h23
            (Or.inr ⟨ax₁, s₁, q₁, hq1, hax, rfl⟩)
            (Or.inl ⟨u, v', eC₂, heC2, rfl⟩) r1 r2 r3)
    · simp only [Slice, hax, and_false, ↓reduceDIte]; simp
  let All : Set Point3 := ⋃ idx ∈ (Idx : Set _), Slice idx
  have hU := ncard_biUnion_const_le_cube Idx Slice 2
    (fun idx hidx => (hper idx hidx).1) (fun idx hidx => (hper idx hidx).2)
  have hcov : CubeFaceAndParEdgeContacts scene ⊆ All := by
    rintro v ⟨hfree, ax₁, ax₂, s₁, u, v', q₁, hq₁, eC₂, heC₂, O₃, hax, h13, h23, r1, r2, r3⟩
    refine Set.mem_iUnion₂.mpr ⟨(ax₁, s₁, ax₂, u, v', q₁, eC₂),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hVfin.mem_toFinset.mpr hq₁,
              hEfin.mem_toFinset.mpr heC₂⟩⟩⟩⟩⟩⟩), ?_⟩
    simp only [Slice, hq₁, heC₂, eq_true hax, and_self, ↓reduceDIte, mem_ofPred_eq]
    exact ⟨hfree, O₃, h13, h23, r1, r2, r3⟩
  refine ⟨hU.1.subset hcov, (Set.ncard_le_ncard hcov hU.1).trans (hU.2.trans ?_)⟩
  have hcard : Idx.card = 72 * scene.vertexCount * scene.edgeCount := by
    simp only [Idx, Finset.card_product, Finset.card_univ, Fintype.card_fin, hVcard, hEcard]; ring
  rw [hcard]; ring_nf; exact le_rfl

end

end Papers.arxiv_2510_22386
