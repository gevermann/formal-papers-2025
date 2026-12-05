module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Janos Pach,
   "Non-dissective coverings by planks", arXiv:2511.20047, https://arxiv.org/abs/2511.20047.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Plank.NonDissective
public import PaperLib.Geometry.Sphere.Covering
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shared Definitions for `arXiv:2511.20047` ("Non-dissective coverings by planks")

Common geometry primitives, supporting-plank translations, and unit-sphere angle-chord
comparison lemmas shared across the planar, lower-bound, parallel-body, and upper-bound
modules of `Papers.arxiv-2511.20047`.

## Main declarations

* `Papers.«arxiv-2511.20047».northPole3`: third standard basis vector in `ℝ^3`.
* `Papers.«arxiv-2511.20047».oneDegree`: `π / 180` radians.
* `Papers.«arxiv-2511.20047».upperSupportVec`, `Papers.«arxiv-2511.20047».upperSupportPlank`:
  translation placing a plank's upper bounding hyperplane tangent to a bounded set `K`.
* `Papers.«arxiv-2511.20047».lowerSupportVec`, `Papers.«arxiv-2511.20047».lowerSupportPlank`:
  translation placing a plank's lower bounding hyperplane tangent to a bounded set `K`.
* `Papers.«arxiv-2511.20047».angle_le_two_mul_norm_sub`: chord-to-angle comparison
  `angle u v ≤ 2 * ‖u - v‖` for unit vectors `u, v`.
-/

public section

open Convex Convex.Plank Metric Real Set
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2511_20047

/-! ### 1. Directions and Angle Bounds -/

/-- The north pole unit vector `(0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def northPole3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Definitional unfolding of `northPole3`. -/
theorem northPole3_def :
    northPole3 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rfl

/-- `northPole3` has Euclidean norm `1`. -/
@[simp]
theorem norm_northPole3 : ‖northPole3‖ = 1 := by
  simp [northPole3_def, PiLp.norm_single]

/-- Inner product with `northPole3` extracts coordinate `2`. -/
@[simp]
theorem inner_northPole3_right (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, northPole3⟫ = x 2 := by
  rw [northPole3_def, EuclideanSpace.inner_single_right]
  simp

/-- Inner product on the left with `northPole3` extracts coordinate `2`. -/
@[simp]
theorem inner_northPole3_left (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪northPole3, x⟫ = x 2 := by
  rw [real_inner_comm, inner_northPole3_right]

/-- One angular degree in radians: `π / 180`. -/
noncomputable def oneDegree : ℝ := Real.pi / 180

/-- Definitional unfolding of `oneDegree`. -/
theorem oneDegree_def : oneDegree = Real.pi / 180 := by rfl

/-- `oneDegree` is strictly positive. -/
theorem oneDegree_pos : 0 < oneDegree := by
  rw [oneDegree_def]
  exact div_pos Real.pi_pos (by norm_num)

/-- Jordan's inequality on `[0, π / 2]` gives `θ ≤ (π / 2) * sin θ` via `2 * x / π ≤ sin x`,
yielding `angle u v ≤ (π / 2) * ‖u - v‖` for any unit vectors `u, v`. -/
theorem angle_le_pi_div_two_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    InnerProductGeometry.angle u v ≤ (Real.pi / 2) * ‖u - v‖ := by
  have hchord : ‖u - v‖ = 2 * Real.sin (InnerProductGeometry.angle u v / 2) :=
    InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hu hv
  have h0 : 0 ≤ InnerProductGeometry.angle u v / 2 :=
    div_nonneg (InnerProductGeometry.angle_nonneg u v) two_pos.le
  have hpi2 : InnerProductGeometry.angle u v / 2 ≤ Real.pi / 2 := by
    have hle := InnerProductGeometry.angle_le_pi u v
    linarith
  have hjordan : 2 / Real.pi * (InnerProductGeometry.angle u v / 2) ≤
      Real.sin (InnerProductGeometry.angle u v / 2) :=
    Real.mul_le_sin h0 hpi2
  rw [hchord]
  have h1 : InnerProductGeometry.angle u v / Real.pi ≤
      Real.sin (InnerProductGeometry.angle u v / 2) := by
    nlinarith [hjordan, show 2 / Real.pi * (InnerProductGeometry.angle u v / 2) =
      InnerProductGeometry.angle u v / Real.pi by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at h2
  linarith

/-- Convenient rational upper bound `angle u v ≤ 2 * ‖u - v‖` for unit vectors `u, v`. -/
theorem angle_le_two_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    InnerProductGeometry.angle u v ≤ 2 * ‖u - v‖ := by
  have h := angle_le_pi_div_two_mul_norm_sub hu hv
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  exact h.trans (mul_le_mul_of_nonneg_right hpi (norm_nonneg (u - v)))

/-- Inner product cosine bound: for unit vectors `u, v`, `1 - ‖u - v‖ ^ 2 / 2 = ⟪u, v⟫`. -/
theorem inner_eq_one_sub_norm_sub_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ = 1 - ‖u - v‖ ^ 2 / 2 := by
  have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  rw [hu, hv, one_pow] at hsq
  linarith

/-! ### 2. Upper and Lower Supporting Plank Translations -/

section SupportingPlanks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translation vector shifting `P` so its upper bounding hyperplane is at level
`sSup ((fun x ↦ ⟪x, P.unitNormal⟫) '' K)`. -/
noncomputable def upperSupportVec (K : Set E) (P : Plank E) : E :=
  (sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) - P.width / 2 - P.shift) • P.unitNormal

/-- Definitional unfolding of `upperSupportVec`. -/
theorem upperSupportVec_def (K : Set E) (P : Plank E) :
    upperSupportVec K P =
      (sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) - P.width / 2 - P.shift) •
        P.unitNormal := by
  rfl

/-- Translate of `P` whose upper bounding hyperplane supports `K` along `P.unitNormal`. -/
noncomputable def upperSupportPlank (K : Set E) (P : Plank E) : Plank E :=
  P.translate (upperSupportVec K P)

/-- Definitional unfolding of `upperSupportPlank`. -/
theorem upperSupportPlank_def (K : Set E) (P : Plank E) :
    upperSupportPlank K P = P.translate (upperSupportVec K P) := by rfl

/-- Translation vector shifting `P` so its lower bounding hyperplane along `P.unitNormal` sits
at `sInf ((fun x ↦ ⟪x, P.unitNormal⟫) '' K)`. -/
noncomputable def lowerSupportVec (K : Set E) (P : Plank E) : E :=
  (sInf ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) + P.width / 2 - P.shift) • P.unitNormal

/-- Definitional unfolding of `lowerSupportVec`. -/
theorem lowerSupportVec_def (K : Set E) (P : Plank E) :
    lowerSupportVec K P =
      (sInf ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) + P.width / 2 - P.shift) •
        P.unitNormal := by
  rfl

/-- Translate of `P` whose lower bounding hyperplane supports `K` along `P.unitNormal`. -/
noncomputable def lowerSupportPlank (K : Set E) (P : Plank E) : Plank E :=
  P.translate (lowerSupportVec K P)

/-- Definitional unfolding of `lowerSupportPlank`. -/
theorem lowerSupportPlank_def (K : Set E) (P : Plank E) :
    lowerSupportPlank K P = P.translate (lowerSupportVec K P) := by rfl

@[simp]
theorem unitNormal_upperSupportPlank (K : Set E) (P : Plank E) :
    (upperSupportPlank K P).unitNormal = P.unitNormal := by
  simp [upperSupportPlank_def]

@[simp]
theorem width_upperSupportPlank (K : Set E) (P : Plank E) :
    (upperSupportPlank K P).width = P.width := by
  simp [upperSupportPlank_def]

@[simp]
theorem shift_upperSupportPlank (K : Set E) (P : Plank E) :
    (upperSupportPlank K P).shift =
      sSup ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) - P.width / 2 := by
  rw [upperSupportPlank_def, upperSupportVec_def, shift_translate, real_inner_smul_left,
    real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one]
  ring

@[simp]
theorem unitNormal_lowerSupportPlank (K : Set E) (P : Plank E) :
    (lowerSupportPlank K P).unitNormal = P.unitNormal := by
  simp [lowerSupportPlank_def]

@[simp]
theorem width_lowerSupportPlank (K : Set E) (P : Plank E) :
    (lowerSupportPlank K P).width = P.width := by
  simp [lowerSupportPlank_def]

@[simp]
theorem shift_lowerSupportPlank (K : Set E) (P : Plank E) :
    (lowerSupportPlank K P).shift =
      sInf ((fun x : E ↦ ⟪x, P.unitNormal⟫) '' K) + P.width / 2 := by
  rw [lowerSupportPlank_def, lowerSupportVec_def, shift_translate, real_inner_smul_left,
    real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one]
  ring

/-- Removing `upperSupportPlank K P` from a bounded set `K` leaves the strict lower
half-space `{x ∈ K | ⟪x, P.unitNormal⟫ < M - P.width}`. -/
theorem diff_upperSupportPlank_eq {K : Set E} (hKb : Bornology.IsBounded K) (P : Plank E) :
    K \ (upperSupportPlank K P).closedSet =
      {x ∈ K | ⟪x, P.unitNormal⟫ < sSup ((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) - P.width} := by
  simpa [upperSupportPlank_def, upperSupportVec_def] using
    diff_supporting_plank_eq hKb P

/-- Removing `lowerSupportPlank K P` from a bounded set `K` leaves the strict upper
half-space `{x ∈ K | m + P.width < ⟪x, P.unitNormal⟫}`. -/
theorem diff_lowerSupportPlank_eq {K : Set E} (hKb : Bornology.IsBounded K) (P : Plank E) :
    K \ (lowerSupportPlank K P).closedSet =
      {x ∈ K | sInf ((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) + P.width < ⟪x, P.unitNormal⟫} := by
  have hneg : K \ (upperSupportPlank K P.negNormal).closedSet =
      {x ∈ K | ⟪x, P.negNormal.unitNormal⟫ <
        sSup ((fun y : E ↦ ⟪y, P.negNormal.unitNormal⟫) '' K) - P.negNormal.width} :=
    diff_upperSupportPlank_eq hKb P.negNormal
  have hsup : sSup ((fun y : E ↦ ⟪y, -P.unitNormal⟫) '' K) =
      -sInf ((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) := by
    have heq : (fun y : E ↦ ⟪y, -P.unitNormal⟫) '' K =
        -((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) := by
      ext t
      simp only [Set.mem_image, inner_neg_right, Set.mem_neg]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (neg_neg _).symm⟩
      · rintro ⟨x, hx, hxt⟩; exact ⟨x, hx, by linarith⟩
    rw [heq, Real.sSup_neg]
  have hcl : (upperSupportPlank K P.negNormal).closedSet =
      (lowerSupportPlank K P).closedSet := by
    ext x
    rw [mem_closedSet_iff, mem_closedSet_iff, unitNormal_upperSupportPlank,
      width_upperSupportPlank, shift_upperSupportPlank, P.unitNormal_negNormal,
      P.width_negNormal, hsup, unitNormal_lowerSupportPlank, width_lowerSupportPlank,
      shift_lowerSupportPlank, inner_neg_right]
    rw [show -⟪x, P.unitNormal⟫ - (-sInf ((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) - P.width / 2) =
        -(⟪x, P.unitNormal⟫ - (sInf ((fun y : E ↦ ⟪y, P.unitNormal⟫) '' K) + P.width / 2)) by
      ring, abs_neg]
  rw [← hcl, hneg]
  ext x
  simp only [Set.mem_ofPred_eq, P.unitNormal_negNormal, P.width_negNormal, inner_neg_right]
  rw [show (fun y : E ↦ -⟪y, P.unitNormal⟫) '' K = (fun y : E ↦ ⟪y, -P.unitNormal⟫) '' K by
    ext t; simp [inner_neg_right], hsup]
  constructor <;> rintro ⟨hx, hlt⟩ <;> exact ⟨hx, by linarith⟩

/-- Outer parallel body step for `upperSupportPlank`: `cthickening 1 (K \ P')` excludes the open
upper half-space `{v | M + 1 - P.width < ⟪v, P.unitNormal⟫}`, which contains
`(P''.openSet)`. -/
theorem cthickening_diff_upperSupportPlank_subset {K : Set E} (hKb : Bornology.IsBounded K)
    (P : Plank E) :
    let u := P.unitNormal
    let M := sSup ((fun x : E ↦ ⟪x, u⟫) '' K)
    let P' := upperSupportPlank K P
    let P'' := P'.translate u
    let H : Set E := {v | M + 1 - P.width < ⟪v, u⟫}
    Metric.cthickening 1 (K \ P'.closedSet) ⊆ Metric.cthickening 1 K \ H ∧
      Metric.cthickening 1 K \ H ⊆ Metric.cthickening 1 K \ P''.openSet := by
  simpa [upperSupportPlank_def, upperSupportVec_def] using
    cthickening_diff_supporting_plank_subset hKb P

end SupportingPlanks

end Papers.arxiv_2511_20047
