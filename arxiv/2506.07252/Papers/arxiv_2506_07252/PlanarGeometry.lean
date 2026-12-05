module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Geometry, Polar Line Parameterization, and CPP for Angles

This module formalizes the foundational planar geometry and polar derivative calculus from
Section 2 of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`):

- Orthogonal rotation `rot90`, unit directions `unitDir`, rays/lines `rayLine` through a point `O`,
  and orthogonal lines `perpLine` in `EuclideanSpace ℝ (Fin 2)`.
- The **Concurrent Perpendiculars Property** (`ConcurrentPerpendiculars`) for a transversal line
  meeting two lines `l₁, l₂` at `A, B` and passing through `O`.
- Polar parameterization of a line `p` not containing `O` (`polarLineRadius`, `polarLinePoint`,
  `polarPerpPoint`) and the first and second derivative identities (`lemma_L1_deriv`,
  `lemma_L1_second_deriv`).
- Strict convexity of the intercepted chord length `f(φ) = |OA(φ)| + |OB(φ)|` for an interior
  point `O` of an angle (`prop_angle_interior_strictConvex`) or parallel strip
  (`prop_strip_interior_strictConvex`), and equivalence of criticality, shortest length, and CPP
  (`prop_cpp_angle_interior`, `prop_cpp_strip_interior`).

## Main declarations

- `E2`: canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `rot90`, `unitDir`, `rayLine`, `perpLine`, `ConcurrentPerpendiculars`.
- `polarLineRadius`, `polarLinePoint`, `polarPerpPoint`, `lemma_L1_deriv`, `lemma_L1_second_deriv`.
- `angleInteriorChord`, `prop_angle_interior_strictConvex`, `prop_cpp_angle_interior`.
- `stripInteriorChord`, `prop_strip_interior_strictConvex`, `prop_cpp_strip_interior`.

## Source correspondence

`kmn.tex` (`\label{si}`, Section 2 preamble, Section 2.1):
- `\label{si}` (lines 147–161): `ConcurrentPerpendiculars`.
- `\label{L1}` (lines 232–251): `lemma_L1_deriv`, `lemma_L1_second_deriv`.
- `\label{Rem1}` (lines 291–305): `prop_angle_interior_strictConvex`.
- `\label{mainprop}` (lines 308–356): `prop_cpp_angle_interior`.
- `\label{rem1}` (lines 358–362): `prop_strip_interior_strictConvex`, `prop_cpp_strip_interior`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-- Canonical Euclidean plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Counterclockwise quarter-turn rotation `(-y, x)` in `E2`. -/
noncomputable def rot90 (v : E2) : E2 :=
  !₂[-v 1, v 0]

lemma rot90_apply_zero (v : E2) : rot90 v 0 = -v 1 := by
  simp [rot90]

lemma rot90_apply_one (v : E2) : rot90 v 1 = v 0 := by
  simp [rot90]

@[simp]
lemma rot90_zero : rot90 (0 : E2) = 0 := by
  ext i; fin_cases i <;> simp [rot90]

@[simp]
lemma rot90_neg (v : E2) : rot90 (-v) = -rot90 v := by
  ext i; fin_cases i <;> simp [rot90]

@[simp]
lemma rot90_add (u v : E2) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i; fin_cases i <;> simp [rot90, add_comm]

@[simp]
lemma rot90_sub (u v : E2) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i; fin_cases i <;> simp [rot90, sub_eq_add_neg, add_comm]

@[simp]
lemma rot90_smul (c : ℝ) (v : E2) : rot90 (c • v) = c • rot90 v := by
  ext i; fin_cases i <;> simp [rot90]

@[simp]
lemma rot90_rot90 (v : E2) : rot90 (rot90 v) = -v := by
  ext i; fin_cases i <;> simp [rot90]

@[simp]
lemma inner_rot90_self (v : E2) : ⟪rot90 v, v⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, rot90]
  ring

@[simp]
lemma inner_self_rot90 (v : E2) : ⟪v, rot90 v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

@[simp]
lemma inner_rot90_rot90 (u v : E2) : ⟪rot90 u, rot90 v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, rot90]
  ring

@[simp]
lemma norm_rot90 (v : E2) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rot90_rot90]

lemma inner_rot90_eq_zero_iff {u v : E2} (hu : u ≠ 0) :
    ⟪rot90 u, v⟫_ℝ = 0 ↔ ∃ t : ℝ, v = t • u := by
  constructor
  · intro h
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      apply hu
      ext i; fin_cases i
      · simp only [WithLp.ofLp_zero, Pi.zero_apply, Fin.zero_eta]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      · simp only [WithLp.ofLp_zero, Pi.zero_apply, Fin.mk_one]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hdet : -u 1 * v 0 + u 0 * v 1 = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two, rot90, mul_comm] using h
    refine ⟨(u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      field_simp [hu_sq]
      linear_combination -u 1 * hdet
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      field_simp [hu_sq]
      linear_combination u 0 * hdet
  · rintro ⟨t, rfl⟩
    rw [inner_smul_right, inner_rot90_self, mul_zero]

lemma inner_eq_zero_iff_rot90 {u v : E2} (hu : u ≠ 0) :
    ⟪u, v⟫_ℝ = 0 ↔ ∃ t : ℝ, v = t • rot90 u := by
  have hru : rot90 u ≠ 0 := fun h ↦ hu (by simpa using congr_arg rot90 h)
  rw [← inner_rot90_eq_zero_iff hru, rot90_rot90, inner_neg_left, neg_eq_zero]

/-- Unit vector `(cos φ, sin φ)` in `E2`. -/
noncomputable def unitDir (φ : ℝ) : E2 :=
  !₂[Real.cos φ, Real.sin φ]

lemma unitDir_apply_zero (φ : ℝ) : unitDir φ 0 = Real.cos φ := by
  simp [unitDir]

lemma unitDir_apply_one (φ : ℝ) : unitDir φ 1 = Real.sin φ := by
  simp [unitDir]

@[simp]
lemma norm_unitDir (φ : ℝ) : ‖unitDir φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp [unitDir]

@[simp]
lemma unitDir_ne_zero (φ : ℝ) : unitDir φ ≠ 0 := by
  intro h
  have := norm_unitDir φ
  simp [h] at this

@[simp]
lemma rot90_unitDir (φ : ℝ) : rot90 (unitDir φ) = unitDir (φ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [rot90, unitDir, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

@[simp]
lemma inner_unitDir (φ ψ : ℝ) : ⟪unitDir φ, unitDir ψ⟫_ℝ = Real.cos (φ - ψ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, unitDir, Real.cos_sub]
  ring

lemma inner_rot90_unitDir (φ ψ : ℝ) : ⟪rot90 (unitDir φ), unitDir ψ⟫_ℝ = Real.sin (ψ - φ) := by
  rw [rot90_unitDir, inner_unitDir, ← Real.sin_pi_div_two_sub]
  congr 1; ring

/-- Straight line through `O` in direction `unitDir φ`. -/
noncomputable def rayLine (O : E2) (φ : ℝ) : AffineSubspace ℝ E2 :=
  AffineSubspace.mk' O (Submodule.span ℝ {unitDir φ})

lemma mem_rayLine_iff {O X : E2} {φ : ℝ} :
    X ∈ rayLine O φ ↔ ∃ t : ℝ, X = O + t • unitDir φ := by
  rw [rayLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, by simp [ht]⟩⟩

@[simp]
lemma self_mem_rayLine (O : E2) (φ : ℝ) : O ∈ rayLine O φ :=
  mem_rayLine_iff.mpr ⟨0, by simp⟩

/-- Straight line through `X` orthogonal to the affine subspace `p`. -/
noncomputable def perpLine (p : AffineSubspace ℝ E2) (X : E2) : AffineSubspace ℝ E2 :=
  AffineSubspace.mk' X p.directionᗮ

lemma mem_perpLine_iff {p : AffineSubspace ℝ E2} {X Y : E2} :
    Y ∈ perpLine p X ↔ ∀ v ∈ p.direction, ⟪v, Y - X⟫_ℝ = 0 := by
  rw [perpLine, AffineSubspace.mem_mk', Submodule.mem_orthogonal, vsub_eq_sub]

@[simp]
lemma self_mem_perpLine (p : AffineSubspace ℝ E2) (X : E2) : X ∈ perpLine p X :=
  mem_perpLine_iff.mpr fun _ _ ↦ by simp

lemma mem_perpLine_mk'_singleton_iff {P u X Y : E2} :
    Y ∈ perpLine (AffineSubspace.mk' P (Submodule.span ℝ {u})) X ↔ ⟪u, Y - X⟫_ℝ = 0 := by
  rw [mem_perpLine_iff, AffineSubspace.direction_mk']
  refine ⟨fun h ↦ h u (Submodule.subset_span (Set.mem_singleton u)), fun h v hv ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
  rw [inner_smul_left, conj_trivial, h, mul_zero]

lemma mem_perpLine_rayLine_iff {O X Y : E2} {φ : ℝ} :
    Y ∈ perpLine (rayLine O φ) X ↔ ⟪unitDir φ, Y - X⟫_ℝ = 0 :=
  mem_perpLine_mk'_singleton_iff

/-- **Concurrent Perpendiculars Property (CPP)** (`\label{si}`, lines 147–161):
for lines `l₁, l₂, l` and points `A, B, O`, the perpendicular to `l` at `O`, the perpendicular to
`l₁` at `A`, and the perpendicular to `l₂` at `B` concur at a common point `P`. -/
def ConcurrentPerpendiculars (l₁ l₂ l : AffineSubspace ℝ E2) (A B O : E2) : Prop :=
  ∃ P : E2, P ∈ perpLine l O ∧ P ∈ perpLine l₁ A ∧ P ∈ perpLine l₂ B

lemma concurrentPerpendiculars_iff_perp_points_eq
    {P₁ P₂ A₀ B₀ O : E2} {u₁ u₂ : E2}
    {φ : ℝ} (h1_rot : ⟪u₁, rot90 (unitDir φ)⟫_ℝ ≠ 0) (h2_rot : ⟪u₂, rot90 (unitDir φ)⟫_ℝ ≠ 0) :
    let l₁ := AffineSubspace.mk' P₁ (Submodule.span ℝ {u₁})
    let l₂ := AffineSubspace.mk' P₂ (Submodule.span ℝ {u₂})
    let l := rayLine O φ
    ConcurrentPerpendiculars l₁ l₂ l A₀ B₀ O ↔
      (⟪u₁, A₀ - O⟫_ℝ / ⟪u₁, rot90 (unitDir φ)⟫_ℝ) =
        (⟪u₂, B₀ - O⟫_ℝ / ⟪u₂, rot90 (unitDir φ)⟫_ℝ) := by
  intro l₁ l₂ l
  constructor
  · rintro ⟨P, hPO, hPA, hPB⟩
    rw [mem_perpLine_rayLine_iff] at hPO
    rcases (inner_eq_zero_iff_rot90 (unitDir_ne_zero φ)).mp hPO with ⟨s, hs⟩
    have hP_eq : P = O + s • rot90 (unitDir φ) := eq_add_of_sub_eq' hs
    rw [mem_perpLine_mk'_singleton_iff, hP_eq] at hPA hPB
    have hs1 : s * ⟪u₁, rot90 (unitDir φ)⟫_ℝ = ⟪u₁, A₀ - O⟫_ℝ := by
      have : ⟪u₁, O + s • rot90 (unitDir φ) - A₀⟫_ℝ =
          ⟪u₁, O - A₀⟫_ℝ + s * ⟪u₁, rot90 (unitDir φ)⟫_ℝ := by
        rw [add_sub_right_comm, inner_add_right, inner_smul_right]
      linarith [show ⟪u₁, O - A₀⟫_ℝ = -⟪u₁, A₀ - O⟫_ℝ by rw [← inner_neg_right, neg_sub]]
    have hs2 : s * ⟪u₂, rot90 (unitDir φ)⟫_ℝ = ⟪u₂, B₀ - O⟫_ℝ := by
      have : ⟪u₂, O + s • rot90 (unitDir φ) - B₀⟫_ℝ =
          ⟪u₂, O - B₀⟫_ℝ + s * ⟪u₂, rot90 (unitDir φ)⟫_ℝ := by
        rw [add_sub_right_comm, inner_add_right, inner_smul_right]
      linarith [show ⟪u₂, O - B₀⟫_ℝ = -⟪u₂, B₀ - O⟫_ℝ by rw [← inner_neg_right, neg_sub]]
    rw [div_eq_iff h1_rot, div_mul_eq_mul_div, eq_div_iff h2_rot, ← hs1, ← hs2]
    ring
  · intro heq
    set s : ℝ := ⟪u₁, A₀ - O⟫_ℝ / ⟪u₁, rot90 (unitDir φ)⟫_ℝ
    refine ⟨O + s • rot90 (unitDir φ), ?_, ?_, ?_⟩
    · rw [mem_perpLine_rayLine_iff, add_sub_cancel_left, inner_smul_right,
        inner_self_rot90, mul_zero]
    · rw [mem_perpLine_mk'_singleton_iff, add_sub_right_comm, inner_add_right, inner_smul_right]
      have hs1 : s * ⟪u₁, rot90 (unitDir φ)⟫_ℝ = ⟪u₁, A₀ - O⟫_ℝ := div_mul_cancel₀ _ h1_rot
      have hneg : ⟪u₁, O - A₀⟫_ℝ = -⟪u₁, A₀ - O⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    · rw [mem_perpLine_mk'_singleton_iff, add_sub_right_comm, inner_add_right, inner_smul_right]
      have hs2 : s * ⟪u₂, rot90 (unitDir φ)⟫_ℝ = ⟪u₂, B₀ - O⟫_ℝ := by
        rw [heq]; exact div_mul_cancel₀ _ h2_rot
      have hneg : ⟪u₂, O - B₀⟫_ℝ = -⟪u₂, B₀ - O⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith

/-! ### Lemma 1: Polar parameterization of a line not containing `O` -/

section PolarLine

private lemma cos_pos_of_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩

/-- Radial distance `|OA(φ)| = d / cos φ` from `O` at distance `d > 0` to a line,
parameterized by signed angle `φ ∈ (-π/2, π/2)` from the outward normal. -/
@[expose] noncomputable def polarLineRadius (d φ : ℝ) : ℝ :=
  d * (Real.cos φ)⁻¹

lemma polarLineRadius_def (d φ : ℝ) : polarLineRadius d φ = d * (Real.cos φ)⁻¹ := rfl

lemma polarLineRadius_pos {d φ : ℝ} (hd : 0 < d) (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < polarLineRadius d φ :=
  mul_pos hd (inv_pos.mpr (cos_pos_of_Ioo hφ))

/-- Point `A(φ) = O + (d / cos φ) • unitDir (α + φ)` on the line
`{O + d • unitDir α + t • rot90 (unitDir α)}`. -/
noncomputable def polarLinePoint (O : E2) (d α φ : ℝ) : E2 :=
  O + polarLineRadius d φ • unitDir (α + φ)

/-- Intersection `A'(φ)` of the line through `O` perpendicular to `OA(φ)` and the line through
`A(φ)` perpendicular to the given line (`\label{L1}`, Figure 2). -/
noncomputable def polarPerpPoint (O : E2) (d α φ : ℝ) : E2 :=
  O + (polarLineRadius d φ * Real.tan φ) • rot90 (unitDir (α + φ))

lemma dist_polarLinePoint {O : E2} {d α φ : ℝ} (hd : 0 < d)
    (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    dist O (polarLinePoint O d α φ) = polarLineRadius d φ := by
  rw [polarLinePoint, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitDir,
    mul_one, Real.norm_of_nonneg (polarLineRadius_pos hd hφ).le]

lemma polarPerpPoint_mem_perp_ray (O : E2) (d α φ : ℝ) :
    polarPerpPoint O d α φ ∈ perpLine (rayLine O (α + φ)) O := by
  rw [mem_perpLine_rayLine_iff, polarPerpPoint, add_sub_cancel_left, inner_smul_right,
    inner_self_rot90, mul_zero]

lemma polarPerpPoint_mem_perp_line {O : E2} {d α φ : ℝ}
    (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    polarPerpPoint O d α φ ∈
      perpLine (AffineSubspace.mk' (O + d • unitDir α)
        (Submodule.span ℝ {rot90 (unitDir α)})) (polarLinePoint O d α φ) := by
  rw [mem_perpLine_mk'_singleton_iff, polarPerpPoint, polarLinePoint, add_sub_add_left_eq_sub,
    inner_sub_right, inner_smul_right, inner_smul_right, inner_rot90_rot90, inner_unitDir,
    inner_rot90_unitDir]
  have hcos : Real.cos φ ≠ 0 := (cos_pos_of_Ioo hφ).ne'
  have hsub1 : α - (α + φ) = -φ := by ring
  have hsub2 : α + φ - α = φ := by ring
  rw [hsub1, Real.cos_neg, hsub2, polarLineRadius_def, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  ring

lemma sign_mul_dist_polarPerpPoint {O : E2} {d α φ : ℝ} (hd : 0 < d)
    (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.sign φ * dist O (polarPerpPoint O d α φ) = polarLineRadius d φ * Real.tan φ := by
  rw [polarPerpPoint, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_rot90,
    norm_unitDir, mul_one, Real.norm_eq_abs]
  have hr : 0 < polarLineRadius d φ := polarLineRadius_pos hd hφ
  have hcos : 0 < Real.cos φ := cos_pos_of_Ioo hφ
  rcases lt_trichotomy φ 0 with hlt | rfl | hgt
  · have htan : Real.tan φ < 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_neg_of_pos (Real.sin_neg_of_neg_of_neg_pi_lt hlt
        (by linarith [hφ.1, Real.pi_pos])) hcos
    have hprod : polarLineRadius d φ * Real.tan φ < 0 := mul_neg_of_pos_of_neg hr htan
    rw [Real.sign_of_neg hlt, abs_of_neg hprod]; ring
  · simp [Real.tan_zero]
  · have htan : 0 < Real.tan φ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hgt
        (by linarith [hφ.2, Real.pi_pos])) hcos
    have hprod : 0 < polarLineRadius d φ * Real.tan φ := mul_pos hr htan
    rw [Real.sign_of_pos hgt, abs_of_pos hprod, one_mul]

/-- **Lemma 1 (a)** (`\label{L1}`, lines 234–236):
the first derivative of `|OA(φ)|` with respect to `φ` equals `|OA(φ)| tan φ = sign(φ) |OA'(φ)|`. -/
theorem lemma_L1_deriv {d φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (polarLineRadius d) (polarLineRadius d φ * Real.tan φ) φ := by
  have hcos : Real.cos φ ≠ 0 := (cos_pos_of_Ioo hφ).ne'
  have h1 : HasDerivAt (fun x ↦ d * (Real.cos x)⁻¹) (d * (-(-Real.sin φ) / Real.cos φ ^ 2)) φ :=
    ((Real.hasDerivAt_cos φ).inv hcos).const_mul d
  convert h1 using 1
  · ext x; rfl
  · rw [polarLineRadius_def, Real.tan_eq_sin_div_cos]
    field_simp [hcos]

theorem lemma_L1_deriv_eq_sign_dist {O : E2} {d α φ : ℝ} (hd : 0 < d)
    (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun ψ ↦ dist O (polarLinePoint O d α ψ))
      (Real.sign φ * dist O (polarPerpPoint O d α φ)) φ := by
  have hnhds : Ioo (-Real.pi / 2) (Real.pi / 2) ∈ 𝓝 φ := isOpen_Ioo.mem_nhds hφ
  have hcongr : (fun ψ ↦ dist O (polarLinePoint O d α ψ)) =ᶠ[𝓝 φ] polarLineRadius d :=
    Filter.eventuallyEq_of_mem hnhds fun ψ hψ ↦ dist_polarLinePoint hd hψ
  rw [sign_mul_dist_polarPerpPoint hd hφ]
  exact (lemma_L1_deriv hφ).congr_of_eventuallyEq hcongr

private lemma hasDerivAt_tan_of_cos_ne_zero {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    HasDerivAt Real.tan ((Real.cos φ)⁻¹ ^ 2) φ := by
  have h1 : HasDerivAt (fun x ↦ Real.sin x / Real.cos x)
      ((Real.cos φ * Real.cos φ - Real.sin φ * -Real.sin φ) / Real.cos φ ^ 2) φ :=
    (Real.hasDerivAt_sin φ).div (Real.hasDerivAt_cos φ) hcos
  have hcongr : Real.tan = fun x ↦ Real.sin x / Real.cos x := by
    ext x; exact Real.tan_eq_sin_div_cos x
  rw [hcongr]
  convert h1 using 1
  have hsc : Real.cos φ * Real.cos φ - Real.sin φ * -Real.sin φ = 1 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  rw [hsc]
  field_simp [hcos]

/-- **Lemma 1 (b)** (`\label{L1}`, line 238):
the second derivative of `|OA(φ)|` with respect to `φ` equals `|OA(φ)| (tan² φ + cos⁻² φ)`. -/
theorem lemma_L1_second_deriv {d φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun ψ ↦ polarLineRadius d ψ * Real.tan ψ)
      (polarLineRadius d φ * (Real.tan φ ^ 2 + (Real.cos φ)⁻¹ ^ 2)) φ := by
  have hcos : Real.cos φ ≠ 0 := (cos_pos_of_Ioo hφ).ne'
  have hprod := (lemma_L1_deriv (d := d) hφ).mul (hasDerivAt_tan_of_cos_ne_zero hcos)
  convert hprod using 1
  ring

lemma strictConvexOn_polarLineRadius {d : ℝ} (hd : 0 < d) :
    StrictConvexOn ℝ (Ioo (-Real.pi / 2) (Real.pi / 2)) (polarLineRadius d) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo _ _) ?_ ?_
  · exact fun φ hφ ↦ (lemma_L1_deriv hφ).continuousAt.continuousWithinAt
  · intro φ hφ
    rw [isOpen_Ioo.interior_eq] at hφ
    have hd1 : deriv (polarLineRadius d) =ᶠ[𝓝 φ] fun ψ ↦ polarLineRadius d ψ * Real.tan ψ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hφ) fun ψ hψ ↦ (lemma_L1_deriv hψ).deriv
    have hd2 : (deriv^[2] (polarLineRadius d)) φ =
        polarLineRadius d φ * (Real.tan φ ^ 2 + (Real.cos φ)⁻¹ ^ 2) := by
      change deriv (deriv (polarLineRadius d)) φ = _
      rw [hd1.deriv_eq, (lemma_L1_second_deriv hφ).deriv]
    rw [hd2]
    refine mul_pos (polarLineRadius_pos hd hφ) ?_
    have hcos_pos : 0 < (Real.cos φ)⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (cos_pos_of_Ioo hφ))
    linarith [sq_nonneg (Real.tan φ)]

end PolarLine

/-! ### Subsection 2.1: CPP for angles and strips with interior point `O` -/

section AngleAndStripInterior

private lemma strictConvexOn_isMinOn_of_deriv_eq_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hsc : StrictConvexOn ℝ I f) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hdiff : ∀ x ∈ I, DifferentiableAt ℝ f x) (hd0 : deriv f x₀ = 0) :
    IsMinOn f I x₀ := by
  intro y hy
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · have hsl : slope f y x₀ ≤ deriv f x₀ := hsc.convexOn.slope_le_deriv hy hx₀ hlt (hdiff x₀ hx₀)
    rw [hd0, slope_def_field] at hsl
    have hnum : f x₀ - f y ≤ 0 := by
      have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hsl
      rwa [zero_mul] at hmul
    exact sub_nonpos.mp hnum
  · exact le_rfl
  · have hsl : deriv f x₀ ≤ slope f x₀ y := hsc.convexOn.deriv_le_slope hx₀ hy hgt (hdiff x₀ hx₀)
    rw [hd0, slope_def_field] at hsl
    have hnum : 0 ≤ f y - f x₀ := by
      have hmul := (le_div_iff₀ (sub_pos.mpr hgt)).mp hsl
      rwa [zero_mul] at hmul
    exact sub_nonneg.mp hnum

private lemma sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hmvt : ∃ c ∈ Ioo 0 x, Real.cos c = (Real.sin x - Real.sin 0) / (x - 0) :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hpos
        (fun y _ ↦ Real.continuous_sin.continuousWithinAt)
        (fun y _ ↦ Real.hasDerivAt_sin y)
    rcases hmvt with ⟨c, _, hc⟩
    simp only [Real.sin_zero, sub_zero] at hc
    have hle1 : Real.sin x / x ≤ 1 := hc ▸ Real.cos_le_one c
    exact (div_le_iff₀ hpos).mp hle1 |>.trans_eq (one_mul x)

private lemma blowup_near_pi_div_two {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ ε ∈ Ioo (0 : ℝ) (Real.pi / 4),
      M < polarLineRadius d (Real.pi / 2 - ε) * Real.tan (Real.pi / 2 - ε) := by
  set ε : ℝ := min (Real.pi / 8) (d / (2 * M + 1))
  have hε_pos : 0 < ε := lt_min (by linarith [Real.pi_pos]) (div_pos hd (by linarith))
  have hε_lt : ε < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hε_le : ε ≤ d / (2 * M + 1) := min_le_right _ _
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, ?_⟩
  have hmem : Real.pi / 2 - ε ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : 1 / 2 ≤ Real.sin (Real.pi / 2 - ε) := by
    rw [Real.sin_pi_div_two_sub]
    have : Real.cos (Real.pi / 3) ≤ Real.cos ε :=
      Real.cos_le_cos_of_nonneg_of_le_pi hε_pos.le (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    simpa [Real.cos_pi_div_three] using this
  have hcos_pos : 0 < Real.cos (Real.pi / 2 - ε) := cos_pos_of_Ioo hmem
  have hcos_le : Real.cos (Real.pi / 2 - ε) ≤ ε := by
    rw [Real.cos_pi_div_two_sub]
    exact sin_le_of_nonneg hε_pos.le
  have hcos_sq_le : Real.cos (Real.pi / 2 - ε) ^ 2 ≤ ε := by
    have hc1 : Real.cos (Real.pi / 2 - ε) ≤ 1 := Real.cos_le_one _
    nlinarith
  rw [polarLineRadius_def, Real.tan_eq_sin_div_cos,
    show d * (Real.cos (Real.pi / 2 - ε))⁻¹ *
      (Real.sin (Real.pi / 2 - ε) / Real.cos (Real.pi / 2 - ε)) =
      (d * Real.sin (Real.pi / 2 - ε)) / Real.cos (Real.pi / 2 - ε) ^ 2 by ring]
  rw [lt_div_iff₀ (sq_pos_of_pos hcos_pos)]
  have h1 : M * Real.cos (Real.pi / 2 - ε) ^ 2 ≤ M * ε :=
    mul_le_mul_of_nonneg_left hcos_sq_le hM.le
  have h2 : ε * (2 * M + 1) ≤ d := (le_div_iff₀ (by linarith)).mp hε_le
  have h3 : d * (1 / 2) ≤ d * Real.sin (Real.pi / 2 - ε) :=
    mul_le_mul_of_nonneg_left hsin hd.le
  nlinarith

/-- Intercepted chord length `f(φ) = |OA(φ)| + |OB(φ)|` for an angle of measure `θ ∈ (0, π)` with
interior point `O` at distances `d₁, d₂ > 0` from the two arms (`\label{Rem1}`, lines 291–293). -/
@[expose] noncomputable def angleInteriorChord (d₁ d₂ θ φ : ℝ) : ℝ :=
  polarLineRadius d₁ φ + polarLineRadius d₂ (θ - φ)

lemma angleInteriorChord_def (d₁ d₂ θ φ : ℝ) :
    angleInteriorChord d₁ d₂ θ φ = polarLineRadius d₁ φ + polarLineRadius d₂ (θ - φ) := rfl

lemma hasDerivAt_angleInteriorChord {d₁ d₂ θ φ : ℝ}
    (hφ : φ ∈ Ioo (θ - Real.pi / 2) (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (angleInteriorChord d₁ d₂ θ)
      (polarLineRadius d₁ φ * Real.tan φ - polarLineRadius d₂ (θ - φ) * Real.tan (θ - φ)) φ := by
  have h1 : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
  have h2 : θ - φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hφ.2, hθ.1], by linarith [hφ.1]⟩
  have hsub : HasDerivAt (fun ψ ↦ θ - ψ) (-1) φ := by
    simpa using (hasDerivAt_id φ).const_sub θ
  have hd2 := (lemma_L1_deriv (d := d₂) h2).comp φ hsub
  have hadd := (lemma_L1_deriv (d := d₁) h1).add hd2
  change HasDerivAt (polarLineRadius d₁ + polarLineRadius d₂ ∘ (fun ψ ↦ θ - ψ)) _ φ
  convert hadd using 1
  ring

lemma differentiableOn_angleInteriorChord {d₁ d₂ θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    DifferentiableOn ℝ (angleInteriorChord d₁ d₂ θ) (Ioo (θ - Real.pi / 2) (Real.pi / 2)) :=
  fun _ hφ ↦ (hasDerivAt_angleInteriorChord hφ hθ).differentiableAt.differentiableWithinAt

/-- Derivative formula of **Proposition 2** (`\label{Rem1}`, line 293):
`f'(φ) = sign(φ) |OA'(φ)| - sign(θ - φ) |OB'(φ)|`. -/
theorem hasDerivAt_angleInteriorChord_eq_sign_dist (O : E2) {d₁ d₂ θ α φ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hφ : φ ∈ Ioo (θ - Real.pi / 2) (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) :
    let A' := polarPerpPoint O d₁ α φ
    let B' := polarPerpPoint O d₂ (α + θ + Real.pi) (-(θ - φ))
    HasDerivAt (angleInteriorChord d₁ d₂ θ)
      (Real.sign φ * dist O A' - Real.sign (θ - φ) * dist O B') φ := by
  have h1 : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
  have h2 : -(θ - φ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hφ.1], by linarith [hφ.2, hθ.1]⟩
  have hs1 := sign_mul_dist_polarPerpPoint (O := O) (α := α) hd₁ h1
  have hs2 := sign_mul_dist_polarPerpPoint (O := O) (α := α + θ + Real.pi) hd₂ h2
  have hrad_neg : polarLineRadius d₂ (-(θ - φ)) = polarLineRadius d₂ (θ - φ) := by
    rw [polarLineRadius_def, polarLineRadius_def, Real.cos_neg]
  rw [hrad_neg, Real.tan_neg, Real.sign_neg] at hs2
  have hs2' : Real.sign (θ - φ) * dist O (polarPerpPoint O d₂ (α + θ + Real.pi) (-(θ - φ))) =
      polarLineRadius d₂ (θ - φ) * Real.tan (θ - φ) := by
    linarith
  dsimp only
  rw [hs1, hs2']
  exact hasDerivAt_angleInteriorChord hφ hθ

/-- **Proposition 2** (`\label{Rem1}`, lines 291–305):
for an interior point `O` of an angle of measure `θ ∈ (0, π)`, `f(φ) = |OA(φ)| + |OB(φ)|` is
differentiable and strictly convex on `(θ - π/2, π/2)` with derivative
`f'(φ) = sign(φ)|OA'| - sign(θ - φ)|OB'|`. -/
theorem prop_angle_interior_strictConvex {d₁ d₂ θ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    StrictConvexOn ℝ (Ioo (θ - Real.pi / 2) (Real.pi / 2)) (angleInteriorChord d₁ d₂ θ) := by
  have h1 : StrictConvexOn ℝ (Ioo (θ - Real.pi / 2) (Real.pi / 2)) (polarLineRadius d₁) :=
    (strictConvexOn_polarLineRadius hd₁).subset
      (fun φ hφ ↦ ⟨by linarith [hφ.1, hθ.1], hφ.2⟩) (convex_Ioo _ _)
  have h2 : StrictConvexOn ℝ (Ioo (θ - Real.pi / 2) (Real.pi / 2))
      (fun φ ↦ polarLineRadius d₂ (θ - φ)) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : θ - x ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [hx.2, hθ.1], by linarith [hx.1]⟩
    have hy' : θ - y ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [hy.2, hθ.1], by linarith [hy.1]⟩
    have hxy' : θ - x ≠ θ - y := fun h ↦ hxy (by linarith)
    have heq : θ - (a • x + b • y) = a • (θ - x) + b • (θ - y) := by
      simp only [smul_eq_mul]
      calc θ - (a * x + b * y) = (a + b) * θ - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (θ - x) + b * (θ - y) := by ring
    dsimp only
    rw [heq]
    exact (strictConvexOn_polarLineRadius hd₂).2 hx' hy' hxy' ha hb hab
  exact h1.add h2

/-- **Proposition 3** (`\label{mainprop}`, lines 308–356):
CPP for angles with interior point `O`. On `(θ - π/2, π/2)`, criticality `f'(φ₀) = 0`,
global minimality of `f`, and CPP for `l₁, l₂, l(φ₀)` at `A₀, B₀, O` are equivalent, and there
exists a unique `φ₀ ∈ (θ - π/2, π/2)` satisfying them. -/
theorem prop_cpp_angle_interior {O : E2} {d₁ d₂ θ α : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hθ : θ ∈ Ioo 0 Real.pi) :
    let l₁ := AffineSubspace.mk' (O + d₁ • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)})
    let l₂ := AffineSubspace.mk' (O + d₂ • unitDir (α + θ + Real.pi))
      (Submodule.span ℝ {rot90 (unitDir (α + θ + Real.pi))})
    let A := fun φ ↦ polarLinePoint O d₁ α φ
    let B := fun φ ↦ polarLinePoint O d₂ (α + θ + Real.pi) (-(θ - φ))
    let f := angleInteriorChord d₁ d₂ θ
    let I := Ioo (θ - Real.pi / 2) (Real.pi / 2)
    (∀ φ₀ ∈ I,
      [deriv f φ₀ = 0,
       IsMinOn f I φ₀,
       ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ₀)) (A φ₀) (B φ₀) O].TFAE) ∧
    (∃! φ₀ ∈ I, deriv f φ₀ = 0) := by
  intro l₁ l₂ A B f I
  have hsc : StrictConvexOn ℝ I f := prop_angle_interior_strictConvex hd₁ hd₂ hθ
  have hdiff : ∀ φ ∈ I, HasDerivAt f
      (polarLineRadius d₁ φ * Real.tan φ - polarLineRadius d₂ (θ - φ) * Real.tan (θ - φ)) φ :=
    fun φ hφ ↦ hasDerivAt_angleInteriorChord hφ hθ
  have hcpp_iff : ∀ φ₀ ∈ I,
      ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ₀)) (A φ₀) (B φ₀) O ↔ deriv f φ₀ = 0 := by
    intro φ₀ hφ₀
    have h1 : φ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hφ₀.1, hθ.1], hφ₀.2⟩
    have h2 : θ - φ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [hφ₀.2, hθ.1], by linarith [hφ₀.1]⟩
    have h1_rot : ⟪rot90 (unitDir α), rot90 (unitDir (α + φ₀))⟫_ℝ ≠ 0 := by
      rw [inner_rot90_rot90, inner_unitDir]
      have ha : α - (α + φ₀) = -φ₀ := by ring
      rw [ha, Real.cos_neg]
      exact (cos_pos_of_Ioo h1).ne'
    have h2_rot : ⟪rot90 (unitDir (α + θ + Real.pi)), rot90 (unitDir (α + φ₀))⟫_ℝ ≠ 0 := by
      rw [inner_rot90_rot90, inner_unitDir]
      have ha : α + θ + Real.pi - (α + φ₀) = (θ - φ₀) + Real.pi := by ring
      rw [ha, Real.cos_add_pi, neg_ne_zero]
      exact (cos_pos_of_Ioo h2).ne'
    refine (concurrentPerpendiculars_iff_perp_points_eq
      (P₁ := O + d₁ • unitDir α) (P₂ := O + d₂ • unitDir (α + θ + Real.pi))
      (A₀ := A φ₀) (B₀ := B φ₀) (O := O) h1_rot h2_rot).trans ?_
    have hs1 : ⟪rot90 (unitDir α), A φ₀ - O⟫_ℝ / ⟪rot90 (unitDir α), rot90 (unitDir (α + φ₀))⟫_ℝ =
        polarLineRadius d₁ φ₀ * Real.tan φ₀ := by
      dsimp only [A]
      simp only [polarLinePoint, add_sub_cancel_left, inner_smul_right, inner_rot90_unitDir,
        inner_rot90_rot90, inner_unitDir]
      have ha2 : α - (α + φ₀) = -φ₀ := by ring
      rw [ha2, Real.cos_neg, Real.tan_eq_sin_div_cos, mul_div_assoc]
    have hs2 : ⟪rot90 (unitDir (α + θ + Real.pi)), B φ₀ - O⟫_ℝ /
          ⟪rot90 (unitDir (α + θ + Real.pi)), rot90 (unitDir (α + φ₀))⟫_ℝ =
        polarLineRadius d₂ (θ - φ₀) * Real.tan (θ - φ₀) := by
      dsimp only [B]
      simp only [polarLinePoint, add_sub_cancel_left, inner_smul_right, inner_rot90_unitDir,
        inner_rot90_rot90, inner_unitDir, polarLineRadius_def, Real.cos_neg, Real.sin_neg]
      have ha2 : α + θ + Real.pi - (α + φ₀) = (θ - φ₀) + Real.pi := by ring
      have hc : Real.cos (θ - φ₀) ≠ 0 := (cos_pos_of_Ioo h2).ne'
      rw [ha2, Real.cos_add_pi, Real.tan_eq_sin_div_cos]
      field_simp [hc]
    rw [hs1, hs2, (hdiff φ₀ hφ₀).deriv, sub_eq_zero]
  refine ⟨fun φ₀ hφ₀ ↦ ?_, ?_⟩
  · tfae_have 1 ↔ 3 := (hcpp_iff φ₀ hφ₀).symm
    tfae_have 2 → 1 := fun hmin ↦ (hmin.isLocalMin (isOpen_Ioo.mem_nhds hφ₀)).deriv_eq_zero
    tfae_have 1 → 2 := fun hd0 ↦
      strictConvexOn_isMinOn_of_deriv_eq_zero hsc hφ₀ (fun φ hφ ↦ (hdiff φ hφ).differentiableAt) hd0
    tfae_finish
  · have hcont_g : ContinuousOn (fun φ ↦
        polarLineRadius d₁ φ * Real.tan φ - polarLineRadius d₂ (θ - φ) * Real.tan (θ - φ)) I := by
      intro φ hφ
      have h1 : φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hφ.1, hθ.1], hφ.2⟩
      have h2 : θ - φ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
        ⟨by linarith [hφ.2, hθ.1], by linarith [hφ.1]⟩
      exact ((lemma_L1_second_deriv h1).continuousAt.sub
        ((lemma_L1_second_deriv h2).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
    have hderiv1_mono : StrictMonoOn (fun φ ↦ polarLineRadius d₁ φ * Real.tan φ)
        (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
      have h1 : StrictMonoOn (deriv (polarLineRadius d₁)) (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
        (strictConvexOn_polarLineRadius hd₁).strictMonoOn_deriv
          fun φ hφ ↦ (lemma_L1_deriv hφ).differentiableAt
      exact h1.congr fun φ hφ ↦ (lemma_L1_deriv hφ).deriv
    have hex_neg : ∃ a ∈ I, deriv f a < 0 := by
      by_cases hθ_half : θ < Real.pi / 2
      · refine ⟨0, ⟨by linarith, Real.pi_div_two_pos⟩, ?_⟩
        rw [(hdiff 0 ⟨by linarith, Real.pi_div_two_pos⟩).deriv]
        simp only [Real.tan_zero, mul_zero, sub_zero, zero_sub, neg_lt_zero]
        have hθ1 : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], hθ_half⟩
        rw [Real.tan_eq_sin_div_cos]
        exact mul_pos (polarLineRadius_pos hd₂ hθ1)
          (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (cos_pos_of_Ioo hθ1))
      · push Not at hθ_half
        set mid : ℝ := θ / 2
        have hmid_mem : mid ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
          dsimp [mid]; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        set M : ℝ := max 1 (polarLineRadius d₁ mid * Real.tan mid + 1)
        obtain ⟨ε, hε, hblow⟩ := blowup_near_pi_div_two hd₂ (by positivity : 0 < M)
        set δ : ℝ := min ε ((Real.pi - θ) / 2)
        have hδ_pos : 0 < δ := lt_min hε.1 (by linarith [hθ.2])
        have hδ_le_ε : δ ≤ ε := min_le_left _ _
        set a : ℝ := θ - Real.pi / 2 + δ
        have haI : a ∈ I := by
          dsimp [a]; exact ⟨by linarith, by linarith [hθ.2, min_le_right ε ((Real.pi - θ) / 2)]⟩
        have ha_le_mid : a ≤ mid := by
          have : δ ≤ (Real.pi - θ) / 2 := min_le_right _ _
          dsimp [a, mid]; linarith [hθ.2]
        have ha_mem : a ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [haI.1, hθ.1], haI.2⟩
        have hterm1 : polarLineRadius d₁ a * Real.tan a ≤ M := by
          have hle : polarLineRadius d₁ a * Real.tan a ≤ polarLineRadius d₁ mid * Real.tan mid :=
            hderiv1_mono.monotoneOn ha_mem hmid_mem ha_le_mid
          linarith [le_max_right (1 : ℝ) (polarLineRadius d₁ mid * Real.tan mid + 1)]
        have hterm2 : M < polarLineRadius d₂ (θ - a) * Real.tan (θ - a) := by
          have heq_t : θ - a = Real.pi / 2 - δ := by dsimp [a]; ring
          rw [heq_t]
          have hsub_le : Real.pi / 2 - ε ≤ Real.pi / 2 - δ := by linarith
          have hm1 : Real.pi / 2 - ε ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
          have hm2 : Real.pi / 2 - δ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨by linarith [hε.2, Real.pi_pos], by linarith⟩
          have hmono2 : StrictMonoOn (fun t ↦ polarLineRadius d₂ t * Real.tan t)
              (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
            ((strictConvexOn_polarLineRadius hd₂).strictMonoOn_deriv
              fun t ht ↦ (lemma_L1_deriv ht).differentiableAt).congr
              fun t ht ↦ (lemma_L1_deriv ht).deriv
          exact lt_of_lt_of_le hblow (hmono2.monotoneOn hm1 hm2 hsub_le)
        refine ⟨a, haI, ?_⟩
        rw [(hdiff a haI).deriv]
        linarith
    have hex_pos : ∃ b ∈ I, 0 < deriv f b := by
      by_cases hθ_half : θ < Real.pi / 2
      · refine ⟨θ, ⟨by linarith [Real.pi_pos], hθ_half⟩, ?_⟩
        rw [(hdiff θ ⟨by linarith [Real.pi_pos], hθ_half⟩).deriv]
        simp only [sub_self, Real.tan_zero, mul_zero, sub_zero]
        have hθ1 : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], hθ_half⟩
        rw [Real.tan_eq_sin_div_cos]
        exact mul_pos (polarLineRadius_pos hd₁ hθ1)
          (div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (cos_pos_of_Ioo hθ1))
      · push Not at hθ_half
        set mid : ℝ := θ / 2
        have hmid_θ : θ - mid ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
          dsimp [mid]; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
        set M : ℝ := max 1 (polarLineRadius d₂ (θ - mid) * Real.tan (θ - mid) + 1)
        obtain ⟨ε, hε, hblow⟩ := blowup_near_pi_div_two hd₁ (by positivity : 0 < M)
        set δ : ℝ := min ε ((Real.pi - θ) / 2)
        have hδ_pos : 0 < δ := lt_min hε.1 (by linarith [hθ.2])
        have hδ_le_ε : δ ≤ ε := min_le_left _ _
        set b : ℝ := Real.pi / 2 - δ
        have hbI : b ∈ I := by
          dsimp [b]; exact ⟨by linarith [hθ.2, min_le_right ε ((Real.pi - θ) / 2)], by linarith⟩
        have hmid_le_b : mid ≤ b := by
          have : δ ≤ (Real.pi - θ) / 2 := min_le_right _ _
          dsimp [b, mid]; linarith [hθ.2]
        have hb_mem : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hbI.1, hθ.1], hbI.2⟩
        have hterm1 : M < polarLineRadius d₁ b * Real.tan b := by
          have hm1 : Real.pi / 2 - ε ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩
          exact lt_of_lt_of_le hblow (hderiv1_mono.monotoneOn hm1 hb_mem (by dsimp [b]; linarith))
        have hterm2 : polarLineRadius d₂ (θ - b) * Real.tan (θ - b) ≤ M := by
          have hb_θ : θ - b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
            ⟨by linarith [hbI.2, hθ.1], by linarith [hbI.1]⟩
          have hmono2 : StrictMonoOn (fun t ↦ polarLineRadius d₂ t * Real.tan t)
              (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
            ((strictConvexOn_polarLineRadius hd₂).strictMonoOn_deriv
              fun t ht ↦ (lemma_L1_deriv ht).differentiableAt).congr
              fun t ht ↦ (lemma_L1_deriv ht).deriv
          have hle := hmono2.monotoneOn hb_θ hmid_θ (by linarith)
          linarith [le_max_right (1 : ℝ) (polarLineRadius d₂ (θ - mid) * Real.tan (θ - mid) + 1)]
        refine ⟨b, hbI, ?_⟩
        rw [(hdiff b hbI).deriv]
        linarith
    obtain ⟨a, haI, ha_neg⟩ := hex_neg
    obtain ⟨b, hbI, hb_pos⟩ := hex_pos
    have hab : a ≤ b := by
      by_contra hba; push Not at hba
      have hmono := hsc.strictMonoOn_deriv fun φ hφ ↦ (hdiff φ hφ).differentiableAt
      have := hmono hbI haI hba
      linarith
    have hsub_I : Icc a b ⊆ I := Icc_subset_Ioo haI.1 hbI.2
    have hcont_deriv_I : ContinuousOn (deriv f) I :=
      hcont_g.congr fun φ hφ ↦ (hdiff φ hφ).deriv
    obtain ⟨φ₀, hφ₀_ab, hφ₀_zero⟩ := intermediate_value_Icc hab (hcont_deriv_I.mono hsub_I)
      ⟨ha_neg.le, hb_pos.le⟩
    refine ⟨φ₀, ⟨hsub_I hφ₀_ab, hφ₀_zero⟩, fun φ₁ ⟨hφ₁I, hφ₁_zero⟩ ↦ ?_⟩
    have hmono := hsc.strictMonoOn_deriv fun φ hφ ↦ (hdiff φ hφ).differentiableAt
    rcases lt_trichotomy φ₁ φ₀ with hlt | rfl | hgt
    · exact absurd (hmono hφ₁I (hsub_I hφ₀_ab) hlt) (by linarith)
    · rfl
    · exact absurd (hmono (hsub_I hφ₀_ab) hφ₁I hgt) (by linarith)

/-- Intercepted chord length `f(φ) = |OA(φ)| + |OB(φ)|` for an interior point `O` of a parallel
strip at distances `d₁, d₂ > 0` from the two boundary lines (`\label{rem1}`, lines 358–362). -/
@[expose] noncomputable def stripInteriorChord (d₁ d₂ φ : ℝ) : ℝ :=
  polarLineRadius d₁ φ + polarLineRadius d₂ φ

/-- **Remark 4 (strict convexity)** (`\label{rem1}`, lines 358–362):
for an interior point `O` of a parallel strip, `f(φ) = |OA(φ)| + |OB(φ)|` is strictly convex on
`(-π/2, π/2)`. -/
theorem prop_strip_interior_strictConvex {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    StrictConvexOn ℝ (Ioo (-Real.pi / 2) (Real.pi / 2)) (stripInteriorChord d₁ d₂) :=
  (strictConvexOn_polarLineRadius hd₁).add (strictConvexOn_polarLineRadius hd₂)

/-- **Remark 4 (CPP for parallel strip)** (`\label{rem1}`, lines 358–362):
for an interior point `O` of a parallel strip bounded by distinct parallel lines `l₁, l₂`,
criticality `f'(φ₀) = 0`, global minimality, CPP, and perpendicularity `φ₀ = 0` are equivalent. -/
theorem prop_cpp_strip_interior {O : E2} {d₁ d₂ α : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    let l₁ := AffineSubspace.mk' (O + d₁ • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)})
    let l₂ := AffineSubspace.mk' (O + d₂ • unitDir (α + Real.pi))
      (Submodule.span ℝ {rot90 (unitDir (α + Real.pi))})
    let A := fun φ ↦ polarLinePoint O d₁ α φ
    let B := fun φ ↦ polarLinePoint O d₂ (α + Real.pi) φ
    let f := stripInteriorChord d₁ d₂
    let I := Ioo (-Real.pi / 2) (Real.pi / 2)
    ∀ φ₀ ∈ I,
      [deriv f φ₀ = 0,
       IsMinOn f I φ₀,
       ConcurrentPerpendiculars l₁ l₂ (rayLine O (α + φ₀)) (A φ₀) (B φ₀) O,
       φ₀ = 0].TFAE := by
  intro l₁ l₂ A B f I φ₀ hφ₀
  have hsc : StrictConvexOn ℝ I f := prop_strip_interior_strictConvex hd₁ hd₂
  have hdiff : ∀ φ ∈ I, HasDerivAt f
      ((polarLineRadius d₁ φ + polarLineRadius d₂ φ) * Real.tan φ) φ := by
    intro φ hφ
    have hadd := (lemma_L1_deriv (d := d₁) hφ).add (lemma_L1_deriv (d := d₂) hφ)
    change HasDerivAt (polarLineRadius d₁ + polarLineRadius d₂) _ φ
    convert hadd using 1
    ring
  tfae_have 1 ↔ 4 := by
    rw [(hdiff φ₀ hφ₀).deriv, mul_eq_zero]
    have hsum : 0 < polarLineRadius d₁ φ₀ + polarLineRadius d₂ φ₀ :=
      add_pos (polarLineRadius_pos hd₁ hφ₀) (polarLineRadius_pos hd₂ hφ₀)
    have hcos : 0 < Real.cos φ₀ := cos_pos_of_Ioo hφ₀
    rw [or_iff_right hsum.ne', Real.tan_eq_sin_div_cos, div_eq_zero_iff, or_iff_left hcos.ne']
    exact ⟨fun hsin ↦ Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [hφ₀.1, Real.pi_pos]) (by linarith [hφ₀.2, Real.pi_pos]) |>.mp hsin,
      fun h0 ↦ by simp [h0]⟩
  tfae_have 2 → 1 := fun hmin ↦ (hmin.isLocalMin (isOpen_Ioo.mem_nhds hφ₀)).deriv_eq_zero
  tfae_have 1 → 2 := fun hd0 ↦
    strictConvexOn_isMinOn_of_deriv_eq_zero hsc hφ₀ (fun φ hφ ↦ (hdiff φ hφ).differentiableAt) hd0
  tfae_have 4 → 3 := by
    rintro rfl
    refine ⟨O, self_mem_perpLine _ O, ?_, ?_⟩
    · dsimp only [A]
      rw [mem_perpLine_mk'_singleton_iff, polarLinePoint, add_zero, sub_add_cancel_left,
        inner_neg_right, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
    · dsimp only [B]
      rw [mem_perpLine_mk'_singleton_iff, polarLinePoint, add_zero, sub_add_cancel_left,
        inner_neg_right, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  tfae_have 3 → 4 := by
    rintro ⟨P, hPO, hPA, hPB⟩
    rw [mem_perpLine_rayLine_iff] at hPO
    rcases (inner_eq_zero_iff_rot90 (unitDir_ne_zero (α + φ₀))).mp hPO with ⟨s, hs⟩
    have hP_eq : P = O + s • rot90 (unitDir (α + φ₀)) := eq_add_of_sub_eq' hs
    rw [mem_perpLine_mk'_singleton_iff, hP_eq] at hPA hPB
    have h1 : s * Real.cos φ₀ = polarLineRadius d₁ φ₀ * Real.sin φ₀ := by
      have ha : ⟪rot90 (unitDir α), O + s • rot90 (unitDir (α + φ₀)) - A φ₀⟫_ℝ =
          s * Real.cos φ₀ - polarLineRadius d₁ φ₀ * Real.sin φ₀ := by
        dsimp only [A]
        simp only [polarLinePoint, add_sub_add_left_eq_sub, inner_sub_right, inner_smul_right,
          inner_rot90_rot90, inner_unitDir, inner_rot90_unitDir]
        have ha1 : α - (α + φ₀) = -φ₀ := by ring
        have ha2 : α + φ₀ - α = φ₀ := by ring
        rw [ha1, ha2, Real.cos_neg]
      linarith
    have h2 : -s * Real.cos φ₀ = polarLineRadius d₂ φ₀ * Real.sin φ₀ := by
      have hb : ⟪rot90 (unitDir (α + Real.pi)),
          O + s • rot90 (unitDir (α + φ₀)) - B φ₀⟫_ℝ =
          -s * Real.cos φ₀ - polarLineRadius d₂ φ₀ * Real.sin φ₀ := by
        dsimp only [B]
        simp only [polarLinePoint, add_sub_add_left_eq_sub, inner_sub_right, inner_smul_right,
          inner_rot90_rot90, inner_unitDir, inner_rot90_unitDir]
        simp only [Real.cos_pi_sub, add_sub_cancel_left]; ring
      linarith
    have hsum_sin : (polarLineRadius d₁ φ₀ + polarLineRadius d₂ φ₀) * Real.sin φ₀ = 0 := by linarith
    have hsum_pos : 0 < polarLineRadius d₁ φ₀ + polarLineRadius d₂ φ₀ :=
      add_pos (polarLineRadius_pos hd₁ hφ₀) (polarLineRadius_pos hd₂ hφ₀)
    have hsin0 : Real.sin φ₀ = 0 := (mul_eq_zero.mp hsum_sin).resolve_left hsum_pos.ne'
    exact Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [hφ₀.1, Real.pi_pos]) (by linarith [hφ₀.2, Real.pi_pos]) |>.mp hsin0
  tfae_finish

end AngleAndStripInterior

end Papers.arxiv_2506_07252
