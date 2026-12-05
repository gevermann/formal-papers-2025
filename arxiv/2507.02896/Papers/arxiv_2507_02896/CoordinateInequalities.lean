module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nathanael Chang, "Dissecting Circles
   to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments
   and Area Decomposition", arXiv:2507.02896 (v1), https://arxiv.org/abs/2507.02896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02896.SegmentAreas

/-!
# Intrinsic Right-Triangle Coordinates and Region Inequalities (`arXiv:2507.02896v1`)

This module introduces the intrinsic orthonormal coordinate frame `(C, legUnitX B C, legUnitY A C)`
along the legs `CB` and `CA` of a right triangle `△ A C B`, computes the coordinates of all
construction points `A`, `B`, `C`, `D`, `E`, `F`, `G`, and characterizes membership in
`semicircleC`, `semicircleA`, `semicircleB`, and `regionA`–`regionF` by explicit quadratic and
linear inequalities.

## Main declarations

* `legUnitX`, `legUnitY`, `legCoordX`, `legCoordY`: intrinsic orthonormal frame at `C`.
* `dist_sq_eq_legCoord`, `mem_closedBall_ofDiameter_iff`, `mem_closedBall_pointD_iff`:
  coordinate Euclidean distance and polarization-based diameter-ball characterizations.
* `mem_semicircleC_iff`, `mem_semicircleA_iff`, `mem_semicircleB_iff`, `mem_regionA_iff`–
  `mem_regionF_iff`: coordinate characterizations of all nine regions.

## Source correspondence

* Section 6.1 (`Formal Area Decomposition`, coordinate setup for Figures 3–10).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Real

/-! ### Intrinsic Orthonormal Frame Along Legs `CB` and `CA` -/

/-- Unit vector along leg `CB` from `C` toward `B`. -/
noncomputable def legUnitX (B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (dist B C)⁻¹ • (B - C)

theorem legUnitX_def (B C : EuclideanSpace ℝ (Fin 2)) :
    legUnitX B C = (dist B C)⁻¹ • (B - C) := rfl

/-- Unit vector along leg `CA` from `C` toward `A`. -/
noncomputable def legUnitY (A C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (dist A C)⁻¹ • (A - C)

theorem legUnitY_def (A C : EuclideanSpace ℝ (Fin 2)) :
    legUnitY A C = (dist A C)⁻¹ • (A - C) := rfl

/-- Coordinate along `legUnitX B C` relative to vertex `C`. -/
noncomputable def legCoordX (B C p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - C, legUnitX B C⟫_ℝ

theorem legCoordX_def (B C p : EuclideanSpace ℝ (Fin 2)) :
    legCoordX B C p = ⟪p - C, legUnitX B C⟫_ℝ := rfl

/-- Coordinate along `legUnitY A C` relative to vertex `C`. -/
noncomputable def legCoordY (A C p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - C, legUnitY A C⟫_ℝ

theorem legCoordY_def (A C p : EuclideanSpace ℝ (Fin 2)) :
    legCoordY A C p = ⟪p - C, legUnitY A C⟫_ℝ := rfl

theorem norm_legUnitX {B C : EuclideanSpace ℝ (Fin 2)} (h_a : 0 < dist B C) :
    ‖legUnitX B C‖ = 1 := by
  rw [legUnitX_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_a.le), ← dist_eq_norm,
    inv_mul_cancel₀ h_a.ne']

theorem norm_legUnitY {A C : EuclideanSpace ℝ (Fin 2)} (h_b : 0 < dist A C) :
    ‖legUnitY A C‖ = 1 := by
  rw [legUnitY_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_b.le), ← dist_eq_norm,
    inv_mul_cancel₀ h_b.ne']

theorem inner_legUnitX_legUnitY {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2) :
    ⟪legUnitX B C, legUnitY A C⟫_ℝ = 0 := by
  rw [legUnitX_def, legUnitY_def, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (A - C) (B - C)]
  have h0 : ⟪A - C, B - C⟫_ℝ = 0 := by simpa using inner_A_C_B_eq_zero h_right
  rw [h0, mul_zero, mul_zero]

private lemma inner_legBasis_comb {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (α₁ β₁ α₂ β₂ : ℝ) :
    ⟪α₁ • legUnitX B C + β₁ • legUnitY A C, α₂ • legUnitX B C + β₂ • legUnitY A C⟫_ℝ =
      α₁ * α₂ + β₁ * β₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_legUnitX h_a, one_pow,
    real_inner_self_eq_norm_sq, norm_legUnitY h_b, one_pow,
    inner_legUnitX_legUnitY h_right,
    (real_inner_comm (legUnitX B C) (legUnitY A C)).trans (inner_legUnitX_legUnitY h_right)]
  ring

theorem sub_C_eq_legCoord {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p - C = legCoordX B C p • legUnitX B C + legCoordY A C p • legUnitY A C := by
  set e₁ := legUnitX B C
  set e₂ := legUnitY A C
  set r₁ := EuclideanGeometry.rot90 e₁
  have he₁ : ‖e₁‖ = 1 := norm_legUnitX h_a
  have he₂ : ‖e₂‖ = 1 := norm_legUnitY h_b
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := inner_legUnitX_legUnitY h_right
  have he₂_decomp : e₂ = ⟪e₂, r₁⟫_ℝ • r₁ := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he₁ e₂
    have h0 : ⟪e₂, e₁⟫_ℝ = 0 := (real_inner_comm e₁ e₂).trans he₁₂
    rw [h0, zero_smul, zero_add] at hd
    exact hd
  have hp_decomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he₁ (p - C)
  have hy : legCoordY A C p = ⟪p - C, r₁⟫_ℝ * ⟪e₂, r₁⟫_ℝ := by
    rw [legCoordY_def]
    conv_lhs => change ⟪p - C, e₂⟫_ℝ; rw [he₂_decomp]
    rw [real_inner_smul_right, mul_comm]
  have hsq : ⟪e₂, r₁⟫_ℝ * ⟪e₂, r₁⟫_ℝ = 1 := by
    have h1 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    conv_lhs at h1 => rw [he₂_decomp]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_rot90, he₁, one_pow, mul_one] at h1
    exact h1
  have h2 : ⟪e₂, r₁⟫_ℝ • e₂ = r₁ := by
    conv_lhs => arg 2; rw [he₂_decomp]
    rw [smul_smul, hsq, one_smul]
  rw [hp_decomp, legCoordX_def, hy, mul_comm ⟪p - C, r₁⟫_ℝ ⟪e₂, r₁⟫_ℝ, ← smul_smul, smul_comm, h2]

theorem dist_sq_eq_legCoord {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 =
      (legCoordX B C p - legCoordX B C q) ^ 2 + (legCoordY A C p - legCoordY A C q) ^ 2 := by
  have hpq : p - q = (legCoordX B C p - legCoordX B C q) • legUnitX B C +
      (legCoordY A C p - legCoordY A C q) • legUnitY A C := by
    calc
      p - q = (p - C) - (q - C) := by abel
      _ = (legCoordX B C p • legUnitX B C + legCoordY A C p • legUnitY A C) -
            (legCoordX B C q • legUnitX B C + legCoordY A C q • legUnitY A C) := by
          rw [sub_C_eq_legCoord h_right h_a h_b p, sub_C_eq_legCoord h_right h_a h_b q]
      _ = (legCoordX B C p - legCoordX B C q) • legUnitX B C +
            (legCoordY A C p - legCoordY A C q) • legUnitY A C := by module
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hpq,
    inner_legBasis_comb h_right h_a h_b]
  ring

@[simp]
theorem legCoordX_C (B C : EuclideanSpace ℝ (Fin 2)) : legCoordX B C C = 0 := by
  simp [legCoordX_def]

@[simp]
theorem legCoordY_C (A C : EuclideanSpace ℝ (Fin 2)) : legCoordY A C C = 0 := by
  simp [legCoordY_def]

@[simp]
theorem legCoordX_B {B C : EuclideanSpace ℝ (Fin 2)} (h_a : 0 < dist B C) :
    legCoordX B C B = dist B C := by
  rw [legCoordX_def, legUnitX_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← dist_eq_norm]
  field_simp [h_a.ne']

@[simp]
theorem legCoordY_B {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    legCoordY A C B = 0 := by
  have hB : B - C = dist B C • legUnitX B C := by
    rw [legUnitX_def, smul_smul, mul_inv_cancel₀ h_a.ne', one_smul]
  rw [legCoordY_def, hB, real_inner_smul_left, inner_legUnitX_legUnitY h_right, mul_zero]

@[simp]
theorem legCoordX_A {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_b : 0 < dist A C) :
    legCoordX B C A = 0 := by
  have hA : A - C = dist A C • legUnitY A C := by
    rw [legUnitY_def, smul_smul, mul_inv_cancel₀ h_b.ne', one_smul]
  rw [legCoordX_def, hA, real_inner_smul_left,
    (real_inner_comm (legUnitX B C) (legUnitY A C)).trans (inner_legUnitX_legUnitY h_right),
    mul_zero]

@[simp]
theorem legCoordY_A {A C : EuclideanSpace ℝ (Fin 2)} (h_b : 0 < dist A C) :
    legCoordY A C A = dist A C := by
  rw [legCoordY_def, legUnitY_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← dist_eq_norm]
  field_simp [h_b.ne']

/-- Polarization characterization of the closed disk with diameter `PQ`: `p` lies in the
closed ball centered at `midpoint ℝ P Q` with radius `dist P Q / 2` iff `⟪p - P, p - Q⟫_ℝ ≤ 0`. -/
theorem mem_closedBall_ofDiameter_iff (P Q p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.closedBall (midpoint ℝ P Q) (dist P Q / 2) ↔ ⟪p - P, p - Q⟫_ℝ ≤ 0 := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by positivity)]
  set u := p - P
  set v := p - Q
  have hmid : p - midpoint ℝ P Q = (2 : ℝ)⁻¹ • (u + v) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    dsimp only [u, v]
    module
  have hPQ : P - Q = v - u := by dsimp only [u, v]; abel
  have hadd : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪x + y, x + y⟫_ℝ = ⟪x, x⟫_ℝ + 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
    intro x y
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x]
    ring
  have hsub : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ⟪y - x, y - x⟫_ℝ = ⟪y, y⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪x, x⟫_ℝ := by
    intro x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
    ring
  have hdiff : dist p (midpoint ℝ P Q) ^ 2 - (dist P Q / 2) ^ 2 = ⟪u, v⟫_ℝ := by
    rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
      show (‖P - Q‖ / 2) ^ 2 = (2 : ℝ)⁻¹ ^ 2 * ‖P - Q‖ ^ 2 by ring,
      ← real_inner_self_eq_norm_sq, hmid, hPQ,
      real_inner_smul_left, real_inner_smul_right, hadd u v, hsub u v]
    ring
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Polarization-based coordinate characterization of the closed disk with diameter `AB`
(centered at `pointD A B` with radius `dist A B / 2`). -/
theorem mem_closedBall_pointD_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Metric.closedBall (pointD A B) (dist A B / 2) ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p +
        legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 := by
  rw [pointD_def, mem_closedBall_ofDiameter_iff]
  have hA : A - C = dist A C • legUnitY A C := by
    rw [legUnitY_def, smul_smul, mul_inv_cancel₀ h_b.ne', one_smul]
  have hB : B - C = dist B C • legUnitX B C := by
    rw [legUnitX_def, smul_smul, mul_inv_cancel₀ h_a.ne', one_smul]
  have hpA : p - A = legCoordX B C p • legUnitX B C +
      (legCoordY A C p - dist A C) • legUnitY A C := by
    calc
      p - A = (p - C) - (A - C) := by abel
      _ = (legCoordX B C p • legUnitX B C + legCoordY A C p • legUnitY A C) -
            dist A C • legUnitY A C := by rw [sub_C_eq_legCoord h_right h_a h_b p, hA]
      _ = _ := by module
  have hpB : p - B = (legCoordX B C p - dist B C) • legUnitX B C +
      legCoordY A C p • legUnitY A C := by
    calc
      p - B = (p - C) - (B - C) := by abel
      _ = (legCoordX B C p • legUnitX B C + legCoordY A C p • legUnitY A C) -
            dist B C • legUnitX B C := by rw [sub_C_eq_legCoord h_right h_a h_b p, hB]
      _ = _ := by module
  rw [hpA, hpB, inner_legBasis_comb h_right h_a h_b]
  have heq : legCoordX B C p * (legCoordX B C p - dist B C) +
      (legCoordY A C p - dist A C) * legCoordY A C p =
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p +
        legCoordY A C p ^ 2 - dist A C * legCoordY A C p := by ring
  rw [heq]

theorem legCoordX_pointD {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    legCoordX B C (pointD A B) = dist B C / 2 := by
  rw [legCoordX_def, pointD_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (A + B) - C = (2 : ℝ)⁻¹ • ((A - C) + (B - C)) := by module
  rw [hsub, real_inner_smul_left, inner_add_left]
  change (2 : ℝ)⁻¹ * (legCoordX B C A + legCoordX B C B) = dist B C / 2
  rw [legCoordX_A h_right h_b, legCoordX_B h_a]
  ring

theorem legCoordY_pointD {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    legCoordY A C (pointD A B) = dist A C / 2 := by
  rw [legCoordY_def, pointD_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (A + B) - C = (2 : ℝ)⁻¹ • ((A - C) + (B - C)) := by module
  rw [hsub, real_inner_smul_left, inner_add_left]
  change (2 : ℝ)⁻¹ * (legCoordY A C A + legCoordY A C B) = dist A C / 2
  rw [legCoordY_A h_b, legCoordY_B h_right h_a]
  ring

theorem legCoordX_pointE {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_b : 0 < dist A C) :
    legCoordX B C (pointE A C) = 0 := by
  rw [legCoordX_def, pointE_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (A + C) - C = (2 : ℝ)⁻¹ • (A - C) := by module
  rw [hsub, real_inner_smul_left]
  change (2 : ℝ)⁻¹ * legCoordX B C A = 0
  rw [legCoordX_A h_right h_b, mul_zero]

theorem legCoordY_pointE {A C : EuclideanSpace ℝ (Fin 2)} (h_b : 0 < dist A C) :
    legCoordY A C (pointE A C) = dist A C / 2 := by
  rw [legCoordY_def, pointE_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (A + C) - C = (2 : ℝ)⁻¹ • (A - C) := by module
  rw [hsub, real_inner_smul_left]
  change (2 : ℝ)⁻¹ * legCoordY A C A = dist A C / 2
  rw [legCoordY_A h_b]
  ring

theorem legCoordX_pointF {B C : EuclideanSpace ℝ (Fin 2)} (h_a : 0 < dist B C) :
    legCoordX B C (pointF B C) = dist B C / 2 := by
  rw [legCoordX_def, pointF_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (B + C) - C = (2 : ℝ)⁻¹ • (B - C) := by module
  rw [hsub, real_inner_smul_left]
  change (2 : ℝ)⁻¹ * legCoordX B C B = dist B C / 2
  rw [legCoordX_B h_a]
  ring

theorem legCoordY_pointF {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) :
    legCoordY A C (pointF B C) = 0 := by
  rw [legCoordY_def, pointF_def, midpoint_eq_smul_add, invOf_eq_inv]
  have hsub : (2 : ℝ)⁻¹ • (B + C) - C = (2 : ℝ)⁻¹ • (B - C) := by module
  rw [hsub, real_inner_smul_left]
  change (2 : ℝ)⁻¹ * legCoordY A C B = 0
  rw [legCoordY_B h_right h_a, mul_zero]

theorem legCoordX_pointG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    legCoordX B C (pointG A B C) = dist B C * dist A C ^ 2 / dist A B ^ 2 := by
  set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
  have hG : pointG A B C - C = (1 - t) • (A - C) + t • (B - C) := by
    rw [pointG_def, AffineMap.lineMap_apply]
    change t • (B - A) + A - C = (1 - t) • (A - C) + t • (B - C)
    module
  rw [legCoordX_def, hG, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change (1 - t) * legCoordX B C A + t * legCoordX B C B = _
  rw [legCoordX_A h_right h_b, legCoordX_B h_a]
  dsimp only [t]
  rw [pointG_param_eq h_right]
  ring

theorem legCoordY_pointG {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    legCoordY A C (pointG A B C) = dist B C ^ 2 * dist A C / dist A B ^ 2 := by
  set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
  have hG : pointG A B C - C = (1 - t) • (A - C) + t • (B - C) := by
    rw [pointG_def, AffineMap.lineMap_apply]
    change t • (B - A) + A - C = (1 - t) • (A - C) + t • (B - C)
    module
  rw [legCoordY_def, hG, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change (1 - t) * legCoordY A C A + t * legCoordY A C B = _
  rw [legCoordY_A h_b, legCoordY_B h_right h_a]
  dsimp only [t]
  rw [one_sub_pointG_param_eq h_right h_a]
  ring

/-! ### Private Unit-Outward Identification & Coordinate Inequalities -/

private lemma unitOutward_eq_of_spec {p q r u : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_norm : ‖u‖ = 1) (hu_edge : ⟪u, q - p⟫_ℝ = 0) (hu_opp : ⟪u, r - p⟫_ℝ < 0) :
    unitOutward p q r = u := by
  set w := unitOutward p q r
  have hw_norm : ‖w‖ = 1 := norm_unitOutward h_nc
  have hw_edge : ⟪w, q - p⟫_ℝ = 0 := inner_unitOutward_edge p q r
  have hw_opp : ⟪w, r - p⟫_ℝ < 0 := inner_unitOutward_opp_neg h_nc
  have hpq : q - p ≠ 0 := by
    intro h0
    apply h_nc
    rw [(sub_eq_zero.mp h0).symm]
    simpa using collinear_pair ℝ q r
  set e := ‖q - p‖⁻¹ • (q - p)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpq)]
  have hu_e : ⟪u, e⟫_ℝ = 0 := by rw [real_inner_smul_right, hu_edge, mul_zero]
  have hw_e : ⟪w, e⟫_ℝ = 0 := by rw [real_inner_smul_right, hw_edge, mul_zero]
  set n := EuclideanGeometry.rot90 e
  have hu_dec : u = ⟪u, n⟫_ℝ • n := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he_norm u
    rw [hu_e, zero_smul, zero_add] at hd
    exact hd
  have hw_dec : w = ⟪w, n⟫_ℝ • n := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he_norm w
    rw [hw_e, zero_smul, zero_add] at hd
    exact hd
  have hu_sq : ⟪u, n⟫_ℝ ^ 2 = 1 := by
    have hd := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq he_norm u
    rw [hu_norm, one_pow, hu_e, zero_pow two_ne_zero, zero_add] at hd
    exact hd.symm
  have hw_sq : ⟪w, n⟫_ℝ ^ 2 = 1 := by
    have hd := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq he_norm w
    rw [hw_norm, one_pow, hw_e, zero_pow two_ne_zero, zero_add] at hd
    exact hd.symm
  have hprod_pos : 0 < ⟪u, n⟫_ℝ * ⟪w, n⟫_ℝ := by
    have hur : ⟪u, r - p⟫_ℝ = ⟪u, n⟫_ℝ * ⟪n, r - p⟫_ℝ := by
      conv_lhs => rw [hu_dec]
      rw [real_inner_smul_left]
    have hwr : ⟪w, r - p⟫_ℝ = ⟪w, n⟫_ℝ * ⟪n, r - p⟫_ℝ := by
      conv_lhs => rw [hw_dec]
      rw [real_inner_smul_left]
    have hmul : ⟪u, r - p⟫_ℝ * ⟪w, r - p⟫_ℝ = (⟪u, n⟫_ℝ * ⟪w, n⟫_ℝ) * ⟪n, r - p⟫_ℝ ^ 2 := by
      rw [hur, hwr]; ring
    have hpos1 : 0 < ⟪u, r - p⟫_ℝ * ⟪w, r - p⟫_ℝ := mul_pos_of_neg_of_neg hu_opp hw_opp
    rw [hmul] at hpos1
    exact pos_of_mul_pos_left hpos1 (sq_nonneg _)
  have hcoeff_eq : ⟪w, n⟫_ℝ = ⟪u, n⟫_ℝ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw_sq.trans hu_sq.symm) with h1 | h2
    · exact h1
    · rw [h2] at hprod_pos
      nlinarith [hu_sq]
  rw [hw_dec, hu_dec, hcoeff_eq]

private lemma not_collinear_perm_ACB {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬Collinear ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset : ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by ext x; simp; tauto
  rwa [hset]

private lemma not_collinear_perm_BCA {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_nc : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset : ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by ext x; simp; tauto
  rwa [hset]

private lemma not_collinear_AGC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ¬Collinear ℝ ({A, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  push Not
  refine ⟨(pointG_ne_A h_right h_a h_b).symm, (pointG_ne_C h_right h_a h_b).symm, ?_, ?_⟩ <;>
    · rw [angle_A_G_C_eq_pi_div_two]; linarith [Real.pi_pos]

private lemma not_collinear_CGA {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ¬Collinear ℝ ({C, pointG A B C, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset : ({C, pointG A B C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, pointG A B C, C} := by
    ext x; simp; tauto
  rw [hset]; exact not_collinear_AGC h_right h_a h_b

private lemma not_collinear_CGB {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ¬Collinear ℝ ({C, pointG A B C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  push Not
  refine ⟨(pointG_ne_C h_right h_a h_b).symm, (pointG_ne_B h_right h_a h_b).symm, ?_, ?_⟩ <;>
    · rw [EuclideanGeometry.angle_comm C (pointG A B C) B, angle_B_G_C_eq_pi_div_two]
      linarith [Real.pi_pos]

private lemma not_collinear_BGC {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ¬Collinear ℝ ({B, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset : ({B, pointG A B C, C} : Set (EuclideanSpace ℝ (Fin 2))) = {C, pointG A B C, B} := by
    ext x; simp; tauto
  rw [hset]; exact not_collinear_CGB h_right h_a h_b

private lemma inner_linComb_legCoord {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C)
    (α β : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪α • legUnitX B C + β • legUnitY A C, p - q⟫_ℝ =
      α * (legCoordX B C p - legCoordX B C q) + β * (legCoordY A C p - legCoordY A C q) := by
  have hpq : p - q = (legCoordX B C p - legCoordX B C q) • legUnitX B C +
      (legCoordY A C p - legCoordY A C q) • legUnitY A C := by
    calc
      p - q = (p - C) - (q - C) := by abel
      _ = _ := by
        rw [sub_C_eq_legCoord h_right h_a h_b p, sub_C_eq_legCoord h_right h_a h_b q]
        module
  rw [hpq, inner_legBasis_comb h_right h_a h_b]

private lemma norm_linComb_unit {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) {α β : ℝ} (hsum : α ^ 2 + β ^ 2 = 1) :
    ‖α • legUnitX B C + β • legUnitY A C‖ = 1 := by
  have hsq : ‖α • legUnitX B C + β • legUnitY A C‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_legBasis_comb h_right h_a h_b]
    linear_combination hsum
  nlinarith [norm_nonneg (α • legUnitX B C + β • legUnitY A C)]

private lemma B_sub_A_eq_legBasis {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    B - A = dist B C • legUnitX B C + (-dist A C) • legUnitY A C := by
  have hA : A - C = dist A C • legUnitY A C := by
    rw [legUnitY_def, smul_smul, mul_inv_cancel₀ h_b.ne', one_smul]
  have hB : B - C = dist B C • legUnitX B C := by
    rw [legUnitX_def, smul_smul, mul_inv_cancel₀ h_a.ne', one_smul]
  calc
    B - A = (B - C) - (A - C) := by abel
    _ = dist B C • legUnitX B C - dist A C • legUnitY A C := by rw [hB, hA]
    _ = dist B C • legUnitX B C + (-dist A C) • legUnitY A C := by module

private lemma norm_hypNormal_eq_one {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ‖((dist A B)⁻¹ * dist A C) • legUnitX B C +
      ((dist A B)⁻¹ * dist B C) • legUnitY A C‖ = 1 := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set e₁ := legUnitX B C
  set e₂ := legUnitY A C
  set r₁ := EuclideanGeometry.rot90 e₁
  set σ := ⟪e₂, r₁⟫_ℝ
  have he₁ : ‖e₁‖ = 1 := norm_legUnitX h_a
  have he₂ : ‖e₂‖ = 1 := norm_legUnitY h_b
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := inner_legUnitX_legUnitY h_right
  have he₂_eq : e₂ = σ • r₁ := by
    have hd := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he₁ e₂
    have h0 : ⟪e₂, e₁⟫_ℝ = 0 := (real_inner_comm e₁ e₂).trans he₁₂
    rw [h0, zero_smul, zero_add] at hd
    exact hd
  have hσ_sq : σ * σ = 1 := by
    have h1 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    conv_lhs at h1 => rw [he₂_eq]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_rot90, he₁, one_pow, mul_one] at h1
    exact h1
  have habs_σ : |σ| = 1 := by
    have hsq : σ ^ 2 = 1 := by linear_combination hσ_sq
    nlinarith [sq_abs σ, abs_nonneg σ]
  have hrot : EuclideanGeometry.rot90 (B - A) = σ • (dist A C • e₁ + dist B C • e₂) := by
    rw [B_sub_A_eq_legBasis h_a h_b, EuclideanGeometry.rot90_add,
      EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_smul]
    have hrot_e₂ : EuclideanGeometry.rot90 e₂ = (-σ) • e₁ := by
      rw [he₂_eq, EuclideanGeometry.rot90_smul]
      dsimp only [r₁]
      rw [EuclideanGeometry.rot90_rot90]
      module
    have hr₁ : r₁ = σ • e₂ := by
      rw [he₂_eq, smul_smul, hσ_sq, one_smul]
    change dist B C • r₁ + (-dist A C) • EuclideanGeometry.rot90 e₂ = _
    rw [hrot_e₂, hr₁]
    module
  have hnorm_vec : ‖dist A C • e₁ + dist B C • e₂‖ = dist A B := by
    have h1 := congrArg norm hrot
    rw [EuclideanGeometry.norm_rot90, norm_smul, Real.norm_eq_abs, habs_σ, one_mul,
      ← dist_eq_norm, dist_comm] at h1
    exact h1.symm
  have hfact : ((dist A B)⁻¹ * dist A C) • e₁ + ((dist A B)⁻¹ * dist B C) • e₂ =
      (dist A B)⁻¹ • (dist A C • e₁ + dist B C • e₂) := by module
  rw [hfact, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hnorm_vec,
    inv_mul_cancel₀ hc.ne']

private lemma inner_hypNormal_B_sub_A_eq_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    ⟪((dist A B)⁻¹ * dist A C) • legUnitX B C +
      ((dist A B)⁻¹ * dist B C) • legUnitY A C, B - A⟫_ℝ = 0 := by
  rw [B_sub_A_eq_legBasis h_a h_b, inner_legBasis_comb h_right h_a h_b]
  ring

private lemma inner_B_sub_A_G_sub_C_eq_zero (A B C : EuclideanSpace ℝ (Fin 2)) :
    ⟪B - A, pointG A B C - C⟫_ℝ = 0 := by
  have h0 : ⟪C - pointG A B C, B - A⟫_ℝ = 0 := inner_C_sub_G_B_sub_A_eq_zero A B C
  have hneg : pointG A B C - C = -(C - pointG A B C) := by abel
  rw [hneg, inner_neg_right, real_inner_comm, h0, neg_zero]

/-! ### Coordinate Characterizations of All Nine Regions -/

/-- Coordinate membership in `semicircleC A B C` (Figure 9). -/
theorem mem_semicircleC_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ semicircleC A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p +
          legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        dist A C * legCoordX B C p + dist B C * legCoordY A C p ≤ dist B C * dist A C := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set u := ((dist A B)⁻¹ * dist A C) • legUnitX B C + ((dist A B)⁻¹ * dist B C) • legUnitY A C
  have hu_norm : ‖u‖ = 1 := norm_hypNormal_eq_one h_right h_a h_b
  have hu_eq : unitOutward A B C = u := by
    refine unitOutward_eq_of_spec (not_collinear_ABC h_right h_a h_b) hu_norm ?_ ?_
    · exact inner_hypNormal_B_sub_A_eq_zero h_right h_a h_b
    · dsimp only [u]
      rw [inner_linComb_legCoord h_right h_a h_b _ _ C A,
        legCoordX_C, legCoordX_A h_right h_b, legCoordY_C, legCoordY_A h_b]
      have hneg : -((dist A B)⁻¹ * dist B C * dist A C) < 0 := neg_lt_zero.mpr (by positivity)
      calc
        (dist A B)⁻¹ * dist A C * (0 - 0) + (dist A B)⁻¹ * dist B C * (0 - dist A C)
            = -((dist A B)⁻¹ * dist B C * dist A C) := by ring
        _ < 0 := hneg
  rw [semicircleC_def, mem_semicircle_iff, hu_eq,
    unitDir_dirAngle_of_norm_eq_one (by simpa using hu_norm),
    ← Metric.mem_closedBall, mem_closedBall_pointD_iff h_right h_a h_b p,
    inner_neg_left]
  dsimp only [u]
  rw [inner_linComb_legCoord h_right h_a h_b _ _ p (pointD A B),
    legCoordX_pointD h_right h_a h_b, legCoordY_pointD h_right h_a h_b]
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨hd, ?_⟩
    have hi' : 0 ≤ (dist A B)⁻¹ * (dist B C * dist A C -
          (dist A C * legCoordX B C p + dist B C * legCoordY A C p)) := by
      calc
        0 ≤ -((dist A B)⁻¹ * dist A C * (legCoordX B C p - dist B C / 2) +
              (dist A B)⁻¹ * dist B C * (legCoordY A C p - dist A C / 2)) := hi
        _ = (dist A B)⁻¹ * (dist B C * dist A C -
              (dist A C * legCoordX B C p + dist B C * legCoordY A C p)) := by ring
    have hsub_nn := nonneg_of_mul_nonneg_right hi' (inv_pos.mpr hc)
    linarith
  · rintro ⟨hd, hl⟩
    refine ⟨hd, ?_⟩
    have hmul := mul_nonneg (inv_nonneg.mpr hc.le) (sub_nonneg.mpr hl)
    calc
      0 ≤ (dist A B)⁻¹ * (dist B C * dist A C -
            (dist A C * legCoordX B C p + dist B C * legCoordY A C p)) := hmul
      _ = -((dist A B)⁻¹ * dist A C * (legCoordX B C p - dist B C / 2) +
            (dist A B)⁻¹ * dist B C * (legCoordY A C p - dist A C / 2)) := by ring

/-- Coordinate membership in `semicircleB A B C` (Figure 10). -/
theorem mem_semicircleB_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ semicircleB A B C ↔
      legCoordX B C p ^ 2 + legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        0 ≤ legCoordX B C p := by
  have hu_eq : unitOutward A C B = (-1 : ℝ) • legUnitX B C + (0 : ℝ) • legUnitY A C := by
    refine unitOutward_eq_of_spec (not_collinear_perm_ACB (not_collinear_ABC h_right h_a h_b))
      (norm_linComb_unit h_right h_a h_b (by norm_num)) ?_ ?_
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ C A,
        legCoordX_C, legCoordX_A h_right h_b, legCoordY_C, legCoordY_A h_b]
      ring
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ B A,
        legCoordX_B h_a, legCoordX_A h_right h_b, legCoordY_B h_right h_a, legCoordY_A h_b]
      linarith
  have hu_norm : ‖-unitOutward A C B‖ = 1 := by
    rw [norm_neg]
    exact norm_unitOutward (not_collinear_perm_ACB (not_collinear_ABC h_right h_a h_b))
  rw [semicircleB_def, mem_semicircle_iff, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b,
    inner_neg_left, hu_eq, inner_linComb_legCoord h_right h_a h_b _ _ p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b]
  constructor
  · rintro ⟨hd, hi⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd, hx⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinate membership in `semicircleA A B C` (Figure 10). -/
theorem mem_semicircleA_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ semicircleA A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p + legCoordY A C p ^ 2 ≤ 0 ∧
        0 ≤ legCoordY A C p := by
  have hu_eq : unitOutward B C A = (0 : ℝ) • legUnitX B C + (-1 : ℝ) • legUnitY A C := by
    refine unitOutward_eq_of_spec (not_collinear_perm_BCA (not_collinear_ABC h_right h_a h_b))
      (norm_linComb_unit h_right h_a h_b (by norm_num)) ?_ ?_
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ C B,
        legCoordX_C, legCoordX_B h_a, legCoordY_C, legCoordY_B h_right h_a]
      ring
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ A B,
        legCoordX_A h_right h_b, legCoordX_B h_a, legCoordY_A h_b, legCoordY_B h_right h_a]
      linarith
  have hu_norm : ‖-unitOutward B C A‖ = 1 := by
    rw [norm_neg]
    exact norm_unitOutward (not_collinear_perm_BCA (not_collinear_ABC h_right h_a h_b))
  rw [semicircleA_def, mem_semicircle_iff, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a,
    inner_neg_left, hu_eq, inner_linComb_legCoord h_right h_a h_b _ _ p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a]
  constructor
  · rintro ⟨hd, hi⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd, hy⟩; exact ⟨by linarith, by linarith⟩

/-- Coordinate membership in `regionA A B C` (Figure 3). -/
theorem mem_regionA_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionA A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p +
          legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        legCoordX B C p ≤ 0 := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  have hu_eq : unitOutward A C B = (-1 : ℝ) • legUnitX B C + (0 : ℝ) • legUnitY A C := by
    refine unitOutward_eq_of_spec (not_collinear_perm_ACB (not_collinear_ABC h_right h_a h_b))
      (norm_linComb_unit h_right h_a h_b (by norm_num)) ?_ ?_
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ C A,
        legCoordX_C, legCoordX_A h_right h_b, legCoordY_C, legCoordY_A h_b]
      ring
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ B A,
        legCoordX_B h_a, legCoordX_A h_right h_b, legCoordY_B h_right h_a, legCoordY_A h_b]
      linarith
  have hu_norm : ‖unitOutward A C B‖ = 1 :=
    norm_unitOutward (not_collinear_perm_ACB (not_collinear_ABC h_right h_a h_b))
  have hcos : Real.cos (∠ C (pointD A B) A / 2) = dist B C / dist A B := by
    rw [angle_C_D_A_eq_pi_sub_two_theta h_right h_a h_b,
      show (π - 2 * theta A B C) / 2 = π / 2 - theta A B C by ring,
      Real.cos_pi_div_two_sub, sin_theta_eq h_right h_a]
  rw [regionA_def, mem_circularSegment_iff, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← Metric.mem_closedBall, mem_closedBall_pointD_iff h_right h_a h_b p,
    hcos, hu_eq, inner_linComb_legCoord h_right h_a h_b _ _ p (pointD A B),
    legCoordX_pointD h_right h_a h_b, legCoordY_pointD h_right h_a h_b]
  have hrhs : dist A B / 2 * (dist B C / dist A B) = dist B C / 2 := by
    field_simp [hc.ne']
  rw [hrhs]
  constructor
  · rintro ⟨hd, hi⟩; exact ⟨hd, by linarith⟩
  · rintro ⟨hd, hx⟩; exact ⟨hd, by linarith⟩

/-- Coordinate membership in `regionB A B C` (Figure 4). -/
theorem mem_regionB_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionB A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p +
          legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        legCoordY A C p ≤ 0 := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  have hu_eq : unitOutward B C A = (0 : ℝ) • legUnitX B C + (-1 : ℝ) • legUnitY A C := by
    refine unitOutward_eq_of_spec (not_collinear_perm_BCA (not_collinear_ABC h_right h_a h_b))
      (norm_linComb_unit h_right h_a h_b (by norm_num)) ?_ ?_
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ C B,
        legCoordX_C, legCoordX_B h_a, legCoordY_C, legCoordY_B h_right h_a]
      ring
    · rw [inner_linComb_legCoord h_right h_a h_b _ _ A B,
        legCoordX_A h_right h_b, legCoordX_B h_a, legCoordY_A h_b, legCoordY_B h_right h_a]
      linarith
  have hu_norm : ‖unitOutward B C A‖ = 1 :=
    norm_unitOutward (not_collinear_perm_BCA (not_collinear_ABC h_right h_a h_b))
  have hcos : Real.cos (∠ C (pointD A B) B / 2) = dist A C / dist A B := by
    rw [angle_C_D_B_eq_two_theta h_right h_a h_b,
      show 2 * theta A B C / 2 = theta A B C by ring, cos_theta_eq h_right]
  rw [regionB_def, mem_circularSegment_iff, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← Metric.mem_closedBall, mem_closedBall_pointD_iff h_right h_a h_b p,
    hcos, hu_eq, inner_linComb_legCoord h_right h_a h_b _ _ p (pointD A B),
    legCoordX_pointD h_right h_a h_b, legCoordY_pointD h_right h_a h_b]
  have hrhs : dist A B / 2 * (dist A C / dist A B) = dist A C / 2 := by
    field_simp [hc.ne']
  rw [hrhs]
  constructor
  · rintro ⟨hd, hi⟩; exact ⟨hd, by linarith⟩
  · rintro ⟨hd, hy⟩; exact ⟨hd, by linarith⟩

/-- Coordinate membership in `regionC A B C` (Figure 5). -/
theorem mem_regionC_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionC A B C ↔
      legCoordX B C p ^ 2 + legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        dist B C * dist A C ≤ dist A C * legCoordX B C p + dist B C * legCoordY A C p := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set u := ((dist A B)⁻¹ * dist A C) • legUnitX B C + ((dist A B)⁻¹ * dist B C) • legUnitY A C
  have hu_norm : ‖u‖ = 1 := norm_hypNormal_eq_one h_right h_a h_b
  have hu_eq : unitOutward A (pointG A B C) C = u := by
    refine unitOutward_eq_of_spec (not_collinear_AGC h_right h_a h_b) hu_norm ?_ ?_
    · set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
      have hGA : pointG A B C - A = t • (B - A) := by
        rw [pointG_def, AffineMap.lineMap_apply]
        change (t • (B - A) + A) - A = t • (B - A)
        abel
      dsimp only [u]
      rw [hGA, real_inner_smul_right, inner_hypNormal_B_sub_A_eq_zero h_right h_a h_b, mul_zero]
    · dsimp only [u]
      rw [inner_linComb_legCoord h_right h_a h_b _ _ C A,
        legCoordX_C, legCoordX_A h_right h_b, legCoordY_C, legCoordY_A h_b]
      have hneg : -((dist A B)⁻¹ * dist B C * dist A C) < 0 := neg_lt_zero.mpr (by positivity)
      linarith
  have hcos : Real.cos (∠ A (pointE A C) (pointG A B C) / 2) = dist B C / dist A B := by
    rw [angle_A_E_G_eq_pi_sub_two_theta h_right h_a h_b,
      show (π - 2 * theta A B C) / 2 = π / 2 - theta A B C by ring,
      Real.cos_pi_div_two_sub, sin_theta_eq h_right h_a]
  rw [regionC_def, mem_circularSegment_iff, hu_eq, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b, hcos]
  dsimp only [u]
  rw [inner_linComb_legCoord h_right h_a h_b _ _ p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b]
  have hshift : (dist A B)⁻¹ * (dist B C * dist A C) - dist A C / 2 * (dist B C / dist A B) =
      (dist A B)⁻¹ * (dist A C * legCoordX B C p + dist B C * legCoordY A C p) -
        ((dist A B)⁻¹ * dist A C * (legCoordX B C p - 0) +
          (dist A B)⁻¹ * dist B C * (legCoordY A C p - dist A C / 2)) := by ring
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨by linarith, ?_⟩
    have hi' : (dist A B)⁻¹ * (dist B C * dist A C) ≤
        (dist A B)⁻¹ * (dist A C * legCoordX B C p + dist B C * legCoordY A C p) := by
      linarith
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mp hi'
  · rintro ⟨hd, hl⟩
    refine ⟨by linarith, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)
    linarith

/-- Coordinate membership in `regionD A B C` (Figure 6). -/
theorem mem_regionD_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionD A B C ↔
      legCoordX B C p ^ 2 + legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
        dist A C * legCoordY A C p ≤ dist B C * legCoordX B C p := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set u := ((dist A B)⁻¹ * dist B C) • legUnitX B C + (-((dist A B)⁻¹ * dist A C)) • legUnitY A C
  have hu_eq_BA : u = (dist A B)⁻¹ • (B - A) := by
    dsimp only [u]
    rw [B_sub_A_eq_legBasis h_a h_b]
    module
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq_BA, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      ← dist_eq_norm, dist_comm B A, inv_mul_cancel₀ hc.ne']
  have hu_eq : unitOutward C (pointG A B C) A = u := by
    refine unitOutward_eq_of_spec (not_collinear_CGA h_right h_a h_b) hu_norm ?_ ?_
    · rw [hu_eq_BA, real_inner_smul_left, inner_B_sub_A_G_sub_C_eq_zero, mul_zero]
    · dsimp only [u]
      rw [inner_linComb_legCoord h_right h_a h_b _ _ A C,
        legCoordX_A h_right h_b, legCoordX_C, legCoordY_A h_b, legCoordY_C]
      have hneg : -((dist A B)⁻¹ * dist A C ^ 2) < 0 := neg_lt_zero.mpr (by positivity)
      linarith
  have hcos : Real.cos (∠ C (pointE A C) (pointG A B C) / 2) = dist A C / dist A B := by
    rw [angle_C_E_G_eq_two_theta h_right h_a h_b,
      show 2 * theta A B C / 2 = theta A B C by ring, cos_theta_eq h_right]
  rw [regionD_def, mem_circularSegment_iff, hu_eq, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b, hcos]
  dsimp only [u]
  rw [inner_linComb_legCoord h_right h_a h_b _ _ p (pointE A C),
    legCoordX_pointE h_right h_b, legCoordY_pointE h_b]
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨by linarith, ?_⟩
    have hi' : (dist A B)⁻¹ * (dist A C * legCoordY A C p) ≤
        (dist A B)⁻¹ * (dist B C * legCoordX B C p) := by
      have h1 : dist A C / 2 * (dist A C / dist A B) ≤
          (dist A B)⁻¹ * dist B C * (legCoordX B C p - 0) +
            -((dist A B)⁻¹ * dist A C) * (legCoordY A C p - dist A C / 2) := hi
      linarith [show dist A C / 2 * (dist A C / dist A B) =
        (dist A B)⁻¹ * (dist A C * (dist A C / 2)) by ring]
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mp hi'
  · rintro ⟨hd, hl⟩
    refine ⟨by linarith, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)
    have h1 : dist A C / 2 * (dist A C / dist A B) =
        (dist A B)⁻¹ * (dist A C * (dist A C / 2)) := by ring
    linarith

/-- Coordinate membership in `regionE A B C` (Figure 7). -/
theorem mem_regionE_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionE A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p + legCoordY A C p ^ 2 ≤ 0 ∧
        dist B C * legCoordX B C p ≤ dist A C * legCoordY A C p := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set u := (-((dist A B)⁻¹ * dist B C)) • legUnitX B C + ((dist A B)⁻¹ * dist A C) • legUnitY A C
  have hu_eq_BA : u = -((dist A B)⁻¹ • (B - A)) := by
    dsimp only [u]
    rw [B_sub_A_eq_legBasis h_a h_b]
    module
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq_BA, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      ← dist_eq_norm, dist_comm B A, inv_mul_cancel₀ hc.ne']
  have hu_eq : unitOutward C (pointG A B C) B = u := by
    refine unitOutward_eq_of_spec (not_collinear_CGB h_right h_a h_b) hu_norm ?_ ?_
    · rw [hu_eq_BA, inner_neg_left, real_inner_smul_left, inner_B_sub_A_G_sub_C_eq_zero,
        mul_zero, neg_zero]
    · dsimp only [u]
      rw [inner_linComb_legCoord h_right h_a h_b _ _ B C,
        legCoordX_B h_a, legCoordX_C, legCoordY_B h_right h_a, legCoordY_C]
      have hneg : -((dist A B)⁻¹ * dist B C ^ 2) < 0 := neg_lt_zero.mpr (by positivity)
      linarith
  have hcos : Real.cos (∠ C (pointF B C) (pointG A B C) / 2) = dist B C / dist A B := by
    rw [angle_C_F_G_eq_pi_sub_two_theta h_right h_a h_b,
      show (π - 2 * theta A B C) / 2 = π / 2 - theta A B C by ring,
      Real.cos_pi_div_two_sub, sin_theta_eq h_right h_a]
  rw [regionE_def, mem_circularSegment_iff, hu_eq, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a, hcos]
  dsimp only [u]
  rw [inner_linComb_legCoord h_right h_a h_b _ _ p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a]
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨by linarith, ?_⟩
    have hi' : (dist A B)⁻¹ * (dist B C * legCoordX B C p) ≤
        (dist A B)⁻¹ * (dist A C * legCoordY A C p) := by
      have h1 : dist B C / 2 * (dist B C / dist A B) ≤
          -((dist A B)⁻¹ * dist B C) * (legCoordX B C p - dist B C / 2) +
            (dist A B)⁻¹ * dist A C * (legCoordY A C p - 0) := hi
      linarith [show dist B C / 2 * (dist B C / dist A B) =
        (dist A B)⁻¹ * (dist B C * (dist B C / 2)) by ring]
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mp hi'
  · rintro ⟨hd, hl⟩
    refine ⟨by linarith, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)
    have h1 : dist B C / 2 * (dist B C / dist A B) =
        (dist A B)⁻¹ * (dist B C * (dist B C / 2)) := by ring
    linarith

/-- Coordinate membership in `regionF A B C` (Figure 8). -/
theorem mem_regionF_iff {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ regionF A B C ↔
      legCoordX B C p ^ 2 - dist B C * legCoordX B C p + legCoordY A C p ^ 2 ≤ 0 ∧
        dist B C * dist A C ≤ dist A C * legCoordX B C p + dist B C * legCoordY A C p := by
  have hc : 0 < dist A B := dist_A_B_pos h_right h_a
  set u := ((dist A B)⁻¹ * dist A C) • legUnitX B C + ((dist A B)⁻¹ * dist B C) • legUnitY A C
  have hu_norm : ‖u‖ = 1 := norm_hypNormal_eq_one h_right h_a h_b
  have hu_eq : unitOutward B (pointG A B C) C = u := by
    refine unitOutward_eq_of_spec (not_collinear_BGC h_right h_a h_b) hu_norm ?_ ?_
    · set t := ⟪C -ᵥ A, B -ᵥ A⟫_ℝ / ⟪B -ᵥ A, B -ᵥ A⟫_ℝ
      have hGB : pointG A B C - B = (t - 1) • (B - A) := by
        rw [pointG_def, AffineMap.lineMap_apply]
        change (t • (B - A) + A) - B = (t - 1) • (B - A)
        module
      dsimp only [u]
      rw [hGB, real_inner_smul_right, inner_hypNormal_B_sub_A_eq_zero h_right h_a h_b, mul_zero]
    · dsimp only [u]
      rw [inner_linComb_legCoord h_right h_a h_b _ _ C B,
        legCoordX_C, legCoordX_B h_a, legCoordY_C, legCoordY_B h_right h_a]
      have hneg : -((dist A B)⁻¹ * dist A C * dist B C) < 0 := neg_lt_zero.mpr (by positivity)
      linarith
  have hcos : Real.cos (∠ B (pointF B C) (pointG A B C) / 2) = dist A C / dist A B := by
    rw [angle_B_F_G_eq_two_theta h_right h_a h_b,
      show 2 * theta A B C / 2 = theta A B C by ring, cos_theta_eq h_right]
  rw [regionF_def, mem_circularSegment_iff, hu_eq, unitDir_dirAngle_of_norm_eq_one hu_norm,
    ← sq_le_sq₀ dist_nonneg (by positivity),
    dist_sq_eq_legCoord h_right h_a h_b p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a, hcos]
  dsimp only [u]
  rw [inner_linComb_legCoord h_right h_a h_b _ _ p (pointF B C),
    legCoordX_pointF h_a, legCoordY_pointF h_right h_a]
  constructor
  · rintro ⟨hd, hi⟩
    refine ⟨by linarith, ?_⟩
    have hi' : (dist A B)⁻¹ * (dist B C * dist A C) ≤
        (dist A B)⁻¹ * (dist A C * legCoordX B C p + dist B C * legCoordY A C p) := by
      have h1 : dist B C / 2 * (dist A C / dist A B) =
          (dist A B)⁻¹ * dist A C * (dist B C / 2) := by ring
      linarith
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc)).mp hi'
  · rintro ⟨hd, hl⟩
    refine ⟨by linarith, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)
    have h1 : dist B C / 2 * (dist A C / dist A B) =
        (dist A B)⁻¹ * dist A C * (dist B C / 2) := by ring
    linarith

end Papers.arxiv_2507_02896
