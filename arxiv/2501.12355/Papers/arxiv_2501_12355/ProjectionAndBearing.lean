
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacheng Shi, Daniel Zelazo, "Extending the
   Leader-First Follower Structure for Bearing-only Formation Control on Directed Graphs",
   arXiv:2501.12355, https://arxiv.org/abs/2501.12355, DOI:
   https://doi.org/10.1109/TCNS.2025.3626655. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Orthogonal Bearing Projections, Spectral Bounds, and Directed Formation Topologies

This module establishes the Euclidean geometry, matrix positivity, spectral monotonicity, and
graph-theoretic foundations for bearing-only formation control (BOFC) on directed graphs.

1. **Unit, bearing, and orthogonal projection operators**:
   normalization `unitVec`, relative bearing `bearingVec`, rank-one complementary projection
   matrix `projMatrix` ($P_x = I_d - \hat x \hat x^T$ for $x \neq 0$, with $P_0 = I_d$), and the
   associated linear operator `projOp`, together with idempotence, positive semidefiniteness,
   kernel characterizations, Rayleigh identity, and smoothness away from the origin.
2. **Non-parallel projections and Weyl spectral monotonicity**:
   non-parallelism `AreNonParallel` (equivalently non-collinearity with `0` or linear
   independence), positive definiteness of sums of non-parallel projection matrices and their
   positive weighted sums, the minimum eigenvalue `minEigenvalue`, its Rayleigh coercivity,
   positivity characterization of `PosDef`, Weyl lower-bound monotonicity under positive
   semidefinite additions, continuity, and uniform positivity on compact sets.
3. **Bearing formations, incidence/rigidity matrices, LFF and OLFF digraphs**:
   well-defined configurations `IsWellDefinedConfig`, bearing vectors `BearingVector`, bearing
   function `bearingFunction`, realizability `IsRealizable`, agent-wise and aggregated BOFC fields
   `bofcAgentVel`, `directedBofcField`, and `undirectedBofcField`, incidence matrix
   `incidenceMatrix`, out-incidence matrix `outIncidenceMatrix`, bearing rigidity matrix
   `bearingRigidityMatrix`, and leader-first follower (`IsLFFGraph`) and ordered leader-first
   follower (`IsOrderedLFFGraph`) digraphs with acyclicity and out-neighborhood properties.

## Main declarations

- `Papers.arxiv_2501_12355.unitVec`, `bearingVec`, `projMatrix`, `projOp`
- `Papers.arxiv_2501_12355.AreNonParallel`, `posDef_projMatrix_add_of_areNonParallel`,
  `posDef_sum_projMatrix_of_exists_areNonParallel`
- `Papers.arxiv_2501_12355.minEigenvalue`, `minEigenvalue_mul_norm_sq_le`,
  `minEigenvalue_pos_iff_posDef`, `minEigenvalue_le_add_of_posSemidef`,
  `continuous_minEigenvalue`, `exists_minEigenvalue_pos_of_posDef`
- `Papers.arxiv_2501_12355.IsWellDefinedConfig`, `BearingVector`, `bearingFunction`,
  `IsRealizable`, `bofcAgentVel`, `directedBofcField`, `undirectedBofcField`, `incidenceMatrix`,
  `outIncidenceMatrix`, `bearingRigidityMatrix`
- `Papers.arxiv_2501_12355.IsLFFGraph`, `IsOrderedLFFGraph`, `IsLFFGraph.isOrderedLFFGraph`,
  `IsOrderedLFFGraph.isAcyclic`

## Source correspondence

- `tex/preliminary.tex`, `tex/one-to-many.tex`, and `tex/extended-LFF.tex`
  (`arXiv:2501.12355v3`, Sections 2 and 3):
  - Eq. (3) (`tex/preliminary.tex:18`) and Definition 1 (`tex/preliminary.tex:25-27`):
    `bearingVec`, `bearingFunction`, `IsRealizable`.
  - Eqs. (4)–(6) (`tex/preliminary.tex:43-53`): `projMatrix`, `projOp`,
    `incidenceMatrix`, `bearingRigidityMatrix`, `undirectedBofcField`.
  - Eq. (9) (`tex/preliminary.tex:84`): `outIncidenceMatrix`, `bofcAgentVel`, `directedBofcField`.
  - Definition 2 (`tex/preliminary.tex:91-99`): `IsLFFGraph`.
  - Lemma 5 (`tex/one-to-many.tex:276-278`): `posDef_projMatrix_add_of_areNonParallel`,
    `isUnit_projMatrix_add_of_areNonParallel`, `posDef_sum_projMatrix_of_exists_areNonParallel`.
  - Definition 4 (`tex/extended-LFF.tex:14-24`): `IsOrderedLFFGraph`,
    `IsLFFGraph.isOrderedLFFGraph`, `IsOrderedLFFGraph.isAcyclic`.
-/

public section

namespace Papers.arxiv_2501_12355

open scoped InnerProductSpace RealInnerProductSpace Matrix

section UnitAndBearing

variable {d : ℕ}

/-- Normalize a vector in Euclidean space to unit length (`0` maps to `0`). -/
@[expose]
noncomputable def unitVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `unitVec`. -/
lemma unitVec_def (x : EuclideanSpace ℝ (Fin d)) : unitVec x = ‖x‖⁻¹ • x := rfl

@[simp]
theorem unitVec_zero : unitVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [unitVec_def]

@[simp]
theorem unitVec_eq_zero_iff {x : EuclideanSpace ℝ (Fin d)} : unitVec x = 0 ↔ x = 0 := by
  rw [unitVec_def, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_self]

theorem norm_unitVec {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem norm_unitVec_le (x : EuclideanSpace ℝ (Fin d)) : ‖unitVec x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [norm_unitVec hx]

theorem unitVec_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : unitVec x ≠ 0 := by
  simpa [unitVec_eq_zero_iff] using hx

@[simp]
theorem unitVec_neg (x : EuclideanSpace ℝ (Fin d)) : unitVec (-x) = -unitVec x := by
  simp [unitVec_def, norm_neg, smul_neg]

theorem unitVec_smul_pos {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    unitVec (c • x) = unitVec x := by
  rw [unitVec_def, unitVec_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

@[simp]
theorem unitVec_unitVec (x : EuclideanSpace ℝ (Fin d)) : unitVec (unitVec x) = unitVec x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [unitVec_def, norm_unitVec hx, inv_one, one_smul]

theorem smul_norm_unitVec (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ • unitVec x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [unitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem inner_unitVec_self {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ⟪unitVec x, unitVec x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitVec hx, one_pow]

/-- Unit bearing vector pointing from `x` to `y` (`0` when `x = y`). -/
@[expose] noncomputable def bearingVec {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  unitVec (y - x)

/-- Definitional unfolding of `bearingVec`. -/
lemma bearingVec_def (x y : EuclideanSpace ℝ (Fin d)) : bearingVec x y = unitVec (y - x) := rfl

@[simp]
theorem bearingVec_self (x : EuclideanSpace ℝ (Fin d)) : bearingVec x x = 0 := by
  simp [bearingVec_def]

theorem norm_bearingVec {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ‖bearingVec x y‖ = 1 :=
  norm_unitVec (sub_ne_zero.mpr hxy.symm)

theorem bearingVec_ne_zero {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    bearingVec x y ≠ 0 :=
  unitVec_ne_zero (sub_ne_zero.mpr hxy.symm)

theorem bearingVec_symm (x y : EuclideanSpace ℝ (Fin d)) : bearingVec y x = -bearingVec x y := by
  rw [bearingVec_def, bearingVec_def, ← neg_sub y x, unitVec_neg]

theorem sub_eq_dist_smul_bearingVec (x y : EuclideanSpace ℝ (Fin d)) :
    y - x = dist x y • bearingVec x y := by
  rw [bearingVec_def, dist_comm, dist_eq_norm, smul_norm_unitVec]

theorem bearingVec_eq_bearingVec_of_pos_smul {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 < c) (h : y₁ - x₁ = c • (y₂ - x₂)) : bearingVec x₁ y₁ = bearingVec x₂ y₂ := by
  rw [bearingVec_def, bearingVec_def, h, unitVec_smul_pos hc]

theorem contDiffAt_unitVec {n : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContDiffAt ℝ n (unitVec (d := d)) x := by
  have hnorm : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hinv : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hx)
  exact hinv.smul contDiffAt_id

theorem continuousAt_unitVec {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContinuousAt (unitVec (d := d)) x :=
  (contDiffAt_unitVec (n := 0) hx).continuousAt

end UnitAndBearing

section ProjectionMatrix

variable {d : ℕ}

/-- Orthogonal projection matrix onto `x^\perp` (`1 - \hat x \hat x^T`, equal to `1` at `0`). -/
@[expose]
noncomputable def projMatrix {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec (unitVec x).ofLp (unitVec x).ofLp

/-- Linear operator on Euclidean space induced by `projMatrix x`. -/
@[expose] noncomputable def projOp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (projMatrix x).toEuclideanLin

/-- Definitional unfolding of `projMatrix`. -/
lemma projMatrix_def (x : EuclideanSpace ℝ (Fin d)) :
    projMatrix x = 1 - Matrix.vecMulVec (unitVec x).ofLp (unitVec x).ofLp := rfl

/-- Definitional unfolding of `projOp`. -/
lemma projOp_def (x : EuclideanSpace ℝ (Fin d)) : projOp x = (projMatrix x).toEuclideanLin := rfl

@[simp]
theorem projMatrix_zero : projMatrix (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [projMatrix_def]

@[simp]
theorem projMatrix_neg (x : EuclideanSpace ℝ (Fin d)) : projMatrix (-x) = projMatrix x := by
  simp [projMatrix_def, Matrix.vecMulVec_neg]

theorem projMatrix_smul_pos {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    projMatrix (c • x) = projMatrix x := by
  simp [projMatrix_def, unitVec_smul_pos hc]

@[simp]
theorem projMatrix_unitVec (x : EuclideanSpace ℝ (Fin d)) :
    projMatrix (unitVec x) = projMatrix x := by
  simp [projMatrix_def]

theorem projMatrix_isSymm (x : EuclideanSpace ℝ (Fin d)) : (projMatrix x).IsSymm := by
  rw [projMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_vecMulVec]

theorem projMatrix_isHermitian (x : EuclideanSpace ℝ (Fin d)) : (projMatrix x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (projMatrix_isSymm x)

theorem projMatrix_mulVec (x v : EuclideanSpace ℝ (Fin d)) :
    projMatrix x *ᵥ v.ofLp = (v - ⟪unitVec x, v⟫_ℝ • unitVec x).ofLp := by
  have hdot : (unitVec x).ofLp ⬝ᵥ v.ofLp = ⟪unitVec x, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [projMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hdot]
  simp only [op_smul_eq_smul]
  rfl

@[simp]
theorem projOp_apply (x v : EuclideanSpace ℝ (Fin d)) :
    projOp x v = v - ⟪unitVec x, v⟫_ℝ • unitVec x := by
  apply WithLp.ofLp_injective 2
  rw [projOp_def, Matrix.ofLp_toLpLin]
  exact projMatrix_mulVec x v

theorem projMatrix_posSemidef (x : EuclideanSpace ℝ (Fin d)) : (projMatrix x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (projMatrix_isHermitian x) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hv : star v ⬝ᵥ (projMatrix x *ᵥ v) = ‖w‖ ^ 2 - ⟪unitVec x, w⟫_ℝ ^ 2 := by
    have hw : projMatrix x *ᵥ w.ofLp = (w - ⟪unitVec x, w⟫_ℝ • unitVec x).ofLp :=
      projMatrix_mulVec x w
    change w.ofLp ⬝ᵥ (projMatrix x *ᵥ w.ofLp) = ‖w‖ ^ 2 - ⟪unitVec x, w⟫_ℝ ^ 2
    rw [hw, dotProduct_comm, ← star_trivial w.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm w (unitVec x)]
    ring
  rw [hv, sub_nonneg]
  have hcs : |⟪unitVec x, w⟫_ℝ| ≤ ‖unitVec x‖ * ‖w‖ := abs_real_inner_le_norm _ _
  have hunit : ‖unitVec x‖ * ‖w‖ ≤ 1 * ‖w‖ :=
    mul_le_mul_of_nonneg_right (norm_unitVec_le x) (norm_nonneg w)
  have habs : |⟪unitVec x, w⟫_ℝ| ≤ ‖w‖ := hcs.trans (by simpa using hunit)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

@[simp]
theorem projMatrix_mul_projMatrix (x : EuclideanSpace ℝ (Fin d)) :
    projMatrix x * projMatrix x = projMatrix x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hdot : (unitVec x).ofLp ⬝ᵥ (unitVec x).ofLp = 0 + 1 := by
      have h : (unitVec x).ofLp ⬝ᵥ (unitVec x).ofLp = ⟪unitVec x, unitVec x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [h, inner_unitVec_self hx, zero_add]
    simpa [projMatrix_def] using TauCeti.one_sub_vecMulVec_mul_self (0 : ℝ) hdot

@[simp]
theorem projMatrix_mulVec_self (x : EuclideanSpace ℝ (Fin d)) : projMatrix x *ᵥ x.ofLp = 0 := by
  rw [projMatrix_mulVec]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hinner : ⟪unitVec x, x⟫_ℝ = ‖x‖ := by
      nth_rw 2 [← smul_norm_unitVec x]
      rw [inner_smul_right, inner_unitVec_self hx, mul_one]
    rw [hinner, smul_norm_unitVec, sub_self, WithLp.ofLp_zero]

theorem projOp_self (x : EuclideanSpace ℝ (Fin d)) : projOp x x = 0 := by
  apply WithLp.ofLp_injective 2
  rw [projOp_def, Matrix.ofLp_toLpLin]
  change (Matrix.toLin' (projMatrix x)) x.ofLp = 0
  rw [Matrix.toLin'_apply, projMatrix_mulVec_self]

@[simp]
theorem projMatrix_mulVec_unitVec (x : EuclideanSpace ℝ (Fin d)) :
    projMatrix x *ᵥ (unitVec x).ofLp = 0 := by
  rw [← projMatrix_unitVec, projMatrix_mulVec_self]

theorem projOp_unitVec (x : EuclideanSpace ℝ (Fin d)) : projOp x (unitVec x) = 0 := by
  apply WithLp.ofLp_injective 2
  rw [projOp_def, Matrix.ofLp_toLpLin]
  change (Matrix.toLin' (projMatrix x)) (unitVec x).ofLp = 0
  rw [Matrix.toLin'_apply, projMatrix_mulVec_unitVec]

theorem projMatrix_mulVec_eq_zero_iff {x v : EuclideanSpace ℝ (Fin d)} :
    projMatrix x *ᵥ v.ofLp = 0 ↔ ∃ c : ℝ, v = c • x := by
  constructor
  · intro h
    rw [projMatrix_mulVec] at h
    have hv : v = ⟪unitVec x, v⟫_ℝ • unitVec x := sub_eq_zero.mp (WithLp.ofLp_injective 2 h)
    refine ⟨⟪unitVec x, v⟫_ℝ * ‖x‖⁻¹, ?_⟩
    calc v = ⟪unitVec x, v⟫_ℝ • unitVec x := hv
      _ = (⟪unitVec x, v⟫_ℝ * ‖x‖⁻¹) • x := by rw [unitVec_def, smul_smul]
  · rintro ⟨c, rfl⟩
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, projMatrix_mulVec_self, smul_zero]

theorem projOp_eq_zero_iff {x v : EuclideanSpace ℝ (Fin d)} :
    projOp x v = 0 ↔ ∃ c : ℝ, v = c • x := by
  rw [← projMatrix_mulVec_eq_zero_iff, projOp_def, ← WithLp.ofLp_eq_zero 2,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

theorem dotProduct_projMatrix_mulVec_eq_norm_sq (x v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ (projMatrix x *ᵥ v.ofLp) = ‖projOp x v‖ ^ 2 := by
  have hsym : projMatrix x = (projMatrix x)ᵀ := (projMatrix_isSymm x).eq.symm
  calc v.ofLp ⬝ᵥ (projMatrix x *ᵥ v.ofLp)
      = v.ofLp ⬝ᵥ ((projMatrix x * projMatrix x) *ᵥ v.ofLp) := by rw [projMatrix_mul_projMatrix]
    _ = v.ofLp ⬝ᵥ (projMatrix x *ᵥ (projMatrix x *ᵥ v.ofLp)) := by rw [Matrix.mulVec_mulVec]
    _ = (v.ofLp ᵥ* projMatrix x) ⬝ᵥ (projMatrix x *ᵥ v.ofLp) := by rw [Matrix.dotProduct_mulVec]
    _ = ((projMatrix x)ᵀ *ᵥ v.ofLp) ⬝ᵥ (projMatrix x *ᵥ v.ofLp) := by rw [Matrix.mulVec_transpose]
    _ = (projMatrix x *ᵥ v.ofLp) ⬝ᵥ (projMatrix x *ᵥ v.ofLp) := by rw [← hsym]
    _ = ‖projOp x v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rfl

theorem norm_projOp_le (x v : EuclideanSpace ℝ (Fin d)) : ‖projOp x v‖ ≤ ‖v‖ := by
  have hsq : ‖projOp x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← dotProduct_projMatrix_mulVec_eq_norm_sq, projMatrix_mulVec]
    have hinner : v.ofLp ⬝ᵥ (v - ⟪unitVec x, v⟫_ℝ • unitVec x).ofLp =
        ‖v‖ ^ 2 - ⟪unitVec x, v⟫_ℝ ^ 2 := by
      rw [dotProduct_comm, ← star_trivial v.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm v (unitVec x)]
      ring
    rw [hinner]
    linarith [sq_nonneg ⟪unitVec x, v⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

section Smoothness

open scoped Matrix.Norms.Elementwise

theorem contDiffAt_projMatrix {n : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContDiffAt ℝ n (projMatrix (d := d)) x := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  have hcomp : ∀ k : Fin d, ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ unitVec y k) x :=
    fun k ↦ (EuclideanSpace.proj k).contDiff.contDiffAt.comp x (contDiffAt_unitVec hx)
  change ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦
    (1 : Matrix (Fin d) (Fin d) ℝ) i j - unitVec y i * unitVec y j) x
  exact contDiffAt_const.sub ((hcomp i).mul (hcomp j))

end Smoothness

theorem continuousAt_projMatrix {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContinuousAt (projMatrix (d := d)) x := by
  let : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.normedSpace
  exact (contDiffAt_projMatrix (n := 0) hx).continuousAt

theorem contDiffAt_projOp {n : WithTop ℕ∞} {x v : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ projOp y v) x := by
  have hu := contDiffAt_unitVec (n := n) hx
  have hinner : ContDiffAt ℝ n (fun y ↦ ⟪unitVec y, v⟫_ℝ) x := hu.inner ℝ contDiffAt_const
  simpa [projOp_apply] using contDiffAt_const.sub (hinner.smul hu)

theorem continuousAt_projOp {x v : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContinuousAt (fun y ↦ projOp y v) x :=
  (contDiffAt_projOp (n := 0) hx).continuousAt

theorem continuousAt_projOp_prod {x v : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      projOp p.1 p.2) (x, v) := by
  have hu : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      unitVec p.1) (x, v) :=
    ContinuousAt.comp (g := unitVec (d := d)) (continuousAt_unitVec hx) continuousAt_fst
  have hinner : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪unitVec p.1, p.2⟫_ℝ) (x, v) :=
    hu.inner continuousAt_snd
  exact (continuousAt_snd.sub (hinner.smul hu)).congr
    (Filter.Eventually.of_forall fun p ↦ (projOp_apply p.1 p.2).symm)

end ProjectionMatrix

section NonParallelAndLemmaProj

variable {d : ℕ}

/-- Two vectors in Euclidean space are non-parallel if both are nonzero and neither is a scalar
multiple of the other. -/
@[expose] def AreNonParallel {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x

/-- Definitional unfolding of `AreNonParallel`. -/
lemma areNonParallel_def (x y : EuclideanSpace ℝ (Fin d)) :
    AreNonParallel x y = (x ≠ 0 ∧ y ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x) := rfl

/-- Characterization of `AreNonParallel`. -/
@[grind =]
theorem areNonParallel_iff {x y : EuclideanSpace ℝ (Fin d)} :
    AreNonParallel x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x := .rfl

theorem AreNonParallel.ne_zero_left {x y : EuclideanSpace ℝ (Fin d)} (h : AreNonParallel x y) :
    x ≠ 0 := h.1

theorem AreNonParallel.ne_zero_right {x y : EuclideanSpace ℝ (Fin d)} (h : AreNonParallel x y) :
    y ≠ 0 := h.2.1

theorem AreNonParallel.ne {x y : EuclideanSpace ℝ (Fin d)} (h : AreNonParallel x y) : x ≠ y := by
  intro heq
  exact h.2.2 1 (by simp [heq])

theorem AreNonParallel.symm {x y : EuclideanSpace ℝ (Fin d)} (h : AreNonParallel x y) :
    AreNonParallel y x := by
  refine ⟨h.2.1, h.1, fun c hxc ↦ ?_⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact h.1 (by simpa using hxc)
  exact h.2.2 c⁻¹ (by rw [hxc, inv_smul_smul₀ hc])

theorem areNonParallel_comm {x y : EuclideanSpace ℝ (Fin d)} :
    AreNonParallel x y ↔ AreNonParallel y x :=
  ⟨AreNonParallel.symm, AreNonParallel.symm⟩

theorem areNonParallel_iff_not_collinear {x y : EuclideanSpace ℝ (Fin d)} :
    AreNonParallel x y ↔ ¬ Collinear ℝ ({0, x, y} : Set (EuclideanSpace ℝ (Fin d))) := by
  constructor
  · intro h hcol
    rw [collinear_iff_of_mem (p₀ := (0 : EuclideanSpace ℝ (Fin d))) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rx, hrx⟩ := hv x (by simp)
    obtain ⟨ry, hry⟩ := hv y (by simp)
    simp only [vadd_eq_add, add_zero] at hrx hry
    have hrx0 : rx ≠ 0 := by
      rintro rfl
      exact h.1 (by simpa using hrx)
    exact h.2.2 (ry * rx⁻¹) (by rw [hry, hrx, smul_smul, mul_assoc, inv_mul_cancel₀ hrx0, mul_one])
  · intro hncol
    refine ⟨?_, ?_, fun c hyc ↦ ?_⟩
    · rintro rfl
      exact hncol (by simpa using collinear_pair ℝ (0 : EuclideanSpace ℝ (Fin d)) y)
    · rintro rfl
      have hs : ({0, x, 0} : Set (EuclideanSpace ℝ (Fin d))) = {0, x} := by ext z; simp; tauto
      rw [hs] at hncol
      exact hncol (collinear_pair ℝ 0 x)
    · apply hncol
      rw [collinear_iff_of_mem (p₀ := (0 : EuclideanSpace ℝ (Fin d))) (by simp)]
      refine ⟨x, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add, add_zero] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨c, hyc⟩

theorem areNonParallel_iff_linearIndependent {x y : EuclideanSpace ℝ (Fin d)} :
    AreNonParallel x y ↔ LinearIndependent ℝ ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    have hg' : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hy : y = (-(g 1)⁻¹ * g 0) • x := by
        have h' : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg'
        rw [← inv_smul_smul₀ h1 y, h', smul_neg, smul_smul, ← neg_smul, neg_mul]
      exact h.2.2 _ hy
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg'
      exact hg'.resolve_right h.1
    fin_cases i <;> assumption
  · intro hli
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hli ![1, 0] (by simp [Fin.sum_univ_two]) 0
      simp at this
    have hy0 : y ≠ 0 := by
      rintro rfl
      have := hli ![0, 1] (by simp [Fin.sum_univ_two]) 1
      simp at this
    refine ⟨hx0, hy0, fun c hyc ↦ ?_⟩
    have := hli ![c, -1] (by simp [Fin.sum_univ_two, hyc]) 1
    norm_num at this

theorem areNonParallel_sub_iff_not_collinear {p q r : EuclideanSpace ℝ (Fin d)} :
    AreNonParallel (q - p) (r - p) ↔
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [areNonParallel_iff_not_collinear]
  have hcol : Collinear ℝ ({0, q - p, r - p} : Set (EuclideanSpace ℝ (Fin d))) ↔
      Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [collinear_iff_of_mem (p₀ := (0 : EuclideanSpace ℝ (Fin d))) (by simp),
      collinear_iff_of_mem (p₀ := p) (by simp)]
    constructor <;> rintro ⟨v, hv⟩ <;> refine ⟨v, fun z hz ↦ ?_⟩
    · obtain ⟨tq, htq⟩ := hv (q - p) (by simp)
      obtain ⟨tr, htr⟩ := hv (r - p) (by simp)
      simp only [vadd_eq_add, add_zero] at htq htr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨tq, by rw [← sub_eq_iff_eq_add.mp htq]⟩
      · exact ⟨tr, by rw [← sub_eq_iff_eq_add.mp htr]⟩
    · obtain ⟨tq, htq⟩ := hv q (by simp)
      obtain ⟨tr, htr⟩ := hv r (by simp)
      simp only [vadd_eq_add] at htq htr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add, add_zero] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨tq, by rw [htq, add_sub_cancel_right]⟩
      · exact ⟨tr, by rw [htr, add_sub_cancel_right]⟩
  exact not_congr hcol

/-- Positive definiteness of the sum of projection matrices of two non-parallel vectors. -/
theorem posDef_projMatrix_add_of_areNonParallel {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : AreNonParallel x y) : (projMatrix x + projMatrix y).PosDef := by
  have hpsd : (projMatrix x + projMatrix y).PosSemidef :=
    (projMatrix_posSemidef x).add (projMatrix_posSemidef y)
  rw [hpsd.posDef_iff_mulVec_injective]
  intro u w huw
  have hv : (projMatrix x + projMatrix y) *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  set v := u - w
  have hsum : v ⬝ᵥ (projMatrix x *ᵥ v) + v ⬝ᵥ (projMatrix y *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hv, dotProduct_zero]
  have hxnn : 0 ≤ v ⬝ᵥ (projMatrix x *ᵥ v) := by
    simpa only [star_trivial] using (projMatrix_posSemidef x).dotProduct_mulVec_nonneg v
  have hynn : 0 ≤ v ⬝ᵥ (projMatrix y *ᵥ v) := by
    simpa only [star_trivial] using (projMatrix_posSemidef y).dotProduct_mulVec_nonneg v
  have hx0 : projMatrix x *ᵥ v = 0 := by
    rw [← (projMatrix_posSemidef x).dotProduct_mulVec_zero_iff, star_trivial]
    linarith
  have hy0 : projMatrix y *ᵥ v = 0 := by
    rw [← (projMatrix_posSemidef y).dotProduct_mulVec_zero_iff, star_trivial]
    linarith
  obtain ⟨cx, hcx⟩ := projMatrix_mulVec_eq_zero_iff.mp hx0
  obtain ⟨cy, hcy⟩ := projMatrix_mulVec_eq_zero_iff.mp hy0
  have hcy0 : cy = 0 := by
    by_contra hne
    exact hxy.2.2 (cy⁻¹ * cx) (by rw [← inv_smul_smul₀ hne y, ← hcy, hcx, smul_smul])
  have hv0 : WithLp.toLp 2 v = 0 := by rw [hcy, hcy0, zero_smul]
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hv0)

theorem isUnit_projMatrix_add_of_areNonParallel {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : AreNonParallel x y) : IsUnit (projMatrix x + projMatrix y) :=
  (posDef_projMatrix_add_of_areNonParallel hxy).isUnit

theorem posSemidef_sum_projMatrix {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (v : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, w i • projMatrix (v i)).PosSemidef :=
  Matrix.posSemidef_sum s fun i hi ↦ (projMatrix_posSemidef (v i)).smul (hw i hi)

theorem posDef_sum_projMatrix_of_exists_areNonParallel {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (v : ι → EuclideanSpace ℝ (Fin d))
    (hnp : ∃ i ∈ s, ∃ j ∈ s, AreNonParallel (v i) (v j)) :
    (∑ i ∈ s, w i • projMatrix (v i)).PosDef := by
  obtain ⟨i, hi, j, hj, hnp_ij⟩ := hnp
  have hpsd := posSemidef_sum_projMatrix s (fun k hk ↦ (hw k hk).le) v
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun z hz ↦ ?_
  have hterm : ∀ k ∈ s, 0 ≤ w k * (z ⬝ᵥ projMatrix (v k) *ᵥ z) := fun k hk ↦
    mul_nonneg (hw k hk).le (by simpa only [star_trivial] using
      (projMatrix_posSemidef (v k)).dotProduct_mulVec_nonneg z)
  have hsum_eq : star z ⬝ᵥ (∑ k ∈ s, w k • projMatrix (v k)) *ᵥ z =
      ∑ k ∈ s, w k * (z ⬝ᵥ projMatrix (v k) *ᵥ z) := by
    simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hsum_eq]
  by_contra! hle
  have hzero : ∀ k ∈ s, w k * (z ⬝ᵥ projMatrix (v k) *ᵥ z) = 0 := fun k hk ↦
    le_antisymm ((Finset.single_le_sum hterm hk).trans hle) (hterm k hk)
  have hzi : z ⬝ᵥ projMatrix (v i) *ᵥ z = 0 :=
    (mul_eq_zero.mp (hzero i hi)).resolve_left (hw i hi).ne'
  have hzj : z ⬝ᵥ projMatrix (v j) *ᵥ z = 0 :=
    (mul_eq_zero.mp (hzero j hj)).resolve_left (hw j hj).ne'
  have hpos := (posDef_projMatrix_add_of_areNonParallel hnp_ij).dotProduct_mulVec_pos hz
  simp only [star_trivial, Matrix.add_mulVec, dotProduct_add, hzi, hzj, add_zero, lt_self_iff_false]
    at hpos

theorem isUnit_sum_projMatrix_of_exists_areNonParallel {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (v : ι → EuclideanSpace ℝ (Fin d))
    (hnp : ∃ i ∈ s, ∃ j ∈ s, AreNonParallel (v i) (v j)) :
    IsUnit (∑ i ∈ s, w i • projMatrix (v i)) :=
  (posDef_sum_projMatrix_of_exists_areNonParallel s hw v hnp).isUnit

end NonParallelAndLemmaProj

section MinEigenvalueAndWeyl

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Minimum real eigenvalue of a Hermitian matrix on a finite nonempty index type. -/
@[expose] noncomputable def minEigenvalue {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- Definitional unfolding of `minEigenvalue`. -/
lemma minEigenvalue_def {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    minEigenvalue hA =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := rfl

theorem minEigenvalue_mul_norm_sq_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ n) :
    minEigenvalue hA * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have hsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hsym.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ i : Fin (Fintype.card n), ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa [b.repr_apply_apply] using b.sum_sq_norm_inner_right v
  have hdiag : v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) =
      ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr v i‖ ^ 2 := by
    have hre := hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.IsHermitian.eigenvalues₀, b] using hre
  rw [hdiag, ← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone ?_) (sq_nonneg _)
  exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)

theorem minEigenvalue_pos_iff_posDef {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    0 < minEigenvalue hA ↔ A.PosDef := by
  constructor
  · intro hpos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
    have hv : WithLp.toLp 2 x ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
    have hnorm : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    simpa only [star_trivial] using
      (mul_pos hpos hnorm).trans_le (minEigenvalue_mul_norm_sq_le hA (WithLp.toLp 2 x))
  · intro hpd
    let idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    rw [minEigenvalue_def, ← hA.eigenvalues_apply_equivOfCardEq idx]
    exact hpd.eigenvalues_pos _

theorem minEigenvalue_le_add_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) :
    minEigenvalue hA ≤ minEigenvalue (hA.add hB.isHermitian) := by
  let k : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hk : (k : ℕ) + Fintype.card n ≤ k + k + 1 := by
    have hpos : 0 < Fintype.card n := Fintype.card_pos
    change Fintype.card n - 1 + Fintype.card n ≤ Fintype.card n - 1 + (Fintype.card n - 1) + 1
    omega
  have hweyl := hA.le_eigenvalues₀_add hB.isHermitian hk
  have hnn : 0 ≤ hB.isHermitian.eigenvalues₀ k := hB.eigenvalues₀_nonneg k
  change hA.eigenvalues₀ k ≤ (hA.add hB.isHermitian).eigenvalues₀ k
  linarith

private lemma abs_minEigenvalue_sub_le_of_entry_le {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, |A i j - B i j| ≤ ε) :
    |minEigenvalue hA - minEigenvalue hB| ≤ (Fintype.card n : ℝ) * ε := by
  let k : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hentry' : ∀ i j, ‖A i j - B i j‖ ≤ ε := fun i j ↦ by
    simpa [Real.norm_eq_abs] using hentry i j
  simpa only [minEigenvalue_def, Real.norm_eq_abs] using
    hA.abs_eigenvalues₀_sub_le_of_entry_le hB hentry' k

theorem continuousAt_minEigenvalue {X : Type*} [TopologicalSpace X] {M : X → Matrix n n ℝ}
    (hH : ∀ x, (M x).IsHermitian) {x : X} (hM : ContinuousAt M x) :
    ContinuousAt (fun y ↦ minEigenvalue (hH y)) x := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  set δ : ℝ := ε / (2 * (Fintype.card n : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hentry : ∀ i j : n, ∀ᶠ y in nhds x, |M y i j - M x i j| < δ := fun i j ↦ by
    have hcomp : ContinuousAt (fun y ↦ M y i j) x :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hM)
    exact (Metric.continuousAt_iff'.mp hcomp) δ hδ
  have hall : ∀ᶠ y in nhds x, ∀ i j : n, |M y i j - M x i j| < δ :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hentry i j
  filter_upwards [hall] with y hy
  rw [Real.dist_eq]
  have hle := abs_minEigenvalue_sub_le_of_entry_le (hH y) (hH x) (fun i j ↦ (hy i j).le)
  have hcard_mul : (Fintype.card n : ℝ) * δ = ε / 2 := by
    dsimp only [δ]
    field_simp [hcard.ne']
  rw [hcard_mul] at hle
  linarith

theorem continuous_minEigenvalue :
    Continuous (fun A : {A : Matrix n n ℝ // A.IsHermitian} ↦ minEigenvalue A.2) := by
  rw [continuous_iff_continuousAt]
  intro A
  exact continuousAt_minEigenvalue (M := fun B : {A : Matrix n n ℝ // A.IsHermitian} ↦ B.1)
    (fun B ↦ B.2) continuous_subtype_val.continuousAt

theorem exists_minEigenvalue_pos_of_posDef {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {M : X → Matrix n n ℝ} (hMc : ContinuousOn M K)
    (hM : ∀ x ∈ K, (M x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ (hx : (M x).IsHermitian), c ≤ minEigenvalue hx := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hKne.to_subtype
    let f : K → {A : Matrix n n ℝ // A.IsHermitian} :=
      fun x ↦ ⟨M x.1, (hM x.1 x.2).isHermitian⟩
    have hf : Continuous f := hMc.domRestrict.subtype_mk fun x ↦ (hM x.1 x.2).isHermitian
    have hg : Continuous (fun x : K ↦ minEigenvalue (hM x.1 x.2).isHermitian) :=
      (continuous_minEigenvalue (n := n)).comp hf
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    refine ⟨minEigenvalue (hM x₀.1 x₀.2).isHermitian,
      (minEigenvalue_pos_iff_posDef _).mpr (hM x₀.1 x₀.2), fun x hx hxH ↦ ?_⟩
    exact hx₀ (Set.mem_univ ⟨x, hx⟩)

omit [DecidableEq n] in
theorem exists_pos_mul_norm_sq_le_of_posDef {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {M : X → Matrix n n ℝ} (hMc : ContinuousOn M K)
    (hM : ∀ x ∈ K, (M x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : EuclideanSpace ℝ n,
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (M x *ᵥ v.ofLp) := by
  classical
  obtain ⟨c, hc, hle⟩ := exists_minEigenvalue_pos_of_posDef hK hMc hM
  refine ⟨c, hc, fun x hx v ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (hle x hx (hM x hx).isHermitian) (sq_nonneg _)).trans
    (minEigenvalue_mul_norm_sq_le (hM x hx).isHermitian v)

end MinEigenvalueAndWeyl

section BearingFormations

/-- A configuration `p` is well-defined for a digraph `G` if adjacent agents do not collide. -/
@[expose] def IsWellDefinedConfig {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ⦃i j : Fin n⦄, G.Adj i j → p i ≠ p j

/-- Definitional unfolding of `IsWellDefinedConfig`. -/
lemma isWellDefinedConfig_def {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsWellDefinedConfig G p = ∀ ⦃i j : Fin n⦄, G.Adj i j → p i ≠ p j := rfl

/-- Characterization of `IsWellDefinedConfig`. -/
@[grind =]
theorem isWellDefinedConfig_iff {n d : ℕ} {G : Digraph (Fin n)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsWellDefinedConfig G p ↔ ∀ ⦃i j : Fin n⦄, G.Adj i j → p i ≠ p j := .rfl

/-- Edge-indexed bearing vector over the directed arcs of `G`. -/
abbrev BearingVector {n : ℕ} (G : Digraph (Fin n)) (d : ℕ) : Type :=
  { e : Fin n × Fin n // G.Adj e.1 e.2 } → EuclideanSpace ℝ (Fin d)

/-- Bearing function `F_B(p)` mapping a configuration to its edge-indexed bearing vectors. -/
@[expose] noncomputable def bearingFunction {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : BearingVector G d :=
  fun e ↦ bearingVec (p e.1.1) (p e.1.2)

/-- Definitional unfolding of `bearingFunction`. -/
lemma bearingFunction_def {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    bearingFunction G p = fun e ↦ bearingVec (p e.1.1) (p e.1.2) := rfl

@[simp]
theorem bearingFunction_apply {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (e : { e : Fin n × Fin n // G.Adj e.1 e.2 }) :
    bearingFunction G p e = bearingVec (p e.1.1) (p e.1.2) := rfl

theorem norm_bearingFunction_eq_one {n d : ℕ} {G : Digraph (Fin n)}
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hp : IsWellDefinedConfig G p)
    (e : { e : Fin n × Fin n // G.Adj e.1 e.2 }) :
    ‖bearingFunction G p e‖ = 1 :=
  norm_bearingVec (hp e.2)

/-- A bearing formation `(G, g)` is realizable if `g = bearingFunction G p` for some well-defined
configuration `p`. -/
@[expose]
def IsRealizable {n d : ℕ} (G : Digraph (Fin n)) (g : BearingVector G d) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin d), IsWellDefinedConfig G p ∧ bearingFunction G p = g

/-- Definitional unfolding of `IsRealizable`. -/
lemma isRealizable_def {n d : ℕ} (G : Digraph (Fin n)) (g : BearingVector G d) :
    IsRealizable G g =
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d), IsWellDefinedConfig G p ∧ bearingFunction G p = g :=
  rfl

/-- Characterization of `IsRealizable`. -/
@[grind =]
theorem isRealizable_iff {n d : ℕ} {G : Digraph (Fin n)} {g : BearingVector G d} :
    IsRealizable G g ↔
      ∃ p : Fin n → EuclideanSpace ℝ (Fin d), IsWellDefinedConfig G p ∧ bearingFunction G p = g :=
  .rfl

theorem IsRealizable.norm_eq_one {n d : ℕ} {G : Digraph (Fin n)} {g : BearingVector G d}
    (hg : IsRealizable G g) (e : { e : Fin n × Fin n // G.Adj e.1 e.2 }) : ‖g e‖ = 1 := by
  obtain ⟨p, hp, rfl⟩ := hg
  exact norm_bearingFunction_eq_one hp e

theorem IsRealizable.neg {n d : ℕ} {G : Digraph (Fin n)} {g : BearingVector G d}
    (hg : IsRealizable G g) : IsRealizable G (-g) := by
  obtain ⟨p, hp, rfl⟩ := hg
  refine ⟨-p, fun i j hij heq ↦ hp hij (neg_inj.mp heq), ?_⟩
  funext e
  rw [Pi.neg_apply, bearingFunction_apply, bearingFunction_apply, bearingVec_def, bearingVec_def,
    Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, unitVec_neg]

/-- Finite set of out-neighbors `{j | G.Adj i j}` of vertex `i` in `G`. -/
@[expose] noncomputable def outNeighborsFinset {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ G.Adj i j

@[simp, grind =]
theorem mem_outNeighborsFinset {n : ℕ} {G : Digraph (Fin n)} {i j : Fin n} :
    j ∈ outNeighborsFinset G i ↔ G.Adj i j := by
  classical
  rw [outNeighborsFinset]
  simp

theorem card_outNeighborsFinset_eq_outDegree {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    (outNeighborsFinset G i).card = G.outDegree i := by
  classical
  rw [Digraph.outDegree_eq_card_filter, outNeighborsFinset]

/-- Directed bearing-only formation control velocity of agent `i`. -/
@[expose]
noncomputable def bofcAgentVel {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact - ∑ j : Fin n, if h : G.Adj i j then projOp (p j - p i) (gDes ⟨(i, j), h⟩) else 0

/-- Definitional unfolding of `bofcAgentVel`. -/
lemma bofcAgentVel_def {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bofcAgentVel G gDes p i =
      - ∑ j : Fin n,
        @dite _ (G.Adj i j) (Classical.propDecidable _)
          (fun h ↦ projOp (p j - p i) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0) := rfl

theorem bofcAgentVel_eq_neg_sum_outNeighborsFinset {n d : ℕ} (G : Digraph (Fin n))
    (gDes : BearingVector G d) (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    bofcAgentVel G gDes p i = - ∑ j ∈ (outNeighborsFinset G i).attach,
      projOp (p j.1 - p i) (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) := by
  classical
  let f : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦
    @dite _ (G.Adj i j) (Classical.propDecidable _)
      (fun h ↦ projOp (p j - p i) (gDes ⟨(i, j), h⟩)) (fun _ ↦ 0)
  have h1 : ∑ j : Fin n, f j = ∑ j ∈ outNeighborsFinset G i, f j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    exact dite_eq_right_iff.mpr fun h ↦ (hj (mem_outNeighborsFinset.mpr h)).elim
  have h2 : ∑ j ∈ (outNeighborsFinset G i).attach,
      projOp (p j.1 - p i) (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩) =
      ∑ j ∈ outNeighborsFinset G i, f j := by
    calc ∑ j ∈ (outNeighborsFinset G i).attach,
          projOp (p j.1 - p i) (gDes ⟨(i, j.1), mem_outNeighborsFinset.mp j.2⟩)
        = ∑ j ∈ (outNeighborsFinset G i).attach, f j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [f, mem_outNeighborsFinset.mp j.2, ↓reduceDIte]
      _ = ∑ j ∈ outNeighborsFinset G i, f j := Finset.sum_attach (outNeighborsFinset G i) f
  rw [bofcAgentVel_def]
  change - ∑ j : Fin n, f j = - _
  rw [h1, h2]

/-- Aggregated directed BOFC vector field across all `n` agents. -/
@[expose]
noncomputable def directedBofcField {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ bofcAgentVel G gDes p i

/-- Definitional unfolding of `directedBofcField`. -/
lemma directedBofcField_def {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    directedBofcField G gDes p = fun i ↦ bofcAgentVel G gDes p i := rfl

@[simp]
theorem directedBofcField_apply {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    directedBofcField G gDes p i = bofcAgentVel G gDes p i := rfl

/-- Flatten an indexed family of Euclidean vectors into a coordinate vector. -/
@[expose]
def flattenVec {α : Type*} {d : ℕ} (v : α → EuclideanSpace ℝ (Fin d)) : (α × Fin d) → ℝ :=
  fun ⟨a, k⟩ ↦ v a k

/-- Block graph incidence matrix `\bar H`: for arc `e = (i, j)` (`i` tail, `j` head), assigns `+I_d`
to head `j` and `-I_d` to tail `i` so `(\bar H p)_e = p_j - p_i` and the bearing rigidity matrix
equals `\mathrm{diag}(P_{g_e} / d_e) \bar H`. -/
@[expose] def incidenceMatrix {n : ℕ} (G : Digraph (Fin n)) (d : ℕ) :
    Matrix ({ e : Fin n × Fin n // G.Adj e.1 e.2 } × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun ⟨e, α⟩ ⟨v, β⟩ ↦
    if α = β then (if v = e.1.2 then (1 : ℝ) else 0) - (if v = e.1.1 then 1 else 0) else 0

/-- Directed out-incidence matrix `\bar H_{\mathrm{out}}`: retains only the tail block `-I_d` at
`i = e.1` from `incidenceMatrix` so that `\bar H_{\mathrm{out}}^T \mathrm{diag}(P_{g_e}) g` equals
the directed BOFC field `u_i = -\sum_{ij \in \mathcal E} P_{g_{ij}} g_{ij}`. (Note: the paper's
entrywise display for `\bar H_{\otimes}` omits the minus sign while keeping the plus sign on its
`transpose` formula; keeping `-I_d` on the tail preserves both formulas consistently.) -/
@[expose] def outIncidenceMatrix {n : ℕ} (G : Digraph (Fin n)) (d : ℕ) :
    Matrix ({ e : Fin n × Fin n // G.Adj e.1 e.2 } × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun ⟨e, α⟩ ⟨v, β⟩ ↦ if α = β then (if v = e.1.1 then (-1 : ℝ) else 0) else 0

/-- Bearing rigidity matrix `R_B(p) = \mathrm{diag}(P_{p_j - p_i} / ‖p_j - p_i‖) \bar H`. -/
@[expose] noncomputable def bearingRigidityMatrix {n d : ℕ} (G : Digraph (Fin n))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix ({ e : Fin n × Fin n // G.Adj e.1 e.2 } × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun ⟨e, α⟩ ⟨v, β⟩ ↦
    ‖p e.1.2 - p e.1.1‖⁻¹ *
      ((if v = e.1.2 then (1 : ℝ) else 0) - if v = e.1.1 then 1 else 0) *
      projMatrix (p e.1.2 - p e.1.1) α β

/-- Undirected BOFC vector field `\bar H^T \mathrm{diag}(P_{g_e}) g^{\mathrm{des}}`, assigning
`-P_{g_{ij}} g_{ij}` to tail `i` and `+P_{g_{ij}} g_{ij}` to head `j` for each arc `e = (i, j)`. -/
@[expose]
noncomputable def undirectedBofcField {n d : ℕ} (G : Digraph (Fin n)) (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact (∑ j : Fin n, if h : G.Adj j i then projOp (p i - p j) (gDes ⟨(j, i), h⟩) else 0) -
    ∑ j : Fin n, if h : G.Adj i j then projOp (p j - p i) (gDes ⟨(i, j), h⟩) else 0

theorem incidenceMatrix_mulVec {n d : ℕ} (G : Digraph (Fin n))
    (v : Fin n → EuclideanSpace ℝ (Fin d))
    (e : { e : Fin n × Fin n // G.Adj e.1 e.2 }) (α : Fin d) :
    (incidenceMatrix G d *ᵥ flattenVec v) (e, α) = (v e.1.2 - v e.1.1) α := by
  change ∑ x : Fin n × Fin d, incidenceMatrix G d (e, α) x * flattenVec v x = _
  simp only [incidenceMatrix, Matrix.of_apply, flattenVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hinner : ∀ β : Fin d, (∑ i : Fin n,
      (if α = β then (if i = e.1.2 then (1 : ℝ) else 0) - if i = e.1.1 then 1 else 0 else 0) *
        v i β) = if α = β then v e.1.2 β - v e.1.1 β else 0 := by
    intro β
    split_ifs with h
    · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · simp
  simp_rw [hinner]
  simp

theorem bearingRigidityMatrix_mulVec {n d : ℕ} (G : Digraph (Fin n))
    (p v : Fin n → EuclideanSpace ℝ (Fin d))
    (e : { e : Fin n × Fin n // G.Adj e.1 e.2 }) (α : Fin d) :
    (bearingRigidityMatrix G p *ᵥ flattenVec v) (e, α) =
      (‖p e.1.2 - p e.1.1‖⁻¹ • projOp (p e.1.2 - p e.1.1) (v e.1.2 - v e.1.1)) α := by
  change ∑ x : Fin n × Fin d, bearingRigidityMatrix G p (e, α) x * flattenVec v x = _
  simp only [bearingRigidityMatrix, Matrix.of_apply, flattenVec, Fintype.sum_prod_type]
  have hswap : ∀ β : Fin d, (∑ x : Fin n,
      ‖p e.1.2 - p e.1.1‖⁻¹ *
        ((if x = e.1.2 then (1 : ℝ) else 0) - if x = e.1.1 then 1 else 0) *
        projMatrix (p e.1.2 - p e.1.1) α β * v x β) =
      ‖p e.1.2 - p e.1.1‖⁻¹ * projMatrix (p e.1.2 - p e.1.1) α β *
        (v e.1.2 β - v e.1.1 β) := by
    intro β
    have hmul : ∀ x : Fin n,
        ‖p e.1.2 - p e.1.1‖⁻¹ *
          ((if x = e.1.2 then (1 : ℝ) else 0) - if x = e.1.1 then 1 else 0) *
          projMatrix (p e.1.2 - p e.1.1) α β * v x β =
        ‖p e.1.2 - p e.1.1‖⁻¹ * projMatrix (p e.1.2 - p e.1.1) α β *
          ((if x = e.1.2 then v x β else 0) - if x = e.1.1 then v x β else 0) := by
      intro x
      split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  simp_rw [hswap]
  have hrhs : (‖p e.1.2 - p e.1.1‖⁻¹ • projOp (p e.1.2 - p e.1.1) (v e.1.2 - v e.1.1)) α =
      ‖p e.1.2 - p e.1.1‖⁻¹ * ∑ β : Fin d, projMatrix (p e.1.2 - p e.1.1) α β *
        (v e.1.2 β - v e.1.1 β) := by
    simp only [PiLp.smul_apply, smul_eq_mul, projOp_def, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

private lemma sum_edge_ite_fst {n : ℕ} (G : Digraph (Fin n))
    [Fintype { e : Fin n × Fin n // G.Adj e.1 e.2 }]
    (φ : { e : Fin n × Fin n // G.Adj e.1 e.2 } → ℝ) (i : Fin n) :
    (∑ e : { e : Fin n × Fin n // G.Adj e.1 e.2 }, if i = e.1.1 then φ e else 0) =
      ∑ j : Fin n, @dite _ (G.Adj i j) (Classical.propDecidable _) (fun h ↦ φ ⟨(i, j), h⟩)
        (fun _ ↦ 0) := by
  classical
  let eSig : { e : Fin n × Fin n // G.Adj e.1 e.2 } ≃ Σ a : Fin n, { b : Fin n // G.Adj a b } :=
    { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv eSig (fun e ↦ if i = e.1.1 then φ e else 0)
    (fun s ↦ if i = s.1 then φ ⟨(s.1, s.2.1), s.2.2⟩ else 0) fun _ ↦ rfl]
  rw [Fintype.sum_sigma]
  dsimp only
  have hrow : (∑ a : Fin n, ∑ b : { b : Fin n // G.Adj a b },
      if i = a then φ ⟨(a, b.1), b.2⟩ else 0) =
      ∑ b : { b : Fin n // G.Adj i b }, φ ⟨(i, b.1), b.2⟩ := by
    have h1 : ∀ a : Fin n, (∑ b : { b : Fin n // G.Adj a b },
        if i = a then φ ⟨(a, b.1), b.2⟩ else 0) =
        if i = a then ∑ b : { b : Fin n // G.Adj a b }, φ ⟨(a, b.1), b.2⟩ else 0 := fun a ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    simp [Finset.sum_ite_eq]
  rw [hrow]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ G.Adj i j
  have hS : (∑ b : { b : Fin n // G.Adj i b }, φ ⟨(i, b.1), b.2⟩) =
      ∑ j ∈ S, @dite _ (G.Adj i j) (Classical.propDecidable _) (fun h ↦ φ ⟨(i, j), h⟩)
        (fun _ ↦ 0) := by
    refine Finset.sum_bij (fun b _ ↦ b.1) (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun b _ ↦ by rw [dite_eq_left b.2])
  rw [hS]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  exact dite_eq_right_iff.mpr fun h ↦ (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim

private lemma sum_edge_ite_snd {n : ℕ} (G : Digraph (Fin n))
    [Fintype { e : Fin n × Fin n // G.Adj e.1 e.2 }]
    (φ : { e : Fin n × Fin n // G.Adj e.1 e.2 } → ℝ) (i : Fin n) :
    (∑ e : { e : Fin n × Fin n // G.Adj e.1 e.2 }, if i = e.1.2 then φ e else 0) =
      ∑ j : Fin n, @dite _ (G.Adj j i) (Classical.propDecidable _) (fun h ↦ φ ⟨(j, i), h⟩)
        (fun _ ↦ 0) := by
  classical
  let eSig : { e : Fin n × Fin n // G.Adj e.1 e.2 } ≃ Σ b : Fin n, { a : Fin n // G.Adj a b } :=
    { toFun := fun e ↦ ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
      invFun := fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv eSig (fun e ↦ if i = e.1.2 then φ e else 0)
    (fun s ↦ if i = s.1 then φ ⟨(s.2.1, s.1), s.2.2⟩ else 0) fun _ ↦ rfl]
  rw [Fintype.sum_sigma]
  dsimp only
  have hrow : (∑ b : Fin n, ∑ a : { a : Fin n // G.Adj a b },
      if i = b then φ ⟨(a.1, b), a.2⟩ else 0) =
      ∑ a : { a : Fin n // G.Adj a i }, φ ⟨(a.1, i), a.2⟩ := by
    have h1 : ∀ b : Fin n, (∑ a : { a : Fin n // G.Adj a b },
        if i = b then φ ⟨(a.1, b), a.2⟩ else 0) =
        if i = b then ∑ a : { a : Fin n // G.Adj a b }, φ ⟨(a.1, b), a.2⟩ else 0 := fun b ↦ by
      split_ifs <;> simp
    simp_rw [h1]
    simp [Finset.sum_ite_eq]
  rw [hrow]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ G.Adj j i
  have hS : (∑ a : { a : Fin n // G.Adj a i }, φ ⟨(a.1, i), a.2⟩) =
      ∑ j ∈ S, @dite _ (G.Adj j i) (Classical.propDecidable _) (fun h ↦ φ ⟨(j, i), h⟩)
        (fun _ ↦ 0) := by
    refine Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by rw [dite_eq_left a.2])
  rw [hS]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  exact dite_eq_right_iff.mpr fun h ↦ (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim

theorem outIncidenceMatrix_transpose_mulVec {n d : ℕ} (G : Digraph (Fin n))
    [Fintype { e : Fin n × Fin n // G.Adj e.1 e.2 }] (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (α : Fin d) :
    ((outIncidenceMatrix G d)ᵀ *ᵥ
      flattenVec (fun e ↦ projOp (p e.1.2 - p e.1.1) (gDes e))) (i, α) =
      directedBofcField G gDes p i α := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, outIncidenceMatrix, Matrix.of_apply,
    flattenVec, Fintype.sum_prod_type]
  have hterm : ∀ e : { e : Fin n × Fin n // G.Adj e.1 e.2 },
      (∑ β : Fin d, (if β = α then (if i = e.1.1 then (-1 : ℝ) else 0) else 0) *
        projOp (p e.1.2 - p e.1.1) (gDes e) β) =
      -(if i = e.1.1 then projOp (p e.1.2 - p e.1.1) (gDes e) α else 0) := by
    intro e
    split_ifs with h
    · simp
    · simp
  simp_rw [hterm, Finset.sum_neg_distrib, sum_edge_ite_fst]
  rw [directedBofcField_apply, bofcAgentVel_def]
  simp only [PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

theorem incidenceMatrix_transpose_mulVec {n d : ℕ} (G : Digraph (Fin n))
    [Fintype { e : Fin n × Fin n // G.Adj e.1 e.2 }] (gDes : BearingVector G d)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (α : Fin d) :
    ((incidenceMatrix G d)ᵀ *ᵥ
      flattenVec (fun e ↦ projOp (p e.1.2 - p e.1.1) (gDes e))) (i, α) =
      undirectedBofcField G gDes p i α := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply,
    flattenVec, Fintype.sum_prod_type]
  have hterm : ∀ e : { e : Fin n × Fin n // G.Adj e.1 e.2 },
      (∑ β : Fin d,
        (if β = α then (if i = e.1.2 then (1 : ℝ) else 0) - if i = e.1.1 then 1 else 0 else 0) *
          projOp (p e.1.2 - p e.1.1) (gDes e) β) =
      (if i = e.1.2 then projOp (p e.1.2 - p e.1.1) (gDes e) α else 0) -
        (if i = e.1.1 then projOp (p e.1.2 - p e.1.1) (gDes e) α else 0) := by
    intro e
    simp only [ite_mul, zero_mul, sub_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm, Finset.sum_sub_distrib, sum_edge_ite_snd, sum_edge_ite_fst,
    undirectedBofcField, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : G.Adj j i <;> simp [h]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : G.Adj i j <;> simp [h]

theorem bearingRigidityMatrix_transpose_mulVec {n d : ℕ} (G : Digraph (Fin n))
    [Fintype { e : Fin n × Fin n // G.Adj e.1 e.2 }] (gDes : BearingVector G d)
    {p : Fin n → EuclideanSpace ℝ (Fin d)} (hp : IsWellDefinedConfig G p)
    (i : Fin n) (α : Fin d) :
    ((bearingRigidityMatrix G p)ᵀ *ᵥ
      flattenVec (fun e ↦ ‖p e.1.2 - p e.1.1‖ • gDes e)) (i, α) =
      undirectedBofcField G gDes p i α := by
  classical
  rw [← incidenceMatrix_transpose_mulVec G gDes p i α]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bearingRigidityMatrix,
    incidenceMatrix, Matrix.of_apply, flattenVec, Fintype.sum_prod_type, PiLp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : ‖p e.1.2 - p e.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp e.2).symm)
  have hproj : (∑ β : Fin d, projMatrix (p e.1.2 - p e.1.1) β α * gDes e β) =
      projOp (p e.1.2 - p e.1.1) (gDes e) α := by
    have hsym : projMatrix (p e.1.2 - p e.1.1) = (projMatrix (p e.1.2 - p e.1.1))ᵀ :=
      (projMatrix_isSymm _).eq.symm
    simp only [projOp_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    nth_rw 1 [hsym]
    rfl
  calc ∑ β : Fin d, ‖p e.1.2 - p e.1.1‖⁻¹ *
        ((if i = e.1.2 then (1 : ℝ) else 0) - if i = e.1.1 then 1 else 0) *
        projMatrix (p e.1.2 - p e.1.1) β α * (‖p e.1.2 - p e.1.1‖ * gDes e β)
      = ((if i = e.1.2 then (1 : ℝ) else 0) - if i = e.1.1 then 1 else 0) *
          (‖p e.1.2 - p e.1.1‖⁻¹ * ‖p e.1.2 - p e.1.1‖) *
          ∑ β : Fin d, projMatrix (p e.1.2 - p e.1.1) β α * gDes e β := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ((if i = e.1.2 then (1 : ℝ) else 0) - if i = e.1.1 then 1 else 0) *
          projOp (p e.1.2 - p e.1.1) (gDes e) α := by
        rw [inv_mul_cancel₀ hne, mul_one, hproj]
    _ = ∑ β : Fin d, (if β = α then (if i = e.1.2 then (1 : ℝ) else 0) -
          if i = e.1.1 then 1 else 0 else 0) * projOp (p e.1.2 - p e.1.1) (gDes e) β := by
        simp

end BearingFormations

section LFFAndOLFF

/-- A leader-first follower (LFF) graph on `Fin n`: `n ≥ 2`, vertex `0` has no outgoing edges,
vertex `1` has unique outgoing edge to `0`, every `i ≥ 2` has out-degree `2`, and all edges point
to smaller indices. -/
@[expose] def IsLFFGraph {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
    (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
    (∀ i : Fin n, 2 ≤ i.val → (outNeighborsFinset G i).card = 2) ∧
    (∀ i j, G.Adj i j → j.val < i.val)

/-- Definitional unfolding of `IsLFFGraph`. -/
lemma isLFFGraph_def {n : ℕ} (G : Digraph (Fin n)) :
    IsLFFGraph G = (2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
      (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
      (∀ i : Fin n, 2 ≤ i.val → (outNeighborsFinset G i).card = 2) ∧
      (∀ i j, G.Adj i j → j.val < i.val)) := rfl

/-- Characterization of `IsLFFGraph`. -/
@[grind =]
theorem isLFFGraph_iff {n : ℕ} {G : Digraph (Fin n)} :
    IsLFFGraph G ↔ 2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
      (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
      (∀ i : Fin n, 2 ≤ i.val → (outNeighborsFinset G i).card = 2) ∧
      (∀ i j, G.Adj i j → j.val < i.val) := .rfl

/-- An ordered leader-first follower (OLFF) graph on `Fin n`: `n ≥ 2`, vertex `0` has no outgoing
edges, vertex `1` has unique outgoing edge to `0`, every `i ≥ 2` has at least `2` outgoing edges,
and all edges point to smaller indices. -/
@[expose] def IsOrderedLFFGraph {n : ℕ} (G : Digraph (Fin n)) : Prop :=
  2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
    (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
    (∀ i : Fin n, 2 ≤ i.val → 2 ≤ (outNeighborsFinset G i).card) ∧
    (∀ i j, G.Adj i j → j.val < i.val)

/-- Definitional unfolding of `IsOrderedLFFGraph`. -/
lemma isOrderedLFFGraph_def {n : ℕ} (G : Digraph (Fin n)) :
    IsOrderedLFFGraph G = (2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
      (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
      (∀ i : Fin n, 2 ≤ i.val → 2 ≤ (outNeighborsFinset G i).card) ∧
      (∀ i j, G.Adj i j → j.val < i.val)) := rfl

/-- Characterization of `IsOrderedLFFGraph`. -/
@[grind =]
theorem isOrderedLFFGraph_iff {n : ℕ} {G : Digraph (Fin n)} :
    IsOrderedLFFGraph G ↔ 2 ≤ n ∧ (∀ i : Fin n, i.val = 0 → ∀ j, ¬ G.Adj i j) ∧
      (∀ i : Fin n, i.val = 1 → ∀ j, G.Adj i j ↔ j.val = 0) ∧
      (∀ i : Fin n, 2 ≤ i.val → 2 ≤ (outNeighborsFinset G i).card) ∧
      (∀ i j, G.Adj i j → j.val < i.val) := .rfl

theorem IsLFFGraph.isOrderedLFFGraph {n : ℕ} {G : Digraph (Fin n)} (hG : IsLFFGraph G) :
    IsOrderedLFFGraph G :=
  ⟨hG.1, hG.2.1, hG.2.2.1, fun i hi ↦ (hG.2.2.2.1 i hi).ge, hG.2.2.2.2⟩

theorem IsOrderedLFFGraph.two_le {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedLFFGraph G) :
    2 ≤ n := hG.1

theorem IsOrderedLFFGraph.not_adj_of_val_eq_zero {n : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) {i : Fin n} (hi : i.val = 0) (j : Fin n) : ¬ G.Adj i j :=
  hG.2.1 i hi j

theorem IsOrderedLFFGraph.adj_of_val_eq_one_iff {n : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) {i : Fin n} (hi : i.val = 1) (j : Fin n) :
    G.Adj i j ↔ j.val = 0 :=
  hG.2.2.1 i hi j

theorem IsOrderedLFFGraph.not_adj_zero {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (j : Fin n) : ¬ G.Adj 0 j :=
  hG.not_adj_of_val_eq_zero (Fin.val_zero n) j

theorem IsOrderedLFFGraph.adj_one_iff {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) (j : Fin n) : G.Adj 1 j ↔ j = 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by have := hG.two_le; omega)
  exact (hG.adj_of_val_eq_one_iff h1 j).trans Fin.val_eq_zero_iff

theorem IsOrderedLFFGraph.adj_one_zero {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) : G.Adj 1 0 :=
  (hG.adj_one_iff 0).mpr rfl

theorem IsOrderedLFFGraph.two_le_card_outNeighbors {n : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) {i : Fin n} (hi : 2 ≤ i.val) :
    2 ≤ (outNeighborsFinset G i).card :=
  hG.2.2.2.1 i hi

theorem IsOrderedLFFGraph.adj_lt {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedLFFGraph G)
    {i j : Fin n} (hij : G.Adj i j) : j.val < i.val :=
  hG.2.2.2.2 i j hij

theorem IsOrderedLFFGraph.isAcyclic {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedLFFGraph G) :
    G.IsAcyclic := by
  have hlt : ∀ {a b : Fin n}, Relation.TransGen G.Adj a b → b.val < a.val := by
    intro a b hab
    induction hab with
    | single h => exact hG.adj_lt h
    | tail _ h ih => exact (hG.adj_lt h).trans ih
  intro v hv
  exact Nat.lt_irrefl v.val (hlt hv)

theorem IsOrderedLFFGraph.isOriented {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedLFFGraph G) :
    G.IsOriented :=
  hG.isAcyclic.isOriented

theorem IsOrderedLFFGraph.isLoopless {n : ℕ} {G : Digraph (Fin n)} (hG : IsOrderedLFFGraph G) :
    G.IsLoopless :=
  hG.isAcyclic.isLoopless

theorem IsOrderedLFFGraph.isSink_zero {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) : G.IsSink 0 :=
  hG.not_adj_zero

theorem IsOrderedLFFGraph.outNeighborsFinset_zero {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) : outNeighborsFinset G 0 = ∅ := by
  ext j
  simp [hG.not_adj_zero j]

theorem IsOrderedLFFGraph.outNeighborsFinset_one {n : ℕ} [NeZero n] {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) : outNeighborsFinset G 1 = {0} := by
  ext j
  simp [hG.adj_one_iff j]

theorem IsOrderedLFFGraph.exists_two_outNeighbors {n : ℕ} {G : Digraph (Fin n)}
    (hG : IsOrderedLFFGraph G) {i : Fin n} (hi : 2 ≤ i.val) :
    ∃ j k : Fin n, j ≠ k ∧ G.Adj i j ∧ G.Adj i k := by
  have hcard : 1 < (outNeighborsFinset G i).card := lt_of_lt_of_le one_lt_two
    (hG.two_le_card_outNeighbors hi)
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard
  exact ⟨j, k, hjk, mem_outNeighborsFinset.mp hj, mem_outNeighborsFinset.mp hk⟩

theorem exists_isLFFGraph : ∃ G : Digraph (Fin 3), IsLFFGraph G := by
  let G : Digraph (Fin 3) := ⟨fun i j ↦ j.val < i.val⟩
  refine ⟨G, by decide, ?_, ?_, ?_, fun _ _ h ↦ h⟩
  · intro i hi j; change ¬ j.val < i.val; omega
  · intro i hi j; change j.val < i.val ↔ j.val = 0; omega
  · intro i hi
    have hi2 : i = 2 := Fin.ext (by have := i.isLt; omega)
    subst hi2
    have hset : outNeighborsFinset G 2 = {0, 1} := by
      ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
      change j.val < (2 : Fin 3).val ↔ j = 0 ∨ j = 1
      fin_cases j <;> simp
    rw [hset]
    decide

theorem exists_isOrderedLFFGraph_not_isLFFGraph :
    ∃ G : Digraph (Fin 4), IsOrderedLFFGraph G ∧ ¬ IsLFFGraph G := by
  let G : Digraph (Fin 4) := ⟨fun i j ↦ j.val < i.val⟩
  refine ⟨G, ⟨by decide, ?_, ?_, ?_, fun _ _ h ↦ h⟩, ?_⟩
  · intro i hi j; change ¬ j.val < i.val; omega
  · intro i hi j; change j.val < i.val ↔ j.val = 0; omega
  · intro i hi
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ outNeighborsFinset G i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [mem_outNeighborsFinset]
      change j.val < i.val
      rcases hj with rfl | rfl <;> omega
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · intro hLFF
    have hcard := hLFF.2.2.2.1 3 (by decide)
    have hset : outNeighborsFinset G 3 = {0, 1, 2} := by
      ext j; simp only [mem_outNeighborsFinset, Finset.mem_insert, Finset.mem_singleton]
      change j.val < (3 : Fin 4).val ↔ j = 0 ∨ j = 1 ∨ j = 2
      fin_cases j <;> simp
    rw [hset] at hcard
    norm_num at hcard

end LFFAndOLFF

attribute [nolint defsWithUnderscore]
  unitVec bearingVec projMatrix projOp AreNonParallel minEigenvalue
  IsWellDefinedConfig BearingVector bearingFunction IsRealizable
  outNeighborsFinset bofcAgentVel directedBofcField flattenVec
  incidenceMatrix outIncidenceMatrix bearingRigidityMatrix
  undirectedBofcField IsLFFGraph IsOrderedLFFGraph

end Papers.arxiv_2501_12355
