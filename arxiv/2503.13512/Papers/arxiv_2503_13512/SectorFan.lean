module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Schicho, Ayush Kumar Tewari, Audie
   Warren, "Positivity sets of hinge functions", arXiv:2503.13512 (v1),
   https://arxiv.org/abs/2503.13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13512.Defs
public import Mathlib.Algebra.Group.EvenFunction

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Orientation Geometry and Half-Plane Sector Fans

This module develops two-dimensional orientation-determinant geometry, salient sector
decompositions of half-planes, and symmetric piecewise-linear pasting across ray fans on
`EuclideanSpace ℝ (Fin 2)`, formalized under standard Lean axioms.

## Main declarations

* `det2`, `det2_smul_eq`: the 2D orientation determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on
  `EuclideanSpace ℝ (Fin 2)` together with skew-symmetry, bilinearity, and Cramer's basis
  expansion.
* `closedSector`, `openSector`: closed and open salient sectors bounded by two rays `u` and `v`,
  polyhedrality, conic positive-combination characterizations, and `closure_openSector`.
* `sectorLinear`: the unique continuous linear functional taking prescribed values along two
  non-collinear rays `u` and `v`.
* `perpLeft`, `raySlope`: quarter-turn rotation orthogonal to a nonzero vector `e` and the
  cotangent slope ratio ordering rays in the open half-plane `{x | 0 < inner ℝ e x}`.
* `exists_halfPlane_sector_decomposition`: decomposition of `{x | 0 ≤ inner ℝ e x}` into
  finitely many salient sectors refining a finite family of rays in `{x | 0 < inner ℝ e x}`,
  such that every associated nonzero linear functional has constant strict sign on each open
  sector.
* `exists_centSymm_posHomog_piecewiseAffine_of_sectors`: continuous, centrally symmetric,
  positively homogeneous, piecewise-affine extension of compatible linear functionals given on a
  half-plane sector fan.

## Source correspondence

Read against `hinges.tex` (`arXiv:2503.13512v1`):

* §5.2–§5.3 (half-plane ray-fan sector decomposition, linear interpolation on sectors, and
  symmetric extension across the boundary line of $\pi$): `det2`, `closedSector`, `openSector`,
  `sectorLinear`, `perpLeft`, `raySlope`, `exists_halfPlane_sector_decomposition`, and
  `exists_centSymm_posHomog_piecewiseAffine_of_sectors`.

## Formalization Notes

None.
-/


public section

open Set
open scoped Topology

namespace Papers.arxiv_2503_13512

section Det2AndSectors

/-- Two-dimensional orientation determinant `det2 u v = u 0 * v 1 - u 1 * v 0` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `det2`. -/
theorem det2_def (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Pointwise evaluation formula for `det2`. -/
@[simp, grind =]
theorem det2_apply (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- The orientation determinant of a vector with itself is zero. -/
theorem det2_self (u : EuclideanSpace ℝ (Fin 2)) : det2 u u = 0 := by simp only [det2_apply]; ring

/-- Skew-symmetry of `det2`. -/
theorem det2_swap (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = -det2 v u := by
  simp only [det2_apply]; ring

/-- Negating the left argument negates `det2`. -/
theorem det2_neg_left (u v : EuclideanSpace ℝ (Fin 2)) : det2 (-u) v = -det2 u v := by
  simp only [det2_apply, PiLp.neg_apply]; ring

/-- Negating the right argument negates `det2`. -/
theorem det2_neg_right (u v : EuclideanSpace ℝ (Fin 2)) : det2 u (-v) = -det2 u v := by
  simp only [det2_apply, PiLp.neg_apply]; ring

/-- `det2` vanishes when its left argument is zero. -/
theorem det2_zero_left (v : EuclideanSpace ℝ (Fin 2)) : det2 0 v = 0 := by
  simp only [det2_apply, PiLp.zero_apply]; ring

/-- `det2` vanishes when its right argument is zero. -/
theorem det2_zero_right (u : EuclideanSpace ℝ (Fin 2)) : det2 u 0 = 0 := by
  simp only [det2_apply, PiLp.zero_apply]; ring

/-- Additivity of `det2` in its left argument. -/
theorem det2_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by simp only [det2_apply, PiLp.add_apply]; ring

/-- Additivity of `det2` in its right argument. -/
theorem det2_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by simp only [det2_apply, PiLp.add_apply]; ring

/-- Subtractivity of `det2` in its left argument. -/
theorem det2_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by simp only [det2_apply, PiLp.sub_apply]; ring

/-- Subtractivity of `det2` in its right argument. -/
theorem det2_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by simp only [det2_apply, PiLp.sub_apply]; ring

/-- Scalar homogeneity of `det2` in its left argument. -/
theorem det2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (c • u) v = c * det2 u v := by simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `det2` in its right argument. -/
theorem det2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u (c • v) = c * det2 u v := by simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `det2 u ·` as a continuous linear functional on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def det2CLM (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  u 0 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 - u 1 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0

/-- Evaluation of `det2CLM u`. -/
@[simp, grind =]
theorem det2CLM_apply (u x : EuclideanSpace ℝ (Fin 2)) : det2CLM u x = det2 u x := by
  simp [det2CLM, det2_apply, PiLp.proj_apply]

/-- `det2 · v` as a continuous linear functional on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def det2RightCLM (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  v 1 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 - v 0 • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-- Evaluation of `det2RightCLM v`. -/
@[simp, grind =]
theorem det2RightCLM_apply (v x : EuclideanSpace ℝ (Fin 2)) : det2RightCLM v x = det2 x v := by
  simp only [det2RightCLM, sub_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, det2_apply]; ring

/-- Continuity of `det2 · v`. -/
theorem continuous_det2_left (v : EuclideanSpace ℝ (Fin 2)) : Continuous (fun u => det2 u v) := by
  have heq : (fun u => det2 u v) = fun u => det2RightCLM v u := by ext u; simp
  rw [heq]; exact (det2RightCLM v).continuous

/-- Continuity of `det2 u ·`. -/
theorem continuous_det2_right (u : EuclideanSpace ℝ (Fin 2)) : Continuous (fun v => det2 u v) := by
  have heq : (fun v => det2 u v) = fun v => det2CLM u v := by ext v; simp
  rw [heq]; exact (det2CLM u).continuous

/-- Cramer's basis expansion in `EuclideanSpace ℝ (Fin 2)`:
`det2 u v • x = det2 x v • u + det2 u x • v`. -/
theorem det2_smul_eq (u v x : EuclideanSpace ℝ (Fin 2)) :
    det2 u v • x = det2 x v • u + det2 u x • v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, det2_apply] <;> ring

/-- Two-dimensional Plücker / Grassmann determinant identity. -/
theorem det2_mul_det2_eq (u v x y : EuclideanSpace ℝ (Fin 2)) :
    det2 u v * det2 x y = det2 x v * det2 u y - det2 u x * det2 y v := by
  have h := congrArg (fun z => det2 z y) (det2_smul_eq u v x)
  rw [det2_smul_left, det2_add_left, det2_smul_left, det2_smul_left, det2_swap v y] at h
  linarith

/-- If `det2 u v ≠ 0`, any vector `x` with `det2 u x = 0` and `det2 x v = 0` is zero. -/
theorem eq_zero_of_det2_eq_zero {u v x : EuclideanSpace ℝ (Fin 2)}
    (huv : det2 u v ≠ 0) (hux : det2 u x = 0) (hvx : det2 x v = 0) : x = 0 := by
  have h := det2_smul_eq u v x
  rw [hux, hvx, zero_smul, zero_smul, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left huv

/-- The closed salient sector between `u` and `v`: `{x | 0 ≤ det2 u x ∧ 0 ≤ det2 x v}`. -/
@[expose] def closedSector (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ det2 u x ∧ 0 ≤ det2 x v}

/-- Definitional unfolding of `closedSector`. -/
theorem closedSector_def (u v : EuclideanSpace ℝ (Fin 2)) :
    closedSector u v = {x | 0 ≤ det2 u x ∧ 0 ≤ det2 x v} := rfl

/-- Membership characterization for `closedSector`. -/
@[simp, grind =]
theorem mem_closedSector_iff (u v x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ closedSector u v ↔ 0 ≤ det2 u x ∧ 0 ≤ det2 x v := Iff.rfl

/-- The open salient sector between `u` and `v`: `{x | 0 < det2 u x ∧ 0 < det2 x v}`. -/
@[expose] def openSector (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < det2 u x ∧ 0 < det2 x v}

/-- Definitional unfolding of `openSector`. -/
theorem openSector_def (u v : EuclideanSpace ℝ (Fin 2)) :
    openSector u v = {x | 0 < det2 u x ∧ 0 < det2 x v} := rfl

/-- Membership characterization for `openSector`. -/
@[simp, grind =]
theorem mem_openSector_iff (u v x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSector u v ↔ 0 < det2 u x ∧ 0 < det2 x v := Iff.rfl

/-- The open sector is contained in the closed sector. -/
theorem openSector_subset_closedSector (u v : EuclideanSpace ℝ (Fin 2)) :
    openSector u v ⊆ closedSector u v := fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- Every `closedSector u v` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_closedSector (u v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.IsConvexPolyhedron (closedSector u v) := by
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨2, ![(-det2CLM u).toContinuousAffineMap, (-det2RightCLM v).toContinuousAffineMap], ?_⟩
  ext x
  simp only [mem_closedSector_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change 0 ≤ det2 u x ∧ 0 ≤ det2 x v ↔ -det2CLM u x ≤ 0 ∧ -det2RightCLM v x ≤ 0
  simp

/-- Every `closedSector u v` is closed. -/
theorem isClosed_closedSector (u v : EuclideanSpace ℝ (Fin 2)) : IsClosed (closedSector u v) :=
  (isConvexPolyhedron_closedSector u v).isClosed

/-- Every `closedSector u v` is convex. -/
theorem convex_closedSector (u v : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (closedSector u v) :=
  (isConvexPolyhedron_closedSector u v).convex

/-- Every `openSector u v` is an open polyhedron (`IsOpenPolyhedron`). -/
theorem isOpenPolyhedron_openSector (u v : EuclideanSpace ℝ (Fin 2)) :
    IsOpenPolyhedron (openSector u v) := by
  rw [isOpenPolyhedron_def]
  refine ⟨2, ![(-det2CLM u).toContinuousAffineMap, (-det2RightCLM v).toContinuousAffineMap], ?_⟩
  ext x
  simp only [mem_openSector_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change 0 < det2 u x ∧ 0 < det2 x v ↔ -det2CLM u x < 0 ∧ -det2RightCLM v x < 0
  simp

/-- Every `openSector u v` is open. -/
theorem isOpen_openSector (u v : EuclideanSpace ℝ (Fin 2)) : IsOpen (openSector u v) :=
  (isOpenPolyhedron_openSector u v).isOpen

/-- Every `openSector u v` is convex. -/
theorem convex_openSector (u v : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (openSector u v) :=
  (isOpenPolyhedron_openSector u v).convex

/-- The origin belongs to `closedSector u v`. -/
theorem zero_mem_closedSector (u v : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedSector u v := by
  simp only [mem_closedSector_iff, det2_zero_right, det2_zero_left, le_refl, and_self]

/-- The left bounding ray `u` lies in `closedSector u v` when `0 ≤ det2 u v`. -/
theorem left_mem_closedSector {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 ≤ det2 u v) :
    u ∈ closedSector u v := ⟨by rw [det2_self], huv⟩

/-- The right bounding ray `v` lies in `closedSector u v` when `0 ≤ det2 u v`. -/
theorem right_mem_closedSector {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 ≤ det2 u v) :
    v ∈ closedSector u v := ⟨huv, by rw [det2_self]⟩

/-- `closedSector u v` is closed under nonnegative scaling. -/
theorem smul_mem_closedSector {u v x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedSector u v)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ closedSector u v :=
  ⟨by rw [det2_smul_right]; exact mul_nonneg ht hx.1,
   by rw [det2_smul_left]; exact mul_nonneg ht hx.2⟩

/-- `openSector u v` is closed under positive scaling. -/
theorem smul_mem_openSector {u v x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openSector u v)
    {t : ℝ} (ht : 0 < t) : t • x ∈ openSector u v :=
  ⟨by rw [det2_smul_right]; exact mul_pos ht hx.1,
   by rw [det2_smul_left]; exact mul_pos ht hx.2⟩

private theorem det2_conic_repr {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 < det2 u v)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x = (det2 x v / det2 u v) • u + (det2 u x / det2 u v) • v := by
  have hinv := congrArg (fun z => (det2 u v)⁻¹ • z) (det2_smul_eq u v x)
  rw [smul_smul, inv_mul_cancel₀ huv.ne', one_smul, smul_add, smul_smul, smul_smul,
    ← div_eq_inv_mul, ← div_eq_inv_mul] at hinv
  exact hinv

/-- When `0 < det2 u v`, `closedSector u v` is the nonnegative conic hull of `u` and `v`. -/
theorem mem_closedSector_iff_exists_nonneg_smul {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : 0 < det2 u v) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ closedSector u v ↔ ∃ (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ x = a • u + b • v := by
  refine ⟨fun ⟨hux, hxv⟩ => ⟨_, _, div_nonneg hxv huv.le, div_nonneg hux huv.le,
    det2_conic_repr huv x⟩, fun ⟨a, b, ha, hb, hx⟩ => ?_⟩
  subst hx
  refine ⟨?_, ?_⟩
  · rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
    exact mul_nonneg hb huv.le
  · rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
    exact mul_nonneg ha huv.le

/-- When `0 < det2 u v`, `openSector u v` is the strictly positive conic hull of `u` and `v`. -/
theorem mem_openSector_iff_exists_pos_smul {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : 0 < det2 u v) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSector u v ↔ ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧ x = a • u + b • v := by
  refine ⟨fun ⟨hux, hxv⟩ => ⟨_, _, div_pos hxv huv, div_pos hux huv,
    det2_conic_repr huv x⟩, fun ⟨a, b, ha, hb, hx⟩ => ?_⟩
  subst hx
  refine ⟨?_, ?_⟩
  · rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
    exact mul_pos hb huv
  · rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
    exact mul_pos ha huv

/-- When `0 < det2 u v`, the bisector sum `u + v` lies in `openSector u v`. -/
theorem add_mem_openSector {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 < det2 u v) :
    u + v ∈ openSector u v :=
  ⟨by rwa [det2_add_right, det2_self, zero_add], by rwa [det2_add_left, det2_self, add_zero]⟩

/-- When `0 < det2 u v`, `openSector u v` is nonempty. -/
theorem nonempty_openSector {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 < det2 u v) :
    (openSector u v).Nonempty := ⟨u + v, add_mem_openSector huv⟩

/-- When `0 < det2 u v`, the closure of `openSector u v` equals `closedSector u v`. -/
theorem closure_openSector {u v : EuclideanSpace ℝ (Fin 2)} (huv : 0 < det2 u v) :
    closure (openSector u v) = closedSector u v := by
  refine Subset.antisymm
    ((isClosed_closedSector u v).closure_subset_iff.mpr (openSector_subset_closedSector u v)) ?_
  intro x hx
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => x + (1 / ((n : ℝ) + 1)) • (u + v)
  have hmem : ∀ n : ℕ, seq n ∈ openSector u v := fun n => by
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hadd := add_mem_openSector huv
    have hseq : seq n = x + (1 / ((n : ℝ) + 1)) • (u + v) := rfl
    exact ⟨by rw [hseq, det2_add_right, det2_smul_right]
              exact add_pos_of_nonneg_of_pos hx.1 (mul_pos ht hadd.1),
           by rw [hseq, det2_add_left, det2_smul_left]
              exact add_pos_of_nonneg_of_pos hx.2 (mul_pos ht hadd.2)⟩
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 x) := by
    simpa [seq] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (u + v))
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Splitting/merging two adjacent salient sectors: if `0 < det2 u₀ u₁`, `0 < det2 u₁ u₂`, and
`0 ≤ det2 u₀ u₂`, then `closedSector u₀ u₁ ∪ closedSector u₁ u₂ = closedSector u₀ u₂`. -/
theorem closedSector_union_closedSector {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (h01 : 0 < det2 u₀ u₁) (h12 : 0 < det2 u₁ u₂) (h02 : 0 ≤ det2 u₀ u₂) :
    closedSector u₀ u₁ ∪ closedSector u₁ u₂ = closedSector u₀ u₂ := by
  ext x; simp only [Set.mem_union, mem_closedSector_iff]
  constructor
  · rintro (⟨hux, hxu⟩ | ⟨hux, hxu⟩)
    · refine ⟨hux, ?_⟩
      have h := congrArg (fun z => det2 z u₂) (det2_smul_eq u₀ u₁ x)
      rw [det2_smul_left, det2_add_left, det2_smul_left, det2_smul_left] at h
      have := add_nonneg (mul_nonneg hxu h02) (mul_nonneg hux h12.le); nlinarith
    · refine ⟨?_, hxu⟩
      have h := congrArg (fun z => det2 u₀ z) (det2_smul_eq u₁ u₂ x)
      rw [det2_smul_right, det2_add_right, det2_smul_right, det2_smul_right] at h
      have := add_nonneg (mul_nonneg hxu h01.le) (mul_nonneg hux h02); nlinarith
  · rintro ⟨h0x, hx2⟩
    rcases le_total 0 (det2 u₁ x) with h1x | hx1
    · exact Or.inr ⟨h1x, hx2⟩
    · refine Or.inl ⟨h0x, ?_⟩; rw [det2_swap]; linarith

/-- The continuous linear functional on `EuclideanSpace ℝ (Fin 2)` sending `u ↦ c₁` and `v ↦ c₂`
when `det2 u v ≠ 0`. -/
@[expose] noncomputable def sectorLinear (u v : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (det2 u v)⁻¹ • (c₁ • det2RightCLM v + c₂ • det2CLM u)

/-- Definitional unfolding of `sectorLinear`. -/
theorem sectorLinear_def (u v : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) :
    sectorLinear u v c₁ c₂ = (det2 u v)⁻¹ • (c₁ • det2RightCLM v + c₂ • det2CLM u) := rfl

/-- Pointwise evaluation formula for `sectorLinear`. -/
@[simp, grind =]
theorem sectorLinear_apply (u v : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sectorLinear u v c₁ c₂ x = (c₁ * det2 x v + c₂ * det2 u x) / det2 u v := by
  simp only [sectorLinear, smul_apply, add_apply,
    det2RightCLM_apply, det2CLM_apply, smul_eq_mul, div_eq_inv_mul]

/-- `sectorLinear u v c₁ c₂` evaluates to `c₁` at `u` when `det2 u v ≠ 0`. -/
theorem sectorLinear_apply_left {u v : EuclideanSpace ℝ (Fin 2)} (huv : det2 u v ≠ 0)
    (c₁ c₂ : ℝ) : sectorLinear u v c₁ c₂ u = c₁ := by
  rw [sectorLinear_apply, det2_self, mul_zero, add_zero, mul_div_cancel_right₀ c₁ huv]

/-- `sectorLinear u v c₁ c₂` evaluates to `c₂` at `v` when `det2 u v ≠ 0`. -/
theorem sectorLinear_apply_right {u v : EuclideanSpace ℝ (Fin 2)} (huv : det2 u v ≠ 0)
    (c₁ c₂ : ℝ) : sectorLinear u v c₁ c₂ v = c₂ := by
  rw [sectorLinear_apply, det2_self, mul_zero, zero_add, mul_div_cancel_right₀ c₂ huv]

/-- Evaluation of `sectorLinear u v c₁ c₂` on a linear combination `a • u + b • v`. -/
theorem sectorLinear_apply_smul_add_smul {u v : EuclideanSpace ℝ (Fin 2)} (huv : det2 u v ≠ 0)
    (c₁ c₂ a b : ℝ) : sectorLinear u v c₁ c₂ (a • u + b • v) = a * c₁ + b * c₂ := by
  rw [map_add, map_smul, map_smul, sectorLinear_apply_left huv, sectorLinear_apply_right huv,
    smul_eq_mul, smul_eq_mul]

/-- Uniqueness of continuous linear functionals on `EuclideanSpace ℝ (Fin 2)` determined by
their values on `u` and `v` when `det2 u v ≠ 0`. -/
theorem continuousLinearMap_eq_sectorLinear {u v : EuclideanSpace ℝ (Fin 2)} (huv : det2 u v ≠ 0)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : L = sectorLinear u v (L u) (L v) := by
  ext x
  have h := congrArg L (det2_smul_eq u v x)
  rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  rw [sectorLinear_apply, eq_div_iff huv]; linarith

end Det2AndSectors

section PlanarRayOrdering

/-- Quarter-turn rotation of `e : EuclideanSpace ℝ (Fin 2)` with coordinates `(e 1, -e 0)`,
so that `inner ℝ e (perpLeft e) = 0` and `det2 (perpLeft e) x = inner ℝ e x`. -/
@[expose] noncomputable def perpLeft (e : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![e 1, -e 0]

/-- First coordinate of `perpLeft e`. -/
@[simp]
theorem perpLeft_apply_zero (e : EuclideanSpace ℝ (Fin 2)) : perpLeft e 0 = e 1 := rfl

/-- Second coordinate of `perpLeft e`. -/
@[simp]
theorem perpLeft_apply_one (e : EuclideanSpace ℝ (Fin 2)) : perpLeft e 1 = -e 0 := by
  simp [perpLeft]

/-- `perpLeft e` is orthogonal to `e` on the right. -/
theorem inner_perpLeft_right (e : EuclideanSpace ℝ (Fin 2)) : inner ℝ e (perpLeft e) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, perpLeft_apply_zero, perpLeft_apply_one]
  ring

/-- `perpLeft e` is orthogonal to `e` on the left. -/
theorem inner_perpLeft_left (e : EuclideanSpace ℝ (Fin 2)) : inner ℝ (perpLeft e) e = 0 := by
  rw [real_inner_comm, inner_perpLeft_right]

/-- `det2 (perpLeft e) e = ‖e‖ ^ 2`. -/
theorem det2_perpLeft_self (e : EuclideanSpace ℝ (Fin 2)) : det2 (perpLeft e) e = ‖e‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, det2_apply]
  simp only [Fin.isValue, perpLeft_apply_zero, perpLeft_apply_one]; ring

/-- For nonzero `e`, `det2 (perpLeft e) e > 0`. -/
theorem det2_perpLeft_right {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0) :
    0 < det2 (perpLeft e) e := by
  rw [det2_perpLeft_self]; exact sq_pos_of_pos (norm_pos_iff.mpr he)

/-- For nonzero `e`, `perpLeft e ≠ 0`. -/
theorem perpLeft_ne_zero {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0) : perpLeft e ≠ 0 := by
  intro h; have hpos := det2_perpLeft_right he
  rw [h, det2_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- `det2 (perpLeft e) x = inner ℝ e x`. -/
theorem det2_perpLeft_apply (e x : EuclideanSpace ℝ (Fin 2)) :
    det2 (perpLeft e) x = inner ℝ e x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, det2_apply]
  simp only [Fin.isValue, perpLeft_apply_zero, perpLeft_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- `det2 x (-perpLeft e) = inner ℝ e x`. -/
theorem det2_apply_neg_perpLeft (e x : EuclideanSpace ℝ (Fin 2)) :
    det2 x (-perpLeft e) = inner ℝ e x := by
  rw [det2_neg_right, ← det2_swap, det2_perpLeft_apply]

/-- `det2 x e = inner ℝ (perpLeft e) x`. -/
theorem det2_apply_self (e x : EuclideanSpace ℝ (Fin 2)) :
    det2 x e = inner ℝ (perpLeft e) x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, det2_apply]
  simp only [Fin.isValue, perpLeft_apply_zero, perpLeft_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- `closedSector (perpLeft e) (-perpLeft e)` is the closed half-plane `{x | 0 ≤ inner ℝ e x}`. -/
theorem closedSector_perpLeft_neg_perpLeft (e : EuclideanSpace ℝ (Fin 2)) :
    closedSector (perpLeft e) (-perpLeft e) = {x | 0 ≤ inner ℝ e x} := by
  ext x; simp only [mem_closedSector_iff, det2_perpLeft_apply, det2_apply_neg_perpLeft,
    Set.mem_ofPred_eq, and_self]

/-- `openSector (perpLeft e) (-perpLeft e)` is the open half-plane `{x | 0 < inner ℝ e x}`. -/
theorem openSector_perpLeft_neg_perpLeft (e : EuclideanSpace ℝ (Fin 2)) :
    openSector (perpLeft e) (-perpLeft e) = {x | 0 < inner ℝ e x} := by
  ext x; simp only [mem_openSector_iff, det2_perpLeft_apply, det2_apply_neg_perpLeft,
    Set.mem_ofPred_eq, and_self]

/-- Any continuous linear functional on `EuclideanSpace ℝ (Fin 2)` vanishing at a nonzero vector
`u` is a scalar multiple of `det2 u ·`. -/
theorem continuousLinearMap_eq_smul_det2CLM_of_apply_eq_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hLu : L u = 0) :
    ∃ c : ℝ, ∀ x, L x = c * det2 u x := by
  have huv : det2 u (perpLeft u) ≠ 0 := by
    rw [det2_swap]; exact neg_ne_zero.mpr (det2_perpLeft_right hu).ne'
  refine ⟨L (perpLeft u) / det2 u (perpLeft u), fun x => ?_⟩
  have h := congrArg L (det2_smul_eq u (perpLeft u) x)
  rw [map_smul, map_add, map_smul, map_smul, hLu, smul_zero, zero_add,
    smul_eq_mul, smul_eq_mul] at h
  rw [div_mul_eq_mul_div, eq_div_iff huv]; linarith

/-- Cotangent slope ratio `-(inner ℝ (perpLeft e) x) / inner ℝ e x` ordering rays in the open
half-plane `{x | 0 < inner ℝ e x}`. -/
@[expose] noncomputable def raySlope (e x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(inner ℝ (perpLeft e) x) / inner ℝ e x

/-- Definitional unfolding of `raySlope`. -/
theorem raySlope_def (e x : EuclideanSpace ℝ (Fin 2)) :
    raySlope e x = -(inner ℝ (perpLeft e) x) / inner ℝ e x := rfl

/-- Evaluation formula for `raySlope`. -/
@[simp, grind =]
theorem raySlope_apply (e x : EuclideanSpace ℝ (Fin 2)) :
    raySlope e x = -(inner ℝ (perpLeft e) x) / inner ℝ e x := rfl

private theorem norm_sq_mul_det2_eq {e : EuclideanSpace ℝ (Fin 2)}
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖e‖ ^ 2 * det2 x y =
      inner ℝ (perpLeft e) x * inner ℝ e y - inner ℝ e x * inner ℝ (perpLeft e) y := by
  have h := det2_mul_det2_eq (perpLeft e) e x y
  rw [det2_perpLeft_self, det2_perpLeft_apply, det2_perpLeft_apply,
    det2_apply_self e x, det2_apply_self e y] at h
  linarith

/-- On `{x | 0 < inner ℝ e x}`, `0 < det2 x y` iff `raySlope e x < raySlope e y`. -/
theorem det2_pos_iff_raySlope_lt {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : 0 < inner ℝ e x) (hy : 0 < inner ℝ e y) :
    0 < det2 x y ↔ raySlope e x < raySlope e y := by
  have hnorm : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hpl := norm_sq_mul_det2_eq (e := e) x y
  rw [raySlope_apply, raySlope_apply, div_lt_div_iff₀ hx hy]
  constructor
  · intro hdet; have := mul_pos hnorm hdet; linarith
  · intro hlt; exact pos_of_mul_pos_right (by linarith : 0 < ‖e‖ ^ 2 * det2 x y) hnorm.le

/-- On `{x | 0 < inner ℝ e x}`, `det2 x y = 0` iff `raySlope e x = raySlope e y`. -/
theorem det2_eq_zero_iff_raySlope_eq {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : 0 < inner ℝ e x) (hy : 0 < inner ℝ e y) :
    det2 x y = 0 ↔ raySlope e x = raySlope e y := by
  have hnorm : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hpl := norm_sq_mul_det2_eq (e := e) x y
  rw [raySlope_apply, raySlope_apply, div_eq_div_iff hx.ne' hy.ne']
  constructor
  · intro hdet; rw [hdet, mul_zero] at hpl; linarith
  · intro heq
    exact (mul_eq_zero.mp (by linarith : ‖e‖ ^ 2 * det2 x y = 0)).resolve_left hnorm.ne'

/-- Two vectors in `{x | 0 < inner ℝ e x}` with `det2 x y = 0` are positive scalar multiples of
each other. -/
theorem exists_pos_smul_of_det2_eq_zero {e : EuclideanSpace ℝ (Fin 2)}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : 0 < inner ℝ e x) (hy : 0 < inner ℝ e y)
    (hdet : det2 x y = 0) : ∃ t : ℝ, 0 < t ∧ y = t • x := by
  refine ⟨inner ℝ e y / inner ℝ e x, div_pos hy hx, ?_⟩
  have h := det2_smul_eq (perpLeft e) x y
  rw [det2_perpLeft_apply, det2_swap y x, hdet, neg_zero, zero_smul, zero_add,
    det2_perpLeft_apply] at h
  have hinv := congrArg (fun z => (inner ℝ e x)⁻¹ • z) h
  simpa [inv_smul_smul₀ hx.ne', smul_smul, div_eq_inv_mul] using hinv

private theorem iUnion_fin_succ_eq_union {α : Type*} (k : ℕ) (F : Fin (k + 2) → Set α) :
    (⋃ j : Fin (k + 2), F j) = (⋃ j : Fin (k + 1), F j.castSucc) ∪ F (Fin.last (k + 1)) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨j, hj⟩ => ?_,
    fun h => h.elim (fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩) (fun h => ⟨Fin.last (k + 1), h⟩)⟩
  revert hj
  exact Fin.lastCases (fun hj => Or.inr hj) (fun j' hj => Or.inl ⟨j', hj⟩) j

private theorem iUnion_closedSector_prefix {e : EuclideanSpace ℝ (Fin 2)}
    {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ)) :
    ∀ (k : ℕ) (hk : k < m),
      (⋃ j : Fin (k + 1),
        closedSector (u ⟨j.1, by omega⟩) (u ⟨j.1 + 1, by omega⟩)) =
      closedSector (u 0) (u ⟨k + 1, by omega⟩) := by
  intro k
  induction k with
  | zero => intro hk; ext x; simp
  | succ k ih =>
    intro hk
    rw [iUnion_fin_succ_eq_union]
    have hcast :
        (⋃ j : Fin (k + 1),
          closedSector (u ⟨j.castSucc.1, by omega⟩) (u ⟨j.castSucc.1 + 1, by omega⟩)) =
        closedSector (u 0) (u ⟨k + 1, by omega⟩) := by
      simpa only [Fin.val_castSucc] using ih (Nat.lt_of_succ_lt hk)
    rw [hcast]
    have h01 : 0 < det2 (u 0) (u ⟨k + 1, by omega⟩) := by
      rw [hu0, det2_perpLeft_apply]; exact hinner ⟨k + 1, by omega⟩ (Nat.succ_pos k) hk
    have h02 : 0 ≤ det2 (u 0) (u ⟨k + 2, by omega⟩) := by
      by_cases hlast : k + 2 = m
      · have heq : (⟨k + 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hlast
        rw [heq, hu0, hum, det2_perpLeft_apply, inner_neg_right, inner_perpLeft_right, neg_zero]
      · rw [hu0, det2_perpLeft_apply]
        exact (hinner ⟨k + 2, by omega⟩ (Nat.succ_pos (k + 1)) (lt_of_le_of_ne hk hlast)).le
    exact closedSector_union_closedSector h01 (hdet ⟨k + 1, hk⟩) h02

/-- The sectors of any half-plane ray fan cover `{x | 0 ≤ inner ℝ e x}`. -/
theorem iUnion_closedSector_eq_halfPlane {e : EuclideanSpace ℝ (Fin 2)}
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ)) :
    (⋃ i : Fin m, closedSector (u i.castSucc) (u i.succ)) = {x | 0 ≤ inner ℝ e x} := by
  have hpref := iUnion_closedSector_prefix u hu0 hum hinner hdet (m - 1) (by omega)
  have hlast : (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (Nat.sub_add_cancel hm)
  rw [hlast, hu0, hum, closedSector_perpLeft_neg_perpLeft] at hpref
  rw [← hpref]; ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, ?_⟩, fun ⟨j, hj⟩ => ⟨⟨j.1, by omega⟩, ?_⟩⟩
  · have hc : u ⟨i.1, by omega⟩ = u i.castSucc := rfl
    have hs : u ⟨i.1 + 1, by omega⟩ = u i.succ := rfl
    rwa [hc, hs]
  · have hc : u ⟨j.1, by omega⟩ = u (⟨j.1, by omega⟩ : Fin m).castSucc := rfl
    have hs : u ⟨j.1 + 1, by omega⟩ = u (⟨j.1, by omega⟩ : Fin m).succ := rfl
    rwa [← hc, ← hs]

private theorem two_le_of_sectorFan {e : EuclideanSpace ℝ (Fin 2)}
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ)) : 2 ≤ m := by
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  have h0 := hdet 0
  have h0' : u (0 : Fin 1).castSucc = u 0 := rfl
  have h1' : u (0 : Fin 1).succ = u (Fin.last 1) := rfl
  rw [h0', h1', hu0, hum, det2_neg_right, det2_self, neg_zero] at h0
  exact lt_irrefl 0 h0

private theorem raySlope_lt_of_interior {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ)) :
    ∀ (b : ℕ) (hb : b < m) (a : ℕ), 0 < a → ∀ (hab : a < b),
      raySlope e (u ⟨a, Nat.lt_succ_of_lt (hab.trans hb)⟩) <
        raySlope e (u ⟨b, Nat.lt_succ_of_lt hb⟩) := by
  intro b
  induction b with
  | zero => intro _ a _ hab; omega
  | succ b ih =>
    intro hb a ha0 hab
    have hb0 : 0 < b := lt_of_lt_of_le ha0 (Nat.lt_succ_iff.mp hab)
    have hlt_succ : raySlope e (u ⟨b, by omega⟩) < raySlope e (u ⟨b + 1, by omega⟩) :=
      (det2_pos_iff_raySlope_lt he (hinner ⟨b, by omega⟩ hb0 (Nat.lt_of_succ_lt hb))
        (hinner ⟨b + 1, by omega⟩ (Nat.succ_pos b) hb)).mp (hdet ⟨b, Nat.lt_of_succ_lt hb⟩)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact (ih (Nat.lt_of_succ_lt hb) a ha0 hlt).trans hlt_succ
    · exact hlt_succ

private theorem sectorFan_det2_pos_of_lt {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    {r s : Fin (m + 1)} (hrs : r < s) (hnot : ¬ (r = 0 ∧ s = Fin.last m)) :
    0 < det2 (u r) (u s) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hs2 : s.1 < m := lt_of_le_of_ne (Fin.is_le s) (fun h => hnot ⟨rfl, Fin.ext h⟩)
    rw [hu0, det2_perpLeft_apply]; exact hinner s hrs hs2
  · by_cases hslast : s = Fin.last m
    · subst hslast
      rw [hum, det2_apply_neg_perpLeft]
      exact hinner r (Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))) hrs
    · have hr1 : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
      have hs2 : s.1 < m := lt_of_le_of_ne (Fin.is_le s) (fun h => hslast (Fin.ext h))
      exact (det2_pos_iff_raySlope_lt he (hinner r hr1 (by omega)) (hinner s (by omega) hs2)).mpr
        (raySlope_lt_of_interior he u hinner hdet s.1 hs2 r.1 hr1 hrs)

/-- Any two rays `u r` and `u s` with `r ≤ s` in a half-plane sector fan satisfy
`0 ≤ det2 (u r) (u s)`. -/
theorem sectorFan_det2_nonneg_of_le {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    {r s : Fin (m + 1)} (hrs : r ≤ s) : 0 ≤ det2 (u r) (u s) := by
  rcases hrs.lt_or_eq with hlt | rfl
  · by_cases hpair : r = 0 ∧ s = Fin.last m
    · rw [hpair.1, hpair.2, hu0, hum, det2_neg_right, det2_self, neg_zero]
    · exact (sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet hlt hpair).le
  · rw [det2_self]

private theorem sectorFan_ray_ne_zero {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (r : Fin (m + 1)) : u r ≠ 0 := by
  by_cases hr0 : r = 0
  · rw [hr0, hu0]; exact perpLeft_ne_zero he
  · by_cases hrlast : r = Fin.last m
    · rw [hrlast, hum]; exact neg_ne_zero.mpr (perpLeft_ne_zero he)
    · intro hzero
      have hpos := hinner r (Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h)))
        (lt_of_le_of_ne (Fin.is_le r) (fun h => hrlast (Fin.ext h)))
      rw [hzero, inner_zero_right] at hpos; exact lt_irrefl 0 hpos

/-- Any nonzero continuous linear functional vanishing along one of the rays `u r` of a half-plane
sector fan has constant strict sign on each open sector `openSector (u i.castSucc) (u i.succ)`. -/
theorem linearFunctional_const_sign_on_openSector {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hL : L ≠ 0)
    {r : Fin (m + 1)} (hLr : L (u r) = 0) (i : Fin m) :
    (∀ x ∈ openSector (u i.castSucc) (u i.succ), 0 < L x) ∨
      (∀ x ∈ openSector (u i.castSucc) (u i.succ), L x < 0) := by
  have hm2 : 2 ≤ m := two_le_of_sectorFan hm u hu0 hum hdet
  obtain ⟨c, hc⟩ := continuousLinearMap_eq_smul_det2CLM_of_apply_eq_zero
    (sectorFan_ray_ne_zero he u hu0 hum hinner r) L hLr
  have hc_ne : c ≠ 0 := fun hc0 => hL (by ext x; rw [hc x, hc0, zero_mul, zero_apply])
  have hsign : (∀ x ∈ openSector (u i.castSucc) (u i.succ), 0 < det2 (u r) x) ∨
      (∀ x ∈ openSector (u i.castSucc) (u i.succ), det2 (u r) x < 0) := by
    rcases le_or_gt r.1 i.1 with hle | hgt
    · left; intro x hx
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_openSector_iff_exists_pos_smul (hdet i) x).mp hx
      have h1_nonneg := sectorFan_det2_nonneg_of_le he u hu0 hum hinner hdet
        (Fin.le_def.mpr hle : r ≤ i.castSucc)
      have h2_nonneg := sectorFan_det2_nonneg_of_le he u hu0 hum hinner hdet
        (Fin.le_def.mpr (Nat.le_succ_of_le hle) : r ≤ i.succ)
      have hsum_pos : 0 < a * det2 (u r) (u i.castSucc) + b * det2 (u r) (u i.succ) := by
        by_cases hpair : r = 0 ∧ i.succ = Fin.last m
        · have hr0 : r.1 = 0 := congrArg Fin.val hpair.1
          have hisucc : i.1 + 1 = m := by
            have := congrArg Fin.val hpair.2; simpa [Fin.val_succ, Fin.val_last] using this
          have h1_pos := sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet
            (r := r) (s := i.castSucc)
            (Fin.lt_def.mpr (by simp [hr0]; omega))
            (fun ⟨_, hlast⟩ => by
              have := congrArg Fin.val hlast; simp [Fin.val_last] at this; omega)
          exact add_pos_of_pos_of_nonneg (mul_pos ha h1_pos) (mul_nonneg hb.le h2_nonneg)
        · have h2_pos := sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet (r := r) (s := i.succ)
            (Fin.lt_def.mpr (Nat.lt_succ_of_le hle)) hpair
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h1_nonneg) (mul_pos hb h2_pos)
      rw [det2_add_right, det2_smul_right, det2_smul_right]
      exact hsum_pos
    · right; intro x hx
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_openSector_iff_exists_pos_smul (hdet i) x).mp hx
      have h1_nonneg := sectorFan_det2_nonneg_of_le he u hu0 hum hinner hdet
        (Fin.le_def.mpr hgt.le : i.castSucc ≤ r)
      have h2_nonneg := sectorFan_det2_nonneg_of_le he u hu0 hum hinner hdet
        (Fin.le_def.mpr (Nat.succ_le_of_lt hgt) : i.succ ≤ r)
      have hsum_pos : 0 < a * det2 (u i.castSucc) (u r) + b * det2 (u i.succ) (u r) := by
        by_cases hpair : i.castSucc = 0 ∧ r = Fin.last m
        · have hi0 : i.1 = 0 := congrArg Fin.val hpair.1
          have hrm : r.1 = m := congrArg Fin.val hpair.2
          have h2_pos := sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet (r := i.succ) (s := r)
            (Fin.lt_def.mpr (by simp [hi0, hrm]; omega))
            (fun ⟨h0, _⟩ => by have := congrArg Fin.val h0; simp at this)
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le h1_nonneg) (mul_pos hb h2_pos)
        · have h1_pos := sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet
            (r := i.castSucc) (s := r)
            (Fin.lt_def.mpr hgt) hpair
          exact add_pos_of_pos_of_nonneg (mul_pos ha h1_pos) (mul_nonneg hb.le h2_nonneg)
      rw [det2_add_right, det2_smul_right, det2_smul_right,
        det2_swap (u r) (u i.castSucc), det2_swap (u r) (u i.succ)]
      linarith
  rcases hsign with hpos | hneg <;> rcases lt_trichotomy c 0 with hc_lt | rfl | hc_gt
  · right; intro x hx; rw [hc x]; exact mul_neg_of_neg_of_pos hc_lt (hpos x hx)
  · exact absurd rfl hc_ne
  · left; intro x hx; rw [hc x]; exact mul_pos hc_gt (hpos x hx)
  · left; intro x hx; rw [hc x]; exact mul_pos_of_neg_of_neg hc_lt (hneg x hx)
  · exact absurd rfl hc_ne
  · right; intro x hx; rw [hc x]; exact mul_neg_of_pos_of_neg hc_gt (hneg x hx)

/-- **Half-Plane Sector Decomposition**: for any nonzero `e : EuclideanSpace ℝ (Fin 2)` and any
finite family of vectors `vs : Fin k → EuclideanSpace ℝ (Fin 2)` in `{x | 0 < inner ℝ e x}`,
there exist `m ≥ 1` and rays `u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)` from `perpLeft e` to
`-perpLeft e` partitioning `{x | 0 ≤ inner ℝ e x}` into `m` salient sectors such that every
`vs j` is a positive scalar multiple of an interior ray `u i.succ` and every nonzero continuous
linear functional vanishing at some `vs j` or at `perpLeft e` has constant strict sign on each
open sector. -/
theorem exists_halfPlane_sector_decomposition {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {k : ℕ} (vs : Fin k → EuclideanSpace ℝ (Fin 2)) (hvs : ∀ j, 0 < inner ℝ e (vs j)) :
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
      u 0 = perpLeft e ∧ u (Fin.last m) = -perpLeft e ∧
      (∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r)) ∧
      (∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ)) ∧
      (⋃ i : Fin m, closedSector (u i.castSucc) (u i.succ) = {x | 0 ≤ inner ℝ e x}) ∧
      (∀ j : Fin k, ∃ (i : Fin m) (t : ℝ), 0 < i.succ.1 ∧ i.succ.1 < m ∧ 0 < t ∧
        vs j = t • u i.succ) ∧
      (∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, L ≠ 0 →
        ((∃ j, L (vs j) = 0) ∨ L (perpLeft e) = 0) →
        ∀ i : Fin m, (∀ x ∈ openSector (u i.castSucc) (u i.succ), 0 < L x) ∨
          (∀ x ∈ openSector (u i.castSucc) (u i.succ), L x < 0)) := by
  classical
  let ws : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cons e vs
  have hws : ∀ j : Fin (k + 1), 0 < inner ℝ e (ws j) := fun j =>
    Fin.cases (by dsimp [ws]; rw [Fin.cons_zero, real_inner_self_eq_norm_sq]
                  exact sq_pos_of_pos (norm_pos_iff.mpr he))
      (fun j' => by simpa [ws] using hvs j') j
  let S : Finset ℝ := Finset.univ.image (fun j : Fin (k + 1) => raySlope e (ws j))
  have hS_ne : S.Nonempty := ⟨raySlope e (ws 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  let p : ℕ := S.card
  have hp : 1 ≤ p := Finset.Nonempty.card_pos hS_ne
  let qs : Fin p ↪o ℝ := S.orderEmbOfFin rfl
  have hqs_mem : ∀ a : Fin p, ∃ j : Fin (k + 1), raySlope e (ws j) = qs a := fun a => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl a); exact ⟨j, hj⟩
  let w_int : Fin p → EuclideanSpace ℝ (Fin 2) := fun a => ws (Classical.choose (hqs_mem a))
  have hw_slope : ∀ a : Fin p, raySlope e (w_int a) = qs a :=
    fun a => Classical.choose_spec (hqs_mem a)
  have hw_inner : ∀ a : Fin p, 0 < inner ℝ e (w_int a) := fun a => hws _
  have hw_det : ∀ a b : Fin p, a < b → 0 < det2 (w_int a) (w_int b) := fun a b hab => by
    rw [det2_pos_iff_raySlope_lt he (hw_inner a) (hw_inner b), hw_slope, hw_slope]
    exact qs.lt_iff_lt.mpr hab
  let u : Fin ((p + 1) + 1) → EuclideanSpace ℝ (Fin 2) :=
    Fin.cons (perpLeft e) (Fin.snoc w_int (-perpLeft e))
  have hu0 : u 0 = perpLeft e := Fin.cons_zero _ _
  have hum : u (Fin.last (p + 1)) = -perpLeft e := by
    dsimp [u]
    have hlast : (Fin.last (p + 1) : Fin ((p + 1) + 1)) = (Fin.last p).succ := rfl
    rw [hlast, Fin.cons_succ, Fin.snoc_last]
  have hu_int : ∀ a : Fin p, u a.succ.castSucc = w_int a := fun a => by
    dsimp [u]; rw [Fin.cons_succ, Fin.snoc_castSucc]
  have hinner : ∀ r : Fin ((p + 1) + 1), 0 < r.1 → r.1 < p + 1 → 0 < inner ℝ e (u r) := by
    intro r hr1 hr2; revert hr1 hr2
    refine Fin.cases (fun hr1 _ => by simp at hr1) (fun j _ hr2 => ?_) r
    have hj : j.1 < p := Nat.succ_lt_succ_iff.mp hr2
    have hjeq : j.succ = (⟨j.1, hj⟩ : Fin p).succ.castSucc := Fin.ext rfl
    rw [hjeq, hu_int]; exact hw_inner ⟨j.1, hj⟩
  have hdet : ∀ i : Fin (p + 1), 0 < det2 (u i.castSucc) (u i.succ) := by
    intro i
    refine Fin.cases ?_ (fun b => ?_) i
    · have h1 : (0 : Fin (p + 1)).succ = (⟨0, hp⟩ : Fin p).succ.castSucc := Fin.ext rfl
      rw [Fin.castSucc_zero, hu0, h1, hu_int, det2_perpLeft_apply]; exact hw_inner ⟨0, hp⟩
    · by_cases hbp : b.1 + 1 < p
      · have hs : b.succ.succ = (⟨b.1 + 1, hbp⟩ : Fin p).succ.castSucc := Fin.ext rfl
        rw [hu_int, hs, hu_int]
        exact hw_det b ⟨b.1 + 1, hbp⟩ (Fin.lt_def.mpr (Nat.lt_succ_self b.1))
      · have hlast' : b.succ.succ = Fin.last (p + 1) := Fin.ext (by simp; omega)
        rw [hu_int, hlast', hum, det2_apply_neg_perpLeft]; exact hw_inner b
  have hvs_rays : ∀ j : Fin k, ∃ (i : Fin (p + 1)) (t : ℝ),
      0 < i.succ.1 ∧ i.succ.1 < p + 1 ∧ 0 < t ∧ vs j = t • u i.succ := by
    intro j
    have hrange : raySlope e (ws j.succ) ∈ Set.range qs := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩
    obtain ⟨a, ha⟩ := hrange
    have hdet0 : det2 (w_int a) (vs j) = 0 :=
      (det2_eq_zero_iff_raySlope_eq he (hw_inner a) (hvs j)).mpr (by rw [hw_slope, ha]; rfl)
    obtain ⟨t, ht, hvseq⟩ := exists_pos_smul_of_det2_eq_zero (hw_inner a) (hvs j) hdet0
    have hvseq' : vs j = t • u a.castSucc.succ := by
      rw [show a.castSucc.succ = a.succ.castSucc from Fin.ext rfl, hu_int]; exact hvseq
    exact ⟨a.castSucc, t, by simp, by simp [a.2], ht, hvseq'⟩
  refine ⟨p + 1, by omega, u, hu0, hum, hinner, hdet,
    iUnion_closedSector_eq_halfPlane (by omega) u hu0 hum hinner hdet, hvs_rays, ?_⟩
  intro L hL hvan i
  rcases hvan with ⟨j, hLj⟩ | hLperp
  · obtain ⟨i₀, t, _, _, ht, hvseq⟩ := hvs_rays j
    have hLu : L (u i₀.succ) = 0 := by
      rw [hvseq, map_smul, smul_eq_mul] at hLj; exact (mul_eq_zero.mp hLj).resolve_left ht.ne'
    exact linearFunctional_const_sign_on_openSector he (by omega) u hu0 hum hinner hdet hL hLu i
  · exact linearFunctional_const_sign_on_openSector he (by omega) u hu0 hum hinner hdet hL
      (by rw [hu0]; exact hLperp) i

private theorem sectorFan_overlap_same {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    (ℓ : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), ℓ i (u i.succ) = ℓ ⟨i.1 + 1, hi⟩ (u i.succ))
    {i j : Fin m} {x : EuclideanSpace ℝ (Fin 2)}
    (hxi : x ∈ closedSector (u i.castSucc) (u i.succ))
    (hxj : x ∈ closedSector (u j.castSucc) (u j.succ)) : ℓ i x = ℓ j x := by
  suffices hle : ∀ (i j : Fin m), i ≤ j →
      x ∈ closedSector (u i.castSucc) (u i.succ) →
      x ∈ closedSector (u j.castSucc) (u j.succ) → ℓ i x = ℓ j x by
    rcases le_total i j with hij | hji
    · exact hle i j hij hxi hxj
    · exact (hle j i hji hxj hxi).symm
  intro i j hij hxi hxj
  rcases hij.lt_or_eq with hlt | rfl
  · by_cases hadj_idx : i.1 + 1 = j.1
    · have hi : i.1 + 1 < m := by omega
      have hd2 : 0 ≤ det2 (u i.succ) x := by
        simpa [show j.castSucc = i.succ from Fin.ext hadj_idx.symm] using hxj.1
      have hd0 : det2 x (u i.succ) = 0 := by have := hxi.2; rw [det2_swap] at hd2; linarith
      obtain ⟨a, b, _, _, rfl⟩ := (mem_closedSector_iff_exists_nonneg_smul (hdet i) x).mp hxi
      rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at hd0
      have ha0 : a = 0 := (mul_eq_zero.mp hd0).resolve_right (hdet i).ne'
      rw [ha0, zero_smul, zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← show (⟨i.1 + 1, hi⟩ : Fin m) = j from Fin.ext hadj_idx, hadj i hi]
    · have hgt : i.succ < j.castSucc := by change i.1 + 1 < j.1; omega
      have hpos_det := sectorFan_det2_pos_of_lt he u hu0 hum hinner hdet hgt
        (fun ⟨h0, _⟩ => Nat.succ_ne_zero i.1 (congrArg Fin.val h0))
      have hi_in := hinner i.succ (Nat.succ_pos i.1) (by omega)
      have hj_in := hinner j.castSucc (by change 0 < j.1; omega) j.2
      have hx_in : 0 ≤ inner ℝ e x := by
        have hmem : x ∈ ⋃ k : Fin m, closedSector (u k.castSucc) (u k.succ) :=
          Set.mem_iUnion.mpr ⟨i, hxi⟩
        rwa [iUnion_closedSector_eq_halfPlane hm u hu0 hum hinner hdet] at hmem
      have hdxj : det2 x (u j.castSucc) ≤ 0 := by have := hxj.1; rw [det2_swap] at this; linarith
      have hdix : det2 (u i.succ) x ≤ 0 := by have := hxi.2; rw [det2_swap] at this; linarith
      have hcram := congrArg (fun z => inner ℝ e z) (det2_smul_eq (u i.succ) (u j.castSucc) x)
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right] at hcram
      have := mul_nonpos_of_nonpos_of_nonneg hdxj hi_in.le
      have := mul_nonpos_of_nonpos_of_nonneg hdix hj_in.le
      have := mul_nonneg hpos_det.le hx_in
      have ht1_eq : det2 x (u j.castSucc) * inner ℝ e (u i.succ) = 0 := by linarith
      have ht2_eq : det2 (u i.succ) x * inner ℝ e (u j.castSucc) = 0 := by linarith
      have hx0 := eq_zero_of_det2_eq_zero hpos_det.ne'
        ((mul_eq_zero.mp ht2_eq).resolve_right hj_in.ne')
        ((mul_eq_zero.mp ht1_eq).resolve_right hi_in.ne')
      rw [hx0, map_zero, map_zero]
  · rfl

private theorem sectorFan_boundary_ray_of_inner_zero {e : EuclideanSpace ℝ (Fin 2)}
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    {i : Fin m} {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0)
    (hxi : x ∈ closedSector (u i.castSucc) (u i.succ)) (hxe : inner ℝ e x = 0) :
    (i = ⟨0, hm⟩ ∧ ∃ a : ℝ, 0 < a ∧ x = a • u 0) ∨
      (i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ ∃ b : ℝ, 0 < b ∧ x = b • u (Fin.last m)) := by
  have hm2 : 2 ≤ m := two_le_of_sectorFan hm u hu0 hum hdet
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_closedSector_iff_exists_nonneg_smul (hdet i) x).mp hxi
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hxe
  by_cases hi0 : i.1 = 0
  · left
    have hsucc := hinner i.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
    have hcast0 : inner ℝ e (u i.castSucc) = 0 := by
      rw [show i.castSucc = 0 from Fin.ext hi0, hu0, inner_perpLeft_right]
    rw [hcast0, mul_zero, zero_add] at hxe
    have hb0 : b = 0 := (mul_eq_zero.mp hxe).resolve_right hsucc.ne'
    exact ⟨Fin.ext hi0, a, lt_of_le_of_ne ha (fun ha0 => hx0 (by simp [← ha0, hb0])),
      by simp [hb0, show i.castSucc = 0 from Fin.ext hi0]⟩
  · by_cases hilast : i.1 + 1 = m
    · right
      have hcast := hinner i.castSucc (by rw [Fin.val_castSucc]; omega)
        (by rw [Fin.val_castSucc]; omega)
      have hsucc0 : inner ℝ e (u i.succ) = 0 := by
        rw [show i.succ = Fin.last m from Fin.ext hilast, hum, inner_neg_right,
          inner_perpLeft_right, neg_zero]
      rw [hsucc0, mul_zero, add_zero] at hxe
      have ha0 : a = 0 := (mul_eq_zero.mp hxe).resolve_right hcast.ne'
      exact ⟨Fin.ext (by dsimp; omega), b,
        lt_of_le_of_ne hb (fun hb0 => hx0 (by simp [ha0, ← hb0])),
        by simp [ha0, show i.succ = Fin.last m from Fin.ext hilast]⟩
    · exfalso
      have h1 := hinner i.castSucc (by rw [Fin.val_castSucc]; omega)
        (by rw [Fin.val_castSucc]; omega)
      have h2 := hinner i.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)
      have ht1 : a * inner ℝ e (u i.castSucc) = 0 := by
        have := mul_nonneg ha h1.le; have := mul_nonneg hb h2.le; linarith
      have ht2 : b * inner ℝ e (u i.succ) = 0 := by
        have := mul_nonneg ha h1.le; have := mul_nonneg hb h2.le; linarith
      exact hx0 (by simp [(mul_eq_zero.mp ht1).resolve_right h1.ne',
        (mul_eq_zero.mp ht2).resolve_right h2.ne'])

private theorem sectorFan_overlap_neg {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    (ℓ : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hantipodal : ℓ ⟨0, hm⟩ (u 0) = ℓ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (u (Fin.last m)))
    {i j : Fin m} {x : EuclideanSpace ℝ (Fin 2)}
    (hxi : x ∈ closedSector (u i.castSucc) (u i.succ))
    (hxj : -x ∈ closedSector (u j.castSucc) (u j.succ)) : ℓ i x = ℓ j (-x) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hcov := iUnion_closedSector_eq_halfPlane hm u hu0 hum hinner hdet
    have hx_ge : 0 ≤ inner ℝ e x := by
      have : x ∈ ⋃ k : Fin m, closedSector (u k.castSucc) (u k.succ) := Set.mem_iUnion.mpr ⟨i, hxi⟩
      rwa [hcov] at this
    have hnx_ge : 0 ≤ inner ℝ e (-x) := by
      have : -x ∈ ⋃ k : Fin m, closedSector (u k.castSucc) (u k.succ) := Set.mem_iUnion.mpr ⟨j, hxj⟩
      rwa [hcov] at this
    rw [inner_neg_right] at hnx_ge
    have hxe : inner ℝ e x = 0 := by linarith
    have hnxe : inner ℝ e (-x) = 0 := by rw [inner_neg_right, hxe, neg_zero]
    have hperp_ne : perpLeft e ≠ 0 := perpLeft_ne_zero he
    have h_inj : ∀ {r s : ℝ} {v : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 → r • v = s • v → r = s :=
      fun hv hrs => sub_eq_zero.mp
        ((smul_eq_zero.mp (by rw [sub_smul, hrs, sub_self])).resolve_right hv)
    have h_opp : ∀ {r s : ℝ} {v : EuclideanSpace ℝ (Fin 2)},
        0 < r → 0 < s → v ≠ 0 → r • v = -(s • v) → False := by
      intro r s v hr hs hv hrs
      have hsum : (r + s) • v = 0 := by rw [add_smul]; exact add_eq_zero_iff_eq_neg.mpr hrs
      exact hv ((smul_eq_zero.mp hsum).resolve_left (by linarith))
    rcases sectorFan_boundary_ray_of_inner_zero hm u hu0 hum hinner hdet hx0 hxi hxe with
      ⟨rfl, a, ha, hxa⟩ | ⟨rfl, b, hb, hxb⟩ <;>
    rcases sectorFan_boundary_ray_of_inner_zero hm u hu0 hum hinner hdet (neg_ne_zero.mpr hx0)
      hxj hnxe with ⟨rfl, c, hc, hnxc⟩ | ⟨rfl, d, hd, hnxd⟩
    · exact False.elim (h_opp ha hc hperp_ne (by
        calc a • perpLeft e = -(-x) := by rw [← hu0, ← hxa, neg_neg]
          _ = -(c • perpLeft e) := by rw [hnxc, hu0]))
    · have hab_eq : a = d := h_inj hperp_ne (by
        calc a • perpLeft e = -(-x) := by rw [← hu0, ← hxa, neg_neg]
          _ = d • perpLeft e := by rw [hnxd, hum, smul_neg, neg_neg])
      rw [hnxd, hxa, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hab_eq, hantipodal]
    · have hab_eq : b = c := h_inj hperp_ne (by
        calc b • perpLeft e = -(b • u (Fin.last m)) := by rw [hum, smul_neg, neg_neg]
          _ = c • perpLeft e := by rw [← hxb, hnxc, hu0])
      rw [hnxc, hxb, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hab_eq, hantipodal]
    · exact False.elim (h_opp hb hd (neg_ne_zero.mpr hperp_ne) (by
        calc b • (-perpLeft e) = -(-x) := by rw [← hum, ← hxb, neg_neg]
          _ = -(d • (-perpLeft e)) := by rw [hnxd, hum]))

/-- **Symmetric Pasting Lemma on `Fin m` Sectors**: given a half-plane sector fan `u` from
`perpLeft e` to `-perpLeft e` and continuous linear functionals `ℓ i` on the `m` sectors that agree
on shared interior rays and satisfy the antipodal boundary compatibility `ℓ 0 (u 0) =
ℓ (Fin.last (m - 1)) (u (Fin.last m))`, there exists an even (centrally symmetric), positively
homogeneous of degree `1`, globally piecewise-affine function `s` agreeing with `ℓ i` on
`closedSector (u i.castSucc) (u i.succ)` and on `-closedSector (u i.castSucc) (u i.succ)`. -/
theorem exists_centSymm_posHomog_piecewiseAffine_of_sectors
    {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hu0 : u 0 = perpLeft e) (hum : u (Fin.last m) = -perpLeft e)
    (hinner : ∀ r : Fin (m + 1), 0 < r.1 → r.1 < m → 0 < inner ℝ e (u r))
    (hdet : ∀ i : Fin m, 0 < det2 (u i.castSucc) (u i.succ))
    (ℓ : Fin m → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hadj : ∀ (i : Fin m) (hi : i.1 + 1 < m), ℓ i (u i.succ) = ℓ ⟨i.1 + 1, hi⟩ (u i.succ))
    (hantipodal : ℓ ⟨0, hm⟩ (u 0) = ℓ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (u (Fin.last m))) :
    ∃ s : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ i : Fin m, ∀ x ∈ closedSector (u i.castSucc) (u i.succ), s x = ℓ i x) ∧
      (∀ i : Fin m, ∀ x ∈ closedSector (u i.castSucc) (u i.succ), s (-x) = ℓ i x) ∧
      TauCeti.IsPiecewiseAffineOn s Set.univ ∧ Function.Even s ∧
        MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s := by
  classical
  let S : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i => closedSector (u i.castSucc) (u i.succ)
  have hcov : (⋃ i : Fin m, S i) = {x | 0 ≤ inner ℝ e x} :=
    iUnion_closedSector_eq_halfPlane hm u hu0 hum hinner hdet
  have hex_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ inner ℝ e x → ∃ i : Fin m, x ∈ S i :=
    fun x hx => Set.mem_iUnion.mp (hcov ▸ hx)
  have hx_mem : ∀ {i : Fin m} {x : EuclideanSpace ℝ (Fin 2)}, x ∈ S i → 0 ≤ inner ℝ e x :=
    fun {i x} hxi => by have : x ∈ ⋃ k, S k := Set.mem_iUnion.mpr ⟨i, hxi⟩; rwa [hcov] at this
  let s_half : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    if hx : 0 ≤ inner ℝ e x then ℓ (Classical.choose (hex_pos x hx)) x else 0
  have hs_half_eq : ∀ (i : Fin m) {x : EuclideanSpace ℝ (Fin 2)}, x ∈ S i → s_half x = ℓ i x := by
    intro i x hxi; have hx := hx_mem hxi; dsimp [s_half]; split_ifs
    exact sectorFan_overlap_same he hm u hu0 hum hinner hdet ℓ hadj
      (Classical.choose_spec (hex_pos x hx)) hxi
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    if 0 ≤ inner ℝ e x then s_half x else s_half (-x)
  have hs_pos : ∀ i : Fin m, ∀ x ∈ S i, s x = ℓ i x := fun i x hxi => by
    have hx := hx_mem hxi; dsimp [s]; split_ifs; exact hs_half_eq i hxi
  have hs_neg : ∀ i : Fin m, ∀ x ∈ S i, s (-x) = ℓ i x := fun i x hxi => by
    dsimp [s]; split_ifs with hnx
    · obtain ⟨j, hnxj⟩ := hex_pos (-x) hnx; rw [hs_half_eq j hnxj]
      exact (sectorFan_overlap_neg he hm u hu0 hum hinner hdet ℓ hantipodal hxi hnxj).symm
    · rw [neg_neg]; exact hs_half_eq i hxi
  have hs_symm : Function.Even s := by
    intro x
    by_cases hx : 0 ≤ inner ℝ e x
    · obtain ⟨i, hxi⟩ := hex_pos x hx; rw [hs_neg i x hxi, hs_pos i x hxi]
    · obtain ⟨i, hnxi⟩ := hex_pos (-x) (by rw [inner_neg_right]; linarith)
      have h1 := hs_neg i (-x) hnxi; rw [neg_neg] at h1; rw [h1, hs_pos i (-x) hnxi]
  have hs_hom : MeasureTheory.IsPositivelyHomogeneous (1 : ℝ) s := by
    intro r hr x
    rw [Real.rpow_one]
    by_cases hx : 0 ≤ inner ℝ e x
    · obtain ⟨i, hxi⟩ := hex_pos x hx
      rw [hs_pos i (r • x) (smul_mem_closedSector hxi hr.le), hs_pos i x hxi, map_smul, smul_eq_mul]
    · obtain ⟨i, hnxi⟩ := hex_pos (-x) (by rw [inner_neg_right]; linarith)
      have h1 := hs_neg i (r • (-x)) (smul_mem_closedSector hnxi hr.le)
      rw [smul_neg, neg_neg] at h1
      have h2 := hs_neg i (-x) hnxi; rw [neg_neg] at h2
      rw [h1, ← smul_neg, map_smul, smul_eq_mul, ← h2]
  let negCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let P : Fin m ⊕ Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    Sum.elim S (fun i => negCLM.toContinuousAffineMap ⁻¹' S i)
  let A : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    Sum.elim (fun i => (ℓ i).toContinuousAffineMap) (fun i => (-ℓ i).toContinuousAffineMap)
  have hP_poly : ∀ p, TauCeti.IsConvexPolyhedron (P p)
    | Sum.inl i => isConvexPolyhedron_closedSector (u i.castSucc) (u i.succ)
    | Sum.inr i => (isConvexPolyhedron_closedSector (u i.castSucc) (u i.succ)).preimage
        negCLM.toContinuousAffineMap
  have hP_cov : (⋃ p, P p) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : 0 ≤ inner ℝ e x
    · obtain ⟨i, hxi⟩ := hex_pos x hx; exact ⟨Sum.inl i, hxi⟩
    · obtain ⟨i, hnxi⟩ := hex_pos (-x) (by rw [inner_neg_right]; linarith)
      exact ⟨Sum.inr i, by simpa [P, negCLM] using hnxi⟩
  have hP_eq : ∀ p, ∀ x ∈ P p, s x = A p x
    | Sum.inl i, x, hxp => by simpa [A] using hs_pos i x hxp
    | Sum.inr i, x, hxp => by
      have h := hs_neg i (-x) (by simpa [P, negCLM] using hxp); rw [neg_neg] at h
      simpa [A] using h
  refine ⟨s, hs_pos, hs_neg, ?_, hs_symm, hs_hom⟩
  exact TauCeti.isPiecewiseAffineOn_of_finite hP_poly (by rw [hP_cov]) fun p x hx => hP_eq p x hx.2

end PlanarRayOrdering

end Papers.arxiv_2503_13512
