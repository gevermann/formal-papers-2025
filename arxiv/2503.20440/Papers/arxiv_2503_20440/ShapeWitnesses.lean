module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phapaengmuang Sukkasem, Supanut Chaidee,
   Watit Khokthong, "An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries
   on the Plane with Application to Tree Stem Illumination Problem", arXiv:2503.20440,
   https://arxiv.org/abs/2503.20440, DOI:
   https://doi.org/10.2306/scienceasia1513-1874.2025.s018. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20440.FeasiblePolygon

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Realizability of 4-gon, 5-gon, and 6-gon Feasible Regions (`arXiv:2503.20440`)

This module completes **Theorem 2** (`main.tex:257-271`) by exhibiting explicit pairwise
nonoverlapping non-collinear triples of circular discs whose feasible regions are respectively a
4-gon (rectangle), a 5-gon (pentagon), and a 6-gon (hexagon), combining them with the structural
bounds `4 ≤ n ≤ 6` from `FeasiblePolygon`. It also proves an explicit external-tangency degeneracy
witness showing that relaxing strict closed-disc disjointness (`Nonoverlapping`) to open-disc
disjointness can collapse the feasible region to a singleton (1 extreme point).

## Main results

* `exists_feasibleRegion_quadrilateral`, `exists_feasibleRegion_pentagon`,
  `exists_feasibleRegion_hexagon`: explicit realizations of 4-, 5-, and 6-vertex feasible regions.
* `feasibleRegion_shape_range` (**Theorem 2**, full form): every feasible region of three pairwise
  nonoverlapping non-collinear circular discs is a convex $n$-gon with $4 \le n \le 6$, and every
  $n \in \{4, 5, 6\}$ is realized.
* `exists_externally_tangent_singleton_feasibleRegion`: three pairwise open-disjoint (externally
  tangent) non-collinear circular discs whose feasible region is a singleton (`ncard = 1`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-! ### Common Right-Triangle Test Configuration -/

private def rtCenter1 : Plane := mkPlane 0 0
private def rtCenter2 : Plane := mkPlane 16 0
private def rtCenter3 : Plane := mkPlane 0 12

private def rtDisc (c : Plane) (r : ℝ) (hr : 0 < r) : CircularDisc :=
  ⟨⟨c, r⟩, hr⟩

private theorem rtDisc_center (c : Plane) (r : ℝ) (hr : 0 < r) :
    (rtDisc c r hr).center = c := rfl

private theorem rtDisc_radius (c : Plane) (r : ℝ) (hr : 0 < r) :
    (rtDisc c r hr).radius = r := rfl

private theorem rt_dist12 : dist rtCenter1 rtCenter2 = 16 := by
  have hsq : dist rtCenter1 rtCenter2 ^ 2 = 16 ^ 2 := by
    rw [dist_sq_plane_eq]
    simp only [rtCenter1, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := rtCenter1) (y := rtCenter2)]

private theorem rt_dist23 : dist rtCenter2 rtCenter3 = 20 := by
  have hsq : dist rtCenter2 rtCenter3 ^ 2 = 20 ^ 2 := by
    rw [dist_sq_plane_eq]
    simp only [rtCenter2, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := rtCenter2) (y := rtCenter3)]

private theorem rt_dist31 : dist rtCenter3 rtCenter1 = 12 := by
  have hsq : dist rtCenter3 rtCenter1 ^ 2 = 12 ^ 2 := by
    rw [dist_sq_plane_eq]
    simp only [rtCenter3, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
    norm_num
  nlinarith [dist_nonneg (x := rtCenter3) (y := rtCenter1)]

private theorem rt_dist13 : dist rtCenter1 rtCenter3 = 12 := by
  rw [dist_comm]; exact rt_dist31

private theorem rt_ne12 : rtCenter1 ≠ rtCenter2 := by
  intro h; have := rt_dist12; rw [h, dist_self] at this; norm_num at this

private theorem rt_ne23 : rtCenter2 ≠ rtCenter3 := by
  intro h; have := rt_dist23; rw [h, dist_self] at this; norm_num at this

private theorem rt_ne31 : rtCenter3 ≠ rtCenter1 := by
  intro h; have := rt_dist31; rw [h, dist_self] at this; norm_num at this

private theorem rt_affineIndependent :
    AffineIndependent ℝ ![rtCenter1, rtCenter2, rtCenter3] := by
  rw [affineIndependent_iff_det2_ne_zero, det2_eq_coords]
  simp only [PiLp.sub_apply, rtCenter1, rtCenter2, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
  norm_num

private theorem rt_unitDir12 : unitDir rtCenter1 rtCenter2 = mkPlane 1 0 := by
  have h := dist_smul_unitDir rt_ne12
  rw [rt_dist12] at h
  have hmul : (16 : ℝ) • unitDir rtCenter1 rtCenter2 = (16 : ℝ) • mkPlane 1 0 := by
    rw [h]
    ext k; fin_cases k <;> simp [rtCenter1, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
  exact smul_right_injective Plane (by norm_num : (16 : ℝ) ≠ 0) hmul

private theorem rt_unitDir23 : unitDir rtCenter2 rtCenter3 = mkPlane (-4 / 5) (3 / 5) := by
  have h := dist_smul_unitDir rt_ne23
  rw [rt_dist23] at h
  have hmul : (20 : ℝ) • unitDir rtCenter2 rtCenter3 = (20 : ℝ) • mkPlane (-4 / 5) (3 / 5) := by
    rw [h]
    ext k; fin_cases k <;>
      simp [rtCenter2, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one] <;> norm_num
  exact smul_right_injective Plane (by norm_num : (20 : ℝ) ≠ 0) hmul

private theorem rt_unitDir31 : unitDir rtCenter3 rtCenter1 = mkPlane 0 (-1) := by
  have h := dist_smul_unitDir rt_ne31
  rw [rt_dist31] at h
  have hmul : (12 : ℝ) • unitDir rtCenter3 rtCenter1 = (12 : ℝ) • mkPlane 0 (-1) := by
    rw [h]
    ext k; fin_cases k <;> simp [rtCenter3, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
  exact smul_right_injective Plane (by norm_num : (12 : ℝ) ≠ 0) hmul

private theorem rt_ineq_iff {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (p : Plane) :
    (∀ j : Fin 6,
      ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) j⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) j) ↔
    (p 0 ≤ 16 - r₂ ∧ r₁ ≤ p 0 ∧
      -4 * p 0 + 3 * p 1 ≤ 36 - 5 * r₃ ∧ 4 * p 0 - 3 * p 1 ≤ 64 - 5 * r₂ ∧
      r₁ ≤ p 1 ∧ p 1 ≤ 12 - r₃) := by
  have h0 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 0⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 0 ↔ p 0 ≤ 16 - r₂ := by
    simp only [feasibleNormal_zero, feasibleOffset_zero, rtDisc_center, rtDisc_radius,
      rt_unitDir12]
    simp only [inner_plane_eq, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  have h1 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 1⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 1 ↔ r₁ ≤ p 0 := by
    simp only [feasibleNormal_one, feasibleOffset_one, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir12]
    simp only [inner_plane_eq, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  have h2 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 2⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 2 ↔ -4 * p 0 + 3 * p 1 ≤ 36 - 5 * r₃ := by
    simp only [feasibleNormal_two, feasibleOffset_two, rtDisc_center, rtDisc_radius,
      rt_unitDir23]
    simp only [inner_plane_eq, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  have h3 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 3⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 3 ↔ 4 * p 0 - 3 * p 1 ≤ 64 - 5 * r₂ := by
    simp only [feasibleNormal_three, feasibleOffset_three, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir23]
    simp only [inner_plane_eq, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  have h4 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 4⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 4 ↔ r₁ ≤ p 1 := by
    simp only [feasibleNormal_four, feasibleOffset_four, rtDisc_center, rtDisc_radius,
      rt_unitDir31]
    simp only [inner_plane_eq, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  have h5 : ⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
      (rtDisc rtCenter3 r₃ hr₃) 5⟫ ≤
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 5 ↔ p 1 ≤ 12 - r₃ := by
    simp only [feasibleNormal_five, feasibleOffset_five, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir31]
    simp only [inner_plane_eq, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  constructor
  · intro hall
    exact ⟨h0.mp (hall 0), h1.mp (hall 1), h2.mp (hall 2), h3.mp (hall 3),
      h4.mp (hall 4), h5.mp (hall 5)⟩
  · rintro ⟨a0, a1, a2, a3, a4, a5⟩ j
    fin_cases j
    · exact h0.mpr a0
    · exact h1.mpr a1
    · exact h2.mpr a2
    · exact h3.mpr a3
    · exact h4.mpr a4
    · exact h5.mpr a5

private theorem rt_eq_iff {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (p : Plane) :
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 0⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 0 ↔ p 0 = 16 - r₂) ∧
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 1⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 1 ↔ p 0 = r₁) ∧
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 2⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 2 ↔ -4 * p 0 + 3 * p 1 = 36 - 5 * r₃) ∧
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 3⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 3 ↔ 4 * p 0 - 3 * p 1 = 64 - 5 * r₂) ∧
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 4⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 4 ↔ p 1 = r₁) ∧
    (⟪p, feasibleNormal (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 5⟫ =
      feasibleOffset (rtDisc rtCenter1 r₁ hr₁) (rtDisc rtCenter2 r₂ hr₂)
        (rtDisc rtCenter3 r₃ hr₃) 5 ↔ p 1 = 12 - r₃) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [feasibleNormal_zero, feasibleOffset_zero, rtDisc_center, rtDisc_radius,
      rt_unitDir12]
    simp only [inner_plane_eq, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  · simp only [feasibleNormal_one, feasibleOffset_one, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir12]
    simp only [inner_plane_eq, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  · simp only [feasibleNormal_two, feasibleOffset_two, rtDisc_center, rtDisc_radius,
      rt_unitDir23]
    simp only [inner_plane_eq, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  · simp only [feasibleNormal_three, feasibleOffset_three, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir23]
    simp only [inner_plane_eq, rtCenter2, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  · simp only [feasibleNormal_four, feasibleOffset_four, rtDisc_center, rtDisc_radius,
      rt_unitDir31]
    simp only [inner_plane_eq, rtCenter1, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith
  · simp only [feasibleNormal_five, feasibleOffset_five, inner_neg_right, rtDisc_center,
      rtDisc_radius, rt_unitDir31]
    simp only [inner_plane_eq, rtCenter3, mkPlane_apply_zero, mkPlane_apply_one]
    constructor <;> intro h <;> linarith

private theorem mkPlane_ne_of_snd_ne {x y₁ y₂ : ℝ} (h : y₁ ≠ y₂) :
    mkPlane x y₁ ≠ mkPlane x y₂ := fun heq ↦ h <| by
  have := congrArg (fun p : Plane ↦ p 1) heq
  simpa [mkPlane_apply_one] using this

private theorem mkPlane_ne_of_fst_ne {x₁ x₂ y₁ y₂ : ℝ} (h : x₁ ≠ x₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ := fun heq ↦ h <| by
  have := congrArg (fun p : Plane ↦ p 0) heq
  simpa [mkPlane_apply_zero] using this

/-! ### Explicit Realizations for 4-gon, 5-gon, and 6-gon -/

/-- **Theorem 2** (4-gon realization): there exist three pairwise nonoverlapping non-collinear
circular discs whose feasible region is a quadrilateral (4 extreme points). -/
theorem exists_feasibleRegion_quadrilateral :
    ∃ C₁ C₂ C₃ : CircularDisc,
      Nonoverlapping C₁ C₂ ∧ Nonoverlapping C₂ C₃ ∧ Nonoverlapping C₁ C₃ ∧
      AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] ∧
      (Set.extremePoints ℝ (feasibleRegion C₁ C₂ C₃)).ncard = 4 := by
  let C₁ := rtDisc rtCenter1 1 (by norm_num)
  let C₂ := rtDisc rtCenter2 1 (by norm_num)
  let C₃ := rtDisc rtCenter3 1 (by norm_num)
  have h12 : Nonoverlapping C₁ C₂ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist rtCenter1 rtCenter2; rw [rt_dist12]; norm_num)
  have h23 : Nonoverlapping C₂ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist rtCenter2 rtCenter3; rw [rt_dist23]; norm_num)
  have h13 : Nonoverlapping C₁ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist rtCenter1 rtCenter3; rw [rt_dist13]; norm_num)
  have haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] := rt_affineIndependent
  refine ⟨C₁, C₂, C₃, h12, h23, h13, haff, ?_⟩
  rw [feasibleRegion_ncard_extremePoints_eq_activeFacets h12 h23 h13 haff]
  have hA : activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃) =
      {0, 1, 4, 5} := by
    ext i
    rw [mem_activeFacetIndices_iff]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        iff_true]
      refine ⟨mkPlane 15 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane 15 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        or_true, iff_true]
      refine ⟨mkPlane 1 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane 1 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, iff_false]
      rintro ⟨p, ⟨hp, hpeq⟩, _⟩
      have hpin := (rt_ineq_iff _ _ _ p).mp hp
      have heq := (rt_eq_iff _ _ _ p).2.2.1.mp hpeq
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, iff_false]
      rintro ⟨p, ⟨hp, hpeq⟩, _⟩
      have hpin := (rt_ineq_iff _ _ _ p).mp hp
      have heq := (rt_eq_iff _ _ _ p).2.2.2.1.mp hpeq
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true, iff_true]
      refine ⟨mkPlane 2 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane 3 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true, iff_true]
      refine ⟨mkPlane 2 11, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane 3 11, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
  rw [hA, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]

/-- **Theorem 2** (5-gon realization): there exist three pairwise nonoverlapping non-collinear
circular discs whose feasible region is a pentagon (5 extreme points). -/
theorem exists_feasibleRegion_pentagon :
    ∃ C₁ C₂ C₃ : CircularDisc,
      Nonoverlapping C₁ C₂ ∧ Nonoverlapping C₂ C₃ ∧ Nonoverlapping C₁ C₃ ∧
      AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] ∧
      (Set.extremePoints ℝ (feasibleRegion C₁ C₂ C₃)).ncard = 5 := by
  let C₁ := rtDisc rtCenter1 1 (by norm_num)
  let C₂ := rtDisc rtCenter2 1 (by norm_num)
  let C₃ := rtDisc rtCenter3 3 (by norm_num)
  have h12 : Nonoverlapping C₁ C₂ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 1 < dist rtCenter1 rtCenter2; rw [rt_dist12]; norm_num)
  have h23 : Nonoverlapping C₂ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 3 < dist rtCenter2 rtCenter3; rw [rt_dist23]; norm_num)
  have h13 : Nonoverlapping C₁ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 3 < dist rtCenter1 rtCenter3; rw [rt_dist13]; norm_num)
  have haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] := rt_affineIndependent
  refine ⟨C₁, C₂, C₃, h12, h23, h13, haff, ?_⟩
  rw [feasibleRegion_ncard_extremePoints_eq_activeFacets h12 h23 h13 haff]
  have hA : activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃) =
      {0, 1, 2, 4, 5} := by
    ext i
    rw [mem_activeFacetIndices_iff]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        iff_true]
      refine ⟨mkPlane 15 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane 15 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · simp only [Fin.mk_one, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
        or_true, iff_true]
      refine ⟨mkPlane 1 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane 1 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true, iff_true]
      refine ⟨mkPlane 1 (25 / 3), ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane (3 / 2) 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.reduceEq, or_self, iff_false]
      rintro ⟨p, ⟨hp, hpeq⟩, _⟩
      have hpin := (rt_ineq_iff _ _ _ p).mp hp
      have heq := (rt_eq_iff _ _ _ p).2.2.2.1.mp hpeq
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true, iff_true]
      refine ⟨mkPlane 2 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane 3 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · simp only [Fin.reduceFinMk, Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff,
        or_true, iff_true]
      refine ⟨mkPlane 3 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane 4 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
  rw [hA, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- **Theorem 2** (6-gon realization): there exist three pairwise nonoverlapping non-collinear
circular discs whose feasible region is a hexagon (6 extreme points). -/
theorem exists_feasibleRegion_hexagon :
    ∃ C₁ C₂ C₃ : CircularDisc,
      Nonoverlapping C₁ C₂ ∧ Nonoverlapping C₂ C₃ ∧ Nonoverlapping C₁ C₃ ∧
      AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] ∧
      (Set.extremePoints ℝ (feasibleRegion C₁ C₂ C₃)).ncard = 6 := by
  let C₁ := rtDisc rtCenter1 1 (by norm_num)
  let C₂ := rtDisc rtCenter2 4 (by norm_num)
  let C₃ := rtDisc rtCenter3 3 (by norm_num)
  have h12 : Nonoverlapping C₁ C₂ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 4 < dist rtCenter1 rtCenter2; rw [rt_dist12]; norm_num)
  have h23 : Nonoverlapping C₂ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (4 : ℝ) + 3 < dist rtCenter2 rtCenter3; rw [rt_dist23]; norm_num)
  have h13 : Nonoverlapping C₁ C₃ := nonoverlapping_iff_radius_add_lt_dist.mpr (by
    change (1 : ℝ) + 3 < dist rtCenter1 rtCenter3; rw [rt_dist13]; norm_num)
  have haff : AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] := rt_affineIndependent
  refine ⟨C₁, C₂, C₃, h12, h23, h13, haff, ?_⟩
  rw [feasibleRegion_ncard_extremePoints_eq_activeFacets h12 h23 h13 haff]
  have hA : activeFacetIndices (feasibleNormal C₁ C₂ C₃) (feasibleOffset C₁ C₂ C₃) = Set.univ := by
    ext i
    rw [mem_activeFacetIndices_iff]
    simp only [Set.mem_univ, iff_true]
    fin_cases i
    · refine ⟨mkPlane 12 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane 12 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · refine ⟨mkPlane 1 2, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane 1 3, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.1.mpr (by simp)⟩,
        mkPlane_ne_of_snd_ne (by norm_num)⟩
    · refine ⟨mkPlane 1 (25 / 3), ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane (3 / 2) 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · refine ⟨mkPlane (47 / 4) 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane 12 (4 / 3), ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.1.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · refine ⟨mkPlane 2 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane 3 1, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.1.mpr (by simp)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
    · refine ⟨mkPlane 3 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane 4 9, ⟨(rt_ineq_iff _ _ _ _).mpr (by simp; norm_num),
        (rt_eq_iff _ _ _ _).2.2.2.2.2.mpr (by simp; norm_num)⟩,
        mkPlane_ne_of_fst_ne (by norm_num)⟩
  rw [hA, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Theorem 2** (`main.tex:257-271`, full characterization): for any three pairwise nonoverlapping
non-collinear circular discs, the feasible region is a convex $n$-gon with $4 \le n \le 6$
extreme points (realized by a cyclic `Polygon Plane n` with nondegenerate vertices); conversely,
every vertex count $n \in \{4, 5, 6\}$ is attained by a pairwise nonoverlapping non-collinear
triple of circular discs. -/
theorem feasibleRegion_shape_range :
    (∀ {C₁ C₂ C₃ : CircularDisc},
      Nonoverlapping C₁ C₂ → Nonoverlapping C₂ C₃ → Nonoverlapping C₁ C₃ →
      AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] →
      ∃ (n : ℕ) (_ : NeZero n) (poly : Polygon Plane n),
        4 ≤ n ∧ n ≤ 6 ∧
        Function.Injective poly.vertices ∧
        poly.HasNondegenerateVertices ℝ ∧
        Set.range poly.vertices = (feasibleRegion C₁ C₂ C₃).extremePoints ℝ ∧
        convexHull ℝ (Set.range poly.vertices) = feasibleRegion C₁ C₂ C₃) ∧
    (∀ n ∈ ({4, 5, 6} : Set ℕ),
      ∃ C₁ C₂ C₃ : CircularDisc,
        Nonoverlapping C₁ C₂ ∧ Nonoverlapping C₂ C₃ ∧ Nonoverlapping C₁ C₃ ∧
        AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] ∧
        (Set.extremePoints ℝ (feasibleRegion C₁ C₂ C₃)).ncard = n) := by
  refine ⟨fun h12 h23 h13 haff ↦ feasibleRegion_exists_polygon_four_to_six h12 h23 h13 haff, ?_⟩
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · exact exists_feasibleRegion_quadrilateral
  · exact exists_feasibleRegion_pentagon
  · exact exists_feasibleRegion_hexagon

/-! ### External-Tangency Degeneracy Witness (`## Formalization Notes`) -/

/-- Witness showing why **Theorem 2** requires strictly disjoint closed discs (`Nonoverlapping`,
`rᵢ + rⱼ < dist cᵢ cⱼ`) rather than merely disjoint open discs (`rᵢ + rⱼ ≤ dist cᵢ cⱼ`): three
mutually externally tangent non-collinear discs on the 3-4-5 right triangle with radii `(4, 12, 8)`
have pairwise disjoint open discs, yet their feasible region collapses to the single point `(4, 4)`
with `ncard (extremePoints) = 1 < 4`. -/
theorem exists_externally_tangent_singleton_feasibleRegion :
    ∃ C₁ C₂ C₃ : CircularDisc,
      Disjoint C₁.openDisc C₂.openDisc ∧
      Disjoint C₂.openDisc C₃.openDisc ∧
      Disjoint C₁.openDisc C₃.openDisc ∧
      AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center] ∧
      feasibleRegion C₁ C₂ C₃ = {mkPlane 4 4} ∧
      (Set.extremePoints ℝ (feasibleRegion C₁ C₂ C₃)).ncard = 1 := by
  let C₁ := rtDisc rtCenter1 4 (by norm_num)
  let C₂ := rtDisc rtCenter2 12 (by norm_num)
  let C₃ := rtDisc rtCenter3 8 (by norm_num)
  have hopen : ∀ A B : CircularDisc, A.radius + B.radius ≤ dist A.center B.center →
      Disjoint A.openDisc B.openDisc := fun A B hle ↦ by
    rw [Set.disjoint_left]
    intro p hpA hpB
    rw [CircularDisc.mem_openDisc_iff] at hpA hpB
    have htri := dist_triangle A.center p B.center
    rw [dist_comm A.center p] at htri
    linarith
  have hd12 : Disjoint C₁.openDisc C₂.openDisc := hopen C₁ C₂ (by
    change (4 : ℝ) + 12 ≤ dist rtCenter1 rtCenter2; rw [rt_dist12]; norm_num)
  have hd23 : Disjoint C₂.openDisc C₃.openDisc := hopen C₂ C₃ (by
    change (12 : ℝ) + 8 ≤ dist rtCenter2 rtCenter3; rw [rt_dist23]; norm_num)
  have hd13 : Disjoint C₁.openDisc C₃.openDisc := hopen C₁ C₃ (by
    change (4 : ℝ) + 8 ≤ dist rtCenter1 rtCenter3; rw [rt_dist13]; norm_num)
  have hF : feasibleRegion C₁ C₂ C₃ = {mkPlane 4 4} := by
    ext p
    rw [mem_feasibleRegion_iff_fin6 rt_ne12 rt_ne23 rt_ne31.symm, rt_ineq_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1, _, _, h4, h5⟩
      ext k; fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, mkPlane_apply_zero]; linarith
      · simp only [Fin.mk_one, Fin.isValue, mkPlane_apply_one]; linarith
    · rintro rfl
      simp only [mkPlane_apply_zero, mkPlane_apply_one]
      norm_num
  refine ⟨C₁, C₂, C₃, hd12, hd23, hd13, rt_affineIndependent, hF, ?_⟩
  rw [hF, extremePoints_singleton, Set.ncard_singleton]

end

end Papers.arxiv_2503_20440
