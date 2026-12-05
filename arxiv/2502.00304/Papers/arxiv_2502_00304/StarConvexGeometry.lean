module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Convex.StarKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Segment

/-!
# Star-Convex Geometry and Ray-Boundary Exit for Hard-Constrained Optimization

This module formalizes the problem formulation, star-convexity of feasible sets, and the
ray-boundary exit analysis for star-convex intersections in HoP (*Homeomorphic Polar Learning*).

## Main declarations

- `Papers.arxiv_2502_00304.IsStarConvexSet`: star-convexity of a nonempty subset of a real
  vector space, bridged to Mathlib's `StarConvex ℝ` and `Convex.IsStarConvex`.
- `Papers.arxiv_2502_00304.isStarConvexSet_iff_ray_segment`: equivalence with the segment
  condition $\forall \mathbf{y} \in \mathcal{Y}, \{\mathbf{y}_0 + t(\mathbf{y}-\mathbf{y}_0)
  \mid 0 \le t \le 1\} \subseteq \mathcal{Y}$.
- `Papers.arxiv_2502_00304.rayExitDist`: exit distance $t^* = \sup \{t \ge 0 \mid
  \mathbf{y}_0 + t\mathbf{v} \in \mathrm{int}(C)\}$ along a ray from $\mathbf{y}_0$.
- `Papers.arxiv_2502_00304.ray_mem_interior_of_le`: ray-interior interval property for
  star-convex sets with $\mathbf{y}_0 \in \mathrm{int}(C)$.
- `Papers.arxiv_2502_00304.rayExitPoint_mem_frontier` and
  `Papers.arxiv_2502_00304.rayExitPoint_mem_of_isClosed`: boundary and membership properties of
  the ray-exit point $\mathbf{y}_1 = \mathbf{y}_0 + t^*\mathbf{v}$, together with
  `Papers.arxiv_2502_00304.rayExitDist_iInter` for redundant constraint intersections.
- `Papers.arxiv_2502_00304.proofStep2_counterexample` and
  `Papers.arxiv_2502_00304.proposition_redundant_hypotheses_necessary`: counterexamples on
  $\mathbb{R}^2$ documenting the proof-step and boundedness discrepancies in the source appendix.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`):
  - Section 3.1, Definition `\label{star_convex}`:
    `IsStarConvexSet`, `isStarConvexSet_iff_exists_starConvex`, `isStarConvexSet_iff_ray_segment`,
    `isStarConvexSet_of_convex`.
  - Section 3.2 Proposition `\label{proposition_redundant}` and Appendix A: `rayExitDist`,
    `ray_mem_interior_of_le`,
    `rayExitDist_pos_of_mem_interior`, `ray_mem_interior_of_lt_rayExitDist`,
    `not_mem_interior_of_rayExitDist_lt`, `rayExitPoint_mem_frontier`,
    `rayExitPoint_mem_of_isClosed`, `rayExitPoint_mem_iInter_of_isClosed`,
    `rayExitDist_iInter`, `rayExitDist_eq_radialFun_of_openSegment_subset_interior`,
    `rayExitDist_eq_radialFun_of_convex`.

## Formalization Notes

- In Appendix A, step (2) claims that for $t^* = \sup \{t \ge 0 :
  \mathbf{y}_0 + t\mathbf{v} \in \mathrm{int}(C)\}$, every $t > t^*$ satisfies
  $\mathbf{y}_0 + t\mathbf{v} \notin C$. On the compact star-convex set
  $C = \overline{B}(0, 1) \cup ([1, 2] \times \{0\}) \subset \mathbb{R}^2$ with $\mathbf{y}_0 = 0$
  and $\mathbf{v} = (1, 0)$, $t^* = 1$ yet $(3/2, 0) \in C$ (`proofStep2_counterexample`). The
  boundary conclusion $\mathbf{y}_1 \in \partial C$ remains valid because $\mathbf{y}_0 +
  t\mathbf{v} \notin \mathrm{int}(C)$ for all $t > t^*$.
- Proposition `\ref{proposition_redundant}` also tacitly requires $C$ to be closed and bounded
  along the ray (`proposition_redundant_hypotheses_necessary`).
-/

public section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2502_00304

/-! ### Star-Convexity and Problem Formulation -/

section StarConvexity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `Y ⊆ E` is star-convex if it is nonempty and there exists a center `y₀ ∈ Y` from
which `Y` is star-shaped. -/
def IsStarConvexSet (Y : Set E) : Prop :=
  Y.Nonempty ∧ Convex.IsStarConvex Y

/-- Definitional unfolding of `IsStarConvexSet`. -/
theorem isStarConvexSet_def (Y : Set E) :
    IsStarConvexSet Y = (Y.Nonempty ∧ Convex.IsStarConvex Y) :=
  (rfl)

/-- Characterization of `IsStarConvexSet` in terms of `StarConvex ℝ`. -/
@[simp, grind =]
theorem isStarConvexSet_iff_exists_starConvex {Y : Set E} :
    IsStarConvexSet Y ↔ ∃ y₀ : E, y₀ ∈ Y ∧ StarConvex ℝ y₀ Y := by
  rw [isStarConvexSet_def, Convex.isStarConvex_iff]
  constructor
  · rintro ⟨hY, y₀, hy₀⟩
    exact ⟨y₀, hy₀.mem hY, hy₀⟩
  · rintro ⟨y₀, hy₀_mem, hy₀⟩
    exact ⟨⟨y₀, hy₀_mem⟩, ⟨y₀, hy₀⟩⟩

/-- Ray-segment characterization of `IsStarConvexSet`: a set `Y ⊆ E` satisfies `IsStarConvexSet Y`
iff there exists `y₀ ∈ Y` such that for every `y ∈ Y`, the segment `{y₀ + t • (y - y₀) | 0 ≤ t ≤ 1}`
is contained in `Y`. -/
theorem isStarConvexSet_iff_ray_segment {Y : Set E} :
    IsStarConvexSet Y ↔
      ∃ y₀ ∈ Y, ∀ y ∈ Y, {z : E | ∃ t ∈ Icc (0 : ℝ) 1, y₀ + t • (y - y₀) = z} ⊆ Y := by
  rw [isStarConvexSet_iff_exists_starConvex]
  refine exists_congr fun y₀ ↦ and_congr_right fun _ ↦ ?_
  rw [starConvex_iff_segment_subset]
  refine forall₂_congr fun y _ ↦ ?_
  rw [segment_eq_image']
  rfl

/-- Every nonempty convex set is star-convex in the sense of `IsStarConvexSet`. -/
theorem isStarConvexSet_of_convex {Y : Set E} (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) :
    IsStarConvexSet Y :=
  ⟨hY_ne, Convex.isStarConvex_of_convex hY_conv⟩

/-- Every point of `Y` is a star center when `Y` is convex. -/
theorem starConvex_of_convex {Y : Set E} (hY_conv : Convex ℝ Y) {y₀ : E} (hy₀ : y₀ ∈ Y) :
    StarConvex ℝ y₀ Y :=
  hY_conv.starConvex hy₀

end StarConvexity

/-! ### Ray-Exit Distance and Boundary Intersection -/

section RayExit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ray-exit distance `t* = sup {t ≥ 0 | y₀ + t • v ∈ interior C}` along the ray originating
at `y₀` in direction `v`. -/
noncomputable def rayExitDist (C : Set E) (y₀ v : E) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}

/-- Definitional unfolding of `rayExitDist`. -/
theorem rayExitDist_def (C : Set E) (y₀ v : E) :
    rayExitDist C y₀ v = sSup {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C} :=
  (rfl)

/-- The ray-exit distance `rayExitDist C y₀ v` is always nonnegative. -/
theorem rayExitDist_nonneg (C : Set E) (y₀ v : E) : 0 ≤ rayExitDist C y₀ v := by
  rw [rayExitDist_def]
  exact Real.sSup_nonneg fun _ ht ↦ ht.1

/-- Homothety contraction around a star center: if `C` is star-convex at `y₀`, `y₀ ∈ interior C`,
`0 ≤ t ≤ s`, and `y₀ + s • v ∈ interior C`, then `y₀ + t • v ∈ interior C`. -/
theorem ray_mem_interior_of_le {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    {s t : ℝ} (ht₀ : 0 ≤ t) (hts : t ≤ s) (hs : y₀ + s • v ∈ interior C) :
    y₀ + t • v ∈ interior C := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simpa using hy₀
  · have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hts
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (y₀ + s • v) hs
    have hsub : ball (y₀ + t • v) ((t / s) * ε) ⊆ C := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      let lam : ℝ := t / s
      have hlam_pos : 0 < lam := div_pos ht_pos hs_pos
      have hlam_le : lam ≤ 1 := (div_le_one hs_pos).mpr hts
      let w : E := (y₀ + s • v) + lam⁻¹ • (u - (y₀ + t • v))
      have hw_ball : w ∈ ball (y₀ + s • v) ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
        calc lam⁻¹ * ‖u - (y₀ + t • v)‖
            < lam⁻¹ * (lam * ε) :=
              mul_lt_mul_of_pos_left hu (inv_pos.mpr hlam_pos)
          _ = ε := inv_mul_cancel_left₀ hlam_pos.ne' ε
      have hw_mem : w ∈ C := interior_subset (hball hw_ball)
      have hu_eq : u = y₀ + lam • (w - y₀) := by
        have hts_eq : lam • (s • v) = t • v := by
          simp only [lam, smul_smul, div_mul_cancel₀ t hs_pos.ne']
        have hlin : lam • (w - y₀) = lam • (s • v) + (u - (y₀ + t • v)) := by
          have hw_sub : w - y₀ = s • v + lam⁻¹ • (u - (y₀ + t • v)) := by
            simp only [w]
            abel
          rw [hw_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
        rw [hlin, hts_eq]
        abel
      rw [hu_eq]
      exact hstar.add_smul_sub_mem hw_mem hlam_pos.le hlam_le
    exact interior_maximal hsub isOpen_ball (mem_ball_self (mul_pos (div_pos ht_pos hs_pos) hε_pos))

/-- If `y₀ ∈ interior C` and `v ≠ 0`, then `rayExitDist C y₀ v` is strictly positive whenever the
ray-interior parameter set is bounded above. -/
theorem rayExitDist_pos_of_mem_interior {C : Set E} {y₀ v : E}
    (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    0 < rayExitDist C y₀ v := by
  rw [rayExitDist_def]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t₀ : ℝ := (ε / 2) / ‖v‖
  have ht₀_pos : 0 < t₀ := div_pos (half_pos hε_pos) hv_pos
  have ht₀_mem : y₀ + t₀ • v ∈ interior C := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₀_pos.le, div_mul_cancel₀ _ hv_pos.ne']
    exact half_lt_self hε_pos
  exact lt_of_lt_of_le ht₀_pos (le_csSup hbdd ⟨ht₀_pos.le, ht₀_mem⟩)

/-- For `0 ≤ t < rayExitDist C y₀ v`, the ray point `y₀ + t • v` lies in `interior C`. -/
theorem ray_mem_interior_of_lt_rayExitDist {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht_lt : t < rayExitDist C y₀ v) :
    y₀ + t • v ∈ interior C := by
  rw [rayExitDist_def] at ht_lt
  have hne : {s : ℝ | 0 ≤ s ∧ y₀ + s • v ∈ interior C}.Nonempty :=
    ⟨0, le_rfl, by simpa using hy₀⟩
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht_lt
  dsimp only [mem_ofPred_eq] at hs
  exact ray_mem_interior_of_le hstar hy₀ ht₀ hts.le hs.2

/-- For any `t > rayExitDist C y₀ v`, the ray point `y₀ + t • v` does not lie in `interior C`. -/
theorem not_mem_interior_of_rayExitDist_lt {C : Set E} {y₀ v : E}
    (hbdd : BddAbove {s : ℝ | 0 ≤ s ∧ y₀ + s • v ∈ interior C})
    {t : ℝ} (ht_gt : rayExitDist C y₀ v < t) :
    y₀ + t • v ∉ interior C := by
  rw [rayExitDist_def] at ht_gt
  intro ht_mem
  have hnn : 0 ≤ sSup {s : ℝ | 0 ≤ s ∧ y₀ + s • v ∈ interior C} :=
    Real.sSup_nonneg fun _ hs ↦ hs.1
  have ht₀ : 0 ≤ t := hnn.trans ht_gt.le
  exact (not_le_of_gt ht_gt) (le_csSup hbdd ⟨ht₀, ht_mem⟩)

/-- Boundary membership of the ray-exit point: for a star-convex set `C` with `y₀ ∈ interior C`,
nonzero direction `v`, and ray bounded above in `interior C`, the exit point
`y₀ + rayExitDist C y₀ v • v` lies on the topological boundary `frontier C`. -/
theorem rayExitPoint_mem_frontier {C : Set E} {y₀ v : E}
    (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    y₀ + rayExitDist C y₀ v • v ∈ frontier C := by
  change y₀ + rayExitDist C y₀ v • v ∈ closure C \ interior C
  rw [Set.mem_sdiff]
  set tStar : ℝ := rayExitDist C y₀ v
  have htStar_pos : 0 < tStar := rayExitDist_pos_of_mem_interior hy₀ hv hbdd
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε_pos
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let δ : ℝ := min (tStar / 2) ((ε / 2) / ‖v‖)
    have hδ_pos : 0 < δ := lt_min (half_pos htStar_pos) (div_pos (half_pos hε_pos) hv_pos)
    let t : ℝ := tStar - δ
    have ht_nonneg : 0 ≤ t := by
      have : δ ≤ tStar / 2 := min_le_left _ _
      linarith
    have ht_lt : t < tStar := sub_lt_self tStar hδ_pos
    refine ⟨y₀ + t • v, interior_subset (ray_mem_interior_of_lt_rayExitDist hstar hy₀ ht_nonneg
      ht_lt), ?_⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
    have hsub : tStar - t = δ := by ring
    rw [hsub, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖v‖
        ≤ ((ε / 2) / ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
      _ = ε / 2 := div_mul_cancel₀ _ hv_pos.ne'
      _ < ε := half_lt_self hε_pos
  · intro h_int
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (y₀ + tStar • v) h_int
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := tStar + (ε / 2) / ‖v‖
    have ht_gt : tStar < t := lt_add_of_pos_right tStar (div_pos (half_pos hε_pos) hv_pos)
    have ht_mem : y₀ + t • v ∈ interior C := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
      have hsub : t - tStar = (ε / 2) / ‖v‖ := by ring
      rw [hsub, Real.norm_of_nonneg (div_pos (half_pos hε_pos) hv_pos).le,
        div_mul_cancel₀ _ hv_pos.ne']
      exact half_lt_self hε_pos
    exact not_mem_interior_of_rayExitDist_lt hbdd ht_gt ht_mem

/-- Closed-set membership of the ray-exit point: if `C` is closed in addition to the hypotheses of
`rayExitPoint_mem_frontier`, then the boundary exit point belongs to `C`. -/
theorem rayExitPoint_mem_of_isClosed {C : Set E} {y₀ v : E}
    (hclosed : IsClosed C) (hstar : StarConvex ℝ y₀ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior C}) :
    y₀ + rayExitDist C y₀ v • v ∈ C := by
  have hcl : y₀ + rayExitDist C y₀ v • v ∈ closure C :=
    (rayExitPoint_mem_frontier hstar hy₀ hv hbdd).1
  rwa [hclosed.closure_eq] at hcl

/-- Ray-exit membership for intersections of closed sets: if `C = ⋂ i, C i` is a star-convex
intersection of closed sets with `y₀ ∈ interior C`, then for any nonzero ray from `y₀` bounded
above in `interior C`, the exit point belongs to `C ∩ frontier C`. -/
theorem rayExitPoint_mem_iInter_of_isClosed {ι : Type*} {C : ι → Set E} {y₀ v : E}
    (hclosed : ∀ i, IsClosed (C i))
    (hstar : StarConvex ℝ y₀ (⋂ i, C i)) (hy₀ : y₀ ∈ interior (⋂ i, C i)) (hv : v ≠ 0)
    (hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior (⋂ i, C i)}) :
    y₀ + rayExitDist (⋂ i, C i) y₀ v • v ∈ (⋂ i, C i) ∩ frontier (⋂ i, C i) :=
  ⟨rayExitPoint_mem_of_isClosed (isClosed_iInter hclosed) hstar hy₀ hv hbdd,
    rayExitPoint_mem_frontier hstar hy₀ hv hbdd⟩

/-- Redundant-constraint minimum formula: when `C = ⋂ i, C i` is a finite nonempty intersection of
star-convex sets `C i` with `y₀ ∈ interior (⋂ i, C i)` and each ray bounded above, the ray-exit
distance of the intersection equals the minimum of the ray-exit distances of the individual
constraints. -/
theorem rayExitDist_iInter {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : ι → Set E} {y₀ v : E} (hstar : ∀ i, StarConvex ℝ y₀ (C i))
    (hy₀ : y₀ ∈ interior (⋂ i, C i)) (hv : v ≠ 0)
    (hbdd : ∀ i, BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior (C i)}) :
    rayExitDist (⋂ i, C i) y₀ v =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ rayExitDist (C i) y₀ v) := by
  have hint_eq : interior (⋂ i, C i) = ⋂ i, interior (C i) :=
    interior_iInter_of_finite C
  have hy₀_i : ∀ i, y₀ ∈ interior (C i) := by
    simpa [hint_eq] using hy₀
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ rayExitDist (C i) y₀ v) Finset.univ_nonempty
  have h_inf_eq : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ rayExitDist (C i) y₀ v) =
      rayExitDist (C i₀) y₀ v := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i₀)) ?_
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hi₀_min i (Finset.mem_univ i)
  rw [h_inf_eq]
  have hbdd_inter : BddAbove {t : ℝ | 0 ≤ t ∧ y₀ + t • v ∈ interior (⋂ i, C i)} := by
    refine ⟨rayExitDist (C i₀) y₀ v, fun t ht ↦ ?_⟩
    dsimp only [mem_ofPred_eq] at ht
    have ht_i : y₀ + t • v ∈ interior (C i₀) := by
      have ht' := ht.2
      rw [hint_eq, mem_iInter] at ht'
      exact ht' i₀
    rw [rayExitDist_def]
    exact le_csSup (hbdd i₀) ⟨ht.1, ht_i⟩
  refine le_antisymm ?_ ?_
  · rw [rayExitDist_def]
    refine csSup_le ⟨0, le_rfl, by simpa using hy₀⟩ fun t ht ↦ ?_
    dsimp only [mem_ofPred_eq] at ht
    have ht_i : y₀ + t • v ∈ interior (C i₀) := by
      have ht' := ht.2
      rw [hint_eq, mem_iInter] at ht'
      exact ht' i₀
    rw [rayExitDist_def]
    exact le_csSup (hbdd i₀) ⟨ht.1, ht_i⟩
  · by_contra! hlt
    have hpos₀ : 0 < rayExitDist (⋂ i, C i) y₀ v :=
      rayExitDist_pos_of_mem_interior hy₀ hv hbdd_inter
    let tMid : ℝ := (rayExitDist (⋂ i, C i) y₀ v + rayExitDist (C i₀) y₀ v) / 2
    have htMid_pos : 0 < tMid := by
      dsimp only [tMid]
      linarith
    have htMid_gt : rayExitDist (⋂ i, C i) y₀ v < tMid := by
      dsimp only [tMid]
      linarith
    have htMid_lt : ∀ i, tMid < rayExitDist (C i) y₀ v := fun i ↦ by
      have hle : rayExitDist (C i₀) y₀ v ≤ rayExitDist (C i) y₀ v :=
        hi₀_min i (Finset.mem_univ i)
      dsimp only [tMid]
      linarith
    have htMid_mem : y₀ + tMid • v ∈ interior (⋂ i, C i) := by
      rw [hint_eq, mem_iInter]
      exact fun i ↦ ray_mem_interior_of_lt_rayExitDist (hstar i) (hy₀_i i) htMid_pos.le
        (htMid_lt i)
    exact not_mem_interior_of_rayExitDist_lt hbdd_inter htMid_gt htMid_mem

/-- Bridge to `Convex.radialFun`: when `C` is compact with `y₀ ∈ interior C` and every open
segment `(y₀, y)` (`y ∈ C`) lies in `interior C`, `rayExitDist C y₀ v` coincides with
`Convex.radialFun ((-y₀) +ᵥ C) v`. -/
theorem rayExitDist_eq_radialFun_of_openSegment_subset_interior {C : Set E} {y₀ v : E}
    (hcpt : IsCompact C) (hy₀ : y₀ ∈ interior C)
    (hopen : ∀ y ∈ C, openSegment ℝ y₀ y ⊆ interior C) (hv : v ≠ 0) :
    rayExitDist C y₀ v = Convex.radialFun ((-y₀) +ᵥ C) v := by
  have hcpt₀ : IsCompact ((-y₀) +ᵥ C) := hcpt.vadd (-y₀)
  have h0_mem : (0 : E) ∈ (-y₀) +ᵥ C := by
    refine ⟨y₀, interior_subset hy₀, ?_⟩
    simp
  refine le_antisymm ?_ ?_
  · rw [rayExitDist_def]
    refine csSup_le ⟨0, le_rfl, by simpa using hy₀⟩ fun t ht ↦ ?_
    refine le_csSup (Convex.bddAbove_radialSet hcpt₀ hv) ⟨ht.1, ?_⟩
    refine ⟨y₀ + t • v, interior_subset ht.2, ?_⟩
    simp [add_comm]
  · rw [Convex.radialFun_def]
    refine csSup_le ⟨0, le_rfl, by simpa using h0_mem⟩ fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact rayExitDist_nonneg C y₀ v
    · have ht_mem_C : y₀ + t • v ∈ C := by
        rcases ht.2 with ⟨y, hyC, hy_eq⟩
        have hy_eq' : y₀ + t • v = y := by
          have : -y₀ + y = t • v := hy_eq
          calc y₀ + t • v = y₀ + (-y₀ + y) := by rw [this]
            _ = y := add_neg_cancel_left y₀ y
        rwa [hy_eq']
      have hbdd_int : BddAbove {s : ℝ | 0 ≤ s ∧ y₀ + s • v ∈ interior C} := by
        obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall y₀
        refine ⟨R / ‖v‖, fun s hs ↦ ?_⟩
        have hnorm : ‖(y₀ + s • v) - y₀‖ ≤ R :=
          mem_closedBall_iff_norm.mp (hR (interior_subset hs.2))
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at hnorm
        exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hnorm
      refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
      by_cases h_le : t ≤ δ
      · have hnn : 0 ≤ rayExitDist C y₀ v := rayExitDist_nonneg C y₀ v
        linarith
      · push Not at h_le
        let s : ℝ := max (t / 2) (t - δ / 2)
        have hs_pos : 0 < s := lt_max_of_lt_left (half_pos ht_pos)
        have hs_lt_t : s < t := max_lt (half_lt_self ht_pos) (by linarith)
        have hs_lt_add : t ≤ s + δ := by
          have : t - δ / 2 ≤ s := le_max_right _ _
          linarith
        let lam : ℝ := s / t
        have hlam_mem : lam ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs_pos ht_pos, (div_lt_one ht_pos).mpr hs_lt_t⟩
        have hmem_open : y₀ + s • v ∈ openSegment ℝ y₀ (y₀ + t • v) := by
          rw [openSegment_eq_image']
          refine ⟨lam, hlam_mem, ?_⟩
          simp only [lam, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
        have hs_int : y₀ + s • v ∈ interior C := hopen _ ht_mem_C hmem_open
        have hs_le : s ≤ rayExitDist C y₀ v := by
          rw [rayExitDist_def]
          exact le_csSup hbdd_int ⟨hs_pos.le, hs_int⟩
        linarith

/-- Bridge to `Convex.radialFun` for compact convex sets `C` with `y₀ ∈ interior C`. -/
theorem rayExitDist_eq_radialFun_of_convex {C : Set E} {y₀ v : E}
    (hcpt : IsCompact C) (hconv : Convex ℝ C) (hy₀ : y₀ ∈ interior C) (hv : v ≠ 0) :
    rayExitDist C y₀ v = Convex.radialFun ((-y₀) +ᵥ C) v :=
  rayExitDist_eq_radialFun_of_openSegment_subset_interior hcpt hy₀
    (fun _ hy ↦ hconv.openSegment_interior_self_subset_interior hy₀ hy) hv

end RayExit

/-! ### Counterexamples to Appendix A Proof Step (2) -/

section Counterexamples

private noncomputable def diskWithSpike : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 : ℝ) 2 ∧ x 1 = 0}

private lemma diskWithSpike_starConvex :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) diskWithSpike := by
  rw [starConvex_zero_iff]
  intro x hx a ha₀ ha₁
  rcases hx with hx_ball | hx_spike
  · left
    exact ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).starConvex
      (mem_closedBall_self zero_le_one)).smul_mem hx_ball ha₀ ha₁
  · by_cases hle : a * x 0 ≤ 1
    · left
      rw [mem_closedBall_zero_iff]
      have hx0_nonneg : 0 ≤ x 0 := by linarith [hx_spike.1.1]
      have hnorm : ‖a • x‖ = a * x 0 := by
        rw [norm_smul, Real.norm_of_nonneg ha₀, EuclideanSpace.norm_eq]
        have hx1 : x 1 = 0 := hx_spike.2
        have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 = (x 0) ^ 2 := by
          simp [Fin.sum_univ_two, hx1]
        rw [hsum, Real.sqrt_sq hx0_nonneg]
      rwa [hnorm]
    · push Not at hle
      right
      refine ⟨⟨hle.le, ?_⟩, ?_⟩
      · change a * x 0 ≤ 2
        nlinarith [hx_spike.1.2]
      · change a * x 1 = 0
        rw [hx_spike.2, mul_zero]

private lemma diskWithSpike_isCompact : IsCompact diskWithSpike := by
  refine IsCompact.union (isCompact_closedBall 0 1) ?_
  have himg : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (1 : ℝ) 2 ∧ x 1 = 0} =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) '' Icc (1 : ℝ) 2 := by
    ext x
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨x 0, hx0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simpa using hx1.symm
    · rintro ⟨t, ht, rfl⟩
      simp [ht]
  rw [himg]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma rayExitDist_diskWithSpike :
    rayExitDist diskWithSpike 0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  have hball_int : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ interior diskWithSpike :=
    interior_maximal (subset_union_of_subset_left ball_subset_closedBall _) isOpen_ball
  have hle_one : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • EuclideanSpace.single 0 (1 : ℝ) ∈ interior diskWithSpike}, t ≤ 1 := by
    intro t ht
    by_contra! ht_gt
    dsimp only [mem_ofPred_eq] at ht
    rw [zero_add] at ht
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior (t • EuclideanSpace.single 0 (1 : ℝ)) ht.2
    let y : EuclideanSpace ℝ (Fin 2) :=
      t • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (ε / 2)
    have hy_ball : y ∈ ball (t • EuclideanSpace.single 0 (1 : ℝ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (ε / 2)‖ = ε / 2 := by
        rw [PiLp.norm_single, Real.norm_of_nonneg (half_pos hε_pos).le]
      rw [hnorm]
      exact half_lt_self hε_pos
    have hy_mem : y ∈ diskWithSpike := interior_subset (hball hy_ball)
    rcases hy_mem with hy_closed | hy_spike
    · rw [mem_closedBall_zero_iff] at hy_closed
      have hnorm_ge : 1 < ‖y‖ := by
        have hcomp : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
        have hy0 : y 0 = t := by
          simp [y]
        rw [hy0, abs_of_pos (by linarith)] at hcomp
        exact ht_gt.trans_le hcomp
      linarith
    · have hy1 : y 1 = 0 := hy_spike.2
      have hy1_eq : y 1 = ε / 2 := by
        simp [y]
      linarith
  have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
      t • EuclideanSpace.single 0 (1 : ℝ) ∈ interior diskWithSpike} := ⟨1, hle_one⟩
  rw [rayExitDist_def]
  refine le_antisymm (csSup_le ⟨0, le_rfl, hball_int (by simp)⟩ hle_one) ?_
  refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
  by_cases hδ : 1 ≤ δ
  · have hnn : 0 ≤ sSup {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
        t • EuclideanSpace.single 0 (1 : ℝ) ∈ interior diskWithSpike} :=
      Real.sSup_nonneg fun _ ht ↦ ht.1
    linarith
  · push Not at hδ
    let t : ℝ := 1 - δ / 2
    have ht_pos : 0 < t := by
      dsimp only [t]
      linarith
    have ht_lt : t < 1 := by
      dsimp only [t]
      linarith
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) +
        t • EuclideanSpace.single 0 (1 : ℝ) ∈ interior diskWithSpike := by
      refine hball_int ?_
      rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hv_norm : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)‖ = 1 := by
        rw [PiLp.norm_single]
        simp
      rwa [hv_norm, mul_one]
    have hle : t ≤ sSup {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) +
        t • EuclideanSpace.single 0 (1 : ℝ) ∈ interior diskWithSpike} :=
      le_csSup hbdd ⟨ht_pos.le, hmem⟩
    dsimp only [t] at hle
    linarith

/-- Counterexample on the compact star-convex set `diskWithSpike = closedBall 0 1 ∪ ([1, 2] × {0})`
in `ℝ²`: with `0 ∈ interior C` and ray direction `v = (1, 0)`, the interior exit distance is
`t* = rayExitDist C 0 v = 1`, yet `t = 3/2 > t*` still satisfies `0 + (3/2) • v ∈ C`. -/
theorem proofStep2_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (y₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      IsClosed C ∧ StarConvex ℝ y₀ C ∧ y₀ ∈ interior C ∧ v ≠ 0 ∧
        rayExitDist C y₀ v < t ∧ y₀ + t • v ∈ C := by
  refine ⟨diskWithSpike, 0, EuclideanSpace.single 0 (1 : ℝ), 3 / 2,
    diskWithSpike_isCompact.isClosed, diskWithSpike_starConvex, ?_, ?_, ?_, ?_⟩
  · exact interior_maximal (subset_union_of_subset_left ball_subset_closedBall _) isOpen_ball
      (mem_ball_self zero_lt_one)
  · intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp at this
  · rw [rayExitDist_diskWithSpike]
    norm_num
  · right
    refine ⟨?_, ?_⟩
    · norm_num [PiLp.single_apply]
    · simp

/-- Counterexample showing closedness and ray boundedness are necessary for ray-exit boundary
attainment: on the open unit ball `C = ball 0 1 ⊂ ℝ²`, `C` is convex and bounded with
`0 ∈ interior C`, yet `0 + rayExitDist C 0 v • v ∉ C`; and on the unbounded convex set `C = univ`,
`rayExitDist C 0 v = 0` and `0 + 0 • v ∉ frontier C`. -/
theorem proposition_redundant_hypotheses_necessary :
    (∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (y₀ v : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ y₀ ∈ interior C ∧ v ≠ 0 ∧
        y₀ + rayExitDist C y₀ v • v ∉ C) ∧
    (∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (y₀ v : EuclideanSpace ℝ (Fin 2)),
      IsClosed C ∧ Convex ℝ C ∧ y₀ ∈ interior C ∧ v ≠ 0 ∧
        y₀ + rayExitDist C y₀ v • v ∉ frontier C) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by
    rw [PiLp.norm_single]
    simp
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [v] at this
  refine ⟨⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0, v, convex_ball 0 1, ?_, hv_ne, ?_⟩,
      ⟨univ, 0, v, isClosed_univ, convex_univ, by simp, hv_ne, ?_⟩⟩
  · rw [isOpen_ball.interior_eq]
    exact mem_ball_self zero_lt_one
  · have hle_one : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • v ∈
        interior (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)}, t ≤ 1 := by
      intro t ht
      dsimp only [mem_ofPred_eq] at ht
      rw [isOpen_ball.interior_eq, zero_add, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ht.1, hv_norm, mul_one] at ht
      exact ht.2.le
    have hbdd : BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • v ∈
        interior (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} := ⟨1, hle_one⟩
    have htStar : rayExitDist (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 v = 1 := by
      rw [rayExitDist_def]
      refine le_antisymm
        (csSup_le ⟨0, le_rfl, by simp [isOpen_ball.interior_eq]⟩ hle_one) ?_
      refine le_of_forall_pos_le_add fun δ hδ_pos ↦ ?_
      by_cases hδ : 1 ≤ δ
      · have hnn : 0 ≤ sSup {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • v ∈
            interior (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)} :=
          Real.sSup_nonneg fun _ ht ↦ ht.1
        linarith
      · push Not at hδ
        have ht_mem : (0 : EuclideanSpace ℝ (Fin 2)) + (1 - δ / 2) • v ∈
            interior (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
          rw [isOpen_ball.interior_eq, zero_add, Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by linarith), hv_norm, mul_one]
          linarith
        have hle := le_csSup hbdd ⟨by linarith, ht_mem⟩
        linarith
    rw [htStar, zero_add, one_smul, Metric.mem_ball, dist_zero_right, hv_norm]
    exact lt_irrefl 1
  · simp [frontier_univ]

end Counterexamples

end Papers.arxiv_2502_00304
