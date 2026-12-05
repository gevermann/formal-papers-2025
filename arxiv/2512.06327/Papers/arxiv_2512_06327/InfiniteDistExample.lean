module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Galstyan, Alexey Tuzhilin, "Curves in
   hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset",
   arXiv:2512.06327, https://arxiv.org/abs/2512.06327. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06327.Preliminaries
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Three-Dimensional Convex Example and Dimension $\ge 3$ Generalization

In `EuclideanSpace ℝ (Fin 3)`, this module constructs the closed lower half-space
`infDistHalfspace = { p | p 2 ≤ 0 }` and the closed convex elliptic cone
`infDistCone = { p | 0 < p 2 ∧ p 1 ≥ (p 0) ^ 2 / p 2 } ∪ { p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 2 = 0 }`,
proves under standard Lean axioms that both sets are nonempty, closed, and convex with zero
infimum set-to-set distance, computes the closed `r`-thickenings of `infDistHalfspace`, and shows
that the intersections `thickeningInter infDistHalfspace infDistCone r` lie at infinite extended
Hausdorff distance for all distinct nonnegative radii `0 ≤ r₁ < r₂`. Consequently, the hyperspace
curve `thickeningInterHyperspace infDistHalfspace_nonempty infDistCone_nonempty` is discontinuous
everywhere (and right-discontinuous at every point of `(0, ∞)`), and this construction embeds
into every real normed space `X` of dimension at least `3` (`3 ≤ Module.rank ℝ X` or
`3 ≤ Module.finrank ℝ X`).

## Main declarations

- `infDistHalfspace`, `infDistCone`, `infDistCone_eq`, `mem_infDistCone_iff`,
  `mem_infDistCone_iff_rotated`
- `infDistHalfspace_nonempty`, `infDistCone_nonempty`, `isClosed_infDistHalfspace`,
  `isClosed_infDistCone`, `convex_infDistHalfspace`, `convex_infDistCone`,
  `infDistCone_rotated_halfspace_counterexample`
- `setDist_infDistHalfspace_infDistCone`, `cthickening_infDistHalfspace_eq`,
  `cthickening_infDistHalfspace_inter_infDistCone_nonempty`
- `hausdorffEDist_infDistExample_eq_top`, `hausdorffEDist_infDistExample_eq_top_of_ne`,
  `hausdorffEDist_thickeningInter_infDistExample_eq_top`,
  `hausdorffEDist_thickeningInter_infDistExample_eq_top_of_ne`
- `not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ioi`,
  `not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ici`,
  `not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Iio`,
  `not_tendsto_hausdorffEDist_infDistExample_nhds`
- `infDistExampleCloseds`, `not_continuousWithinAt_infDistExampleCloseds_Ici`,
  `not_continuousAt_infDistExampleCloseds`
- `not_continuousWithinAt_infDistExampleHyperspace_Ici`,
  `not_continuousAt_infDistExampleHyperspace`, `not_continuous_infDistExampleHyperspace`
- `exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank`,
  `exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_finrank`

## Source correspondence

In `sn-article.tex`:
- Abstract (line 58): `exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank`,
  `exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_finrank`.
- `\label{ex:infinity_distance}` (lines 451–474): `infDistHalfspace`, `infDistCone`,
  `infDistCone_eq`, `mem_infDistCone_iff_rotated`, `infDistHalfspace_nonempty`,
  `infDistCone_nonempty`, `convex_infDistHalfspace`, `convex_infDistCone`,
  `infDistCone_rotated_halfspace_counterexample`, `setDist_infDistHalfspace_infDistCone`,
  `cthickening_infDistHalfspace_eq`, `hausdorffEDist_infDistExample_eq_top`,
  `hausdorffEDist_infDistExample_eq_top_of_ne`,
  `hausdorffEDist_thickeningInter_infDistExample_eq_top`,
  `hausdorffEDist_thickeningInter_infDistExample_eq_top_of_ne`,
  `not_tendsto_hausdorffEDist_infDistExample_nhds`,
  `not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ici`,
  `not_continuousAt_infDistExampleCloseds`, `not_continuousWithinAt_infDistExampleCloseds_Ici`,
  `not_continuousWithinAt_infDistExampleHyperspace_Ici`,
  `not_continuousAt_infDistExampleHyperspace`, `not_continuous_infDistExampleHyperspace`.

## Formalization Notes

- In Example `\label{ex:infinity_distance}` (`arXiv:2512.06327`, `sn-article.tex` line 467), the
  text asserts that after rotating the `(e₂, e₃)`-plane by `-π / 4`, intersecting the double
  cone `{ q | (q 0) ^ 2 + (q 1) ^ 2 / 2 - (q 2) ^ 2 / 2 ≤ 0 }` with the half-space
  `{ q | q 1 ≤ q 2 }` yields the upper cone `{ q | 0 ≤ q 2 ∧ (q 0) ^ 2 + (q 1) ^ 2 / 2 -
  (q 2) ^ 2 / 2 ≤ 0 }`. In fact, that intersection contains points of the lower cone such as
  `q₁ = (0, -1, -1)` (whose preimage `(0, -√2, 0)` lies outside `infDistCone`) and is not
  even convex, since the midpoint `(0, -1 / 2, 0)` of `q₁` and `(0, 0, 1)` violates the
  quadratic cone inequality (`infDistCone_rotated_halfspace_counterexample`). The convexity proof
  `convex_infDistCone` avoids this step by working directly with the algebraic characterization
  `0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (p 0) ^ 2 ≤ p 1 * p 2`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06327

open Filter Metric PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Definitions and Algebraic Characterizations -/

/-- The closed lower half-space `{ p | p 2 ≤ 0 }` in `EuclideanSpace ℝ (Fin 3)`. -/
def infDistHalfspace : Set (EuclideanSpace ℝ (Fin 3)) :=
  { p | p 2 ≤ 0 }

/-- Definitional unfolding of `infDistHalfspace`. -/
theorem infDistHalfspace_def :
    infDistHalfspace = { p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ 0 } :=
  rfl

@[simp, grind =]
theorem mem_infDistHalfspace_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ infDistHalfspace ↔ p 2 ≤ 0 :=
  Iff.rfl

/-- The convex parabolic-section cone
`{ p | 0 < p 2 ∧ p 1 ≥ (p 0) ^ 2 / p 2 } ∪ { p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 2 = 0 }`
in `EuclideanSpace ℝ (Fin 3)`. -/
def infDistCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  { p | 0 < p 2 ∧ p 1 ≥ (p 0) ^ 2 / p 2 } ∪ { p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 2 = 0 }

/-- Definitional unfolding of `infDistCone`. -/
theorem infDistCone_def :
    infDistCone =
      { p : EuclideanSpace ℝ (Fin 3) | 0 < p 2 ∧ p 1 ≥ (p 0) ^ 2 / p 2 } ∪
        { p : EuclideanSpace ℝ (Fin 3) | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 2 = 0 } :=
  rfl

/-- Polynomial inequality characterization of `infDistCone`: a point `(x, y, z)` lies in
`infDistCone` if and only if `0 ≤ y`, `0 ≤ z`, and `x ^ 2 ≤ y * z`. -/
theorem infDistCone_eq :
    infDistCone = { p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (p 0) ^ 2 ≤ p 1 * p 2 } := by
  ext p
  simp only [infDistCone_def, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨hp2, hp1⟩ | ⟨hp0, hp1, hp2⟩)
    · have hnn : 0 ≤ (p 0) ^ 2 / p 2 := div_nonneg (sq_nonneg (p 0)) hp2.le
      exact ⟨hnn.trans hp1, hp2.le, (div_le_iff₀ hp2).mp hp1⟩
    · simp [hp0, hp1, hp2]
  · rintro ⟨hp1, hp2, hsq⟩
    rcases eq_or_lt_of_le hp2 with h0 | hp2_pos
    · right
      have hp2' : p 2 = 0 := h0.symm
      have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0)]
      exact ⟨hp0, hp1, hp2'⟩
    · left
      exact ⟨hp2_pos, (div_le_iff₀ hp2_pos).mpr hsq⟩

@[simp, grind =]
theorem mem_infDistCone_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ infDistCone ↔ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ (p 0) ^ 2 ≤ p 1 * p 2 := by
  rw [infDistCone_eq]
  rfl

/-- Characterization of `infDistCone` as the upper sheet of the filled elliptic cone obtained by
rotating the `(e₂, e₃)`-plane through `-π / 4`: in rotated coordinates `y' = (y - z) / √2` and
`z' = (y + z) / √2`, `p ∈ infDistCone` holds if and only if `0 ≤ z'` and
`x ^ 2 + y' ^ 2 / 2 - z' ^ 2 / 2 ≤ 0`. -/
theorem mem_infDistCone_iff_rotated {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ infDistCone ↔
      0 ≤ (p 1 + p 2) / √2 ∧
        (p 0) ^ 2 + ((p 1 - p 2) / √2) ^ 2 / 2 - ((p 1 + p 2) / √2) ^ 2 / 2 ≤ 0 := by
  rw [mem_infDistCone_iff]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hquad :
      (p 0) ^ 2 + ((p 1 - p 2) / √2) ^ 2 / 2 - ((p 1 + p 2) / √2) ^ 2 / 2 =
        (p 0) ^ 2 - p 1 * p 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hquad, div_nonneg_iff]
  constructor
  · rintro ⟨hp1, hp2, hsq⟩
    exact ⟨Or.inl ⟨by linarith, hsqrt2_pos.le⟩, by linarith⟩
  · rintro ⟨hsum | ⟨_, hbad⟩, hsq⟩
    · have h12 : 0 ≤ p 1 + p 2 := hsum.1
      have hprod : (p 0) ^ 2 ≤ p 1 * p 2 := by linarith
      have hmul : 0 ≤ p 1 * p 2 := (sq_nonneg (p 0)).trans hprod
      refine ⟨?_, ?_, hprod⟩
      · by_contra hp1
        push Not at hp1
        nlinarith
      · by_contra hp2
        push Not at hp2
        nlinarith
    · exact absurd hbad (not_le_of_gt hsqrt2_pos)

/-! ### Nonemptiness, Closedness, Convexity, and Thickenings -/

/-- The half-space `infDistHalfspace` is nonempty (containing the origin). -/
theorem infDistHalfspace_nonempty : infDistHalfspace.Nonempty :=
  ⟨0, by simp⟩

/-- The cone `infDistCone` is nonempty (containing the origin). -/
theorem infDistCone_nonempty : infDistCone.Nonempty :=
  ⟨0, by simp⟩

/-- The half-space `infDistHalfspace` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_infDistHalfspace : IsClosed infDistHalfspace :=
  isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const

/-- The cone `infDistCone` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_infDistCone : IsClosed infDistCone := by
  rw [infDistCone_eq]
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 := PiLp.continuous_apply 2 _ 1
  have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 := PiLp.continuous_apply 2 _ 2
  exact (isClosed_le continuous_const hc1).inter
    ((isClosed_le continuous_const hc2).inter
      (isClosed_le (hc0.pow 2) (hc1.mul hc2)))

/-- The half-space `infDistHalfspace` is convex over `ℝ`. -/
theorem convex_infDistHalfspace : Convex ℝ infDistHalfspace := by
  intro p hp q hq a b ha hb _
  simp only [mem_infDistHalfspace_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  nlinarith

/-- The cone `infDistCone` is convex over `ℝ`. -/
theorem convex_infDistCone : Convex ℝ infDistCone := by
  intro p hp q hq a b ha hb _
  rw [mem_infDistCone_iff] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp⟩
  rcases hq with ⟨hq1, hq2, hq⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcross : 2 * p 0 * q 0 ≤ p 1 * q 2 + q 1 * p 2 := by
    rcases eq_or_lt_of_le hp2 with hp20 | hp2_pos
    · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0)]
      rw [hp0]
      nlinarith
    · rcases eq_or_lt_of_le hq2 with hq20 | hq2_pos
      · have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0)]
        rw [hq0]
        nlinarith
      · have hpos : 0 < p 2 * q 2 := mul_pos hp2_pos hq2_pos
        have hid :
            p 2 * q 2 * (p 1 * q 2 + q 1 * p 2 - 2 * p 0 * q 0) =
              (q 2) ^ 2 * (p 1 * p 2 - (p 0) ^ 2) +
                (p 2) ^ 2 * (q 1 * q 2 - (q 0) ^ 2) +
                (p 0 * q 2 - q 0 * p 2) ^ 2 := by ring
        have hnn : 0 ≤ p 2 * q 2 * (p 1 * q 2 + q 1 * p 2 - 2 * p 0 * q 0) := by
          rw [hid]
          nlinarith [sq_nonneg (p 0 * q 2 - q 0 * p 2), sq_nonneg (p 2), sq_nonneg (q 2)]
        linarith [(mul_nonneg_iff_of_pos_left hpos).mp hnn]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have hexp :
      (a * p 1 + b * q 1) * (a * p 2 + b * q 2) - (a * p 0 + b * q 0) ^ 2 =
        a ^ 2 * (p 1 * p 2 - (p 0) ^ 2) +
          b ^ 2 * (q 1 * q 2 - (q 0) ^ 2) +
          a * b * (p 1 * q 2 + q 1 * p 2 - 2 * p 0 * q 0) := by ring
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

/-- The infimum set-to-set distance between `infDistHalfspace` and `infDistCone` is `0`, witnessed
by their common point `0`. -/
theorem setDist_infDistHalfspace_infDistCone :
    Metric.setDist infDistHalfspace infDistCone = 0 := by
  refine le_antisymm ?_ (Metric.setDist_nonneg _ _)
  have h0A : (0 : EuclideanSpace ℝ (Fin 3)) ∈ infDistHalfspace := by simp
  have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ infDistCone := by simp
  exact (Metric.setDist_le_dist_of_mem h0A h0B).trans_eq (dist_self 0)

private lemma abs_sub_apply_le_dist (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |u i - v i| ≤ dist u v := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) i

/-- For any nonnegative radius `0 ≤ r`, the closed `r`-thickening of `infDistHalfspace` is the
shifted half-space `{ p | p 2 ≤ r }`. -/
theorem cthickening_infDistHalfspace_eq {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r infDistHalfspace = { p : EuclideanSpace ℝ (Fin 3) | p 2 ≤ r } := by
  ext p
  simp only [mem_cthickening_iff, mem_ofPred_eq]
  constructor
  · intro hp
    by_cases hp2 : p 2 ≤ 0
    · exact hp2.trans hr
    · push Not at hp2
      have hle : ENNReal.ofReal (p 2) ≤ Metric.infEDist p infDistHalfspace := by
        rw [Metric.le_infEDist]
        intro q hq
        rw [mem_infDistHalfspace_iff] at hq
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoord := abs_sub_apply_le_dist p q 2
        linarith [le_abs_self (p 2 - q 2)]
      exact (ENNReal.ofReal_le_ofReal_iff hr).mp (hle.trans hp)
  · intro hp
    by_cases hp2 : p 2 ≤ 0
    · exact Metric.self_subset_cthickening _ hp2
    · push Not at hp2
      let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p 0, p 1, 0]
      have hq : q ∈ infDistHalfspace := by simp [q]
      have hdist : dist p q = p 2 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
        simp [q, Real.sqrt_sq hp2.le]
      refine (Metric.infEDist_le_edist_of_mem hq).trans ?_
      rw [edist_dist, hdist]
      exact ENNReal.ofReal_le_ofReal hp

/-- For every radius `r`, the intersection `Metric.cthickening r infDistHalfspace ∩ infDistCone`
is nonempty (containing `0`). -/
theorem cthickening_infDistHalfspace_inter_infDistCone_nonempty (r : ℝ) :
    (Metric.cthickening r infDistHalfspace ∩ infDistCone).Nonempty :=
  ⟨0, Metric.self_subset_cthickening _ (by simp), by simp⟩

/-! ### Pairwise Infinite Hausdorff Distance and Discontinuity -/

private noncomputable def parabolaSlicePoint (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t, t ^ 2 / r, r]

private lemma parabolaSlicePoint_mem {r : ℝ} (hr : 0 < r) (t : ℝ) :
    parabolaSlicePoint r t ∈ Metric.cthickening r infDistHalfspace ∩ infDistCone := by
  refine ⟨?_, ?_⟩
  · rw [cthickening_infDistHalfspace_eq hr.le]
    simp [parabolaSlicePoint]
  · rw [infDistCone_def]
    left
    simp [parabolaSlicePoint, hr]

/-- For all `0 ≤ r₁ < r₂`, the extended Hausdorff distance between the convex intersections
`Metric.cthickening r₁ infDistHalfspace ∩ infDistCone` and
`Metric.cthickening r₂ infDistHalfspace ∩ infDistCone` is infinite (`⊤`). -/
theorem hausdorffEDist_infDistExample_eq_top {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    Metric.hausdorffEDist
      (Metric.cthickening r₁ infDistHalfspace ∩ infDistCone)
      (Metric.cthickening r₂ infDistHalfspace ∩ infDistCone) = ⊤ := by
  have hr₂ : 0 < r₂ := hr₁.trans_lt hlt
  refine ENNReal.eq_top_of_forall_nnreal_le fun K₀ ↦ ?_
  set K : ℝ := (K₀ : ℝ) + 1
  have hK : 0 < K := by positivity
  have hK₀_le : (K₀ : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hK₀_le.trans ?_
  rw [Metric.hausdorffEDist_comm]
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · have hu : parabolaSlicePoint r₂ K ∈
        Metric.cthickening r₂ infDistHalfspace ∩ infDistCone :=
      parabolaSlicePoint_mem hr₂ K
    refine (Metric.le_infEDist.mpr fun v hv ↦ ?_).trans
      (Metric.infEDist_le_hausdorffEDist_of_mem hu)
    rcases hv with ⟨hvA, hvB⟩
    rw [cthickening_infDistHalfspace_eq le_rfl] at hvA
    rw [mem_infDistCone_iff] at hvB
    rcases hvB with ⟨_, hv2, hvsq⟩
    have hv2_zero : v 2 = 0 := le_antisymm hvA hv2
    have hv0_zero : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcoord := abs_sub_apply_le_dist (parabolaSlicePoint r₂ K) v 0
    have h0 : parabolaSlicePoint r₂ K 0 = K := rfl
    rw [h0, hv0_zero, sub_zero, abs_of_pos hK] at hcoord
    exact hcoord
  · set t : ℝ := K + (2 * r₂ * K + r₁ * r₂) / (r₂ - r₁)
    have hsub_pos : 0 < r₂ - r₁ := sub_pos.mpr hlt
    have hfrac_pos : 0 < (2 * r₂ * K + r₁ * r₂) / (r₂ - r₁) := by positivity
    have ht_gt_K : K < t := by linarith
    have hu : parabolaSlicePoint r₂ t ∈
        Metric.cthickening r₂ infDistHalfspace ∩ infDistCone :=
      parabolaSlicePoint_mem hr₂ t
    refine (Metric.le_infEDist.mpr fun v hv ↦ ?_).trans
      (Metric.infEDist_le_hausdorffEDist_of_mem hu)
    rcases hv with ⟨hvA, hvB⟩
    rw [cthickening_infDistHalfspace_eq hr₁] at hvA
    rw [mem_infDistCone_iff] at hvB
    rcases hvB with ⟨hv1, _, hvsq⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hdx : K ≤ |t - v 0|
    · have hcoord := abs_sub_apply_le_dist (parabolaSlicePoint r₂ t) v 0
      have h0 : parabolaSlicePoint r₂ t 0 = t := rfl
      rw [h0] at hcoord
      exact hdx.trans hcoord
    · push Not at hdx
      have hv0_gt : t - K < v 0 := by linarith [le_abs_self (t - v 0)]
      have htk_pos : 0 < t - K := sub_pos.mpr ht_gt_K
      have hv0_sq : (t - K) ^ 2 ≤ (v 0) ^ 2 := by nlinarith
      have hv1_bound : (t - K) ^ 2 ≤ v 1 * r₁ :=
        hv0_sq.trans (hvsq.trans (mul_le_mul_of_nonneg_left hvA hv1))
      have ht_rel : (r₂ - r₁) * t = (r₂ - r₁) * K + (2 * r₂ * K + r₁ * r₂) := by
        dsimp only [t]
        rw [mul_add, mul_div_cancel₀ _ hsub_pos.ne']
      have hlin_gt : r₁ * r₂ < (r₂ - r₁) * t - 2 * r₂ * K := by
        nlinarith [mul_pos hsub_pos hK]
      have hquad_gt : K * (r₁ * r₂) < r₂ * (t - K) ^ 2 - r₁ * t ^ 2 := by
        have hid : r₂ * (t - K) ^ 2 - r₁ * t ^ 2 =
            t * ((r₂ - r₁) * t - 2 * r₂ * K) + r₂ * K ^ 2 := by ring
        rw [hid]
        nlinarith [mul_pos hr₁_pos hr₂, mul_pos hr₂ (sq_pos_of_pos hK)]
      have hprod_gt : K * (r₁ * r₂) < (v 1 - t ^ 2 / r₂) * (r₁ * r₂) := by
        have hmul : (v 1 - t ^ 2 / r₂) * (r₁ * r₂) = v 1 * r₁ * r₂ - r₁ * t ^ 2 := by
          rw [sub_mul, div_mul_eq_mul_div, ← mul_assoc (t ^ 2) r₁ r₂,
            mul_div_cancel_right₀ _ hr₂.ne']
          ring
        rw [hmul]
        nlinarith [mul_le_mul_of_nonneg_left hv1_bound hr₂.le]
      have hdy : K < v 1 - t ^ 2 / r₂ :=
        lt_of_mul_lt_mul_right hprod_gt (mul_pos hr₁_pos hr₂).le
      have hcoord := abs_sub_apply_le_dist (parabolaSlicePoint r₂ t) v 1
      have h1 : parabolaSlicePoint r₂ t 1 = t ^ 2 / r₂ := rfl
      rw [h1, abs_sub_comm] at hcoord
      linarith [le_abs_self (v 1 - t ^ 2 / r₂)]

/-- Symmetric form: for any nonnegative radii `0 ≤ r₁`, `0 ≤ r₂` with `r₁ ≠ r₂`, the extended
Hausdorff distance between the corresponding intersections with `infDistCone` is `⊤`. -/
theorem hausdorffEDist_infDistExample_eq_top_of_ne {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hne : r₁ ≠ r₂) :
    Metric.hausdorffEDist
      (Metric.cthickening r₁ infDistHalfspace ∩ infDistCone)
      (Metric.cthickening r₂ infDistHalfspace ∩ infDistCone) = ⊤ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hausdorffEDist_infDistExample_eq_top hr₁ hlt
  · rw [Metric.hausdorffEDist_comm]
    exact hausdorffEDist_infDistExample_eq_top hr₂ hgt

/-- Right-discontinuity in `Metric.hausdorffEDist` along `(r₀, ∞)` at every `r₀ ≥ 0` (in particular
at `r₀ = 0`): `Metric.hausdorffEDist (F_r) (F_{r₀})` does not tend to `0` as `r → r₀⁺`. -/
theorem not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ioi {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ¬ Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist
        (Metric.cthickening r infDistHalfspace ∩ infDistCone)
        (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone))
      (𝓝[>] r₀) (𝓝 0) := by
  intro h
  have hev := h.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞)))
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  have hmem : r₀ + δ / 2 ∈ Metric.ball r₀ δ ∩ Set.Ioi r₀ := by
    refine ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hlt : Metric.hausdorffEDist
      (Metric.cthickening (r₀ + δ / 2) infDistHalfspace ∩ infDistCone)
      (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone) < 1 := hball hmem
  rw [Metric.hausdorffEDist_comm,
    hausdorffEDist_infDistExample_eq_top hr₀ (by linarith)] at hlt
  exact not_top_lt hlt

/-- Right-discontinuity in `Metric.hausdorffEDist` on `[r₀, ∞)` at every `r₀ ≥ 0` (in particular at
`r₀ = 0`). -/
theorem not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ici {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ¬ Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist
        (Metric.cthickening r infDistHalfspace ∩ infDistCone)
        (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone))
      (𝓝[≥] r₀) (𝓝 0) :=
  fun h ↦ not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ioi hr₀
    (h.mono_left (nhdsWithin_mono r₀ Set.Ioi_subset_Ici_self))

/-- Left-discontinuity in `Metric.hausdorffEDist` along `(-∞, r₀)` at every `r₀ > 0`: for `r < r₀`
sufficiently close to `r₀` (so `0 < r < r₀`), `Metric.hausdorffEDist (F_r) (F_{r₀}) = ⊤`. -/
theorem not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Iio {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist
        (Metric.cthickening r infDistHalfspace ∩ infDistCone)
        (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone))
      (𝓝[<] r₀) (𝓝 0) := by
  intro h
  have hev := h.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞)))
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  set ε : ℝ := min (δ / 2) (r₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos hr₀)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_le_r₀ : ε ≤ r₀ := (min_le_right _ _).trans (half_le_self hr₀.le)
  have hmem : r₀ - ε ∈ Metric.ball r₀ δ ∩ Set.Iio r₀ := by
    refine ⟨?_, Set.mem_Iio.mpr (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    exact hε_lt_δ
  have hlt : Metric.hausdorffEDist
      (Metric.cthickening (r₀ - ε) infDistHalfspace ∩ infDistCone)
      (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone) < 1 := hball hmem
  rw [hausdorffEDist_infDistExample_eq_top (sub_nonneg.mpr hε_le_r₀) (by linarith)] at hlt
  exact not_top_lt hlt

/-- Discontinuity in `Metric.hausdorffEDist` of `r ↦ Metric.cthickening r infDistHalfspace ∩
infDistCone` at every `r₀ > 0`. -/
theorem not_tendsto_hausdorffEDist_infDistExample_nhds {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist
        (Metric.cthickening r infDistHalfspace ∩ infDistCone)
        (Metric.cthickening r₀ infDistHalfspace ∩ infDistCone))
      (𝓝 r₀) (𝓝 0) :=
  fun h ↦ not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ioi hr₀.le
    (h.mono_left nhdsWithin_le_nhds)

/-- Bundled hyperspace family `r ↦ Metric.cthickening r infDistHalfspace ∩ infDistCone` valued in
`TopologicalSpace.Closeds (EuclideanSpace ℝ (Fin 3))` equipped with the Hausdorff emetric. -/
noncomputable def infDistExampleCloseds (r : ℝ) :
    TopologicalSpace.Closeds (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.cthickening r infDistHalfspace ∩ infDistCone,
    (Metric.isClosed_cthickening).inter isClosed_infDistCone⟩

/-- Definitional unfolding of `infDistExampleCloseds`. -/
theorem infDistExampleCloseds_def (r : ℝ) :
    infDistExampleCloseds r =
      ⟨Metric.cthickening r infDistHalfspace ∩ infDistCone,
        (Metric.isClosed_cthickening).inter isClosed_infDistCone⟩ :=
  rfl

@[simp, grind =]
theorem coe_infDistExampleCloseds (r : ℝ) :
    (infDistExampleCloseds r : Set (EuclideanSpace ℝ (Fin 3))) =
      Metric.cthickening r infDistHalfspace ∩ infDistCone :=
  rfl

/-- Right-discontinuity of `infDistExampleCloseds` on `[r₀, ∞)` at every `r₀ ≥ 0` (in particular at
`r₀ = 0`) in the Hausdorff emetric topology on `TopologicalSpace.Closeds`. -/
theorem not_continuousWithinAt_infDistExampleCloseds_Ici {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    ¬ ContinuousWithinAt infDistExampleCloseds (Set.Ici r₀) r₀ := by
  intro h
  refine not_tendsto_hausdorffEDist_infDistExample_nhdsWithin_Ici hr₀ ?_
  have hed : Filter.Tendsto
      (fun r ↦ edist (infDistExampleCloseds r) (infDistExampleCloseds r₀))
      (𝓝[≥] r₀) (𝓝 (edist (infDistExampleCloseds r₀) (infDistExampleCloseds r₀))) :=
    (Continuous.tendsto continuous_edist _).comp
      (Filter.Tendsto.prodMk_nhds h tendsto_const_nhds)
  simpa [TopologicalSpace.Closeds.edist_eq] using hed

/-- Discontinuity of `infDistExampleCloseds` at every `r₀ > 0` in the Hausdorff emetric topology on
`TopologicalSpace.Closeds`. -/
theorem not_continuousAt_infDistExampleCloseds {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ¬ ContinuousAt infDistExampleCloseds r₀ :=
  fun h ↦ not_continuousWithinAt_infDistExampleCloseds_Ici hr₀.le h.continuousWithinAt

/-! ### Rotated Double-Cone Half-Space Counterexample -/

/-- Counterexample to the rotated double-cone intersection claim (`sn-article.tex`, line 467):
intersecting the rotated double cone `{ q | (q 0) ^ 2 + (q 1) ^ 2 / 2 - (q 2) ^ 2 / 2 ≤ 0 }`
with the half-space `{ q | q 1 ≤ q 2 }` does not yield the upper cone `0 ≤ q 2` and is not even
convex. Indeed, `q₁ = (0, -1, -1)` lies in the intersection `S` with `q₁ 2 = -1 < 0`, its
preimage `p₁ = (0, -√2, 0)` under the `-π / 4` rotation lies outside `infDistCone`, and the
midpoint `(0, -1 / 2, 0)` of `q₁` and `q₂ = (0, 0, 1) ∈ S` lies outside `S`. -/
theorem infDistCone_rotated_halfspace_counterexample :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      { q | (q 0) ^ 2 + (q 1) ^ 2 / 2 - (q 2) ^ 2 / 2 ≤ 0 ∧ q 1 ≤ q 2 }
    (WithLp.toLp 2 ![0, -1, -1] : EuclideanSpace ℝ (Fin 3)) ∈ S ∧
      (WithLp.toLp 2 ![0, -1, -1] : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧
      (WithLp.toLp 2 ![0, -√2, 0] : EuclideanSpace ℝ (Fin 3)) ∉ infDistCone ∧
      ¬ Convex ℝ S := by
  intro S
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, -1]
  have hq₁ : q₁ ∈ S := ⟨by norm_num [q₁], by norm_num [q₁]⟩
  refine ⟨hq₁, by norm_num [q₁], ?_, ?_⟩
  · rw [mem_infDistCone_iff]; rintro ⟨hp1, _, _⟩
    linarith [Real.sqrt_pos.mpr zero_lt_two, show (0 : ℝ) ≤ -√2 from hp1]
  · intro hconv; let q₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hq₂ : q₂ ∈ S := ⟨by norm_num [q₂], by norm_num [q₂]⟩
    have hmid := (hconv hq₁ hq₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hmid
    norm_num [q₁, q₂] at hmid

/-! ### Hyperspace and `thickeningInter` Bridges for the 3D Example -/

/-- Extended Hausdorff distance `⊤` for `thickeningInter infDistHalfspace infDistCone` when
`0 ≤ r₁ < r₂`. -/
theorem hausdorffEDist_thickeningInter_infDistExample_eq_top
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    Metric.hausdorffEDist
      (thickeningInter infDistHalfspace infDistCone r₁)
      (thickeningInter infDistHalfspace infDistCone r₂) = ⊤ :=
  hausdorffEDist_infDistExample_eq_top hr₁ hlt

/-- Extended Hausdorff distance `⊤` for `thickeningInter infDistHalfspace infDistCone` for all
distinct `0 ≤ r₁`, `0 ≤ r₂`. -/
theorem hausdorffEDist_thickeningInter_infDistExample_eq_top_of_ne
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hne : r₁ ≠ r₂) :
    Metric.hausdorffEDist
      (thickeningInter infDistHalfspace infDistCone r₁)
      (thickeningInter infDistHalfspace infDistCone r₂) = ⊤ :=
  hausdorffEDist_infDistExample_eq_top_of_ne hr₁ hr₂ hne

private lemma not_continuousWithinAt_thickeningInterHyperspace_Ici_of_eq_top
    {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (htop : ∀ {r₁ r₂ : ℝ}, Metric.setDist A B < r₁ → Metric.setDist A B < r₂ → r₁ ≠ r₂ →
      Metric.hausdorffEDist (thickeningInter A B r₁) (thickeningInter A B r₂) = ⊤)
    (r₀ : Set.Ioi (Metric.setDist A B)) :
    ¬ ContinuousWithinAt (thickeningInterHyperspace hA_ne hB_ne) (Set.Ici r₀) r₀ := by
  intro h
  have ht := Hyperspace.tendsto_nhds_iff.mp h.tendsto
  simp only [coe_thickeningInterHyperspace] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (ht.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞))))
  let r : Set.Ioi (Metric.setDist A B) := ⟨r₀.1 + δ / 2, lt_trans r₀.2 (by linarith)⟩
  have hr_mem : r ∈ Metric.ball r₀ δ ∩ Set.Ici r₀ := by
    refine ⟨?_, by change r₀.1 ≤ r₀.1 + δ / 2; linarith⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      show (r₀.1 + δ / 2) - r₀.1 = δ / 2 from by ring, abs_of_pos (half_pos hδ)]
    linarith
  have hlt : Metric.hausdorffEDist (thickeningInter A B r.1) (thickeningInter A B r₀.1) < 1 :=
    hball hr_mem
  exact not_top_lt ((htop r.2 r₀.2 (by change r₀.1 + δ / 2 ≠ r₀.1; linarith)) ▸ hlt)

/-- Right-discontinuity of `thickeningInterHyperspace` on `Set.Ici r₀` at every
`r₀ > Metric.setDist infDistHalfspace infDistCone`. -/
theorem not_continuousWithinAt_infDistExampleHyperspace_Ici
    (r₀ : Set.Ioi (Metric.setDist infDistHalfspace infDistCone)) :
    ¬ ContinuousWithinAt
      (thickeningInterHyperspace infDistHalfspace_nonempty infDistCone_nonempty)
      (Set.Ici r₀) r₀ :=
  not_continuousWithinAt_thickeningInterHyperspace_Ici_of_eq_top
    infDistHalfspace_nonempty infDistCone_nonempty
    (fun hr₁ hr₂ hne ↦ hausdorffEDist_thickeningInter_infDistExample_eq_top_of_ne
      (setDist_infDistHalfspace_infDistCone ▸ hr₁.le)
      (setDist_infDistHalfspace_infDistCone ▸ hr₂.le) hne) r₀

/-- Pointwise discontinuity of `thickeningInterHyperspace` at every
`r₀ > Metric.setDist infDistHalfspace infDistCone`. -/
theorem not_continuousAt_infDistExampleHyperspace
    (r₀ : Set.Ioi (Metric.setDist infDistHalfspace infDistCone)) :
    ¬ ContinuousAt
      (thickeningInterHyperspace infDistHalfspace_nonempty infDistCone_nonempty) r₀ :=
  fun h ↦ not_continuousWithinAt_infDistExampleHyperspace_Ici r₀ h.continuousWithinAt

/-- Global discontinuity of `thickeningInterHyperspace` for `(infDistHalfspace, infDistCone)` on
`Set.Ioi (Metric.setDist infDistHalfspace infDistCone)`. -/
theorem not_continuous_infDistExampleHyperspace :
    ¬ Continuous
      (thickeningInterHyperspace infDistHalfspace_nonempty infDistCone_nonempty) :=
  fun h ↦ not_continuousAt_infDistExampleHyperspace
    ⟨Metric.setDist infDistHalfspace infDistCone + 1, lt_add_one _⟩ h.continuousAt

/-! ### Dimension $\ge 3$ Generalization in Real Normed Spaces -/

private lemma hausdorffEDist_image_eq_top_of_antilipschitz
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ M * dist (f x₁) (f x₂))
    {S₁ S₂ : Set X} (htop : Metric.hausdorffEDist S₁ S₂ = ⊤) :
    Metric.hausdorffEDist (f '' S₁) (f '' S₂) = ⊤ := by
  by_contra hfin
  set D : ℝ := (Metric.hausdorffEDist (f '' S₁) (f '' S₂)).toReal
  have hle_D := (ENNReal.ofReal_toReal hfin).ge
  have hstep : ∀ A B : Set X, Metric.hausdorffEDist (f '' A) (f '' B) ≤ ENNReal.ofReal D →
      ∀ x ∈ A, ∃ y ∈ B, edist x y ≤ ENNReal.ofReal (M * (D + 1)) := by
    intro A B hAB x hx
    have hinf : Metric.infEDist (f x) (f '' B) < ENNReal.ofReal (D + 1) :=
      (Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_image_of_mem f hx)).trans_lt
        (hAB.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := Metric.infEDist_lt_iff.mp hinf
    rw [edist_dist] at hz
    exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal ((hf x y).trans
      (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hz).le hM))⟩
  have hle_top := Metric.hausdorffEDist_le_of_mem_edist (hstep S₁ S₂ hle_D)
    (hstep S₂ S₁ (by rwa [Metric.hausdorffEDist_comm]))
  exact (htop ▸ hle_top).not_gt ENNReal.ofReal_lt_top

private lemma opNorm_proj_symm_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : Submodule ℝ X) (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) :
    0 < ‖(EuclideanSpace.proj (2 : Fin 3)).comp e.symm.toContinuousLinearMap‖ := by
  let f := (EuclideanSpace.proj (2 : Fin 3)).comp e.symm.toContinuousLinearMap
  by_contra hc_le; push Not at hc_le
  have h1 := f.le_opNorm (e (WithLp.toLp 2 ![0, 0, 1]))
  rw [le_antisymm hc_le (norm_nonneg f), zero_mul,
    show f (e (WithLp.toLp 2 ![0, 0, 1])) = 1 from by simp [f]] at h1
  norm_num at h1

private lemma infDist_subspace_halfspace_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : Submodule ℝ X) (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V) (y : V) :
    let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] X := V.subtypeL.comp e.toContinuousLinearMap
    let f : V →L[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3)).comp e.symm.toContinuousLinearMap
    Metric.infDist (y : X) (ι '' infDistHalfspace) = max 0 (f y / ‖f‖) := by
  intro ι f
  set c : ℝ := ‖f‖
  have hc_pos : 0 < c := opNorm_proj_symm_pos V e
  have hA_ne : (ι '' infDistHalfspace).Nonempty := infDistHalfspace_nonempty.image ι
  refine le_antisymm ?_ (max_le Metric.infDist_nonneg ((Metric.le_infDist hA_ne).mpr ?_))
  · rcases le_or_gt (f y) 0 with hfy | hfy
    · have hy_mem : (y : X) ∈ ι '' infDistHalfspace :=
        ⟨e.symm y, by rw [mem_infDistHalfspace_iff]; simpa [f] using hfy, by simp [ι]⟩
      rw [Metric.infDist_zero_of_mem hy_mem]
      exact le_max_left _ _
    · refine le_trans (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_max_right 0 (f y / c))
      let r : ℝ := max (c / 2) (c - ε * c ^ 2 / (2 * f y))
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hc_pos) (le_max_left _ _)
      have hr_lt : r < c := max_lt (half_lt_self hc_pos) (sub_lt_self c (by positivity))
      obtain ⟨w₀, hw₀⟩ := f.exists_mul_lt_of_lt_opNorm hr_pos.le hr_lt
      let w : V := if 0 ≤ f w₀ then w₀ else -w₀
      have hw_gt : r * ‖w‖ < f w := by
        by_cases h0 : 0 ≤ f w₀
        · simpa [w, h0, Real.norm_eq_abs, abs_of_nonneg h0] using hw₀
        · push Not at h0
          simpa [w, not_le.mpr h0, Real.norm_eq_abs, abs_of_neg h0] using hw₀
      have hfw_pos : 0 < f w := (mul_nonneg hr_pos.le (norm_nonneg w)).trans_lt hw_gt
      let z : V := y - (f y / f w) • w
      have hz_mem : (z : X) ∈ ι '' infDistHalfspace := ⟨e.symm z,
        (by rw [mem_infDistHalfspace_iff]; change f z ≤ 0
            simp [z, div_mul_cancel₀ _ hfw_pos.ne']),
        by simp [ι]⟩
      have hdist_le : dist (y : X) (z : X) ≤ f y / r := by
        have hdist_eq : dist (y : X) (z : X) = (f y / f w) * ‖w‖ := by
          change dist y z = _
          rw [dist_eq_norm, show y - z = (f y / f w) • w from by dsimp [z]; module, norm_smul,
            Real.norm_of_nonneg (div_nonneg hfy.le hfw_pos.le)]
        rw [hdist_eq, le_div_iff₀' hr_pos,
          show r * ((f y / f w) * ‖w‖) = (f y / f w) * (r * ‖w‖) from by ring]
        exact (mul_le_mul_of_nonneg_left hw_gt.le (by positivity)).trans_eq
          (div_mul_cancel₀ _ hfw_pos.ne')
      have hdiv_le : f y / r ≤ f y / c + ε := by
        have hcr : c - r ≤ ε * c ^ 2 / (2 * f y) := sub_le_comm.mp (le_max_right _ _)
        have hnum : f y * (c - r) ≤ ε * c ^ 2 / 2 :=
          (mul_le_mul_of_nonneg_left hcr hfy.le).trans_eq (by field_simp [hfy.ne'])
        have hden : c ^ 2 / 2 ≤ r * c := by have : c / 2 ≤ r := le_max_left _ _; nlinarith
        rw [← sub_le_iff_le_add', show f y / r - f y / c = (f y * (c - r)) / (r * c) from by
          field_simp [hr_pos.ne', hc_pos.ne']]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
          (by field_simp [hc_pos.ne'])
      exact (Metric.infDist_le_dist_of_mem hz_mem).trans (hdist_le.trans hdiv_le)
  · rintro _ ⟨p, hp, rfl⟩
    rw [div_le_iff₀ hc_pos]
    have hfp : f (e p) ≤ 0 := by simpa [f] using hp
    have hle : f y ≤ ‖f (y - e p)‖ :=
      (le_abs_self _).trans' (by rw [map_sub]; linarith) |>.trans_eq (Real.norm_eq_abs _).symm
    have hnorm : ‖f (y - e p)‖ ≤ c * dist (y : X) (ι p) :=
      (f.le_opNorm (y - e p)).trans_eq (by rw [dist_eq_norm]; rfl)
    linarith [mul_comm c (dist (y : X) (ι p))]

/-- In any real normed space `X` with `(3 : Cardinal) ≤ Module.rank ℝ X`, there exist nonempty
closed convex sets `A, B ⊆ X` with `Metric.setDist A B = 0` such that `thickeningInter A B r₁` and
`thickeningInter A B r₂` lie at infinite extended Hausdorff distance for all distinct `r₁, r₂ ≥ 0`,
and `thickeningInterHyperspace` is nowhere continuous. -/
theorem exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : (3 : Cardinal) ≤ Module.rank ℝ X) :
    ∃ (A B : Set X) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty),
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ Metric.setDist A B = 0 ∧
      (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≠ r₂ →
        Metric.hausdorffEDist (thickeningInter A B r₁) (thickeningInter A B r₂) = ⊤) ∧
      (∀ r₀ : Set.Ioi (Metric.setDist A B),
        ¬ ContinuousAt (thickeningInterHyperspace hA_ne hB_ne) r₀) ∧
      ¬ Continuous (thickeningInterHyperspace hA_ne hB_ne) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := 3) (by simpa using hdim)
  let V : Submodule ℝ X := Submodule.span ℝ (Set.range v)
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b : Module.Basis (Fin 3) ℝ V := Module.Basis.span hv
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] V :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] X := V.subtypeL.comp e.toContinuousLinearMap
  have hι_closed : Topology.IsClosedEmbedding ι :=
    (Submodule.isClosed_of_finiteDimensional V).isClosedEmbedding_subtypeVal.comp
      e.toHomeomorph.isClosedEmbedding
  let A : Set X := ι '' infDistHalfspace
  let B : Set X := ι '' infDistCone
  have hA_ne : A.Nonempty := infDistHalfspace_nonempty.image ι
  have hB_ne : B.Nonempty := infDistCone_nonempty.image ι
  have hsetDist : Metric.setDist A B = 0 := le_antisymm
    ((Metric.setDist_le_dist_of_mem (⟨0, by simp, map_zero ι⟩ : (0 : X) ∈ A)
      (⟨0, by simp, map_zero ι⟩ : (0 : X) ∈ B)).trans_eq (dist_self 0))
    (Metric.setDist_nonneg A B)
  let f : V →L[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3)).comp e.symm.toContinuousLinearMap
  set c : ℝ := ‖f‖
  have hc_pos : 0 < c := opNorm_proj_symm_pos V e
  have hinf_p (p : EuclideanSpace ℝ (Fin 3)) : Metric.infDist (ι p) A = max 0 (p 2 / c) := by
    simpa [ι, A, f, c] using infDist_subspace_halfspace_eq V e (e p)
  have hF_eq : ∀ {r : ℝ}, 0 ≤ r →
      thickeningInter A B r = ι '' (Metric.cthickening (c * r) infDistHalfspace ∩ infDistCone) := by
    intro r hr; ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [mem_thickeningInter_iff_infDist_le hA_ne hr] at hx; rcases hx with ⟨hinf, p, hpB, rfl⟩
      rw [hinf_p] at hinf; refine ⟨p, ⟨?_, hpB⟩, rfl⟩
      rw [cthickening_infDistHalfspace_eq (mul_nonneg hc_pos.le hr)]
      exact mul_comm r c ▸ (div_le_iff₀ hc_pos).mp ((le_max_right 0 _).trans hinf)
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [cthickening_infDistHalfspace_eq (mul_nonneg hc_pos.le hr)] at hpA
      rw [mem_thickeningInter_iff_infDist_le hA_ne hr, hinf_p]
      exact ⟨max_le hr ((div_le_iff₀ hc_pos).mpr (mul_comm c r ▸ hpA)), ⟨p, hpB, rfl⟩⟩
  have hinf_eq_top : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≠ r₂ →
      Metric.hausdorffEDist (thickeningInter A B r₁) (thickeningInter A B r₂) = ⊤ := by
    intro r₁ r₂ hr₁ hr₂ hne; rw [hF_eq hr₁, hF_eq hr₂]
    have hle : ∀ p q : EuclideanSpace ℝ (Fin 3),
        dist p q ≤ ‖(e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ * dist (ι p) (ι q) := by
      intro p q
      have h1 := (e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm (e (p - q))
      change ‖e.symm (e (p - q))‖ ≤ _ at h1
      rw [e.symm_apply_apply, ← dist_eq_norm, map_sub] at h1; simpa [ι, dist_eq_norm] using h1
    exact hausdorffEDist_image_eq_top_of_antilipschitz (norm_nonneg _) hle
      (hausdorffEDist_infDistExample_eq_top_of_ne (mul_nonneg hc_pos.le hr₁)
        (mul_nonneg hc_pos.le hr₂) (fun h ↦ hne (mul_left_cancel₀ hc_pos.ne' h)))
  have hnot_cont := not_continuousWithinAt_thickeningInterHyperspace_Ici_of_eq_top hA_ne hB_ne
    (fun hr₁ hr₂ hne ↦ hinf_eq_top (hsetDist ▸ hr₁.le) (hsetDist ▸ hr₂.le) hne)
  exact ⟨A, B, hA_ne, hB_ne, hι_closed.isClosed_iff_image_isClosed.mp isClosed_infDistHalfspace,
    convex_infDistHalfspace.linear_image ι.toLinearMap,
    hι_closed.isClosed_iff_image_isClosed.mp isClosed_infDistCone,
    convex_infDistCone.linear_image ι.toLinearMap, hsetDist, hinf_eq_top,
    fun r₀ h ↦ hnot_cont r₀ h.continuousWithinAt,
    fun h ↦ hnot_cont ⟨Metric.setDist A B + 1, lt_add_one _⟩ h.continuousAt.continuousWithinAt⟩

/-- Finite-dimensional `Module.finrank` formulation of
`exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank` for
`3 ≤ Module.finrank ℝ X`. -/
theorem exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_finrank
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : 3 ≤ Module.finrank ℝ X) :
    ∃ (A B : Set X) (hA_ne : A.Nonempty) (hB_ne : B.Nonempty),
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ Metric.setDist A B = 0 ∧
      (∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₁ ≠ r₂ →
        Metric.hausdorffEDist (thickeningInter A B r₁) (thickeningInter A B r₂) = ⊤) ∧
      (∀ r₀ : Set.Ioi (Metric.setDist A B),
        ¬ ContinuousAt (thickeningInterHyperspace hA_ne hB_ne) r₀) ∧
      ¬ Continuous (thickeningInterHyperspace hA_ne hB_ne) :=
  exists_convex_hausdorffEDist_thickeningInter_eq_top_of_three_le_rank
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hdim)

end Papers.arxiv_2512_06327
