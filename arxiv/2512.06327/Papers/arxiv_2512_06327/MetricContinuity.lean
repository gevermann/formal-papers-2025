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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Topology.MetricSpace.Thickening

/-!
# Continuity and Discontinuity Examples in Metric and Normed Spaces

Formalization under standard Lean axioms of Figure 1 and Section 2.2.1 of Galstyan and
Tuzhilin, *Curves in hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset*
(`arXiv:2512.06327`, `sn-article.tex` lines 74–81 and 334–376):

- **Non-$1$-Lipschitz Euclidean example (`fig1Rect`, `fig1Tri`)**:
  `Metric.setDist fig1Rect fig1Tri = 1`, while for `1 ≤ r`, `0 < δ`, and `r + δ ≤ 3`
  (e.g. `r = 5 / 4`, `δ = 1 / 4`), `F_{r + δ} ⊈ Metric.cthickening δ F_r` and
  `δ < Metric.hausdorffDist F_r F_{r + δ}`.
- **Right continuity**: for nonempty `A, B` in a metric space with `B`
  compact, `r ↦ thickeningInter A B r` is right-continuous at every `r₀ > Metric.setDist A B` (in
  `Metric.hausdorffEDist`, `Metric.hausdorffDist`, and `Hyperspace X`).
- **Essentiality of compactness**: explicit closed,
  bounded, non-compact witnesses in `ℝ \ {1}` (`Ex1Space`, `ex1A`, `ex1B`) and normed spaces
  (`ex1NormedGenB`, `ℓ²` orthonormal Schauder basis `ex1NormedBasisVec`, and `c₀₀` countable Hamel
  basis `ex1C00Basis`), plus sharpness witnesses on `c₀₀ ⊂ ℓ²` showing that dropping unit-norm or
  separation assumptions yields a compact `B` with right-continuous `F_r` (`ex1ScaledB_isCompact`,
  `continuousWithinAt_ex1ScaledHyperspace_Ici`) or a non-closed `B` (`not_isClosed_ex1UnitConvB`).
- **Left discontinuity**: `ex2Rect` and the compact, path-connected,
  non-convex arch `ex2SetB` in `ℝ²` yield connected `F_r` on `[1, 2)` jumping to a disconnected
  set at `r = 2` with `2 ≤ Metric.hausdorffDist F_r F_2`.

## Main declarations

- `fig1Rect`, `fig1Tri`, `fig1Rect_eq_convexHull`, `fig1Tri_eq_convexHull`,
  `fig1Rect_properties`, `fig1Tri_properties`, `setDist_fig1Rect_fig1Tri`,
  `not_subset_cthickening_fig1`, `lt_hausdorffEDist_fig1`, `lt_hausdorffDist_fig1`,
  `fig1_witness_lt_hausdorffDist`
- `tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici`,
  `tendsto_hausdorffDist_thickeningInter_nhdsWithin_Ici`,
  `continuousWithinAt_thickeningInterHyperspace_Ici`
- `Ex1Space`, `ex1A`, `ex1B`, `ex1B_isClosed`, `ex1B_isBounded`, `ex1B_not_isCompact`,
  `thickeningInter_ex1_one`, `one_le_hausdorffEDist_ex1`,
  `not_tendsto_hausdorffEDist_ex1_nhdsWithin_Ici`, `not_continuousWithinAt_ex1Hyperspace_Ici`
- `ex1NormedGenB`, `ex1NormedGenB_isClosed`, `ex1NormedGenB_isBounded`,
  `ex1NormedGenB_not_isCompact`, `not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici`,
  `not_continuousWithinAt_ex1NormedGenHyperspace_Ici`, `ex1NormedBasisVec`, `ex1NormedA`,
  `ex1NormedB`, `not_finiteDimensional_lp2`, `ex1Normed_properties`,
  `not_tendsto_hausdorffEDist_ex1Normed_nhdsWithin_Ici`,
  `not_continuousWithinAt_ex1NormedHyperspace_Ici`, `ex1C00Subspace`, `ex1C00Basis`,
  `ex1C00_properties`, `not_continuousWithinAt_ex1C00Hyperspace_Ici`, `ex1ScaledBasis`,
  `ex1ScaledB_isCompact`, `continuousWithinAt_ex1ScaledHyperspace_Ici`, `ex1UnitConvBasis`,
  `not_isClosed_ex1UnitConvB`
- `ex2Rect`, `ex2SetB`, `ex2SetB_properties`, `ex2SetB_not_convex`, `ex2SetB_isConnected`,
  `isConnected_thickeningInter_ex2_lt_two`, `not_isPreconnected_thickeningInter_ex2_two`,
  `ofReal_two_le_hausdorffEDist_ex2_lt_two`, `two_le_hausdorffDist_ex2_lt_two`,
  `not_tendsto_hausdorffEDist_ex2_nhdsWithin_Iio`, `not_continuousAt_ex2Hyperspace_two`

## Source correspondence

In `sn-article.tex`:
- Figure 1 (`\label{Examp :image}`, lines 74–81): `fig1Rect`, `fig1Tri`,
  `not_subset_cthickening_fig1`, `lt_hausdorffEDist_fig1`, `lt_hausdorffDist_fig1`,
  `fig1_witness_lt_hausdorffDist`.
- `\label{thm:rightSemicont}` (lines 339–349):
  `tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici`,
  `tendsto_hausdorffDist_thickeningInter_nhdsWithin_Ici`,
  `continuousWithinAt_thickeningInterHyperspace_Ici`.
- `\label{ex:first}` (lines 353–355): `Ex1Space`, `ex1A`, `ex1B`, `ex1B_isClosed`, `ex1B_isBounded`,
  `ex1B_not_isCompact`, `not_tendsto_hausdorffEDist_ex1_nhdsWithin_Ici`,
  `not_continuousWithinAt_ex1Hyperspace_Ici`.
- `\label{ex:first_normed}` (lines 359–361): `ex1NormedGenB`, `ex1NormedGenB_isClosed`,
  `ex1NormedGenB_isBounded`, `ex1NormedGenB_not_isCompact`,
  `not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici`,
  `not_continuousWithinAt_ex1NormedGenHyperspace_Ici`, `ex1NormedBasisVec`, `ex1NormedA`,
  `ex1NormedB`, `not_tendsto_hausdorffEDist_ex1Normed_nhdsWithin_Ici`,
  `not_continuousWithinAt_ex1NormedHyperspace_Ici`, `ex1C00Basis`, `ex1C00_properties`,
  `not_continuousWithinAt_ex1C00Hyperspace_Ici`, `ex1ScaledB_isCompact`,
  `continuousWithinAt_ex1ScaledHyperspace_Ici`, `not_isClosed_ex1UnitConvB`.
- `\label{ex:second}` (lines 365–375): `ex2Rect`, `ex2SetB`, `ex2SetB_properties`,
  `ex2SetB_not_convex`, `ex2SetB_isConnected`, `isConnected_thickeningInter_ex2_lt_two`,
  `not_isPreconnected_thickeningInter_ex2_two`, `two_le_hausdorffDist_ex2_lt_two`,
  `not_tendsto_hausdorffEDist_ex2_nhdsWithin_Iio`, `not_continuousAt_ex2Hyperspace_two`.

## Formalization Notes

- `\label{ex:first_normed}` (`arXiv:2512.06327`, lines 359–361) assumes only a countable basis
  `e₁, e₂, ...` without `‖e_n‖ = 1` or uniform separation `inf_{m ≠ n} ‖e_m - e_n‖ > 0`: without
  normalization `B` can be compact with `F_r` right-continuous at `r = 1` (`ex1ScaledB_isCompact`,
  `continuousWithinAt_ex1ScaledHyperspace_Ici`), and even with `‖e_n‖ = 1` a convergent Hamel basis
  of `c₀₀` makes `B` non-closed (`not_isClosed_ex1UnitConvB`). Adding unit-norm and separation
  hypotheses (`ex1NormedGenB_*`, realized both by `lp.single 2 n 1` in `ℓ²` and by `ex1C00Basis` in
  `c₀₀`) restores all claims.
-/

@[expose] public section

open Filter Metric PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2512_06327

/-! ### Common Euclidean and Discontinuity Helpers -/

section Helpers

private lemma e2_abs_sub_le_dist (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |u i - v i| ≤ dist u v := by simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) i

private lemma e2_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]

private lemma e2_dist_eq_of_sq {u v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : dist u v ^ 2 = r ^ 2) : dist u v = r := by nlinarith [dist_nonneg (x := u) (y := v)]

private lemma isCompact_e2_box {a b c d : ℝ} :
    IsCompact { p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d } := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 := PiLp.continuous_apply 2 _ 1
  refine isCompact_of_isClosed_isBounded ((isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0 continuous_const).inter ((isClosed_le continuous_const hc1).inter
      (isClosed_le hc1 continuous_const))))
    (isBounded_iff_forall_norm_le.mpr ⟨|a| + |b| + |c| + |d|, fun p ⟨ha, hb, hc, hd⟩ ↦ ?_⟩)
  have h0 : |p 0| ≤ |a| + |b| :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
  have h1 : |p 1| ≤ |c| + |d| :=
    abs_le.mpr ⟨by linarith [neg_abs_le c, abs_nonneg d], by linarith [le_abs_self d, abs_nonneg c]⟩
  have hp2 : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by simpa [dist_zero_right] using e2_dist_sq p 0
  have h0sq : (p 0) ^ 2 ≤ (|a| + |b|) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  have h1sq : (p 1) ^ 2 ≤ (|c| + |d|) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
  exact (abs_le_of_sq_le_sq'
    (by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]) (by positivity)).2

private lemma convex_e2_box {a b c d : ℝ} :
    Convex ℝ { p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d } :=
  fun _ ⟨h0a, h0b, h1c, h1d⟩ _ ⟨k0a, k0b, k1c, k1d⟩ u v hu hv huv ↦ by
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid (t : ℝ) : u * t + v * t = t := by rw [← add_mul, huv, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hid a, hid b, hid c, hid d,
    mul_le_mul_of_nonneg_left h0a hu, mul_le_mul_of_nonneg_left k0a hv,
    mul_le_mul_of_nonneg_left h0b hu, mul_le_mul_of_nonneg_left k0b hv,
    mul_le_mul_of_nonneg_left h1c hu, mul_le_mul_of_nonneg_left k1c hv,
    mul_le_mul_of_nonneg_left h1d hu, mul_le_mul_of_nonneg_left k1d hv]

private lemma not_tendsto_nhdsWithin_Ici_of_ge_one {f : ℝ → ℝ≥0∞}
    (hge : ∀ r : ℝ, 1 < r → 1 ≤ f r) : ¬ Filter.Tendsto f (𝓝[≥] 1) (𝓝 0) := by
  intro h; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (h.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞))))
  refine (hball ⟨?_, Set.mem_Ici.mpr (by linarith)⟩).not_ge (hge (1 + δ / 2) (by linarith))
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith

private lemma not_continuousWithinAt_hyperspace_Ici_of {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (h0 : Metric.setDist A B < 1)
    (hdisc : ¬ Filter.Tendsto (fun r ↦ Metric.hausdorffEDist (thickeningInter A B r)
      (thickeningInter A B 1)) (𝓝[≥] 1) (𝓝 0)) :
    ¬ ContinuousWithinAt (thickeningInterHyperspace hA hB) (Set.Ici ⟨1, h0⟩) ⟨1, h0⟩ := by
  intro h; refine hdisc ?_; have ht := h.tendsto; rw [Hyperspace.tendsto_nhds_iff] at ht
  simp only [coe_thickeningInterHyperspace] at ht
  have hsub : Filter.Tendsto
      (fun r : ℝ ↦ (⟨max r 1, h0.trans_le (le_max_right _ _)⟩ : Set.Ioi (Metric.setDist A B)))
      (𝓝[≥] 1) (𝓝[Set.Ici ⟨1, h0⟩] ⟨1, h0⟩) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_subtype_rng.mpr ?_, eventually_nhdsWithin_of_forall fun _ hr ↦ le_max_right _ _⟩
    have hcont : Continuous (fun r : ℝ ↦ max r 1) := continuous_id.max continuous_const
    exact (by simpa using hcont.tendsto (1 : ℝ) :
      Filter.Tendsto (fun r : ℝ ↦ max r 1) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds
  refine (ht.comp hsub).congr' ?_; filter_upwards [self_mem_nhdsWithin] with r hr
  simp [max_eq_left hr]

end Helpers

/-! ### Non-$1$-Lipschitz Euclidean Example (Closed Rectangle and Closed Triangle) -/

section FigureOne

/-- Closed rectangle `[-2, 0] × [-2, 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def fig1Rect : Set (EuclideanSpace ℝ (Fin 2)) := { p | -2 ≤ p 0 ∧ p 0 ≤ 0 ∧ -2 ≤ p 1 ∧ p 1 ≤ 0 }

/-- Definitional unfolding of `fig1Rect`. -/
theorem fig1Rect_def :
    fig1Rect = { p : EuclideanSpace ℝ (Fin 2) | -2 ≤ p 0 ∧ p 0 ≤ 0 ∧ -2 ≤ p 1 ∧ p 1 ≤ 0 } := rfl

/-- Closed triangle `conv {(0, 1), (3, 1), (3, 3)}` in `EuclideanSpace ℝ (Fin 2)`. -/
def fig1Tri : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | 0 ≤ p 0 ∧ p 0 ≤ 3 ∧ 1 ≤ p 1 ∧ p 1 ≤ 1 + (2 / 3 : ℝ) * p 0 }

/-- Definitional unfolding of `fig1Tri`. -/
theorem fig1Tri_def :
    fig1Tri =
      { p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p 0 ∧ p 0 ≤ 3 ∧ 1 ≤ p 1 ∧ p 1 ≤ 1 + (2 / 3 : ℝ) * p 0 } :=
  rfl

@[simp, grind =]
theorem mem_fig1Rect_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fig1Rect ↔ -2 ≤ p 0 ∧ p 0 ≤ 0 ∧ -2 ≤ p 1 ∧ p 1 ≤ 0 := Iff.rfl

@[simp, grind =]
theorem mem_fig1Tri_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fig1Tri ↔ 0 ≤ p 0 ∧ p 0 ≤ 3 ∧ 1 ≤ p 1 ∧ p 1 ≤ 1 + (2 / 3 : ℝ) * p 0 := Iff.rfl

/-- Vertex convex-hull description of `fig1Rect`. -/
theorem fig1Rect_eq_convexHull :
    fig1Rect = convexHull ℝ ({ WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![0, -2],
      WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-2, 0] } : Set (EuclideanSpace ℝ (Fin 2))) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -2]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  refine Subset.antisymm (fun p hp ↦ ?_) (convexHull_min ?_ convex_e2_box)
  · rcases mem_fig1Rect_iff.mp hp with ⟨_, _, _, _⟩; have hconv := convex_convexHull ℝ S
    let u : ℝ := (p 0 + 2) / 2; let v : ℝ := (p 1 + 2) / 2
    have hb := hconv (subset_convexHull ℝ S (Or.inl rfl))
      (subset_convexHull ℝ S (Or.inr (Or.inl rfl))) (by dsimp [u]; linarith)
      (by dsimp [u]; linarith) (sub_add_cancel 1 u)
    have ht := hconv (subset_convexHull ℝ S (Or.inr (Or.inr (Or.inr rfl))))
      (subset_convexHull ℝ S (Or.inr (Or.inr (Or.inl rfl)))) (by dsimp [u]; linarith)
      (by dsimp [u]; linarith) (sub_add_cancel 1 u)
    exact (show (1 - v) • ((1 - u) • v₀ + u • v₁) + v • ((1 - u) • v₃ + u • v₂) = p from by
      ext i; fin_cases i <;> · dsimp [v₀, v₁, v₂, v₃, u, v]; simp; ring) ▸
      hconv hb ht (by dsimp [v]; linarith) (by dsimp [v]; linarith) (sub_add_cancel 1 v)
  · rintro p (rfl | rfl | rfl | rfl) <;> simp

/-- Vertex convex-hull description of `fig1Tri`. -/
theorem fig1Tri_eq_convexHull :
    fig1Tri = convexHull ℝ ({ WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![3, 1],
      WithLp.toLp 2 ![3, 3] } : Set (EuclideanSpace ℝ (Fin 2))) := by
  let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let t₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  let t₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {t₀, t₁, t₂}
  have hconv_tri : Convex ℝ fig1Tri := fun p hp q hq a b ha hb hab ↦ by
    rw [mem_fig1Tri_iff] at hp hq ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * 1 + b * 1 = 1 := by rw [← add_mul, hab, one_mul]
    have h3 : a * 3 + b * 3 = 3 := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith,
      by nlinarith [mul_le_mul_of_nonneg_left hp.2.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2.2 hb]⟩
  refine Subset.antisymm (fun p hp ↦ ?_) (convexHull_min ?_ hconv_tri)
  · rcases mem_fig1Tri_iff.mp hp with ⟨_, _, _, _⟩; have hconv := convex_convexHull ℝ S
    let c₀ : ℝ := 1 - p 0 / 3; let c₁ : ℝ := p 0 / 3 - (p 1 - 1) / 2; let c₂ : ℝ := (p 1 - 1) / 2
    rcases eq_or_lt_of_le (show c₂ ≤ 1 by dsimp [c₂]; linarith) with hc₂_one | hc₂_lt
    · exact (show p = t₂ from by ext i; fin_cases i <;> simp [t₂] <;>
        dsimp [c₂] at hc₂_one <;> linarith) ▸ subset_convexHull ℝ S (Or.inr (Or.inr rfl))
    · have h1c₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂_lt
      let w : EuclideanSpace ℝ (Fin 2) := (c₀ / (1 - c₂)) • t₀ + (c₁ / (1 - c₂)) • t₁
      have hw : w ∈ convexHull ℝ S := hconv (subset_convexHull ℝ S (Or.inl rfl))
        (subset_convexHull ℝ S (Or.inr (Or.inl rfl))) (div_nonneg (by dsimp [c₀]; linarith)
        h1c₂.le) (div_nonneg (by dsimp [c₁]; linarith) h1c₂.le) (by
        rw [← add_div, show c₀ + c₁ = 1 - c₂ by dsimp [c₀, c₁, c₂]; ring, div_self h1c₂.ne'])
      exact (show (1 - c₂) • w + c₂ • t₂ = p from by
        ext i; have hne := h1c₂.ne'; fin_cases i <;>
          · dsimp [w, t₀, t₁, t₂]; simp; field_simp; dsimp [c₀, c₁, c₂]; ring) ▸
        hconv hw (subset_convexHull ℝ S (Or.inr (Or.inr rfl))) h1c₂.le
          (by dsimp [c₂]; linarith) (sub_add_cancel 1 c₂)
  · rintro p (rfl | rfl | rfl) <;> simp; norm_num

/-- `fig1Rect` is nonempty, compact, closed, and convex. -/
theorem fig1Rect_properties :
    fig1Rect.Nonempty ∧ IsCompact fig1Rect ∧ IsClosed fig1Rect ∧ Convex ℝ fig1Rect :=
  ⟨⟨0, by simp [mem_fig1Rect_iff]⟩, isCompact_e2_box, isCompact_e2_box.isClosed, convex_e2_box⟩

/-- `fig1Tri` is nonempty, compact, closed, and convex. -/
theorem fig1Tri_properties :
    fig1Tri.Nonempty ∧ IsCompact fig1Tri ∧ IsClosed fig1Tri ∧ Convex ℝ fig1Tri := by
  have hcpct : IsCompact fig1Tri := by
    rw [fig1Tri_eq_convexHull]; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      (((Set.finite_singleton (WithLp.toLp 2 ![3, 3] : EuclideanSpace ℝ (Fin 2))).insert
        _).insert _)
  exact ⟨⟨WithLp.toLp 2 ![0, 1], by rw [mem_fig1Tri_iff]; simp⟩, hcpct, hcpct.isClosed,
    by rw [fig1Tri_eq_convexHull]; exact convex_convexHull ℝ _⟩

/-- The set-to-set distance between `fig1Rect` and `fig1Tri` is `1`. -/
theorem setDist_fig1Rect_fig1Tri : Metric.setDist fig1Rect fig1Tri = 1 := by
  refine le_antisymm ?_ ?_
  · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, 1]) ^ 2 = 1 ^ 2 := by
      rw [e2_dist_sq]; simp
    exact (Metric.setDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (y := WithLp.toLp 2 ![0, 1]) (by simp) (by rw [mem_fig1Tri_iff]; simp)).trans_eq
      (e2_dist_eq_of_sq zero_le_one hsq)
  · rw [Metric.le_setDist_iff fig1Rect_properties.1 fig1Tri_properties.1]
    intro a ha b hb; rw [mem_fig1Rect_iff] at ha; rw [mem_fig1Tri_iff] at hb
    linarith [e2_abs_sub_le_dist a b 1, neg_le_abs (a 1 - b 1)]

/-- Any point `p ∈ thickeningInter fig1Rect fig1Tri r` (`1 ≤ r`) satisfies `p 0 ≤ √(r ^ 2 - 1)`. -/
theorem fig1_x_le_sqrt_of_mem_thickeningInter {r : ℝ} (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ thickeningInter fig1Rect fig1Tri r) :
    p 0 ≤ √(r ^ 2 - 1) := by
  rw [mem_thickeningInter_iff_infDist_le fig1Rect_properties.1 (by linarith)] at hp
  have hsqrt : √((p 0) ^ 2 + 1) ≤ Metric.infDist p fig1Rect := by
    rw [Metric.le_infDist fig1Rect_properties.1]; intro a ha
    have hp' := mem_fig1Tri_iff.mp hp.2; have ha' := mem_fig1Rect_iff.mp ha
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg,
      by rw [e2_dist_sq]; nlinarith [hp'.1, ha'.2.1, hp'.2.2.1, ha'.2.2.2]⟩
  exact Real.le_sqrt_of_sq_le (by linarith [(Real.sqrt_le_iff.mp (hsqrt.trans hp.1)).2])

/-- For `1 ≤ r ≤ 3`, `(√(r ^ 2 - 1), 1) ∈ thickeningInter fig1Rect fig1Tri r`. -/
theorem fig1_boundary_mem_thickeningInter {r : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    WithLp.toLp 2 ![√(r ^ 2 - 1), 1] ∈ thickeningInter fig1Rect fig1Tri r := by
  rw [mem_thickeningInter_iff_infDist_le fig1Rect_properties.1 (by linarith)]
  have hsq : dist (WithLp.toLp 2 ![√(r ^ 2 - 1), 1])
      (0 : EuclideanSpace ℝ (Fin 2)) ^ 2 = r ^ 2 := by
    rw [e2_dist_sq]; simp [Real.sq_sqrt (by nlinarith : 0 ≤ r ^ 2 - 1)]
  refine ⟨(Metric.infDist_le_dist_of_mem (y := (0 : EuclideanSpace ℝ (Fin 2)))
    (by simp)).trans_eq (e2_dist_eq_of_sq (by linarith) hsq), ?_⟩
  rw [mem_fig1Tri_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩, le_rfl,
    by linarith [Real.sqrt_nonneg (r ^ 2 - 1)]⟩

/-- For `1 ≤ r`, `0 < δ`, and `r + δ ≤ 3`, `F_{r + δ} ⊈ Metric.cthickening δ F_r` on
`(fig1Rect, fig1Tri)`. -/
theorem not_subset_cthickening_fig1 {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (hrδ : r + δ ≤ 3) :
    ¬ (thickeningInter fig1Rect fig1Tri (r + δ) ⊆
        Metric.cthickening δ (thickeningInter fig1Rect fig1Tri r)) := by
  intro hsub; let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√((r + δ) ^ 2 - 1), 1]
  have hFr_ne : (thickeningInter fig1Rect fig1Tri r).Nonempty :=
    ⟨WithLp.toLp 2 ![√(r ^ 2 - 1), 1], fig1_boundary_mem_thickeningInter hr (by linarith)⟩
  have hq_inf : Metric.infDist q (thickeningInter fig1Rect fig1Tri r) ≤ δ :=
    (TauCeti.mem_cthickening_iff_infDist_le hFr_ne hδ.le).mp
      (hsub (fig1_boundary_mem_thickeningInter (by linarith) hrδ))
  have hq_ge : √((r + δ) ^ 2 - 1) - √(r ^ 2 - 1) ≤
      Metric.infDist q (thickeningInter fig1Rect fig1Tri r) := by
    rw [Metric.le_infDist hFr_ne]; intro p hp
    have hp0 := fig1_x_le_sqrt_of_mem_thickeningInter hr hp
    have hcoord := e2_abs_sub_le_dist q p 0; have hq0 : q 0 = √((r + δ) ^ 2 - 1) := rfl
    rw [hq0] at hcoord; linarith [le_abs_self (√((r + δ) ^ 2 - 1) - p 0)]
  have hsqrt_lt : √(r ^ 2 - 1) < r := by rw [Real.sqrt_lt' (by linarith)]; linarith
  have hsq : (√(r ^ 2 - 1) + δ) ^ 2 < (r + δ) ^ 2 - 1 := by
    rw [add_sq, Real.sq_sqrt (by nlinarith)]; nlinarith
  linarith [Real.lt_sqrt_of_sq_lt hsq]

/-- For `1 ≤ r`, `0 < δ`, and `r + δ ≤ 3`, `ENNReal.ofReal δ < Metric.hausdorffEDist F_r F_{r+δ}`
on `(fig1Rect, fig1Tri)`. -/
theorem lt_hausdorffEDist_fig1 {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (hrδ : r + δ ≤ 3) :
    ENNReal.ofReal δ < Metric.hausdorffEDist
      (thickeningInter fig1Rect fig1Tri r) (thickeningInter fig1Rect fig1Tri (r + δ)) := by
  by_contra hle; push Not at hle
  exact not_subset_cthickening_fig1 hr hδ hrδ
    ((hausdorffEDist_le_ofReal_iff_subset_cthickening _ _ δ).mp hle).2

/-- For `1 ≤ r`, `0 < δ`, and `r + δ ≤ 3`, `δ < Metric.hausdorffDist F_r F_{r+δ}` on
`(fig1Rect, fig1Tri)`. -/
theorem lt_hausdorffDist_fig1 {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (hrδ : r + δ ≤ 3) :
    δ < Metric.hausdorffDist
      (thickeningInter fig1Rect fig1Tri r) (thickeningInter fig1Rect fig1Tri (r + δ)) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    ⟨WithLp.toLp 2 ![√(r ^ 2 - 1), 1], fig1_boundary_mem_thickeningInter hr (by linarith)⟩
    ⟨WithLp.toLp 2 ![√((r + δ) ^ 2 - 1), 1], fig1_boundary_mem_thickeningInter (by linarith) hrδ⟩
    (thickeningInter_isCompact fig1Rect fig1Tri_properties.2.1 r).isBounded
    (thickeningInter_isCompact fig1Rect fig1Tri_properties.2.1 (r + δ)).isBounded
  have hlt := lt_hausdorffEDist_fig1 hr hδ hrδ; change δ < (Metric.hausdorffEDist _ _).toReal
  by_contra hle; push Not at hle
  exact hlt.not_ge ((ENNReal.ofReal_toReal hfin).symm.trans_le (ENNReal.ofReal_le_ofReal hle))

/-- Concrete witness at `r = 5 / 4`, `δ = 1 / 4` showing `d_H(F_r, F_{r+δ}) > δ`. -/
theorem fig1_witness_lt_hausdorffDist :
    Metric.setDist fig1Rect fig1Tri < (5 / 4 : ℝ) ∧
      ¬ (thickeningInter fig1Rect fig1Tri (5 / 4 + 1 / 4) ⊆
          Metric.cthickening (1 / 4) (thickeningInter fig1Rect fig1Tri (5 / 4))) ∧
      ENNReal.ofReal (1 / 4) < Metric.hausdorffEDist
        (thickeningInter fig1Rect fig1Tri (5 / 4))
        (thickeningInter fig1Rect fig1Tri (5 / 4 + 1 / 4)) ∧
      (1 / 4 : ℝ) < Metric.hausdorffDist
        (thickeningInter fig1Rect fig1Tri (5 / 4))
        (thickeningInter fig1Rect fig1Tri (5 / 4 + 1 / 4)) :=
  ⟨by rw [setDist_fig1Rect_fig1Tri]; norm_num,
    not_subset_cthickening_fig1 (by norm_num) (by norm_num) (by norm_num),
    lt_hausdorffEDist_fig1 (by norm_num) (by norm_num) (by norm_num),
    lt_hausdorffDist_fig1 (by norm_num) (by norm_num) (by norm_num)⟩

end FigureOne

/-! ### Right Continuity for Compact `B` in Arbitrary Metric Spaces -/

section RightSemicontinuity

private lemma hausdorffEDist_le_of_subset_subset {X : Type*} [PseudoMetricSpace X]
    {K S T : Set X} (hKS : K ⊆ S) (hST : S ⊆ T) :
    Metric.hausdorffEDist S K ≤ Metric.hausdorffEDist T K := by
  by_cases htop : Metric.hausdorffEDist T K = ⊤
  · simp [htop]
  · let r : ℝ := (Metric.hausdorffEDist T K).toReal
    have hr_eq : ENNReal.ofReal r = Metric.hausdorffEDist T K := ENNReal.ofReal_toReal htop
    have hTK := (hausdorffEDist_le_ofReal_iff_subset_cthickening T K r).mp hr_eq.ge
    rw [← hr_eq]; exact (hausdorffEDist_le_ofReal_iff_subset_cthickening S K r).mpr
      ⟨hST.trans hTK.1, hKS.trans (Metric.self_subset_cthickening _)⟩

/-- **Right continuity in `Metric.hausdorffEDist`** for nonempty `A` and compact nonempty `B` in a
metric space. -/
theorem tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hB_cpct : IsCompact B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto (fun r ↦ Metric.hausdorffEDist (thickeningInter A B r)
      (thickeningInter A B r₀)) (𝓝[≥] r₀) (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ r₀ + 1 / ((n : ℝ) + 1)
  let F : ℕ → Set X := fun n ↦ thickeningInter A B (s n)
  have hs_ge (n : ℕ) : r₀ ≤ s n := by
    dsimp [s]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  have hInter : (⋂ n, closure (F n)) = thickeningInter A B r₀ := by
    ext x; simp only [F, mem_iInter, (isClosed_thickeningInter A hB_cpct.isClosed _).closure_eq]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ thickeningInter_mono A B (hs_ge n) hx⟩
    have hr₀_nn : 0 ≤ r₀ := (Metric.setDist_nonneg A B).trans hr₀.le
    rw [mem_thickeningInter_iff_infDist_le hA hr₀_nn]
    refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, (mem_thickeningInter.mp (hx 0)).2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ((mem_thickeningInter_iff_infDist_le hA (hr₀_nn.trans (hs_ge n))).mp (hx n)).1.trans
      (by dsimp [s]; linarith)
  have hlim : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (F n) (thickeningInter A B r₀))
      Filter.atTop (𝓝 0) := by
    have hF_anti : Antitone F := antitone_nat_of_succ_le fun n ↦
      thickeningInter_mono A B (by dsimp [s]; gcongr; norm_num)
    have hF_ne (k : ℕ) : (F k).Nonempty := thickeningInter_nonempty hA hB (hr₀.trans_le (hs_ge k))
    simpa only [hInter] using (iInter_closure_nonempty_and_tendsto_hausdorffEDist hF_anti hF_ne
      (thickeningInter_isCompact A hB_cpct (s 0))).2
  rw [ENNReal.tendsto_nhds_zero] at hlim ⊢; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim ε hε)
  have hsN : r₀ < s N := by dsimp [s]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  filter_upwards [Ico_mem_nhdsGE hsN] with r hr
  exact (hausdorffEDist_le_of_subset_subset
    (thickeningInter_mono A B hr.1) (thickeningInter_mono A B hr.2.le)).trans (hN N le_rfl)

/-- **Right continuity in `Metric.hausdorffDist`** for nonempty `A` and compact nonempty `B`. -/
theorem tendsto_hausdorffDist_thickeningInter_nhdsWithin_Ici {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hB_cpct : IsCompact B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto (fun r ↦ Metric.hausdorffDist (thickeningInter A B r)
      (thickeningInter A B r₀)) (𝓝[≥] r₀) (𝓝 0) := by
  change Filter.Tendsto (fun r ↦ (Metric.hausdorffEDist (thickeningInter A B r)
    (thickeningInter A B r₀)).toReal) (𝓝[≥] r₀) (𝓝 0)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici hA hB hB_cpct hr₀)

/-- **Right continuity in `Hyperspace X`** for `thickeningInterHyperspace` with compact `B`. -/
theorem continuousWithinAt_thickeningInterHyperspace_Ici {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hB_cpct : IsCompact B)
    (r₀ : Set.Ioi (Metric.setDist A B)) :
    ContinuousWithinAt (thickeningInterHyperspace hA hB) (Set.Ici r₀) r₀ := by
  change Filter.Tendsto (thickeningInterHyperspace hA hB) (𝓝[Set.Ici r₀] r₀)
    (𝓝 (thickeningInterHyperspace hA hB r₀))
  rw [Hyperspace.tendsto_nhds_iff]; simp only [coe_thickeningInterHyperspace]
  exact (tendsto_hausdorffEDist_thickeningInter_nhdsWithin_Ici hA hB hB_cpct r₀.2).comp
    (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousWithinAt.tendsto,
      eventually_nhdsWithin_of_forall fun _ hr ↦ hr⟩)

end RightSemicontinuity

/-! ### Essentiality of Compactness in Metric Spaces (`ℝ \ {1}`) -/

section SubspaceDiscontinuityExample

/-- The subset `ℝ \ {1}` used as the ambient metric space for the non-compact discontinuity
example. -/
def ex1SpaceSet : Set ℝ := ({1} : Set ℝ)ᶜ

/-- Definitional unfolding of `ex1SpaceSet`. -/
theorem ex1SpaceSet_def : ex1SpaceSet = ({1} : Set ℝ)ᶜ := rfl

@[simp, grind =]
theorem mem_ex1SpaceSet_iff {x : ℝ} : x ∈ ex1SpaceSet ↔ x ≠ 1 := Iff.rfl

/-- The punctured real line `ℝ \ {1}` with its subspace metric. -/
abbrev Ex1Space : Type := ex1SpaceSet

/-- The point `0` in `Ex1Space`. -/
def ex1Zero : Ex1Space := ⟨0, by simp⟩

/-- Real coercion value of `ex1Zero`. -/
theorem ex1Zero_def : (ex1Zero : ℝ) = 0 := rfl

/-- The sequence of points `1 + 1 / (n + 1)` in `Ex1Space`. -/
noncomputable def ex1Pt (n : ℕ) : Ex1Space :=
  ⟨1 + 1 / ((n : ℝ) + 1), by
    rw [mem_ex1SpaceSet_iff]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩

/-- Real coercion value of `ex1Pt n`. -/
theorem ex1Pt_def (n : ℕ) : (ex1Pt n : ℝ) = 1 + 1 / ((n : ℝ) + 1) := rfl

/-- The singleton `{0}` in `Ex1Space`. -/
def ex1A : Set Ex1Space := {ex1Zero}

/-- Definitional unfolding of `ex1A`. -/
theorem ex1A_def : ex1A = {ex1Zero} := rfl

/-- The closed, bounded, non-compact subset `{0} ∪ {1 + 1 / (n + 1) | n : ℕ}` of `Ex1Space`. -/
noncomputable def ex1B : Set Ex1Space := {ex1Zero} ∪ Set.range ex1Pt

/-- Definitional unfolding of `ex1B`. -/
theorem ex1B_def : ex1B = {ex1Zero} ∪ Set.range ex1Pt := rfl

@[simp, grind =]
theorem mem_ex1A_iff {x : Ex1Space} : x ∈ ex1A ↔ x = ex1Zero := Iff.rfl

@[simp, grind =]
theorem mem_ex1B_iff {x : Ex1Space} :
    x ∈ ex1B ↔ x = ex1Zero ∨ ∃ n : ℕ, ex1Pt n = x := Iff.rfl

/-- `ex1A` and `ex1B` are nonempty with `Metric.setDist ex1A ex1B = 0`. -/
theorem ex1_nonempty_setDist : ex1A.Nonempty ∧ ex1B.Nonempty ∧ Metric.setDist ex1A ex1B = 0 :=
  ⟨⟨ex1Zero, rfl⟩, ⟨ex1Zero, Or.inl rfl⟩,
    le_antisymm ((Metric.setDist_le_dist_of_mem rfl (Or.inl rfl)).trans_eq (dist_self ex1Zero))
      (Metric.setDist_nonneg _ _)⟩

private lemma tail_bound_of_finite_hits {idx : ℕ → ℕ}
    (hfin : ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, idx k ≠ n) (M : ℕ) : ∃ N : ℕ, ∀ k ≥ N, M ≤ idx k := by
  induction M with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ M ih =>
      obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := hfin M
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hge := hN₁ k ((le_max_left _ _).trans hk)
      have hne := hN₂ k ((le_max_right _ _).trans hk); omega

private lemma eq_of_frequently_eq_const {Y : Type*} [MetricSpace Y] {u : ℕ → Y} {x c : Y}
    (hlim : Filter.Tendsto u Filter.atTop (𝓝 x)) (hfreq : ∀ N : ℕ, ∃ k ≥ N, u k = c) :
    x = c := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  obtain ⟨k, hk, hku⟩ := hfreq N; rw [dist_comm, ← hku]; exact (hN k hk).le

private lemma isClosed_zero_union_range {Y : Type*} [MetricSpace Y] (z : Y) (f : ℕ → Y)
    (hdiv : ∀ (u : ℕ → Y) (x : Y) (idx : ℕ → ℕ) (K : ℕ),
      Filter.Tendsto u Filter.atTop (𝓝 x) → (∀ k ≥ K, f (idx k) = u k) →
      (∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, idx k ≠ n) → False) :
    IsClosed ({z} ∪ Set.range f) := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  by_cases hzero : ∀ N : ℕ, ∃ k ≥ N, u k = z
  · exact (eq_of_frequently_eq_const hlim hzero) ▸ Or.inl rfl
  · push Not at hzero; obtain ⟨K, hK⟩ := hzero
    have hidx (k : ℕ) (hk : K ≤ k) : ∃ n : ℕ, f n = u k :=
      (hu k).elim (fun h0 ↦ False.elim (hK k hk h0)) id
    let idx : ℕ → ℕ := fun k ↦ if hk : K ≤ k then (hidx k hk).choose else 0
    have hidx_eq : ∀ k ≥ K, f (idx k) = u k := fun k hk ↦ by
      dsimp [idx]; split_ifs with hle <;> [exact (hidx k hk).choose_spec; exact False.elim (hle hk)]
    by_cases hconst : ∃ n₀ : ℕ, ∀ N : ℕ, ∃ k ≥ N, idx k = n₀
    · obtain ⟨n₀, hn₀⟩ := hconst
      have hval : x = f n₀ := eq_of_frequently_eq_const hlim fun N ↦ by
        obtain ⟨k, hk, heq⟩ := hn₀ (max N K)
        exact ⟨k, (le_max_left _ _).trans hk,
          by rw [← heq, hidx_eq k ((le_max_right _ _).trans hk)]⟩
      exact hval ▸ Or.inr ⟨n₀, rfl⟩
    · push Not at hconst; exact False.elim (hdiv u x idx K hlim hidx_eq hconst)

/-- `ex1B` is closed in `Ex1Space = ℝ \ {1}`. -/
theorem ex1B_isClosed : IsClosed ex1B := by
  refine isClosed_zero_union_range ex1Zero ex1Pt fun u x idx K hlim hidx_eq hconst ↦ ?_
  have hpos : 0 < |(x : ℝ) - 1| / 2 := div_pos (abs_sub_pos.mpr x.2) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hpos
  obtain ⟨N₁, hN₁⟩ := tail_bound_of_finite_hits hconst M
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim (|(x : ℝ) - 1| / 2) hpos
  let k : ℕ := max K (max N₁ N₂)
  have h1 : 1 / ((idx k : ℝ) + 1) < |(x : ℝ) - 1| / 2 := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (hN₁ k ((le_max_left _ _).trans
      (le_max_right _ _))) 1)).trans_lt hM
  have h2 : |(ex1Pt (idx k) : ℝ) - (x : ℝ)| < |(x : ℝ) - 1| / 2 := by
    rw [hidx_eq k (le_max_left _ _), ← Real.dist_eq, ← Subtype.dist_eq]
    exact hN₂ k ((le_max_right _ _).trans (le_max_right _ _))
  have htri : |(x : ℝ) - 1| ≤ |(x : ℝ) - ex1Pt (idx k)| + |(ex1Pt (idx k) : ℝ) - 1| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_add_le ((x : ℝ) - ex1Pt (idx k)) ((ex1Pt (idx k) : ℝ) - 1)
  have hfn1 : |(ex1Pt (idx k) : ℝ) - 1| = 1 / ((idx k : ℝ) + 1) := by
    change |1 + 1 / ((idx k : ℝ) + 1) - 1| = _; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [abs_sub_comm] at h2; linarith

/-- `ex1B` is bounded in `Ex1Space`. -/
theorem ex1B_isBounded : Bornology.IsBounded ex1B := by
  refine (Metric.isBounded_iff_subset_closedBall ex1Zero).mpr ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq]; rcases hx with rfl | ⟨n, rfl⟩
  · simp
  · change |1 + 1 / ((n : ℝ) + 1) - 0| ≤ 2; rw [sub_zero, abs_of_pos (by positivity)]
    linarith [(div_le_one (by positivity)).mpr (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- `ex1B` is not compact in `Ex1Space`. -/
theorem ex1B_not_isCompact : ¬ IsCompact ex1B := by
  intro hcpct; obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hcpct.tendsto_subseq (fun n ↦ Or.inr ⟨n, rfl⟩)
  exact y.2 (tendsto_nhds_unique (continuous_subtype_val.continuousAt.tendsto.comp hφ_lim) (by
    simpa [ex1Pt, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)))

/-- At radius `r = 1`, `thickeningInter ex1A ex1B 1 = {ex1Zero}`. -/
theorem thickeningInter_ex1_one : thickeningInter ex1A ex1B 1 = {ex1Zero} := by
  ext x; rw [mem_thickeningInter_iff_infDist_le ex1_nonempty_setDist.1 zero_le_one]
  simp only [ex1A, Metric.infDist_singleton, mem_ex1B_iff, mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨by simp, Or.inl rfl⟩⟩
  rintro ⟨hdist, rfl | ⟨n, rfl⟩⟩
  · rfl
  · rw [Subtype.dist_eq, Real.dist_eq] at hdist
    change |1 + 1 / ((n : ℝ) + 1) - 0| ≤ 1 at hdist
    rw [sub_zero, abs_of_pos (by positivity)] at hdist
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- For every `r > 1`, `1 ≤ Metric.hausdorffEDist (F_r) (F_1)` on `(ex1A, ex1B)`. -/
theorem one_le_hausdorffEDist_ex1 {r : ℝ} (hr : 1 < r) :
    1 ≤ Metric.hausdorffEDist (thickeningInter ex1A ex1B r) (thickeningInter ex1A ex1B 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  have hmem : ex1Pt n ∈ thickeningInter ex1A ex1B r := by
    rw [mem_thickeningInter_iff_infDist_le ex1_nonempty_setDist.1 (by linarith), ex1A,
      Metric.infDist_singleton, Subtype.dist_eq, Real.dist_eq]
    refine ⟨?_, Or.inr ⟨n, rfl⟩⟩
    change |1 + 1 / ((n : ℝ) + 1) - 0| ≤ r; rw [sub_zero, abs_of_pos (by positivity)]; linarith
  refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hmem)
  rw [thickeningInter_ex1_one, Metric.infEDist_singleton, edist_dist, Subtype.dist_eq, Real.dist_eq,
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_; change 1 ≤ |1 + 1 / ((n : ℝ) + 1) - 0|
  rw [sub_zero, abs_of_pos (by positivity)]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Right-discontinuity of `r ↦ thickeningInter ex1A ex1B r` at `r = 1` in
`Metric.hausdorffEDist`. -/
theorem not_tendsto_hausdorffEDist_ex1_nhdsWithin_Ici :
    ¬ Filter.Tendsto (fun r ↦ Metric.hausdorffEDist
      (thickeningInter ex1A ex1B r) (thickeningInter ex1A ex1B 1)) (𝓝[≥] 1) (𝓝 0) :=
  not_tendsto_nhdsWithin_Ici_of_ge_one fun _ hr ↦ one_le_hausdorffEDist_ex1 hr

/-- Right-discontinuity of `thickeningInterHyperspace` at `r = 1` for `(ex1A, ex1B)`. -/
theorem not_continuousWithinAt_ex1Hyperspace_Ici :
    ¬ ContinuousWithinAt
      (thickeningInterHyperspace ex1_nonempty_setDist.1 ex1_nonempty_setDist.2.1)
      (Set.Ici ⟨1, by rw [ex1_nonempty_setDist.2.2]; exact zero_lt_one⟩)
      ⟨1, by rw [ex1_nonempty_setDist.2.2]; exact zero_lt_one⟩ :=
  not_continuousWithinAt_hyperspace_Ici_of ex1_nonempty_setDist.1 ex1_nonempty_setDist.2.1
    (by rw [ex1_nonempty_setDist.2.2]; exact zero_lt_one)
    not_tendsto_hausdorffEDist_ex1_nhdsWithin_Ici

end SubspaceDiscontinuityExample

/-! ### Essentiality of Compactness in Infinite-Dimensional Normed Spaces -/

section NormedBasisDiscontinuityExample

section GeneralSeparated

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The subset `{0} ∪ {(1 + 1 / (n + 1)) • e n | n : ℕ}` associated with `e : ℕ → X`. -/
noncomputable def ex1NormedGenB (e : ℕ → X) : Set X :=
  {0} ∪ Set.range (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • e n)

/-- Definitional unfolding of `ex1NormedGenB`. -/
theorem ex1NormedGenB_def (e : ℕ → X) :
    ex1NormedGenB e = {0} ∪ Set.range (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • e n) := rfl

@[simp, grind =]
theorem mem_ex1NormedGenB_iff {e : ℕ → X} {x : X} :
    x ∈ ex1NormedGenB e ↔ x = 0 ∨ ∃ n : ℕ, (1 + 1 / ((n : ℝ) + 1)) • e n = x := Iff.rfl

/-- `ex1NormedGenB e` is nonempty (containing `0`). -/
theorem ex1NormedGenB_nonempty (e : ℕ → X) : (ex1NormedGenB e).Nonempty := ⟨0, Or.inl rfl⟩

/-- `Metric.setDist {0} (ex1NormedGenB e) = 0`. -/
theorem setDist_singleton_zero_ex1NormedGenB (e : ℕ → X) :
    Metric.setDist ({0} : Set X) (ex1NormedGenB e) = 0 :=
  le_antisymm ((Metric.setDist_le_dist_of_mem rfl (Or.inl rfl)).trans_eq (dist_self 0))
    (Metric.setDist_nonneg _ _)

private lemma dist_ex1NormedGen_pts {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_sep : ∀ m n, m ≠ n → c ≤ ‖e m - e n‖) {m n : ℕ} (hmn : m ≠ n) :
    c - (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) ≤
      dist ((1 + 1 / ((m : ℝ) + 1)) • e m) ((1 + 1 / ((n : ℝ) + 1)) • e n) := by
  let pm : X := (1 + 1 / ((m : ℝ) + 1)) • e m; let pn : X := (1 + 1 / ((n : ℝ) + 1)) • e n
  have hc1 : c ≤ ‖(1 + 1 / ((m : ℝ) + 1)) • (e m - e n)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [hc_sep m n hmn, show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity, hc_pos]
  have hc2 : ‖(1 + 1 / ((m : ℝ) + 1)) • (e m - e n)‖ ≤
      dist pm pn + |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)| := by
    rw [show (1 + 1 / ((m : ℝ) + 1)) • (e m - e n) =
      (pm - pn) - (1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)) • e n from by dsimp [pm, pn]; module]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, he_norm n, mul_one]
  have habs := abs_sub (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1))
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at habs
  linarith

private lemma half_c_lt_dist_ex1NormedGen {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_sep : ∀ m n, m ≠ n → c ≤ ‖e m - e n‖)
    {M i j : ℕ} (hM : 1 / ((M : ℝ) + 1) < c / 4) (hi : M ≤ i) (hj : M ≤ j) (hij : i ≠ j) :
    c / 2 < dist ((1 + 1 / ((i : ℝ) + 1)) • e i) ((1 + 1 / ((j : ℝ) + 1)) • e j) := by
  have h1 : 1 / ((i : ℝ) + 1) < c / 4 := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hi 1)).trans_lt hM
  have h2 : 1 / ((j : ℝ) + 1) < c / 4 := (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hj 1)).trans_lt hM
  linarith [dist_ex1NormedGen_pts he_norm hc_pos hc_sep hij]

/-- If `‖e n‖ = 1` and `c ≤ ‖e m - e n‖` for all `m ≠ n` (`0 < c`), then `ex1NormedGenB e` is
closed. -/
theorem ex1NormedGenB_isClosed {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_sep : ∀ m n, m ≠ n → c ≤ ‖e m - e n‖) :
    IsClosed (ex1NormedGenB e) := by
  refine isClosed_zero_union_range 0 (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • e n)
    fun u x idx K hlim hidx_eq hconst ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < c / 4)
  obtain ⟨N₁, hN₁⟩ := tail_bound_of_finite_hits hconst M
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim (c / 4) (by linarith)
  let k₁ : ℕ := max K (max N₁ N₂); obtain ⟨N₃, hN₃⟩ := hconst (idx k₁); let k₂ : ℕ := max k₁ N₃
  have hge := half_c_lt_dist_ex1NormedGen he_norm hc_pos hc_sep hM
    (hN₁ k₁ ((le_max_left _ _).trans (le_max_right _ _)))
    (hN₁ k₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
    (hN₃ k₂ (le_max_right _ _)).symm
  rw [hidx_eq k₁ (le_max_left _ _), hidx_eq k₂ ((le_max_left _ _).trans (le_max_left _ _))] at hge
  have hlt : dist (u k₁) (u k₂) < c / 2 := (dist_triangle_right (u k₁) (u k₂) x).trans_lt
    (by linarith [hN₂ k₁ ((le_max_right _ _).trans (le_max_right _ _)),
      hN₂ k₂ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))])
  linarith

/-- If `‖e n‖ = 1` for all `n`, then `ex1NormedGenB e` is bounded. -/
theorem ex1NormedGenB_isBounded {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1) :
    Bornology.IsBounded (ex1NormedGenB e) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : X)).mpr ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]; rcases hx with rfl | ⟨n, rfl⟩
  · norm_num
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm n, mul_one]
    linarith [(div_le_one (by positivity)).mpr (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)]

/-- If `‖e n‖ = 1` and `c ≤ ‖e m - e n‖` for all `m ≠ n` (`0 < c`), then `ex1NormedGenB e` is
not compact. -/
theorem ex1NormedGenB_not_isCompact {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hc_sep : ∀ m n, m ≠ n → c ≤ ‖e m - e n‖) :
    ¬ IsCompact (ex1NormedGenB e) := by
  intro hcpct; let p : ℕ → X := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • e n
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hcpct.tendsto_subseq (fun n ↦ Or.inr ⟨n, rfl⟩)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < c / 4)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_lim (c / 4) (by linarith)
  let k₁ : ℕ := max M K; let k₂ : ℕ := k₁ + 1
  have hge := half_c_lt_dist_ex1NormedGen he_norm hc_pos hc_sep hM
    ((le_max_left M K).trans (hφ_mono.id_le k₁))
    ((le_max_left M K).trans ((Nat.le_succ k₁).trans (hφ_mono.id_le k₂)))
    (hφ_mono.injective.ne (Nat.lt_succ_self k₁).ne)
  have h1 : dist (p (φ k₁)) y < c / 4 := hK k₁ (le_max_right M K)
  have h2 : dist (p (φ k₂)) y < c / 4 := hK k₂ (by omega)
  have hlt : dist (p (φ k₁)) (p (φ k₂)) < c / 2 :=
    (dist_triangle_right _ _ y).trans_lt (by linarith)
  dsimp [p] at hlt; linarith

/-- When `∀ n, ‖e n‖ = 1`, `thickeningInter {0} (ex1NormedGenB e) 1 = {0}`. -/
theorem thickeningInter_ex1NormedGen_one {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1) :
    thickeningInter ({0} : Set X) (ex1NormedGenB e) 1 = {0} := by
  ext x; rw [mem_thickeningInter_iff_infDist_le (Set.singleton_nonempty 0) zero_le_one]
  simp only [Metric.infDist_singleton, dist_zero_right, mem_ex1NormedGenB_iff, mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨by simp, Or.inl rfl⟩⟩
  rintro ⟨hnorm, rfl | ⟨n, rfl⟩⟩
  · rfl
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm n, mul_one] at hnorm
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- When `∀ n, ‖e n‖ = 1`, for every `r > 1`, `1 ≤ Metric.hausdorffEDist (F_r) (F_1)` on
`({0}, ex1NormedGenB e)`. -/
theorem one_le_hausdorffEDist_ex1NormedGen {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1)
    {r : ℝ} (hr : 1 < r) :
    1 ≤ Metric.hausdorffEDist (thickeningInter ({0} : Set X) (ex1NormedGenB e) r)
      (thickeningInter ({0} : Set X) (ex1NormedGenB e) 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  have hp_norm : ‖(1 + 1 / ((n : ℝ) + 1)) • e n‖ = 1 + 1 / ((n : ℝ) + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm n, mul_one]
  have hmem : (1 + 1 / ((n : ℝ) + 1)) • e n ∈
      thickeningInter ({0} : Set X) (ex1NormedGenB e) r := by
    rw [mem_thickeningInter_iff_infDist_le (Set.singleton_nonempty 0) (by linarith),
      Metric.infDist_singleton, dist_zero_right, hp_norm]
    exact ⟨by linarith, Or.inr ⟨n, rfl⟩⟩
  refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hmem)
  rw [thickeningInter_ex1NormedGen_one he_norm, Metric.infEDist_singleton, edist_dist,
    dist_zero_right, hp_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

/-- Right-discontinuity at `r = 1` in `Metric.hausdorffEDist` for `({0}, ex1NormedGenB e)` when
`∀ n, ‖e n‖ = 1`. -/
theorem not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici
    {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1) :
    ¬ Filter.Tendsto (fun r ↦ Metric.hausdorffEDist
      (thickeningInter ({0} : Set X) (ex1NormedGenB e) r)
      (thickeningInter ({0} : Set X) (ex1NormedGenB e) 1)) (𝓝[≥] 1) (𝓝 0) :=
  not_tendsto_nhdsWithin_Ici_of_ge_one fun _ hr ↦ one_le_hausdorffEDist_ex1NormedGen he_norm hr

/-- Right-discontinuity at `r = 1` in `Hyperspace X` for `({0}, ex1NormedGenB e)` when
`∀ n, ‖e n‖ = 1`. -/
theorem not_continuousWithinAt_ex1NormedGenHyperspace_Ici
    {e : ℕ → X} (he_norm : ∀ n, ‖e n‖ = 1) :
    ¬ ContinuousWithinAt
      (thickeningInterHyperspace (Set.singleton_nonempty (0 : X)) (ex1NormedGenB_nonempty e))
      (Set.Ici ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩)
      ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩ :=
  not_continuousWithinAt_hyperspace_Ici_of (Set.singleton_nonempty 0) (ex1NormedGenB_nonempty e)
    (by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one)
    (not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici he_norm)

end GeneralSeparated

section ConcreteLp2

/-- Standard orthonormal basis vector `e_n = lp.single 2 n 1` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def ex1NormedBasisVec (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)

/-- Definitional unfolding of `ex1NormedBasisVec`. -/
theorem ex1NormedBasisVec_def (n : ℕ) :
    ex1NormedBasisVec n = lp.single 2 n (1 : ℝ) := rfl

/-- Coordinate evaluation of `ex1NormedBasisVec n` at index `m`. -/
theorem ex1NormedBasisVec_apply (n m : ℕ) :
    ex1NormedBasisVec n m = if m = n then 1 else 0 := by
  rw [ex1NormedBasisVec_def, lp.single_apply]
  split_ifs with h <;> simp [h]

/-- Every vector `ex1NormedBasisVec n` has unit norm. -/
theorem ex1NormedBasisVec_norm (n : ℕ) : ‖ex1NormedBasisVec n‖ = 1 := by simp [ex1NormedBasisVec]

/-- Distinct vectors `ex1NormedBasisVec m` and `ex1NormedBasisVec n` are at distance at least
`1`. -/
theorem ex1NormedBasisVec_dist_ge_one {m n : ℕ} (hmn : m ≠ n) :
    1 ≤ ‖ex1NormedBasisVec m - ex1NormedBasisVec n‖ := by
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (ex1NormedBasisVec m - ex1NormedBasisVec n) m
  rw [show (ex1NormedBasisVec m - ex1NormedBasisVec n) m = 1 from by
    rw [lp.coeFn_sub, Pi.sub_apply]; simp_rw [ex1NormedBasisVec]
    rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hmn, sub_zero], norm_one] at hle
  exact hle

/-- The family `ex1NormedBasisVec` is linearly independent over `ℝ`. -/
theorem ex1NormedBasisVec_linearIndependent : LinearIndependent ℝ ex1NormedBasisVec := by
  refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
  have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hsum
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, ex1NormedBasisVec, lp.single_apply] at heval
  rw [Finset.sum_eq_single i] at heval
  · simpa [Pi.single_eq_same] using heval
  · exact fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · exact fun hni ↦ False.elim (hni hi)

/-- `ℓ²(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun _ ↦ Module.Finite.not_linearIndependent_of_infinite
    ex1NormedBasisVec ex1NormedBasisVec_linearIndependent

/-- Schauder-basis expansion of every element of `ℓ²(ℕ, ℝ)` along `ex1NormedBasisVec`. -/
theorem ex1NormedBasisVec_hasSum (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ (f n) • ex1NormedBasisVec n) f :=
  (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) f).congr_fun fun _ ↦ by
    rw [ex1NormedBasisVec, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The singleton `{0}` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def ex1NormedA : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {0}

/-- Definitional unfolding of `ex1NormedA`. -/
theorem ex1NormedA_def : ex1NormedA = ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := rfl

@[simp, grind =]
theorem mem_ex1NormedA_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} : x ∈ ex1NormedA ↔ x = 0 := Iff.rfl

/-- The closed, bounded, non-compact set `{0} ∪ {(1 + 1 / (n + 1)) • e_n}` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def ex1NormedB : Set (lp (fun _ : ℕ ↦ ℝ) 2) := ex1NormedGenB ex1NormedBasisVec

/-- Definitional unfolding of `ex1NormedB`. -/
theorem ex1NormedB_def : ex1NormedB = ex1NormedGenB ex1NormedBasisVec := rfl

@[simp, grind =]
theorem mem_ex1NormedB_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ ex1NormedB ↔ x = 0 ∨ ∃ n : ℕ, (1 + 1 / ((n : ℝ) + 1)) • ex1NormedBasisVec n = x :=
  Iff.rfl

/-- `ex1NormedA` and `ex1NormedB` are nonempty, `ex1NormedB` is closed, bounded, and non-compact,
and `Metric.setDist ex1NormedA ex1NormedB = 0`. -/
theorem ex1Normed_properties :
    ex1NormedA.Nonempty ∧ ex1NormedB.Nonempty ∧
      IsClosed ex1NormedB ∧ Bornology.IsBounded ex1NormedB ∧ ¬ IsCompact ex1NormedB ∧
      Metric.setDist ex1NormedA ex1NormedB = 0 :=
  ⟨⟨0, rfl⟩, ex1NormedGenB_nonempty _, ex1NormedGenB_isClosed ex1NormedBasisVec_norm one_pos
    (fun _ _ h ↦ ex1NormedBasisVec_dist_ge_one h), ex1NormedGenB_isBounded ex1NormedBasisVec_norm,
    ex1NormedGenB_not_isCompact ex1NormedBasisVec_norm one_pos
      (fun _ _ h ↦ ex1NormedBasisVec_dist_ge_one h),
    setDist_singleton_zero_ex1NormedGenB ex1NormedBasisVec⟩

/-- Right-discontinuity at `r = 1` in `Metric.hausdorffEDist` for `(ex1NormedA, ex1NormedB)` in
`ℓ²(ℕ, ℝ)`. -/
theorem not_tendsto_hausdorffEDist_ex1Normed_nhdsWithin_Ici :
    ¬ Filter.Tendsto (fun r ↦ Metric.hausdorffEDist
      (thickeningInter ex1NormedA ex1NormedB r) (thickeningInter ex1NormedA ex1NormedB 1))
      (𝓝[≥] 1) (𝓝 0) :=
  not_tendsto_hausdorffEDist_ex1NormedGen_nhdsWithin_Ici ex1NormedBasisVec_norm

/-- Right-discontinuity at `r = 1` in `Hyperspace (lp (fun _ : ℕ ↦ ℝ) 2)` for
`(ex1NormedA, ex1NormedB)`. -/
theorem not_continuousWithinAt_ex1NormedHyperspace_Ici :
    ¬ ContinuousWithinAt
      (thickeningInterHyperspace ex1Normed_properties.1 ex1Normed_properties.2.1)
      (Set.Ici ⟨1, by rw [ex1Normed_properties.2.2.2.2.2]; exact zero_lt_one⟩)
      ⟨1, by rw [ex1Normed_properties.2.2.2.2.2]; exact zero_lt_one⟩ :=
  not_continuousWithinAt_ex1NormedGenHyperspace_Ici ex1NormedBasisVec_norm

end ConcreteLp2

section BasisSharpnessWitnesses

/-- Finitely-supported subspace `c₀₀ ⊂ ℓ²(ℕ, ℝ)` spanned by `ex1NormedBasisVec`. -/
noncomputable def ex1C00Subspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (Set.range ex1NormedBasisVec)

/-- Definitional unfolding of `ex1C00Subspace`. -/
theorem ex1C00Subspace_def :
    ex1C00Subspace = Submodule.span ℝ (Set.range ex1NormedBasisVec) := rfl

/-- The `n`-th standard unit vector viewed inside `ex1C00Subspace`. -/
noncomputable def ex1C00Vec (n : ℕ) : ex1C00Subspace :=
  ⟨ex1NormedBasisVec n, Submodule.subset_span ⟨n, rfl⟩⟩

/-- Definitional unfolding of `ex1C00Vec`. -/
theorem ex1C00Vec_def (n : ℕ) :
    ex1C00Vec n = ⟨ex1NormedBasisVec n, Submodule.subset_span ⟨n, rfl⟩⟩ := rfl

/-- Coercion of `ex1C00Vec n` to `ℓ²(ℕ, ℝ)` equals `ex1NormedBasisVec n`. -/
theorem coe_ex1C00Vec (n : ℕ) :
    (ex1C00Vec n : lp (fun _ : ℕ ↦ ℝ) 2) = ex1NormedBasisVec n := rfl

/-- The vectors `ex1C00Vec n` are linearly independent over `ℝ`. -/
theorem ex1C00Vec_linearIndependent : LinearIndependent ℝ ex1C00Vec :=
  ex1NormedBasisVec_linearIndependent.of_comp ex1C00Subspace.subtype

/-- The vectors `ex1C00Vec n` span `ex1C00Subspace`. -/
theorem ex1C00Vec_span : ⊤ ≤ Submodule.span ℝ (Set.range ex1C00Vec) := by
  rintro ⟨x, hx⟩ _; change x ∈ Submodule.span ℝ (Set.range ex1NormedBasisVec) at hx
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx; obtain ⟨c, rfl⟩ := hx
  exact Finsupp.mem_span_range_iff_exists_finsupp.mpr
    ⟨c, Subtype.ext (by simp [ex1C00Vec, Finsupp.sum])⟩

/-- Canonical countable Hamel basis of `ex1C00Subspace`. -/
noncomputable def ex1C00Basis : Module.Basis ℕ ℝ ex1C00Subspace :=
  Module.Basis.mk ex1C00Vec_linearIndependent ex1C00Vec_span

/-- Definitional unfolding of `ex1C00Basis`. -/
theorem ex1C00Basis_def :
    ex1C00Basis = Module.Basis.mk ex1C00Vec_linearIndependent ex1C00Vec_span := rfl

/-- Evaluation of `ex1C00Basis` at `n`. -/
theorem ex1C00Basis_apply (n : ℕ) : ex1C00Basis n = ex1C00Vec n := by simp [ex1C00Basis]

/-- `ex1C00Subspace` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_ex1C00Subspace : ¬ FiniteDimensional ℝ ex1C00Subspace :=
  fun _ ↦ Module.Finite.not_linearIndependent_of_infinite ex1C00Vec ex1C00Vec_linearIndependent

/-- Every vector `ex1C00Basis n` has unit norm and pairwise distance at least `1`, so
`ex1NormedGenB ex1C00Basis` is closed, bounded, non-compact, and right-discontinuous at `r = 1`. -/
theorem ex1C00_properties :
    IsClosed (ex1NormedGenB (fun n ↦ ex1C00Basis n)) ∧
      Bornology.IsBounded (ex1NormedGenB (fun n ↦ ex1C00Basis n)) ∧
      ¬ IsCompact (ex1NormedGenB (fun n ↦ ex1C00Basis n)) := by
  have hnorm (n : ℕ) : ‖ex1C00Basis n‖ = 1 := by
    rw [ex1C00Basis_apply]; exact ex1NormedBasisVec_norm n
  have hsep (m n : ℕ) (hmn : m ≠ n) : 1 ≤ ‖ex1C00Basis m - ex1C00Basis n‖ := by
    rw [ex1C00Basis_apply, ex1C00Basis_apply]
    exact ex1NormedBasisVec_dist_ge_one hmn
  exact ⟨ex1NormedGenB_isClosed hnorm one_pos hsep, ex1NormedGenB_isBounded hnorm,
    ex1NormedGenB_not_isCompact hnorm one_pos hsep⟩

/-- Right-discontinuity at `r = 1` for `ex1NormedGenB ex1C00Basis` in `ex1C00Subspace`. -/
theorem not_continuousWithinAt_ex1C00Hyperspace_Ici :
    ¬ ContinuousWithinAt
      (thickeningInterHyperspace (Set.singleton_nonempty (0 : ex1C00Subspace))
        (ex1NormedGenB_nonempty (fun n ↦ ex1C00Basis n)))
      (Set.Ici ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩)
      ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩ :=
  not_continuousWithinAt_ex1NormedGenHyperspace_Ici fun n ↦ by
    rw [ex1C00Basis_apply]; exact ex1NormedBasisVec_norm n

/-- Scaled countable Hamel basis `w_n = (1 / (2 * (n + 1))) • v_n` of `ex1C00Subspace`. -/
noncomputable def ex1ScaledBasis : Module.Basis ℕ ℝ ex1C00Subspace :=
  ex1C00Basis.unitsSMul fun n ↦ Units.mk0 (1 / (2 * ((n : ℝ) + 1))) (by positivity)

/-- Definitional unfolding of `ex1ScaledBasis`. -/
theorem ex1ScaledBasis_def :
    ex1ScaledBasis =
      ex1C00Basis.unitsSMul fun n ↦ Units.mk0 (1 / (2 * ((n : ℝ) + 1))) (by positivity) :=
  rfl

/-- Evaluation of `ex1ScaledBasis` at `n`. -/
theorem ex1ScaledBasis_apply (n : ℕ) :
    ex1ScaledBasis n = (1 / (2 * ((n : ℝ) + 1))) • ex1C00Basis n := by
  rw [ex1ScaledBasis, Module.Basis.unitsSMul_apply]; rfl

/-- Any element of `ℓ²(ℕ, ℝ)` also expands as a convergent series in `ex1ScaledBasis`. -/
theorem ex1ScaledBasis_hasSum_lp2 (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasSum (fun n : ℕ ↦ (2 * ((n : ℝ) + 1) * f n) • (ex1ScaledBasis n : lp (fun _ : ℕ ↦ ℝ) 2))
      f := by
  refine (ex1NormedBasisVec_hasSum f).congr_fun fun n ↦ ?_
  rw [show (ex1ScaledBasis n : lp (fun _ : ℕ ↦ ℝ) 2) =
    (1 / (2 * ((n : ℝ) + 1))) • ex1NormedBasisVec n from
    by rw [ex1ScaledBasis_apply, SetLike.val_smul, ex1C00Basis_apply]; rfl, smul_smul]
  congr 1; have hne : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  field_simp

private lemma isCompact_insert_range_of_tendsto {Y : Type*} [TopologicalSpace Y]
    {f : ℕ → Y} {a : Y} (hf : Filter.Tendsto f Filter.atTop (𝓝 a)) :
    IsCompact (insert a (Set.range f)) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_insert a (Set.range f)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.eventually ((hU i₀).mem_nhds hi₀))
  choose g hg using fun n : Fin N ↦ mem_iUnion.mp (hcov (Or.inr ⟨n, rfl⟩))
  refine ⟨insert i₀ (Finset.univ.image g), fun x hx ↦ mem_iUnion.mpr ?_⟩
  rcases hx with rfl | ⟨n, rfl⟩
  · exact ⟨i₀, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hi₀⟩⟩
  · by_cases hn : n < N
    · exact ⟨g ⟨n, hn⟩, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hg ⟨n, hn⟩⟩⟩
    · exact ⟨i₀, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hN n (by omega)⟩⟩

private lemma ex1ScaledBasis_norm (n : ℕ) : ‖ex1ScaledBasis n‖ = 1 / (2 * ((n : ℝ) + 1)) := by
  change ‖(ex1ScaledBasis n : lp (fun _ : ℕ ↦ ℝ) 2)‖ = _
  rw [ex1ScaledBasis_apply, SetLike.val_smul, ex1C00Basis_apply, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  change _ * ‖ex1NormedBasisVec n‖ = _; rw [ex1NormedBasisVec_norm, mul_one]

/-- Without unit normalization, `ex1NormedGenB ex1ScaledBasis` is compact in `ex1C00Subspace`. -/
theorem ex1ScaledB_isCompact : IsCompact (ex1NormedGenB (fun n ↦ ex1ScaledBasis n)) := by
  let f : ℕ → ex1C00Subspace := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • ex1ScaledBasis n
  rw [show ex1NormedGenB (fun n ↦ ex1ScaledBasis n) = insert 0 (Set.range f) from
    by ext x; simp [ex1NormedGenB, f, eq_comm]]
  refine isCompact_insert_range_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  have hnorm (n : ℕ) : ‖f n‖ = (1 + 1 / ((n : ℝ) + 1)) * (1 / (2 * ((n : ℝ) + 1))) := by
    dsimp [f]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact congrArg _ (ex1ScaledBasis_norm n)
  simp_rw [hnorm]
  exact one_mul (0 : ℝ) ▸
    ((by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 1)).mul
      (by
        simpa [mul_comm, one_div] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))

/-- For `ex1ScaledBasis`, `thickeningInterHyperspace` is constant and right-continuous at
`r = 1`. -/
theorem continuousWithinAt_ex1ScaledHyperspace_Ici :
    ContinuousWithinAt (thickeningInterHyperspace (Set.singleton_nonempty (0 : ex1C00Subspace))
      (ex1NormedGenB_nonempty (fun n ↦ ex1ScaledBasis n)))
      (Set.Ici ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩)
      ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩ := by
  have hconst (r : ℝ) (hr : 1 ≤ r) : thickeningInter ({0} : Set ex1C00Subspace)
      (ex1NormedGenB (fun n ↦ ex1ScaledBasis n)) r =
      ex1NormedGenB (fun n ↦ ex1ScaledBasis n) := by
    ext x; rw [mem_thickeningInter_iff_infDist_le (Set.singleton_nonempty 0) (by linarith),
      Metric.infDist_singleton, dist_zero_right]
    refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
    rcases hx with rfl | ⟨n, rfl⟩
    · simp; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), ex1ScaledBasis_norm]
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [show (1 + 1 / ((n : ℝ) + 1)) * (1 / (2 * ((n : ℝ) + 1))) =
          ((1 + 1 / ((n : ℝ) + 1)) / 2) * (1 / ((n : ℝ) + 1)) from by field_simp]
      nlinarith
  have heq : EqOn (thickeningInterHyperspace (Set.singleton_nonempty (0 : ex1C00Subspace))
      (ex1NormedGenB_nonempty (fun n ↦ ex1ScaledBasis n)))
      (fun _ ↦ thickeningInterHyperspace (Set.singleton_nonempty (0 : ex1C00Subspace))
        (ex1NormedGenB_nonempty (fun n ↦ ex1ScaledBasis n))
        ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩)
      (Set.Ici ⟨1, by rw [setDist_singleton_zero_ex1NormedGenB]; exact zero_lt_one⟩) :=
    fun r hr ↦ by
      ext x; change x ∈ thickeningInter _ _ r.1 ↔ x ∈ thickeningInter _ _ 1
      rw [hconst r.1 hr, hconst 1 le_rfl]
  exact ContinuousWithinAt.congr continuousWithinAt_const heq (heq le_rfl)

/-- Unit-norm convergent vector sequence in `ex1C00Subspace`. -/
noncomputable def ex1UnitConvVec (n : ℕ) : ex1C00Subspace :=
  match n with
  | 0 => ex1C00Vec 0
  | k + 1 => (1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2)) •
      (ex1C00Vec 0 + (1 / ((k : ℝ) + 1)) • ex1C00Vec (k + 1))

/-- Base evaluation `ex1UnitConvVec 0 = ex1C00Vec 0`. -/
theorem ex1UnitConvVec_zero : ex1UnitConvVec 0 = ex1C00Vec 0 := rfl

/-- Step evaluation of `ex1UnitConvVec (k + 1)`. -/
theorem ex1UnitConvVec_succ (k : ℕ) :
    ex1UnitConvVec (k + 1) = (1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2)) •
      (ex1C00Vec 0 + (1 / ((k : ℝ) + 1)) • ex1C00Vec (k + 1)) := rfl

private lemma ex1UnitConvVec_norm (n : ℕ) : ‖ex1UnitConvVec n‖ = 1 := by
  cases n with
  | zero => exact ex1NormedBasisVec_norm 0
  | succ k =>
      let a : ℝ := 1 / ((k : ℝ) + 1); let d : ℝ := √(1 + a ^ 2)
      let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) 0 (1 : ℝ) +
        lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) (k + 1) a
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have hvec : (ex1UnitConvVec (k + 1) : lp (fun _ : ℕ ↦ ℝ) 2) = (1 / d) • u := by
        simp only [ex1UnitConvVec, SetLike.val_smul, Submodule.coe_add, ex1C00Vec,
          ex1NormedBasisVec, ← lp.single_smul, smul_eq_mul, mul_one]
        dsimp [a, d, u]; rw [one_div_pow]
      change ‖(ex1UnitConvVec (k + 1) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1
      rw [hvec, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hd_pos.le)]
      have hnorm_sum := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2)
        (by norm_num) (fun i ↦ if i = 0 then (1 : ℝ) else a) ({0, k + 1} : Finset ℕ)
      rw [show (∑ i ∈ ({0, k + 1} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) i
        (if i = 0 then (1 : ℝ) else a)) = u from by
        dsimp [u]; rw [Finset.sum_pair (Nat.zero_ne_add_one k)]; simp,
        show (2 : ℝ≥0∞).toReal = 2 from by norm_num, Finset.sum_pair (Nat.zero_ne_add_one k)]
        at hnorm_sum
      simp only [(Nat.zero_ne_add_one k).symm, ↓reduceIte, Real.norm_eq_abs,
        Real.rpow_two] at hnorm_sum
      have hsq : ‖u‖ ^ 2 = d ^ 2 := by
        rw [hnorm_sum, sq_abs, sq_abs]; dsimp [d]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [show ‖u‖ = d from by nlinarith [norm_nonneg u], one_div, inv_mul_cancel₀ hd_pos.ne']

private lemma ex1UnitConvVec_coord_succ (j m : ℕ) :
    (ex1UnitConvVec j : lp (fun _ : ℕ ↦ ℝ) 2) (m + 1) =
      if j = m + 1 then (1 / √(1 + 1 / ((m : ℝ) + 1) ^ 2)) * (1 / ((m : ℝ) + 1)) else 0 := by
  cases j with
  | zero =>
      change ex1NormedBasisVec 0 (m + 1) = if 0 = m + 1 then _ else 0
      rw [ex1NormedBasisVec, lp.single_apply_ne _ _ _ (Nat.zero_ne_add_one m).symm]; simp
  | succ r =>
      change ((1 / √(1 + 1 / ((r : ℝ) + 1) ^ 2)) • (ex1NormedBasisVec 0 +
        (1 / ((r : ℝ) + 1)) • ex1NormedBasisVec (r + 1))) (m + 1) = _
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]; simp_rw [ex1NormedBasisVec]
      rw [lp.single_apply_ne _ _ _ (Nat.zero_ne_add_one m).symm, zero_add]
      by_cases hr : r = m
      · subst hr; rw [lp.single_apply_self, mul_one]; simp
      · rw [lp.single_apply_ne _ _ _ (by omega : m + 1 ≠ r + 1), mul_zero, mul_zero]
        split_ifs with h <;> [exact False.elim (hr (by omega)); rfl]

/-- Linear independence of `ex1UnitConvVec` over `ℝ`. -/
theorem ex1UnitConvVec_linearIndependent : LinearIndependent ℝ ex1UnitConvVec := by
  refine (linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_).of_comp ex1C00Subspace.subtype
  have heval_at (m : ℕ) : ∑ j ∈ s, g j * (ex1UnitConvVec j : lp (fun _ : ℕ ↦ ℝ) 2) m = 0 := by
    have he := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f m) hsum
    simp only [Function.comp_apply, Submodule.coe_subtype, lp.coeFn_sum, lp.coeFn_smul,
      lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at he
    exact he
  have hsucc (k : ℕ) (hk : k + 1 ∈ s) : g (k + 1) = 0 := by
    have he := heval_at (k + 1); rw [Finset.sum_eq_single (k + 1)] at he
    · rw [ex1UnitConvVec_coord_succ (k + 1) k] at he; simp only [↓reduceIte] at he
      exact (mul_eq_zero.mp he).elim id (fun h0 ↦ False.elim ((by positivity :
        0 < (1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2)) * (1 / ((k : ℝ) + 1))).ne' h0))
    · intro j _ hjk; rw [ex1UnitConvVec_coord_succ j k]
      split_ifs with heq <;> [exact False.elim (hjk heq); simp]
    · exact fun hnot ↦ False.elim (hnot hk)
  cases i with
  | zero =>
      have he0 := heval_at 0; rw [Finset.sum_eq_single 0] at he0
      · simpa [show (ex1UnitConvVec 0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 1 from
          by simp [ex1UnitConvVec, ex1C00Vec, ex1NormedBasisVec]] using he0
      · intro j hj hj0; cases j with
        | zero => exact False.elim (hj0 rfl) | succ k => simp [hsucc k hj]
      · exact fun h0s ↦ False.elim (h0s hi)
  | succ k => exact hsucc k hi

/-- `ex1UnitConvVec` spans `ex1C00Subspace`. -/
theorem ex1UnitConvVec_span : ⊤ ≤ Submodule.span ℝ (Set.range ex1UnitConvVec) := by
  refine ex1C00Vec_span.trans (Submodule.span_le.mpr ?_); rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact Submodule.subset_span ⟨0, rfl⟩
  | succ k =>
      let S := Submodule.span ℝ (Set.range ex1UnitConvVec)
      have hpos : 0 < √(1 + 1 / ((k : ℝ) + 1) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [show ex1C00Vec (k + 1) = ((k : ℝ) + 1) •
        (√(1 + 1 / ((k : ℝ) + 1) ^ 2) • ex1UnitConvVec (k + 1) - ex1C00Vec 0) from by
        dsimp [ex1UnitConvVec]; rw [smul_smul, mul_one_div, div_self hpos.ne', one_smul,
          add_sub_cancel_left, smul_smul, mul_one_div,
          div_self (by positivity : ((k : ℝ) + 1) ≠ 0), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (Submodule.subset_span ⟨k + 1, rfl⟩))
        (Submodule.subset_span ⟨0, rfl⟩))

/-- Unit-norm convergent Hamel basis of `ex1C00Subspace`. -/
noncomputable def ex1UnitConvBasis : Module.Basis ℕ ℝ ex1C00Subspace :=
  Module.Basis.mk ex1UnitConvVec_linearIndependent ex1UnitConvVec_span

/-- Definitional unfolding of `ex1UnitConvBasis`. -/
theorem ex1UnitConvBasis_def :
    ex1UnitConvBasis = Module.Basis.mk ex1UnitConvVec_linearIndependent ex1UnitConvVec_span :=
  rfl

/-- Evaluation of `ex1UnitConvBasis` at `n`. -/
theorem ex1UnitConvBasis_apply (n : ℕ) : ex1UnitConvBasis n = ex1UnitConvVec n := by
  simp [ex1UnitConvBasis]

/-- Every vector `ex1UnitConvBasis n` has norm `1`. -/
theorem ex1UnitConvBasis_norm (n : ℕ) : ‖ex1UnitConvBasis n‖ = 1 := by
  rw [ex1UnitConvBasis_apply]; exact ex1UnitConvVec_norm n

/-- Even with `‖e_n‖ = 1`, without uniform separation `ex1NormedGenB ex1UnitConvBasis` is not
closed in `ex1C00Subspace`. -/
theorem not_isClosed_ex1UnitConvB : ¬ IsClosed (ex1NormedGenB (fun n ↦ ex1UnitConvBasis n)) := by
  intro hcl; let v₀ : ex1C00Subspace := ex1C00Vec 0
  let u : ℕ → ex1C00Subspace := fun k ↦ (1 + 1 / ((k + 1 : ℕ) + 1 : ℝ)) • ex1UnitConvBasis (k + 1)
  have hcoeff : Filter.Tendsto (fun k : ℕ ↦ 1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2))
      Filter.atTop (𝓝 1) := by
    simpa [one_div, pow_two] using ((Real.continuous_sqrt.tendsto 1).comp (by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat))).inv₀ (by norm_num : √(1 : ℝ) ≠ 0)
  have hrem : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • ex1C00Vec (k + 1))
      Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [show ∀ k : ℕ, ‖(1 / ((k : ℝ) + 1)) • ex1C00Vec (k + 1)‖ = 1 / ((k : ℝ) + 1) from
      fun k ↦ by
        change ‖(1 / ((k : ℝ) + 1)) • ex1NormedBasisVec (k + 1)‖ = _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ex1NormedBasisVec_norm, mul_one]]
    exact tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlim_basis : Filter.Tendsto (fun k ↦ ex1UnitConvBasis (k + 1)) Filter.atTop (𝓝 v₀) :=
    (by simpa using hcoeff.smul ((tendsto_const_nhds (x := v₀)).add hrem) :
      Filter.Tendsto (fun k : ℕ ↦ (1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2)) •
        (v₀ + (1 / ((k : ℝ) + 1)) • ex1C00Vec (k + 1))) Filter.atTop (𝓝 v₀)).congr
      fun k ↦ by rw [ex1UnitConvBasis_apply]; rfl
  have hscale : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k + 1 : ℕ) + 1 : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  rcases hcl.mem_of_tendsto (by simpa [u] using hscale.smul hlim_basis)
      (Eventually.of_forall fun k ↦ Or.inr ⟨k + 1, rfl⟩) with h0 | ⟨n, hn⟩
  · have he := congrArg (fun x : ex1C00Subspace ↦ (x : lp (fun _ : ℕ ↦ ℝ) 2) 0) h0
    simp [v₀, ex1C00Vec, ex1NormedBasisVec] at he
  · dsimp only at hn; cases n with
    | zero =>
        have he := congrArg (fun x : ex1C00Subspace ↦ (x : lp (fun _ : ℕ ↦ ℝ) 2) 0) hn
        simp [v₀, ex1C00Vec, ex1NormedBasisVec, ex1UnitConvBasis_apply, ex1UnitConvVec] at he
    | succ k =>
        have he := congrArg (fun x : ex1C00Subspace ↦ (x : lp (fun _ : ℕ ↦ ℝ) 2) (k + 1)) hn
        rw [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          ex1UnitConvBasis_apply, ex1UnitConvVec_coord_succ (k + 1) k] at he
        simp only [↓reduceIte, show (v₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k + 1) = 0 from by
          change ex1NormedBasisVec 0 (k + 1) = 0
          rw [ex1NormedBasisVec, lp.single_apply_ne _ _ _ (Nat.zero_ne_add_one k).symm]] at he
        linarith [(by positivity : 0 < (1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)) *
          ((1 / √(1 + 1 / ((k : ℝ) + 1) ^ 2)) * (1 / ((k : ℝ) + 1))))]

end BasisSharpnessWitnesses

end NormedBasisDiscontinuityExample

/-! ### Left Discontinuity for Compact Non-Convex `B` in the Euclidean Plane -/

section LeftDiscontinuityExample

/-- Closed axis-aligned rectangle `[0, 4] × [-1, 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def ex2Rect : Set (EuclideanSpace ℝ (Fin 2)) := { p | 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 }

/-- Definitional unfolding of `ex2Rect`. -/
theorem ex2Rect_def :
    ex2Rect = { p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 } := rfl

@[simp, grind =]
theorem mem_ex2Rect_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2Rect ↔ 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ -1 ≤ p 1 ∧ p 1 ≤ 0 := Iff.rfl

/-- Left leg `[0, 1] × [1, 4]` of the arch `ex2SetB`. -/
def ex2LeftLeg : Set (EuclideanSpace ℝ (Fin 2)) := { p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 4 }

/-- Definitional unfolding of `ex2LeftLeg`. -/
theorem ex2LeftLeg_def :
    ex2LeftLeg = { p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 4 } := rfl

@[simp, grind =]
theorem mem_ex2LeftLeg_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2LeftLeg ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ 4 := Iff.rfl

/-- Top horizontal bridge `[0, 4] × [3, 4]` of the arch `ex2SetB`. -/
def ex2TopBridge : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ 3 ≤ p 1 ∧ p 1 ≤ 4 }

/-- Definitional unfolding of `ex2TopBridge`. -/
theorem ex2TopBridge_def :
    ex2TopBridge = { p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ 3 ≤ p 1 ∧ p 1 ≤ 4 } := rfl

@[simp, grind =]
theorem mem_ex2TopBridge_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2TopBridge ↔ 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ 3 ≤ p 1 ∧ p 1 ≤ 4 := Iff.rfl

/-- Right leg `[3, 4] × [2, 4]` of the arch `ex2SetB`. -/
def ex2RightLeg : Set (EuclideanSpace ℝ (Fin 2)) := { p | 3 ≤ p 0 ∧ p 0 ≤ 4 ∧ 2 ≤ p 1 ∧ p 1 ≤ 4 }

/-- Definitional unfolding of `ex2RightLeg`. -/
theorem ex2RightLeg_def :
    ex2RightLeg = { p : EuclideanSpace ℝ (Fin 2) | 3 ≤ p 0 ∧ p 0 ≤ 4 ∧ 2 ≤ p 1 ∧ p 1 ≤ 4 } := rfl

@[simp, grind =]
theorem mem_ex2RightLeg_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2RightLeg ↔ 3 ≤ p 0 ∧ p 0 ≤ 4 ∧ 2 ≤ p 1 ∧ p 1 ≤ 4 := Iff.rfl

/-- Compact, path-connected, non-convex arch placed above `ex2Rect`. -/
def ex2SetB : Set (EuclideanSpace ℝ (Fin 2)) := ex2LeftLeg ∪ ex2TopBridge ∪ ex2RightLeg

/-- Definitional unfolding of `ex2SetB`. -/
theorem ex2SetB_def : ex2SetB = ex2LeftLeg ∪ ex2TopBridge ∪ ex2RightLeg := rfl

@[simp, grind =]
theorem mem_ex2SetB_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ex2SetB ↔ p ∈ ex2LeftLeg ∨ p ∈ ex2TopBridge ∨ p ∈ ex2RightLeg := by
  rw [ex2SetB_def, mem_union, mem_union, or_assoc]

/-- `ex2Rect` is nonempty, compact, closed, and convex. -/
theorem ex2Rect_properties :
    ex2Rect.Nonempty ∧ IsCompact ex2Rect ∧ IsClosed ex2Rect ∧ Convex ℝ ex2Rect :=
  ⟨⟨0, by simp⟩, isCompact_e2_box, isCompact_e2_box.isClosed, convex_e2_box⟩

/-- `ex2SetB` is nonempty, compact, and closed. -/
theorem ex2SetB_properties : ex2SetB.Nonempty ∧ IsCompact ex2SetB ∧ IsClosed ex2SetB :=
  let hcpct : IsCompact ex2SetB := (isCompact_e2_box.union isCompact_e2_box).union isCompact_e2_box
  ⟨⟨WithLp.toLp 2 ![0, 1], Or.inl (Or.inl (by simp))⟩, hcpct, hcpct.isClosed⟩

/-- `ex2SetB` is not convex. -/
theorem ex2SetB_not_convex : ¬ Convex ℝ ex2SetB := fun hconv ↦ by
  have hmid := hconv (Or.inl (Or.inl (by simp)) : WithLp.toLp 2 ![0, 1] ∈ ex2SetB)
    (Or.inr (by simp; norm_num) : WithLp.toLp 2 ![3, 2] ∈ ex2SetB)
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rcases mem_ex2SetB_iff.mp hmid with h | h | h <;> simp at h <;> linarith

/-- `ex2SetB` is path-connected and connected. -/
theorem ex2SetB_isConnected : IsPathConnected ex2SetB ∧ IsConnected ex2SetB := by
  have hpc : IsPathConnected ex2SetB :=
    ((convex_e2_box.isPathConnected ⟨WithLp.toLp 2 ![0, 3], by simp; norm_num⟩).union
      (convex_e2_box.isPathConnected ⟨WithLp.toLp 2 ![0, 3], by simp; norm_num⟩)
      ⟨WithLp.toLp 2 ![0, 3], by simp; norm_num, by simp; norm_num⟩).union
      (convex_e2_box.isPathConnected ⟨WithLp.toLp 2 ![3, 3], by simp; norm_num⟩)
      ⟨WithLp.toLp 2 ![3, 3], Or.inr (by simp; norm_num), by simp; norm_num⟩
  exact ⟨hpc, hpc.isConnected⟩

/-- The set-to-set distance between `ex2Rect` and `ex2SetB` is `1`. -/
theorem setDist_ex2Rect_ex2SetB : Metric.setDist ex2Rect ex2SetB = 1 := by
  refine le_antisymm ?_ ?_
  · have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, 1]) ^ 2 = 1 ^ 2 := by
      rw [e2_dist_sq]; simp
    exact (Metric.setDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (y := WithLp.toLp 2 ![0, 1]) (by simp) (Or.inl (Or.inl (by simp)))).trans_eq
      (e2_dist_eq_of_sq zero_le_one hsq)
  · rw [Metric.le_setDist_iff ex2Rect_properties.1 ex2SetB_properties.1]
    intro a ha b hb; rw [mem_ex2Rect_iff] at ha
    have hb1 : 1 ≤ b 1 := by rcases mem_ex2SetB_iff.mp hb with h | h | h <;> linarith [h.2.2.1]
    linarith [e2_abs_sub_le_dist a b 1, neg_le_abs (a 1 - b 1)]

private lemma infDist_ex2Rect_of_mem_ex2SetB {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ex2SetB) :
    Metric.infDist p ex2Rect = p 1 := by
  have hp0 : 0 ≤ p 0 ∧ p 0 ≤ 4 ∧ 1 ≤ p 1 := by
    rcases mem_ex2SetB_iff.mp hp with h | h | h
    · exact ⟨h.1, h.2.1.trans (by norm_num), h.2.2.1⟩
    · exact ⟨h.1, h.2.1, h.2.2.1.trans' (by norm_num)⟩
    · exact ⟨h.1.trans' (by norm_num), h.2.1, h.2.2.1.trans' (by norm_num)⟩
  refine le_antisymm ?_ ?_
  · let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, 0]
    have hsq : dist p q ^ 2 = (p 1) ^ 2 := by rw [e2_dist_sq]; simp [q]
    exact (Metric.infDist_le_dist_of_mem (by simp [q, hp0.1, hp0.2.1])).trans_eq
      (e2_dist_eq_of_sq (by linarith [hp0.2.2]) hsq)
  · rw [Metric.le_infDist ex2Rect_properties.1]; intro a ha; rw [mem_ex2Rect_iff] at ha
    linarith [e2_abs_sub_le_dist p a 1, le_abs_self (p 1 - a 1)]

/-- For `1 ≤ r < 2`, `thickeningInter ex2Rect ex2SetB r` is the rectangle `[0, 1] × [1, r]`. -/
theorem thickeningInter_ex2_eq_box {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    thickeningInter ex2Rect ex2SetB r =
      { p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ r } := by
  ext p; rw [mem_thickeningInter_iff_infDist_le ex2Rect_properties.1 (by linarith)]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨hinf, hp⟩; rw [infDist_ex2Rect_of_mem_ex2SetB hp] at hinf
    rcases mem_ex2SetB_iff.mp hp with h | h | h
    · exact ⟨h.1, h.2.1, h.2.2.1, hinf⟩
    · exfalso; linarith [h.2.2.1]
    · exfalso; linarith [h.2.2.1]
  · have hpB : p ∈ ex2SetB :=
      Or.inl (Or.inl ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans (by linarith)⟩)
    rw [infDist_ex2Rect_of_mem_ex2SetB hpB]; exact ⟨hp.2.2.2, hpB⟩

/-- For `1 ≤ r < 2`, `thickeningInter ex2Rect ex2SetB r` is connected. -/
theorem isConnected_thickeningInter_ex2_lt_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    IsConnected (thickeningInter ex2Rect ex2SetB r) := by
  rw [thickeningInter_ex2_eq_box hr1 hr2]
  refine convex_e2_box.isConnected ⟨WithLp.toLp 2 ![0, 1], ?_⟩
  simp only [Fin.isValue, mem_ofPred_eq, Matrix.cons_val_zero, le_refl, zero_le_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, true_and]; exact hr1

/-- At `r = 2`, `thickeningInter ex2Rect ex2SetB 2` becomes disconnected (acquiring a new component
on the right leg). -/
theorem not_isPreconnected_thickeningInter_ex2_two :
    ¬ IsPreconnected (thickeningInter ex2Rect ex2SetB 2) := by
  intro hpre; have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    PiLp.continuous_apply 2 _ 0
  have hB0 : WithLp.toLp 2 ![0, 1] ∈ ex2SetB := Or.inl (Or.inl (by simp))
  have hB3 : WithLp.toLp 2 ![3, 2] ∈ ex2SetB := Or.inr (by simp; norm_num)
  have hdisj := hpre { p | p 0 < 2 } { p | 2 < p 0 } (isOpen_lt hc0 continuous_const)
    (isOpen_lt continuous_const hc0) (fun p hp ↦ by
      rw [mem_thickeningInter_iff_infDist_le ex2Rect_properties.1 (by norm_num),
        infDist_ex2Rect_of_mem_ex2SetB hp.2] at hp
      rcases mem_ex2SetB_iff.mp hp.2 with h | h | h
      · exact Or.inl (by simp; linarith [h.2.1])
      · exfalso; linarith [h.2.2.1, hp.1]
      · exact Or.inr (by simp; linarith [h.1]))
    ⟨WithLp.toLp 2 ![0, 1], by rw [mem_thickeningInter_iff_infDist_le ex2Rect_properties.1
      (by norm_num), infDist_ex2Rect_of_mem_ex2SetB hB0]; exact ⟨by simp, hB0⟩, by simp⟩
    ⟨WithLp.toLp 2 ![3, 2], by rw [mem_thickeningInter_iff_infDist_le ex2Rect_properties.1
      (by norm_num), infDist_ex2Rect_of_mem_ex2SetB hB3]; exact ⟨by simp, hB3⟩, by simp; norm_num⟩
  rcases hdisj with ⟨p, _, hpU, hpV⟩; dsimp only [mem_ofPred_eq] at hpU hpV; linarith

/-- For `1 ≤ r < 2`, `ENNReal.ofReal 2 ≤ Metric.hausdorffEDist (F_r) (F_2)` on `(ex2Rect,
ex2SetB)`. -/
theorem ofReal_two_le_hausdorffEDist_ex2_lt_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    ENNReal.ofReal 2 ≤ Metric.hausdorffEDist
      (thickeningInter ex2Rect ex2SetB r) (thickeningInter ex2Rect ex2SetB 2) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  have hqB : q ∈ ex2SetB := Or.inr (by simp [q]; norm_num)
  have hq : q ∈ thickeningInter ex2Rect ex2SetB 2 := by
    rw [mem_thickeningInter_iff_infDist_le ex2Rect_properties.1 (by norm_num),
      infDist_ex2Rect_of_mem_ex2SetB hqB]; exact ⟨by simp [q], hqB⟩
  rw [Metric.hausdorffEDist_comm]; refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hq)
  rw [Metric.le_infEDist]; intro p hp; rw [thickeningInter_ex2_eq_box hr1 hr2] at hp
  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
  have hcoord := e2_abs_sub_le_dist q p 0; have hq0 : q 0 = 3 := rfl
  rw [hq0] at hcoord; linarith [le_abs_self (3 - p 0), hp.2.1]

/-- For `1 ≤ r < 2`, `2 ≤ Metric.hausdorffDist (F_r) (F_2)` on `(ex2Rect, ex2SetB)`. -/
theorem two_le_hausdorffDist_ex2_lt_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2) :
    2 ≤ Metric.hausdorffDist
      (thickeningInter ex2Rect ex2SetB r) (thickeningInter ex2Rect ex2SetB 2) :=
  (ENNReal.ofReal_le_iff_le_toReal (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (isConnected_thickeningInter_ex2_lt_two hr1 hr2).nonempty
    (thickeningInter_nonempty ex2Rect_properties.1 ex2SetB_properties.1
      (by rw [setDist_ex2Rect_ex2SetB]; norm_num))
    (thickeningInter_isCompact ex2Rect ex2SetB_properties.2.1 r).isBounded
    (thickeningInter_isCompact ex2Rect ex2SetB_properties.2.1 2).isBounded)).mp
    (ofReal_two_le_hausdorffEDist_ex2_lt_two hr1 hr2)

/-- Left-discontinuity at `r = 2` in `Metric.hausdorffEDist` for `(ex2Rect, ex2SetB)`. -/
theorem not_tendsto_hausdorffEDist_ex2_nhdsWithin_Iio :
    ¬ Filter.Tendsto (fun r ↦ Metric.hausdorffEDist
      (thickeningInter ex2Rect ex2SetB r) (thickeningInter ex2Rect ex2SetB 2))
      (𝓝[<] 2) (𝓝 0) := by
  intro h; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (h.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞))))
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_le : ε ≤ 1 / 2 := min_le_right _ _
  have hmem : 2 - ε ∈ Metric.ball (2 : ℝ) δ ∩ Set.Iio 2 := ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ), Set.mem_Iio.mpr (by linarith)⟩
  have hle := ofReal_two_le_hausdorffEDist_ex2_lt_two (r := 2 - ε) (by linarith) (by linarith)
  exact (hball hmem).not_ge
    ((ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num) :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2).trans hle)

/-- Left-discontinuity and discontinuity at `r = 2` in `Hyperspace (EuclideanSpace ℝ (Fin 2))` for
`(ex2Rect, ex2SetB)`. -/
theorem not_continuousAt_ex2Hyperspace_two :
    ¬ ContinuousWithinAt (thickeningInterHyperspace ex2Rect_properties.1 ex2SetB_properties.1)
        (Set.Iic ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩)
        ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩ ∧
      ¬ ContinuousAt (thickeningInterHyperspace ex2Rect_properties.1 ex2SetB_properties.1)
        ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩ := by
  have hleft : ¬ ContinuousWithinAt
      (thickeningInterHyperspace ex2Rect_properties.1 ex2SetB_properties.1)
      (Set.Iic ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩)
      ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩ := by
    intro h; refine not_tendsto_hausdorffEDist_ex2_nhdsWithin_Iio ?_
    have ht := h.tendsto; rw [Hyperspace.tendsto_nhds_iff] at ht
    simp only [coe_thickeningInterHyperspace] at ht
    have hcont : Continuous (fun r : ℝ ↦ max (3 / 2 : ℝ) (min r 2)) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hsub : Filter.Tendsto (fun r : ℝ ↦ (⟨max (3 / 2) (min r 2),
          by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩ : Set.Ioi (Metric.setDist ex2Rect ex2SetB)))
        (𝓝[<] 2) (𝓝[Set.Iic ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩]
          ⟨2, by rw [setDist_ex2Rect_ex2SetB]; norm_num⟩) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_subtype_rng.mpr ((by convert hcont.tendsto (2 : ℝ); norm_num :
        Filter.Tendsto (fun r : ℝ ↦ max (3 / 2 : ℝ) (min r 2)) (𝓝 2) (𝓝 2)).mono_left
        nhdsWithin_le_nhds), eventually_nhdsWithin_of_forall fun _ _ ↦
        max_le (by norm_num) (min_le_right _ _)⟩
    refine (ht.comp hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 / 2 : ℝ) < 2)] with r hr
    simp [min_eq_left hr.2.le, max_eq_right hr.1.le]
  exact ⟨hleft, fun h ↦ hleft h.continuousWithinAt⟩

end LeftDiscontinuityExample

end Papers.arxiv_2512_06327
